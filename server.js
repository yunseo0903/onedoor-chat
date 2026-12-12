const path = require("path");
const http = require("http");
const crypto = require("crypto");
const express = require("express");
const compression = require("compression");
const { Server } = require("socket.io");

// =====================================================
//  설정
// =====================================================
const PORT = process.env.PORT || 3000;
const MEMBERS = ["성호", "리우", "명재현", "태산", "이한", "운학"];
const ALL = "All";
const VALID = new Set([...MEMBERS, ALL]);
const MAX_TAGS = 3;
const CONSENT_VERSION = "v1";

const FALLBACK_MS = Number(process.env.FALLBACK_MS) || 8000; // 최애가 안 맞아도 연결해 주기까지 기다리는 시간
const GRACE_MS = Number(process.env.GRACE_MS) || 90 * 1000; // 연결이 끊겨도 이 시간 안에 돌아오면 대화를 이어줌
const RECENT_TTL_MS = 30 * 60 * 1000; // "직전 상대와 다시 이어가기"가 가능한 시간
const MET_MS = 10 * 60 * 1000; // 방금 만난 사람과 바로 다시 매칭되지 않는 시간
const PAIR_WAIT_MS = 2 * 60 * 1000; // 다시 이어가기 / 친구 채팅에서 상대를 기다리는 최대 시간
const GROUP_SIZE = 3; // 랜덤 그룹 채팅 인원

const MAX_MSG_LEN = 300;
const RATE_LIMIT = { count: 6, windowMs: 3000 }; // 3초에 6개까지
const REPORTS_TO_BAN = 3; // 서로 다른 3명에게 신고당하면
const BAN_MS = 30 * 60 * 1000; // 30분 차단
const PENDING_MAX = 50; // 연결이 끊긴 사람에게 임시로 보관하는 메시지 수(전달되면 바로 삭제)

// true 로 두면 "같은 연령대끼리만 연결"을 고르지 않아도 1:1 도 항상 연령대별로 분리 (Render > Environment 에서 FORCE_MINORS_SEPARATE=1)
// 3명 그룹도 1:1처럼 "같은 연령대끼리만"을 고른 사람만 분리돼요. 그룹 채팅은 방을 만들 때 정해요.
const FORCE_MINORS_SEPARATE = process.env.FORCE_MINORS_SEPARATE === "1";

const BOARD = { // 사람 찾기 게시판
  ttlMs: 24 * 60 * 60 * 1000, maxPerAge: 300, maxText: 200, maxComment: 100, maxComments: 50,
  postGapMs: 60 * 1000, commentGapMs: 10 * 1000, reportsToHide: 3, slotMs: 10 * 60 * 1000,
};
const FRIEND = { // 친구 구함 게시판
  ttlMs: 3 * 24 * 60 * 60 * 1000, maxPerAge: 500, maxText: 300, maxComment: 100, maxComments: 50,
  postGapMs: 60 * 1000, commentGapMs: 10 * 1000, reportsToHide: 3,
};
const REQ = { maxMsg: 50, gapMs: 10 * 1000, maxPendingSent: 10, maxPerPost: 50, ttlMs: 3 * 24 * 60 * 60 * 1000 };
const ROOM = { minTitle: 2, maxTitle: 30, minMax: 2, maxMax: 4, createGapMs: 60 * 1000, maxPerAge: 200 };
const LIST_LIMIT = 100; // 게시판 목록은 최신 100개까지만 (전송량 절약)

// =====================================================
//  서버
// =====================================================
const app = express();
app.use(compression()); // 화면 파일을 압축해서 보내 전송량(대역폭)을 아낀다
app.use(express.static(path.join(__dirname, "public")));
app.get("/healthz", (_req, res) => res.send("ok"));

const server = http.createServer(app);
const io = new Server(server, {
  transports: ["websocket"], // 서버 1대 운영 기준 (sticky session 불필요)
  maxHttpBufferSize: 1e4,
  pingInterval: 20000,
  pingTimeout: 30000, // 불안정한 모바일 네트워크에서 잘못 끊김 처리되지 않도록 넉넉하게
});

// =====================================================
//  상태 (전부 메모리. 서버를 재시작하면 사라져요)
// =====================================================
const queue = new Map(); // cid -> 랜덤 매칭 대기 { cid, sid, tags, any, age, sameAge, nonfes, mode, since }
const rooms = new Map(); // roomId -> 방
const cidRoom = new Map(); // cid -> roomId
const cidSockets = new Map(); // cid -> Set(socketId)
const cidIp = new Map(); // cid -> ip
const met = new Map(); // cid -> Map(cid -> 만난 시각)
const recent = new Map(); // cid -> { with, at }  (직전 1:1 상대)
const blocks = new Map(); // cid -> Set(cid)
const pairWait = new Map(); // "a:b" -> { cid, sid, at, kind, requestId }
const reportsAgainst = new Map(); // cid -> Set(신고한 cid)
const bans = new Map(); // ip -> 차단 해제 시각
const posts = []; // 사람 찾기 글
const fposts = []; // 친구 구함 글
const requests = []; // 채팅 신청
const lastAction = new Map();
const ver = { lost: 1, friends: 1, rooms: 1 }; // 게시판 변경 번호: 안 바뀌었으면 목록을 다시 안 보내서 전송량 절약
let nextId = 1;

// =====================================================
//  도우미
// =====================================================
const isAge = (a) => a === "minor" || a === "adult";
const reply = (cb, data) => typeof cb === "function" && cb(data);
const err = (cb, msg) => reply(cb, { error: msg });

function getIp(socket) {
  const xff = socket.handshake.headers["x-forwarded-for"];
  if (xff) return String(xff).split(",")[0].trim();
  return socket.handshake.address;
}
function cleanTags(input) {
  const arr = Array.isArray(input) ? input : [];
  const uniq = [...new Set(arr.filter((t) => typeof t === "string" && VALID.has(t)))];
  const any = uniq.includes(ALL) || uniq.length === 0;
  const tags = uniq.filter((t) => t !== ALL).slice(0, MAX_TAGS);
  return { tags: new Set(any ? [] : tags), any };
}
const maskPhone = (t) => t.replace(/01[016789][-.\s]?\d{3,4}[-.\s]?\d{4}/g, "***-****-****");
// 공개되는 글(게시판·방 제목)은 링크·아이디도 가린다
const maskPublic = (t) =>
  maskPhone(t).replace(/https?:\/\/\S+|www\.\S+/gi, "(링크 삭제됨)").replace(/@[A-Za-z0-9._]{3,}/g, "@****");
const sanitizeMessage = (text) => (typeof text === "string" ? maskPhone(text.trim().slice(0, MAX_MSG_LEN)) : "");

function allow(key, kind, gapMs) {
  const k = kind + ":" + key;
  const now = Date.now();
  if (now - (lastAction.get(k) || 0) < gapMs) return false;
  lastAction.set(k, now);
  return true;
}
const socketsOf = (cid) => [...(cidSockets.get(cid) || [])].map((id) => io.sockets.sockets.get(id)).filter(Boolean);
function emitToCid(cid, event, data) {
  for (const s of socketsOf(cid)) s.emit(event, data);
}
const isBlocked = (a, b) => (blocks.get(a) && blocks.get(a).has(b)) || (blocks.get(b) && blocks.get(b).has(a));
function noteMet(a, b) {
  const now = Date.now();
  if (!met.has(a)) met.set(a, new Map());
  if (!met.has(b)) met.set(b, new Map());
  met.get(a).set(b, now);
  met.get(b).set(a, now);
}
const metRecently = (a, b) => {
  const t = met.get(a) && met.get(a).get(b);
  return !!t && Date.now() - t < MET_MS;
};
function rememberRecent(a, b) {
  const at = Date.now();
  recent.set(a, { with: b, at });
  recent.set(b, { with: a, at });
}
function requireConsent(socket, cb) {
  if (socket.data.consent) return true;
  socket.emit("need_consent");
  err(cb, "이용 동의가 필요해요");
  return false;
}

// =====================================================
//  방(room): 1:1(random·friend), 랜덤 그룹(group), 게시판 그룹 채팅(open)
// =====================================================
function newRoom({ kind, title = "", max = 2, age = null, nonfes = false }) {
  const room = {
    id: crypto.randomBytes(6).toString("hex"),
    kind, title, max, age, nonfes,
    members: new Map(), // cid -> { label, sid, online, timer, pending }
    seq: 0, created: Date.now(), nextLabel: 1,
  };
  rooms.set(room.id, room);
  return room;
}
function addMember(room, cid, socket) {
  room.members.set(cid, { label: room.nextLabel++, sid: socket.id, online: true, timer: null, pending: [] });
  cidRoom.set(cid, room.id);
}
const memberSocket = (m) => (m.sid ? io.sockets.sockets.get(m.sid) : null);
const membersView = (room) => [...room.members.values()].map((m) => ({ label: m.label, online: m.online }));
function sendEnter(room, cid, extra = {}) {
  const m = room.members.get(cid);
  const s = m && memberSocket(m);
  if (!s) return;
  s.emit("room:enter", {
    id: room.id, kind: room.kind, title: room.title, max: room.max,
    you: m.label, members: membersView(room), ...extra,
  });
}
function broadcast(room, event, data) {
  for (const m of room.members.values()) {
    const s = m.online && memberSocket(m);
    if (s) s.emit(event, data);
  }
}
const pushState = (room) => broadcast(room, "room:update", { members: membersView(room) });
if (false) pushState; // (아래에서 사용)

function queuePending(m, payload) {
  if (m.pending.length < PENDING_MAX && !m.pending.some((p) => p.seq === payload.seq)) m.pending.push(payload);
}
// 메시지 전달: 상대의 확인(ack)이 없거나 연결이 끊겨 있으면 잠깐 보관했다가 돌아오면 전달하고 지운다
function deliver(room, fromCid, text) {
  const from = room.members.get(fromCid);
  const payload = { seq: ++room.seq, from: from.label, text };
  for (const [cid, m] of room.members) {
    if (cid === fromCid) continue;
    const s = m.online && memberSocket(m);
    if (!s) { queuePending(m, payload); continue; }
    s.timeout(5000).emit("room:msg", payload, (e) => {
      if (e && room.members.get(cid) === m) queuePending(m, payload);
    });
  }
}

function removeMember(room, cid, { dropped = false } = {}) {
  const m = room.members.get(cid);
  if (!m) return;
  clearTimeout(m.timer);
  room.members.delete(cid);
  if (cidRoom.get(cid) === room.id) cidRoom.delete(cid);

  if (room.kind === "random" || room.kind === "friend") {
    // 1:1 방은 한 명이 나가면 끝
    for (const [ocid, om] of room.members) {
      clearTimeout(om.timer);
      cidRoom.delete(ocid);
      rememberRecent(cid, ocid);
      const s = memberSocket(om);
      if (s) s.emit("room:closed", { dropped });
    }
    room.members.clear();
    rooms.delete(room.id);
    return;
  }
  // 그룹(랜덤·게시판): 남은 사람들은 계속 대화
  broadcast(room, "room:left", { label: m.label, dropped });
  pushState(room);
  if (!room.members.size) rooms.delete(room.id);
  if (room.kind === "open") ver.rooms++;
}

// 나가기 / 다음 상대 / 취소: 대기열, 상대 기다리기, 방에서 모두 빠진다
function leaveAll(cid, opts) {
  queue.delete(cid);
  for (const [k, w] of pairWait) if (w.cid === cid) pairWait.delete(k);
  const room = rooms.get(cidRoom.get(cid));
  if (room) removeMember(room, cid, opts);
}

// 연결이 끊겼을 때: 바로 내보내지 않고 GRACE_MS 동안 자리를 지켜 준다
function onDisconnect(socket, reason) {
  const cid = socket.data.cid;
  const set = cidSockets.get(cid);
  if (set) {
    set.delete(socket.id);
    if (!set.size) cidSockets.delete(cid);
  }
  const q = queue.get(cid);
  if (q && q.sid === socket.id) queue.delete(cid);
  for (const [k, w] of pairWait) if (w.cid === cid && w.sid === socket.id) pairWait.delete(k);

  const room = rooms.get(cidRoom.get(cid));
  const m = room && room.members.get(cid);
  if (!m || m.sid !== socket.id) return; // 이미 다른 탭/새 연결이 이어받은 경우
  const transient = ["transport close", "ping timeout", "transport error"].includes(reason);
  if (!transient) return removeMember(room, cid, { dropped: false });
  m.online = false;
  m.sid = null;
  pushState(room);
  m.timer = setTimeout(() => removeMember(room, cid, { dropped: true }), GRACE_MS);
}

function startPairRoom(kind, a, b, common = []) {
  const room = newRoom({ kind, max: 2 });
  addMember(room, a.cid, a.socket);
  addMember(room, b.cid, b.socket);
  noteMet(a.cid, b.cid);
  sendEnter(room, a.cid, { common });
  sendEnter(room, b.cid, { common });
}

// =====================================================
//  랜덤 매칭 (1:1 / 3명 그룹)
// =====================================================
function ageOk(a, b) {
  if (a.age === b.age) return true;
  if (FORCE_MINORS_SEPARATE) return false;
  return !(a.sameAge || b.sameAge);
}
function compat(a, b) {
  return (
    a.cid !== b.cid && a.mode === b.mode && a.nonfes === b.nonfes && // 논페스는 체크한 사람끼리만
    ageOk(a, b) && !isBlocked(a.cid, b.cid) && !metRecently(a.cid, b.cid)
  );
}
// 겹치는 최애가 많을수록 높고, 같으면 최애 목록이 더 비슷한(자카드) 쪽이 높다. All 은 누구와도 가능(낮은 점수)
function tagScore(a, b) {
  let overlap = 0;
  for (const t of a.tags) if (b.tags.has(t)) overlap++;
  if (overlap > 0) {
    const union = a.tags.size + b.tags.size - overlap;
    return 1000 + overlap * 100 + Math.round((overlap / union) * 99);
  }
  return a.any || b.any ? 1 : 0;
}
function candidates(me, allowAny) {
  const out = [];
  for (const w of queue.values()) {
    if (!compat(me, w)) continue;
    const s = tagScore(me, w);
    if (s > 0 || allowAny) out.push({ w, s });
  }
  out.sort((x, y) => y.s - x.s || x.w.since - y.w.since);
  return out;
}
function pickGroup(me, allowAny) {
  const c = candidates(me, allowAny).slice(0, 15);
  let best = null;
  let bestScore = -1;
  for (let i = 0; i < c.length; i++) {
    for (let j = i + 1; j < c.length; j++) {
      if (!compat(c[i].w, c[j].w)) continue;
      const s = c[i].s + c[j].s + tagScore(c[i].w, c[j].w);
      if (s > bestScore) { bestScore = s; best = [c[i].w, c[j].w]; }
    }
  }
  return best;
}
const entrySocket = (e) => io.sockets.sockets.get(e.sid);

function makePair(a, b) {
  const sa = entrySocket(a);
  const sb = entrySocket(b);
  queue.delete(a.cid);
  queue.delete(b.cid);
  if (!sa || !sb) return;
  const common = [...a.tags].filter((t) => b.tags.has(t));
  startPairRoom("random", { cid: a.cid, socket: sa }, { cid: b.cid, socket: sb }, common);
}
function makeGroup(entries) {
  const socks = entries.map(entrySocket);
  entries.forEach((e) => queue.delete(e.cid));
  if (socks.some((s) => !s)) return;
  const room = newRoom({ kind: "group", max: GROUP_SIZE, age: null, nonfes: entries[0].nonfes });
  entries.forEach((e, i) => addMember(room, e.cid, socks[i]));
  for (let i = 0; i < entries.length; i++) for (let j = i + 1; j < entries.length; j++) noteMet(entries[i].cid, entries[j].cid);
  entries.forEach((e) => sendEnter(room, e.cid, { common: [] }));
}
function enqueue(me) {
  if (me.mode === 1) {
    const c = candidates(me, false)[0];
    if (c) return makePair(me, c.w);
  } else {
    const g = pickGroup(me, false);
    if (g) return makeGroup([me, ...g]);
  }
  queue.set(me.cid, me);
}

// 오래 기다린 사람은 최애가 달라도 연결 (연령·논페스 조건은 그대로 지킨다) + 그룹 대기 인원 안내 + 오래된 "상대 기다리기" 정리
setInterval(() => {
  const now = Date.now();
  const list = [...queue.values()].sort((x, y) => x.since - y.since);
  for (const e of list) {
    if (!queue.has(e.cid)) continue;
    if (now - e.since >= FALLBACK_MS) {
      if (e.mode === 1) {
        const c = candidates(e, true)[0];
        if (c) { makePair(e, c.w); continue; }
      } else {
        const g = pickGroup(e, true);
        if (g) { makeGroup([e, ...g]); continue; }
      }
    }
    if (e.mode === GROUP_SIZE) {
      const have = Math.min(GROUP_SIZE, 1 + candidates(e, true).length);
      if (have !== e.have) {
        e.have = have;
        const s = entrySocket(e);
        if (s) s.emit("waiting", { group: true, have, need: GROUP_SIZE });
      }
    }
  }
  for (const [k, w] of pairWait) {
    if (now - w.at > PAIR_WAIT_MS) {
      pairWait.delete(k);
      emitToCid(w.cid, "pair:expired", {});
    }
  }
}, 2000);

// 접속자 수는 30초마다 한 번만 방송 (접속자가 많을수록 전송량이 곱해지므로 드물게)
setInterval(() => io.emit("online", io.engine.clientsCount), 30000);

// =====================================================
//  게시판: 사람 찾기(board) / 친구 구함(friend)
// =====================================================
const BOARDS = {
  board: {
    arr: posts, conf: BOARD, ver: "lost", src: "lost",
    sort: (a, b) => b.slotTs - a.slotTs || b.at - a.at,
    build(p, now) { // 튕긴 시각을 10분 단위로 분류
      const dropped = Number(p.droppedAt);
      if (!Number.isFinite(dropped) || dropped > now + 60000 || dropped < now - BOARD.ttlMs) {
        return { error: "튕긴 시각은 최근 24시간 안으로 골라 주세요" };
      }
      return { slotTs: Math.floor(Math.min(dropped, now) / BOARD.slotMs) * BOARD.slotMs };
    },
    view: (p) => ({ slotTs: p.slotTs }),
  },
  friend: {
    arr: fposts, conf: FRIEND, ver: "friends", src: "friend",
    sort: (a, b) => b.at - a.at,
    build: () => ({}),
    view: () => ({}),
  },
};

function registerBoards(socket, ip) {
  const me = () => socket.data.cid;
  for (const [prefix, B] of Object.entries(BOARDS)) {
    const view = (p) => {
      const mine = requests.find((r) => r.src === B.src && r.postId === p.id && r.fromCid === me());
      return {
        id: p.id, tags: p.tags, text: p.text, at: p.at,
        mine: p.ownerCid === me(),
        requested: mine ? mine.status : null,
        comments: p.comments.map((c) => ({ id: c.id, text: c.text, at: c.at, author: c.cid === p.ownerCid })),
        ...B.view(p),
      };
    };

    socket.on(`${prefix}:list`, (p, cb) => {
      if (!p || !isAge(p.age)) return err(cb, "연령대를 선택해 주세요");
      if (p.ver === ver[B.ver]) return reply(cb, { ver: ver[B.ver], unchanged: true }); // 안 바뀌었으면 아주 작은 응답만
      const list = B.arr.filter((x) => x.age === p.age).sort(B.sort).slice(0, LIST_LIMIT).map(view);
      reply(cb, { ver: ver[B.ver], posts: list });
    });

    socket.on(`${prefix}:post`, (p, cb) => {
      if (!requireConsent(socket, cb)) return;
      if (!p || !isAge(p.age)) return err(cb, "연령대를 선택해 주세요");
      const text = maskPublic(String(p.text || "").trim().slice(0, B.conf.maxText));
      if (text.length < 2) return err(cb, "내용을 2자 이상 적어 주세요");
      const now = Date.now();
      const extra = B.build(p, now);
      if (extra.error) return err(cb, extra.error);
      if (!allow(ip, prefix + "post", B.conf.postGapMs)) return err(cb, "글은 1분에 한 번만 올릴 수 있어요");
      const tags = [...new Set((Array.isArray(p.tags) ? p.tags : []).filter((t) => MEMBERS.includes(t)))].slice(0, MAX_TAGS);
      const post = { id: nextId++, age: p.age, ownerCid: me(), text, tags, at: now, reports: new Set(), comments: [], ...extra };
      B.arr.unshift(post);
      let count = 0;
      for (let i = 0; i < B.arr.length; i++) {
        if (B.arr[i].age === post.age && ++count > B.conf.maxPerAge) { B.arr.splice(i, 1); i--; }
      }
      ver[B.ver]++;
      reply(cb, { ok: true });
    });

    socket.on(`${prefix}:comment`, (p, cb) => {
      if (!requireConsent(socket, cb)) return;
      const post = p && B.arr.find((x) => x.id === p.postId);
      if (!post || post.age !== p.age) return err(cb, "글을 찾을 수 없어요");
      const text = maskPublic(String(p.text || "").trim().slice(0, B.conf.maxComment));
      if (!text) return err(cb, "내용을 입력해 주세요");
      if (post.comments.length >= B.conf.maxComments) return err(cb, "댓글이 가득 찼어요");
      if (!allow(ip, prefix + "comment", B.conf.commentGapMs)) return err(cb, "조금 있다가 다시 써 주세요");
      post.comments.push({ id: nextId++, text, at: Date.now(), cid: me() });
      ver[B.ver]++;
      reply(cb, { ok: true });
    });

    socket.on(`${prefix}:delete`, (p, cb) => {
      const i = p ? B.arr.findIndex((x) => x.id === p.postId && x.ownerCid === me()) : -1;
      if (i === -1) return err(cb, "삭제할 수 없어요");
      B.arr.splice(i, 1);
      ver[B.ver]++;
      reply(cb, { ok: true });
    });

    socket.on(`${prefix}:report`, (p, cb) => {
      const i = p ? B.arr.findIndex((x) => x.id === p.postId) : -1;
      if (i === -1) return err(cb, "글을 찾을 수 없어요");
      B.arr[i].reports.add(ip);
      if (B.arr[i].reports.size >= B.conf.reportsToHide) B.arr.splice(i, 1);
      ver[B.ver]++;
      reply(cb, { ok: true });
    });
  }
}

// =====================================================
//  채팅 신청 / 요청함 / 친구 채팅 / 직전 상대와 다시 이어가기
// =====================================================
const pairKey = (a, b) => [a, b].sort().join(":");
const boardBySrc = (src) => Object.values(BOARDS).find((b) => b.src === src);

function registerRequests(socket, ip) {
  const me = () => socket.data.cid;

  // 채팅 신청 보내기 (친구 구함 글 / 사람 찾기 글 어디서나)
  socket.on("req:send", (p, cb) => {
    if (!requireConsent(socket, cb)) return;
    const B = p && boardBySrc(p.src);
    const post = B && B.arr.find((x) => x.id === p.postId);
    if (!post || post.age !== p.age) return err(cb, "글을 찾을 수 없어요");
    if (post.ownerCid === me()) return err(cb, "내 글에는 신청할 수 없어요");
    const message = maskPublic(String(p.message || "").trim().slice(0, REQ.maxMsg));
    if (!message) return err(cb, "신청 메시지를 적어 주세요");
    if (isBlocked(me(), post.ownerCid)) return err(cb, "신청할 수 없어요");
    if (requests.some((r) => r.src === B.src && r.postId === post.id && r.fromCid === me())) return err(cb, "이미 신청했어요");
    if (requests.filter((r) => r.src === B.src && r.postId === post.id).length >= REQ.maxPerPost) return err(cb, "이 글은 신청이 가득 찼어요");
    if (requests.filter((r) => r.fromCid === me() && r.status === "pending").length >= REQ.maxPendingSent) {
      return err(cb, "답을 기다리는 신청이 너무 많아요");
    }
    if (!allow(ip, "req", REQ.gapMs)) return err(cb, "조금 있다가 다시 보내 주세요");
    requests.unshift({
      id: nextId++, src: B.src, postId: post.id, postText: post.text.slice(0, 60),
      fromCid: me(), toCid: post.ownerCid, message, status: "pending", at: Date.now(),
    });
    ver[B.ver]++;
    emitToCid(post.ownerCid, "req:new", {});
    reply(cb, { ok: true });
  });

  // 요청함: 받은 신청 + 보낸 신청
  socket.on("req:list", (_p, cb) => {
    const view = (r) => ({
      id: r.id, src: r.src, postText: r.postText, message: r.message, at: r.at, status: r.status,
      waiting: r.status === "accepted" && pairWait.has(pairKey(r.fromCid, r.toCid)),
    });
    reply(cb, {
      received: requests.filter((r) => r.toCid === me()).map(view),
      sent: requests.filter((r) => r.fromCid === me()).map(view),
    });
  });

  socket.on("req:answer", (p, cb) => {
    const r = p && requests.find((x) => x.id === p.requestId && x.toCid === me());
    if (!r || r.status !== "pending") return err(cb, "처리할 수 없는 신청이에요");
    r.status = p.accept ? "accepted" : "declined";
    const B = boardBySrc(r.src);
    if (B) ver[B.ver]++;
    emitToCid(r.fromCid, "req:update", { status: r.status });
    reply(cb, { ok: true });
  });

  // 직전 상대와 다시 이어갈 수 있는지
  socket.on("rejoin:info", (_p, cb) => {
    const rc = recent.get(me());
    const ok = rc && Date.now() - rc.at < RECENT_TTL_MS && !isBlocked(me(), rc.with);
    reply(cb, ok ? { available: true, minutes: Math.floor((Date.now() - rc.at) / 60000) } : { available: false });
  });

  // 1:1 연결 시작: { requestId } = 수락된 신청의 친구 채팅, 그 외 = 직전 상대와 다시 이어가기.
  // 한쪽이 먼저 들어가 기다리면 상대에게 초대가 가고, 상대가 들어오면 바로 연결된다.
  socket.on("pair:start", (p, cb) => {
    if (!requireConsent(socket, cb)) return;
    let other;
    let kind = "rejoin";
    let requestId = null;
    if (p && p.requestId) {
      const r = requests.find((x) => x.id === p.requestId);
      if (!r || r.status !== "accepted" || (r.fromCid !== me() && r.toCid !== me())) return err(cb, "채팅을 시작할 수 없어요");
      other = r.fromCid === me() ? r.toCid : r.fromCid;
      kind = "friend";
      requestId = r.id;
    } else {
      const rc = recent.get(me());
      if (!rc || Date.now() - rc.at > RECENT_TTL_MS) return err(cb, "다시 이어갈 수 있는 상대가 없어요");
      other = rc.with;
    }
    if (isBlocked(me(), other)) return err(cb, "연결할 수 없어요");
    leaveAll(me()); // 지금 하던 채팅/검색은 정리
    if (cidRoom.has(other)) return err(cb, "상대가 다른 채팅 중이에요");
    const key = pairKey(me(), other);
    const w = pairWait.get(key);
    const ws = w && w.cid === other && w.sid && io.sockets.sockets.get(w.sid);
    if (ws) {
      pairWait.delete(key);
      startPairRoom("friend", { cid: other, socket: ws }, { cid: me(), socket }, []);
      return reply(cb, { ok: true });
    }
    pairWait.set(key, { cid: me(), sid: socket.id, at: Date.now(), kind, requestId });
    if (allow(key, "invite", 30 * 1000)) emitToCid(other, "pair:invite", { kind, requestId });
    socket.emit("waiting", { pair: true });
    reply(cb, { ok: true, waiting: true });
  });

  // 초대 배너의 "차단": 이 상대와는 다시 연결되지 않는다
  socket.on("block", (p, cb) => {
    let other = null;
    if (p && p.requestId) {
      const r = requests.find((x) => x.id === p.requestId && (x.fromCid === me() || x.toCid === me()));
      if (r) other = r.fromCid === me() ? r.toCid : r.fromCid;
    } else if (recent.get(me())) other = recent.get(me()).with;
    if (!other) return err(cb, "차단할 상대를 찾지 못했어요");
    if (!blocks.has(me())) blocks.set(me(), new Set());
    blocks.get(me()).add(other);
    pairWait.delete(pairKey(me(), other));
    reply(cb, { ok: true });
  });
}

// =====================================================
//  게시판 그룹 채팅 (방 제목, 최대 4명)
// =====================================================
function registerRooms(socket, ip) {
  const me = () => socket.data.cid;

  socket.on("rooms:list", (p, cb) => {
    const myAge = p && isAge(p.age) ? p.age : null;
    if (FORCE_MINORS_SEPARATE && !myAge) return err(cb, "연령대를 먼저 선택해 주세요");
    if (p && p.ver === ver.rooms && !FORCE_MINORS_SEPARATE) return reply(cb, { ver: ver.rooms, unchanged: true });
    const list = [...rooms.values()]
      .filter((r) => r.kind === "open" && (r.age === null || r.age === myAge))
      .sort((a, b) => b.created - a.created)
      .slice(0, LIST_LIMIT)
      .map((r) => ({ id: r.id, title: r.title, count: r.members.size, max: r.max, sameAge: r.age !== null }));
    reply(cb, { ver: ver.rooms, rooms: list });
  });

  socket.on("room:create", (p, cb) => {
    if (!requireConsent(socket, cb)) return;
    if (!p) return err(cb, "잘못된 요청이에요");
    if (FORCE_MINORS_SEPARATE && !isAge(p.age)) return err(cb, "연령대를 먼저 선택해 주세요");
    const title = maskPublic(String(p.title || "").trim().slice(0, ROOM.maxTitle));
    if (title.length < ROOM.minTitle) return err(cb, "방 제목을 2자 이상 적어 주세요");
    const max = Math.min(ROOM.maxMax, Math.max(ROOM.minMax, Number(p.max) || ROOM.maxMax));
    const open = [...rooms.values()].filter((r) => r.kind === "open").length;
    if (open >= ROOM.maxPerAge * 2) return err(cb, "지금은 방이 너무 많아요. 잠시 후에 다시 만들어 주세요");
    if (!allow(ip, "roomcreate", ROOM.createGapMs)) return err(cb, "방은 1분에 하나만 만들 수 있어요");
    leaveAll(me());
    const room = newRoom({ kind: "open", title, max, age: FORCE_MINORS_SEPARATE ? p.age : null, nonfes: false });
    addMember(room, me(), socket);
    ver.rooms++;
    sendEnter(room, me(), {});
    reply(cb, { ok: true });
  });

  socket.on("room:join", (p, cb) => {
    if (!requireConsent(socket, cb)) return;
    const room = p && rooms.get(p.roomId);
    if (!room || room.kind !== "open") return err(cb, "방을 찾을 수 없어요");
    if (room.age !== null && room.age !== p.age) return err(cb, "입장할 수 없는 방이에요");
    if (room.members.has(me())) return err(cb, "이미 들어와 있어요");
    if (room.members.size >= room.max) return err(cb, "방이 가득 찼어요");
    leaveAll(me());
    addMember(room, me(), socket);
    ver.rooms++;
    broadcast(room, "room:joined", { label: room.members.get(me()).label });
    sendEnter(room, me(), {});
    pushState(room);
    reply(cb, { ok: true });
  });
}

// =====================================================
//  접속
// =====================================================
io.on("connection", (socket) => {
  const ip = getIp(socket);
  const given = socket.handshake.auth && socket.handshake.auth.cid;
  const cid = /^[a-f0-9]{32}$/.test(given || "") ? given : crypto.randomBytes(16).toString("hex"); // 브라우저가 만든 익명 ID
  socket.data = { cid, ip, consent: false, stamps: [] };
  cidIp.set(cid, ip);
  if (!cidSockets.has(cid)) cidSockets.set(cid, new Set());
  cidSockets.get(cid).add(socket.id);

  socket.on("disconnect", (reason) => onDisconnect(socket, reason));

  const until = bans.get(ip);
  if (until && until > Date.now()) {
    socket.emit("banned");
    return socket.disconnect(true);
  }
  socket.emit("online", io.engine.clientsCount);

  socket.on("consent", (v) => { socket.data.consent = v === CONSENT_VERSION; });

  registerBoards(socket, ip);
  registerRequests(socket, ip);
  registerRooms(socket, ip);

  // 랜덤 매칭 시작
  socket.on("join", (p) => {
    if (!requireConsent(socket)) return;
    leaveAll(cid);
    const age = p && p.age;
    if (!isAge(age)) return socket.emit("need_age");
    const { tags, any } = cleanTags(p.tags);
    const entry = {
      cid, sid: socket.id, tags, any, age,
      sameAge: !!p.sameAge, nonfes: !!p.nonfes,
      mode: Number(p.mode) === GROUP_SIZE ? GROUP_SIZE : 1,
      since: Date.now(), have: 0,
    };
    enqueue(entry);
    if (queue.has(cid)) socket.emit("waiting", entry.mode === GROUP_SIZE ? { group: true, have: 1, need: GROUP_SIZE } : { any });
  });

  // 연결이 끊겼다 돌아왔을 때 하던 대화로 복귀
  socket.on("resume", (p) => {
    const room = rooms.get(cidRoom.get(cid));
    const m = room && room.members.get(cid);
    if (!m || !p || p.roomId !== room.id) return socket.emit("room:gone");
    clearTimeout(m.timer);
    m.timer = null;
    m.sid = socket.id;
    m.online = true;
    const missed = m.pending.splice(0); // 끊겨 있는 동안 온 메시지 (전달하고 바로 삭제)
    sendEnter(room, cid, { resume: true, missed });
    pushState(room);
  });

  socket.on("msg", (text) => {
    const room = rooms.get(cidRoom.get(cid));
    if (!room || !room.members.get(cid)) return;
    const now = Date.now();
    socket.data.stamps = socket.data.stamps.filter((t) => now - t < RATE_LIMIT.windowMs);
    if (socket.data.stamps.length >= RATE_LIMIT.count) return socket.emit("slow_down");
    socket.data.stamps.push(now);
    const clean = sanitizeMessage(text);
    if (clean) deliver(room, cid, clean);
  });

  // 신고: 1:1은 상대, 그룹은 { label } 로 지정
  socket.on("report", (p) => {
    const room = rooms.get(cidRoom.get(cid));
    if (!room) return;
    let target = null;
    for (const [tcid, m] of room.members) {
      if (tcid === cid) continue;
      if (room.members.size === 2 || (p && Number(p.label) === m.label)) target = tcid;
    }
    if (!target) return;
    if (!reportsAgainst.has(target)) reportsAgainst.set(target, new Set());
    reportsAgainst.get(target).add(cid);
    if (reportsAgainst.get(target).size >= REPORTS_TO_BAN) {
      const tip = cidIp.get(target);
      if (tip) bans.set(tip, Date.now() + BAN_MS);
      emitToCid(target, "banned", {});
      leaveAll(target);
      for (const s of socketsOf(target)) s.disconnect(true);
    }
  });

  socket.on("leave", () => leaveAll(cid));
});

// 주기적 청소
setInterval(() => {
  const now = Date.now();
  for (const [ip, until] of bans) if (until <= now) bans.delete(ip);
  for (const [arr, ttl] of [[posts, BOARD.ttlMs], [fposts, FRIEND.ttlMs]]) {
    for (let i = arr.length - 1; i >= 0; i--) if (now - arr[i].at > ttl) arr.splice(i, 1);
  }
  for (let i = requests.length - 1; i >= 0; i--) if (now - requests[i].at > REQ.ttlMs) requests.splice(i, 1);
  for (const [cid, rc] of recent) if (now - rc.at > RECENT_TTL_MS) recent.delete(cid);
  for (const [cid, mm] of met) {
    for (const [o, t] of mm) if (now - t > MET_MS) mm.delete(o);
    if (!mm.size) met.delete(cid);
  }
  for (const [k, t] of lastAction) if (now - t > 10 * 60 * 1000) lastAction.delete(k);
  ver.lost++; ver.friends++; // 만료로 글이 사라졌을 수 있으니 목록 번호를 올려 둔다
}, 60 * 1000);

server.listen(PORT, () => console.log(`listening on :${PORT}`));
