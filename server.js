const path = require("path");
const http = require("http");
const crypto = require("crypto");
const express = require("express");
const { Server } = require("socket.io");

// ---------- 설정 ----------
const PORT = process.env.PORT || 3000;
const MEMBERS = ["성호", "리우", "명재현", "태산", "이한", "운학"];
const ALL = "All";
const VALID = new Set([...MEMBERS, ALL]);
const MAX_TAGS = 3;
const FALLBACK_MS = 8000; // 이 시간 동안 조건에 맞는 상대를 못 찾으면 (연령 조건만 지키고) 아무나 연결
const MAX_MSG_LEN = 300;
const RATE_LIMIT = { count: 6, windowMs: 3000 }; // 3초에 6개까지
const REPORTS_TO_BAN = 3; // 서로 다른 3명에게 신고당하면
const BAN_MS = 30 * 60 * 1000; // 30분 차단

// true 로 바꾸면 "같은 연령대끼리만 연결"을 고르지 않아도
// 미성년자는 항상 미성년자끼리만, 성인은 성인끼리만 연결돼요.
const FORCE_MINORS_SEPARATE = false;

// 사람 찾기 게시판 (서버 메모리에만 보관, 서버를 재시작하면 사라져요)
const BOARD = {
  ttlMs: 24 * 60 * 60 * 1000, // 24시간 뒤 자동 삭제
  maxPerAge: 300, // 연령대별 최대 글 수
  maxText: 200,
  maxComment: 100,
  maxComments: 50, // 글 하나당 댓글 수
  postGapMs: 60 * 1000, // 글쓰기 간격
  commentGapMs: 10 * 1000, // 댓글 간격
  reportsToHide: 3,
  slotMs: 10 * 60 * 1000, // 튕긴 시각 분류 단위 (10분)
};

// ---------- 서버 ----------
const app = express();
app.use(express.static(path.join(__dirname, "public")));
app.get("/healthz", (_req, res) => res.send("ok"));

const server = http.createServer(app);
const io = new Server(server, {
  transports: ["websocket"], // 서버 1대 운영 기준 (sticky session 불필요)
  maxHttpBufferSize: 1e4,
});

// ---------- 상태 (전부 메모리) ----------
const waiting = new Map(); // socketId -> { socket, tags:Set, any, age, sameAge, since }
const bans = new Map(); // ip -> 차단 해제 시각
const posts = []; // 게시판 글 (최신이 앞)
const lastAction = new Map(); // "종류:ip" -> 마지막 시각
let nextId = 1;

// 친구 구함 게시판 / 채팅 신청 (서버 메모리에만 보관, 서버를 재시작하면 사라져요)
const FRIEND = {
  ttlMs: 3 * 24 * 60 * 60 * 1000, // 글과 신청은 3일 뒤 자동 삭제
  maxPerAge: 500,
  maxText: 300,
  maxComment: 100,
  maxComments: 50,
  maxMsg: 50, // 채팅 신청 메시지
  postGapMs: 60 * 1000,
  commentGapMs: 10 * 1000,
  reqGapMs: 10 * 1000,
  maxPendingSent: 10, // 답을 못 받은 신청은 한 사람당 10개까지
  maxReqPerPost: 50,
  reportsToHide: 3,
};
const fposts = []; // 친구 구함 글 (최신이 앞)
const requests = []; // 채팅 신청 (최신이 앞)
const cidSockets = new Map(); // 익명 ID -> 접속 중인 소켓들
const dmPending = new Map(); // 신청 id -> 먼저 들어와 기다리는 소켓 id

function emitToCid(cid, event, data) {
  const set = cidSockets.get(cid);
  if (set) for (const id of set) io.sockets.sockets.get(id)?.emit(event, data);
}

function getIp(socket) {
  const xff = socket.handshake.headers["x-forwarded-for"];
  if (xff) return String(xff).split(",")[0].trim();
  return socket.handshake.address;
}

const isAge = (a) => a === "minor" || a === "adult";

function cleanTags(input) {
  const arr = Array.isArray(input) ? input : [];
  const uniq = [...new Set(arr.filter((t) => typeof t === "string" && VALID.has(t)))];
  const any = uniq.includes(ALL) || uniq.length === 0;
  const tags = uniq.filter((t) => t !== ALL).slice(0, MAX_TAGS);
  return { tags: new Set(any ? [] : tags), any };
}

function maskPhone(t) {
  return t.replace(/01[016789][-.\s]?\d{3,4}[-.\s]?\d{4}/g, "***-****-****");
}
// 게시판은 모두에게 공개되므로 링크·아이디도 가린다
function maskPublic(t) {
  return maskPhone(t)
    .replace(/https?:\/\/\S+|www\.\S+/gi, "(링크 삭제됨)")
    .replace(/@[A-Za-z0-9._]{3,}/g, "@****");
}

function sanitizeMessage(text) {
  if (typeof text !== "string") return "";
  return maskPhone(text.trim().slice(0, MAX_MSG_LEN));
}

function partnerOf(socket) {
  const id = socket.data.partnerId;
  return id ? io.sockets.sockets.get(id) : null;
}

function leave(socket) {
  if (socket.data.dmWait) {
    dmPending.delete(socket.data.dmWait);
    socket.data.dmWait = null;
  }
  const partner = partnerOf(socket);
  if (partner) {
    partner.data.partnerId = null;
    partner.emit("partner_left");
  }
  socket.data.partnerId = null;
  waiting.delete(socket.id);
}

function pair(a, b) {
  waiting.delete(a.socket.id);
  waiting.delete(b.socket.id);
  a.socket.data.partnerId = b.socket.id;
  b.socket.data.partnerId = a.socket.id;
  a.socket.data.lastPartner = b.socket.id;
  b.socket.data.lastPartner = a.socket.id;
  const common = [...a.tags].filter((t) => b.tags.has(t));
  a.socket.emit("matched", { common });
  b.socket.emit("matched", { common });
}

// 친구 채팅: 최애·연령 조건 없이 두 사람을 바로 연결
function pairDirect(sa, sb) {
  waiting.delete(sa.id);
  waiting.delete(sb.id);
  sa.data.partnerId = sb.id;
  sb.data.partnerId = sa.id;
  sa.data.lastPartner = sb.id;
  sb.data.lastPartner = sa.id;
  sa.emit("matched", { common: [], friend: true });
  sb.emit("matched", { common: [], friend: true });
}

// 연령 조건: 한쪽이라도 "같은 연령대끼리만"이면 연령대가 같아야 한다
function ageOk(a, b) {
  if (a.age === b.age) return true;
  if (FORCE_MINORS_SEPARATE) return false;
  return !(a.sameAge || b.sameAge);
}

// 점수: 겹치는 최애가 많을수록 높고, 같으면 최애 목록이 더 비슷한(자카드) 쪽이 높다.
// All(아무나)은 누구와도 가능하지만 낮은 점수. 연령 조건이 안 맞으면 0.
function score(me, other) {
  if (!ageOk(me, other)) return 0;
  let overlap = 0;
  for (const t of me.tags) if (other.tags.has(t)) overlap++;
  if (overlap > 0) {
    const union = me.tags.size + other.tags.size - overlap;
    return 1000 + overlap * 100 + Math.round((overlap / union) * 99);
  }
  return me.any || other.any ? 1 : 0;
}

function enqueue(me) {
  let best = null;
  let bestScore = 0;
  for (const w of waiting.values()) {
    if (w.socket.id === me.socket.id) continue;
    if (w.socket.id === me.socket.data.lastPartner) continue; // 방금 대화한 상대 제외
    const s = score(me, w);
    if (s > bestScore || (s === bestScore && s > 0 && best && w.since < best.since)) {
      best = w;
      bestScore = s;
    }
  }
  if (best && bestScore > 0) return pair(me, best);
  waiting.set(me.socket.id, me);
}

// 오래 기다린 사람은 최애가 달라도 연결 (연령 조건은 그대로 지킨다)
setInterval(() => {
  const now = Date.now();
  const list = [...waiting.values()].sort((x, y) => x.since - y.since);
  for (const e of list) {
    if (!waiting.has(e.socket.id)) continue;
    if (now - e.since < FALLBACK_MS) continue;
    const other = list.find(
      (o) =>
        o !== e &&
        waiting.has(o.socket.id) &&
        o.socket.id !== e.socket.data.lastPartner &&
        ageOk(e, o)
    );
    if (other) pair(e, other);
  }
}, 2000);

// 접속자 수는 3초마다 한 번만 방송 (접속이 몰려도 부하가 적도록)
setInterval(() => io.emit("online", io.engine.clientsCount), 3000);

// ---------- 게시판 ----------
function allow(ip, kind, gapMs) {
  const k = kind + ":" + ip;
  const now = Date.now();
  if (now - (lastAction.get(k) || 0) < gapMs) return false;
  lastAction.set(k, now);
  return true;
}

function publicPost(p) {
  return {
    id: p.id,
    slotTs: p.slotTs,
    tags: p.tags,
    text: p.text,
    at: p.at,
    comments: p.comments.map((c) => ({ id: c.id, text: c.text, at: c.at, author: c.author })),
  };
}

function registerBoard(socket, ip) {
  const reply = (cb, data) => typeof cb === "function" && cb(data);

  socket.on("board:list", (p, cb) => {
    const age = p && p.age;
    if (!isAge(age)) return reply(cb, { error: "연령대를 선택해 주세요" });
    const list = posts
      .filter((x) => x.age === age)
      .sort((a, b) => b.slotTs - a.slotTs || b.at - a.at)
      .map(publicPost);
    reply(cb, { posts: list });
  });

  socket.on("board:post", (p, cb) => {
    if (!p || !isAge(p.age)) return reply(cb, { error: "연령대를 선택해 주세요" });
    const text = maskPublic(String(p.text || "").trim().slice(0, BOARD.maxText));
    if (text.length < 2) return reply(cb, { error: "내용을 2자 이상 적어 주세요" });
    const now = Date.now();
    const dropped = Number(p.droppedAt);
    if (!Number.isFinite(dropped) || dropped > now + 60000 || dropped < now - BOARD.ttlMs) {
      return reply(cb, { error: "튕긴 시각은 최근 24시간 안으로 골라 주세요" });
    }
    if (!allow(ip, "post", BOARD.postGapMs)) {
      return reply(cb, { error: "글은 1분에 한 번만 올릴 수 있어요" });
    }
    const tags = [...new Set((Array.isArray(p.tags) ? p.tags : []).filter((t) => MEMBERS.includes(t)))].slice(0, MAX_TAGS);
    const post = {
      id: nextId++,
      age: p.age,
      slotTs: Math.floor(Math.min(dropped, now) / BOARD.slotMs) * BOARD.slotMs, // 10분 단위로 분류
      tags,
      text,
      at: now,
      token: crypto.randomBytes(8).toString("hex"),
      reports: new Set(),
      comments: [],
    };
    posts.unshift(post);
    // 연령대별 상한 초과 시 오래된 글부터 삭제
    let count = 0;
    for (let i = 0; i < posts.length; i++) {
      if (posts[i].age === post.age && ++count > BOARD.maxPerAge) {
        posts.splice(i, 1);
        i--;
      }
    }
    reply(cb, { ok: true, token: post.token, post: publicPost(post) });
  });

  socket.on("board:comment", (p, cb) => {
    const post = p && posts.find((x) => x.id === p.postId);
    if (!post || post.age !== p.age) return reply(cb, { error: "글을 찾을 수 없어요" });
    const text = maskPublic(String(p.text || "").trim().slice(0, BOARD.maxComment));
    if (!text) return reply(cb, { error: "내용을 입력해 주세요" });
    if (post.comments.length >= BOARD.maxComments) return reply(cb, { error: "댓글이 가득 찼어요" });
    if (!allow(ip, "comment", BOARD.commentGapMs)) return reply(cb, { error: "조금 있다가 다시 써 주세요" });
    post.comments.push({
      id: nextId++,
      text,
      at: Date.now(),
      author: typeof p.token === "string" && p.token === post.token,
    });
    reply(cb, { ok: true });
  });

  socket.on("board:delete", (p, cb) => {
    const i = p ? posts.findIndex((x) => x.id === p.postId && x.token === p.token) : -1;
    if (i === -1) return reply(cb, { error: "삭제할 수 없어요" });
    posts.splice(i, 1);
    reply(cb, { ok: true });
  });

  socket.on("board:report", (p, cb) => {
    const i = p ? posts.findIndex((x) => x.id === p.postId) : -1;
    if (i === -1) return reply(cb, { error: "글을 찾을 수 없어요" });
    posts[i].reports.add(ip);
    if (posts[i].reports.size >= BOARD.reportsToHide) posts.splice(i, 1);
    reply(cb, { ok: true });
  });
}

// ---------- 친구 구함 게시판 / 채팅 신청 ----------
function publicFPost(p, me) {
  const mine = requests.find((r) => r.postId === p.id && r.fromCid === me);
  return {
    id: p.id,
    tags: p.tags,
    text: p.text,
    at: p.at,
    mine: p.ownerCid === me,
    requested: mine ? mine.status : null,
    comments: p.comments.map((c) => ({ id: c.id, text: c.text, at: c.at, author: c.cid === p.ownerCid })),
  };
}

function registerFriends(socket, ip) {
  const reply = (cb, data) => typeof cb === "function" && cb(data);
  const me = () => socket.data.cid;
  const err = (cb, msg) => reply(cb, { error: msg });

  socket.on("friend:list", (p, cb) => {
    if (!p || !isAge(p.age)) return err(cb, "연령대를 선택해 주세요");
    const list = fposts
      .filter((x) => x.age === p.age)
      .sort((a, b) => b.at - a.at)
      .map((x) => publicFPost(x, me()));
    reply(cb, { posts: list });
  });

  socket.on("friend:post", (p, cb) => {
    if (!p || !isAge(p.age)) return err(cb, "연령대를 선택해 주세요");
    const text = maskPublic(String(p.text || "").trim().slice(0, FRIEND.maxText));
    if (text.length < 2) return err(cb, "내용을 2자 이상 적어 주세요");
    if (!allow(ip, "fpost", FRIEND.postGapMs)) return err(cb, "글은 1분에 한 번만 올릴 수 있어요");
    const tags = [...new Set((Array.isArray(p.tags) ? p.tags : []).filter((t) => MEMBERS.includes(t)))].slice(0, MAX_TAGS);
    const post = { id: nextId++, age: p.age, ownerCid: me(), text, tags, at: Date.now(), reports: new Set(), comments: [] };
    fposts.unshift(post);
    let count = 0;
    for (let i = 0; i < fposts.length; i++) {
      if (fposts[i].age === post.age && ++count > FRIEND.maxPerAge) {
        fposts.splice(i, 1);
        i--;
      }
    }
    reply(cb, { ok: true });
  });

  socket.on("friend:comment", (p, cb) => {
    const post = p && fposts.find((x) => x.id === p.postId);
    if (!post || post.age !== p.age) return err(cb, "글을 찾을 수 없어요");
    const text = maskPublic(String(p.text || "").trim().slice(0, FRIEND.maxComment));
    if (!text) return err(cb, "내용을 입력해 주세요");
    if (post.comments.length >= FRIEND.maxComments) return err(cb, "댓글이 가득 찼어요");
    if (!allow(ip, "fcomment", FRIEND.commentGapMs)) return err(cb, "조금 있다가 다시 써 주세요");
    post.comments.push({ id: nextId++, text, at: Date.now(), cid: me() });
    reply(cb, { ok: true });
  });

  socket.on("friend:delete", (p, cb) => {
    const i = p ? fposts.findIndex((x) => x.id === p.postId && x.ownerCid === me()) : -1;
    if (i === -1) return err(cb, "삭제할 수 없어요");
    fposts.splice(i, 1);
    reply(cb, { ok: true });
  });

  socket.on("friend:report", (p, cb) => {
    const i = p ? fposts.findIndex((x) => x.id === p.postId) : -1;
    if (i === -1) return err(cb, "글을 찾을 수 없어요");
    fposts[i].reports.add(ip);
    if (fposts[i].reports.size >= FRIEND.reportsToHide) fposts.splice(i, 1);
    reply(cb, { ok: true });
  });

  // 채팅 신청 보내기
  socket.on("req:send", (p, cb) => {
    const post = p && fposts.find((x) => x.id === p.postId);
    if (!post || post.age !== p.age) return err(cb, "글을 찾을 수 없어요");
    if (post.ownerCid === me()) return err(cb, "내 글에는 신청할 수 없어요");
    const message = maskPublic(String(p.message || "").trim().slice(0, FRIEND.maxMsg));
    if (!message) return err(cb, "신청 메시지를 적어 주세요");
    if (requests.some((r) => r.postId === post.id && r.fromCid === me())) return err(cb, "이미 신청했어요");
    if (requests.filter((r) => r.postId === post.id).length >= FRIEND.maxReqPerPost) return err(cb, "이 글은 신청이 가득 찼어요");
    if (requests.filter((r) => r.fromCid === me() && r.status === "pending").length >= FRIEND.maxPendingSent) {
      return err(cb, "답을 기다리는 신청이 너무 많아요");
    }
    if (!allow(ip, "req", FRIEND.reqGapMs)) return err(cb, "조금 있다가 다시 보내 주세요");
    requests.unshift({
      id: nextId++,
      postId: post.id,
      postText: post.text.slice(0, 60),
      fromCid: me(),
      toCid: post.ownerCid,
      message,
      status: "pending",
      at: Date.now(),
    });
    emitToCid(post.ownerCid, "req:new", {});
    reply(cb, { ok: true });
  });

  // 요청함: 받은 신청 + 보낸 신청
  socket.on("req:list", (_p, cb) => {
    const view = (r) => ({
      id: r.id,
      postText: r.postText,
      message: r.message,
      at: r.at,
      status: r.status,
      waiting: r.status === "accepted" && dmPending.has(r.id),
    });
    reply(cb, {
      received: requests.filter((r) => r.toCid === me()).map(view),
      sent: requests.filter((r) => r.fromCid === me()).map(view),
    });
  });

  // 받은 신청에 답하기
  socket.on("req:answer", (p, cb) => {
    const r = p && requests.find((x) => x.id === p.requestId && x.toCid === me());
    if (!r || r.status !== "pending") return err(cb, "처리할 수 없는 신청이에요");
    r.status = p.accept ? "accepted" : "declined";
    emitToCid(r.fromCid, "req:update", { status: r.status });
    reply(cb, { ok: true });
  });

  // 수락된 신청으로 1:1 채팅 시작. 한쪽이 먼저 들어가 기다리면 다른 쪽에 초대가 가고, 들어오면 바로 연결
  socket.on("dm:open", (p, cb) => {
    const r = p && requests.find((x) => x.id === p.requestId);
    if (!r || r.status !== "accepted" || (r.fromCid !== me() && r.toCid !== me())) {
      return err(cb, "채팅을 시작할 수 없어요");
    }
    const otherCid = r.fromCid === me() ? r.toCid : r.fromCid;
    const waitId = dmPending.get(r.id);
    const waiter = waitId && io.sockets.sockets.get(waitId);
    leave(socket);
    if (waiter && waiter.data.cid === otherCid && !waiter.data.partnerId) {
      dmPending.delete(r.id);
      waiter.data.dmWait = null;
      pairDirect(waiter, socket);
      return reply(cb, { ok: true });
    }
    socket.data.dmWait = r.id;
    dmPending.set(r.id, socket.id);
    emitToCid(otherCid, "dm:invite", { requestId: r.id });
    socket.emit("waiting", { friend: true });
    reply(cb, { ok: true, waiting: true });
  });
}

// ---------- 접속 ----------
io.on("connection", (socket) => {
  const ip = getIp(socket);
  socket.data.ip = ip;
  socket.data.partnerId = null;
  socket.data.lastPartner = null;
  socket.data.stamps = [];
  socket.data.reportedBy = new Set();

  // 익명 ID: 브라우저가 만들어 보내는 비밀 값 (이 값으로 내 글·요청함을 구분해요)
  const given = socket.handshake.auth && socket.handshake.auth.cid;
  socket.data.cid = /^[a-f0-9]{32}$/.test(given || "") ? given : crypto.randomBytes(16).toString("hex");
  if (!cidSockets.has(socket.data.cid)) cidSockets.set(socket.data.cid, new Set());
  cidSockets.get(socket.data.cid).add(socket.id);

  const until = bans.get(ip);
  if (until && until > Date.now()) {
    socket.emit("banned");
    cidSockets.get(socket.data.cid)?.delete(socket.id);
    return socket.disconnect(true);
  }

  socket.emit("online", io.engine.clientsCount);
  registerBoard(socket, ip);
  registerFriends(socket, ip);

  socket.on("join", (p) => {
    leave(socket);
    const age = p && p.age;
    if (!isAge(age)) return socket.emit("need_age");
    const { tags, any } = cleanTags(p.tags);
    enqueue({ socket, tags, any, age, sameAge: !!p.sameAge, since: Date.now() });
    if (!socket.data.partnerId) socket.emit("waiting", { any });
  });

  socket.on("msg", (text) => {
    const partner = partnerOf(socket);
    if (!partner) return;
    const now = Date.now();
    socket.data.stamps = socket.data.stamps.filter((t) => now - t < RATE_LIMIT.windowMs);
    if (socket.data.stamps.length >= RATE_LIMIT.count) return socket.emit("slow_down");
    socket.data.stamps.push(now);
    const clean = sanitizeMessage(text);
    if (!clean) return;
    partner.emit("msg", { text: clean });
  });

  socket.on("report", () => {
    const partner = partnerOf(socket);
    if (!partner) return;
    partner.data.reportedBy.add(socket.id);
    if (partner.data.reportedBy.size >= REPORTS_TO_BAN) {
      bans.set(partner.data.ip, Date.now() + BAN_MS);
      partner.emit("banned");
      partner.disconnect(true);
    }
  });

  socket.on("leave", () => leave(socket));
  socket.on("disconnect", () => {
    leave(socket);
    const set = cidSockets.get(socket.data.cid);
    if (set) {
      set.delete(socket.id);
      if (!set.size) cidSockets.delete(socket.data.cid);
    }
  });
});

// 주기적 청소: 차단 목록, 오래된 게시글, 요청 간격 기록
setInterval(() => {
  const now = Date.now();
  for (const [ip, until] of bans) if (until <= now) bans.delete(ip);
  for (let i = posts.length - 1; i >= 0; i--) if (now - posts[i].at > BOARD.ttlMs) posts.splice(i, 1);
  for (let i = fposts.length - 1; i >= 0; i--) if (now - fposts[i].at > FRIEND.ttlMs) fposts.splice(i, 1);
  for (let i = requests.length - 1; i >= 0; i--) if (now - requests[i].at > FRIEND.ttlMs) requests.splice(i, 1);
  for (const [k, t] of lastAction) if (now - t > 10 * 60 * 1000) lastAction.delete(k);
}, 60 * 1000);

server.listen(PORT, () => console.log(`listening on :${PORT}`));
