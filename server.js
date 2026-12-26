'use strict';
// Webserver zonder extra pakketten. Spelers sturen acties met POST en krijgen elke wijziging live via een open verbinding (SSE).
const http = require('http'), fs = require('fs'), path = require('path'), { randomInt } = require('crypto');
const G = (() => { const module = {};
// Spelregels. Geen netwerk hier: server.js roept act() aan en stuurt view() naar elke speler.
const { randomInt, randomUUID } = require('crypto');
const END = 6, MAX = 8, JOKER = 'J';
// Nummers van de missies, gelijk aan de lijst in public/index.html (vanaf 9: expert)
const PASS = 0, PASS_ALL = 1, NO_BET = 2, FOREHEAD = 3, EXTRA = 4, OPEN = 5, BLIND_BET = 6, REWARD = 7, SIMUL = 8,
  REVERSE = 9, SECS = 10, FIRST_LAST = 11, NO_COPY = 12, NUMBERS = 13, SWAP = 14, EXTREMES = 15, BLIND_PLAY = 16, SHARE = 17;
const PEEK_MS = 3000;

const rnd = (a, b) => randomInt(a, b + 1);
const pick = a => a[randomInt(a.length)];
const mix = a => { a = [...a]; for (let i = a.length - 1; i > 0; i--) { const j = randomInt(i + 1); [a[i], a[j]] = [a[j], a[i]]; } return a; };
const fail = m => { throw Object.assign(new Error(m), { user: true }); };
const need = (ok, m) => { if (!ok) fail(m); };
const sortHand = h => h.sort((a, b) => (a === JOKER ? 99 : a) - (b === JOKER ? 99 : b));

function create() {
  return { players: [], host: null, phase: 'lobby', missions: 'all', round: 0, dealer: -1, deck: [], table: [], m: null };
}
function join(g, name) {
  need(g.phase === 'lobby', 'Dit spel is al begonnen. Wacht tot het is afgelopen.');
  need(g.players.length < MAX, `Er kunnen maximaal ${MAX} spelers meedoen.`);
  name = String(name ?? '').replace(/\s+/g, ' ').trim().slice(0, 14);
  need(name, 'Vul je naam in.');
  need(!g.players.some(p => p.name.toLowerCase() === name.toLowerCase()), 'Deze naam is al bezet. Kies een andere.');
  const p = { id: randomUUID().slice(0, 8), token: randomUUID(), name, pilis: 0, hand: [], hv: 0, bet: null, won: 0, extra: 0, on: 0 };
  g.players.push(p); g.host ??= p.id;
  return p;
}
// Is de host weg, dan neemt de eerste verbonden speler het over.
function hostOf(g) { const h = g.players.find(p => p.id === g.host); return h?.on ? h : g.players.find(p => p.on) || h; }

const is = (g, i) => g.m?.i === i;
const next = (g, i) => (i + 1) % g.players.length;

function newMission(g) {
  if (g.missions === 'none') return { i: -1, h: 5 };
  if (!g.deck.length) g.deck = mix([...Array(g.missions === 'normal' ? 9 : 18).keys()]);
  const h = rnd(2, 6);
  return { i: g.deck.pop(), h, x: rnd(1, Math.min(2, h - 1)), r: pick(['links', 'rechts']), n: rnd(0, 1),
    s: pick(['first', 'last', 'both']), g: mix(Array.from({ length: 55 }, (_, k) => k + 1)).slice(0, 5).sort((a, b) => a - b) };
}
function startRound(g, forced) {
  g.round++; g.dealer = g.dealer < 0 ? randomInt(g.players.length) : next(g, g.dealer);
  g.m = forced || newMission(g);
  g.stock = mix([...Array.from({ length: 55 }, (_, k) => k + 1), JOKER, JOKER]);
  g.tricks = g.m.h + (is(g, EXTRA) ? 1 : 0);
  for (const p of g.players) {
    Object.assign(p, { hand: g.stock.splice(0, g.m.h), bet: null, won: 0, extra: 0, chosen: null, target: null, forced: null, peek: 0, delta: 0 });
    if (!is(g, BLIND_PLAY)) sortHand(p.hand); // bij blind spelen zou de volgorde iets verklappen
    p.hv++;
  }
  g.table = []; g.trick = 0; g.winner = null; g.swap = null; g.aborted = false; g.phase = 'bet'; g.turn = g.dealer;
}
function allowedBets(g) {
  const bets = g.players.map(p => p.bet), out = new Set(Array(g.tricks + 1).keys());
  if (is(g, NO_BET)) out.delete(g.m.n);
  const n = g.players.length, prev = bets[(g.turn + n - 1) % n];
  if (is(g, NO_COPY) && prev !== null) out.delete(prev);
  if (bets.filter(b => b === null).length === 1) out.delete(g.tricks - bets.reduce((a, b) => a + (b ?? 0), 0));
  return [...out];
}
function legal(g, p) {
  const all = p.hand.map((_, i) => i);
  if (p.forced !== null) return [p.forced];
  if (!is(g, EXTREMES)) return all;
  const nums = p.hand.filter(c => c !== JOKER), lo = Math.min(...nums), hi = Math.max(...nums);
  return all.filter(i => p.hand[i] === JOKER || p.hand[i] === lo || p.hand[i] === hi);
}
function lead(g, i) { g.phase = 'play'; g.turn = i; g.leader = i; g.table = []; g.trick++; }
function afterBets(g) {
  const ps = g.players, n = ps.length;
  if (is(g, PASS)) { g.phase = 'pass'; return; }
  if (is(g, SHARE)) { g.phase = 'target'; return; }
  if (is(g, PASS_ALL)) passOn(g, ps.map(p => p.hand), ps.map(() => []));
  if (is(g, EXTRA)) for (const p of ps) { p.hand.push(g.stock.pop()); sortHand(p.hand); p.hv++; }
  lead(g, g.dealer);
}
// links = de volgende speler in de beurtvolgorde
function passOn(g, give, keep) {
  const n = g.players.length, d = g.m.r === 'links' ? 1 : n - 1;
  g.players.forEach((p, i) => { p.hand = sortHand([...keep[i], ...give[(i - d + n) % n]]); p.hv++; });
}
function resolve(g) {
  const n = g.players.length, sign = is(g, REVERSE) ? -1 : 1;
  g.table.sort((a, b) => (a.p - g.leader + n) % n - (b.p - g.leader + n) % n);
  let best = g.table[0];
  for (const t of g.table) if ((t.val - best.val) * sign > 0) best = t; // gelijk: eerst gelegde kaart wint
  const w = g.players[g.winner = best.p]; w.won++;
  g.note = '';
  if (is(g, FIRST_LAST) && ((g.trick === 1 && g.m.s !== 'last') || (g.trick === g.tricks && g.m.s !== 'first'))) { w.extra++; g.note = 'strafslag'; }
  if (is(g, NUMBERS) && g.table.some(t => g.m.g.includes(t.card))) { w.extra++; g.note = 'verboden getal'; }
  g.phase = 'trick';
}
// Na een korte pauze, zodat iedereen de slag kan zien
function tick(g) {
  if (g.phase !== 'trick') return;
  if (!g.players[0].hand.length) return endRound(g);
  if (is(g, SWAP)) { g.phase = 'swap'; g.swap = { from: g.winner, to: null, idx: null }; g.table = []; return; }
  lead(g, g.winner);
}
function endRound(g) {
  const ps = g.players, own = ps.map(p => Math.abs(p.bet - p.won) + p.extra);
  ps.forEach((p, i) => {
    p.delta = own[i] + (is(g, SHARE) ? own[p.target] : 0);
    if (is(g, REWARD) && p.bet === p.won) p.delta = -Math.min(p.pilis, p.bet);
    p.pilis += p.delta;
  });
  g.phase = ps.some(p => p.pilis >= END) ? 'over' : 'end';
}
function remove(g, id) {
  const i = g.players.findIndex(p => p.id === id);
  need(i >= 0, 'Deze speler doet niet meer mee.');
  g.players.splice(i, 1);
  if (g.host === id) g.host = (g.players.find(p => p.on) || g.players[0])?.id ?? null;
  if (g.dealer >= i) g.dealer--;
  g.players.forEach(p => { p.target = null; }); // verwees naar een plaats die nu verschoven is
  if (g.phase === 'lobby' || g.phase === 'over') return;
  if (g.players.length < 2) return toLobby(g);
  if (g.phase !== 'end') { g.phase = 'end'; g.aborted = true; g.table = []; g.players.forEach(p => { p.delta = 0; p.hand = []; }); }
}
function toLobby(g) {
  Object.assign(g, { phase: 'lobby', round: 0, dealer: -1, deck: [], table: [], m: null });
  g.players.forEach(p => Object.assign(p, { pilis: 0, hand: [], bet: null, won: 0, delta: 0 }));
}
const idx = (p, i) => { need(Number.isInteger(i) && i >= 0 && i < p.hand.length, 'Kies een kaart.'); return i; };

function act(g, p, a, now = Date.now()) {
  const me = g.players.indexOf(p), hostOnly = () => need(hostOf(g) === p, 'Alleen de host kan dit doen.');
  const fresh = () => need(a.hv === p.hv, 'Je kaarten zijn net veranderd. Kies opnieuw.');
  switch (a.type) {
    case 'missions': hostOnly(); need(g.phase === 'lobby' && ['none', 'normal', 'all'].includes(a.value), 'Dit kan nu niet.'); g.missions = a.value; g.deck = []; break;
    case 'start': hostOnly(); need(g.phase === 'lobby' || g.phase === 'end', 'Dit kan nu niet.'); need(g.players.length > 1, 'Je hebt minstens 2 spelers nodig.'); startRound(g); break;
    case 'again': hostOnly(); need(g.phase === 'over', 'Dit kan nu niet.'); toLobby(g); break;
    case 'kick': hostOnly(); remove(g, a.id); break;
    case 'leave': remove(g, p.id); break;
    case 'peek':
      need((is(g, SECS) || is(g, BLIND_PLAY)) && g.phase === 'bet' && !p.peek, 'Je hebt je kaarten al bekeken.');
      p.peek = now + PEEK_MS; break;
    case 'bet':
      need(g.phase === 'bet' && g.turn === me, 'Je bent nog niet aan de beurt.');
      need(allowedBets(g).includes(a.value), 'Deze inzet mag niet.');
      p.bet = a.value;
      if (g.players.every(q => q.bet !== null)) afterBets(g); else g.turn = next(g, me);
      break;
    case 'pass': {
      need(g.phase === 'pass' && !p.chosen, 'Dit kan nu niet.'); fresh();
      const c = Array.isArray(a.cards) ? [...new Set(a.cards)] : [];
      need(c.length === g.m.x, `Kies precies ${g.m.x} ${g.m.x > 1 ? 'kaarten' : 'kaart'}.`); c.forEach(i => idx(p, i));
      p.chosen = c;
      if (g.players.every(q => q.chosen)) {
        passOn(g, g.players.map(q => q.hand.filter((_, i) => q.chosen.includes(i))), g.players.map(q => q.hand.filter((_, i) => !q.chosen.includes(i))));
        lead(g, g.dealer);
      }
      break;
    }
    case 'target': {
      const t = g.players.findIndex(q => q.id === a.id);
      need(g.phase === 'target' && p.target === null && t >= 0 && t !== me, 'Kies een andere speler.');
      p.target = t;
      if (g.players.every(q => q.target !== null)) lead(g, g.dealer);
      break;
    }
    case 'play': {
      need(g.phase === 'play' && (is(g, SIMUL) ? !g.table.some(t => t.p === me) : g.turn === me), 'Je bent nog niet aan de beurt.'); fresh();
      const i = idx(p, a.card), card = p.hand[i];
      need(legal(g, p).includes(i), p.forced !== null ? 'Je hebt al een Joker gekozen.' : 'Je moet je hoogste of laagste kaart spelen.');
      if (card === JOKER && !(Number.isInteger(a.value) && a.value >= 0 && a.value <= 56)) {
        if (is(g, BLIND_PLAY)) p.forced = i; // de Joker is nu gezien, dus terugnemen mag niet meer
        return { joker: i };
      }
      p.hand.splice(i, 1); p.forced = null; p.hv++;
      g.table.push({ p: me, card, val: card === JOKER ? a.value : card });
      if (g.table.length === g.players.length) resolve(g); else g.turn = next(g, me);
      break;
    }
    case 'swap': {
      const s = g.swap; need(g.phase === 'swap', 'Dit kan nu niet.'); fresh();
      if (s.to === null) {
        const t = g.players.findIndex(q => q.id === a.id);
        need(s.from === me, 'De winnaar kiest eerst.'); need(t >= 0 && t !== me, 'Kies een speler om mee te ruilen.');
        s.idx = idx(p, a.card); s.to = t;
      } else {
        need(s.to === me, 'Je hoeft nu niets te kiezen.');
        const i = idx(p, a.card), w = g.players[s.from];
        [w.hand[s.idx], p.hand[i]] = [p.hand[i], w.hand[s.idx]];
        for (const q of [w, p]) { sortHand(q.hand); q.hv++; }
        g.swap = null; lead(g, s.from);
      }
      break;
    }
    default: fail('Onbekende actie.');
  }
  return {};
}

// Ziet speler p zijn eigen kaarten?
function seesOwn(g, p, now) {
  if (is(g, BLIND_PLAY)) return p.peek > now;
  if (p.bet !== null || g.phase !== 'bet') return true;
  if (is(g, SECS)) return p.peek > now;
  return !is(g, FOREHEAD) && !is(g, BLIND_BET);
}
// Alles wat speler p mag weten, en niets meer.
function view(g, p, now = Date.now()) {
  const me = g.players.indexOf(p), h = hostOf(g), live = !['lobby', 'end', 'over'].includes(g.phase);
  const sees = live && seesOwn(g, p, now), hide = g.phase === 'play' && is(g, SIMUL);
  const mine = g.phase === 'bet' || g.phase === 'play' ? g.turn === me : false;
  return {
    phase: g.phase, missions: g.missions, round: g.round, m: g.m, tricks: g.tricks, trick: g.trick, dealer: g.dealer,
    turn: g.phase === 'bet' || (g.phase === 'play' && !hide) ? g.turn : null, me, host: h === p, aborted: !!g.aborted, note: g.note,
    winner: g.phase === 'trick' ? g.winner : null, end: END,
    table: g.table.map(t => hide && t.p !== me ? { p: t.p } : t),
    swap: g.phase === 'swap' ? { from: g.swap.from, to: g.swap.to } : null,
    hv: p.hv, count: live ? p.hand.length : 0, hand: sees ? p.hand : null, legal: live ? legal(g, p) : [], forced: p.forced ?? null,
    peek: { can: g.phase === 'bet' && (is(g, SECS) || is(g, BLIND_PLAY)) && !p.peek, left: Math.max(0, (p.peek || 0) - now) },
    bets: g.phase === 'bet' && mine ? allowedBets(g) : null,
    players: g.players.map((q, i) => ({
      id: q.id, name: q.name, pilis: q.pilis, bet: q.bet, won: q.won, n: live ? q.hand.length : 0, on: q.on > 0, host: q === h, delta: q.delta || 0,
      extra: q.extra || 0, target: g.phase === 'end' || g.phase === 'over' ? q.target : null,
      done: g.phase === 'pass' ? !!q.chosen : g.phase === 'target' ? q.target !== null : hide ? g.table.some(t => t.p === i) : false,
      hand: i !== me && live && ((is(g, FOREHEAD) && g.phase === 'bet' && q.bet === null) || (is(g, OPEN) && g.phase !== 'bet')) ? q.hand : null,
    })),
  };
}
module.exports = { create, join, act, view, tick, hostOf, startRound, allowedBets, legal, JOKER, PEEK_MS };

return module.exports; })();
const PORT = process.env.PORT || 3000, TRICK_MS = Number(process.env.TRICK_MS) || 3000, IDLE = 3 * 3600e3, MAX_ROOMS = 1000;
const LETTERS = 'ABCDEFGHJKLMNPQRSTUVWXYZ';
const PAGE = "<!DOCTYPE html>\n<html lang=\"nl\"><head><meta charset=\"utf-8\"><meta name=\"viewport\" content=\"width=device-width,initial-scale=1,viewport-fit=cover\">\n<title>Pili Pili online</title><meta name=\"theme-color\" content=\"#d92a1c\">\n<link rel=\"stylesheet\" href=\"https://fonts.googleapis.com/css2?family=Chango&family=Rubik:wght@400;500;700&display=swap\">\n<style>\n:root{--bg:#d92a1c;--deep:#a81713;--y:#ffc629;--k:#3a0a0c;--w:#fffaf0;--o:#ff7a1a}\n*{box-sizing:border-box;min-width:0}[hidden]{display:none!important}\nhtml,body{height:100%}\nbody{margin:0;background:var(--bg);color:#fff;font:16px/1.45 Rubik,system-ui,sans-serif;overflow-x:hidden}\nh1,h2,h3{font-family:Chango,Rubik,sans-serif;font-weight:400;line-height:1.1;margin:0;text-wrap:balance}p{margin:0}\nbutton,input{font:500 16px Rubik,system-ui,sans-serif}\nbutton{min-height:46px;border:0;border-radius:99px;padding:8px 18px;cursor:pointer;color:#fff;background:var(--deep);touch-action:manipulation}\nbutton.big{font:400 20px Chango,sans-serif;background:var(--y);color:var(--k);border:3px solid var(--k);min-height:58px;width:100%}\nbutton:disabled{opacity:.45;cursor:default}\n:focus-visible{outline:3px solid #fff;outline-offset:2px}\n.page{max-width:460px;margin:auto;min-height:100%;padding:calc(22px + env(safe-area-inset-top)) 16px calc(22px + env(safe-area-inset-bottom));display:flex;flex-direction:column;gap:16px;justify-content:center}\n.page h1{font-size:42px;text-align:center}.page>svg{width:100%;max-height:190px}\nlabel{font-weight:500;display:grid;gap:6px}\ninput[type=text]{height:54px;border:3px solid var(--k);border-radius:16px;padding:0 16px;background:var(--w);color:var(--k);width:100%;font-size:18px}\n#code{text-transform:uppercase;letter-spacing:.2em}\n.code{font:400 58px/1 Chango,sans-serif;letter-spacing:.08em;text-align:center;background:var(--y);color:var(--k);border:3px solid var(--k);border-radius:20px;padding:18px 6px 14px}\n.list{display:grid;gap:8px;list-style:none;margin:0;padding:0}\n.list li{background:var(--w);color:var(--k);border-radius:14px;padding:6px 8px 6px 14px;min-height:50px;display:flex;align-items:center;gap:8px;font-weight:500}\n.list li b{margin-left:auto;font:400 20px Chango,sans-serif}.list li button{min-height:44px;padding:4px 14px;font-size:14px;margin-left:auto}.list li b+button{margin-left:0}\n.list small{font-weight:400;font-size:14px}\n.off{opacity:.55}\n.seg{display:grid;grid-template-columns:repeat(3,1fr);gap:4px;background:var(--deep);padding:4px;border-radius:18px}\n.seg button{padding:6px 4px;font-size:15px;border-radius:14px}.seg .sel{background:var(--y);color:var(--k)}\n/* spel */\n#game{height:100%;height:100dvh;max-width:760px;margin:auto;display:flex;flex-direction:column}\n#top{display:flex;gap:8px;align-items:center;padding:calc(8px + env(safe-area-inset-top)) 12px 8px}\n#mis{flex:1;display:flex;align-items:center;gap:10px;background:var(--w);color:var(--k);border-radius:14px;padding:0 12px 0 0;overflow:hidden;text-align:left;line-height:1.2}\n#mis svg{width:80px;height:46px;background:var(--y);flex:none}#mis.x svg{background:#8a1014}#mis small{display:block;font-weight:400;font-size:13px}\n#ps{display:grid;grid-template-columns:repeat(4,1fr);gap:6px;padding:0 12px}\n.pl{background:var(--deep);border-radius:14px;padding:7px 8px;border:3px solid transparent;font-size:14px;line-height:1.3}\n.pl.turn{border-color:var(--y)}.pl strong{display:block;font-weight:700;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}\n.pl .h{display:flex;flex-wrap:wrap;gap:2px;margin-top:4px}.pl .h i{background:var(--w);color:var(--k);border-radius:4px;font:700 13px Rubik,sans-serif;padding:1px 4px}.pl .h .k1,.pl .h .k2,.pl .h .k3,.pl .h .k4{background:var(--kc)}.pl .h .k5{background:var(--kc);color:#fff;box-shadow:0 0 0 1px #fff}\n.pep{display:inline-block;width:14px;height:16px;vertical-align:-3px}\n#table{flex:1;margin:10px 12px;border-radius:24px;background:#8a1014;display:flex;flex-direction:column;align-items:center;justify-content:center;gap:12px;padding:12px;overflow:auto;text-align:center}\n#cards{display:flex;flex-wrap:wrap;gap:10px 12px;justify-content:center}\n#cards>div{font-size:14px;width:66px}#cards span{display:block;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}\n.c{display:grid;place-items:center;width:62px;height:88px;border-radius:10px;border:4px solid #17110f;background:var(--w);color:var(--k);font:400 25px/1 Chango,sans-serif;padding:0;min-height:0;flex:none;position:relative;box-shadow:0 0 0 1.5px #fff}\n/* kleur loopt op met de waarde: laag is koel, hoog is donkerrood */\n.k1{--kc:#45aee6}.k2{--kc:#4dba72}.k3{--kc:#f4c51f}.k4{--kc:#f58a1a}.k5{--kc:#74100f}\n.num{background:url(\"data:image/svg+xml,%3Csvg xmlns=%22http://www.w3.org/2000/svg%22 width=%2262%22 height=%2288%22 viewBox=%220 0 62 88%22%3E%3Cg fill=%22none%22 stroke=%22%23000%22 stroke-opacity=%22.3%22 stroke-width=%222%22 stroke-linecap=%22round%22 stroke-linejoin=%22round%22%3E%3Ccircle cx=%2231%22 cy=%2211%22 r=%223%22/%3E%3Cpath d=%22M31 4v2M31 16v2M24 11h2M36 11h2M26 6l1 1M36 6l-1 1M26 16l1-1M36 16l-1-1%22/%3E%3Cpath d=%22M10 24q-5 7 0 9 5-2 0-9ZM25 26l3 4 3-4 3 4 3-4M46 29q6-6 12 0-6 6-12 0ZM52 29h.1%22/%3E%3Cpath d=%22M4 45h4v-4h4v-4M52 48l3-7 3 7-6-4h6ZM5 62q0-8 9-8 0 8-9 8ZM5 62l5-5%22/%3E%3Cpath d=%22M31 62a2 2 0 1 1-2-2 5 5 0 1 1-5 5M46 60l4 3-4 3 4 3M25 80l3-5 3 5 3-5 3 5M17 73h5M19.500 70v6M43 77q4 4 8-2%22/%3E%3C/g%3E%3C/svg%3E\") center/100% 100% var(--kc);color:#fff}\n.num b,.jok b{font-weight:400;-webkit-text-stroke:5px #17110f;paint-order:stroke fill}\n.num::before,.num::after{content:attr(data-n);position:absolute;font:700 11px/1 Rubik,sans-serif;-webkit-text-stroke:2.5px #17110f;paint-order:stroke fill}\n.num::before{top:4px;left:4px}.num::after{bottom:4px;right:4px;transform:rotate(180deg)}\n.jok{background:#17110f;color:#fff}.c.jok>svg{position:absolute;inset:3px 0 0;width:100%;height:calc(100% - 17px)}.jok b{position:relative;margin-bottom:10px;font-size:27px}\n.c.back{background:url(\"data:image/svg+xml,%3Csvg xmlns=%22http://www.w3.org/2000/svg%22 width=%2262%22 height=%2288%22 viewBox=%220 0 62 88%22%3E%3Cg fill=%22none%22 stroke=%22%23fff%22 stroke-opacity=%22.2%22 stroke-width=%222%22 stroke-linecap=%22round%22 stroke-linejoin=%22round%22%3E%3Ccircle cx=%2231%22 cy=%2211%22 r=%223%22/%3E%3Cpath d=%22M31 4v2M31 16v2M24 11h2M36 11h2M26 6l1 1M36 6l-1 1M26 16l1-1M36 16l-1-1%22/%3E%3Cpath d=%22M10 24q-5 7 0 9 5-2 0-9ZM25 26l3 4 3-4 3 4 3-4M46 29q6-6 12 0-6 6-12 0ZM52 29h.1%22/%3E%3Cpath d=%22M4 45h4v-4h4v-4M52 48l3-7 3 7-6-4h6ZM5 62q0-8 9-8 0 8-9 8ZM5 62l5-5%22/%3E%3Cpath d=%22M31 62a2 2 0 1 1-2-2 5 5 0 1 1-5 5M46 60l4 3-4 3 4 3M25 80l3-5 3 5 3-5 3 5M17 73h5M19.500 70v6M43 77q4 4 8-2%22/%3E%3C/g%3E%3C/svg%3E\") center/100% 100% #17110f}.c svg{width:36px;height:44px}.c small{font:700 13px Rubik,sans-serif;position:absolute;bottom:5px}\n.win .c{box-shadow:0 0 0 4px var(--y);transform:translateY(-4px)}\n#bot{background:var(--deep);border-radius:24px 24px 0 0;padding:12px 12px calc(12px + env(safe-area-inset-bottom));display:grid;gap:10px}\n#msg{text-align:center;font-weight:700;font-size:17px}\n#hand{display:flex;justify-content:center;gap:6px;padding-top:12px}\n#hand .c{flex:0 1 62px;transition:transform .12s}#hand .c.sel{box-shadow:0 0 0 4px var(--y);transform:translateY(-12px)}#hand .c:disabled{opacity:1}#hand .c.no{opacity:.4}\n#acts{display:flex;flex-wrap:wrap;gap:8px;justify-content:center}#acts .n{width:50px;height:50px;padding:0;background:var(--y);color:var(--k);font:400 20px Chango,sans-serif}\n#acts .p{background:var(--w);color:var(--k)}#acts .p.sel{background:var(--y)}\ndialog{border:3px solid var(--k);border-radius:24px;background:var(--w);color:var(--k);padding:0;width:min(350px,90vw);overflow:hidden}\ndialog::backdrop{background:#2f070acc}dialog .in{padding:18px;display:grid;gap:12px}dialog h2{font-size:25px}\n#dm svg{display:block;width:100%;background:var(--y)}#dm.x svg{background:#8a1014}\n#jv{font:400 60px/1 Chango,sans-serif;text-align:center}input[type=range]{width:100%;height:40px;accent-color:var(--bg)}\n.row{display:flex;gap:8px}.row button{flex:1}\n#toast{position:fixed;left:50%;top:calc(14px + env(safe-area-inset-top));transform:translateX(-50%);background:var(--k);color:#fff;border-radius:16px;padding:12px 18px;z-index:9;width:max-content;max-width:90vw;font-weight:500}\n@media(prefers-reduced-motion:reduce){*{transition:none!important}}\n@media(max-height:640px){.c{height:74px}#hand{padding-top:8px}}\n</style></head><body>\n<div id=\"toast\" role=\"status\" hidden></div>\n<form id=\"home\" class=\"page\" hidden>\n  <svg viewBox=\"0 0 300 170\" aria-hidden=\"true\" id=\"logo\"></svg>\n  <h1>Pili Pili online</h1>\n  <label for=\"name\">Jouw naam<input type=\"text\" id=\"name\" maxlength=\"14\" autocomplete=\"nickname\"></label>\n  <label for=\"code\">Spelcode<input type=\"text\" id=\"code\" maxlength=\"4\" autocomplete=\"off\" autocapitalize=\"characters\" spellcheck=\"false\"></label>\n  <button class=\"big\">Meedoen</button>\n  <button type=\"button\" id=\"make\">Nieuw spel maken</button>\n</form>\n<div id=\"lobby\" class=\"page\" hidden></div>\n<div id=\"game\" hidden><div id=\"top\"></div><div id=\"ps\"></div><div id=\"table\"></div>\n  <div id=\"bot\"><p id=\"msg\" aria-live=\"polite\"></p><div id=\"hand\"></div><div id=\"acts\"></div></div></div>\n<dialog id=\"dm\"><div id=\"dmb\"></div></dialog>\n<dialog id=\"dj\"><div class=\"in\"><h2>Waarde van de Joker</h2><output id=\"jv\" for=\"jr\">56</output>\n  <input type=\"range\" id=\"jr\" min=\"0\" max=\"56\" value=\"56\" aria-label=\"Waarde van de Joker\">\n  <div class=\"row\"><button type=\"button\" data-j=\"0\">0</button><button type=\"button\" data-j=\"-1\" aria-label=\"Eén lager\">−</button><button type=\"button\" data-j=\"1\" aria-label=\"Eén hoger\">+</button><button type=\"button\" data-j=\"56\">56</button></div>\n  <button class=\"big\" id=\"jok\">Leg op tafel</button><button type=\"button\" id=\"jno\">Andere kaart kiezen</button></div></dialog>\n<script>{\nconst $=i=>document.getElementById(i),esc=s=>String(s).replace(/[&<>\"']/g,c=>`&#${c.charCodeAt()};`);\nconst K='#3a0a0c',W='#fffaf0',G='#2f8f46',B='#ff7a1a';\n// tekenhulpjes: speelkaart, dichte kaart, peper, pijl, tekst, gezicht\nconst band=n=>'k'+Math.min(5,Math.ceil(n/11)),KC={k1:'#45aee6',k2:'#4dba72',k3:'#f4c51f',k4:'#f58a1a',k5:'#74100f'};\nconst c=(x,y,r,t='',f=W)=>{const n=Number.isInteger(t)&&t>0&&f===W;return`<g transform=\"translate(${x} ${y}) rotate(${r})\"><rect x=\"-27\" y=\"-38\" width=\"54\" height=\"76\" rx=\"8\" fill=\"${n?KC[band(t)]:f}\" stroke=\"#fff\" stroke-width=\"6\"/><rect x=\"-27\" y=\"-38\" width=\"54\" height=\"76\" rx=\"8\" fill=\"${n?KC[band(t)]:f}\" stroke=\"${K}\" stroke-width=\"4\"/><text y=\"10\" text-anchor=\"middle\" font-size=\"27\" font-family=\"Chango,sans-serif\" ${n?`fill=\"#fff\" stroke=\"${K}\" stroke-width=\"5\" stroke-linejoin=\"round\" paint-order=\"stroke\"`:`fill=\"${K}\"`}>${t}</text></g>`};\nconst d=(x,y,r)=>c(x,y,r,'',B)+`<g transform=\"translate(${x} ${y}) rotate(${r}) scale(.5) translate(0 4)\">${ch}</g>`;\nconst ch=`<path d=\"M-14-22C10-34 26-12 16 10 8 30-14 40-34 38-12 28-10 8-18-6-22-14-20-19-14-22Z\" fill=\"#e8301f\" stroke=\"${K}\" stroke-width=\"4\"/><path d=\"M-2-26Q2-40 14-42\" fill=\"none\" stroke=\"${G}\" stroke-width=\"8\" stroke-linecap=\"round\"/>`;\nconst p=(x,y,s=1)=>`<g transform=\"translate(${x} ${y}) scale(${s})\">${ch}</g>`;\nconst a=(x,y,r,s=1)=>`<path transform=\"translate(${x} ${y}) rotate(${r}) scale(${s})\" d=\"M-34-8H6V-24L36 0 6 24V8H-34Z\" fill=\"${W}\" stroke=\"${K}\" stroke-width=\"3\" stroke-linejoin=\"round\"/>`;\nconst t=(x,y,s,q,f=K)=>`<text x=\"${x}\" y=\"${y}\" text-anchor=\"middle\" font-size=\"${s}\" font-family=\"Chango,sans-serif\" fill=\"${f}\">${q}</text>`;\nconst f=(x,y,e)=>`<circle cx=\"${x}\" cy=\"${y}\" r=\"48\" fill=\"${B}\" stroke=\"${K}\" stroke-width=\"3\"/>${e?`<path d=\"M${x-26} ${y+6}q9 9 18 0M${x+8} ${y+6}q9 9 18 0\" fill=\"none\" stroke=\"${K}\" stroke-width=\"4\" stroke-linecap=\"round\"/>`:`<circle cx=\"${x-17}\" cy=\"${y+8}\" r=\"5\" fill=\"${K}\"/><circle cx=\"${x+17}\" cy=\"${y+8}\" r=\"5\" fill=\"${K}\"/>`}<path d=\"M${x-13} ${y+26}q13 9 26 0\" fill=\"none\" stroke=\"${K}\" stroke-width=\"4\" stroke-linecap=\"round\"/>`;\nconst no=(x,y,r)=>`<g fill=\"none\" stroke=\"#d92a1c\" stroke-width=\"9\"><circle cx=\"${x}\" cy=\"${y}\" r=\"${r}\"/><path d=\"M${x-r*.7} ${y-r*.7}L${x+r*.7} ${y+r*.7}\"/></g>`;\nconst clock=(x,y)=>`<circle cx=\"${x}\" cy=\"${y}\" r=\"46\" fill=\"${W}\" stroke=\"${K}\" stroke-width=\"5\"/><path d=\"M${x-9} ${y-58}h18\" stroke=\"${K}\" stroke-width=\"12\"/>${t(x,y+17,46,3)}`;\n// [naam, tekst(v), algemene tekst, tekening(v)]; vanaf index 9 expert\nconst M=[\n['Kaarten doorgeven',v=>`Geef na het inzetten ${v.x} ${v.x>1?'kaarten':'kaart'} aan de speler ${v.r} van je.`,'Geef na het inzetten 1 of meer kaarten aan je linker- of rechterbuur.',v=>v.r=='links'?a(92,85,180,1.5)+(v.x>1?c(222,85,12,8):'')+c(200,85,-5,31):a(208,85,0,1.5)+(v.x>1?c(78,85,-12,8):'')+c(100,85,5,31)],\n['Alle kaarten doorgeven',v=>`Geef na het inzetten je hele hand aan de speler ${v.r} van je.`,'Geef na het inzetten je hele hand aan je linker- of rechterbuur.',v=>{const l=v.r=='links',o=l?215:85;return a(l?82:218,85,l?180:0,1.5)+c(o-32,90,-18,7)+c(o,82,0,24)+c(o+32,90,18,50)}],\n['Verboden inzet',v=>`Je mag geen ${v.n} inzetten.`,'Je mag geen 0 of geen 1 inzetten, afhankelijk van de kaart.',v=>t(150,115,84,v.n)+no(150,85,62)],\n['Kaarten op je voorhoofd',()=>'Iedereen ziet jouw kaarten, behalve jij. Je krijgt ze pas te zien nadat je hebt ingezet.',0,()=>f(150,118)+c(122,48,-10,12)+c(178,48,10,43)],\n['Extra kaart',()=>'Na het inzetten krijgt iedereen er een willekeurige kaart bij. Je zet dus in op één slag meer.',0,()=>c(62,88,-12,9)+c(108,84,4,27)+t(164,104,56,'+')+d(228,85,8)],\n['Open kaarten',()=>'Na het inzetten kan iedereen alle kaarten zien.',0,()=>c(60,85,-6,3)+c(120,85,3,19)+c(180,85,-3,36)+c(240,85,6,52)],\n['Blind inzetten',()=>'Zet in voordat je je kaarten hebt gezien.',0,()=>f(88,88,1)+d(180,85,-8)+d(236,85,8)],\n['Beloonde inzet',()=>'Inzet precies gehaald? Leg dan evenveel Pilis af als je hebt ingezet.',0,()=>p(105,92,1.6)+t(208,112,64,'−1')],\n['Tegelijk spelen',()=>'Speel bij elke slag allemaal tegelijk je kaart.',0,()=>c(150,46,180,'')+c(150,124,0,22)+c(68,85,90,'')+c(232,85,-90,'')],\n['Omgekeerde waarden',()=>'Alle waarden zijn omgedraaid: 55 is de zwakste kaart en 1 de sterkste.',0,()=>c(75,85,180,55)+t(150,102,50,'&lt;',W)+c(225,85,0,1)],\n['3 seconden',()=>'Je mag maar 3 seconden naar je kaarten kijken voordat je inzet.',0,()=>clock(98,92)+c(192,88,-7,14)+c(242,88,8,48)],\n['Eerste en laatste slag',v=>`Wie ${({first:'de eerste slag',last:'de laatste slag',both:'de eerste of de laatste slag'})[v.s]} wint, krijgt 1 Pili.`,'Wie de eerste en/of de laatste slag wint, krijgt 1 Pili.',()=>c(58,85,-5,'1e')+p(152,88,1.3)+c(242,85,5,'L')],\n['Niet kopiëren',()=>'Je mag niet hetzelfde inzetten als de speler voor je.',0,()=>c(75,85,-6,2)+t(150,106,60,'≠',W)+c(225,85,6,2)],\n['Verboden getallen',v=>`Win je een slag met een van deze getallen erin, dan krijg je 1 Pili: ${v.g.join(', ')}.`,'Win je een slag met een van de getallen op de kaart erin, dan krijg je 1 Pili.',v=>v.g.map((n,i)=>c(42+i*54,i%2?92:78,i%2?5:-5,n)).join('')],\n['Ruilen bij winst',()=>'Win je een slag? Ruil dan een kaart met een speler naar keuze. Jullie kiezen allebei zelf welke kaart je geeft.',0,()=>c(56,85,-6,11)+a(150,56,0,1.1)+a(150,114,180,1.1)+c(244,85,6,39)],\n['Hoogste of laagste',()=>'Speel altijd je hoogste of je laagste kaart.',0,()=>c(60,108,-8,4)+c(120,112,0,20,'#c9b8a6')+c(180,112,0,33,'#c9b8a6')+c(240,55,8,54)],\n['Blind spelen',()=>'Je mag je kaarten 3 seconden zien. Daarna gaan inzetten en spelen blind.',0,()=>clock(88,92)+d(180,85,-6)+d(238,85,6)],\n['Pilis delen',()=>'Wijs na het inzetten een andere speler aan. Je krijgt straks je eigen Pilis plus die van die speler.',0,()=>f(64,90)+p(152,88,1.2)+f(238,90)]];\n\nconst svg=(i,v)=>i<0?`<svg viewBox=\"0 0 300 170\" aria-hidden=\"true\">${c(90,85,-8,12)+c(150,82,0,34)+c(210,85,8,55)}</svg>`:`<svg viewBox=\"0 0 300 170\" aria-hidden=\"true\">${M[i][3](v)}</svg>`;\nconst flame='<svg viewBox=\"0 0 60 70\" aria-hidden=\"true\"><path d=\"M30 2q3 11 12 16 1-6-1-10 15 14 13 32-3 25-24 25T6 40Q5 26 15 15q0 8 4 11Q21 12 30 2Z\" fill=\"#ff7a1a\"/><path d=\"M31 20q12 13 13 24-2 17-14 17T16 45q0-8 6-13 2 5 5 5 0-10 4-17Z\" fill=\"#ffc629\"/><g transform=\"translate(32 43) scale(.42)\">'+ch+'</g></svg>';\nconst pep='<svg class=\"pep\" viewBox=\"-40 -46 66 90\" aria-hidden=\"true\">'+ch+'</svg>',back='<svg viewBox=\"-40 -46 66 90\" aria-hidden=\"true\">'+ch+'</svg>';\nconst title=m=>m.i<0?'Zonder missie':M[m.i][0],text=m=>m.i<0?'Voorspel hoeveel slagen je wint.':M[m.i][1](m);\n$('logo').innerHTML=c(75,95,-14,7)+c(225,95,14,55)+p(152,85,1.8);\nconst KEY='pili-online';let me=null,S=null,es=null,sel=[],to=null,seen=0,jc=null,busy=false,tt;\ntry{me=JSON.parse(localStorage.getItem(KEY))}catch{}\nconst save=()=>{try{me?localStorage.setItem(KEY,JSON.stringify(me)):localStorage.removeItem(KEY)}catch{}};\nconst toast=(s,ms=3500)=>{$('toast').textContent=s;$('toast').hidden=false;clearTimeout(tt);if(ms)tt=setTimeout(()=>$('toast').hidden=true,ms)};\nconst post=async(u,b)=>{const r=await fetch(u,{method:'POST',body:JSON.stringify(b)}),d=await r.json().catch(()=>({error:'De server geeft geen goed antwoord. Probeer het opnieuw.'}));if(!r.ok){const e=Error(d.error);e.status=r.status;throw e}return d};\nconst page=x=>{for(const i of['home','lobby','game'])$(i).hidden=i!==x};\nconst quit=s=>{es?.close();es=null;me=S=null;save();for(const d of['dm','dj'])$(d).close();page('home');if(s)toast(s)};\nconst connect=()=>{es?.close();const e=es=new EventSource(`/api/events?code=${me.code}&token=${me.token}`);\n  e.onopen=()=>{$('toast').hidden=true};\n  e.onmessage=ev=>{const n=JSON.parse(ev.data),mine=isMine(n)&&!(S&&isMine(S));if(S&&(S.hv!==n.hv||S.phase!==n.phase))sel=[],to=null;S=n;S.at=Date.now();render();if(mine)navigator.vibrate?.(80)};\n  e.addEventListener('gone',()=>quit('Je doet niet meer mee aan dit spel.'));\n  e.onerror=async()=>{if(es!==e)return;toast('Verbinding kwijt. Opnieuw verbinden…',0);\n    if(e.readyState!==2)return;\n    const r=await fetch(e.url,{signal:AbortSignal.timeout(4000)}).catch(()=>null);const st=r?.status;r?.body?.cancel();\n    if(es!==e)return;if(st===404)quit('Dit spel bestaat niet meer.');else setTimeout(()=>es===e&&connect(),2000)}};\nconst act=async(type,x={})=>{if(busy)return;busy=true;try{return await post('/api/act',{code:me.code,token:me.token,type,hv:S.hv,...x})}catch(e){e.status===404?quit(e.message):toast(e.message||'Geen verbinding.')}finally{busy=false}};\nconst enter=async url=>{const name=$('name').value.trim(),code=$('code').value.trim();if(!name){toast('Vul je naam in.');return $('name').focus()}\n  if(url.endsWith('join')&&code.length!==4){toast('Vul de spelcode van 4 letters in.');return $('code').focus()}\n  try{me=await post(url,{name,code});save();try{localStorage.setItem(KEY+'-naam',name)}catch{}history.replaceState(null,'','/');seen=0;connect()}catch(e){toast(e.status?e.message:'Geen verbinding met de server.')}};\n$('home').onsubmit=e=>{e.preventDefault();enter('/api/join')};$('make').onclick=()=>enter('/api/create');\n\nconst isMine=s=>s.turn===s.me||(s.phase==='play'&&s.m.i===8&&!s.players[s.me].done)||(['pass','target'].includes(s.phase)&&!s.players[s.me].done)||(s.phase==='swap'&&(s.swap.to??s.swap.from)===s.me);\nconst nm=i=>i===S.me?'jij':esc(S.players[i].name),Nm=i=>i===S.me?'Jij':esc(S.players[i].name);\nconst slag=n=>`${n} ${n===1?'slag':'slagen'}`;\nconst inner=(x,v)=>x==='J'?flame+(v===undefined?'':`<b>${v}</b>`)+'<small>Joker</small>':`<b>${x}</b>`;\nconst look=x=>x==='J'?'jok':`num ${band(x)}`;\nconst face=t=>'card'in t?`<div class=\"c ${look(t.card)}\" data-n=\"${t.card}\">${inner(t.card,t.val)}</div>`:`<div class=\"c back\">${back}</div>`;\n\nfunction lobby(){page('lobby');const l={none:'Geen',normal:'Gewoon',all:'Ook expert'};\n  $('lobby').innerHTML=`<h2 style=\"text-align:center\">Spelcode</h2><div class=\"code\">${me.code}</div><button data-a=\"share\">Deel de link</button>\n  <ul class=\"list\">${S.players.map((q,i)=>`<li class=\"${q.on?'':'off'}\"><span>${esc(q.name)}${i===S.me?' <small>(jij)</small>':''}${q.host?' <small>host</small>':''}${q.on?'':' <small>offline</small>'}</span>${S.host&&i!==S.me?`<button data-a=\"kick\" data-id=\"${q.id}\">Verwijder</button>`:''}</li>`).join('')}</ul>\n  <h3>Missies</h3><div class=\"seg\">${Object.entries(l).map(([k,v])=>`<button data-a=\"missions\" data-v=\"${k}\" class=\"${S.missions===k?'sel':''}\" aria-pressed=\"${S.missions===k}\" ${S.host?'':'disabled'}>${v}</button>`).join('')}</div>\n  <p>Het spel stopt zodra iemand ${S.end} Pilis heeft. Wie dan de minste heeft, wint.</p>\n  ${S.host?`<button class=\"big\" data-a=\"start\" ${S.players.length<2?'disabled':''}>${S.players.length<2?'Wacht op spelers':'Start het spel'}</button>`:'<p style=\"text-align:center\"><b>Wacht tot de host start.</b></p>'}\n  <button data-a=\"leave\">Spel verlaten</button>`}\n\nfunction result(){page('lobby');$('dj').close();$('dm').close();const o=S.phase==='over',ps=[...S.players].sort((a,b)=>a.pilis-b.pilis),w=ps.filter(q=>q.pilis===ps[0].pilis);\n  $('lobby').innerHTML=`<svg viewBox=\"0 0 300 120\" aria-hidden=\"true\">${p(150,60,1.5)}</svg><h1 style=\"font-size:32px\">${o?`${w.map(q=>esc(q.name)).join(' en ')} ${w.length>1?'winnen':'wint'}!`:S.aborted?'Ronde gestopt':`Einde van ronde ${S.round}`}</h1>\n  ${S.aborted?'<p style=\"text-align:center\">Er is een speler weg. Deze ronde telt niet mee.</p>':''}\n  <ul class=\"list\">${ps.map(q=>`<li class=\"${q.on?'':'off'}\"><span>${esc(q.name)}<br><small>${S.aborted||q.bet===null?'':`Inzet ${q.bet}, gewonnen ${q.won}${q.extra?`, straf ${q.extra}`:''}${q.target!=null?`, koos ${esc(S.players[q.target].name)}`:''} (${q.delta<0?'−'+-q.delta:'+'+q.delta})`}</small></span><b>${q.pilis} ${pep}</b>${S.host&&q.id!==S.players[S.me].id?`<button data-a=\"kick\" data-id=\"${q.id}\" aria-label=\"Verwijder ${esc(q.name)}\">×</button>`:''}</li>`).join('')}</ul>\n  ${S.host?`<button class=\"big\" data-a=\"${o?'again':'start'}\">${o?'Nog een spel':'Volgende ronde'}</button>`:`<p style=\"text-align:center\"><b>Wacht tot de host verdergaat.</b></p>`}\n  <button data-a=\"leave\">Spel verlaten</button>`}\n\nfunction mission(){$('dm').className=S.m.i>8?'x':'';$('dmb').innerHTML=`${svg(S.m.i,S.m)}<div class=\"in\"><h2>${title(S.m)}</h2><p>${text(S.m)}</p><p><b>${S.m.h} kaarten per speler</b>, ronde ${S.round}. ${Nm(S.dealer)} begint.</p><button class=\"big\" data-a=\"ok\">Begrepen</button><button data-a=\"menu\">Spelopties</button></div>`;if(!$('dm').open)$('dm').showModal()}\nfunction menu(){$('dmb').innerHTML=`<div class=\"in\"><h2>Spelopties</h2><p>Spelcode ${me.code}</p>${S.host?S.players.map((q,i)=>i===S.me?'':`<button data-a=\"kick\" data-id=\"${q.id}\">Verwijder ${esc(q.name)}</button>`).join('')+'<p>Na verwijderen stopt deze ronde zonder Pilis.</p>':''}<button data-a=\"leave\">Spel verlaten</button><button class=\"big\" data-a=\"ok\">Terug naar het spel</button></div>`}\n\nfunction game(){page('game');const P=S.players,m=S.m,self=P[S.me],ph=S.phase,mine=isMine(S);\n  if(seen!==S.round){seen=S.round;mission()}\n  $('top').innerHTML=`<button id=\"mis\" data-a=\"mission\" class=\"${m.i>8?'x':''}\">${svg(m.i,m)}<span>${title(m)}<small>Ronde ${S.round}, ${slag(S.tricks)}${m.i===13?': '+m.g.join(', '):m.i===2?`, geen ${m.n}`:''}</small></span></button>`;\n  $('ps').innerHTML=P.map((q,i)=>`<div class=\"pl ${S.turn===i?'turn':''} ${q.on?'':'off'}\"><strong>${i===S.me?'Jij':esc(q.name)}</strong>${q.pilis} ${pep}<br>${q.bet===null?(q.on?'geen inzet':'offline'):`won ${q.won} van ${q.bet}`}${q.done?' ✓':''}${q.hand?`<div class=\"h\">${q.hand.map(x=>`<i class=\"${x==='J'?'':band(x)}\">${x==='J'?'Jok':x}</i>`).join('')}</div>`:''}</div>`).join('');\n  const T=S.table.map(t=>`<div class=\"${S.winner===t.p?'win':''}\">${face(t)}<span>${Nm(t.p)}</span></div>`).join('');\n  const sum=P.reduce((a,q)=>a+(q.bet??0),0);\n  $('table').innerHTML=ph==='trick'?`<div id=\"cards\">${T}</div><h3>${Nm(S.winner)} wint de slag</h3>${S.note?`<p>+1 Pili: ${S.note}</p>`:''}`\n    :ph==='bet'?`<h3>Inzetten</h3><div id=\"cards\">${P.map((q,i)=>q.bet===null?'':`<div><div class=\"c\">${q.bet}</div><span>${Nm(i)}</span></div>`).join('')}</div><p>Samen ${sum} ingezet op ${slag(S.tricks)}</p>`\n    :ph==='play'?`<p>Slag ${S.trick} van ${S.tricks}</p>${T?`<div id=\"cards\">${T}</div>`:'<h3>De tafel is leeg</h3>'}`\n    :`<h3>${ph==='pass'?'Kaarten doorgeven':ph==='target'?'Pilis delen':'Kaarten ruilen'}</h3><p>${ph==='swap'?`${Nm(S.swap.from)} ${S.swap.to===null?'kiest een speler en een kaart':`ruilt met ${nm(S.swap.to)}`}`:'✓ betekent klaar'}</p>`;\n  // eigen hand\n  const pickable=(ph==='play'||ph==='pass'||ph==='swap')&&mine;\n  $('hand').innerHTML=Array.from({length:S.count},(_,i)=>{const x=S.hand?.[i]??(S.forced===i?'J':null),no=ph==='play'&&!S.legal.includes(i);\n    return`<button class=\"c ${x===null?'back':look(x)} ${sel.includes(i)?'sel':''} ${no?'no':''}\" data-n=\"${x??''}\" data-c=\"${i}\" ${pickable&&!no?'':'disabled'} aria-label=\"${x===null?`Dichte kaart ${i+1}`:x==='J'?'Joker':`Kaart ${x}`}\" aria-pressed=\"${sel.includes(i)}\">${x===null?back:inner(x)}</button>`}).join('');\n  let msg='',a='';\n  const wait=i=>i===null?'Wacht op de anderen.':`${esc(P[i].name)} is aan de beurt.`+(P[i].on?'':' Deze speler is offline.');\n  const people=()=>P.map((q,i)=>i===S.me?'':`<button class=\"p ${to===q.id?'sel':''}\" data-to=\"${q.id}\" aria-pressed=\"${to===q.id}\">${esc(q.name)}</button>`).join('');\n  if(ph==='bet'){msg=mine?'Hoeveel slagen win jij?':self.bet!==null?`Jouw inzet: ${self.bet}. ${wait(S.turn)}`:wait(S.turn);\n    if(S.peek.can)a+='<button class=\"big\" data-a=\"peek\">Bekijk je kaarten 3 seconden</button>';\n    if(S.bets)a+=S.bets.map(b=>`<button class=\"n\" data-a=\"bet\" data-v=\"${b}\">${b}</button>`).join('')}\n  else if(ph==='pass'){msg=mine?`Kies ${m.x} ${m.x>1?'kaarten':'kaart'} voor ${esc(P[(S.me+(m.r==='links'?1:P.length-1))%P.length].name)}.`:'Wacht op de anderen.';if(mine)a=`<button class=\"big\" data-a=\"pass\" ${sel.length===m.x?'':'disabled'}>Geef door</button>`}\n  else if(ph==='target'){msg=mine?'Van wie krijg je straks ook de Pilis?':'Wacht op de anderen.';if(mine)a=people()+`<button class=\"big\" data-a=\"target\" ${to?'':'disabled'}>Bevestig</button>`}\n  else if(ph==='swap'){const first=S.swap.to===null;msg=!mine?'Wacht op de ruil.':first?'Kies een kaart en een speler om mee te ruilen.':`${esc(P[S.swap.from].name)} ruilt met jou. Welke kaart geef je?`;if(mine)a=(first?people():'')+`<button class=\"big\" data-a=\"swap\" ${sel.length&&(to||!first)?'':'disabled'}>Ruil</button>`}\n  else if(ph==='play'){msg=mine?(S.forced!==null?'Dit is een Joker. Kies een waarde.':'Jij bent aan de beurt.'):S.m.i===8?'Wacht op de anderen.':wait(S.turn);if(mine)a=`<button class=\"big\" data-a=\"play\" ${sel.length?'':'disabled'}>${sel.length?'Leg op tafel':'Kies een kaart'}</button>`}\n  else msg=`Jij hebt ${self.won} van ${slag(self.bet)}.`;\n  $('msg').textContent='';$('msg').innerHTML=msg;$('acts').innerHTML=a;\n  if($('dj').open&&(!mine||ph!=='play'))$('dj').close()}\nconst render=()=>S.phase==='lobby'?(seen=0,$('dm').close(),$('dj').close(),lobby()):S.phase==='end'||S.phase==='over'?result():game();\n\nconst setJ=v=>{$('jr').value=v;$('jv').textContent=$('jr').value};\n$('jr').oninput=()=>setJ($('jr').value);\nconst play=async v=>{const r=await act('play',{card:jc,...(v===undefined?{}:{value:v})});if(r?.joker!==undefined){setJ(S.m.i===9?0:56);$('jno').hidden=S.m.i===16;$('dj').showModal()}};\n$('jok').onclick=()=>{$('dj').close();play(+$('jr').value)};$('jno').onclick=()=>$('dj').close();\ndocument.addEventListener('click',async e=>{const b=e.target.closest('button');if(!b||b.disabled)return;const d=b.dataset;\n  if(d.j){const v=+d.j;setJ(Math.abs(v)===1?Math.min(56,Math.max(0,+$('jr').value+v)):v);return}\n  if(d.c){const i=+d.c,max=S.phase==='pass'?S.m.x:1;sel=sel.includes(i)?sel.filter(x=>x!==i):[...sel,i].slice(-max);return render()}\n  if(d.to){to=d.to;return render()}\n  switch(d.a){\n    case'mission':return mission();case'menu':return menu();case'ok':return $('dm').close();\n    case'share':{const url=location.origin+'/?code='+me.code;try{if(navigator.share)await navigator.share({title:'Pili Pili',text:'Doe mee met Pili Pili',url});else{await navigator.clipboard.writeText(url);toast('Link gekopieerd.')}}catch(x){if(x.name!=='AbortError')toast(url,9000)}return}\n    case'kick':case'leave':if(d.sure){$('dm').close();const r=await act(d.a,{id:d.id});if(d.a==='leave'&&r)quit();return}\n      d.sure=1;b.textContent=d.a==='leave'?'Zeker weten? Tik nog eens':'Zeker?';return;\n    case'missions':return act('missions',{value:d.v});case'bet':return act('bet',{value:+d.v});\n    case'pass':return act('pass',{cards:sel});case'target':return act('target',{id:to});case'swap':return act('swap',{id:to,card:sel[0]});\n    case'play':jc=sel[0];return play();\n    case'start':case'again':case'peek':return act(d.a)}});\ndocument.addEventListener('visibilitychange',()=>{if(!document.hidden&&me&&es?.readyState===2)connect()});\nconst q=new URLSearchParams(location.search).get('code');\ntry{$('name').value=localStorage.getItem(KEY+'-naam')||''}catch{}\nif(q)$('code').value=q.slice(0,4).toUpperCase();\nif(me?.code&&me?.token&&(!q||q.toUpperCase()===me.code))connect();else{me=null;page('home')}\n}</script></body></html>\n";
const rooms = new Map(); // code -> { g, conns: Map(res -> speler), timer, used }

const newCode = () => { for (;;) { const c = Array.from({ length: 4 }, () => LETTERS[randomInt(LETTERS.length)]).join(''); if (!rooms.has(c)) return c; } };
const send = (res, status, data) => { res.writeHead(status, { 'content-type': 'application/json; charset=utf-8', 'cache-control': 'no-store' }); res.end(JSON.stringify(data)); };
const push = r => { for (const [res, p] of r.conns) res.write(`data: ${JSON.stringify(G.view(r.g, p))}\n\n`); };
const find = (code, token) => {
  const r = rooms.get(String(code || '').toUpperCase()), p = token && r?.g.players.find(q => q.token === token);
  return p ? { r, p } : null;
};
function drop(r, res) { const p = r.conns.get(res); if (p && r.conns.delete(res)) p.on--; }
function schedule(r) {
  clearTimeout(r.timer);
  if (r.g.phase === 'trick') r.timer = setTimeout(() => { G.tick(r.g); push(r); }, TRICK_MS);
}
function body(req) {
  return new Promise((ok, no) => {
    let s = '';
    req.on('data', d => { s += d; if (s.length > 2000) { no(Object.assign(new Error('Te groot.'), { user: true })); req.destroy(); } });
    req.on('end', () => { try { const o = JSON.parse(s); ok(o && typeof o === 'object' ? o : {}); } catch { no(Object.assign(new Error('Ongeldig bericht.'), { user: true })); } });
    req.on('error', no);
  });
}
async function api(url, req, res) {
  const b = await body(req);
  if (url === '/api/create') {
    if (rooms.size >= MAX_ROOMS) return send(res, 503, { error: 'Het is nu te druk. Probeer het later opnieuw.' });
    const g = G.create(), p = G.join(g, b.name), code = newCode();
    rooms.set(code, { g, conns: new Map(), timer: null, used: Date.now() });
    return send(res, 200, { code, token: p.token });
  }
  if (url === '/api/join') {
    const code = String(b.code || '').trim().toUpperCase(), r = rooms.get(code);
    if (!r) return send(res, 404, { error: 'Geen spel gevonden met deze code.' });
    const p = G.join(r.g, b.name); r.used = Date.now(); push(r);
    return send(res, 200, { code, token: p.token });
  }
  if (url === '/api/act') {
    const f = find(b.code, b.token);
    if (!f) return send(res, 404, { error: 'Dit spel bestaat niet meer.' });
    const { r, p } = f, phase = r.g.phase, out = G.act(r.g, p, b); r.used = Date.now();
    for (const [c, q] of [...r.conns]) if (!r.g.players.includes(q)) { drop(r, c); c.end('event: gone\ndata: {}\n\n'); }
    if (!r.g.players.length) { clearTimeout(r.timer); rooms.delete(String(b.code).toUpperCase()); return send(res, 200, {}); }
    if (r.g.phase !== phase) schedule(r);
    if (b.type === 'peek') setTimeout(() => push(r), G.PEEK_MS + 50);
    push(r);
    return send(res, 200, out);
  }
  send(res, 404, { error: 'Niet gevonden.' });
}
function stream(url, req, res) {
  const f = find(url.searchParams.get('code'), url.searchParams.get('token'));
  if (!f) return send(res, 404, { error: 'Dit spel bestaat niet meer.' });
  const { r, p } = f;
  res.writeHead(200, { 'content-type': 'text/event-stream', 'cache-control': 'no-store, no-transform', 'x-accel-buffering': 'no' });
  res.write('retry: 1500\n\n');
  r.conns.set(res, p); p.on++; push(r);
  const bye = () => { if (r.conns.has(res)) { drop(r, res); push(r); } };
  req.on('close', bye); res.on('error', bye);
}
const server = http.createServer((req, res) => {
  const url = new URL(req.url, 'http://x');
  if (req.method === 'POST') return api(url.pathname, req, res).catch(e => { if (!e.user) console.error(e); if (!res.headersSent) send(res, e.user ? 400 : 500, { error: e.user ? e.message : 'Er ging iets mis op de server.' }); });
  if (url.pathname === '/api/events') return stream(url, req, res);
  if (url.pathname === '/') { res.writeHead(200, { 'content-type': 'text/html; charset=utf-8', 'cache-control': 'no-cache', 'referrer-policy': 'no-referrer', 'x-content-type-options': 'nosniff' }); return res.end(PAGE); }
  send(res, 404, { error: 'Niet gevonden.' });
});
setInterval(() => { for (const r of rooms.values()) for (const c of r.conns.keys()) c.write(':\n\n'); }, 20e3).unref();
setInterval(() => { for (const [k, r] of rooms) if (!r.conns.size && Date.now() - r.used > IDLE) { clearTimeout(r.timer); rooms.delete(k); } }, 60e3).unref();
server.listen(PORT, () => console.log(`Pili Pili draait op http://localhost:${PORT}`));
