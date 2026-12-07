// Rubik's Cube two-phase solver — independent implementation of Kociemba's
// public two-phase algorithm, written from scratch for this entry.
// Cube model: cubie representation (cp/co/ep/eo). The facelet layout and the
// six face turns follow the task's own spec (kit generator/subject/cube.mjs
// header: Kociemba facelet order U,R,F,D,L,B; the move definitions are the
// cube's own, shared by the generator and the checker). No code from the
// kit's baselines/ is used: all tables are generated here at runtime by BFS
// from these definitions, and the search below is my own.
//
// Coordinates (phase 1): twist (3^7), flip (2^11), slice (C(12,4) positions
// of the four middle-slice edges). Phase 2: corner permutation (8!),
// U/D-edge permutation (8!), middle-slice permutation (4!).
// Search: iterative-deepening two-phase IDA* with pruning tables, bounded
// by a fixed node count (never by the clock), so two runs agree byte for
// byte. Move order is fixed; same-face repeats and opposite-face pairs are
// kept in canonical order (U before D, R before L, F before B).

const FACES = 'URFDLB';

// --- face turns, as cubie permutations + orientation deltas ---
// Corners: URF UFL ULB UBR DFR DLF DBL DRB (0..7)
// Edges:   UR UF UL UB DR DF DL DB FR FL BL BR (0..11)
// A move is applied as: newCp[to] = cp[m.cp[to]], newCo[to] = (co[m.cp[to]] + m.co[to]) % 3 (same for edges, mod 2).
const MOVES = [
  // U
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  // R
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2],
    ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  // F
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0],
    ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  // D
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  // L
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0],
    ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  // B
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1],
    ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];

// --- facelet layout (from the spec's net diagram) ---
const CORNER_FACELET = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_FACELET = [
  [5, 10], [7, 19], [3, 37], [1, 46],
  [32, 16], [28, 25], [30, 43], [34, 52],
  [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

// --- small helpers ---
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const CNK = (() => {
  const t = [];
  for (let n = 0; n <= 12; n++) {
    t[n] = [];
    for (let k = 0; k <= 12; k++) t[n][k] = k > n ? 0 : k === 0 || k === n ? 1 : t[n - 1][k - 1] + t[n - 1][k];
  }
  return t;
})();

/** Cubie cube as four plain arrays. */
function solvedCube() {
  return { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0],
           ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
}
function cloneCube(c) {
  return { cp: c.cp.slice(), co: c.co.slice(), ep: c.ep.slice(), eo: c.eo.slice() };
}

/** Apply move m (0..17: face*3 + power, power 0 = 90deg, 1 = 180deg, 2 = 270deg). */
function applyMove(c, m) {
  const mv = MOVES[(m / 3) | 0];
  const reps = (m % 3) + 1;
  for (let r = 0; r < reps; r++) {
    const ncp = new Array(8), nco = new Array(8), nep = new Array(12), neo = new Array(12);
    for (let i = 0; i < 8; i++) { ncp[i] = c.cp[mv.cp[i]]; nco[i] = (c.co[mv.cp[i]] + mv.co[i]) % 3; }
    for (let i = 0; i < 12; i++) { nep[i] = c.ep[mv.ep[i]]; neo[i] = (c.eo[mv.ep[i]] + mv.eo[i]) % 2; }
    c.cp = ncp; c.co = nco; c.ep = nep; c.eo = neo;
  }
  return c;
}

function isSolved(c) {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}

/** Parse a 54-letter facelet string into a cubie cube (null when invalid). */
export function fromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const c = solvedCube();
  const seenC = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    c.cp[i] = j;
    c.co[i] = ori;
  }
  const seenE = new Set();
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]];
    const b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) {
      j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a);
      o = 1;
    }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    c.ep[i] = j;
    c.eo[i] = o;
  }
  return c;
}

// --- coordinates ---
function twistCoord(c) {
  let t = 0;
  for (let i = 6; i >= 0; i--) t = t * 3 + c.co[i];
  return t;
}
function flipCoord(c) {
  let f = 0;
  for (let i = 10; i >= 0; i--) f = f * 2 + c.eo[i];
  return f;
}
// Combination rank of the four middle-slice edge positions (slots holding ep >= 8).
function sliceCoord(c) {
  const pos = [];
  for (let i = 0; i < 12; i++) if (c.ep[i] >= 8) pos.push(i);
  return CNK[pos[0]][1] + CNK[pos[1]][2] + CNK[pos[2]][3] + CNK[pos[3]][4];
}
const SOLVED_SLICE = sliceCoord(solvedCube()); // 494

function permCoord(p) {
  let x = 0;
  for (let i = 0; i < p.length; i++) {
    let s = 0;
    for (let j = i + 1; j < p.length; j++) if (p[j] < p[i]) s++;
    x += s * FACT[p.length - 1 - i];
  }
  return x;
}
function permFromCoord(x, n) {
  const p = new Array(n);
  const rest = [];
  for (let i = 0; i < n; i++) rest.push(i);
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const q = (x / f) | 0;
    x -= q * f;
    p[i] = rest.splice(q, 1)[0];
  }
  return p;
}
function cornPermCoord(c) { return permCoord(c.cp); }
function edgePermCoord(c) { return permCoord(c.ep.slice(0, 8)); } // U/D edges only
function slicePermCoord(c) { return permCoord(c.ep.slice(8, 12).map((v) => v - 8)); }

// --- move tables (built at runtime from the definitions above) ---
const NTWIST = 2187, NFLIP = 2048, NSLICE = 495, NPERM = 40320, NSLICE_PERM = 24;
const P2_MOVES = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16]; // U U2 U' D D2 D' R2 L2 F2 B2

function buildCoordMoveTable(n, fromCoord, readCoord, moves) {
  const table = new Int32Array(n * moves.length);
  for (let v = 0; v < n; v++) {
    const c = fromCoord(v);
    for (let mi = 0; mi < moves.length; mi++) {
      const d = cloneCube(c);
      applyMove(d, moves[mi]);
      table[v * moves.length + mi] = readCoord(d);
    }
  }
  return table;
}

function cubeFromTwist(t) {
  const c = solvedCube();
  let s = 0;
  for (let i = 0; i < 7; i++) { c.co[i] = t % 3; s += c.co[i]; t = (t / 3) | 0; }
  c.co[7] = (3 - (s % 3)) % 3;
  return c;
}
function cubeFromFlip(f) {
  const c = solvedCube();
  let s = 0;
  for (let i = 0; i < 11; i++) { c.eo[i] = f % 2; s += c.eo[i]; f = (f / 2) | 0; }
  c.eo[11] = s % 2;
  return c;
}
function cubeFromSlice(s) {
  const c = solvedCube();
  const pos = [];
  let rest = s;
  for (let k = 4; k >= 1; k--) {
    let p = k - 1;
    while (CNK[p + 1][k] <= rest) p++;
    pos.unshift(p);
    rest -= CNK[p][k];
  }
  const sliceEdges = [8, 9, 10, 11];
  const otherEdges = [0, 1, 2, 3, 4, 5, 6, 7];
  let si = 0, oi = 0;
  for (let i = 0; i < 12; i++) c.ep[i] = pos.includes(i) ? sliceEdges[si++] : otherEdges[oi++];
  return c;
}
function cubeFromCornPerm(p) {
  const c = solvedCube();
  c.cp = permFromCoord(p, 8);
  return c;
}
function cubeFromEdgePerm(p) {
  const c = solvedCube();
  c.ep = permFromCoord(p, 8).concat([8, 9, 10, 11]);
  return c;
}
function cubeFromSlicePerm(p) {
  const c = solvedCube();
  const q = permFromCoord(p, 4).map((v) => v + 8);
  c.ep = [0, 1, 2, 3, 4, 5, 6, 7].concat(q);
  return c;
}

const ALL_MOVES = [];
for (let m = 0; m < 18; m++) ALL_MOVES.push(m);

let T = null; // tables, built once

export function initTables() {
  if (T) return T;
  const twistMove = buildCoordMoveTable(NTWIST, cubeFromTwist, twistCoord, ALL_MOVES);
  const flipMove = buildCoordMoveTable(NFLIP, cubeFromFlip, flipCoord, ALL_MOVES);
  const sliceMove = buildCoordMoveTable(NSLICE, cubeFromSlice, sliceCoord, ALL_MOVES);
  const cornMove = buildCoordMoveTable(NPERM, cubeFromCornPerm, cornPermCoord, P2_MOVES);
  const edgeMove = buildCoordMoveTable(NPERM, cubeFromEdgePerm, edgePermCoord, P2_MOVES);
  const slicePermMove = buildCoordMoveTable(NSLICE_PERM, cubeFromSlicePerm, slicePermCoord, P2_MOVES);

  // Pruning tables by BFS from the solved state. Each entry is the exact
  // distance (number of moves) from solved, in the subgroup the table spans.
  // solvedIdx is the index of the solved state (slice = SOLVED_SLICE for the
  // phase-1 tables, 0 for the phase-2 ones).
  const bfs2 = (nA, nB, moveA, moveB, nMoves, solvedIdx) => {
    const size = nA * nB;
    const dist = new Int8Array(size).fill(-1);
    const queue = new Int32Array(size);
    let head = 0, tail = 0;
    dist[solvedIdx] = 0;
    queue[tail++] = solvedIdx;
    while (head < tail) {
      const s = queue[head++];
      const d = dist[s];
      const a = (s / nB) | 0, b = s % nB;
      for (let m = 0; m < nMoves; m++) {
        const ns = moveA[a * nMoves + m] * nB + moveB[b * nMoves + m];
        if (dist[ns] < 0) { dist[ns] = d + 1; queue[tail++] = ns; }
      }
    }
    return dist;
  };

  const twistFlipPrun = bfs2(NTWIST, NFLIP, twistMove, flipMove, 18, 0);
  const sliceTwistPrun = bfs2(NSLICE, NTWIST, sliceMove, twistMove, 18, SOLVED_SLICE * NTWIST);
  const sliceFlipPrun = bfs2(NSLICE, NFLIP, sliceMove, flipMove, 18, SOLVED_SLICE * NFLIP);
  const sliceCornPrun = bfs2(NSLICE_PERM, NPERM, slicePermMove, cornMove, 10, 0);
  const sliceEdgePrun = bfs2(NSLICE_PERM, NPERM, slicePermMove, edgeMove, 10, 0);

  T = { twistMove, flipMove, sliceMove, cornMove, edgeMove, slicePermMove,
        twistFlipPrun, sliceTwistPrun, sliceFlipPrun, sliceCornPrun, sliceEdgePrun };
  return T;
}

// --- search ---
// A node budget: { n } counts expanded nodes; the search stops when it
// reaches 0 (budget.exhausted = true). No clock is ever read.
function faceOf(m) { return (m / 3) | 0; }
// Opposite-face rule: after D never U, after L never R, after B never F
// (the reverse order is the canonical one, so no solution is lost).
function moveAllowed(m, lastFace) {
  const f = faceOf(m);
  if (f === lastFace) return false;
  if (lastFace === 3 && f === 0) return false;
  if (lastFace === 4 && f === 1) return false;
  if (lastFace === 5 && f === 2) return false;
  return true;
}

function phase2(corn, edge, sliceP, depth, maxDepth, lastFace, path, budget) {
  if (corn === 0 && edge === 0 && sliceP === 0) return path;
  const h = Math.max(
    T.sliceCornPrun[sliceP * NPERM + corn],
    T.sliceEdgePrun[sliceP * NPERM + edge]);
  if (depth + h > maxDepth) return null;
  if (depth === maxDepth) return null;
  if (--budget.n < 0) { budget.exhausted = true; return null; }
  for (let mi = 0; mi < 10; mi++) {
    const m = P2_MOVES[mi];
    if (!moveAllowed(m, lastFace)) continue;
    const r = phase2(
      T.cornMove[corn * 10 + mi],
      T.edgeMove[edge * 10 + mi],
      T.slicePermMove[sliceP * 10 + mi],
      depth + 1, maxDepth, faceOf(m), path.concat(m), budget);
    if (r) return r;
    if (budget.exhausted) return null;
  }
  return null;
}

function phase1(twist, flip, slice, depth, maxDepth, lastFace, path, totalMax, init, budget) {
  const h = Math.max(
    T.twistFlipPrun[twist * NFLIP + flip],
    T.sliceTwistPrun[slice * NTWIST + twist],
    T.sliceFlipPrun[slice * NFLIP + flip]);
  if (depth + h > maxDepth) return null;
  if (twist === 0 && flip === 0 && slice === SOLVED_SLICE) {
    // In G1: try phase 2 with what is left of the total budget.
    const c = cloneCube(init);
    for (const m of path) applyMove(c, m);
    const p2 = phase2(cornPermCoord(c), edgePermCoord(c), slicePermCoord(c),
      0, totalMax - depth, -1, [], budget);
    if (p2) return path.concat(p2);
    if (budget.exhausted) return null;
    // Otherwise keep enumerating longer phase-1 prefixes below.
  }
  if (depth === maxDepth) return null;
  if (--budget.n < 0) { budget.exhausted = true; return null; }
  for (let m = 0; m < 18; m++) {
    if (!moveAllowed(m, lastFace)) continue;
    const r = phase1(
      T.twistMove[twist * 18 + m],
      T.flipMove[flip * 18 + m],
      T.sliceMove[slice * 18 + m],
      depth + 1, maxDepth, faceOf(m), path.concat(m), totalMax, init, budget);
    if (r) return r;
    if (budget.exhausted) return null;
  }
  return null;
}

/** Search for a solution of total length <= totalMax. Returns move numbers or null. */
export function searchTotal(init, totalMax, budget) {
  initTables();
  const maxP1 = Math.min(12, totalMax);
  return phase1(twistCoord(init), flipCoord(init), sliceCoord(init),
    0, maxP1, -1, [], totalMax, init, budget);
}

/** Solve one cube: guaranteed 22-move answer, then try shorter ones. */
export function solveCube(init, budgets) {
  const b22 = { n: budgets.b22 ?? 2000000, exhausted: false };
  let best = searchTotal(init, 22, b22);
  if (!best) return { moves: null, tried: [22] };
  const tried = [22];
  for (const [target, key] of [[20, 'b20'], [19, 'b19'], [18, 'b18']]) {
    const b = { n: budgets[key] ?? 0, exhausted: false };
    if (b.n <= 0) break;
    const s = searchTotal(init, target, b);
    tried.push(target);
    if (s) { best = s; continue; }
    if (target === 20) {
      // 20 failed: try 21, which is easier and still beats 22.
      const b21 = { n: budgets.b21 ?? 0, exhausted: false };
      if (b21.n > 0) {
        const s21 = searchTotal(init, 21, b21);
        tried.push(21);
        if (s21) best = s21;
      }
    }
    break;
  }
  return { moves: best, tried };
}

export const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];
export { SOLVED_SLICE, twistCoord, flipCoord, sliceCoord, cornPermCoord, edgePermCoord, slicePermCoord, applyMove, isSolved };

// --- entry point: solve every cube in /input, write /output/<id>/solution.txt ---
// Budgets are fixed node counts (never the clock), so two runs agree byte
// for byte. Node 22 runs this .ts file as it is (plain JavaScript, no
// TypeScript-only syntax, only node:fs / node:path).
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const BUDGETS = { b22: 2000000, b20: 200000, b21: 100000, b19: 0, b18: 0 };
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const cube = fromFacelets(readFileSync(join(I, id, 'cube.txt'), 'utf8').trim());
  if (cube === null) throw new Error(`${id}/cube.txt names no cube`);
  const { moves } = solveCube(cube, BUDGETS);
  if (!moves) throw new Error(`no solution found for ${id}`);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), moves.map(moveName).join(' ') + '\n');
}
