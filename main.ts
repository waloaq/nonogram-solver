// Nonogram solver for make.fun's "Build the best nonogram solver, 2 December 2026".
// One program, no dependencies, no network, no reading outside /input.
// Method: exact line solving (forward/backward DP over block placements), then
// depth-first search guided by loopy belief propagation: each row/column computes
// exact per-cell fill marginals with a weighted forward-backward DP over its block
// placements, rows and columns exchange extrinsic messages (damped, warm-started),
// and at each node every cell BP is near-certain about is fixed in one batch (with
// a single-cell branch on the most certain cell as fallback). Below a few hundred
// unknowns, probing runs at each node to catch dead ends early. Search limits
// are counted in line-DP runs, not time, so two runs write the same bytes.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// ---------- puzzle ----------

function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  return {
    width,
    height,
    rows: lines.slice(1, 1 + height).map(clue),
    cols: lines.slice(1 + height, 1 + height + width).map(clue),
  };
}

function lineClue(cells) {
  const out = [];
  let run = 0;
  for (const c of cells) {
    if (c === FILLED) run++;
    else if (run > 0) {
      out.push(run);
      run = 0;
    }
  }
  if (run > 0) out.push(run);
  return out;
}

function verify(p, grid) {
  const { width: W, height: H } = p;
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < H; y++) {
    if (!same(lineClue(grid.subarray(y * W, (y + 1) * W)), p.rows[y])) return false;
  }
  for (let x = 0; x < W; x++) {
    const col = Array.from({ length: H }, (_, y) => grid[y * W + x]);
    if (!same(lineClue(col), p.cols[x])) return false;
  }
  return true;
}

// ---------- exact line solving ----------

// Solve one line exactly: every block placement consistent with `line` and
// `clue` is considered; `out` gets the cells all placements agree on.
// Returns false when no placement fits (contradiction).
function solveLine(line, clue, out) {
  const L = line.length;
  const k = clue.length;
  const prefE = new Int32Array(L + 1);
  const prefF = new Int32Array(L + 1);
  for (let i = 0; i < L; i++) {
    prefE[i + 1] = prefE[i] + (line[i] === EMPTY ? 1 : 0);
    prefF[i + 1] = prefF[i] + (line[i] === FILLED ? 1 : 0);
  }
  const noE = (a, b) => prefE[b] - prefE[a] === 0;
  const noF = (a, b) => prefF[b] - prefF[a] === 0;
  // fwd[j][i]: blocks 0..j-1 fit in [0, i).
  const W1 = L + 1;
  const fwd = new Uint8Array((k + 1) * W1);
  for (let i = 0; i <= L; i++) fwd[i] = noF(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    for (let i = 1; i <= L; i++) {
      let ok = fwd[j * W1 + i - 1] === 1 && line[i - 1] !== FILLED;
      const s = i - len;
      if (!ok && s >= 0 && noE(s, i)) {
        if (j === 1) ok = fwd[s] === 1;
        else ok = s >= 1 && line[s - 1] !== FILLED && fwd[(j - 1) * W1 + s - 1] === 1;
      }
      fwd[j * W1 + i] = ok ? 1 : 0;
    }
  }
  if (fwd[k * W1 + L] !== 1) return false;
  // bwd[j][i]: blocks j..k-1 fit in [i, L).
  const W2 = L + 2;
  const bwd = new Uint8Array((k + 1) * W2);
  for (let i = 0; i <= L; i++) bwd[k * W2 + i] = noF(i, L) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    for (let i = L - 1; i >= 0; i--) {
      let ok = line[i] !== FILLED && bwd[j * W2 + i + 1] === 1;
      const e = i + len;
      if (!ok && e <= L && noE(i, e)) {
        if (j === k - 1) ok = bwd[k * W2 + e] === 1;
        else ok = e < L && line[e] !== FILLED && bwd[(j + 1) * W2 + e + 1] === 1;
      }
      bwd[j * W2 + i] = ok ? 1 : 0;
    }
  }
  // A cell can be empty when some split of the blocks leaves it uncovered.
  const canE = new Uint8Array(L);
  for (let c = 0; c < L; c++) {
    if (line[c] === FILLED) continue;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W1 + c] === 1 && bwd[j * W2 + c + 1] === 1) {
        canE[c] = 1;
        break;
      }
    }
  }
  // A cell can be filled when some block placement covers it.
  const fillMark = new Int32Array(L + 1);
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= L; s++) {
      if (!noE(s, s + len)) continue;
      const left = j === 0 ? fwd[s] === 1 : s >= 1 && line[s - 1] !== FILLED && fwd[j * W1 + s - 1] === 1;
      if (!left) continue;
      const e = s + len;
      const right = j === k - 1 ? bwd[k * W2 + e] === 1 : e < L && line[e] !== FILLED && bwd[(j + 1) * W2 + e + 1] === 1;
      if (!right) continue;
      fillMark[s]++;
      fillMark[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += fillMark[c];
    const f = run > 0;
    const e = canE[c] === 1;
    if (!f && !e) return false;
    out[c] = f && e ? UNKNOWN : f ? FILLED : EMPTY;
  }
  return true;
}

// Line solving to a fixed point on `grid` (changed in place).
// Returns 'solved' | 'stuck' | 'contradiction'. Stops at the state's deadline
// or work limit with 'stuck'.
function lineSolve(p, grid, st, dirtyR = null, dirtyC = null) {
  const { width: W, height: H, rows, cols } = p;
  const rowDirty = dirtyR ?? new Uint8Array(H).fill(1);
  const colDirty = dirtyC ?? new Uint8Array(W).fill(1);
  const rowBuf = new Int8Array(W);
  const rowOut = new Int8Array(W);
  const colBuf = new Int8Array(H);
  const colOut = new Int8Array(H);
  for (let more = true; more; ) {
    more = false;
    for (let y = 0; y < H; y++) {
      if (!rowDirty[y]) continue;
      rowDirty[y] = 0;
      let unk = 0;
      for (let x = 0; x < W; x++) {
        rowBuf[x] = grid[y * W + x];
        if (rowBuf[x] === UNKNOWN) unk++;
      }
      if (unk === 0) continue;
      if (++st.work > st.workLimit || Date.now() > st.deadline) {
        st.timedOut = true;
        return 'stuck';
      }
      if (!solveLine(rowBuf, rows[y], rowOut)) return 'contradiction';
      for (let x = 0; x < W; x++) {
        if (rowOut[x] !== rowBuf[x]) {
          grid[y * W + x] = rowOut[x];
          colDirty[x] = 1;
          more = true;
        }
      }
    }
    for (let x = 0; x < W; x++) {
      if (!colDirty[x]) continue;
      colDirty[x] = 0;
      let unk = 0;
      for (let y = 0; y < H; y++) {
        colBuf[y] = grid[y * W + x];
        if (colBuf[y] === UNKNOWN) unk++;
      }
      if (unk === 0) continue;
      if (++st.work > st.workLimit || Date.now() > st.deadline) {
        st.timedOut = true;
        return 'stuck';
      }
      if (!solveLine(colBuf, cols[x], colOut)) return 'contradiction';
      for (let y = 0; y < H; y++) {
        if (colOut[y] !== colBuf[y]) {
          grid[y * W + x] = colOut[y];
          rowDirty[y] = 1;
          more = true;
        }
      }
    }
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
  return verify(p, grid) ? 'solved' : 'contradiction';
}

// ---------- probing ----------

// One trial: set `cell` to `value` on a copy and line-solve only its row/col.
function trial(p, grid, cell, value, st) {
  const g = grid.slice();
  g[cell] = value;
  const { width: W, height: H } = p;
  const dr = new Uint8Array(H);
  const dc = new Uint8Array(W);
  dr[(cell / W) | 0] = 1;
  dc[cell % W] = 1;
  const status = lineSolve(p, g, st, dr, dc);
  return { grid: g, status };
}

// Probing on `grid` (changed in place): every unknown cell is tried both
// ways; a value that contradicts is ruled out, and cells both trials agree
// on are set. Repeats until a full pass moves nothing.
function probe(p, grid, st) {
  let r = lineSolve(p, grid, st);
  if (r !== 'stuck') return r;
  for (let moved = true; moved; ) {
    moved = false;
    for (let cell = 0; cell < grid.length; cell++) {
      if (grid[cell] !== UNKNOWN) continue;
      if (st.timedOut) return 'stuck';
      const a = trial(p, grid, cell, FILLED, st);
      if (a.status === 'solved') {
        grid.set(a.grid);
        return 'solved';
      }
      const b = trial(p, grid, cell, EMPTY, st);
      if (b.status === 'solved' && a.status === 'contradiction') {
        grid.set(b.grid);
        return 'solved';
      }
      if (a.status === 'contradiction' && b.status === 'contradiction') return 'contradiction';
      if (a.status === 'contradiction') {
        grid.set(b.grid);
        moved = true;
        r = lineSolve(p, grid, st);
        if (r !== 'stuck') return r;
        continue;
      }
      if (b.status === 'contradiction') {
        grid.set(a.grid);
        moved = true;
        r = lineSolve(p, grid, st);
        if (r !== 'stuck') return r;
        continue;
      }
      let changed = false;
      for (let i = 0; i < grid.length; i++) {
        if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
          grid[i] = a.grid[i];
          changed = true;
        }
      }
      if (changed) {
        moved = true;
        r = lineSolve(p, grid, st);
        if (r !== 'stuck') return r;
      }
    }
  }
  return 'stuck';
}


// ---------- belief propagation ----------

const CLAMP = 1e-4;
let lmA = new Float64Array(0);
let lmB = new Float64Array(0);

// Weighted forward-backward over the block placements of one line.
// `pin[i]` is the incoming probability that cell i is filled; `fixed[i]` its
// known state. Writes into `post` the marginal P(filled) of each cell.
// Returns false when no placement fits.
function lineMarginals(L, pin, fixed, clue, post, F, B, diff) {
  const k = clue.length;
  const N = L + 1; // a virtual empty cell at index L
  const a = lmA;
  const b = lmB;
  for (let i = 0; i < L; i++) {
    if (fixed[i] === FILLED) {
      a[i] = 0;
      b[i] = 1;
    } else if (fixed[i] === EMPTY) {
      a[i] = 1;
      b[i] = 0;
    } else {
      const q = pin[i];
      if (q >= 0.5) {
        b[i] = 1;
        a[i] = (1 - q) / q;
      } else {
        a[i] = 1;
        b[i] = q / (1 - q);
      }
    }
  }
  a[L] = 1;
  b[L] = 0;
  const S = N + 1;
  // F[j*S+i]: weight of cells [0,i) holding exactly blocks 0..j-1, each with its trailing empty.
  F.fill(0, 0, (k + 1) * S);
  F[0] = 1;
  for (let j = 0; j <= k; j++) {
    const len = j < k ? clue[j] : 0;
    for (let i = 0; i < N; i++) {
      const f = F[j * S + i];
      if (f === 0) continue;
      F[j * S + i + 1] += f * a[i];
      if (j < k && i + len < N) {
        let w = f * a[i + len];
        for (let t = i; t < i + len && w !== 0; t++) w *= b[t];
        if (w !== 0) F[(j + 1) * S + i + len + 1] += w;
      }
    }
  }
  const Z = F[k * S + N];
  if (!(Z > 0)) return false;
  B.fill(0, 0, (k + 1) * S);
  B[k * S + N] = 1;
  for (let j = k; j >= 0; j--) {
    const len = j < k ? clue[j] : 0;
    for (let i = N - 1; i >= 0; i--) {
      let v = a[i] * B[j * S + i + 1];
      if (j < k && i + len < N) {
        let w = B[(j + 1) * S + i + len + 1];
        if (w !== 0) {
          w *= a[i + len];
          for (let t = i; t < i + len && w !== 0; t++) w *= b[t];
          v += w;
        }
      }
      B[j * S + i] = v;
    }
  }
  diff.fill(0, 0, N + 1);
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len < N; s++) {
      const f = F[j * S + s];
      if (f === 0) continue;
      const nb = B[(j + 1) * S + s + len + 1];
      if (nb === 0) continue;
      let w = f * nb * a[s + len];
      for (let t = s; t < s + len && w !== 0; t++) w *= b[t];
      if (w === 0) continue;
      diff[s] += w;
      diff[s + len] -= w;
    }
  }
  let run = 0;
  for (let i = 0; i < L; i++) {
    run += diff[i];
    let q = run / Z;
    if (q < 0) q = 0;
    else if (q > 1) q = 1;
    post[i] = q;
  }
  return true;
}

// Extrinsic message: the posterior divided by the incoming message, in odds.
function extrinsic(post, pin) {
  const pp = Math.min(1 - 1e-12, Math.max(1e-12, post));
  const o = (pp / (1 - pp)) / (pin / (1 - pin));
  let m = o / (1 + o);
  if (m < CLAMP) m = CLAMP;
  else if (m > 1 - CLAMP) m = 1 - CLAMP;
  return m;
}

// Runs up to `iters` BP sweeps on the partial grid. r2c[cell] / c2r[cell] hold
// the P(filled) messages from the row / column factor into the cell.
// Returns false when some line has no placement left.
function runBP(p, grid, bp, iters) {
  const { width: W, height: H, rows, cols } = p;
  const { r2c, c2r, pin, fixed, post, F, B, diff } = bp;
  const damp = bp.damp;
  for (let it = 0; it < iters; it++) {
    bp.work += H + W;
    let delta = 0;
    for (let y = 0; y < H; y++) {
      for (let x = 0; x < W; x++) {
        pin[x] = c2r[y * W + x];
        fixed[x] = grid[y * W + x];
      }
      if (!lineMarginals(W, pin, fixed, rows[y], post, F, B, diff)) return false;
      for (let x = 0; x < W; x++) {
        const c = y * W + x;
        if (grid[c] !== UNKNOWN) {
          r2c[c] = grid[c] === FILLED ? 1 - CLAMP : CLAMP;
          continue;
        }
        const nm = damp * r2c[c] + (1 - damp) * extrinsic(post[x], pin[x]);
        const d = Math.abs(nm - r2c[c]);
        if (d > delta) delta = d;
        r2c[c] = nm;
      }
    }
    for (let x = 0; x < W; x++) {
      for (let y = 0; y < H; y++) {
        pin[y] = r2c[y * W + x];
        fixed[y] = grid[y * W + x];
      }
      if (!lineMarginals(H, pin, fixed, cols[x], post, F, B, diff)) return false;
      for (let y = 0; y < H; y++) {
        const c = y * W + x;
        if (grid[c] !== UNKNOWN) {
          c2r[c] = grid[c] === FILLED ? 1 - CLAMP : CLAMP;
          continue;
        }
        const nm = damp * c2r[c] + (1 - damp) * extrinsic(post[y], pin[y]);
        const d = Math.abs(nm - c2r[c]);
        if (d > delta) delta = d;
        c2r[c] = nm;
      }
    }
    if (delta < bp.tol) break;
  }
  return true;
}

function makeBP(p) {
  const n = p.width * p.height;
  const M = Math.max(p.width, p.height);
  let K = 0;
  for (const c of p.rows) K = Math.max(K, c.length);
  for (const c of p.cols) K = Math.max(K, c.length);
  const S = M + 2;
  lmA = new Float64Array(M + 1);
  lmB = new Float64Array(M + 1);
  return {
    r2c: new Float64Array(n).fill(0.5),
    c2r: new Float64Array(n).fill(0.5),
    pin: new Float64Array(M),
    fixed: new Int8Array(M),
    post: new Float64Array(M),
    F: new Float64Array((K + 1) * S),
    B: new Float64Array((K + 1) * S),
    diff: new Float64Array(M + 2),
    damp: 0.5,
    work: 0,
    tol: 1e-3,
  };
}

// Belief that a cell is filled: both messages combined.
function belief(bp, c) {
  const a = bp.r2c[c];
  const b = bp.c2r[c];
  const f = a * b;
  return f / (f + (1 - a) * (1 - b));
}

// ---------- search guided by BP ----------

// Depth-first search: line-solve, run BP, branch on the most certain unknown
// cell, trying the value BP prefers first.
function dfs(p, grid, st, bp, cell = -1) {
  if (st.timedOut) return false;
  if (st.work + bp.work > st.workLimit) {
    st.timedOut = true;
    return false;
  }
  let dr = null;
  let dc = null;
  if (cell >= 0) {
    dr = new Uint8Array(p.height);
    dc = new Uint8Array(p.width);
    dr[(cell / p.width) | 0] = 1;
    dc[cell % p.width] = 1;
  }
  const s = lineSolve(p, grid, st, dr, dc);
  if (s === 'contradiction' || st.timedOut) return false;
  if (s === 'solved') return true;
  st.nodes++;
  let unk = 0;
  for (let c = 0; c < grid.length; c++) if (grid[c] === UNKNOWN) unk++;
  if (unk <= st.probeAt) {
    const ps = probe(p, grid, st);
    if (ps === 'contradiction' || st.timedOut) return false;
    if (ps === 'solved') return true;
  }
  if (!runBP(p, grid, bp, st.bpIters)) return false;
  let best = -1;
  let bestConf = -1;
  let bestVal = FILLED;
  for (let c = 0; c < grid.length; c++) {
    if (grid[c] !== UNKNOWN) continue;
    const q = belief(bp, c);
    const conf = Math.abs(q - 0.5);
    if (conf > bestConf) {
      bestConf = conf;
      best = c;
      bestVal = q >= 0.5 ? FILLED : EMPTY;
    }
  }
  if (best < 0) return verify(p, grid);
  // Batch decision: every cell BP is near-certain about, set at once.
  if (st.batch > 0) {
    const g = grid.slice();
    let n = 0;
    for (let c = 0; c < grid.length; c++) {
      if (grid[c] !== UNKNOWN) continue;
      const q = belief(bp, c);
      if (q > 1 - st.batch) { g[c] = FILLED; n++; }
      else if (q < st.batch) { g[c] = EMPTY; n++; }
    }
    if (n >= 2) {
      if (dfs(p, g, st, bp, -1)) {
        grid.set(g);
        return true;
      }
      if (st.timedOut) return false;
      st.batchFails++;
    }
  }
  for (const v of [bestVal, bestVal === FILLED ? EMPTY : FILLED]) {
    const g = grid.slice();
    g[best] = v;
    if (dfs(p, g, st, bp, best)) {
      grid.set(g);
      return true;
    }
    if (st.timedOut) return false;
    st.backtracks++;
  }
  return false;
}

// ---------- driver ----------

// Attempts, tried in order until one solves the puzzle. Each has a work
// quota (line DP runs) so results never depend on machine speed.
const ATTEMPTS = [
  { bpIters: 3, probeAt: 400, damp: 0.5, quota: 350000, batch: 1e-6 },
  { bpIters: 10, probeAt: 1000, damp: 0.7, quota: 250000, batch: 0 },
  { bpIters: 5, probeAt: 2000, damp: 0.3, quota: 250000, batch: 0 },
];

function solvePuzzle(p, globalDeadline) {
  const cells = p.width * p.height;
  const grid = new Int8Array(cells);
  const st0 = { work: 0, workLimit: 1e12, deadline: globalDeadline, timedOut: false };
  let s = lineSolve(p, grid, st0);
  if (s === 'stuck' && cells <= 1000) s = probe(p, grid, st0);
  if (s !== 'stuck') return grid;
  const root = grid.slice();
  for (const a of ATTEMPTS) {
    if (Date.now() > globalDeadline) break;
    const st = { work: 0, workLimit: a.quota, deadline: globalDeadline, timedOut: false, nodes: 0, backtracks: 0, batchFails: 0, batch: a.batch, bpIters: a.bpIters, probeAt: a.probeAt };
    const bp = makeBP(p);
    bp.damp = a.damp;
    const g = root.slice();
    const ok = dfs(p, g, st, bp);
    if (process.env.NG_DEBUG) console.error('  attempt work', st.work + bp.work, 'nodes', st.nodes, 'bt', st.backtracks, 'bf', st.batchFails, 'ok', ok);
    if (ok && verify(p, g)) {
      grid.set(g);
      return grid;
    }
  }
  return grid;
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const start = Date.now();
const globalDeadline = start + 56000;
for (const id of readdirSync(I).sort()) {
  const t = Date.now();
  const p = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const grid = solvePuzzle(p, globalDeadline);
  if (process.env.NG_DEBUG) console.error(id, Date.now() - t, 'ms');
  const rows = [];
  for (let y = 0; y < p.height; y++) {
    let row = '';
    for (let x = 0; x < p.width; x++) row += grid[y * p.width + x] === FILLED ? '#' : '.';
    rows.push(row);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), rows.join('\n') + '\n');
}
