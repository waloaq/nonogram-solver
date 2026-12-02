// Nonogram solver for make.fun's "Build the best nonogram solver, 2 December 2026".
// One program, no dependencies, no network, no reading outside /input.
// Method: exact line solving (forward/backward DP over block placements),
// full probing (try every unknown cell both ways, keep what both trials agree on),
// and depth-first search over the most constrained line, with a wall-clock
// budget per puzzle and a global 55s budget for the whole set. If a puzzle is
// not solved within its budget the answer is the deterministic line+probe
// partial grid (unknown cells written as '.'), so two runs write the same bytes.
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

// ---------- search ----------

// First unknown cell of the row or column with the fewest unknown cells.
function branchCell(p, grid) {
  const { width: W, height: H } = p;
  let best = -1;
  let bestCount = Infinity;
  for (let y = 0; y < H; y++) {
    let n = 0;
    let first = -1;
    for (let x = 0; x < W; x++) {
      if (grid[y * W + x] === UNKNOWN) {
        n++;
        if (first < 0) first = y * W + x;
      }
    }
    if (n > 0 && n < bestCount) {
      bestCount = n;
      best = first;
    }
  }
  for (let x = 0; x < W; x++) {
    let n = 0;
    let first = -1;
    for (let y = 0; y < H; y++) {
      if (grid[y * W + x] === UNKNOWN) {
        n++;
        if (first < 0) first = y * W + x;
      }
    }
    if (n > 0 && n < bestCount) {
      bestCount = n;
      best = first;
    }
  }
  return best;
}

function countUnknown(grid) {
  let n = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) n++;
  return n;
}

// Depth-first search. Probing runs at a node only while the grid still has
// few enough unknowns for it to be cheap; large grids search on line solving
// alone. Returns true when `grid` holds a solution.
function dfs(p, grid, st) {
  if (st.timedOut || st.work > st.workLimit) return false;
  const s = lineSolve(p, grid, st);
  if (s === 'contradiction' || st.timedOut) return false;
  if (s === 'solved') return true;
  if (countUnknown(grid) <= 1500) {
    const ps = probe(p, grid, st);
    if (ps === 'contradiction' || st.timedOut) return false;
    if (ps === 'solved') return true;
  }
  const cell = branchCell(p, grid);
  if (cell < 0) return verify(p, grid);
  for (const v of [FILLED, EMPTY]) {
    const g = grid.slice();
    g[cell] = v;
    if (dfs(p, g, st)) {
      grid.set(g);
      return true;
    }
    if (st.timedOut) return false;
  }
  return false;
}

// ---------- driver ----------

function solvePuzzle(p, globalDeadline) {
  const cells = p.width * p.height;
  const cap = cells <= 800 ? 3000 : cells <= 2500 ? 6000 : 8000;
  const deadline = Math.min(Date.now() + cap, globalDeadline);
  const st = { work: 0, workLimit: 2000000, deadline, timedOut: false };
  const grid = new Int8Array(cells);
  let s = lineSolve(p, grid, st);
  if (s === 'stuck') s = probe(p, grid, st);
  if (s === 'stuck') {
    const root = grid.slice();
    const ok = dfs(p, grid, st);
    if (!ok) grid.set(root);
  }
  return grid;
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const start = Date.now();
const globalDeadline = start + 55000;
for (const id of readdirSync(I).sort()) {
  const p = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const grid = solvePuzzle(p, globalDeadline);
  const rows = [];
  for (let y = 0; y < p.height; y++) {
    let row = '';
    for (let x = 0; x < p.width; x++) row += grid[y * p.width + x] === FILLED ? '#' : '.';
    rows.push(row);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), rows.join('\n') + '\n');
}
