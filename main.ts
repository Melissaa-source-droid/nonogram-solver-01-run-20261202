// Nonogram solver — exact line DP, constraint propagation, cell probing,
// line probing (whole-line placement trials), and DFS over line placements.
// Written from scratch for make.fun nonogram-solver-01-run-20261202.
// One run answers all 10 instances in /input/<id>/puzzle.txt, writing
// /output/<id>/solution.txt. Deterministic: budgets are counted in work units
// (line solves), never read from the wall clock. No randomness anywhere.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// Work budgets (deterministic, counted in line solves — never clock based).
// The whole run must fit well inside the 60 s wall on a slower grader, so
// the total across all 10 instances is capped; solvable instances run first
// (i001-i006 are the small/medium tiers) and get their full budget before
// the big tier can spend the rest.
const MAX_WORK_PER_INSTANCE = 150000;
const MAX_WORK_TOTAL = 300000;
// Line probing / placement branching only when the placement count is small.
const PLACEMENT_CAP = 64;
const BRANCH_PLACEMENT_CAP = 32;
// Only lines with at most this many unknown cells are placement-counted.
const COUNT_UNKNOWN_LIMIT = 20;
// Max line-probing rounds inside one settle.
const MAX_LINE_PROBE_ROUNDS = 8;

interface Puzzle {
  w: number;
  h: number;
  rows: number[][];
  cols: number[][];
}

function parsePuzzle(text: string): Puzzle {
  const lines = text.split('\n');
  const [w, h] = lines[0].trim().split(/\s+/).map(Number);
  const rows: number[][] = [];
  const cols: number[][] = [];
  for (let y = 0; y < h; y++) {
    const t = (lines[1 + y] ?? '0').trim();
    rows.push(t === '0' || t === '' ? [] : t.split(/\s+/).map(Number));
  }
  for (let x = 0; x < w; x++) {
    const t = (lines[1 + h + x] ?? '0').trim();
    cols.push(t === '0' || t === '' ? [] : t.split(/\s+/).map(Number));
  }
  return { w, h, rows, cols };
}

// Scratch buffers reused by the line solver, sized for the largest line.
class LineWork {
  prefF: Int32Array;
  prefE: Int32Array;
  fwd: Uint8Array;
  bwd: Uint8Array;
  fillMark: Int32Array;
  canEmpty: Uint8Array;
  cnt: Int32Array;
  constructor(maxL: number, maxK: number) {
    this.prefF = new Int32Array(maxL + 1);
    this.prefE = new Int32Array(maxL + 1);
    this.fwd = new Uint8Array((maxK + 1) * (maxL + 1));
    this.bwd = new Uint8Array((maxK + 1) * (maxL + 1));
    this.fillMark = new Int32Array(maxL + 1);
    this.canEmpty = new Uint8Array(maxL);
    this.cnt = new Int32Array((maxK + 1) * (maxL + 1));
  }
}

// Exact line solve: every placement of `clue` consistent with the known cells
// of `line` is weighed; cells every placement agrees on are forced into `out`.
// Returns false on contradiction, else true.
function solveLine(
  line: Uint8Array, clue: number[], out: Uint8Array, wk: LineWork,
): boolean {
  const L = line.length;
  const k = clue.length;
  const W = L + 1;
  const { prefF, prefE, fwd, bwd, fillMark, canEmpty } = wk;
  // The tables are shared scratch reused across calls whose stride W varies
  // with the line length, so entries this call never writes (fwd[j][0],
  // bwd[j][L]) must start at 0 rather than hold another call's values.
  fwd.fill(0);
  bwd.fill(0);
  for (let i = 0; i < L; i++) {
    prefF[i + 1] = prefF[i] + (line[i] === FILLED ? 1 : 0);
    prefE[i + 1] = prefE[i] + (line[i] === EMPTY ? 1 : 0);
  }
  const noFilled = (a: number, b: number): boolean => prefF[b] - prefF[a] === 0;
  const noEmpty = (a: number, b: number): boolean => prefE[b] - prefE[a] === 0;

  // fwd[j*W + i]: blocks 0..j-1 fit consistently in cells [0, i).
  for (let i = 0; i <= L; i++) fwd[i] = noFilled(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W;
    const prev = (j - 1) * W;
    for (let i = 1; i <= L; i++) {
      let ok = fwd[base + i - 1] === 1 && line[i - 1] !== FILLED;
      const s = i - len;
      if (!ok && s >= 0 && noEmpty(s, i)) {
        if (j === 1) ok = fwd[s] === 1;
        else ok = s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1] === 1;
      }
      fwd[base + i] = ok ? 1 : 0;
    }
  }
  if (fwd[k * W + L] !== 1) return false;

  // bwd[j*W + i]: blocks j..k-1 fit consistently in cells [i, L).
  for (let i = 0; i <= L; i++) bwd[k * W + i] = noFilled(i, L) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const base = j * W;
    const next = (j + 1) * W;
    for (let i = L - 1; i >= 0; i--) {
      let ok = line[i] !== FILLED && bwd[base + i + 1] === 1;
      const e = i + len;
      if (!ok && e <= L && noEmpty(i, e)) {
        if (j === k - 1) ok = bwd[k * W + e] === 1;
        else ok = e < L && line[e] !== FILLED && bwd[next + e + 1] === 1;
      }
      bwd[base + i] = ok ? 1 : 0;
    }
  }

  // Cells that may be empty: a split with blocks 0..j-1 before, j.. after.
  canEmpty.fill(0);
  for (let c = 0; c < L; c++) {
    if (line[c] === FILLED) continue;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W + c] === 1 && bwd[j * W + c + 1] === 1) {
        canEmpty[c] = 1;
        break;
      }
    }
  }
  // Cells that may be filled: covered by some block in a feasible placement.
  fillMark.fill(0);
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= L; s++) {
      if (!noEmpty(s, s + len)) continue;
      const left = j === 0
        ? fwd[s] === 1
        : s >= 1 && line[s - 1] !== FILLED && fwd[j * W + s - 1] === 1;
      if (!left) continue;
      const e = s + len;
      const right = j === k - 1
        ? bwd[k * W + e] === 1
        : e < L && line[e] !== FILLED && bwd[(j + 1) * W + e + 1] === 1;
      if (!right) continue;
      fillMark[s]++;
      fillMark[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += fillMark[c];
    const canF = run > 0;
    const canE = canEmpty[c] === 1;
    if (line[c] === UNKNOWN) {
      if (canF && !canE) out[c] = FILLED;
      else if (canE && !canF) out[c] = EMPTY;
      else if (!canF && !canE) return false;
      else out[c] = UNKNOWN;
    } else if (line[c] === FILLED) {
      if (!canF) return false;
      out[c] = FILLED;
    } else {
      if (!canE) return false;
      out[c] = EMPTY;
    }
  }
  return true;
}

// Count consistent placements of a line, capped at cap+1. Same stride caveat
// as solveLine: the shared count table is zeroed first.
function countPlacements(
  line: Uint8Array, clue: number[], wk: LineWork, cap: number,
): number {
  const L = line.length;
  const k = clue.length;
  const W = L + 1;
  const { prefF, prefE, cnt } = wk;
  cnt.fill(0);
  for (let i = 0; i < L; i++) {
    prefF[i + 1] = prefF[i] + (line[i] === FILLED ? 1 : 0);
    prefE[i + 1] = prefE[i] + (line[i] === EMPTY ? 1 : 0);
  }
  const noFilled = (a: number, b: number): boolean => prefF[b] - prefF[a] === 0;
  const noEmpty = (a: number, b: number): boolean => prefE[b] - prefE[a] === 0;
  for (let i = 0; i <= L; i++) cnt[i] = noFilled(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W;
    const prev = (j - 1) * W;
    for (let i = 1; i <= L; i++) {
      let v = 0;
      if (cnt[base + i - 1] > 0 && line[i - 1] !== FILLED) v += cnt[base + i - 1];
      const s = i - len;
      if (s >= 0 && noEmpty(s, i)) {
        if (j === 1) v += cnt[s];
        else if (s >= 1 && line[s - 1] !== FILLED) v += cnt[prev + s - 1];
      }
      cnt[base + i] = v > cap ? cap + 1 : v;
    }
  }
  return cnt[k * W + L];
}

// Enumerate all consistent placements of a line (caller caps the count
// first, so this stays small). Each placement is a full line of FILLED/EMPTY.
function enumPlacements(
  line: Uint8Array, clue: number[], cap: number,
): Uint8Array[] {
  const L = line.length;
  const k = clue.length;
  const out: Uint8Array[] = [];
  const cur = new Uint8Array(L);
  const place = (j: number, from: number): void => {
    if (out.length >= cap) return;
    if (j === k) {
      for (let i = from; i < L; i++) {
        if (line[i] === FILLED) return;
        cur[i] = EMPTY;
      }
      out.push(cur.slice());
      return;
    }
    const len = clue[j];
    let rest = 0;
    for (let t = j + 1; t < k; t++) rest += clue[t] + 1;
    const latest = L - len - rest;
    for (let s = from; s <= latest; s++) {
      let ok = true;
      for (let i = s; i < s + len; i++) {
        if (line[i] === EMPTY) { ok = false; break; }
      }
      if (!ok) continue;
      if (s > 0 && line[s - 1] === FILLED) continue;
      for (let i = from; i < s; i++) {
        if (line[i] === FILLED) { ok = false; break; }
        cur[i] = EMPTY;
      }
      if (!ok) continue;
      for (let i = s; i < s + len; i++) cur[i] = FILLED;
      if (s + len < L) cur[s + len] = EMPTY;
      place(j + 1, s + len + 1);
      if (out.length >= cap) return;
    }
  };
  place(0, 0);
  return out;
}

// Does a fully known line match its clue exactly?
function lineMatches(line: Uint8Array, clue: number[]): boolean {
  let bi = 0;
  let runLen = 0;
  for (let i = 0; i <= line.length; i++) {
    const filled = i < line.length && line[i] === FILLED;
    if (filled) runLen++;
    else if (runLen > 0) {
      if (bi >= clue.length || clue[bi] !== runLen) return false;
      bi++;
      runLen = 0;
    }
  }
  return bi === clue.length;
}

type Status = 'solved' | 'stuck' | 'contradiction' | 'out';

class Solver {
  p: Puzzle;
  wk: LineWork;
  lineBuf: Uint8Array;
  lineOut: Uint8Array;
  work: number;
  workLimit: number;
  nodes: number;

  constructor(p: Puzzle, workLimit: number) {
    this.p = p;
    const maxL = Math.max(p.w, p.h);
    let maxK = 0;
    for (const c of p.rows) maxK = Math.max(maxK, c.length);
    for (const c of p.cols) maxK = Math.max(maxK, c.length);
    this.wk = new LineWork(maxL, maxK);
    this.lineBuf = new Uint8Array(maxL);
    this.lineOut = new Uint8Array(maxL);
    this.work = 0;
    this.workLimit = workLimit;
    this.nodes = 0;
  }

  private hasUnknown(grid: Uint8Array): boolean {
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return true;
    return false;
  }

  private countUnknown(grid: Uint8Array): number {
    let n = 0;
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) n++;
    return n;
  }

  // Line solving to a fixed point on `grid` (changed in place).
  // Only the dirty lines given are solved (all of them when none are given).
  // Fully known lines are verified, not re-solved. Work is counted in line
  // solves; exceeding the budget stops with 'out'.
  propagate(
    grid: Uint8Array,
    dirtyRows: Uint8Array | null,
    dirtyCols: Uint8Array | null,
  ): Status {
    const { w, h } = this.p;
    const rowDirty = dirtyRows ?? new Uint8Array(h).fill(1);
    const colDirty = dirtyCols ?? new Uint8Array(w).fill(1);
    const queue: number[] = [];
    for (let y = 0; y < h; y++) if (rowDirty[y]) queue.push(y);
    for (let x = 0; x < w; x++) if (colDirty[x]) queue.push(h + x);
    let head = 0;
    while (head < queue.length) {
      const id = queue[head++];
      if (id < h) {
        const y = id;
        if (!rowDirty[y]) continue;
        rowDirty[y] = 0;
        const base = y * w;
        let unknown = 0;
        for (let x = 0; x < w; x++) {
          this.lineBuf[x] = grid[base + x];
          if (grid[base + x] === UNKNOWN) unknown++;
        }
        if (unknown === 0) {
          if (!lineMatches(this.lineBuf.subarray(0, w), this.p.rows[y])) {
            return 'contradiction';
          }
          continue;
        }
        if (++this.work > this.workLimit) return 'out';
        this.lineOut.set(this.lineBuf.subarray(0, w));
        if (!solveLine(this.lineBuf.subarray(0, w), this.p.rows[y], this.lineOut, this.wk)) {
          return 'contradiction';
        }
        for (let x = 0; x < w; x++) {
          if (this.lineOut[x] !== grid[base + x]) {
            grid[base + x] = this.lineOut[x];
            if (!colDirty[x]) { colDirty[x] = 1; queue.push(h + x); }
          }
        }
      } else {
        const x = id - h;
        if (!colDirty[x]) continue;
        colDirty[x] = 0;
        let unknown = 0;
        for (let y = 0; y < h; y++) {
          this.lineBuf[y] = grid[y * w + x];
          if (grid[y * w + x] === UNKNOWN) unknown++;
        }
        if (unknown === 0) {
          if (!lineMatches(this.lineBuf.subarray(0, h), this.p.cols[x])) {
            return 'contradiction';
          }
          continue;
        }
        if (++this.work > this.workLimit) return 'out';
        this.lineOut.set(this.lineBuf.subarray(0, h));
        if (!solveLine(this.lineBuf.subarray(0, h), this.p.cols[x], this.lineOut, this.wk)) {
          return 'contradiction';
        }
        for (let y = 0; y < h; y++) {
          if (this.lineOut[y] !== grid[y * w + x]) {
            grid[y * w + x] = this.lineOut[y];
            if (!rowDirty[y]) { rowDirty[y] = 1; queue.push(y); }
          }
        }
      }
    }
    return this.hasUnknown(grid) ? 'stuck' : 'solved';
  }

  // One trial: set `cell` to `value` on a copy, propagate only from that
  // cell's row and column outwards. Returns the trial grid and its status.
  private trialCell(grid: Uint8Array, cell: number, value: number): { g: Uint8Array; status: Status } {
    const g = grid.slice();
    g[cell] = value;
    const { w, h } = this.p;
    const dr = new Uint8Array(h);
    const dc = new Uint8Array(w);
    dr[Math.floor(cell / w)] = 1;
    dc[cell % w] = 1;
    const status = this.propagate(g, dr, dc);
    return { g, status };
  }

  // Probing on `grid` (changed in place): line solving, then every unknown
  // cell tried both ways. A value that contradicts is ruled out; cells both
  // trials agree on are set. Repeats until a full pass moves nothing.
  probe(grid: Uint8Array): Status {
    let r = this.propagate(grid, null, null);
    if (r !== 'stuck') return r;
    for (let moved = true; moved;) {
      moved = false;
      for (let cell = 0; cell < grid.length; cell++) {
        if (grid[cell] !== UNKNOWN) continue;
        if (this.work > this.workLimit) return 'out';
        const a = this.trialCell(grid, cell, FILLED);
        if (a.status === 'solved') {
          grid.set(a.g);
          return 'solved';
        }
        if (a.status === 'out') return 'out';
        const b = this.trialCell(grid, cell, EMPTY);
        if (b.status === 'out') return 'out';
        if (b.status === 'solved' && a.status === 'contradiction') {
          grid.set(b.g);
          return 'solved';
        }
        if (a.status === 'contradiction' && b.status === 'contradiction') {
          return 'contradiction';
        }
        let changed = false;
        if (a.status === 'contradiction') {
          grid.set(b.g);
          changed = true;
        } else if (b.status === 'contradiction') {
          grid.set(a.g);
          changed = true;
        } else {
          for (let i = 0; i < grid.length; i++) {
            if (grid[i] === UNKNOWN && a.g[i] !== UNKNOWN && a.g[i] === b.g[i]) {
              grid[i] = a.g[i];
              changed = true;
            }
          }
          if (changed) {
            r = this.propagate(grid, null, null);
            if (r !== 'stuck') return r;
          }
        }
        if (changed) moved = true;
      }
    }
    return 'stuck';
  }

  // The unsolved line with the fewest consistent placements (count capped).
  // Only lines with few unknown cells are counted; returns null when every
  // unsolved line has more than PLACEMENT_CAP placements.
  private bestLine(grid: Uint8Array): { isRow: boolean; index: number; count: number } | null {
    const { w, h } = this.p;
    let best: { isRow: boolean; index: number; count: number } | null = null;
    const consider = (isRow: boolean, index: number, line: Uint8Array, clue: number[]): void => {
      let unk = 0;
      for (let i = 0; i < line.length; i++) if (line[i] === UNKNOWN) unk++;
      if (unk === 0 || unk > COUNT_UNKNOWN_LIMIT) return;
      const c = countPlacements(line, clue, this.wk, PLACEMENT_CAP);
      if (c > PLACEMENT_CAP || c === 0) return;
      if (!best || c < best.count) best = { isRow, index, count: c };
    };
    for (let y = 0; y < h; y++) {
      consider(true, y, grid.subarray(y * w, (y + 1) * w), this.p.rows[y]);
      if (best && best.count <= 1) return best;
    }
    for (let x = 0; x < w; x++) {
      for (let y = 0; y < h; y++) this.lineBuf[y] = grid[y * w + x];
      consider(false, x, this.lineBuf.subarray(0, h), this.p.cols[x]);
      if (best && best.count <= 1) return best;
    }
    return best;
  }

  private readLine(grid: Uint8Array, isRow: boolean, index: number): Uint8Array {
    const { w, h } = this.p;
    if (isRow) return grid.slice(index * w, (index + 1) * w);
    const col = new Uint8Array(h);
    for (let y = 0; y < h; y++) col[y] = grid[y * w + index];
    return col;
  }

  private applyLine(grid: Uint8Array, isRow: boolean, index: number, vals: Uint8Array): void {
    const { w, h } = this.p;
    if (isRow) {
      grid.set(vals, index * w);
    } else {
      for (let y = 0; y < h; y++) grid[y * w + index] = vals[y];
    }
  }

  // Line probing: trial every placement of the most constrained line with
  // full propagation. Placements that contradict are dropped; cells every
  // surviving placement agrees on are set. A lone survivor is taken whole.
  // Returns the status; 'stuck' also when no line qualifies.
  lineProbe(grid: Uint8Array): Status {
    const best = this.bestLine(grid);
    if (!best) return 'stuck';
    const clue = best.isRow ? this.p.rows[best.index] : this.p.cols[best.index];
    const line = this.readLine(grid, best.isRow, best.index);
    const placements = enumPlacements(line, clue, PLACEMENT_CAP);
    if (placements.length === 0) return 'contradiction';
    if (placements.length === 1) {
      this.applyLine(grid, best.isRow, best.index, placements[0]);
      return this.propagate(grid, null, null);
    }
    const survivors: Uint8Array[] = [];
    for (const pl of placements) {
      if (this.work > this.workLimit) return 'out';
      const g = grid.slice();
      this.applyLine(g, best.isRow, best.index, pl);
      // Dirty only the crossing lines whose cell this placement changed:
      // the placed line itself is consistent by construction.
      const { w, h } = this.p;
      const dr = new Uint8Array(h);
      const dc = new Uint8Array(w);
      if (best.isRow) {
        for (let x = 0; x < w; x++) {
          if (pl[x] !== line[x]) dc[x] = 1;
        }
      } else {
        for (let y = 0; y < h; y++) {
          if (pl[y] !== line[y]) dr[y] = 1;
        }
      }
      const st = this.propagate(g, dr, dc);
      if (st === 'solved') {
        grid.set(g);
        return 'solved';
      }
      if (st === 'out') return 'out';
      if (st !== 'contradiction') survivors.push(g);
    }
    if (survivors.length === 0) return 'contradiction';
    if (survivors.length === 1) {
      grid.set(survivors[0]);
      return this.propagate(grid, null, null);
    }
    let changed = false;
    for (let i = 0; i < grid.length; i++) {
      if (grid[i] !== UNKNOWN) continue;
      const v = survivors[0][i];
      if (v === UNKNOWN) continue;
      let all = true;
      for (let s = 1; s < survivors.length; s++) {
        if (survivors[s][i] !== v) { all = false; break; }
      }
      if (all) {
        grid[i] = v;
        changed = true;
      }
    }
    if (!changed) return 'stuck';
    return this.propagate(grid, null, null);
  }

  // Settle a grid: cell probing, then line probing rounds while they move.
  settle(grid: Uint8Array): Status {
    let r = this.probe(grid);
    if (r !== 'stuck') return r;
    for (let round = 0; round < MAX_LINE_PROBE_ROUNDS; round++) {
      const before = this.countUnknown(grid);
      r = this.lineProbe(grid);
      if (r !== 'stuck') return r;
      if (this.countUnknown(grid) >= before) return 'stuck';
      r = this.probe(grid);
      if (r !== 'stuck') return r;
    }
    return 'stuck';
  }

  // The unknown cell to branch on: the first unknown cell of the line with
  // the fewest unknown cells.
  private branchCell(grid: Uint8Array): number {
    const { w, h } = this.p;
    let best = -1;
    let bestCount = Infinity;
    for (let y = 0; y < h; y++) {
      let n = 0;
      let first = -1;
      for (let x = 0; x < w; x++) {
        if (grid[y * w + x] === UNKNOWN) {
          n++;
          if (first < 0) first = y * w + x;
        }
      }
      if (n > 0 && n < bestCount) { bestCount = n; best = first; }
    }
    for (let x = 0; x < w; x++) {
      let n = 0;
      let first = -1;
      for (let y = 0; y < h; y++) {
        if (grid[y * w + x] === UNKNOWN) {
          n++;
          if (first < 0) first = y * w + x;
        }
      }
      if (n > 0 && n < bestCount) { bestCount = n; best = first; }
    }
    return best;
  }

  // Depth-first search with settling at every node. Branching prefers whole
  // line placements when the most constrained line has few of them; else a
  // single cell, FILLED first (planted density is above one half).
  private visit(grid: Uint8Array): Uint8Array | null {
    this.nodes++;
    const status = this.settle(grid);
    if (status === 'solved') return grid.slice();
    if (status !== 'stuck') return null;
    const best = this.bestLine(grid);
    if (best && best.count <= BRANCH_PLACEMENT_CAP && best.count > 1) {
      const clue = best.isRow ? this.p.rows[best.index] : this.p.cols[best.index];
      const line = this.readLine(grid, best.isRow, best.index);
      const placements = enumPlacements(line, clue, BRANCH_PLACEMENT_CAP);
      for (const pl of placements) {
        const g = grid.slice();
        this.applyLine(g, best.isRow, best.index, pl);
        const res = this.visit(g);
        if (res) return res;
        if (this.work > this.workLimit) return null;
      }
      return null;
    }
    const cell = this.branchCell(grid);
    if (cell < 0) return null;
    for (const v of [FILLED, EMPTY]) {
      const g = grid.slice();
      g[cell] = v;
      const res = this.visit(g);
      if (res) return res;
      if (this.work > this.workLimit) return null;
    }
    return null;
  }

  solve(): Uint8Array {
    const grid = new Uint8Array(this.p.w * this.p.h);
    const res = this.visit(grid);
    if (res) return res;
    // Fallback: best partial grid, unknowns written empty — always a valid
    // answer in the stated format (worth 0, but the instance stays answered).
    const out = grid.slice();
    for (let i = 0; i < out.length; i++) if (out[i] === UNKNOWN) out[i] = EMPTY;
    return out;
  }
}

function gridText(p: Puzzle, grid: Uint8Array): string {
  const lines: string[] = [];
  for (let y = 0; y < p.h; y++) {
    let row = '';
    for (let x = 0; x < p.w; x++) row += grid[y * p.w + x] === FILLED ? '#' : '.';
    lines.push(row);
  }
  return lines.join('\n') + '\n';
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const DEBUG = process.env.NONO_DEBUG === '1';
const PROP_ONLY = process.env.NONO_PROP_ONLY === '1';
const PROBE_ONLY = process.env.NONO_PROBE_ONLY === '1';
let totalWork = 0;
for (const id of readdirSync(I).sort()) {
  const p = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const limit = Math.min(MAX_WORK_PER_INSTANCE, MAX_WORK_TOTAL - totalWork);
  const solver = new Solver(p, Math.max(limit, 0));
  if (PROP_ONLY) {
    const grid = new Uint8Array(p.w * p.h);
    const st = solver.propagate(grid, null, null);
    let unk = 0;
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) unk++;
    console.error(`${id}: propagate-only status=${st} work=${solver.work} unknown=${unk}/${grid.length}`);
    continue;
  }
  if (PROBE_ONLY) {
    const grid = new Uint8Array(p.w * p.h);
    const st = solver.probe(grid);
    let unk = 0;
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) unk++;
    console.error(`${id}: probe-only status=${st} work=${solver.work} nodes=${solver.nodes} unknown=${unk}/${grid.length}`);
    continue;
  }
  const grid = solver.solve();
  totalWork += solver.work;
  if (DEBUG) {
    console.error(`${id}: work=${solver.work} nodes=${solver.nodes} totalWork=${totalWork}`);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(p, grid));
}
