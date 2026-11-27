// Fast, dependency-free drop-in for makefun-diff 1.0.0.
// Same line splitting, same prefix/suffix trimming, same greedy Myers tie-break
// (deletion wins a tie, no edge pruning, full common-run extension), same patch.
// The search keeps its frontier in typed arrays and its path history in flat
// node pools instead of per-edit objects, and indexes the trimmed texts in
// place instead of copying them.

const FORMAT = 'makefun-diff/1';
const CONTEXT = 3;
const KEEP = 2;
const DEL = 0;
const INS = 1;

function tokenize(text) {
  const lines = [];
  let start = 0;
  const len = text.length;
  for (;;) {
    const nl = text.indexOf('\n', start);
    if (nl < 0) {
      if (start < len) lines.push(text.slice(start));
      return lines;
    }
    lines.push(text.slice(start, nl + 1));
    start = nl + 1;
  }
}

/** Runs of the chosen edit script, as parallel arrays (kind: 0 del, 1 ins, 2 keep). */
function editRuns(a, b, aStart, aEnd, bStart, bEnd, outKinds, outCounts) {
  const oldLen = aEnd - aStart;
  const newLen = bEnd - bStart;
  const maxEdit = oldLen + newLen;
  const offset = maxEdit + 1;
  const bpOld = new Int32Array(2 * maxEdit + 3).fill(-2); // -2: no path at this diagonal
  // For each depth, the common-run length on each diagonal; a negative value
  // means the step was a deletion. Backtracking the winning path from these
  // traces rebuilds the exact component chain without storing millions of nodes.
  const trace = [];

  let oldPos = -1;
  let newPos = -1;
  let common = 0;
  while (newPos + 1 < newLen && oldPos + 1 < oldLen &&
         a[aStart + oldPos + 1] === b[bStart + newPos + 1]) {
    newPos++; oldPos++; common++;
  }
  trace[0] = new Int32Array(1);
  trace[0][0] = common;
  if (oldPos + 1 >= oldLen && newPos + 1 >= newLen) {
    if (common > 0) { outKinds.push(KEEP); outCounts.push(common); }
    return;
  }
  bpOld[offset] = oldPos;

  let d = 1;
  for (; d <= maxEdit; d++) {
    const td = new Int32Array(d + 1);
    trace[d] = td;
    for (let k = -d; k <= d; k += 2) {
      const im = offset + k - 1;
      const ip = offset + k + 1;
      const ic = offset + k;
      const rOld = bpOld[im];
      const aOld = bpOld[ip];
      bpOld[im] = -2;
      const byDel = rOld !== -2 && rOld + 1 < oldLen ? rOld + 1 : -2;
      const byIns = aOld !== -2 && aOld - k < newLen ? aOld : -2;
      if (byDel === -2 && byIns === -2) {
        bpOld[ic] = -2;
        td[(k + d) >> 1] = -2147483648; // unreachable from a winning path
        continue;
      }
      const del = byDel >= byIns;
      oldPos = del ? rOld + 1 : aOld;
      newPos = oldPos - k;
      let common = 0;
      while (newPos + 1 < newLen && oldPos + 1 < oldLen &&
             a[aStart + oldPos + 1] === b[bStart + newPos + 1]) {
        newPos++; oldPos++; common++;
      }
      bpOld[ic] = oldPos;
      td[(k + d) >> 1] = del ? -(common + 1) : common;
      if (oldPos + 1 >= oldLen && newPos + 1 >= newLen) {
        const rk = [];
        const rc = [];
        let dd = d, kk = k, op = oldPos;
        while (dd > 0) {
          const t = trace[dd][(kk + dd) >> 1];
          const isDel = t < 0;
          const c = isDel ? -t - 1 : t;
          if (c > 0) { rk.push(KEEP); rc.push(c); }
          rk.push(isDel ? DEL : INS); rc.push(1);
          op = isDel ? op - c - 1 : op - c;
          kk = isDel ? kk - 1 : kk + 1;
          dd--;
        }
        const c0 = op + 1;
        if (c0 > 0) { rk.push(KEEP); rc.push(c0); }
        let pk = -1, pc = 0;
        for (let i = rk.length - 1; i >= 0; i--) {
          if (rk[i] === pk) pc += rc[i];
          else {
            if (pk !== -1) { outKinds.push(pk); outCounts.push(pc); }
            pk = rk[i]; pc = rc[i];
          }
        }
        if (pk !== -1) { outKinds.push(pk); outCounts.push(pc); }
        return;
      }
    }
  }
  throw new Error('makefun-diff: the search ended without reaching both ends');
}

/** makefun-diff 1.0.0's answer for one case's input. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const a = tokenize(input.old);
  const b = tokenize(input.new);
  const n = a.length;
  const m = b.length;
  let prefix = 0;
  while (prefix < n && prefix < m && a[prefix] === b[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && a[n - 1 - suffix] === b[m - 1 - suffix]) suffix++;

  const kinds = [];
  const counts = [];
  if (prefix > 0) { kinds.push(KEEP); counts.push(prefix); }
  editRuns(a, b, prefix, n - suffix, prefix, m - suffix, kinds, counts);
  if (suffix > 0) { kinds.push(KEEP); counts.push(suffix); }

  // Change runs: deletions then insertions at each (old pos, new pos).
  const co = [], cp = [], cd = [], ci = [];
  let o = 0, p = 0, deleted = 0, inserted = 0;
  for (let i = 0; i < kinds.length; i++) {
    const k = kinds[i];
    const c = counts[i];
    if (k === KEEP) { o += c; p += c; continue; }
    let j = co.length - 1;
    if (j < 0 || co[j] + cd[j] !== o || cp[j] + ci[j] !== p) {
      co.push(o); cp.push(p); cd.push(0); ci.push(0);
      j = co.length - 1;
    }
    if (k === DEL) { cd[j] += c; o += c; deleted += c; }
    else { ci[j] += c; p += c; inserted += c; }
  }

  // Hunks: change runs at most 2 * CONTEXT kept lines apart share one.
  const hunks = [];
  for (let i = 0; i < co.length; i++) {
    let h = hunks[hunks.length - 1];
    if (h !== undefined && co[i] - (co[h[h.length - 1]] + cd[h[h.length - 1]]) <= 2 * CONTEXT) h.push(i);
    else hunks.push([i]);
  }

  const out = [`${FORMAT} old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, co[first] - CONTEXT);
    const newStart = cp[first] - (co[first] - oldStart);
    const after = Math.min(CONTEXT, n - (co[last] + cd[last]));
    const oldEnd = co[last] + cd[last] + after;
    const newEnd = cp[last] + ci[last] + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < co[c]; at++) {
        const line = a[at];
        out.push(line.charCodeAt(line.length - 1) === 10 ? '=' + line : '=' + line + '\n%\n');
      }
      for (let i = 0; i < cd[c]; i++) {
        const line = a[co[c] + i];
        out.push(line.charCodeAt(line.length - 1) === 10 ? '-' + line : '-' + line + '\n%\n');
      }
      for (let i = 0; i < ci[c]; i++) {
        const line = b[cp[c] + i];
        out.push(line.charCodeAt(line.length - 1) === 10 ? '+' + line : '+' + line + '\n%\n');
      }
      at = co[c] + cd[c];
    }
    for (; at < oldEnd; at++) {
      const line = a[at];
      out.push(line.charCodeAt(line.length - 1) === 10 ? '=' + line : '=' + line + '\n%\n');
    }
  }
  return out.join('');
}
