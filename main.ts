// Last-Line Deduper: keep each distinct line once, at its last occurrence,
// in order of those last places. Reads the only file /input/<id>.in (or
// $MAKEFUN_INPUT_DIR under grade-local --driver process) and writes
// /output/<id>.out. Lines are LF-ended, the last one too; equality is
// byte-exact (no trimming, no case folding, CR is an ordinary byte).
//
// Method: one backward byte scan; a line first met from the end stands at
// its last occurrence. Lines up to 6 bytes pack exactly into a number key
// (built incrementally during the scan) in an open-addressing table.
// Lines of 7..64 bytes use a second table keyed by a sampled-chunk hash,
// every hit verified by comparing all bytes, so planted hash collisions
// cost time only. Longer lines go through a latin1-string Set (native
// whole-string hashing beats sampled hashes when long lines are alike).
// Kept ranges are copied out in order, merging input-adjacent runs.
import { readFileSync, writeFileSync, readdirSync } from 'node:fs';

const inDir = process.env.MAKEFUN_INPUT_DIR || '/input';
const outDir = process.env.MAKEFUN_OUTPUT_DIR || '/output';
const name = readdirSync(inDir).find((f) => f.endsWith('.in'));
const buf = readFileSync(inDir + '/' + name);
const n = buf.length;

// Sample newline density to size tables and the kept-ranges arrays.
let estLines = 16;
if (n > 0) {
  const sample = Math.min(n, 65536);
  let cnt = 0, p = -1;
  while ((p = buf.indexOf(10, p + 1)) !== -1 && p < sample) cnt++;
  estLines = cnt > 0 ? Math.ceil((n * cnt) / sample) : 1;
}
let cap = 1024;
while (cap < estLines * 1.7 && cap < 4194304) cap <<= 1;
let mask = cap - 1;
let keys = new Float64Array(cap); // packed short lines, 0 = empty
let tStart = new Int32Array(cap).fill(-1); // 7..64-byte lines
let tLen = new Int32Array(cap);
let used = 0;
const seenLong = new Set();

let starts = new Int32Array(Math.min(estLines + 1024, 2000000));
let lens = new Int32Array(starts.length);
let k = 0;
let total = 0;

function growTables() {
  const oldKeys = keys, oldStart = tStart, oldLen = tLen;
  cap <<= 1; mask = cap - 1;
  keys = new Float64Array(cap);
  tStart = new Int32Array(cap).fill(-1);
  tLen = new Int32Array(cap);
  for (let i = 0; i < oldKeys.length; i++) {
    const key = oldKeys[i];
    if (key !== 0) {
      let h = Math.imul(key | 0, 2654435761) ^ Math.imul((key / 4294967296) | 0, 2246822519);
      h ^= h >>> 13;
      let slot = h & mask;
      while (keys[slot] !== 0) slot = (slot + 1) & mask;
      keys[slot] = key;
    }
    const st = oldStart[i];
    if (st !== -1) {
      const len = oldLen[i], end = st + len, m = st + (len >> 1) - 2;
      let h = Math.imul(len, 2654435761)
        ^ Math.imul(buf[st] | buf[st + 1] << 8 | buf[st + 2] << 16 | buf[st + 3] << 24, 2246822519)
        ^ Math.imul(buf[end - 4] | buf[end - 3] << 8 | buf[end - 2] << 16 | buf[end - 1] << 24, 3266489917)
        ^ Math.imul(buf[m] | buf[m + 1] << 8 | buf[m + 2] << 16 | buf[m + 3] << 24, 668265263);
      h ^= h >>> 13; h = Math.imul(h, 1274126177); h ^= h >>> 16;
      let slot = h & mask;
      while (tStart[slot] !== -1) slot = (slot + 1) & mask;
      tStart[slot] = st;
      tLen[slot] = len;
    }
  }
}

let end = n - 1, acc = 0, mult = 1, cnt = 0;
for (let i = n - 2; i >= -1; i--) {
  const b = i >= 0 ? buf[i] : 10;
  if (b !== 10) {
    if (cnt < 6) { acc += b * mult; mult *= 256; }
    cnt++;
    continue;
  }
  const st = i + 1, len = cnt;
  total++;
  let dup;
  if (len <= 6) {
    const key = (len + 1) * 281474976710656 + acc; // exact: < 2^53
    let h = Math.imul(key | 0, 2654435761) ^ Math.imul((key / 4294967296) | 0, 2246822519);
    h ^= h >>> 13;
    let slot = h & mask;
    for (;;) {
      const c = keys[slot];
      if (c === 0) { keys[slot] = key; dup = false; break; }
      if (c === key) { dup = true; break; }
      slot = (slot + 1) & mask;
    }
    if (!dup && ++used > cap * 0.7) growTables();
  } else if (len <= 64) {
    const m = st + (len >> 1) - 2;
    let h = Math.imul(len, 2654435761)
      ^ Math.imul(buf[st] | buf[st + 1] << 8 | buf[st + 2] << 16 | buf[st + 3] << 24, 2246822519)
      ^ Math.imul(buf[end - 4] | buf[end - 3] << 8 | buf[end - 2] << 16 | buf[end - 1] << 24, 3266489917)
      ^ Math.imul(buf[m] | buf[m + 1] << 8 | buf[m + 2] << 16 | buf[m + 3] << 24, 668265263);
    h ^= h >>> 13; h = Math.imul(h, 1274126177); h ^= h >>> 16;
    let slot = h & mask;
    for (;;) {
      const c = tStart[slot];
      if (c === -1) { tStart[slot] = st; tLen[slot] = len; dup = false; break; }
      if (tLen[slot] === len) {
        let eq = true;
        for (let j = 0; j < len; j++) if (buf[c + j] !== buf[st + j]) { eq = false; break; }
        if (eq) { dup = true; break; }
      }
      slot = (slot + 1) & mask;
    }
    if (!dup && ++used > cap * 0.7) growTables();
  } else {
    const key = buf.toString('latin1', st, end);
    dup = seenLong.has(key);
    if (!dup) seenLong.add(key);
  }
  if (!dup) {
    if (k === starts.length) {
      const ns = new Int32Array(starts.length * 2), nl = new Int32Array(starts.length * 2);
      ns.set(starts); nl.set(lens); starts = ns; lens = nl;
    }
    starts[k] = st; lens[k] = len; k++;
  }
  end = i; acc = 0; mult = 1; cnt = 0;
}

let out;
if (k === total) {
  out = buf; // every line distinct (or empty): answer is the input
} else {
  let size = 0;
  for (let i = 0; i < k; i++) size += lens[i] + 1;
  out = Buffer.allocUnsafe(size);
  let pos = 0;
  let runStart = starts[k - 1], runEnd = runStart + lens[k - 1];
  for (let i = k - 2; i >= 0; i--) {
    const s = starts[i];
    if (s === runEnd + 1) { runEnd = s + lens[i]; continue; }
    buf.copy(out, pos, runStart, runEnd); pos += runEnd - runStart;
    out[pos++] = 10;
    runStart = s; runEnd = s + lens[i];
  }
  buf.copy(out, pos, runStart, runEnd); pos += runEnd - runStart;
  out[pos] = 10;
}
writeFileSync(outDir + '/' + name.slice(0, -3) + '.out', out);
