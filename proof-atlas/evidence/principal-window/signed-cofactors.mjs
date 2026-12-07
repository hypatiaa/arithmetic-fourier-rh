// node signed-cofactors.mjs 100000000 > signed-cofactors-results.json
import assert from 'node:assert/strict';

const limit = Number(process.argv[2] ?? 100_000_000);
assert(Number.isInteger(limit) && limit >= 100 && limit <= 100_000_000);
const root = Math.floor(Math.sqrt(limit));
const scale = 2 ** 19;
const reciprocalScale = 2 ** 50;
const block = 1 << 20;
const early = 68_226_537;
const late = 77_774_198;
const peak = 73_791_943;
const coprime = n => n % 2 !== 0 && n % 3 !== 0;
const slot = n => 2 * Math.floor(n / 6) + (n % 6 === 5 ? 1 : 0);
const capacity = n => 2 * Math.floor(n / 6) + 2;
const count6 = n => 2 * Math.floor(n / 6) + Number(n % 6 >= 1) + Number(n % 6 >= 5);

// 16 terms of 2 atanh(z), 0 <= z <= 1/3. All terms are positive.
function logRatio(r) {
  const z = (r - 1) / (r + 1);
  const z2 = z * z;
  let power = z;
  let value = 0;
  for (let j = 0; j < 16; j++) {
    value += power / (2 * j + 1);
    power *= z2;
  }
  return 2 * value;
}

const log2 = logRatio(2);
function logInteger(n) {
  const e = 31 - Math.clz32(n);
  return e * log2 + logRatio(n / (2 ** e));
}

const logBins = Array.from({length: 1 << 15}, (_, n) =>
  n < 256 ? 0 : Math.floor((logInteger(n) - 1e-10) * 65536));
const log2Lower = Math.floor((log2 - 1e-10) * 65536);
function logLowerUnits(n) {
  const shift = Math.max(0, (31 - Math.clz32(n)) - 8);
  const bin = n >>> shift;
  return bin < 256 ? Math.floor((logInteger(n) - 1e-10) * 65536) :
    logBins[bin] + shift * log2Lower;
}

const weights = new Int32Array(capacity(limit));
const smallPrimes = [];
const composite = new Uint8Array((limit >>> 1) + 1);
for (let p = 5; p <= limit; p += 2) {
  if (p % 3 === 0 || composite[p >>> 1]) continue;
  if (p <= root) {
    smallPrimes.push(p);
    for (let m = p * p; m <= limit; m += 2 * p) composite[m >>> 1] = 1;
  }
  const weight = Math.round(scale * logInteger(p));
  for (let power = p; power <= limit; power *= p) weights[slot(power)] = weight;
}

const smallMu = new Int8Array(root + 1);
for (let d = 1; d <= root; d += 2) if (d % 3 !== 0) smallMu[d] = 1;
for (const p of smallPrimes) {
  for (let d = p; d <= root; d += p) smallMu[d] *= -1;
  for (let d = p * p; d <= root; d += p * p) smallMu[d] = 0;
}
const activeCofactors = [];
for (let d = 1; d <= root; d++) if (smallMu[d]) activeCofactors.push(d);
const smallHarmonic = new Float64Array(root + 1);
for (let d = 1; d <= root; d++) {
  smallHarmonic[d] = smallHarmonic[d - 1] + smallMu[d] * Math.round(reciprocalScale / d);
}

const marks = [...new Set([2, 35, 73, 100, 1000, 10_000, 100_000, 1_000_000,
  10_000_000, early, peak, late, 100_000_000, limit].filter(x => x <= limit))].sort((a,b) => a-b);
const queries = new Set([0]);
for (const x of marks) {
  const u = Math.floor(Math.sqrt(x));
  for (let k = 1; k <= u; k++) {
    queries.add(Math.floor(x / k));
    queries.add(Math.floor(x / (2 * k)));
    queries.add(Math.max(u, Math.floor(x / (2 * k))));
  }
}
const queryList = [...queries].sort((a,b) => a-b);
const prefix = new Map([[0, [0,0]]]);

// A term (d,k) is in the short cofactor band on [max(dk,d²), 2dk).
// Encode the interval starts and exits in the current block.
const events = new Float64Array(block);
const countEvents = new Float64Array(block);
function addEvents(lo, hi) {
  events.fill(0);
  countEvents.fill(0);
  for (const d of activeCofactors) {
    const sq = d * d;
    if (sq > hi) break;
    const mu = smallMu[d];
    const mid = Math.floor(d / 2) + 1;
    if (lo <= sq) {
      for (let k = mid | 1; k < d; k += 2) {
        if (k % 3) {
          events[sq - lo] += mu * (weights[slot(k)] - 3 * scale);
          countEvents[sq - lo] += mu;
        }
      }
    }
    let top = Math.floor(hi / d);
    for (let k = Math.max(d, Math.ceil(lo / d)) | 1; k <= top; k += 2) {
      if (k % 3) {
        events[d * k - lo] += mu * (weights[slot(k)] - 3 * scale);
        countEvents[d * k - lo] += mu;
      }
    }
    top = Math.floor(hi / (2 * d));
    for (let k = Math.max(mid, Math.ceil(lo / (2 * d))) | 1; k <= top; k += 2) {
      if (k % 3) {
        events[2 * d * k - lo] -= mu * (weights[slot(k)] - 3 * scale);
        countEvents[2 * d * k - lo] -= mu;
      }
    }
  }
}

const ranges = [[2,99], [100,999], [1000,9999], [10_000,99_999], [100_000,999_999],
  [1_000_000,9_999_999], [10_000_000,99_999_999], [100_000_000,limit], [early,late]]
  .filter(([lo,hi]) => lo <= hi && lo <= limit).map(([lo,hi]) => ({lo,hi: Math.min(hi,limit), count:0,
    opposed:0, definitelyOpposed:0, definitelyTogether:0, shortOver:0, longOver:0,
    totalOver:0, record: null, upper:0, maxShort:0, maxLong:0, sumSquares:[0,0,0,0],
    linearUpper:0, linearOpposed:0, linearDefinitelyOpposed:0, linearDefinitelyTogether:0,
    linearMaxShort:0, linearMaxLong:0, linearRecord:null}));

const remaining = new Uint32Array(block);
const radical = new Int32Array(block);
const signs = new Int8Array(block);
const history = new Int32Array(capacity(Math.floor(limit / 2)));
const signHistory = new Int8Array(history.length);
const checkpoints = [];
let short = 0, shortCount = 0, W = 0, V = 0, psi = 0, mertens = 0, harmonic = 0;
let query = 1, mark = 0, s = 1, omegaMax = 0;
for (let power = 5; power <= limit; power *= 5) omegaMax++;

for (let lo = 1; lo <= limit; lo += block) {
  const hi = Math.min(limit, lo + block - 1);
  const length = hi - lo + 1;
  addEvents(lo, hi);
  signs.fill(1, 0, length);
  radical.fill(0, 0, length);
  for (let i = 0; i < length; i++) remaining[i] = lo + i;
  for (const p of smallPrimes) {
    const square = p * p;
    if (square > hi) break;
    const qlog = weights[slot(p)];
    for (let i = (p - lo % p) % p; i < length; i += p) {
      signs[i] *= -1;
      radical[i] += qlog;
      remaining[i] /= p;
    }
    for (let i = (square - lo % square) % square; i < length; i += square) signs[i] = 0;
  }

  for (let i = 0; i < length; i++) {
    const x = lo + i;
    short += events[i];
    shortCount += countEvents[i];
    if (x === (s + 1) ** 2) s++;
    if (coprime(x)) {
      const rem = remaining[i];
      const mu = signs[i] ? (rem > 1 ? -signs[i] : signs[i]) : 0;
      const term = mu ? mu * (radical[i] + (rem > 1 ? weights[slot(rem)] : 0)) : 0;
      W += term;
      V += mu;
      mertens += mu;
      psi += weights[slot(x)];
      if (x <= root) assert.equal(mu, smallMu[x]);
      if (2 * x <= limit) {
        history[slot(x)] = term;
        signHistory[slot(x)] = mu;
      }
      harmonic += mu * Math.round(reciprocalScale / x);
      if (!Number.isSafeInteger(harmonic)) throw Error(`reciprocal overflow at ${x}`);
    } else if (x % 2 === 0 && coprime(x / 2)) {
      W -= history[slot(x / 2)];
      V -= signHistory[slot(x / 2)];
    }
    if (x === queryList[query]) {
      prefix.set(x, [mertens, psi]);
      query++;
    }
    if (x === 1) continue;
    const total = 0 - W;
    const long = total - short;
    const budget = Math.sqrt(x) * Math.log(x);
    const logError = omegaMax * (count6(x) - count6(Math.floor(x/2))) / scale;
    const lowerBudget = s * logLowerUnits(x) / 65536;
    const fullCenter = x * harmonic / (2 * reciprocalScale);
    const smallCenter = x * smallHarmonic[s] / (2 * reciprocalScale);
    const centerError = x * count6(x) / (2 * reciprocalScale) + 1e-4;
    const smallCenterError = x * count6(s) / (2 * reciprocalScale) + 1e-4;
    const linearShort = short / scale + 3 * shortCount - smallCenter;
    const linearTotal = total / scale - fullCenter;
    const linearLong = linearTotal - linearShort;
    for (const a of ranges) {
      if (x < a.lo || x > a.hi) continue;
      a.count++;
      a.opposed += Number((short < 0 && long > 0) || (short > 0 && long < 0));
      if (Math.min(Math.abs(short), Math.abs(long)) / scale > logError) {
        if ((short < 0) === (long < 0)) a.definitelyTogether++;
        else a.definitelyOpposed++;
      }
      a.shortOver += Number(Math.abs(short) > scale * budget);
      a.longOver += Number(Math.abs(long) > scale * budget);
      a.totalOver += Number(Math.abs(total) > scale * budget);
      const ratio = Math.abs(total) / (scale * budget);
      a.upper = Math.max(a.upper, (Math.abs(total) / scale + logError) / lowerBudget);
      a.maxShort = Math.max(a.maxShort, Math.abs(short) / (scale * budget));
      a.maxLong = Math.max(a.maxLong, Math.abs(long) / (scale * budget));
      if (a.record === null || ratio > a.record.ratio) a.record = {x,V,short,long,total,ratio};
      const left = short / (scale * budget);
      const right = long / (scale * budget);
      a.sumSquares[0] += left * left;
      a.sumSquares[1] += right * right;
      a.sumSquares[2] += left * right;
      a.sumSquares[3] += ratio * ratio;
      if ((linearShort < 0) !== (linearLong < 0) && linearShort && linearLong) a.linearOpposed++;
      if (Math.abs(linearShort) > logError + smallCenterError &&
          Math.abs(linearLong) > logError + smallCenterError + centerError) {
        if ((linearShort < 0) === (linearLong < 0)) a.linearDefinitelyTogether++;
        else a.linearDefinitelyOpposed++;
      }
      a.linearUpper = Math.max(a.linearUpper,
        (Math.abs(linearTotal) + logError + centerError) / lowerBudget);
      a.linearMaxShort = Math.max(a.linearMaxShort, Math.abs(linearShort) / budget);
      a.linearMaxLong = Math.max(a.linearMaxLong, Math.abs(linearLong) / budget);
      const linearRatio = Math.abs(linearTotal) / budget;
      if (a.linearRecord === null || linearRatio > a.linearRecord.ratio) {
        a.linearRecord = {x, V, linearShort, linearLong, linearTotal, ratio: linearRatio};
      }
    }
    if (x === marks[mark]) {
      checkpoints.push({x,V,short,long,total,logError,shortCount,smallCenter,fullCenter,
        centerError,linearShort,linearLong,linearTotal});
      mark++;
    }
  }
}

// At landmarks recompute both parts via independent quotient queries.
for (const row of checkpoints) {
  const {x} = row;
  const u = Math.floor(Math.sqrt(x));
  let left = 0, right = 0, unsignedShort = 0, linearUnsignedShort = 0, directCount = 0;
  const bins = [];
  for (let d = 1; d <= u; d++) {
    const a = Math.floor(x / d), b = Math.floor(x / (2 * d));
    if (smallMu[d]) {
      const count = count6(a) - count6(b);
      const centered = prefix.get(a)[1] - prefix.get(b)[1] - 3 * scale * count;
      const term = smallMu[d] * centered;
      left += term;
      directCount += smallMu[d] * count;
      unsignedShort += Math.abs(term);
      linearUnsignedShort += Math.abs((prefix.get(a)[1] - prefix.get(b)[1]) / scale - x / (2 * d));
      const k = 31 - Math.clz32(d);
      bins[k] = (bins[k] ?? 0) + term;
    }
    if (coprime(d)) {
      const weight = weights[slot(d)] - 3 * scale;
      right += weight * (prefix.get(a)[0] - prefix.get(Math.max(u, b))[0]);
    }
  }
  assert.equal(left, row.short, `short at ${x}`);
  assert.equal(right, row.long, `long at ${x}`);
  assert.equal(directCount, row.shortCount, `signed count at ${x}`);
  assert.equal(row.V, prefix.get(x)[0] - prefix.get(Math.floor(x / 2))[0], `V at ${x}`);
  row.cofactorOne = prefix.get(x)[1] - prefix.get(Math.floor(x / 2))[1] -
    3 * scale * (count6(x) - count6(Math.floor(x / 2)));
  row.unsignedShort = unsignedShort;
  row.linearUnsignedShort = linearUnsignedShort;
  row.shortByDyadicCofactor = bins;
}
console.log(JSON.stringify({limit, scale, checkpoints, ranges, omegaMax,
  method: 'Exact signed integer events with interval-bounded fixed-point logarithms'}, null, 2));
