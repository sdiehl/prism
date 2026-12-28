// Run the hand-built module and hold each result to its definition.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

const scratch = new DataView(new ArrayBuffer(8));
const bits = (x) => (scratch.setFloat64(0, x), scratch.getBigInt64(0));
const real = (n) => (scratch.setBigInt64(0, n), scratch.getFloat64(0));
const wrap = (n) => BigInt.asIntN(64, n);

const memory = new WebAssembly.Memory({ initial: 1n, address: "i64" });
const placed = 4096n;
const seen = [];
const runtime = {
  memory,
  malloc: () => placed,
  half: (x) => x / 2,
  seen: (n) => seen.push(n),
};
const { instance } = await WebAssembly.instantiate(readFileSync(process.argv[2]), { runtime });
const f = instance.exports;

const least = -(2n ** 63n);
const most = 2n ** 63n - 1n;
const words = [0n, 1n, -1n, 2n, 63n, 64n, 65n, -64n, 12345678901n, least, most];
const reals = [
  0, -0, 0.5, -0.5, 1.5, 2.5, -2.5, 0.49999999999999994, -0.49999999999999994,
  1e300, -1e300, 2 ** 52 + 1, 2 ** 53, 2 ** 63, -(2 ** 63), 9.3e18, 5e-324,
  Infinity, -Infinity, NaN,
];

const integer = {
  add: (a, b) => a + b,
  sub: (a, b) => a - b,
  and: (a, b) => a & b,
  or: (a, b) => a | b,
  xor: (a, b) => a ^ b,
  shl: (a, b) => a << (b & 63n),
  shr: (a, b) => a >> (b & 63n),
  eq: (a, b) => a === b,
  ne: (a, b) => a !== b,
  lt: (a, b) => a < b,
  gt: (a, b) => a > b,
  le: (a, b) => a <= b,
  ge: (a, b) => a >= b,
};
const floating = {
  fadd: (a, b) => a + b,
  fsub: (a, b) => a - b,
  fmul: (a, b) => a * b,
  fdiv: (a, b) => a / b,
};
const ordering = {
  feq: (a, b) => a === b,
  fne: (a, b) => a !== b,
  flt: (a, b) => a < b,
  fgt: (a, b) => a > b,
  fle: (a, b) => a <= b,
  fge: (a, b) => a >= b,
};
// Ties go away from zero.
const round = (x) => {
  const whole = Math.trunc(x);
  return Math.abs(x - whole) >= 0.5 ? whole + Math.sign(x) : whole;
};
const rounding = {
  round,
  fabs: Math.abs,
  fneg: (x) => -x,
  ceil: Math.ceil,
  floor: Math.floor,
  trunc: Math.trunc,
  sqrt: Math.sqrt,
};
const saturate = (x) =>
  Number.isNaN(x) ? 0n : x >= 2 ** 63 ? most : x < -(2 ** 63) ? least : BigInt(Math.trunc(x));

const pairs = (xs) => xs.flatMap((a) => xs.map((b) => [a, b]));
for (const [name, op] of Object.entries(integer))
  for (const [a, b] of pairs(words))
    assert.equal(f[name](a, b), wrap(BigInt(op(a, b))), `${name} ${a} ${b}`);
for (const [name, op] of Object.entries(floating))
  for (const [a, b] of pairs(reals))
    assert.ok(Object.is(real(f[name](bits(a), bits(b))), op(a, b)), `${name} ${a} ${b}`);
for (const [name, op] of Object.entries(ordering))
  for (const [a, b] of pairs(reals))
    assert.equal(f[name](bits(a), bits(b)), BigInt(op(a, b)), `${name} ${a} ${b}`);
for (const [name, op] of Object.entries(rounding))
  for (const x of reals) assert.ok(Object.is(real(f[name](bits(x))), op(x)), `${name} ${x}`);
for (const x of reals) assert.equal(f.ftoi(bits(x)), saturate(x), `ftoi ${x}`);
for (const n of words) assert.equal(real(f.itof(n)), Number(n), `itof ${n}`);

assert.equal(f.fib(90n, 0n, 1n), 2880067194370816120n);
assert.equal(f.even(50_000_000n), 1n);
assert.equal(f.even(50_000_001n), 0n);
assert.deepEqual([-1n, 5n, 11n].map((n) => f.clamp(n, 0n, 9n)), [0n, 5n, 9n]);
const past = 2n ** 32n + 3n;
assert.deepEqual([2n, 3n, 6n, 7n, past, least].map(f.dense), [-1n, 30n, 60n, -1n, -1n, -1n]);
assert.deepEqual([-7n, 2n, 10n ** 12n, 0n].map(f.sparse), [-70n, 20n, 10n ** 13n, -1n]);
assert.equal(f.memory(1024n, -9n), -9n);
assert.deepEqual([0n, 8n].map(f.constant), [-5n, most]);
assert.equal(new TextDecoder().decode(new Uint8Array(memory.buffer, Number(f.text()), 6)), "hello\0");
assert.equal(f.wide(), -1n);
assert.equal(real(f.halve(bits(3))), 1.5);
[0n, 7n, 8n, -8n].forEach(f.guard);
assert.deepEqual(seen, [8n, -8n]);
console.log("hand-built module: ok");
