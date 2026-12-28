// Run a Prism program against the runtime module. This file uses only what a
// browser worker offers. The caller supplies the console.
const FAULT = 134;

class Exit extends Error {
  constructor(code) {
    super(`exit ${code}`);
    this.code = code;
  }
}

// Each probe is the smallest module that needs its feature.
const magic = [0, 97, 115, 109, 1, 0, 0, 0];
const probes = {
  "64-bit memory": [5, 3, 1, 4, 1],
  "tail calls": [1, 4, 1, 96, 0, 0, 3, 2, 1, 0, 10, 6, 1, 4, 0, 18, 0, 11],
};

export function missingFeature() {
  return Object.keys(probes).find(
    (name) => !WebAssembly.validate(new Uint8Array([...magic, ...probes[name]])),
  );
}

// The system bounds one request for random bytes.
function randomize(bytes) {
  const most = 65536;
  for (let at = 0; at < bytes.length; at += most)
    crypto.getRandomValues(bytes.subarray(at, at + most));
}

const now = [
  () => BigInt(Date.now()) * 1000000n,
  () => BigInt(Math.round(performance.now() * 1e6)),
];

// Run to completion and return the exit code. `write(fd, bytes)` receives a
// copy it may keep. `read(bytes)` fills a span of standard input and returns
// how many bytes it wrote, zero at the end.
export async function run(program, runtime, { args = [], env = {}, write, read = () => 0, memorySize }) {
  const complain = (message) => {
    write(2, new TextEncoder().encode(`fatal: ${message}\n`));
    return FAULT;
  };
  const missing = missingFeature();
  if (missing) return complain(`this browser does not support WebAssembly ${missing}`);

  let memory;
  let entry;
  const span = (at, n) => new Uint8Array(memory.buffer, Number(at), Number(n));
  const host = {
    write: (fd, at, n) => write(fd, span(at, n).slice()),
    read: (_fd, at, n) => BigInt(read(span(at, n))),
    clock: (id) => now[id](),
    random: (at, n) => randomize(span(at, n)),
    exit: (code) => {
      throw new Exit(code);
    },
  };

  const compile = b => b instanceof WebAssembly.Module ? b : WebAssembly.compile(b);
  const [compiled, base] = await Promise.all([program, runtime].map(compile));
  try {
    const support = await WebAssembly.instantiate(base, {
      host,
      env: { prismfn_main: () => entry() },
    });
    memory = support.exports.memory;
    const absent = WebAssembly.Module.imports(compiled).find((i) => !(i.name in support.exports));
    if (absent) return complain(`the WebAssembly runtime has no ${absent.name}`);
    entry = (await WebAssembly.instantiate(compiled, { runtime: support.exports })).exports
      .prismfn_main;

    const encoder = new TextEncoder();
    const place = (bytes) => {
      const at = support.exports.malloc(BigInt(bytes.length));
      span(at, bytes.length).set(bytes);
      return at;
    };
    const strings = (list) => list.map((s) => place(encoder.encode(`${s}\0`)));
    const settings = Object.entries(env).map(([k, v]) => `${k}=${v}`);
    const vector = [...strings(["prism", ...args]), 0n, ...strings(settings), 0n];
    const argv = place(new Uint8Array(new BigInt64Array(vector).buffer));
    support.exports.start(args.length + 1, argv);
  } catch (e) {
    if (e instanceof Exit) return e.code;
    if (e instanceof RangeError) return complain("stack overflow");
    if (e instanceof WebAssembly.RuntimeError) return complain(e.message);
    throw e;
  } finally {
    // Linear memory can grow but never shrinks over the lifetime of a run.
    if (memory) memorySize?.(memory.buffer.byteLength);
  }
}
