// Compile in one runtime, then give the emitted program its own memory, globals
// and console. Only immutable WebAssembly.Modules survive across submissions.
import { run } from "./host.mjs";

const MAX_ENTRIES = 8;
const MAX_BYTES = 8 * 1024 * 1024;

async function execute(program, runtime, args = []) {
  const streams = [null, [], []];
  let memoryBytes, size = 0;
  const code = await run(program, runtime, {
    args,
    write(fd, bytes) {
      size += bytes.length;
      if (size > MAX_BYTES) throw new Error("Output exceeds 8 MiB");
      streams[fd].push(bytes);
    },
    memorySize(bytes) { memoryBytes = bytes; },
  });
  const [stdout, stderr] = await Promise.all(streams.slice(1).map(parts => new Blob(parts).text()));
  return {code, stdout, stderr, memoryBytes};
}

export function createEngine(compiler, runtime, {prelude, files}) {
  // A worker owns one immutable compiler, runtime and standard library.
  // Exact keys also account for edits to any supplied package source.
  const cache = new Map();
  let used = 0;
  return async function submit(source, modules = {}, compileOnly = false, operation = "compile") {
    if (typeof source !== "string" || source.includes("\0")) throw new Error("Invalid source");
    const entries = Object.entries(modules).sort(([a], [b]) => a < b ? -1 : a > b ? 1 : 0);
    if (operation === "tokens" || operation === "format") {
      return execute(compiler, runtime, [operation, source, ""]);
    }
    const args = [operation, source, prelude, ...files];
    for (const [name, text] of entries) {
      if (!/^[A-Z]\w*(\.[A-Z]\w*)*$/.test(name)) throw new Error("Invalid module name");
      args.push("./" + name.replaceAll(".", "/") + ".pr", text);
    }
    if (args.some(s => typeof s !== "string" || s.includes("\0"))) throw new Error("Invalid source");
    if (operation !== "compile") return execute(compiler, runtime, args);
    const key = JSON.stringify([source, entries]);
    const start = performance.now();
    let item = cache.get(key);
    const cached = !!item;
    if (item) {
      cache.delete(key);
      cache.set(key, item);
    } else {
      const build = await execute(compiler, runtime, args);
      if (build.code) return {...build, cached, phase: "compile"};
      const bytes = Uint8Array.from(atob(build.stdout), c => c.charCodeAt(0));
      const program = await WebAssembly.compile(bytes);
      const size = bytes.length + key.length * 2;
      item = {program, size};
      if (size <= MAX_BYTES) {
        while (cache.size >= MAX_ENTRIES || used + size > MAX_BYTES) {
          const oldest = cache.keys().next().value;
          used -= cache.get(oldest).size;
          cache.delete(oldest);
        }
        cache.set(key, item);
        used += size;
      }
    }
    const compiled = performance.now();
    if (compileOnly) {
      return {code: 0, phase: "compile", cached, compileMs: compiled - start, stdout: "", stderr: ""};
    }
    const result = await execute(item.program, runtime);
    return {...result, cached, phase: "execute", compileMs: compiled - start,
      runMs: performance.now() - compiled};
  };
}
