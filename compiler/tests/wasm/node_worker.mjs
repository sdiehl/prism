// Run one program in a Node worker, which has the default worker stack.
import { readFileSync } from "node:fs";
import { Worker, isMainThread, workerData } from "node:worker_threads";

if (isMainThread) {
  const worker = new Worker(new URL(import.meta.url), { workerData: process.argv.slice(2) });
  worker.on("exit", (code) => (process.exitCode = code));
} else {
  const [directory, name] = workerData;
  const { run } = await import(`${directory}/runtime/host.mjs`);
  const load = (path) => readFileSync(`${directory}/${path}`);
  const text = new TextDecoder();
  let output = "";
  const write = (_fd, bytes) => (output += text.decode(bytes));
  const code = await run(load(`${name}.wasm`), load("runtime/prism_runtime.wasm"), { write });
  process.stdout.write(output);
  process.exit(code);
}
