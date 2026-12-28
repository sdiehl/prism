// Run one program in a browser worker and post what it did.
import { run } from "./runtime/host.mjs";

onmessage = async ({ data: name }) => {
  const load = async (path) => (await fetch(path)).arrayBuffer();
  const text = new TextDecoder();
  let output = "";
  const write = (_fd, bytes) => (output += text.decode(bytes));
  const started = performance.now();
  let code;
  try {
    code = await run(await load(`${name}.wasm`), await load("runtime/prism_runtime.wasm"), { write });
  } catch (e) {
    output += String(e);
  }
  postMessage({ name, code, output, ms: Math.round(performance.now() - started) });
};
