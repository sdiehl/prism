// All requests share compiled code. Each gets a new runtime and linear memory.
import { createEngine } from "./engine.mjs";
let submit;
self.onmessage = async ({data: {source, modules = {}, compileOnly, operation, assets}}) => {
  const started = performance.now();
  try {
    submit ??= createEngine(...assets);
    const result = await submit(source, modules, compileOnly, operation);
    postMessage({...result, ms: performance.now() - started});
  } catch (error) {
    postMessage({code: 1, stdout: "", stderr: String(error)});
  }
};
