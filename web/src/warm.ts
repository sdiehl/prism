import init, { run } from "../pkg/prism.js";

// Each worker has its own wasm instance. Exercise the execution path (including
// the embedded library fingerprint) once, without touching user input.
async function warm(): Promise<void> {
  await init();
  const result = run("fn main() = ()");
  if (result.startsWith("error")) throw new Error(result);
}

let ready: Promise<void> | undefined;
export function ensureReady(): Promise<void> {
  ready ??= warm().catch((error) => {
    ready = undefined;
    throw error;
  });
  return ready;
}

// A failed speculative boot is retried by the next request.
void ensureReady().catch(() => {});
