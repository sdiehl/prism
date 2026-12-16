// A dedicated worker for the chaos counter's batches. Each batch recompiles the
// swarm kernel in wasm (~1s) and runs `count` schedules; doing that off the main
// thread keeps the interleaving animation smooth while the counter climbs. The
// protocol is a bare {start, count} request answered with the raw `batch_report`
// transcript (or an `error:` line).
import { resident_run } from "../pkg/prism.js";
import { ensureReady } from "./warm.js";

interface Req {
  start: number;
  count: number;
}
interface Scope {
  onmessage: ((e: MessageEvent<Req>) => void) | null;
  postMessage(data: unknown): void;
}
const ctx = globalThis as unknown as Scope;

ctx.onmessage = (e) => {
  const { start, count } = e.data;
  ensureReady()
    .then(() =>
      ctx.postMessage(resident_run("chaos", `batch_report(${start}, ${count}, n_workers)`)),
    )
    .catch((err) => ctx.postMessage(`error: ${err}`));
};
