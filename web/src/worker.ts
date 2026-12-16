import { diagnostics, dump, run, run_with_modules } from "../pkg/prism.js";
import type { RunnerRequest, Signal } from "./runner.js";
import { ensureReady } from "./warm.js";

// The playground opts into lifecycle notifications. A plain string still
// gets one transcript, and the REPL multiplexes responses by request id.
interface Req {
  id: number;
  kind: "run" | "diag" | "dump";
  src: string;
}
type Incoming = string | Req | RunnerRequest;

interface WorkerScope {
  onmessage: ((e: MessageEvent<Incoming>) => void) | null;
  postMessage(data: string | Signal | { id: number; data: string }): void;
}
const ctx = globalThis as unknown as WorkerScope;

// The book supplies its package bundle once per worker, including the spare.
let bundle: { names: string[]; sources: string[] } | undefined;

ctx.onmessage = (e) => {
  const boot = ensureReady();
  const msg = e.data;
  if (typeof msg === "string" || msg.kind === "execute") {
    boot
      .then(() => {
        if (typeof msg !== "string") ctx.postMessage({ kind: "started" });
        const source = typeof msg === "string" ? msg : msg.src;
        ctx.postMessage(
          bundle ? run_with_modules(source, bundle.names, bundle.sources) : run(source),
        );
      })
      .catch((err) => ctx.postMessage(`error: ${err}`));
    return;
  }
  if (msg.kind === "warm") {
    if (msg.modules) {
      bundle = { names: Object.keys(msg.modules), sources: Object.values(msg.modules) };
    }
    boot
      .then(() => ctx.postMessage({ kind: "ready" }))
      .catch((err) => ctx.postMessage({ kind: "failed", error: String(err) }));
    return;
  }
  const { id, kind, src } = msg;
  const call = (): string => {
    if (kind === "diag") return diagnostics(src);
    if (kind === "dump") return dump(src);
    return run(src);
  };
  // A wasm trap (e.g. a stack overflow on deep recursion) rejects `boot`/`call`;
  // without this a reply is never posted and the awaiting REPL caller hangs
  // forever. Always answer, tagging the failure so the caller renders an error.
  boot
    .then(() => ctx.postMessage({ id, data: call() }))
    .catch((err) => ctx.postMessage({ id, data: `error: ${err}` }));
};
