type Modules = Record<string, string>;
export type RunnerRequest = { kind: "warm"; modules?: Modules } | { kind: "execute"; src: string };
export type Signal = { kind: "ready" | "started" } | { kind: "failed"; error: string };

const HALT_MS = 5000;

// Keep the queued source in the worker's message queue. Only "started" arms
// the timer, including when a second halt outruns the replacement's warm-up.
export function createRunner(
  spawn: () => Worker,
  onReady: () => void,
  onResult: (text: string) => void,
  modules?: Modules,
) {
  let busy = false;
  let timer: number | undefined;
  let spare: Worker | undefined;
  let active: Worker | undefined = start();

  function start(): Worker {
    const worker = spawn();
    worker.onerror = (event) => fail(worker, event.message);
    worker.onmessage = ({ data }: MessageEvent<Signal | string>) => {
      if (typeof data !== "string" && data.kind === "failed") {
        fail(worker, data.error);
        return;
      }
      if (worker !== active) return;
      if (typeof data === "string") {
        finish(data);
      } else if (data.kind === "ready") {
        spare ??= start();
        if (!busy) onReady();
      } else if (busy && timer === undefined) {
        timer = window.setTimeout(() => {
          fail(worker, `execution halted after ${HALT_MS / 1000}s (possible infinite loop)`);
        }, HALT_MS);
      }
    };
    const warm: RunnerRequest = { kind: "warm" };
    if (modules) warm.modules = modules;
    worker.postMessage(warm);
    return worker;
  }

  function finish(text: string): void {
    window.clearTimeout(timer);
    timer = undefined;
    busy = false;
    onResult(text);
  }

  function fail(worker: Worker, message: string): void {
    worker.terminate();
    if (worker === spare) {
      spare = undefined;
    } else if (worker === active) {
      // Avoid a loop of failed boots. A subsequent click can retry.
      active = spare;
      spare = undefined;
      if (active) spare = start();
      finish(`error: ${message}`);
    }
  }

  return (source: string): boolean => {
    if (busy) return false;
    active ??= start();
    active.postMessage({ kind: "execute", src: source } satisfies RunnerRequest);
    busy = true;
    return true;
  };
}

// Several book examples can be clicked while the same worker is busy.
// Serialize requests so each button receives exactly its own transcript.
export function createSnippetRunner(spawn: () => Worker, modules?: Modules) {
  let reply: ((text: string) => void) | undefined;
  const run = createRunner(
    spawn,
    () => {},
    (text) => {
      reply?.(text);
      reply = undefined;
    },
    modules,
  );
  let queue = Promise.resolve();
  return (source: string): Promise<string> => {
    const result = queue.then(
      () =>
        new Promise<string>((resolve) => {
          reply = resolve;
          run(source);
        }),
    );
    queue = result.then(
      () => {},
      () => {},
    );
    return result;
  };
}
