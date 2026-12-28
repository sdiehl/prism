import { missingFeature } from "./host.mjs";

async function load(name) {
  const response = await fetch(new URL(name, import.meta.url));
  if (!response.ok) throw new Error(`${name}: ${response.status}`);
  return response;
}

// Probe the engine itself, including embedded web views and preview releases.
export function compatibilityMessage() {
  const feature = missingFeature();
  if (!feature) return "";
  const advice = feature === "64-bit memory"
    ? "Use Safari 27.3 or later, or a current version of Chrome."
    : "Update your browser or try a current version of Chrome.";
  return `Prism cannot run in this browser. It needs WebAssembly ${feature}. ${advice}`;
}

async function prepare() {
  const message = compatibilityMessage();
  if (message) throw new Error(message);
  const wasm = async name => WebAssembly.compile(await (await load(name)).arrayBuffer());
  return Promise.all([
    wasm("browser.wasm"),
    wasm("prism_runtime.wasm"),
    load("library.json").then(r => r.json()),
  ]);
}

// The editor has independently cancellable channels. Compile the immutable
// modules once per page and structured-clone them to each new worker.
let shared;
function assets() {
  return shared ??= prepare().catch(error => {
    shared = undefined;
    throw error;
  });
}

// A runner belongs to one editor. A new run supersedes an outstanding edit.
export function createRunner(timeout = 15000) {
  let worker, pending, preparing;
  function stop(reason = "Cancelled") {
    if (worker) {
      worker.onmessage = worker.onerror = null;
      worker.terminate();
    }
    worker = undefined;
    pending?.({code: 1, stdout: "", stderr: reason});
  }
  function request(source, modules, compileOnly, operation) {
    if (pending) stop();
    return new Promise(resolve => {
      const fresh = !worker;
      worker ??= new Worker(new URL("./worker.mjs", import.meta.url), {type: "module"});
      const timer = setTimeout(() => stop("Execution timed out"), timeout);
      pending = result => {
        clearTimeout(timer);
        pending = undefined;
        resolve(result);
      };
      worker.onmessage = event => pending(event.data);
      worker.onerror = event => stop(event.message);
      const current = worker;
      const send = assets => {
        if (worker === current) current.postMessage({source, modules, compileOnly, operation, assets});
      };
      (fresh ? assets() : Promise.resolve()).then(send).catch(error => {
        if (worker === current) stop(String(error));
      });
    });
  }
  // Selection only warms the compiler. A click during compilation joins
  // that request, then executes the cached module with a fresh runtime.
  function precompile(source) {
    if (preparing?.source === source) return preparing.done;
    const done = request(source, {}, true);
    preparing = {source, done};
    const clear = () => {
      if (preparing?.done === done) preparing = undefined;
    };
    done.then(clear, clear);
    return done;
  }
  function cancelPrecompile() {
    if (preparing) stop();
  }
  async function run(source, modules = {}) {
    if (preparing?.source === source && !Object.keys(modules).length) {
      const result = await preparing.done;
      if (result.code) return result;
    }
    return request(source, modules, false);
  }
  function inspect(operation, source, modules = {}) {
    return request(source, modules, false, operation);
  }
  return {run, stop, precompile, cancelPrecompile, inspect};
}

// mdBook queues clicks from separate examples on the same page.
export function createSnippetRunner(_spawn, modules) {
  const message = compatibilityMessage();
  if (message) return async () => "error: " + message;
  const runner = createRunner();
  let queue = Promise.resolve();
  return source => {
    const result = queue.then(() => runner.run(source, modules));
    queue = result.catch(() => {});
    return result.then(({code, stdout, stderr}) =>
      code || stderr ? "error: " + stderr : stdout);
  };
}
