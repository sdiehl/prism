// Exercise the real worker lifecycle with deterministic time and message order.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { transformWithEsbuild } from "vite";

const source = readFileSync(new URL("../src/runner.ts", import.meta.url), "utf8");
const { code } = await transformWithEsbuild(source, "runner.ts", { loader: "ts" });
const { createRunner, createSnippetRunner } = await import(
  `data:text/javascript,${encodeURIComponent(code)}`
);
let timer;
globalThis.window = {
  setTimeout(fn, ms) {
    assert.equal(ms, 5000);
    assert.equal(timer, undefined);
    timer = fn;
    return 1;
  },
  clearTimeout() {
    timer = undefined;
  },
};

const workers = [];
function spawn() {
  const worker = {
    messages: [],
    postMessage(request) {
      this.messages.push(request);
    },
    terminate() {
      this.dead = true;
    },
    send(data) {
      this.onmessage({ data });
    },
  };
  workers.push(worker);
  return worker;
}

const replies = [];
const run = createRunner(
  spawn,
  () => replies.push("ready"),
  (text) => replies.push(text),
);
const [first] = workers;
assert.equal(run("slow"), true);
assert.equal(run("duplicate"), false);
assert.deepEqual(first.messages, [{ kind: "warm" }, { kind: "execute", src: "slow" }]);
first.send({ kind: "ready" });
assert.deepEqual(replies, []);
assert.equal(timer, undefined);
const spare = workers[1];
spare.send({ kind: "ready" });
first.send({ kind: "started" });
timer();
assert.ok(first.dead);
assert.match(replies.pop(), /halted after 5s/);
assert.equal(workers.length, 3);
assert.ok(run("next"));
first.send("obsolete");
assert.equal(spare.messages.at(-1).src, "next");
spare.send({ kind: "started" });
spare.send("ok");
assert.deepEqual(replies, ["ok"]);
assert.equal(timer, undefined);

// Boot errors do not keep spawning failed replacements. A click can retry.
const retry = createRunner(
  spawn,
  () => replies.push("ready"),
  (text) => replies.push(text),
);
workers.at(-1).send({ kind: "failed", error: "offline" });
assert.equal(replies.pop(), "error: offline");
assert.equal(workers.length, 4);
assert.ok(retry("again"));
const recovered = workers.at(-1);
recovered.send({ kind: "ready" });
recovered.send({ kind: "started" });
recovered.send("done");
assert.deepEqual(replies, ["ok", "done"]);

// One book page shares its package bundle and queues different buttons.
// A timeout must release the queue and keep the next transcript separate.
const modules = { Example: "fn answer() = 42" };
const execute = createSnippetRunner(spawn, modules);
const pageWorker = workers.at(-1);
assert.deepEqual(pageWorker.messages, [{ kind: "warm", modules }]);
const slow = execute("spin");
const fast = execute("answer");
await Promise.resolve();
pageWorker.send({ kind: "ready" });
const pageSpare = workers.at(-1);
assert.deepEqual(pageSpare.messages, [{ kind: "warm", modules }]);
pageSpare.send({ kind: "ready" });
assert.equal(pageWorker.messages.at(-1).src, "spin");
pageWorker.send({ kind: "started" });
timer();
assert.match(await slow, /halted after 5s/);
await Promise.resolve();
assert.equal(pageSpare.messages.at(-1).src, "answer");
pageWorker.send("late");
pageSpare.send({ kind: "started" });
pageSpare.send("42");
assert.equal(await fast, "42");
assert.equal(timer, undefined);
