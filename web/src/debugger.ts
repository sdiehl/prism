import {
  ArrowRight,
  Braces,
  ChevronRight,
  createElement,
  FileCode2,
  GitBranch,
  Layers,
  ListTree,
  Pause,
  Pencil,
  Play,
  SkipBack,
  SkipForward,
  StepBack,
  StepForward,
  Terminal,
  Zap,
} from "lucide";
import { bookRunner } from "./compiler.js";
import { type Branch, graph, owner } from "./debug/branches.js";
import { examples } from "./debug/examples.js";
import { paint, type Token } from "./debug/source.js";
import { type Input, isOutput, type Recording, timeline } from "./debug/timeline.js";
import "./debugger.css";

const el = <T extends HTMLElement = HTMLElement>(id: string) => document.getElementById(id) as T;
const button = (id: string) => el<HTMLButtonElement>(id);
const select = el<HTMLSelectElement>("example");
const cursor = el<HTMLInputElement>("cursor");
const editor = el<HTMLDialogElement>("editor");
const source = el<HTMLTextAreaElement>("source");
const answer = el<HTMLInputElement>("answer");
const reads = el<HTMLSelectElement>("reads");
const inputForm = el<HTMLFormElement>("input-form");
const code = el("code");
const status = el("status");
const workspace = el("workspace");
const worker = bookRunner();

for (const [id, icon] of Object.entries({
  file: FileCode2,
  edit: Pencil,
  first: SkipBack,
  back: StepBack,
  next: StepForward,
  last: SkipForward,
  "calls-title": Layers,
  "handlers-title": Zap,
  "locals-title": Braces,
  "console-title": Terminal,
}))
  el(id).prepend(createElement(icon));

let branches: Branch[] = [];
let active = 0;
let historyGraph: ReturnType<typeof graph> | undefined;
let run: Recording;
let program = "";
let lines: HTMLElement[] = [];
let activeLine: HTMLElement | undefined;
let playing: number | undefined;

let events: Map<number, HTMLButtonElement>;
const example = () => examples[select.selectedIndex];

function span(value: string, cls = "") {
  const node = document.createElement("span");
  node.className = cls;
  node.textContent = value;
  return node;
}

function playback(on: boolean) {
  clearInterval(playing);
  playing = on ? window.setInterval(() => seek(cursor.valueAsNumber + 1), 450) : undefined;
  button("play").replaceChildren(createElement(on ? Pause : Play));
  button("play").ariaLabel = on ? "Pause" : "Play";
}

function jump(i: number) {
  playback(false);
  seek(i);
}

function seek(index: number) {
  const last = run.frames.length - 1;
  const i = Math.min(last, Math.max(0, index));
  const { stop, row, output } = run.frames[i];
  cursor.valueAsNumber = i;
  historyGraph?.seek(i);
  if (row && run.reads.length > 1) {
    const read = run.reads.findIndex((r) => r.frame === i);
    if (read >= 0 && read !== reads.selectedIndex) selectRead(read);
  }
  el("location").textContent =
    `${stop.file}:${stop.line}:${stop.column} · Core step ${row?.step ?? stop.step}`;
  button("first").disabled = button("back").disabled = i === 0;
  button("last").disabled = button("next").disabled = i === last;
  if (i === last) playback(false);
  const state = i === last ? (run.state === "done" ? "End" : `Awaiting ${run.state} input`) : "";
  el("position").textContent = `Stop ${i + 1} / ${last + 1}${state ? ` · ${state}` : ""}`;

  activeLine?.classList.remove("current");
  activeLine = stop.file === "Main.pr" ? lines[stop.line - 1] : undefined;
  if (activeLine) {
    activeLine.classList.add("current");
    const top = activeLine.offsetTop;
    if (top < code.scrollTop || top + activeLine.offsetHeight > code.scrollTop + code.clientHeight)
      code.scrollTop = top - code.clientHeight / 2;
  }
  el("locals").replaceChildren(
    ...stop.locals.map((local) => {
      const match = /^(.+?) : (.+?) = (.*)$/s.exec(local);
      if (!match) return span(local);
      const item = document.createElement("div");
      item.append(span(match[1]), span(match[2], "tk-ty"), span(match[3], "value"));
      return item;
    }),
  );
  el("calls").replaceChildren(
    ...stop.calls.map((name, j) => {
      const frame = span(name);
      if (j) frame.prepend(createElement(ChevronRight));
      return frame;
    }),
  );
  const handlers = el("handlers");
  const expanded = handlers.querySelector("details")?.open;
  handlers.replaceChildren();
  // Collapse the common suffix of the current and initial handler stacks.
  const outer = run.frames[0].stop.handlers;
  let end = stop.handlers.length;
  let n = outer.length;
  while (end && n && stop.handlers[end - 1] === outer[n - 1]) {
    end--;
    n--;
  }
  for (const name of stop.handlers.slice(0, end)) handlers.append(span(name));
  if (end < stop.handlers.length) {
    const details = document.createElement("details");
    const summary = document.createElement("summary");
    summary.textContent = `Outer (${stop.handlers.length - end})`;
    details.open = expanded ?? false;
    details.append(summary, ...stop.handlers.slice(end).map((h) => span(h)));
    handlers.append(details);
  }
  el("output").textContent = output;
  el("output").scrollTop = el("output").scrollHeight;
  for (const [step, mark] of events) {
    mark.classList.toggle("future", step > i);
    mark.classList.toggle("selected", step === i);
    if (step === i)
      mark.parentElement?.scrollTo({ left: mark.offsetLeft - el("events").clientWidth / 2 });
  }
}

function markers() {
  events = new Map();
  const visits = new Map<number, number[]>();
  const strip = el("events");
  strip.replaceChildren();
  for (const [i, { stop, row }] of run.frames.entries()) {
    if (stop.file === "Main.pr" && run.frames[i - 1]?.stop.line !== stop.line) {
      const hits = visits.get(stop.line) ?? [];
      hits.push(i);
      visits.set(stop.line, hits);
    }
    const change = stop.change;
    if (row?.op === "Console.newline" || (!row && !stop.effect && !change)) continue;
    const mark = document.createElement("button");
    const value = row
      ? `${row.op.replace(/^Console\./, "")} ${JSON.stringify(row.preview)}`
      : change
        ? `${change[0]}  ${change[1]} → ${change[2]}`
        : stop.effect;
    mark.append(
      createElement(row ? (isOutput(row) ? Terminal : ArrowRight) : change ? ListTree : Zap),
      span(value),
    );
    mark.title = `${stop.file}:${stop.line} · ${value}`;
    const read = row ? run.reads.findIndex((r) => r.frame === i) : -1;
    if (read >= 0) {
      mark.replaceChildren(
        createElement(GitBranch),
        span(`${inputName(read)} = ${run.inputs[read]}`),
      );
      mark.title = "Jump to this input and change its value";
    }
    mark.onclick = () => {
      jump(i);
      if (read >= 0) answer.select();
    };
    strip.append(mark);
    events.set(i, mark);
  }
  for (const [i, line] of lines.entries()) {
    const hits = visits.get(i + 1);
    line.classList.toggle("visited", !!hits);
    line.onclick = hits
      ? () => {
          const now = cursor.valueAsNumber;
          const sameLine = run.frames[now].stop.line === i + 1;
          const next = hits.find((j) => j > now);
          const previous = hits.filter((j) => j <= now).at(-1);
          jump(sameLine ? (next ?? hits[0]) : (previous ?? hits[0]));
        }
      : null;
  }
}

function inputName(i: number) {
  const read = run.reads[i];
  // A simple let gives a friendlier caption. The runtime supplies the input
  // type and site even when a read is nested or repeated.
  const line = read.file === "Main.pr" ? lines[read.line - 1]?.textContent : "";
  const name = line?.match(/^\s*let\s+(\w+)\s*=\s*read_(?:line|int)\(\)\s*$/)?.[1];
  return name ?? (read.integer ? "Number" : "Text");
}

function selectRead(i: number) {
  reads.selectedIndex = i;
  const read = run.reads[i];
  el("input-name").textContent = inputName(i);
  el("input-name").title = `${read.file}:${read.line}`;
  answer.value = String(run.inputs[i] ?? "");
  answer.inputMode = read.integer ? "numeric" : "text";
  answer.placeholder = read.integer ? "Number" : "Text";
  answer.required = read.integer;
  updateAction();
}

function alternate() {
  const i = reads.selectedIndex;
  const current = run.inputs[i];
  const suggested = example().alternates?.[i];
  if (
    program === example().source &&
    current !== undefined &&
    answer.value === String(current) &&
    current !== suggested
  )
    return suggested;
}

function updateAction() {
  answer.setCustomValidity("");
  const current = run.inputs[reads.selectedIndex];
  const pending = current === undefined;
  const suggested = alternate();
  button("fork").replaceChildren(
    createElement(pending ? Play : GitBranch),
    pending ? "Continue" : suggested !== undefined ? `Branch with ${suggested}` : "Create branch",
  );
  button("fork").disabled = !pending && suggested === undefined && answer.value === String(current);
}

function show(id: number, frame?: number) {
  active = id;
  run = branches[id].recording;
  cursor.max = String(run.frames.length - 1);
  inputForm.hidden = !run.reads.length;
  reads.hidden = run.reads.length < 2;
  reads.replaceChildren(
    ...run.reads.map((read, i) => new Option(`${i + 1}. ${inputName(i)} · line ${read.line}`)),
  );
  if (run.reads.length)
    selectRead(branches.length === 1 && run.state === "done" ? 0 : run.reads.length - 1);
  el("history").hidden = branches.length < 2;
  historyGraph?.disconnect();
  historyGraph = branches.length > 1 ? graph(el("runs"), branches, id, show) : undefined;
  markers();
  workspace.hidden = false;
  // Open at the last visible write with its arguments still in scope.
  const focus = [...events.keys()].reverse().find((i) => {
    const row = run.frames[i].row;
    return row && isOutput(row);
  });
  jump(frame ?? (run.state === "done" && focus !== undefined ? focus : run.frames.length - 1));
}

async function record(text: string, inputs: Input[], read?: number) {
  playback(false);
  const error = el("error");
  error.textContent = "";
  select.disabled = button("edit").disabled = button("record").disabled = true;
  workspace.inert = inputForm.inert = true;
  status.hidden = false;
  status.textContent = "Recording in WebAssembly…";
  if (editor.open) button("record").textContent = "Recording…";
  try {
    const compiler = await worker;
    const answer = await compiler.inspect("debug", JSON.stringify([text, inputs]));
    if (answer.code) throw new Error(answer.stderr || answer.stdout);
    const recording = timeline(JSON.parse(answer.stdout), inputs);
    if (read !== undefined) {
      if (read === run.inputs.length) branches[active].recording = recording;
      else {
        const fork = run.reads[read].frame;
        const parent = owner(branches, active, fork - 1);
        branches.push({ recording, parent, fork });
        active = branches.length - 1;
      }
    } else {
      const tokens = await compiler.inspect("tokens", text);
      if (tokens.code) throw new Error(tokens.stderr);
      lines = paint(code, text, JSON.parse(tokens.stdout) as Token[]);
      program = text;
      branches = [{ recording, parent: 0, fork: 0 }];
      active = 0;
    }
    status.hidden = true;
    editor.close();
    show(active);
  } catch (e) {
    status.hidden = editor.open;
    (editor.open ? error : status).textContent = e instanceof Error ? e.message : String(e);
  } finally {
    button("record").textContent = "Record";
    workspace.inert = inputForm.inert = false;
    select.disabled = button("edit").disabled = button("record").disabled = false;
  }
}

reads.onchange = () => {
  const i = reads.selectedIndex;
  selectRead(i);
  jump(run.reads[i].frame);
  answer.select();
};
answer.oninput = updateAction;
answer.onfocus = () => playback(false);
inputForm.onsubmit = (e) => {
  e.preventDefault();
  const i = reads.selectedIndex;
  let value: Input = String(alternate() ?? answer.value);
  if (run.reads[i].integer) {
    if (!/^[+-]?\d+$/.test(value) || !Number.isSafeInteger(Number(value))) {
      answer.setCustomValidity(
        "Enter a whole number between −9007199254740991 and 9007199254740991.",
      );
      answer.reportValidity();
      return;
    }
    value = Number(value);
  }
  if (run.inputs[i] === value) {
    answer.setCustomValidity("Change this value to create a branch.");
    answer.reportValidity();
    return;
  }
  // Only the prefix is known to be valid. The new path may ask different questions.
  void record(program, [...run.inputs.slice(0, i), value], i);
};
button("clear").onclick = () => {
  branches = branches.slice(0, 1);
  show(0);
};
button("edit").onclick = () => {
  playback(false);
  source.value = program || example().source;
  el("error").textContent = "";
  editor.showModal();
};
button("cancel").onclick = () => editor.close();
button("reset").onclick = () => {
  source.value = example().source;
};
el("form").onsubmit = (e) => {
  e.preventDefault();
  const inputs = source.value === example().source ? example().inputs : [];
  void record(source.value, inputs);
};
button("first").onclick = () => jump(0);
button("back").onclick = () => jump(cursor.valueAsNumber - 1);
button("next").onclick = () => jump(cursor.valueAsNumber + 1);
button("last").onclick = () => jump(run.frames.length - 1);
button("play").onclick = () => {
  if (cursor.value === cursor.max) jump(0);
  playback(!playing);
};
cursor.oninput = () => jump(cursor.valueAsNumber);
window.addEventListener("keydown", (e) => {
  if (
    editor.open ||
    workspace.hidden ||
    workspace.inert ||
    e.altKey ||
    e.ctrlKey ||
    e.metaKey ||
    inputForm.contains(document.activeElement) ||
    e.target === select
  )
    return;
  if (e.key === " " && e.target instanceof HTMLButtonElement) return;
  const keys: Record<string, string> = {
    ArrowLeft: "back",
    ArrowRight: "next",
    Home: "first",
    End: "last",
    " ": "play",
  };
  const action = keys[e.key];
  if (action) {
    e.preventDefault();
    button(action).click();
  }
});
for (const item of examples) select.add(new Option(item.title));
function loadExample() {
  workspace.hidden = true;
  inputForm.hidden = true;
  void record(example().source, example().inputs);
}
select.onchange = () => {
  select.blur();
  loadExample();
};
loadExample();
