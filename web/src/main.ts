import { createElement, Github, Play } from "lucide";
import { exampleMeta, examples } from "./examples.js";
import "./styles.css";

interface Diag {
  s: number;
  e: number;
  line: number;
  col: number;
  endLine: number;
  endCol: number;
  kind: string;
  msg: string;
}
interface Tok {
  s: number;
  e: number;
  c: string;
}

const el = <T extends HTMLElement>(id: string): T => document.getElementById(id) as T;
const src = el<HTMLTextAreaElement>("src");
const out = el<HTMLPreElement>("out");
const sel = el<HTMLSelectElement>("examples");
const hl = el<HTMLPreElement>("hl");
const gutter = el<HTMLDivElement>("gutter");
const sigs = el<HTMLPreElement>("sigs");
const sigLabel = el<HTMLDivElement>("siglabel");
const tip = el<HTMLDivElement>("tip");
const mainEl = document.querySelector("main") as HTMLElement;
const runBtn = el<HTMLButtonElement>("run");
const fmtBtn = el<HTMLButtonElement>("fmt");
const dumpBtn = el<HTMLButtonElement>("dump");
const showirBtn = el<HTMLButtonElement>("showir");
const irHir = el<HTMLPreElement>("ir-hir");
const irCore = el<HTMLPreElement>("ir-core");

runBtn.prepend(createElement(Play));
// Icons come from lucide (sized 18px in CSS) rather than inline SVG markup, so
// they never flash at the unsized default size before stylesheet load.
el<HTMLAnchorElement>("gh").append(createElement(Github));

// ariadne diagnostics carry ANSI color; a browser <pre> renders the raw escapes
// as noise, so drop them before display.
const ANSI = new RegExp(`${String.fromCharCode(27)}\\[[0-9;]*m`, "g");
const strip = (s: string): string => s.replace(ANSI, "");
const esc = (s: string): string =>
  s.replace(/[&<>]/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;" })[c] ?? c);

function show(text: string): void {
  const t = strip(text);
  out.textContent = t;
  out.className = `out${t.startsWith("error") ? " err" : ""}`;
}

let ready = false;
let diags: Diag[] = [];

// Repaint the highlight layer: cut the source at every token and error boundary,
// then emit each slice with its token color and an error squiggle if it falls
// inside a diagnostic range. A trailing newline keeps the last line's height in
// step with the textarea.
function paint(): void {
  const text = src.value;
  const toks = colors;
  const marks = diags.filter((d) => d.e > d.s);
  const cuts = [
    ...new Set([
      0,
      text.length,
      ...toks.flatMap((t) => [t.s, t.e]),
      ...marks.flatMap((d) => [d.s, d.e]),
    ]),
  ]
    .filter((p) => p >= 0 && p <= text.length)
    .sort((a, b) => a - b);
  let html = "";
  for (let i = 0; i < cuts.length - 1; i++) {
    const a = cuts[i];
    const b = cuts[i + 1];
    if (b <= a) continue;
    const tk = toks.find((t) => t.s <= a && t.e >= b);
    // An error span wins over a warning span when both cover this slice.
    const mk =
      marks.find((d) => d.s <= a && d.e >= b && !isWarn(d)) ??
      marks.find((d) => d.s <= a && d.e >= b);
    const sq = mk ? (isWarn(mk) ? "warn-squig" : "squig") : "";
    const cls = [tk && tk.c !== "id" ? `tk-${tk.c}` : "", sq].filter(Boolean).join(" ");
    const seg = esc(text.slice(a, b));
    html += cls ? `<span class="${cls}">${seg}</span>` : seg;
  }
  hl.innerHTML = `${html}\n`;
  paintGutter(text);
  sync();
}

// The checker reports warnings under the "Warning" kind; everything else is a
// hard "*Error". Severity drives colour: red for errors, amber for warnings.
const isWarn = (d: Diag): boolean => d.kind === "Warning";

// Diagnostic messages keyed by 1-based source line, shared by the gutter (native
// title) and the hover tooltip over the code itself, plus the per-line severity
// that colours the gutter (an error on a line outranks a warning).
let errLines = new Map<number, string>();
let lineSev = new Map<number, "err" | "warn">();
function buildErrLines(): void {
  errLines = new Map();
  lineSev = new Map();
  for (const d of diags) {
    const sev = isWarn(d) ? "warn" : "err";
    for (let l = d.line; l <= d.endLine; l++) {
      const m = `${d.kind}: ${d.msg}`;
      errLines.set(l, errLines.has(l) ? `${errLines.get(l)} | ${m}` : m);
      if (lineSev.get(l) !== "err") lineSev.set(l, sev);
    }
  }
}

function paintGutter(text: string): void {
  const total = text.split("\n").length;
  let h = "";
  for (let i = 1; i <= total; i++) {
    const m = errLines.get(i);
    const sev = lineSev.get(i);
    const title = m ? ` title="${esc(m).replace(/"/g, "&quot;")}"` : "";
    h += `<div class="ln${sev ? ` ${sev}` : ""}"${title}>${i}</div>`;
  }
  gutter.innerHTML = h;
}

function sync(): void {
  hl.scrollTop = src.scrollTop;
  hl.scrollLeft = src.scrollLeft;
  gutter.style.transform = `translateY(${-src.scrollTop}px)`;
}

type Panel = "sigs" | "showir" | null;
type Operation = "tokens" | "format" | "types" | "check" | "core" | "hir";
type Answer = { code: number; stdout: string; stderr: string };
interface Finding {
  code: string;
  message: string;
  severity?: string;
  primary?: { file: string; start: number; end: number; line: number; column: number };
}
let panel: Panel = null;
let colors: Tok[] = [];
let version = 0;
let view = 0;

// Prism locations count UTF-8 bytes. The DOM and textarea count UTF-16 units.
function offsets(text: string): number[] {
  const result = [0];
  let at = 0;
  for (const ch of text) {
    const cp = ch.codePointAt(0) ?? 0;
    const n = cp < 128 ? 1 : cp < 2048 ? 2 : cp < 65536 ? 3 : 4;
    for (let i = 1; i < n; i++) result.push(at);
    at += ch.length;
    result.push(at);
  }
  return result;
}

function diagnostics(reply: Answer, text: string, pos: number[]): Diag[] {
  const raw = reply.stderr || reply.stdout;
  if (!raw.trim()) return [];
  let findings: Finding[];
  try {
    findings = JSON.parse(raw);
  } catch {
    findings = [{ code: "error", message: raw }];
  }
  return findings.map((d) => {
    const site = d.primary;
    const local = site?.file === "Main.pr";
    const s = local ? (pos[site.start] ?? 0) : 0;
    const e = local ? (pos[site.end] ?? s) : s;
    const line = local ? site.line : 1;
    return {
      s,
      e,
      line,
      col: site?.column ?? 1,
      endLine: line + text.slice(s, e).split("\n").length - 1,
      endCol: 0,
      kind: d.severity === "warning" || d.code?.startsWith("W") ? "Warning" : "Error",
      msg: [local ? "" : site?.file, d.code, d.message].filter(Boolean).join(" "),
    };
  });
}

async function refreshPanel() {
  const id = ++view;
  if (!ready || !panel) return;
  const source = src.value;
  const panels: [Operation, HTMLPreElement][] =
    panel === "sigs"
      ? [["types", sigs]]
      : [
          ["hir", irHir],
          ["core", irCore],
        ];
  for (const [, pane] of panels) pane.textContent = "Checking…";
  for (const [op, pane] of panels) {
    try {
      const modules = await packageSources();
      const worker = await inspector;
      if (id !== view) return;
      const reply = await worker.inspect(op, source, modules);
      if (id !== view) return;
      let text = strip(reply.stderr || reply.stdout);
      if (op === "core" && !reply.code) {
        const core = JSON.parse(text);
        text = core.functions.map((f: { tokens: unknown[] }) => f.tokens.join(" ")).join("\n\n");
      }
      pane.textContent = text || "(no declarations)";
      pane.className = reply.code ? "out err" : "out";
    } catch (error) {
      if (id === view) pane.textContent = String(error);
    }
  }
}

function setPanel(next: Panel): void {
  if (!ready) return;
  panel = next;
  sigLabel.textContent = next === "sigs" ? "Type signatures" : "";
  mainEl.classList.toggle("show-sigs", next === "sigs");
  mainEl.classList.toggle("show-ir", next === "showir");
  dumpBtn.classList.toggle("active", next === "sigs");
  showirBtn.classList.toggle("active", next === "showir");
  void refreshPanel();
}

let timer = 0;
function recheck(): void {
  const id = ++version;
  const text = src.value;
  colors = [];
  diags = [];
  buildErrLines();
  paint();
  window.clearTimeout(timer);
  view++;
  if (!ready) return;
  const pos = offsets(text);
  void lexer
    .then(async (worker) => {
      if (version !== id) return;
      const result = await worker.inspect("tokens", text);
      if (version !== id || result.code) return;
      const spans: [number, number, string][] = JSON.parse(result.stdout);
      colors = spans.map(([a, b, c]) => ({ s: pos[a], e: pos[b], c }));
      paint();
    })
    .catch((error) => {
      if (id === version) show(String(error));
    });
  timer = window.setTimeout(async () => {
    void refreshPanel();
    try {
      const modules = await packageSources();
      const worker = await checker;
      if (version !== id) return;
      const reply = await worker.inspect("check", text, modules);
      if (version !== id) return;
      diags = diagnostics(reply, text, pos);
      buildErrLines();
      paint();
    } catch (error) {
      if (id === version) show(String(error));
    }
  }, 250);
}
function onEdit(): void {
  cancelRun();
  recheck();
}

async function bookRunner() {
  const url = new URL("../pkg/runner.mjs", document.baseURI);
  const { createRunner, compatibilityMessage } = await import(/* @vite-ignore */ url.href);
  const message = compatibilityMessage?.();
  if (message) throw new Error(message);
  return createRunner(90000) as {
    run(
      source: string,
      modules?: Record<string, string>,
    ): Promise<{
      code: number;
      stdout: string;
      stderr: string;
    }>;
    inspect(op: Operation, source: string, modules?: Record<string, string>): Promise<Answer>;
    precompile(source: string): Promise<{ code: number }>;
    cancelPrecompile(): void;
    stop(): void;
  };
}

// Each channel supersedes only its own stale request. A keystroke cannot
// interrupt a format or evict the execution worker's prepared module.
const execution = bookRunner();
const lexer = bookRunner();
const checker = bookRunner();
const inspector = bookRunner();
const formatter = bookRunner();
let packageName = new URLSearchParams(location.hash.slice(1)).get("package");
async function packageSources(): Promise<Record<string, string>> {
  if (!packageName) return {};
  if (!/^[\w-]+$/.test(packageName)) throw new Error("Invalid package name");
  const response = await fetch(`../pkg/modules/${packageName}.json`);
  if (!response.ok) throw new Error(`Missing package ${packageName}`);
  return response.json();
}

const stopBtn = document.createElement("button");
stopBtn.textContent = "Stop";
stopBtn.hidden = true;
stopBtn.onclick = cancelRun;
runBtn.after(stopBtn);
let revision = 0;
function prepareSelection(): void {
  if (!ready || !sel.value || packageName || src.value !== examples[sel.value]) return;
  const source = src.value;
  const id = revision;
  execution
    .then(async (runner) => {
      if (id !== revision) return;
      // Speculation must never execute user code or replace the console.
      const result = await runner.precompile(source);
      if (id === revision && !result.code) runBtn.title = "Compiled and ready to run";
    })
    .catch(() => {
      // Run retries and reports errors through the normal console.
    });
}

function cancelRun(): void {
  if (!ready) return;
  runBtn.title = "";
  if (!runBtn.disabled) {
    revision++;
    execution.then((runner) => runner.cancelPrecompile());
    return;
  }
  revision++;
  stopBtn.hidden = true;
  execution.then((runner) => runner.stop());
  runBtn.disabled = false;
  show("Cancelled");
}
async function runProgram(): Promise<void> {
  if (!ready || runBtn.disabled) return;
  out.textContent = "Running...";
  out.className = "out dim";
  runBtn.disabled = true;
  stopBtn.hidden = false;
  const id = ++revision;
  const source = src.value;
  try {
    const runner = await execution;
    const modules = await packageSources();
    if (id !== revision) return;
    const result = await runner.run(source, modules);
    if (id !== revision) return;
    show(result.stdout + result.stderr || "(no output)");
    if (result.code) out.classList.add("err");
  } catch (error) {
    if (id === revision) show(`error: ${error}`);
  } finally {
    if (id === revision) {
      runBtn.disabled = false;
      stopBtn.hidden = true;
    }
  }
}

const names = exampleMeta.map((example) => example.id);
const groups = new Map<string, HTMLOptGroupElement>();
for (const example of exampleMeta) {
  let group = groups.get(example.category);
  if (!group) {
    group = document.createElement("optgroup");
    group.label = example.category;
    groups.set(example.category, group);
    sel.append(group);
  }
  const opt = document.createElement("option");
  opt.value = example.id;
  opt.textContent = example.title;
  opt.dataset.role = example.role;
  group.append(opt);
}
// A docs "Open in playground" link carries the snippet UTF-8 + base64 in the
// URL fragment (`#code=...`). When present, it overrides the default example.
function sharedSource(): string | null {
  const m = /[#&]code=([^&]+)/.exec(location.hash);
  if (!m) return null;
  try {
    const bin = atob(decodeURIComponent(m[1]));
    const bytes = Uint8Array.from(bin, (c) => c.charCodeAt(0));
    return new TextDecoder().decode(bytes);
  } catch {
    return null;
  }
}

// Placeholder shown when the editor holds custom code (e.g. loaded from a
// `#code=` link or hand-edited) that matches no named example.
const custom = document.createElement("option");
custom.value = "";
custom.textContent = "--";
custom.hidden = true;
sel.prepend(custom);

const start = examples.factorial ? "factorial" : (names[0] ?? "");
const shared = sharedSource();
sel.value = shared != null ? "" : start;
src.value = shared ?? examples[start] ?? "";
sel.onchange = () => {
  if (sel.value === "") return;
  cancelRun();
  packageName = null;
  src.value = examples[sel.value] ?? "";
  if (ready) out.textContent = "";
  recheck();
  prepareSelection();
};

Promise.all([execution, lexer, checker, inspector, formatter])
  .then(() => {
    ready = true;
    if (!out.classList.contains("err")) out.textContent = "Ready.";
    runBtn.disabled = false;
    fmtBtn.disabled = false;
    dumpBtn.disabled = false;
    showirBtn.disabled = false;
    recheck();
    prepareSelection();
  })
  .catch((error) => {
    out.setAttribute("role", "alert");
    show(`error: ${error instanceof Error ? error.message : error}`);
  });

runBtn.onclick = runProgram;
dumpBtn.onclick = () => setPanel(panel === "sigs" ? null : "sigs");
showirBtn.onclick = () => setPanel(panel === "showir" ? null : "showir");
fmtBtn.onclick = async () => {
  const id = version;
  const source = src.value;
  fmtBtn.disabled = true;
  try {
    const reply = await (await formatter).inspect("format", source);
    if (id !== version) return;
    if (reply.code) show(reply.stderr);
    else {
      cancelRun();
      src.value = reply.stdout;
      out.textContent = "";
      recheck();
    }
  } catch (error) {
    if (id === version) show(String(error));
  } finally {
    fmtBtn.disabled = false;
  }
};

src.addEventListener("input", onEdit);
src.addEventListener("scroll", () => {
  sync();
  tip.style.display = "none";
});

// Hover a line that carries a diagnostic to read its message; the line is
// derived from the cursor's y, the top padding, and the scroll offset.
const PAD = 18;
src.addEventListener("mousemove", (e) => {
  const lh = Number.parseFloat(getComputedStyle(src).lineHeight) || 21;
  const line = Math.floor((e.offsetY - PAD + src.scrollTop) / lh) + 1;
  const msg = errLines.get(line);
  if (!msg) {
    tip.style.display = "none";
    return;
  }
  tip.innerHTML = `<b>line ${line}</b> &nbsp;${esc(msg)}`;
  tip.style.display = "block";
  tip.style.left = `${Math.min(e.clientX + 12, window.innerWidth - tip.offsetWidth - 12)}px`;
  tip.style.top = `${e.clientY + 16}px`;
});
src.addEventListener("mouseleave", () => {
  tip.style.display = "none";
});
src.addEventListener("keydown", (e) => {
  if ((e.metaKey || e.ctrlKey) && e.key === "Enter") {
    e.preventDefault();
    runProgram();
  }
});

paint();
