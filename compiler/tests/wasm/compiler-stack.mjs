// Run with node --stack-size=160 tests/wasm/compiler-stack.mjs SITE/pkg
import { readFileSync } from "node:fs";
import { resolve } from "node:path";
import { pathToFileURL } from "node:url";

const root = resolve(process.argv[2]);
const { createEngine } = await import(pathToFileURL(resolve(root, "engine.mjs")));
const read = file => readFileSync(resolve(root, file));
const { prelude, files } = JSON.parse(read("library.json"));
const source = "fn down(n : Int) : Int = if n == 0 then 0 else down(n - 1)\nfn main() = println(down(1000))";
const submit = createEngine(await WebAssembly.compile(read("browser.wasm")),
  await WebAssembly.compile(read("prism_runtime.wasm")), {prelude, files});
const result = await submit(source);
if (result.phase !== "execute" || result.code || result.stdout !== "0\n")
  throw new Error(JSON.stringify(result));

// These editor operations use the same compiler ABI as Run. Check the
// returned payload as well as the status to catch mismatched worker assets.
const inspect = async (op, text = source, modules = {}) => {
  const reply = await submit(text, modules, false, op);
  if (reply.code) throw new Error(op + ": " + reply.stderr);
  return reply.stdout;
};
const tokens = JSON.parse(await inspect("tokens", "-- 漢😀\nfn main()=42"));
if (!tokens.some(([a, b, c]) => a === 11 && b === 13 && c === "kw"))
  throw new Error("expected UTF-8 token span");
if ((await inspect("format", "fn main()=42")).trim() !== "fn main() = 42")
  throw new Error("formatter did not format the submitted source");
const imported = "import Leaf (get)\nfn main() = get()";
const modules = {Leaf: "pub fn get() = 17"};
if (!(await inspect("types", imported, modules)).includes("main : () -> Int"))
  throw new Error("missing package signature");
if (JSON.parse(await inspect("check", imported, modules)).length)
  throw new Error("unexpected package diagnostic");
if (!(await inspect("hir")).includes("down : (Int) -> Int"))
  throw new Error("missing checked function type");
if (!JSON.parse(await inspect("core")).functions.some(f => f.tokens[0] === "down"))
  throw new Error("missing Core function");
