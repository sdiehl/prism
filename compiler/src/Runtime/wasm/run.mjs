// Run a compiled program under Node: run.mjs PROGRAM [ARGUMENT...]
import { readFileSync, readSync, writeSync } from "node:fs";
import { run } from "./host.mjs";

function write(fd, bytes) {
  for (let at = 0; at < bytes.length; ) at += writeSync(fd, bytes, at);
}

function read(bytes) {
  try {
    return readSync(0, bytes);
  } catch (e) {
    if (e.code === "EOF") return 0;
    throw e;
  }
}

const [program, ...args] = process.argv.slice(2);
const runtime = readFileSync(new URL("prism_runtime.wasm", import.meta.url));
process.exitCode = await run(readFileSync(program), runtime, { args, env: process.env, write, read });
