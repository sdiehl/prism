// The book serves native ES modules. Keep the playground's worker and timeout
// policy identical without requiring a separate bundler for mdBook.
import { copyFileSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { stripTypeScriptTypes } from "node:module";

const web = new URL("../../web/", import.meta.url);
const pkg = new URL("../src/pkg/", import.meta.url);
mkdirSync(pkg, { recursive: true });
for (const file of ["prism.js", "prism_bg.wasm"]) {
  copyFileSync(new URL(`pkg/${file}`, web), new URL(file, pkg));
}
for (const name of ["runner", "warm", "worker"]) {
  const source = readFileSync(new URL(`src/${name}.ts`, web), "utf8");
  writeFileSync(new URL(`${name}.js`, pkg), stripTypeScriptTypes(source));
}
