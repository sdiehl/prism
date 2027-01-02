import { offsets } from "../compiler.js";

export type Token = [number, number, string];

export function paint(code: HTMLElement, source: string, spans: Token[]) {
  const positions = offsets(source);
  const lines = [document.createElement("div")];
  function add(text: string, kind?: string) {
    for (const [i, part] of text.split("\n").entries()) {
      if (i) lines.push(document.createElement("div"));
      if (!part) continue;
      const token = document.createElement("span");
      token.textContent = part;
      if (kind) token.className = `tk-${kind}`;
      lines[lines.length - 1].append(token);
    }
  }
  let at = 0;
  for (const [start, end, kind] of spans.sort(([a], [b]) => a - b)) {
    if (positions[start] < at) continue;
    add(source.slice(at, positions[start]));
    add(source.slice(positions[start], positions[end]), kind);
    at = positions[end];
  }
  add(source.slice(at));
  code.replaceChildren(...lines);
  return lines;
}
