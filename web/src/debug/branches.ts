import type { Recording } from "./timeline.js";

export interface Branch {
  recording: Recording;
  parent: number;
  fork: number;
}

const colors = ["#2f6f4f", "#356aba", "#934f9b", "#a16219", "#25858a"];
const ns = "http://www.w3.org/2000/svg";

function shape(tag: string, attrs: Record<string, string | number>) {
  const element = document.createElementNS(ns, tag);
  for (const [key, value] of Object.entries(attrs)) element.setAttribute(key, String(value));
  return element;
}

// Each lane starts at the first changed read. An edit to an earlier answer
// forks from the ancestor that owns that part of the timeline.
export function owner(branches: Branch[], id: number, frame: number) {
  while (id && frame < branches[id].fork) id = branches[id].parent;
  return id;
}

export function graph(
  container: HTMLElement,
  branches: Branch[],
  active: number,
  pick: (id: number, frame?: number) => void,
) {
  const chart = document.createElementNS(ns, "svg");
  const height = 34;
  const max = Math.max(...branches.map((b) => b.recording.frames.length - 1), 1);
  const y = (row: number) => height * (row + 0.5);
  chart.setAttribute("aria-hidden", "true");
  chart.style.height = `${height * branches.length}px`;
  container.replaceChildren(chart);
  for (const [id, { recording: r }] of branches.entries()) {
    const color = colors[id % colors.length];
    const row = document.createElement("button");
    row.ariaPressed = String(id === active);
    row.style.setProperty("--lane", color);
    row.style.height = `${height}px`;
    const name = document.createElement("b");
    name.textContent = id ? `Branch ${id}` : "Original";
    const inputs = document.createElement("span");
    inputs.textContent = r.inputs.map((v) => (typeof v === "string" ? `“${v}”` : v)).join(", ");
    const output = document.createElement("span");
    output.textContent =
      r.output.trimEnd().replaceAll("\n", "  ·  ") ||
      (r.state === "done" ? "No output" : "Waiting for input");
    row.append(name, inputs, output);
    row.title = `${name.textContent} · ${inputs.textContent} → ${output.textContent}`;
    row.onclick = () => pick(id);
    container.append(row);
  }

  // One SVG unit per CSS pixel keeps markers round and bends the same size.
  let width = chart.getBoundingClientRect().width;
  const x = (frame: number) => 10 + ((width - 20) * frame) / max;
  function draw() {
    chart.replaceChildren();
    for (const [id, { recording: r, parent, fork }] of branches.entries()) {
      const color = colors[id % colors.length];
      const start = x(fork),
        end = x(r.frames.length - 1);
      const bend = Math.min(26, (end - start) / 2);
      const path = id
        ? `M ${start} ${y(parent)} C ${start + bend} ${y(parent)}, ${start} ${y(id)}, ${start + bend} ${y(id)} H ${end}`
        : `M 10 ${y(id)} H ${end}`;
      chart.append(
        shape("path", { d: path, fill: "none", stroke: color, "stroke-width": 2.5 }),
        shape("circle", { cx: start, cy: y(parent), r: 4, fill: color }),
        shape("circle", { cx: end, cy: y(id), r: 4, fill: color }),
      );
    }
    chart.append(playhead, point);
  }
  const playhead = shape("line", {
    y1: 0,
    y2: height * branches.length,
    stroke: "currentColor",
    "stroke-dasharray": "3 3",
  });
  const point = shape("circle", { r: 6, stroke: "white", "stroke-width": 2 });
  chart.onclick = (e) => {
    const rect = chart.getBoundingClientRect();
    const id = Math.floor((e.clientY - rect.top) / height);
    const frame = Math.round(((e.clientX - rect.left - 10) * max) / (rect.width - 20));
    pick(id, frame);
  };
  const current = container.querySelector<HTMLElement>('[aria-pressed="true"]');
  if (current) container.scrollTop = current.offsetTop - height;
  let position = 0;
  function seek(frame: number) {
    position = frame;
    const lane = owner(branches, active, frame);
    for (const attr of ["x1", "x2"]) playhead.setAttribute(attr, String(x(frame)));
    point.setAttribute("cx", String(x(frame)));
    point.setAttribute("cy", String(y(lane)));
    point.setAttribute("fill", colors[lane % colors.length]);
  }
  draw();
  const observer = new ResizeObserver(([entry]) => {
    width = entry.contentRect.width;
    draw();
    seek(position);
  });
  observer.observe(chart);
  return { seek, disconnect: () => observer.disconnect() };
}
