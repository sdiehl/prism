export type Input = number | string;
export interface Stop {
  step: number;
  line: number;
  column: number;
  file: string;
  locals: string[];
  calls: string[];
  handlers: string[];
  effect: string;
  change: [string, string, string] | null;
}
interface Observation {
  line: number;
  file: string;
  step: number;
  op: string;
  preview: string;
}
interface Report {
  format: string;
  state: string;
  boundary: { line: number; file: string } | null;
  stops: Stop[];
  rows: Observation[];
}

export function isOutput(row: Observation) {
  return ["Console.print", "Console.newline", "Console.eprint"].includes(row.op);
}

// A stop describes the machine entering a step. The observation at the same
// step becomes visible only after it executes. Keep both cursor positions.
export function timeline(report: Report, inputs: Input[]) {
  if (report.format !== "prism-step-ruler-v1") throw new Error("Unsupported timeline format");
  if (!report.stops.length) throw new Error("No source stops. Define a main function to debug.");
  const frames: { stop: Stop; row?: Observation; output: string }[] = [];
  let output = "";
  let index = 0;
  for (const [i, stop] of report.stops.entries()) {
    frames.push({ stop, output });
    const next = report.stops[i + 1]?.step ?? Infinity;
    while (index < report.rows.length && report.rows[index].step < next) {
      const row = report.rows[index++];
      if (isOutput(row)) output += row.preview;
      frames.push({ stop, row, output });
    }
  }
  const reads = frames.flatMap(({ row }, frame) =>
    row && (row.op === "Console.read_int" || row.op === "Console.read_line")
      ? [{ frame, line: row.line, file: row.file, integer: row.op === "Console.read_int" }]
      : [],
  );
  if (report.boundary && (report.state === "integer" || report.state === "line")) {
    reads.push({
      ...report.boundary,
      frame: frames.length - 1,
      integer: report.state === "integer",
    });
  }
  return { frames, output, inputs, state: report.state, reads };
}
export type Recording = ReturnType<typeof timeline>;
