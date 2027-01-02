export type Operation = "debug" | "tokens" | "format" | "types" | "check" | "core" | "hir";

export type Answer = { code: number; stdout: string; stderr: string };

// Prism locations count UTF-8 bytes. The DOM and textarea count UTF-16 units.
export function offsets(text: string): number[] {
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

export async function bookRunner() {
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
