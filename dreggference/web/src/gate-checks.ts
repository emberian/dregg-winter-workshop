// SPDX-License-Identifier: AGPL-3.0-or-later
// The page's side of `gate.worker.ts`.
export type CheckName = "load_model" | "check_receipt" | "prove_window" | "check_window";
/** `lines.refused` is the verifier's reason. `failed` means the check did not run to a verdict. `made` is a receipt. */
export type Reply = { ok: boolean; ms: number; lines: Record<string, string>; failed?: string; made?: Uint8Array };

export function gateChecks() {
  const worker = new Worker(new URL("./gate.worker.ts", import.meta.url), { type: "module", name: "action-gate" });
  const waiting = new Map<number, (r: Reply) => void>();
  let next = 0, failure: string | undefined;
  const fail = (message: string) => {
    failure = message;
    for (const done of waiting.values()) done({ ok: false, ms: 0, lines: {}, failed: message });
    waiting.clear();
  };
  worker.onmessage = ({ data }: MessageEvent<{ id: number; reply: Reply }>) => {
    waiting.get(data.id)?.(data.reply);
    waiting.delete(data.id);
  };
  worker.onerror = worker.onmessageerror = () => fail("The verifier could not start.");
  return {
    run: (name: CheckName, ...parts: Uint8Array[]) => new Promise<Reply>(done => {
      if (failure) return done({ ok: false, ms: 0, lines: {}, failed: failure });
      waiting.set(++next, done);
      worker.postMessage({ id: next, name, parts });
    }),
    stop() { worker.terminate(); fail("Closed."); },
  };
}
export async function artifact(name: string): Promise<Uint8Array> {
  const r = await fetch("gate/" + name, { credentials: "omit", mode: "same-origin" });
  if (!r.ok) throw Error("Missing " + name + ".");
  return new Uint8Array(await r.arrayBuffer());
}
