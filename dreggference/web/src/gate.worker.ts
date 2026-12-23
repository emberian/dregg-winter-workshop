// SPDX-License-Identifier: AGPL-3.0-or-later
// One instance of the gate's module (`action-gate-wasm`). Every request runs on the bytes it was sent; `ms` is the time inside that call.
import type { CheckName, Reply } from "./gate-checks";
import gateModule from "./wasm/action-gate.wasm?url";

type Exports = { memory: WebAssembly.Memory; reserve(n: number): number; out_ptr(): number; out_len(): number } & Record<CheckName, () => number>;

const compiled = fetch(gateModule).then(r => { if (!r.ok) throw new Error("The gate's module did not load."); return r.arrayBuffer(); }).then(b => WebAssembly.compile(b));
let model: Uint8Array | undefined, live: Promise<Exports> | undefined;

function call(x: Exports, name: CheckName, parts: Uint8Array[]): Reply {
  let to = x.reserve(parts.reduce((n, p) => n + p.length, 0)) >>> 0;
  for (const p of parts) { new Uint8Array(x.memory.buffer, to, p.length).set(p); to += p.length; }
  const started = performance.now(), ok = x[name]() === 1, ms = performance.now() - started;
  const out = new Uint8Array(x.memory.buffer, x.out_ptr() >>> 0, x.out_len()).slice();
  if (ok && name === "prove_window") return { ok, ms, lines: {}, made: out };
  const lines = Object.fromEntries(new TextDecoder().decode(out).split("\n").filter(Boolean).map(l => { const i = l.indexOf("="); return [l.slice(0, i), l.slice(i + 1)]; }));
  return { ok, ms, lines };
}
const instance = () => live ??= compiled.then(async m => {
  const x = (await WebAssembly.instantiate(m, {})).exports as unknown as Exports;
  if (model) call(x, "load_model", [model]);
  return x;
});

let queue: Promise<unknown> = Promise.resolve();
self.onmessage = ({ data }: MessageEvent<{ id: number; name: CheckName; parts: Uint8Array[] }>) => {
  queue = queue.then(async () => {
    let reply: Reply;
    try {
      reply = call(await instance(), data.name, data.parts);
      if (data.name === "load_model" && reply.ok) model = data.parts[0];
    } catch (error) {
      // A trap leaves the instance unusable: the next check starts a fresh one.
      if (error instanceof WebAssembly.RuntimeError) live = undefined;
      reply = { ok: false, ms: 0, lines: {}, failed: error instanceof Error ? error.message : String(error) };
    }
    self.postMessage({ id: data.id, reply });
  });
};
