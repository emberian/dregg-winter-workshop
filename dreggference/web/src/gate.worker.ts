// SPDX-License-Identifier: AGPL-3.0-or-later
// One instance of the action gate verifiers. Every request runs the WebAssembly check on the bytes
// it was sent; `ms` is the time inside that call.
import type { CheckName, Reply } from "./gate-checks";

type Exports = { memory: WebAssembly.Memory; reserve(n: number): number; out_ptr(): number; out_len(): number }
  & Record<CheckName, () => number>;

const read = async (path: string) => {
  const r = await fetch(path, { credentials: "omit", mode: "same-origin" });
  if (!r.ok) throw Error("Missing " + path);
  return r.arrayBuffer();
};
const compiled = read("/dregg_action_gate.wasm").then(b => WebAssembly.compile(b));
let model: Uint8Array | undefined;
let live: Promise<Exports> | undefined;

function call(x: Exports, name: CheckName, parts: Uint8Array[]) {
  const at = x.reserve(parts.reduce((n, p) => n + p.length, 0)) >>> 0;
  let to = at;
  for (const p of parts) { new Uint8Array(x.memory.buffer, to, p.length).set(p); to += p.length; }
  const started = performance.now();
  const ok = x[name]() === 1;
  const ms = performance.now() - started;
  const text = new TextDecoder().decode(new Uint8Array(x.memory.buffer, x.out_ptr() >>> 0, x.out_len()));
  const lines = Object.fromEntries(text.split("\n").filter(Boolean).map(l => {
    const i = l.indexOf("=");
    return [l.slice(0, i), l.slice(i + 1)];
  }));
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
      const x = await instance();
      reply = call(x, data.name, data.parts);
      if (data.name === "load_model" && reply.ok) model = data.parts[0];
    } catch (error) {
      // A trap leaves the instance unusable: the next check starts a fresh one.
      if (error instanceof WebAssembly.RuntimeError) live = undefined;
      reply = { ok: false, ms: 0, lines: {}, failed: error instanceof Error ? error.message : String(error) };
    }
    self.postMessage({ id: data.id, reply });
  });
};
