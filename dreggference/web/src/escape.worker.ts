// SPDX-License-Identifier: AGPL-3.0-or-later
// Lazy worker for `escape.wasm` (`escape-wasm`): handles public ZODA replay, VaultV3 parsing,
// PDA/ATA derivation, cost estimation, and < 1,232-byte legacy Solana transaction planning.
import { type Answer, Desk } from "../wallet-ext/src/module";
import { type Compiled, alone } from "../webgpu-prover/run";

export type ToEscapeWorker = { id: number; module: Compiled; request: Record<string, unknown>; blob?: Uint8Array | undefined };
export type FromEscapeWorker = { id: number; answer: Answer<unknown> } | { id: number; error: string };

let desk: Promise<Desk> | undefined;

self.onmessage = async ({ data }: MessageEvent<ToEscapeWorker>) => {
  const { id, module, request, blob } = data;
  const tell = (m: FromEscapeWorker) => self.postMessage(m);
  try {
    const d = await (desk ??= alone(module).then(x => Desk.of(x)));
    tell({ id, answer: d.call(request, blob ?? new Uint8Array()) });
  } catch (e) {
    tell({ id, error: e instanceof WebAssembly.RuntimeError ? "The escape module stopped." : e instanceof Error ? e.message : String(e) });
  }
};
