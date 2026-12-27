// SPDX-License-Identifier: AGPL-3.0-or-later
// The studio's module beside the page (`art-wasm`). One worker stays and answers looks. Each proof has a worker of its own, which has the secret and goes when the proof
// is made. It proves on the browser's cores, and on its GPU where there is one that does not fail. The proof is the same bytes and is checked without the GPU.
import { type Answer, Desk } from "../wallet-ext/src/module";
import type { Asked, Proved } from "../wallet-ext/src/pieces";
import { type Compiled, type Used, alone, run, timed } from "../webgpu-prover/run";

import agateslbc from "../../../panzk/crates/panzk-zkvm/artifacts/rvlift_art/gen_art_agate/guest.words.slbc?url";
import agateslrn from "../../../panzk/crates/panzk-zkvm/artifacts/rvlift_art/gen_art_agate/guest.words.slrn?url";
import bloomslbc from "../../../panzk/crates/panzk-zkvm/artifacts/rvlift_art/gen_art_bloom/guest.words.slbc?url";
import bloomslrn from "../../../panzk/crates/panzk-zkvm/artifacts/rvlift_art/gen_art_bloom/guest.words.slrn?url";
import weaveslbc from "../../../panzk/crates/panzk-zkvm/artifacts/rvlift_art/gen_art_weave/guest.words.slbc?url";
import weaveslrn from "../../../panzk/crates/panzk-zkvm/artifacts/rvlift_art/gen_art_weave/guest.words.slrn?url";

// Static, public verifier data for the pinned word circuits. The wallet
// authenticates the length-framed pair against its compile-time SHA-256
// pin before loading either file.
async function drawingProgram(kind: number): Promise<Uint8Array> {
  const pair = [[agateslbc, agateslrn], [bloomslbc, bloomslrn], [weaveslbc, weaveslrn]][kind];
  if (!pair) throw new Error("No such drawing program.");
  const parts = await Promise.all(pair.map(async url => {
    const response = await fetch(url);
    if (!response.ok) throw new Error("The drawing program could not be loaded.");
    return new Uint8Array(await response.arrayBuffer());
  }));
  const out = new Uint8Array(8 + parts[0]!.length + parts[1]!.length), lengths = new DataView(out.buffer);
  let offset = 0;
  for (const part of parts) {
    lengths.setUint32(offset, part.length, true);
    out.set(part, offset + 4);
    offset += 4 + part.length;
  }
  return out;
}

export type Job = { before?: Asked; prove: Asked & { request: Record<string, Record<string, unknown>> }; check?: Asked };
/** `stopped` names the channel where a thread of the prover that stops says so. */
export type ToWorker = { id: number; module: Compiled; ask: Asked } | { id: number; module: Compiled; job: Job; stopped: string };
export type FromWorker = { id: number; answer: Answer<unknown> | Proved<unknown> } | { id: number; error: string };

let desk: Promise<Desk> | undefined;

function made(x: WebAssembly.Exports, used: Used, job: Job): { answer: Answer<unknown>; ms: number; gpu: string | null; threads: number } {
  const d = Desk.of(x), [[kind, fields]] = Object.entries(job.prove.request) as [[string, Record<string, unknown>]];
  if (job.before) d.call(job.before.request, job.before.blob);
  const { made: answer, ran } = timed(used, () => d.call<unknown>({ [kind]: { ...fields, gpu: !!used.gpu } }, job.prove.blob));
  return { answer, ...ran };
}

/** In an instance of its own, which has nothing of the prover's. */
function checked(x: WebAssembly.Exports, job: Job, check: Asked, proof: Uint8Array): number {
  const d = Desk.of(x);
  if (job.before) d.call(job.before.request, job.before.blob);
  const from = performance.now();
  const mint = job.prove.request.mint;
  if (mint?.bound) {
    const program = job.prove.blob;
    if (!program) throw new Error("Missing drawing program.");
    const full = new Uint8Array(program.length + proof.length);
    full.set(program);
    full.set(proof, program.length);
    d.call({ checkMint: { at: mint.at, kind: mint.kind, programBytes: program.length } }, full);
  } else {
    d.call(check.request, proof);
  }
  return performance.now() - from;
}

self.onmessage = async ({ data }: MessageEvent<ToWorker>) => {
  const { id, module } = data, tell = (m: FromWorker) => self.postMessage(m);
  try {
    if ("ask" in data) {
      const d = await (desk ??= alone(module).then(x => Desk.of(x)));
      return tell({ id, answer: d.call(data.ask.request, data.ask.blob) });
    }
    const { job, stopped } = data;
    const mint = job.prove.request.mint;
    if (mint?.bound) job.prove.blob = await drawingProgram(Number(mint.kind));
    const { answer, ...how } = await run(module, stopped, (x, used) => made(x, used, job)), { check } = job;
    tell({ id, answer: { ...answer, ...how, checkMs: check ? await run(module, stopped, x => checked(x, job, check, answer.blob), false) : 0 } });
  } catch (e) { tell({ id, error: e instanceof WebAssembly.RuntimeError ? "The module stopped. Nothing was sent." : e instanceof Error ? e.message : String(e) }); }
};
