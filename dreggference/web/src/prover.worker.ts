// SPDX-License-Identifier: AGPL-3.0-or-later
// The wallet's prover beside this page, kept warm across proofs in its dedicated worker on the browser's cores and GPU. The GPU gets nothing that the proof's verifier has not (`ssq_gpu`).
import { type Exports, STOPPED, answered, moduleOf, serveProver } from "../wallet-ext/src/prover";
import { compiled, prewarm, run } from "../webgpu-prover/run";
import { provers } from "./provers";

import moveslbc from "../../../panzk/crates/panzk-zkvm/artifacts/rvlift_art/gen_art_move/guest.words.slbc?url";
import moveslrn from "../../../panzk/crates/panzk-zkvm/artifacts/rvlift_art/gen_art_move/guest.words.slrn?url";

const MOVE_TAG = "DRGAJOB1";
const BOUND_MOVE_TAG = new TextEncoder().encode("DRGAJBW1");
let moveProgramCache: Promise<Uint8Array> | undefined;

// Static, public verifier data for the pinned Move word circuit. `art-wasm` authenticates the
// length-framed pair against its compile-time SHA-256 pin before proving a handover.
function moveProgram(): Promise<Uint8Array> {
  return (moveProgramCache ??= Promise.all([moveslbc, moveslrn].map(async url => {
    const response = await fetch(url);
    if (!response.ok) throw new Error("The move program could not be loaded.");
    return new Uint8Array(await response.arrayBuffer());
  })).then(parts => {
    const out = new Uint8Array(8 + parts[0]!.length + parts[1]!.length), lengths = new DataView(out.buffer);
    let offset = 0;
    for (const part of parts) {
      lengths.setUint32(offset, part.length, true);
      out.set(part, offset + 4);
      offset += 4 + part.length;
    }
    return out;
  }).catch(e => { moveProgramCache = undefined; throw e; }));
}

serveProver(
  async (job, stopped) => {
    let input = job;
    try {
      if (job.length >= 8 && new TextDecoder().decode(job.subarray(0, 8)) === MOVE_TAG) {
        const program = await moveProgram();
        const framed = new Uint8Array(12 + job.length + program.length);
        framed.set(BOUND_MOVE_TAG, 0);
        new DataView(framed.buffer).setUint32(8, job.length, true);
        framed.set(job, 12);
        framed.set(program, 12 + job.length);
        input = framed;
      }
      return await run(
        await compiled(moduleOf(input, provers)),
        stopped,
        (exports, { gpu }) => {
          const x = exports as unknown as Exports;
          if (gpu) x.ssq_gpu();
          return answered(x, input);
        },
        true,
        { stopped },
      );
    } catch (e) { throw e instanceof WebAssembly.RuntimeError ? new Error(STOPPED) : e; } finally {
      if (input !== job) input.fill(0);
      job.fill(0);
    }
  },
  async (kind, stopped) => {
    await prewarm(provers[kind], { stopped });
  },
);
