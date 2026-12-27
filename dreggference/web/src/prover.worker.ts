// SPDX-License-Identifier: AGPL-3.0-or-later
// The wallet's prover beside this page, kept warm across proofs in its dedicated worker on the browser's cores and GPU. The GPU gets nothing that the proof's verifier has not (`ssq_gpu`).
import { type Exports, STOPPED, answered, frameMove, isMoveJob, moduleOf, serveProver } from "../wallet-ext/src/prover";
import { compiled, prewarm, run } from "../webgpu-prover/run";
import { provers } from "./provers";

import moveslbc from "../../../panzk/crates/panzk-zkvm/artifacts/rvlift_art/gen_art_move/guest.words.slbc?url";
import moveslrn from "../../../panzk/crates/panzk-zkvm/artifacts/rvlift_art/gen_art_move/guest.words.slrn?url";

serveProver(
  async (job, stopped) => {
    let input = job;
    try {
      if (isMoveJob(job)) input = await frameMove(job, moveslbc, moveslrn);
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
