// SPDX-License-Identifier: AGPL-3.0-or-later
// The wallet's prover beside this page, kept warm across proofs in its dedicated worker on the browser's cores and GPU. The GPU gets nothing that the proof's verifier has not (`ssq_gpu`).
import { type Exports, answered, moduleOf, serveProver, withProvingInput } from "../wallet-ext/src/prover";
import { compiled, prewarm, run } from "../webgpu-prover/run";
import { moveWords, provers } from "./provers";

serveProver(
  (job, stopped) => withProvingInput(job, moveWords, async input => run(
    await compiled(moduleOf(input, provers)),
    stopped,
    (exports, { gpu }) => {
      const x = exports as unknown as Exports;
      if (gpu) x.ssq_gpu();
      return answered(x, input);
    },
    true,
    { stopped },
  )),
  async (kind, stopped) => {
    await prewarm(provers[kind], { stopped });
  },
);
