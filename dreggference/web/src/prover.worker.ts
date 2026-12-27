// SPDX-License-Identifier: AGPL-3.0-or-later
// The wallet's prover beside this page, kept warm across proofs in its dedicated worker on the browser's cores and GPU. The GPU gets nothing that the proof's verifier has not (`ssq_gpu`).
import { type Exports, STOPPED, answered, moduleOf, serveProver } from "../wallet-ext/src/prover";
import { compiled, prewarm, run } from "../webgpu-prover/run";
import { provers } from "./provers";

serveProver(
  async (job, stopped) => {
    try {
      return await run(
        await compiled(moduleOf(job, provers)),
        stopped,
        (exports, { gpu }) => {
          const x = exports as unknown as Exports;
          if (gpu) x.ssq_gpu();
          return answered(x, job);
        },
        true,
        { stopped },
      );
    } catch (e) { throw e instanceof WebAssembly.RuntimeError ? new Error(STOPPED) : e; } finally { job.fill(0); }
  },
  async (kind, stopped) => {
    await prewarm(provers[kind], { stopped });
  },
);
