// SPDX-License-Identifier: AGPL-3.0-or-later
// The wallet of this page, in a worker that has its keys. It keeps a prover of each module that it has proved with, initialized and with its threads (`webgpu-prover/run.ts`), and that for
// spends and credentials from when the page is idle. After a proof it tells the page what the proof ran on, and nothing of what it was.
import { ClerkRpc } from "../wallet-ext/src/clerk-rpc";
import { Desk } from "../wallet-ext/src/module";
import { serveClerk, type StartClerk } from "../wallet-ext/src/clerk-host";
import { answered, type Exports, moduleOf } from "../wallet-ext/src/prover";
import type { Proving, Ran } from "../webgpu-prover/plan";
import { alone, compiled, prewarm, run, timed } from "../webgpu-prover/run";
import passkeyModule from "../../../panzk/docs/panzk_passkey.wasm?url";
import { provers } from "./provers";

self.onmessage = ({ data }: MessageEvent<StartClerk | { directory: MessagePort }>) => {
  self.onmessage = null;
  if ("directory" in data) {
    let desk: Promise<Desk> | undefined;
    new ClerkRpc(data.directory, async (method, [request, blob]) => {
      if (method !== "directory") throw new Error("Unknown directory request.");
      desk ??= compiled(provers.names).then(alone).then(Desk.of).catch(e => { desk = undefined; throw e; });
      return (await desk).call(request as string | Record<string, unknown>, blob as Uint8Array | undefined);
    });
    return;
  }
  const tell = (m: Proving) => self.postMessage(m);
  serveClerk(data, async job => {
    let ran: Ran | null = null;
    tell({ proving: true });
    try {
      const all = await run(await compiled(moduleOf(job, provers)), data.stopped, (exports, used) => timed(used, () => {
        const x = exports as unknown as Exports;
        if (used.gpu) x.ssq_gpu();
        return answered(x, job);
      }), true, { stopped: data.stopped });
      ran = all.ran;
      return all.made;
    } finally { job.fill(0); tell({ proving: false, ran }); }
  }, passkeyModule, () => prewarm(provers.spends, { stopped: data.stopped }));
};
