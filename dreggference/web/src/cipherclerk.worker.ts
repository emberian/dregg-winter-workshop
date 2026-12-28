// SPDX-License-Identifier: AGPL-3.0-or-later
// The wallet of this page, in a worker that has its keys. It keeps a prover of each module that it has proved with, initialized and with its threads (`webgpu-prover/run.ts`), and that for
// spends and credentials from when the page is idle. After a proof it tells the page what the proof ran on, and nothing of what it was.
import { openDirectory, proveRegistration, type WalletRequest } from "./lib/naming_client";
import { serveClerk, type StartClerk } from "../wallet-ext/src/clerk-host";
import { answered, type Exports, moduleOf, type Prove, withProvingInput } from "../wallet-ext/src/prover";
import type { Proving, Ran } from "../webgpu-prover/plan";
import { Desk } from "../wallet-ext/src/module";
import { alone, closeWarmSessions, compiled, prewarm, run, timed, together } from "../webgpu-prover/run";
import passkeyModule from "../../../panzk/docs/panzk_passkey.wasm?url";
import { moveWords, provers } from "./provers";

self.onmessage = ({ data }: MessageEvent<StartClerk>) => {
  self.onmessage = null;
  let directory: (ReturnType<typeof openDirectory> & { scope: string; anchor: string }) | undefined;
  // The last contact witness of each scope. The page can stop a naming worker, and with it that worker's own floor, but not this map.
  const seen = new Map<string, string>();
  const tell = (m: Proving) => self.postMessage(m);
  const warmProve: Prove = Object.assign(async (job: Uint8Array) => {
    let ran: Ran | null = null;
    tell({ proving: true });
    try {
      const all = await withProvingInput(job, moveWords, async input => {
        const module = moduleOf(input, provers);
        if (module === provers.names) return proveRegistration(input, data.stopped);
        return run(await compiled(module), data.stopped, (exports, used) => timed(used, () => {
          const x = exports as unknown as Exports;
          if (used.gpu) x.ssq_gpu();
          return answered(x, input);
        }), true, { stopped: data.stopped });
      });
      ran = all.ran;
      return all.made;
    } finally { tell({ proving: false, ran }); }
  }, {
    prewarm: (kind: "spends" | "credentials" | "names" | "pieces" | "escape" = "spends") =>
      prewarm(provers[kind], { stopped: data.stopped }).then(() => {}),
    close: () => { closeWarmSessions(); },
  });
  serveClerk(data, warmProve, passkeyModule, () => prewarm(provers.spends, { stopped: data.stopped }), async (wallet, value) => {
    const { request, scope } = value as WalletRequest;
    if (request === null) {
      if (directory?.scope === scope) { directory.close(); directory = undefined; }
      return;
    }
    const network = await wallet.network();
    if (!wallet.account || !network || scope !== network.vault + "/" + wallet.account.address)
      throw new Error("Open the wallet on this network first.");
    if (!directory || directory.closed() || directory.scope !== scope || directory.anchor !== network.anchor) {
      directory?.close();
      // The wallet-derived CryptoKey passes only from this worker to its child.
      const key = await wallet.storeKey();
      directory = { ...openDirectory({ network, custody: { scope, key } }), scope, anchor: network.anchor };
    }
    // What the page says in `seen` is not taken.
    const { seen: _, ...asked } = request, floor = seen.get(scope);
    const answer = await directory.call({ ...asked, ...(floor === undefined ? {} : { seen: floor }) });
    if (answer.witness !== undefined) seen.set(scope, answer.witness);
    return answer;
  }, async proves => {
    const module = await compiled(provers.names);
    if (!proves) return Desk.of(await alone(module));
    const { exports, close } = await together(module, data.stopped);
    return Desk.of(exports, close);
  });
};
