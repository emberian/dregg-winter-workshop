// SPDX-License-Identifier: AGPL-3.0-or-later
import { ClerkRpc } from "../../wallet-ext/src/clerk-rpc";
import { Core } from "../../wallet-ext/src/core";
import { Desk } from "../../wallet-ext/src/module";
import { Names } from "../../wallet-ext/src/names";
import { Node, privateNodeUrl } from "../../wallet-ext/src/node";
import { answered, type Exports, fetched } from "../../wallet-ext/src/prover";
import { browserKey } from "../../wallet-ext/src/vault";
import { compiled, run, timed, together } from "../../webgpu-prover/run";
import { provers } from "../provers";
import walletModule from "../wasm/wallet.wasm?url";
import { LivingReader } from "./naming_v2";
import { contactRoots, type ContactRoots } from "./naming_storage";
import { NamingBook, type Request } from "./naming_book";
import type { Registration, StartNaming } from "./naming_client";

async function register(job: Uint8Array, stopped: string): Promise<Registration> {
  try {
    return await run(await compiled(provers.names), stopped, (exports, used) => timed(used, () => {
      const x = exports as unknown as Exports;
      if (used.gpu) x.ssq_gpu();
      return answered(x, job);
    }), true, { stopped, warm: false });
  } catch { throw new Error("The name registration proof failed. Nothing was sent."); }
  finally { job.fill(0); }
}

const externalRoots: ContactRoots = {
  read: scope => contactRoots.read("beside/" + scope),
  commit: (scope, prior, next) => contactRoots.commit("beside/" + scope, prior, next),
};

async function directory({ network, custody, threads }: Extract<StartNaming, { network: unknown }>) {
  const node = new Node(await privateNodeUrl(network));
  let desk: Promise<Desk> | undefined;
  const load = () => desk ??= compiled(provers.names).then(c => together(c, threads)).then(x => Desk.of(x.exports, x.close)).catch(e => { desk = undefined; throw e; });
  const names = new Names(load);
  let core: Promise<Core> | undefined;
  // A browser list beside an external wallet and an embedded wallet can
  // share an address. Keep their root slots distinct, including on migration.
  const external = custody && !("key" in custody);
  const checked = () => core ??= fetched(walletModule).then(Core.load).catch(error => { core = undefined; throw error; });
  return new NamingBook(names, async name => {
    // Names verifies the account against the pinned header, and the directory under its state.
    // The private query, its keys and the retries stay here.
    return names.find(name, await checked(), node, network);
  }, custody && ("key" in custody ? custody : { scope: custody.scope, key: await browserKey() }), new LivingReader(load, network.instance),
    external ? externalRoots : contactRoots, async what => names.walk(what, await checked(), node, network), () => names.prepare(node));
}

self.onmessage = ({ data }: MessageEvent<StartNaming>) => {
  self.onmessage = null;
  let desk: Promise<NamingBook> | undefined, queue: Promise<unknown> = Promise.resolve();
  new ClerkRpc(data.port, async (method, [request]) => {
    if ("stopped" in data && method === "prove" && request instanceof Uint8Array) return register(request, data.stopped);
    if (!("network" in data) || method !== "directory") throw new Error("Unknown naming operation.");
    const next = queue.then(async () => {
      desk ??= directory(data).catch(error => { desk = undefined; throw error; });
      return (await desk).handle(request as Request);
    });
    queue = next.catch(() => {});
    return next;
  });
};
