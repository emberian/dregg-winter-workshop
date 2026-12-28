// SPDX-License-Identifier: AGPL-3.0-or-later
import { createEffect, createMemo, createResource, onCleanup } from "solid-js";
import type { Chain, Round } from "../chain";
import { orderStop, unavailable } from "../../wallet-ext/src/flow-window";
import { count } from "../format";

/** One producer read per view supplies both the sealed round and the private
 *  order interval. The request contains no user identity, draft or ticket. */
export function watchProposal(chain: Chain, privateOrders: () => boolean, sealed = false) {
  const source = createMemo(() => {
    const n = chain.network(), s = chain.state();
    if (!n || chain.link().is !== "up") return;
    const window = s && privateOrders() ? n.flow?.proofWindow : undefined;
    const round = sealed && chain.status()?.sealed;
    if (!window && !round) return;
    return { network: n, url: chain.url(), window, round, batches: s?.batches };
  }, undefined, { equals: (a, b) => a?.network === b?.network && a?.url === b?.url && a?.round === b?.round &&
    a?.window === b?.window && a?.batches === b?.batches });
  const [read, { refetch }] = createResource(source, async at => {
    try {
      const next = await chain.node().next();
      const stop = at.window && at.batches ? orderStop(at.window, next, at.batches) : undefined;
      return { at, next, stop };
    } catch { return { at, next: undefined, stop: unavailable }; }
  });
  // Proposal numbers can advance and reads can recover without a new
  // certificate. Keep only one timer, disposed when the panel goes away.
  createEffect(() => {
    if (!source() || read.loading) return;
    const timer = setTimeout(() => void refetch(), 12_000);
    onCleanup(() => clearTimeout(timer));
  });
  const result = () => {
    const d = read.latest;
    return !read.loading && d?.at === source() ? d : undefined;
  };
  const stop = () => {
    if (!source()?.window) return;
    const d = result();
    return d ? d.stop : "Checking the next private order batch…";
  };
  const ahead = () => {
    const d = result(), w = d?.at.window;
    if (!d?.next || d.stop || !w?.required) return;
    const left = BigInt(w.endExclusive) - BigInt(d.next.seq);
    return left === 1n
      ? "Batch " + d.next.seq + " is the last covered batch. The window may close before your proof is ready."
      : count(left) + " covered batches remain, including the next one.";
  };
  return {
    stop, ahead, window: () => source()?.window,
    seq: () => result()?.next?.seq,
    round: () => result()?.next?.sealed_round as Round | null | undefined,
    check: () => read.loading ? undefined : () => void refetch(),
  };
}
