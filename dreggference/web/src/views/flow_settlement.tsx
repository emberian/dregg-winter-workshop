// SPDX-License-Identifier: AGPL-3.0-or-later
import { createEffect, on, Show } from "solid-js";
import type { Chain } from "../chain";

/** A fresh form starts private. An answer from a node never opts the user into disclosure. */
export function FlowSettlement(p: { chain: Chain; keeper: boolean; set: (on: boolean) => void }) {
  createEffect(on(() => p.chain.url(), () => p.set(false)));
  const required = () => (p.chain.state()?.of?.exit as { legs?: boolean } | undefined)?.legs === true;
  return <div>
    <label><input type="checkbox" checked={p.keeper} onChange={e => p.set(e.currentTarget.checked)} /> Let a keeper collect for me</label>
    <Show when={p.keeper} fallback={
      <p class="fine">{required()
        ? "This network takes a private order only with this allowed. Its node and producers then read your side, size and limit. They are not published."
        : "Your wallet keeps the order terms. You can go offline. Reopen this wallet here after clearing to prove and receive both notes. Keep its local history until then."}</p>
    }>
      <p class="fine">{required()
        ? "The network’s node and producers read your side, size and limit, and pay you in the batch that clears. They are not published."
        : "The receiving node reads your side, size and limit. It can collect for you while you stay offline."}</p>
    </Show>
    <p class="fine">The batch sum is public. In a two-order batch, the other trader can work out your order. <a href="#/docs/user-manual">Who can see what</a></p>
  </div>;
}
