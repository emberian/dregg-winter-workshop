// SPDX-License-Identifier: AGPL-3.0-or-later
// What this visitor did, over whatever page is open, until Solana has settled it: signed and sent, in a batch, settled. Each leads to its batch in the explorer.
import { For, Show, createEffect, createMemo, createSignal } from "solid-js";
import type { Entry } from "../../wallet-ext/src/ledger";
import type { Chain } from "../chain";
import { clock } from "../explorer";
import { about, plainly, sol } from "../format";
import type { Session } from "../session";
import { onDevnet } from "./links";

/** How long one stays that needs nobody any more. */
const STAYS = 9_000, MOST = 3;

export function Toasts(p: { chain: Chain; session: Session }) {
  const { chain, session } = p, began = Date.now(), [gone, setGone] = createSignal<ReadonlySet<string>>(new Set()), leaving = new Set<string>();
  /** The Playground settles on a runtime of ours, and no word here says that it is the public Solana. */
  const solana = () => onDevnet(chain) ? "Solana" : "This network’s own Solana";
  const drop = (id: string) => setGone(s => new Set(s).add(id));
  const all = createMemo(() => session.view()?.activity ?? []);
  const stage = (e: Entry) => e.status === "failed" ? 0 : e.status !== "done" || e.seq === undefined ? 1
    : (e.venuePayment ? e.venuePayment.settled : chain.settles(Number(e.seq)).done) ? 3 : 2;
  const over = (e: Entry) => (stage(e) === 3 || (e.status === "done" && e.seq === undefined && (!e.offer || e.offer.gone))) && (!e.exit || e.exit.claimed);
  // The list is a new one at each look. By name, a toast stays the same element.
  const ids = createMemo(() => all().filter((e, _, list) => e.at >= began - 2_000 && !gone().has(e.id) && !(e.status === "failed" && list.some(n => n.title === e.title && n.at > e.at && n.status === "done"))).slice(0, MOST).map(e => e.id), [], { equals: (a, b) => a.join() === b.join() });
  createEffect(() => { for (const e of all()) if (over(e) && ids().includes(e.id) && !leaving.has(e.id)) { leaving.add(e.id); setTimeout(() => drop(e.id), STAYS); } });
  return <div class="toasts" role="status"><For each={ids()}>{id => <Show when={all().find(e => e.id === id)}>{e => {
    const step = () => stage(e());
    const says = () => {
      const entry = e(), detail = plainly(entry.detail, session.asset());
      if (entry.status === "failed") return detail;
      if (entry.status === "unconfirmed") return "Unconfirmed. " + detail;
      if (entry.status === "working") return clock() - entry.at > 12_000 ? "Still sending. Leave this page open." : "Signing and sending";
      if (entry.seq === undefined) return detail || (entry.offer && !entry.offer.gone ? "Waiting for a clearing batch." : "Done");
      if (step() === 2 && entry.venuePayment) return "In the batch. Waiting for its proof on Solana.";
      if (step() === 2) return `In the batch. ${solana()} settles it in ${about(chain.settles(Number(entry.seq)).seconds)}`;
      if (entry.exit && !entry.exit.claimed) return "Settled. The payout is on its way";
      return onDevnet(chain) ? "Settled on Solana" : "Settled";
    };
    return <section class="toast" data-is={e().status === "failed" ? "failed" : over(e()) ? "done" : "working"}>
      <header><strong>{e().title}{e().status === "failed" ? ": did not go through" : ""}</strong><Show when={e().moved}>{n => <span class="n">{n().startsWith("-") ? "" : "+"}{sol(n())}</span>}</Show><button type="button" class="close" aria-label="Dismiss" onClick={() => drop(id)}>×</button></header>
      <p>{says()}<Show when={step() >= 2}>{" "}<a href={"#/network/batch/" + e().seq}>View batch {e().seq}</a></Show></p>
      <Show when={step() > 0}><div class="stages-of" aria-hidden="true"><i data-on={step() >= 1 || undefined} /><i data-on={step() >= 2 || undefined} /><i data-on={step() >= 3 || undefined} /></div></Show>
    </section>;
  }}</Show>}</For></div>;
}
