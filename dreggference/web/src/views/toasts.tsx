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
  /** The Playground settles on a runtime of ours, and no word here says that it is Solana. */
  const solana = () => onDevnet(chain) ? "Solana" : "Its Solana";
  const drop = (id: string) => setGone(s => new Set(s).add(id));
  const all = createMemo(() => session.view()?.activity ?? []);
  const settled = (e: Entry) => e.status === "done" && (e.seq === undefined || chain.settles(Number(e.seq)).done);
  const over = (e: Entry) => settled(e) && (!e.exit || e.exit.claimed);
  // The list is a new one at each look. By name, a toast stays the same element.
  const ids = createMemo(() => all().filter(e => e.at >= began - 2_000 && !gone().has(e.id)).slice(0, MOST).map(e => e.id), [], { equals: (a, b) => a.join() === b.join() });
  createEffect(() => { for (const e of all()) if (over(e) && ids().includes(e.id) && !leaving.has(e.id)) { leaving.add(e.id); setTimeout(() => drop(e.id), STAYS); } });
  return <div class="toasts" role="status"><For each={ids()}>{id => <Show when={all().find(e => e.id === id)}>{e => {
    const at = () => chain.settles(Number(e().seq ?? 0)), step = () => e().status === "failed" ? 0 : e().status === "working" ? 1 : settled(e()) ? 3 : 2;
    /** An operator that pays for the batches gives so many away at once and then one every few minutes (`purse.rs`); the node's answer to a stranger does not say how many are left. */
    const late = () => clock() - e().at > 12_000;
    const says = () => e().status === "failed" ? plainly(e().detail, session.asset()) : step() === 1 ? late() ? "It waits for the next batch. After many batches in a short time the network makes one every four minutes, so this can take that long. Leave the page open." : "Signing and sending" : step() === 2 ? `In the batch. ${solana()} settles it in ${about(at().seconds)}`
      : e().exit && !e().exit!.claimed ? "Settled. The payout is on its way" : e().seq === undefined ? e().offer ? "The offer waits for its price" : "Done" : onDevnet(chain) ? "Settled on Solana" : "Settled";
    return <section class="toast" data-is={e().status === "failed" ? "failed" : over(e()) ? "done" : "working"}>
      <header><strong>{e().title}</strong><Show when={e().moved}>{n => <span class="n">{n().startsWith("-") ? "" : "+"}{sol(n())}</span>}</Show><button type="button" class="close" aria-label="Dismiss" onClick={() => drop(id)}>×</button></header>
      <p>{says()}<Show when={e().seq !== undefined && e().status !== "failed"}>{" "}<a href={"#/ledger/" + e().seq}>View batch {e().seq}</a></Show></p>
      <Show when={step() > 0}><div class="stages-of" aria-hidden="true"><i data-on={step() >= 1 || undefined} /><i data-on={step() >= 2 || undefined} /><i data-on={step() >= 3 || undefined} /></div></Show>
    </section>;
  }}</Show>}</For></div>;
}
