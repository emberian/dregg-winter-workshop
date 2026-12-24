// SPDX-License-Identifier: AGPL-3.0-or-later
// The batches, newest first: what each did, and how long Solana took to check it.
import { For, Show, createSignal } from "solid-js";
import type { Chain } from "../../chain";
import { type Home, type Row, between, explore, live } from "../../explorer";
import { about, count, lasts, round, some, sol } from "../../format";
import { Go, bad, doing } from "../../ui";
import { Sent, When } from "./parts";

/** What a batch did, in a line. */
export const did = ({ did: d }: Row) => [
  d.payments && some(d.payments, "payment"), d.exits && `${some(d.exits, "withdrawal")}, ${sol(d.lamports_out)}`, d.deposits && `${some(d.deposits, "deposit")}, ${sol(d.lamports_in)}`,
  d.opened && some(d.opened, "account") + " opened", d.keys && some(d.keys, "key") + " replaced", d.returned && some(d.returned, "deposit") + " returned"].filter(Boolean).join("; ") || "No transactions";

/** From when a batch was due to be made until Solana settled it. */
export const took = (r: Row, slot_ms: number | null) => r.settled && r.made_slot !== null ? between(r.made_slot, r.settled.slot, slot_ms) : undefined;

export function Batches(p: { chain: Chain }) {
  const { chain } = p, home = live<Home>(chain, () => ""), [older, setOlder] = createSignal<readonly Row[]>([]);
  const rows = () => { const n = home.value()?.newest ?? [], end = n.at(-1)?.seq ?? 0; return [...n, ...older().filter(r => r.seq < end)]; };
  const more = doing(async () => { const end = rows().at(-1)!.seq, { batches } = await explore<{ batches: Row[] }>(chain, "/batches/" + end); setOlder(o => [...o.filter(r => r.seq >= end), ...batches]); });
  const waits = (r: Row) => { const f = chain.producers()?.final; return !chain.producers() || (f && r.seq <= f.seq) ? `Settles in ${about(chain.settles(r.seq).seconds)}` : "Not final yet"; };
  return <Show when={home.value()} fallback={<p class={home.error() ? "banner" : "empty wait"} role="status">{home.error() ? "This node has no list of batches: " + home.error() : "Reading the batches…"}</p>}>{h => <>
    <Show when={bad(chain.light())}>{e => <p class="banner" role="alert">This page does not accept the node's newest state: {e()}</p>}</Show>
    <p class="lead"><Show when={h().batches} fallback="No batch has been made yet. The first payment makes one.">
      <Show when={h().settled >= h().batches} fallback={<>Solana has settled {count(h().settled)} of {some(h().batches, "batch", "batches")}.</>}>Solana has settled all {count(h().batches)} batches.</Show>
      {" "}Together they hold {some(h().totals.transactions, "transaction")} of {some(h().totals.accounts, "account")}. To check them, Solana ran {some(h().totals.l1_transactions, "transaction")} and {round(h().totals.l1_units)} compute units, for {sol(h().totals.l1_fees)} in fees.</Show></p>
    <Show when={rows().length}><section class="panel" aria-label="Batches">
      <table class="stacks batches"><thead><tr><th scope="col">Batch</th><th scope="col">Made</th><th scope="col">What happened</th><th scope="col">Checked by Solana in</th><th scope="col">Settled</th></tr></thead>
        <tbody><For each={rows()}>{r => <tr>
          <td><a href={"#/ledger/" + r.seq}>{count(r.seq)}</a></td><td class="n"><When at={r.made_at ?? (r.settled?.at ? r.settled.at * 1000 : undefined)} /></td><td>{did(r)}</td>
          <td class="n"><Show when={r.settled} fallback={<span class="waits">{waits(r)}</span>}>{s => <>{some(s().transactions, "transaction")}, {round(s().units)} units</>}</Show></td>
          <td class="n"><Show when={r.settled}>{s => <Sent chain={chain} of={s().signature}>{took(r, h().slot_ms) === undefined ? "Yes" : "after " + lasts(took(r, h().slot_ms)!)}</Sent>}</Show></td></tr>}</For></tbody></table>
      <Show when={rows().at(-1)!.seq > 0}><div class="more"><Go of={more} name="Show older batches" busy="Reading…" quiet /></div></Show>
    </section></Show>
    <Show when={h().behind}><p class="fine">The index is behind the network at the moment, so the newest rows may lack something.</p></Show>
  </>}</Show>;
}
