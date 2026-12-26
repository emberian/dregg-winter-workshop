// SPDX-License-Identifier: AGPL-3.0-or-later
// The batches, newest first: what each did, and how long Solana took to check it.
import { For, Show, createSignal } from "solid-js";
import type { Chain } from "../../chain";
import { type Home, type Row, between, explore, live } from "../../explorer";
import { about, count, lasts, round, some, sol } from "../../format";
import { Facts, Go, bad, doing } from "../../ui";
import { onDevnet } from "../links";
import { percent } from "../producers";
import { Glance } from "./pace";
import { Reference, Sent, When } from "./parts";

/** What a batch did, in a line. A network with more than accounts that pay (`pays`) has other transactions too. */
export const did = ({ did: d }: Row, pays: boolean) => [
  d.payments && some(d.payments, pays ? "payment" : "transaction"), d.exits && `${some(d.exits, "withdrawal")}, ${sol(d.lamports_out)}`, d.deposits && `${some(d.deposits, "deposit")}, ${sol(d.lamports_in)}`,
  d.opened && some(d.opened, "account") + " opened", d.keys && some(d.keys, "key") + " replaced", d.returned && some(d.returned, "deposit") + " returned"].filter(Boolean).join("; ") || "No transactions";

/** From when a batch was due to be made until Solana settled it. */
export const took = (r: Row, slot_ms: number | null) => r.settled && r.made_slot !== null ? between(r.made_slot, r.settled.slot, slot_ms) : undefined;

export function Batches(p: { chain: Chain }) {
  const { chain } = p, home = live<Home>(chain, () => ""), [older, setOlder] = createSignal<readonly Row[]>([]);
  const rows = () => { const n = home.value()?.newest ?? [], end = n.at(-1)?.seq ?? 0; return [...n, ...older().filter(r => r.seq < end)]; };
  const more = doing(async () => { const end = rows().at(-1)!.seq, { batches } = await explore<{ batches: Row[] }>(chain, "/batches/" + end); setOlder(o => [...o.filter(r => r.seq >= end), ...batches]); });
  const waits = (r: Row) => { const f = chain.producers()?.final; return !chain.producers() || (f && r.seq <= f.seq) ? `Settles in ${about(chain.settles(r.seq).seconds)}` : "Not final yet"; };
  /** What Solana ran and took for each transaction here, over all that the index has read. */
  const each = (h: Home) => { const n = h.totals.transactions; return n > 0 && h.settled >= settled(h) ? { on: Math.round(h.totals.l1_transactions / n), fees: BigInt(h.totals.l1_fees) / BigInt(n) } : undefined; };
  /** How many Solana has settled the vault itself says. The index adds what they cost. */
  const settled = (h: Home) => Math.min(h.batches, chain.status()?.vault?.seq ?? h.settled);
  return <Show when={home.value()} fallback={<p class={home.error() ? "banner" : "empty wait"} role="status">{home.error() ? "Could not load batches. " + home.error() : "Reading the batches…"}</p>}>{h => <>
    <Show when={bad(chain.light())}>{e => <p class="banner" role="alert">Could not verify the latest state. {e()} <a href="#/network/node">Check node</a></p>}</Show>
    <Show when={h().batches} fallback={<p class="lead">No batches yet.</p>}>
      <Glance chain={chain} of={h()} settled={settled(h())} />
      <details class="settings">
        <summary>Finality and Solana fees</summary>
        <Facts of={[
          ["Latest certified batch", chain.status()?.certified_seq == null ? "Unavailable" : count(chain.status()!.certified_seq!)],
          ["Latest settled batch", settled(h()) > 0 ? <a href={"#/network/batch/" + (settled(h()) - 1)}>{count(settled(h()) - 1)}</a> : "None yet"],
          ["Ledger slot", chain.state()?.slot ? count(BigInt(chain.state()!.slot)) : "Unavailable"],
          ["Settlement", chain.status()?.settled_by === "proof" ? "Proof" : chain.status()?.settled_by === "committee" ? "Committee signatures" : "Unavailable"],
        ]} />
        <Show when={chain.producers()?.final}>{f => <p>Batch {count(f().seq)} is final{f().signed && f().total && BigInt(f().total!) > 0n ? ` with ${percent(f().signed!, f().total!)} of stake` : ""}.</p>}</Show>
        <Show when={h().settled}><p>Each settled batch averaged {sol(BigInt(h().totals.l1_fees) / BigInt(h().settled))} and {round(BigInt(h().totals.l1_units) / BigInt(h().settled))} compute units.</p></Show>
        <Show when={each(h())}>{e => <p>Each ledger transaction averaged {some(e().on, "Solana transaction")} and {sol(e().fees)} in fees.{onDevnet(chain) && " Totals include test payments."}</p>}</Show>
      </details>
    </Show>
    <Show when={rows().length}><section class="panel" aria-label="Batches">
      <table class="stacks batches"><thead><tr><th scope="col">Batch</th><th scope="col">Made</th><th scope="col">Activity</th><th scope="col">Solana usage</th><th scope="col">Settlement</th></tr></thead>
        <tbody><For each={rows()}>{r => <tr>
          <td data-name="Batch"><a href={"#/network/batch/" + r.seq}>{count(r.seq)}</a></td><td data-name="Made"><When at={r.made_at} chain={chain} slot={r.made_slot} slotMs={h().slot_ms} /></td><td data-name="Activity">{did(r, chain.network()?.oneTime !== false)}</td>
          <td data-name="Solana usage"><Show when={r.settled} fallback="–">{s => <>{some(s().transactions, "transaction")}, {round(s().units)} units</>}</Show></td>
          <td data-name="Settlement"><Show when={r.settled} fallback={chain.settles(r.seq).done ? "Settled" : <span class="waits">{waits(r)}</span>}>{s => <Sent chain={chain} of={s().signature}>{took(r, h().slot_ms) === undefined ? "Settled" : "Settled in " + lasts(took(r, h().slot_ms)!)}</Sent>}</Show></td></tr>}</For></tbody></table>
      <Show when={rows().at(-1)!.seq > 0}><div class="more"><Go of={more} name="Show older batches" busy="Reading…" quiet /></div></Show>
    </section></Show>
    <Show when={h().behind}><p class="fine">The index could not read Solana. Recent batch times and settlement costs may be missing.</p></Show>
    <Reference chain={chain} paths={["/explore", ...(rows().at(-1)?.seq ? ["/explore/batches/" + rows().at(-1)!.seq] : [])]} />
  </>}</Show>;
}
