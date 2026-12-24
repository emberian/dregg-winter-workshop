// SPDX-License-Identifier: AGPL-3.0-or-later
// What goes between Solana and the ledger: the entries that wait in the vault's queue, and every deposit and payout with its transaction.
import { For, Show, createSignal } from "solid-js";
import type { Chain } from "../../chain";
import { type Move, type Vault, between, explore, live } from "../../explorer";
import { count, lasts, some, sol } from "../../format";
import { Go, Panel, doing } from "../../ui";
import { Above, Sent, When, Who, seconds } from "./parts";

function Queue(p: { chain: Chain; of: Vault & { read: true } }) {
  const v = () => p.of, slot = () => p.chain.status()?.l1_slot ?? v().slot;
  return <Panel title="Waiting on Solana" note={v().frozen ? "The vault is frozen, so no batch will take these. Each goes back to whoever is named beside it, and anybody can have Solana send it."
    : "These have landed on Solana and wait for the next batch, which takes them in order. No batch can settle that leaves an older one behind."}>
    <table class="stacks"><thead><tr><th scope="col">Entry</th><th scope="col">Since</th><th scope="col" class="n">Amount</th><th scope="col">For</th><th scope="col">Has to be taken within</th></tr></thead>
      <tbody><For each={v().waiting}>{w => <tr><td class="n" data-name="Entry">{count(w.index)}</td><td class="n"><Show when={w.signature} fallback="just now">{s => <Sent chain={p.chain} of={s()}><When at={seconds(w.at)} /></Sent>}</Show></td><td class="n">{sol(w.lamports)}</td>
        <td>{w.what && w.what !== "lamports" ? "A " + w.what : <Who of={w.to} />}</td><td class="n" data-name={v().frozen || w.due_slot === null || slot() >= w.due_slot ? undefined : "To be taken within"}>{v().frozen ? <>Goes back to <Above chain={p.chain} of={w.back} /></> : w.due_slot === null ? "–" : slot() >= w.due_slot ? "Overdue: no batch settles without it" : lasts(between(slot(), w.due_slot, v().slot_ms) ?? 0)}</td></tr>}</For></tbody></table>
  </Panel>;
}

export function Moves(p: { chain: Chain }) {
  const { chain } = p, newest = live<{ moves: Move[] }>(chain, () => "/moves"), vault = live<Vault>(chain, () => "/vault"), [older, setOlder] = createSignal<readonly Move[]>([]), [ended, setEnded] = createSignal(false);
  const all = () => { const n = newest.value()?.moves ?? [], end = n.at(-1)?.n ?? 0; return [...n, ...older().filter(m => m.n < end)]; };
  const more = doing(async () => { const end = all().at(-1)!.n, { moves } = await explore<{ moves: Move[] }>(chain, "/moves/" + end); setOlder(o => [...o.filter(m => m.n >= end), ...moves]); setEnded(!moves.length); });
  const open = () => { const v = vault.value(); return v?.read && v.waiting.length ? v : undefined; };
  const what = (m: Move) => m.is === "in" ? <><Above chain={chain} of={m.from!} /> paid in{m.account ? <> for <Who of={m.account} /></> : ` a ${m.what}`}</> : m.is === "out" ? <>Paid out to <Above chain={chain} of={m.to!} /></> : m.is === "back" ? <>Returned to <Above chain={chain} of={m.to!} /></> : <>Left the frozen vault for <Above chain={chain} of={m.to!} /></>;
  return <Show when={newest.value()} fallback={<p class={newest.error() ? "banner" : "empty wait"} role="status">{newest.error() ?? "Reading them…"}</p>}>
    <Show when={open()} fallback={<p class="lead">Nothing waits in the vault's queue. A deposit is taken in by the next batch, and a withdrawal is paid out once its batch has settled.</p>}>{v => <Queue chain={chain} of={v()} />}</Show>
    <Show when={all().length} fallback={<p class="empty">Nobody has paid into the vault yet.</p>}><section class="panel" aria-label="Deposits and withdrawals">
      <table class="stacks"><thead><tr><th scope="col">When</th><th scope="col">What</th><th scope="col" class="n">Amount</th><th scope="col">Batch</th><th scope="col">On Solana</th></tr></thead>
        <tbody><For each={all()}>{m => <tr><td class="n"><When at={seconds(m.at)} /></td><td>{what(m)}</td><td class="n"><Show when={m.lamports} fallback="–">{l => <span data-tone={m.is === "in" ? "good" : undefined}>{m.is === "in" ? "+" : "−"}{sol(l())}</span>}</Show></td>
          <td class="n" data-name={m.batch != null ? "Batch" : undefined}>{m.batch == null ? m.is === "in" ? <span class="waits">waiting</span> : "–" : <a href={"#/ledger/" + m.batch}>{count(m.batch)}</a>}</td><td><Sent chain={chain} of={m.signature} /></td></tr>}</For></tbody></table>
      <div class="more"><Show when={!ended()} fallback={<p class="fine">These are all {some(all().length, "movement")}.</p>}><Go of={more} name="Show older ones" busy="Reading…" quiet /></Show></div></section></Show>
  </Show>;
}
