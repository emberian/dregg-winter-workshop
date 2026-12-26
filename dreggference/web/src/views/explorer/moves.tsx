// SPDX-License-Identifier: AGPL-3.0-or-later
// What goes between Solana and the ledger: the entries that wait in the vault's queue, and every deposit and payout with its transaction.
import { For, Show, createSignal } from "solid-js";
import type { Chain } from "../../chain";
import { type Move, type Vault, apart, explore, live } from "../../explorer";
import { count, decimal, some, sol } from "../../format";
import { Go, Panel, TheoremChip, doing } from "../../ui";
import { Above, Reference, Sent, When, Who, seconds } from "./parts";

function Queue(p: { chain: Chain; of: Vault & { read: true } }) {
  const v = () => p.of, slot = () => p.chain.status()?.l1_slot ?? v().slot;
  return <Panel title="Waiting on Solana" note={v().frozen ? "The vault is frozen, so no batch will take these. Each goes back to whoever is named beside it, and anybody can have Solana send it."
    : "These entries have reached Solana and await inclusion in a batch."}>
    <table class="stacks"><thead><tr><th scope="col">Entry</th><th scope="col">Since</th><th scope="col" class="n">Amount</th><th scope="col">For</th><th scope="col">Deadline</th></tr></thead>
      <tbody><For each={v().waiting}>{w => <tr><td class="n" data-name="Entry">{count(w.index)}</td><td data-name="Since"><Show when={w.signature} fallback={<When at={seconds(w.at)} />}>{s => <Sent chain={p.chain} of={s()}><When at={seconds(w.at)} /></Sent>}</Show></td><td class="n" data-name="Amount">{w.tokens != null ? <>{decimal(BigInt(w.tokens), w.decimals)} of <Above chain={p.chain} of={w.mint!} /></> : sol(w.lamports)}</td>
        <td data-name="For">{w.what && w.what !== "lamports" ? "A " + w.what : <Who of={w.to} />}</td><td data-name="Deadline">{v().frozen ? <>Goes back to <Above chain={p.chain} of={w.back} /></> : w.due_slot === null ? "–" : slot() >= w.due_slot ? "Overdue: no batch settles without it" : apart(slot(), w.due_slot, v().slot_ms)}</td></tr>}</For></tbody></table>
  </Panel>;
}

export function Moves(p: { chain: Chain }) {
  const { chain } = p, newest = live<{ moves: Move[]; behind: boolean }>(chain, () => "/moves"), vault = live<Vault>(chain, () => "/vault"), [older, setOlder] = createSignal<readonly Move[]>([]), [ended, setEnded] = createSignal(false);
  const all = () => { const n = newest.value()?.moves ?? [], end = n.at(-1)?.n ?? 0; return [...n, ...older().filter(m => m.n < end)]; };
  const more = doing(async () => { const end = all().at(-1)!.n, { moves } = await explore<{ moves: Move[] }>(chain, "/moves/" + end); setOlder(o => [...o.filter(m => m.n >= end), ...moves]); setEnded(!moves.length); });
  /** Entries of the vault's queue so far, by the vault itself: the index may not have read them. */
  const paidIn = () => { const v = vault.value(); return v?.read ? v.deposits : undefined; };
  const open = () => { const v = vault.value(); return v?.read && v.waiting.length ? v : undefined; };
  const what = (m: Move) => m.is === "in" ? <><Above chain={chain} of={m.from!} /> paid in{m.account ? <> for <Who of={m.account} /></> : ` a ${m.what}`}</> : m.is === "out" ? <>Paid out to <Above chain={chain} of={m.to!} /></> : m.is === "back" ? <>Returned to <Above chain={chain} of={m.to!} /></> : <>Left the frozen vault for <Above chain={chain} of={m.to!} /></>;
  return <Show when={newest.value()} fallback={<p class={newest.error() ? "banner" : "empty wait"} role="status">{newest.error() ?? "Loading vault transfers…"}</p>}>
    <div class="actions"><a href="#/you/pay">Deposit or withdraw SOL</a><a href="#/network/vault">View vault</a></div>
    <Show when={open()} fallback={<p class="fine" role="status">
      {vault.error() ? "Vault queue unavailable. " + vault.error() : !vault.value() ? "Loading vault queue…" : vault.value()?.read ? "No pending entries in the vault queue." : "Vault queue unavailable."}
    </p>}>{v => <Queue chain={chain} of={v()} />}</Show>
    <Show when={all().length && newest.value()!.behind}><p class="fine">The index could not read Solana. Recent transfers may be missing.</p></Show>
    <Show when={all().length} fallback={<p class="empty">{paidIn() === 0 ? "Nobody has paid into the vault yet." : paidIn() === undefined ? "No transfer history available."
      : `The vault has taken in ${some(paidIn()!, "deposit")}. The index has not read from Solana which they are, nor what was paid out.`}</p>}><section class="panel" aria-label="Deposits and withdrawals">
      <table class="stacks"><thead><tr><th scope="col">When</th><th scope="col">Transfer</th><th scope="col" class="n">Amount</th><th scope="col">Batch</th><th scope="col">On Solana</th></tr></thead>
        <tbody><For each={all()}>{m => <tr><td data-name="When"><When at={seconds(m.at)} /></td><td data-name="Transfer">{what(m)}</td><td class="n" data-name="Amount"><Show when={m.lamports} fallback="–">{l => <span data-tone={m.is === "in" ? "good" : undefined}>{m.is === "in" ? "+" : "−"}{sol(l())}</span>}</Show></td>
          <td class="n" data-name="Batch">{m.batch == null ? m.is === "in" ? <span class="waits">waiting</span> : "–" : <a href={"#/network/batch/" + m.batch}>{count(m.batch)}</a>}</td><td data-name="On Solana"><Sent chain={chain} of={m.signature} /></td></tr>}</For></tbody></table>
      <div class="more"><Show when={!ended()} fallback={<p class="fine">These are all {some(all().length, "movement")}.</p>}><Go of={more} name="Show older transfers" busy="Reading…" quiet /></Show></div></section></Show>
    <Reference chain={chain} paths={["/explore/moves", "/explore/vault"]}>
      <p>The vault model sets a deadline for a deposit to enter a batch or become recoverable. <a href="#/docs/architecture/what-is-proved">Scope of the proof</a></p>
      <TheoremChip name="taken_or_returned" path="panzk/lean/PanZk/Zkvm/SolanaSquaredBook/Boundary.lean" />
    </Reference>
  </Show>;
}
