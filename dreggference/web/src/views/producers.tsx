// SPDX-License-Identifier: AGPL-3.0-or-later
// Who makes a network's batches, how a batch becomes final, and what becomes of sealed orders: what the node this page reads has found.
// Where the node does not know something, this says so.
import { For, type JSX, Show } from "solid-js";
import type { Chain, Made, Orders, Producers, Round, Sealed } from "../chain";
import { base58, count, decimal, some } from "../format";
import { Copy, type Fact, Facts, Panel } from "../ui";

/** Parts of the stake, in percent with one decimal. */
const percent = (part: string, total: string) => BigInt(total) === 0n ? "0%" : decimal(BigInt(part) * 1000n / BigInt(total), 1) + "%";
/** The network's tables have no names of producers, only their places in its list. */
export const producer = (i: number | null) => i === null ? "a producer that this network does not list" : "Producer " + (i + 1);
const listed = (of: readonly number[]) => of.map(i => i + 1).sort((a, b) => a - b).join(", ");

/** What became of a batch's sealed orders, in a line. */
export const orders = (o: Orders | null | undefined): string => !o ? "The node does not know" : !o.locked ? "None" :
  [`${count(o.opened)} opened`, ...(o.void ? [`${count(o.void)} void`] : []), ...(o.empty ? [`${count(o.empty)} empty`] : [])].join(", ");

/** The stake behind a final batch. */
const signed = (f: NonNullable<Producers["final"]>): JSX.Element => f.signed === null || f.total === null || f.needed === null ? "The node has the signatures, and no longer the stakes they were counted by"
  : `${percent(f.signed, f.total)} of the stake (${f.signers.length === 1 ? "producer" : "producers"} ${listed(f.signers)}). It takes more than two thirds.`;

export function ProducersPanel(p: { of: Producers }) {
  const won = (i: number) => p.of.blocks.filter(b => b.producer === i).length, seats = () => p.of.list.some(x => x.seats !== null);
  return <Panel title="Producers" note="Each producer has a stake of its own on Solana. Solana's clock divides time into slots, and in every slot each producer draws a random number in private: the larger its stake, the more often it wins. About one slot in 40 has a winner. The winner makes the next batch, and proves that it won without having to show its secret key.">
    <table><thead><tr><th scope="col">Producer</th><th scope="col">Key</th><th scope="col">Stake</th><Show when={seats()}><th scope="col" class="wide-only">Keys to sealed orders</th></Show><th scope="col">Of the last {p.of.blocks.length}</th></tr></thead>
      <tbody><For each={p.of.list}>{(x, i) => <tr><td>{i() + 1}</td><td><Copy text={base58(x.key_hex)} what="the producer's key" /></td>
        <td class="n">{x.stake === null || p.of.total === null ? "not read yet" : percent(x.stake, p.of.total)}</td><Show when={seats()}><td class="n wide-only">{x.seats ?? "–"}</td></Show><td class="n">{some(won(i()), "batch", "batches")}</td></tr>}</For></tbody></table>
    <Show when={p.of.others !== null && p.of.others !== "0" && p.of.total !== null}><p class="fine">Another {percent(p.of.others!, p.of.total!)} of the stake belongs to keys that this network does not list. The slots they win stay empty.</p></Show>
    <p class="fine">The stake shown is the one that counts for the next batch. The network does not say who runs each producer: one person could run several, or all.</p>
  </Panel>;
}

export function Finality(p: { of: Producers }) {
  const last = () => p.of.final, newest = () => p.of.blocks[0];
  const facts = (): Fact[] => [
    ["Newest batch", newest() ? <><a href={"#/ledger/" + newest()!.seq}>{count(newest()!.seq)}</a>, by {producer(newest()!.producer).replace(/^P/, "p")} in slot {count(newest()!.slot)}</> : "None yet"],
    ["Final up to", last() ? <>batch <a href={"#/ledger/" + last()!.seq}>{count(last()!.seq)}</a></> : "No batch yet"],
    ...(last() ? [["Signed by", signed(last()!)]] as Fact[] : []),
    ["Solana knows of", p.of.final_on_l1 === null ? "nothing yet" : some(p.of.final_on_l1, "final batch", "final batches")],
  ];
  return <Panel title="Final batches" note="A batch is final when producers with more than two thirds of the stake have run it themselves and signed the result. From then on no node gives it up for another, and Solana settles no batch without those signatures. If too few producers are there, nothing more becomes final until they are back.">
    <Facts of={facts()} />
  </Panel>;
}

/** `now` is what one producer says of the batch that is being made, and `many` whether the members vote for their stake. */
export function SealedOrders(p: { of: Sealed; now: Round | null | undefined; many: boolean }) {
  const now = (): Fact[] => { const r = p.now; return !r ? [["Now", "No producer has told this node"]] : [
    ["Being filled", <>batch {count(r.seq)}, round {r.round + 1}: {r.takes ? "takes orders" : r.locked ? "locked, being opened" : "proposed, takes no more"}</>],
    ["Waiting, unread", some(r.proposed ?? r.waiting, "order")]]; };
  return <Panel title="Sealed orders" note={<>An order can be sent encrypted, so that nobody knows what is in it before its place in a batch is fixed. It opens when {p.many ? "producers with more than two thirds of the stake" : "enough members of the committee"} have voted twice for the batch that has it. That vote locks the batch, and only then does each of them release its keys for it.</>}>
    <Facts of={[["Keys", `${p.of.seats}, of which any ${p.of.threshold} open the orders of a batch`], ...now()]} />
    <Show when={p.of.batches.some(b => b.locked)}><h3>In the last batches</h3><table><thead><tr><th scope="col">Batch</th><th scope="col">Sealed orders</th><th scope="col">What became of them</th></tr></thead>
      <tbody><For each={p.of.batches.filter(b => b.locked)}>{b => <tr><td><a href={"#/ledger/" + b.seq}>{count(b.seq)}</a></td><td class="n">{count(b.locked)}</td><td>{orders(b)}</td></tr>}</For></tbody></table></Show>
    <p class="fine">{p.many ? `Producers with a third of the stake or less do not hold ${p.of.threshold} keys between them. Producers who do hold that many could read an order early if they agreed to.` : `Members who hold ${p.of.threshold} keys between them could read an order early if they agreed to.`} An order that was sent for a batch and left out of it is opened by the same keys.</p>
    <p class="fine">An order is void when its bytes are not a proper encryption of anything. The released keys, or a proof about them, show that. Every member checks it before it signs the batch, and the sender pays for the space those keys take.</p>
  </Panel>;
}

/** Of one batch: who made it, and by whose stake it is final. */
export function MadeBy(p: { of: Made; chain: Chain }) {
  const b = () => p.of.block, f = () => p.of.final;
  return <Show when={p.chain.producers()}><Panel title="Who made it" note="The node that this page reads has found this. Your browser checked the members' signatures and the data, and not this.">
    <Facts of={b() ? [["Made by", producer(b()!.producer)], ["Key", <Copy text={base58(b()!.producer_hex)} what="the producer's key" />], ["Slot", count(b()!.slot)],
      ["Won the slot", b()!.slot_proof_checked ? "The node checked the proof" : "The node took it from the signatures of the stake, and did not check the proof itself"],
      ["Final", f() ? signed(f()!) : b()!.final ? "Yes" : "Not when this page read the batch"]] : [["Made by", "The node does not know: it began at a later batch"]]} />
  </Panel></Show>;
}
export function OrdersOf(p: { of: Made; chain: Chain }) {
  return <Show when={p.chain.status()?.sealed}><Panel title="Sealed orders">
    <Facts of={p.of.sealed ? [["Locked unread", count(p.of.sealed.locked)], ["Opened", count(p.of.sealed.opened)], ["Void", count(p.of.sealed.void)], ...(p.of.sealed.empty ? [["Held no action", count(p.of.sealed.empty)]] as Fact[] : [])] : [["Orders", "The node does not know"]]} />
    <Show when={p.of.sealed?.locked}><p class="fine">The node checked the vote that locked the batch and what the published keys made of each order.</p></Show>
  </Panel></Show>;
}
