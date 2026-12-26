// SPDX-License-Identifier: AGPL-3.0-or-later
// Who makes a network's batches, how a batch becomes final, and what becomes of sealed orders: what the node this page reads has found.
// Where the node does not know something, this says so.
import { For, type JSX, Show, createMemo, createSignal } from "solid-js";
import type { Chain, Made, Orders, Producers, Round, Sealed } from "../chain";
import { base58, count, decimal, lasts, size, sol, some } from "../format";
import { ByteFlipperVerifier, Copy, type Fact, Facts, Panel, TheoremChip } from "../ui";
import { type Home, type Settled, live } from "../explorer";
import { proofJobs, recordLink } from "../objects";
import { BookScope, RecordLink, Reference, Sent, When, seconds } from "./explorer/parts";

/** Parts of the stake, in percent with one decimal. */
export const percent = (part: string, total: string) => BigInt(total) === 0n ? "Unavailable" : decimal(BigInt(part) * 1000n / BigInt(total), 1) + "%";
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
  return <Panel title="Producers" note="A producer with more stake wins slots more often. The winner makes the next batch.">
    <table class="stacks"><thead><tr><th scope="col">Producer</th><th scope="col">Key</th><th scope="col" class="n">Stake</th><Show when={seats()}><th scope="col" class="n">Seats</th></Show><th scope="col" class="n">Won of last {p.of.blocks.length}</th></tr></thead>
      <tbody><For each={p.of.list}>{(x, i) => <tr><td data-name="Producer">{i() + 1}</td><td data-name="Key"><Copy text={base58(x.key_hex)} what="the producer's key" /></td>
        <td data-name="Stake" class="n">{x.stake === null || p.of.total === null ? "Unavailable" : percent(x.stake, p.of.total)}</td><Show when={seats()}><td data-name="Seats" class="n">{x.seats ?? "–"}</td></Show><td class="n" data-name={"Won of last " + p.of.blocks.length}>{count(won(i()))}</td></tr>}</For></tbody></table>
    <Show when={p.of.others !== null && p.of.others !== "0" && p.of.total !== null}><p class="fine">Another {percent(p.of.others!, p.of.total!)} of the stake belongs to keys that this network does not list. The slots they win stay empty.</p></Show>
    <p class="fine">Stake is for the next batch. One operator can run several producers.</p>
  </Panel>;
}

export function Finality(p: { of: Producers }) {
  const last = () => p.of.final, newest = () => p.of.blocks[0];
  const facts = (): Fact[] => [
    ["Newest batch", newest() ? <><a href={"#/network/batch/" + newest()!.seq}>{count(newest()!.seq)}</a>, by {producer(newest()!.producer).replace(/^P/, "p")} in slot {count(newest()!.slot)}</> : "None yet"],
    ["Final up to", last() ? <>batch <a href={"#/network/batch/" + last()!.seq}>{count(last()!.seq)}</a></> : "No batch yet"],
    ...(last() ? [["Signed by", signed(last()!)]] as Fact[] : []),
    ["Solana knows of", p.of.final_on_l1 === null ? "nothing yet" : some(p.of.final_on_l1, "final batch", "final batches")],
  ];
  return <Panel title="Finality" note="A batch becomes final once producers holding more than two thirds of the stake sign it.">
    <Facts of={facts()} />
  </Panel>;
}

/** `now` is what one producer says of the batch that is being made, and `many` whether the members vote for their stake. */
export function SealedOrders(p: { chain: Chain; of: Sealed; now: Round | null | undefined; many: boolean }) {
  const locked = () => p.of.batches.filter(b => b.locked);
  return <>
    <Panel title="Current round" side={<a href="#/network/participants">Participants</a>}>
      <Facts of={[
        ["Opening threshold", `${p.of.threshold} of ${p.of.seats} keys`],
        ["Key holders", p.many ? "Producers" : "Committee members"],
      ]} />
      <Show when={p.now} fallback={<p class="empty">No producer has reported a round.</p>}>{r =>
        <Facts of={[
          ["Batch", count(r().seq)], ["Round", count(r().round + 1)],
          ["Status", r().takes ? "Accepting orders" : r().locked ? "Opening orders" : "Proposed"],
          ["Sealed orders", count(r().proposed ?? r().waiting)],
        ]} />
      }</Show>
    </Panel>
    <Show when={locked().length} fallback={<p class="empty">No sealed orders in the reported batches.</p>}>
      <table class="stacks"><thead><tr><th scope="col">Batch</th><th scope="col" class="n">Locked</th><th scope="col">Outcome</th></tr></thead>
        <tbody><For each={locked()}>{b => <tr><td data-name="Batch"><a href={"#/network/batch/" + b.seq}>{count(b.seq)}</a></td>
          <td data-name="Locked" class="n">{count(b.locked)}</td><td data-name="Outcome">{orders(b)}</td></tr>}</For></tbody>
      </table>
    </Show>
    <p class="fine">For orders sealed to a round, released keys can also open excluded orders. <a href="#/docs/consensus/sealed-orders">What the committee can read</a></p>
    <details class="settings"><summary>Slot encryption guarantees</summary>
      <p>Under its recovery and reading assumptions, slot encryption does not mark an honest order void.</p>
      <TheoremChip name="SlotEncryption.honest_never_voided" path="panzk/lean/PanZk/Zkvm/SlotEncryption.lean" />
    </details>
  </>;
}

/** Of one batch: who made it, and by whose stake it is final. */
export function MadeBy(p: { of: Made; chain: Chain }) {
  const b = () => p.of.block, f = () => p.of.final;
  return <Show when={p.chain.producers()}><Panel title="Producer" side={<a href="#/network/participants">Participants</a>} note="Reported by the node. The browser checks the batch signatures and data separately.">
    <Facts of={b() ? [["Made by", producer(b()!.producer)], ["Key", <Copy text={base58(b()!.producer_hex)} what="the producer's key" />], ["Slot", count(b()!.slot)],
      ["Won the slot", b()!.slot_proof_checked ? "The node checked the proof" : "The node took it from the signatures of the stake, and did not check the proof itself"],
      ["Final", f() ? signed(f()!) : b()!.final ? "Yes" : "Not when this page read the batch"]] : [["Made by", "The node does not know: it began at a later batch"]]} />
  </Panel></Show>;
}
export function OrdersOf(p: { of: Made; chain: Chain }) {
  return <Show when={p.chain.status()?.sealed}><Panel title="Sealed orders" side={<a href="#/network/sealed">View rounds</a>}>
    <Facts of={p.of.sealed ? [["Locked unread", count(p.of.sealed.locked)], ["Opened", count(p.of.sealed.opened)], ["Void", count(p.of.sealed.void)], ...(p.of.sealed.empty ? [["Held no action", count(p.of.sealed.empty)]] as Fact[] : [])] : [["Orders", "The node does not know"]]} />
    <Show when={p.of.sealed?.locked}><p class="fine">The node checked the vote that locked the batch and what the published keys made of each order.</p></Show>
  </Panel></Show>;
}

const BatchLink = (p: { seq: number }) => <a href={"#/network/batch/" + p.seq}>{count(p.seq)}</a>;
const Span = (p: { first: number; last: number }) => <><BatchLink seq={p.first} /><Show when={p.last !== p.first}> to <BatchLink seq={p.last} /></Show></>;

/** A folded proof appears on every batch it covers, but only once on this list. */
export function Provers(p: { chain: Chain; at: string }) {
  const { chain } = p, status = () => chain.status();
  const index = live<Home>(chain, () => "");
  const proofs = createMemo(() => {
    const m = new Map<string, Settled>();
    for (const batch of index.value()?.newest ?? []) {
      const s = batch.settled;
      if (s?.by === "proof") m.set(s.signature, s);
    }
    return [...m.values()];
  });
  const jobs = createMemo(() => proofJobs(status()));
  const shown = () => p.at ? jobs().filter(j => recordLink({ kind: "job", of: j }).href === "#/network/provers/" + p.at ||
    j.work?.provers.some(id => p.at === "peer/" + id)) : jobs();
  const settled = () => status()?.vault?.seq;
  const [example, setExample] = createSignal(false);
  return <>
    <div class="columns">
      <Panel title="Proving jobs" class="wide" side={<a href="#/docs/provers">Run a prover</a>}>
        <p class="note">{chain.runs().provers ? "This network accepts proofs from outside provers." : "This network does not advertise outside proving."}</p>
        <Show when={p.at}><p class="crumbs"><a href="#/network/provers">All jobs</a>
          {/^peer\/\d+$/.test(p.at) && "Prover " + p.at.slice(5)}</p></Show>
        <Show when={status()?.proving || status()?.to_prove} fallback={<p class="empty">This node does not report the sequencer’s job queue.</p>}>
          <Show when={shown().length} fallback={<p class="empty">{p.at ? "No matching job in the current queue." : "No jobs reported."}</p>}>
            <table class="stacks">
              <thead><tr><th scope="col">Job</th><th scope="col">Batches</th><th scope="col">Provers</th><th scope="col">Elapsed</th></tr></thead>
              <tbody><For each={shown()}>{j => <tr>
                <td data-name="Job"><RecordLink item={{ kind: "job", of: j }} /></td>
                <td data-name="Batches"><Span first={j.first} last={j.last} /></td>
                <td data-name="Provers"><For each={j.work?.provers} fallback={j.work ? "Unreported" : "Requested"}>
                  {(id, i) => <>{i() > 0 && ", "}<RecordLink item={{ kind: "prover", id }} /></>}
                </For></td>
                <td data-name="Elapsed">{j.work?.for_ms == null ? "–" : lasts(j.work.for_ms)}</td>
              </tr>}</For></tbody>
            </table>
          </Show>
        </Show>
      </Panel>
      <Panel title="Settlement" side={<a href="#/network/vault">Vault</a>}>
        <p>{status()?.settled_by === "committee" ? "The vault accepts committee signatures for settlement." : status()?.settled_by === "proof" ? "Solana checks a proof and signatures." : "Settlement method unavailable."}</p>
        <Facts of={[[status()?.settled_by === "proof" ? "Settled by proof through" : "Settled through",
          settled() === undefined ? "Unknown" : settled() === 0 ? "None yet" : <>Batch <BatchLink seq={settled()! - 1} /></>]]} />
        <Show when={status()?.together}>{t => <>
          <Facts of={[["Joined batches", count(t().joined)], ["Batches proved", count(t().proved)], ["Proofs", count(t().proofs)]]} />
          <Show when={t().root}>{r => <p>Root proof for batches <Span first={r().first} last={r().last} /> is {r().made ? "ready" : "pending"}.</p>}</Show>
        </>}</Show>
        <a href="#/docs/provers/when-more-batches-come-than-solana-takes-one-by-one">How batches share a proof</a>
      </Panel>
    </div>
    <h2 class="part">Recent settlement proofs</h2>
    <Show when={index.value()} fallback={<p class="empty" role="status">{index.error() ?? "Loading recent settlements…"}</p>}>
      <Show when={proofs().length} fallback={<p class="empty">No settlement proofs in the latest indexed batches.</p>}>
        <table class="stacks">
          <thead><tr><th scope="col">Batches</th><th scope="col">Settled</th><th scope="col" class="n">Proof size</th><th scope="col" class="n">Fees</th><th scope="col">On Solana</th></tr></thead>
          <tbody><For each={proofs()}>{proof => <tr>
            <td data-name="Batches"><Span first={proof.first} last={proof.seq} /></td>
            <td data-name="Settled"><When at={seconds(proof.at)} /></td>
            <td class="n" data-name="Proof size">{size(proof.proof_bytes)}</td>
            <td class="n" data-name="Fees">{sol(BigInt(proof.fees))}</td>
            <td data-name="On Solana"><Sent chain={chain} of={proof.signature} /></td>
          </tr>}</For></tbody>
        </table>
      </Show>
    </Show>
    <details class="settings" onToggle={e => setExample(e.currentTarget.open)}>
      <summary>Inspect a sample proof header</summary>
      <p class="fine">Change a bit in a sample header to see which check fails. Open a batch to inspect its own data.</p>
      <Show when={example()}><ByteFlipperVerifier initialKind="mosaic_gbf2" /></Show>
    </details>
    <Reference chain={chain} paths={["/status", "/explore"]}>
      <BookScope />
      <p>The job queue records requests and leases. Only the vault reports settlement.</p>
    </Reference>
  </>;
}
