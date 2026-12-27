// SPDX-License-Identifier: AGPL-3.0-or-later
// One batch, and one transaction in it. What it did this browser reads out of the batch's own data, which it checks first; how it settled the index says, and
// this browser asks Solana whether the settlement that it names is of this header.
import { For, Match, Show, Switch, createMemo, createResource } from "solid-js";
import type { Item, Step } from "../../batch";
import type { Chain, Checked } from "../../chain";
import { type BatchAt, type OnSolana, between, live, settledBy } from "../../explorer";
import { about, count, lasts, ms, round, said, size, some, sol } from "../../format";
import { Copy, type Fact, Facts, Panel, ProvenanceFooter, StageStepper, TheoremChip } from "../../ui";
import { MadeBy, OrdersOf } from "../producers";
import { Above, Key, Lines, Reference, Sent, Told, When, Who, seconds } from "./parts";
import { took } from "./batches";

const PARTS: Record<OnSolana["part"], string> = { open: "Open the check", write: "Write a piece of the proof", check: "Check the proof", tell: "Match deposits and withdrawals", settle: "Settle", close: "Close the check" };

/** A batch as this browser has checked it, and as the index knows its way to Solana. */
function both(chain: Chain, seq: () => number | undefined) {
  const [got, { refetch }] = createResource(() => { const n = seq(); return n !== undefined && chain.network() && n < Number(chain.state()?.batches ?? 0) ? n + (chain.settles(n).done ? " settled" : " waits") : undefined; }, of => chain.batch(parseInt(of)));
  return { got, retry: () => void refetch(), at: live<BatchAt>(chain, () => seq() === undefined ? undefined : "/batch/" + seq()) };
}

/** What the index adds to the items of a batch: the deposits' transactions on Solana, and the payouts'. */
function links(chain: Chain, b: Checked, at: BatchAt | undefined) {
  const items = b.steps.flatMap(s => s.items), into = items.filter(i => i.is === "deposit" || i.is === "arrival" || i.is === "call" || i.is === "returned" || i.is === "tokens" || i.is === "brought"), out = items.filter(i => i.is === "exit" || i.is === "drawn" || i.is === "returned" || i.is === "tokens" || i.is === "sent");
  return {
    from: (i: Item) => { const e = at?.entries[into.indexOf(i as never)]; return e && <>, <Sent chain={chain} of={e.signature}>paid in</Sent> by <Above chain={chain} of={e.from} /></>; },
    paid: (i: Item) => { const x = at?.exits[out.indexOf(i as never)]; return x?.paid ? <>, <Sent chain={chain} of={x.paid.signature}>paid out</Sent></> : at && <span class="waits">, {at.settled ? "not collected yet: anybody can have Solana pay it" : chain.settles(b.seq).done ? "payable on Solana since this batch settled" : "paid once this batch settles"}</span>; },
  };
}

function Settlement(p: { chain: Chain; b: Checked; at: BatchAt }) {
  const { chain } = p, s = () => p.at.settled;
  const [same] = createResource(() => s()?.signature, sig => settledBy(chain, sig, p.b.raw.header_hex, p.b.digest));
  const since = (slot: number) => p.at.made_slot === null ? undefined : between(p.at.made_slot, slot, p.at.slot_ms);
  const rows = (part: OnSolana["part"]) => p.at.solana.filter(r => r.part === part && !r.failed), units = (l: OnSolana[]) => l.reduce((n, r) => n + r.units, 0);
  const last = (l: OnSolana[]) => l.reduce((n, r) => Math.max(n, r.slot), 0), after = (slot: number) => { const t = since(slot); return t === undefined ? "" : "+" + lasts(t); };
  const paid = () => p.at.exits.filter(x => x.paid), Step = (x: { at?: string | undefined; name: string; children: any }) => <li><span class="n">{x.at}</span><b>{x.name}</b><span>{x.children}</span></li>;
  return <Panel title="How it settled" side={<a href="#/network/vault">View vault</a>}>
    <ol class="stages">
      <Step at="0 s" name="Made"><Show when={p.at.made_at} fallback="Signed by ">{at => <><When at={at()} chain={chain} slot={p.at.made_slot} slotMs={p.at.slot_ms} />, signed by </>}</Show>{p.b.signers} of {some(p.at.members, chain.producers() ? "producer" : "committee member")}</Step>
      <Show when={s()} fallback={<Show when={chain.settles(p.b.seq).done} fallback={<Step name="Waiting">Solana takes batches in order: {about(chain.settles(p.b.seq).seconds)} to go</Step>}><Step name="Settled">The vault has settled this batch. The index has no settlement transaction yet.</Step></Show>}>{s => <>
        <Show when={s().by === "proof"}>
          <Step at={after(s().first_slot)} name="Proof written">{size(s().proof_bytes)} in {some(rows("write").length, "transaction")}</Step>
          <Step at={after(last(rows("check")))} name="Proof checked">{round(units(rows("check")))} compute units in {some(rows("check").length, "transaction")}</Step></Show>
        <Show when={s().by === "run"}><Step at={after(last(rows("check")))} name="Run on Solana">Solana ran the batch itself, in {some(rows("check").length, "transaction")}</Step></Show>
        <Show when={s().seq > s().first}><Step name="Proved together">One proof of the proofs of batches <a href={"#/network/batch/" + s().first}>{count(s().first)}</a> to <a href={"#/network/batch/" + s().seq}>{count(s().seq)}</a>, which settled at once</Step></Show>
        <Step at={after(s().slot)} name="Settled"><Sent chain={chain} of={s().signature} /> in slot {count(s().slot)}, <When at={seconds(s().at)} chain={chain} slot={s().slot} slotMs={p.at.slot_ms} />
          <small class="under"><Switch fallback="Your browser is asking Solana for this transaction…"><Match when={same.error}>Your browser could not ask Solana: {said(same.error)}</Match><Match when={same() === true}>Your browser read it from Solana: it succeeded, and names this batch.</Match><Match when={same() === false}><span data-tone="bad">Solana does not have this transaction with this batch.</span></Match></Switch></small></Step>
        <Show when={p.at.exits.length}><Step at={paid().length ? after(last(paid().map(x => x.paid as never))) : undefined} name="Paid out">{paid().length} of {some(p.at.exits.length, "withdrawal")}</Step></Show></>}</Show>
    </ol>
    <Show when={s()}>{s => <Facts of={[["Settled by", <Above chain={chain} of={s().settler} />], ["Cost", `${sol(BigInt(s().fees))} in fees, ${round(s().units)} compute units` + (s().seq > s().first ? `, for ${some(s().seq - s().first + 1, "batch", "batches")}` : "")],
      ...(s().key ? [["Proof's key", <><Key of={s().key_digest!} what="the key's digest" />, held at <Above chain={chain} of={s().key!} /></>]] as Fact[] : [])]} />}</Show>
    <Show when={s()?.by === "proof"}><p class="fine">The settler pays for verification. <a href="#/network/provers">View batch proofs</a></p></Show>
    <Show when={s()?.by === "word"}><p class="fine">The vault accepted <a href="#/network/participants">committee signatures</a> for this batch.</p></Show>
    <Show when={p.at.solana.length > 1}><details class="settings"><summary>All {some(p.at.solana.length, "transaction")} on Solana</summary>
      <div class="scroll tall"><table class="stacks"><thead><tr><th scope="col">Slot</th><th scope="col">Action</th><th scope="col" class="n">Units</th><th scope="col">Transaction</th></tr></thead>
        <tbody><For each={p.at.solana}>{r => <tr><td data-name="Slot">{count(r.slot)}</td><td data-name="Action">{PARTS[r.part]}{r.failed && ", failed"}</td><td class="n" data-name="Units">{count(r.units)}</td><td data-name="Transaction"><Sent chain={chain} of={r.signature} /></td></tr>}</For></tbody></table></div></details></Show>
  </Panel>;
}

function Statement(p: { chain: Chain; b: Checked; at: BatchAt | undefined }) {
  const h = () => p.b.header, proved = () => p.chain.status()?.settled_by === "proof", taken = () => p.at?.entries.length;
  return <Panel title={proved() ? "What the proof says" : "What the members signed"} note={"These transactions link the two state roots." + (proved() ? "" : " This network relies on committee signatures.")}>
    <Facts of={[["State before", <Key of={h().prevState} what="the state's root" />], ["State after", <Key of={h().postState} what="the state's root" />], ["Data", <><Copy text={h().zoda} what="the 144-byte commitment" head={8} tail={6} /> commits to {size(p.b.raw.data_hex.length / 2)}</>],
      ["Solana queue", <>{taken() !== undefined && <>{some(taken()!, "entry", "entries")} in this batch, </>}{count(h().inbox)} total</>], ["Withdrawals", <>{sol(h().exitsTotal)}{h().exitsTotal ? <>, by <Key of={h().exitsRoot} what="the withdrawals' root" /></> : ""}</>], ["Committee's epoch", h().epoch.toString()]] as Fact[]} />
  </Panel>;
}

const Trail = (p: { chain: Chain; seq: number }) => <p class="crumbs"><a href="#/network/batches">All batches</a><Show when={p.seq > 0}><a href={"#/network/batch/" + (p.seq - 1)}>Batch {count(p.seq - 1)}</a></Show><Show when={p.seq + 1 < Number(p.chain.state()?.batches ?? 0)}><a href={"#/network/batch/" + (p.seq + 1)}>Batch {count(p.seq + 1)}</a></Show></p>;

/** The tape identifies accounts. A type or a name is supplied by the current directory. */
function BatchAccounts(p: { b: Checked }) {
  const accounts = createMemo(() => {
    const addresses = new Set<string>();
    for (const step of p.b.steps) for (const item of step.items) {
      if ("account" in item && item.account) addresses.add(item.account);
      if (item.is === "deposit") addresses.add(item.to);
    }
    return [...addresses];
  });
  return <Show when={accounts().length}>
    <Panel title="Accounts in this batch" side={<small>{count(accounts().length)}</small>}>
      <div class="related batch-accounts"><For each={accounts()}>{address => <span class="relation"><Who of={address} /></span>}</For></div>
    </Panel>
  </Show>;
}

export function Batch(p: { chain: Chain; seq: number }) {
  const { chain } = p, { got, at, retry } = both(chain, () => p.seq), pool = () => chain.state()?.of?.asset ?? null;
  const time = () => { const a = at.value(); return a && took(a, a.slot_ms); };
  return <>
    <Trail chain={chain} seq={p.seq} />
    <h1>Batch {count(p.seq)}</h1>
    <Show when={p.seq < Number(chain.state()?.batches ?? 0)} fallback={<p class="empty">There is no batch {count(p.seq)} yet. <a href="#/network/batches">View available batches</a></p>}>
    <Show when={!got.error} fallback={<p class="banner" role="alert">Could not verify this batch. {said(got.error)}{" "}<button class="text" type="button" onClick={retry}>Retry</button></p>}><Show when={got.latest?.seq === p.seq && got.latest} fallback={<p class="empty wait" role="status">Reading and checking it…</p>}>{b => { const l = () => links(chain, b(), at.value()); return <>
      <StageStepper label="Batch progress" stages={[
        { name: "Signed", done: true, detail: some(b().signers, "signature") },
        { name: "Checked here", done: true, detail: "Your browser checked its signatures and all " + size(b().raw.data_hex.length / 2) + " of data in " + ms(b().ms) + "." },
        { name: chain.settles(p.seq).done ? "Settled on Solana" : "Awaiting settlement", done: chain.settles(p.seq).done,
          detail: chain.settles(p.seq).done ? time() !== undefined ? lasts(time()!) + " after creation" : "Recorded by the vault" : about(chain.settles(p.seq).seconds) + " left" },
      ]} />
      <div class="columns">
        <div class="stack wide"><Panel title="What happened" note="Action labels are inferred from the batch and the current object directory."><For each={b().steps.filter(s => s.items.length)} fallback={<p class="empty">No transactions. The batch only moved the network's clock.</p>}>{s => <div class="step">
          <Show when={s.digest}>{d => <p class="told"><Told chain={chain} step={s} pool={pool()} /> <a class="who" href={"#/network/tx/" + d()}>{d().slice(0, 8)}…</a></p>}</Show><Lines chain={chain} step={s} pool={pool()} {...l()} /></div>}</For></Panel>
        <Show when={at.value()} fallback={<Show when={at.error()}>{e => <p class="notice">How it settled is not known here. {e()}</p>}</Show>}>{a => <Settlement chain={chain} b={b()} at={a()} />}</Show></div>
        <div class="stack"><BatchAccounts b={b()} /><Statement chain={chain} b={b()} at={at.value()} /><MadeBy of={b().raw} chain={chain} /><OrdersOf of={b().raw} chain={chain} /></div>
      </div></>; }}</Show></Show>
      <ProvenanceFooter paths={["/light/batch/" + p.seq, "/explore/batch/" + p.seq]}>
        <p>An accepted run of the batch program follows the ledger rules between its input and output roots. <a href="#/docs/architecture/what-is-proved">Scope of the proof</a></p>
        <TheoremChip name="SolanaSquared.Book.settles" path="panzk/lean/PanZk/Zkvm/SolanaSquaredBook/Sound.lean" />
      </ProvenanceFooter>
    </Show>
  </>;
}

/** A transaction, by its digest. */
export function Transaction(p: { chain: Chain; digest: string }) {
  const { chain } = p, where = live<{ found: { is: string; seq: number } | null }>(chain, () => "/find/" + p.digest), seq = () => { const f = where.value()?.found; return f?.is === "transaction" ? f.seq : undefined; };
  const { got, at, retry } = both(chain, seq), pool = () => chain.state()?.of?.asset ?? null, step = (): Step | undefined => got.error ? undefined : got.latest?.steps.find(s => s.digest === p.digest), s = () => at.value()?.settled;
  return <>
    <Show when={seq() !== undefined}><p class="crumbs"><a href={"#/network/batch/" + seq()}>Batch {count(seq()!)}</a></p></Show>
    <h1>Transaction</h1>
    <p class="address-line"><Copy text={p.digest} what="the transaction digest" head={12} tail={8} /></p>
    <Switch fallback={<p class="empty wait" role="status">Looking for it…</p>}>
      <Match when={got.error}><p class="banner" role="alert">Could not verify this batch. {said(got.error)}{" "}<button class="text" type="button" onClick={retry}>Retry</button></p></Match>
      <Match when={where.error()}>{e => <p class="banner" role="alert">{e()}</p>}</Match>
      <Match when={where.value() && seq() === undefined}><p class="empty">Transaction not found. A recent transaction may take a few seconds to appear.</p></Match>
      <Match when={got.latest && got.latest.seq === seq() && !step()}><p class="banner" role="alert">The indexed batch does not contain this transaction. <a href="#/network/node">Check node</a></p></Match>
      <Match when={step()}>{x => <><p class="lead"><Told chain={chain} step={x()} pool={pool()} />.</p>
        <div class="columns"><Panel title="What it did" class="wide"><Lines chain={chain} step={x()} pool={pool()} {...links(chain, got.latest!, at.value())} /></Panel>
          <Panel title="Settlement"><Facts of={[["Status", chain.settles(seq()!).done ? "Settled on Solana" : "Pending settlement", chain.settles(seq()!).done ? "good" : undefined], ["Made", <When at={at.value()?.made_at} chain={chain} slot={at.value()?.made_slot} slotMs={at.value()?.slot_ms} />],
            ["Batch", <a href={"#/network/batch/" + seq()}>{count(seq()!)}</a>], ...(s() ? [["Settled by", <Sent chain={chain} of={s()!.signature} />]] : [])] as Fact[]} />
            <p class="fine">Your browser found it in the batch's data, which it checked against the signatures.</p></Panel></div></>}</Match>
    </Switch>
    <Reference chain={chain} paths={["/explore/find/" + p.digest, ...(seq() !== undefined ? ["/light/batch/" + seq()] : [])]} />
  </>;
}
