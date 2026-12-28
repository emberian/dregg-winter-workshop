// SPDX-License-Identifier: AGPL-3.0-or-later
// Names under names: what a name's owner has in its record, and the receipts of look-ups, which anybody checks under a batch's header.
import { For, Match, Show, Switch, createResource, createSignal, onCleanup } from "solid-js";
import { address32 } from "../../wallet-ext/src/wire";
import { type CheckedReceipt, type Right, type Slot, type Written, childOf, isLabel, isSlotName, keeps, mask, rightsOf, why } from "../../wallet-ext/src/name-tree";
import type { Shown } from "../../wallet-ext/src/name-tree";
import type { Chain } from "../chain";
import { settledBy } from "../explorer";
import { base58, count, said } from "../format";
import type { Person } from "../lib/naming_book";
import { type Saved, drop, keep, receipts } from "../lib/receipts";
import type { Session } from "../session";
import { Copy, type Fact, Facts, Field, Go, Outcome, Panel, doing } from "../ui";

const LETS: [Right, string][] = [["pay", "Private payments"], ["chain", "Addresses on Solana and here"], ["agent", "Agents"], ["custody", "Custody"], ["mount", "Names below"], ["guard", "Guardians"]];
const lets = (m: string) => LETS.filter(([r]) => rightsOf(m).includes(r)).map(([, name]) => name.toLowerCase()).join(", ") || "nothing";

const named = (r: CheckedReceipt) => {
  const n = r.name, first = "handle" in n && !("origin" in n) ? n.handle : "path" in n ? n.owner + "/" + n.path : "origin" in n ? n.origin + "/" + n.handle : "";
  return first ? [first, ...r.path] : [];
};

/** What a path leads to besides where to pay: agents, custody, and the names below. */
export function Ports(p: { of: Person }) {
  const open = () => (p.of.place?.slots ?? []).filter(s => s.allowed !== "0" && (!p.of.end || JSON.stringify(s) === JSON.stringify(p.of.end)));
  const fact = (s: Slot): Fact[] => {
    switch (s.slot) {
      case "agent": return [["/agent", <a href={"#/apps/agent/" + base58(s.agent)}>Open the agent</a>]];
      case "custody": return [["/custody", <a href={"#/network/account/" + base58(s.charter)}>Open the custody account</a>]];
      case "mount": return [["/" + s.segment, <a href={"#/apps/names/" + encodeURIComponent(p.of.name + "/" + s.segment)}>@{p.of.name}/{s.segment}</a>]];
      default: return [];
    }
  };
  return <Show when={open().some(s => fact(s).length)}><Facts of={open().flatMap(fact)} /></Show>;
}

/** The record of a name of this wallet: who is under it, and what it opens. Each change is a new record that the owner signs, and the directory has it after a batch. */
export function Record(p: { chain: Chain; session: Session; name: string }) {
  const { session, chain, name } = p, ledger = session.ledger(), network = chain.network(), me = session.me();
  const route = session.view()?.network.node;
  let active = true;
  onCleanup(() => { active = false; });
  const scoped = /^[0-9a-f]{64}\//.test(name);
  const current = (batch?: string) => {
    if (!active || !network || network !== chain.network() || !me || me.address !== session.me()?.address ||
        session.ledger() !== ledger || route !== session.view()?.network.node || !session.view()?.names.includes(name))
      throw new Error("The wallet or network changed. Open the name again.");
    const head = chain.light();
    if (batch !== undefined && (!head || "error" in head || BigInt(batch) < BigInt(head.seq)))
      throw new Error("The directory is behind the checked ledger. Open the name again.");
  };
  const read = async () => {
    current();
    const r = await session.resolve(scoped ? { registered: name } : "@" + name);
    if (r.kind === "Ended") throw new Error(why(r.names, r.ended));
    if (r.kind !== "Lookup" || !r.of?.place || !r.of.receipt || r.of.name !== name || r.of.warning)
      throw new Error("This name has no record that can be changed here.");
    const { place, receipt, owner } = r.of;
    current(receipt.batch);
    const lease = session.view()?.activity.find(e => e.name === name && e.lease && e.status === "done")?.lease;
    const ours = scoped ? owner === name.slice(0, 64) : lease
      ? owner === lease.principalPin && place.key === lease.nameKey : place.solana === me?.publicKey;
    if (!ours || place.owner !== owner || place.mode !== (scoped ? 1 : 2) || place.sequence !== r.of.changes)
      throw new Error("The directory record no longer matches this wallet.");
    return { place, batch: receipt.batch };
  };
  const [got, { refetch, mutate }] = createResource(read);
  const [reviewError, setReviewError] = createSignal<string>();
  const slots = () => got.error || got.loading ? undefined : got()?.place.slots;
  const [segment, setSegment] = createSignal(""), [child, setChild] = createSignal(""), [allowed, setAllowed] = createSignal<Right[]>(["pay", "chain", "agent"]);
  const [agent, setAgent] = createSignal(""), [progress, setProgress] = createSignal("");
  /** Write the record again, with other slots. What it says is read anew first: a change made elsewhere is not undone. */
  const write = async (change: (now: Written[]) => Written[]) => {
    if (progress() || got.loading || got.error || !got()) throw new Error("Wait for the record to finish loading.");
    const prior = got()!.place;
    let reviewed = false;
    setProgress("Checking the record…");
    try {
      const { place, batch } = await read();
      if (place.owner !== prior.owner || place.key !== prior.key || place.sequence !== prior.sequence ||
          place.authority !== prior.authority || place.expiry !== prior.expiry)
        throw new Error("The record has changed. Open the name again to review it.");
      const slots = change(keeps(place)), q = scoped ? undefined : await ledger.wallet.directoryQuote?.();
      if (!scoped && !q) throw new Error("Open the embedded wallet to change a handle’s record.");
      current(batch);
      reviewed = true;
      setProgress("Waiting for a batch…");
      await session.act(l => l.takeName(scoped ? name.slice(65) : name, {
        mode: scoped ? "scoped_public" : "global_handle", slots, recordSeq: BigInt(place.sequence) + 1n, expiry: place.expiry,
        ...(q ? { evaluation: { automatic: true as const, committee: q.committee } } : {}),
      }));
      if (active) void refetch();
    } catch (error) {
      // A failed review leaves no editable copy of the old owner's record.
      if (active && !reviewed) { mutate(undefined); setReviewError(said(error)); }
      throw error;
    } finally { setProgress(""); }
  };
  const mount = doing(async () => {
    const name = segment().trim().toLowerCase(), of = childOf(child());
    if (!isLabel(name) || isSlotName(name)) throw new Error("A name below has 1 to 63 of a to z, 0 to 9 and -, and is none of pay, custody, agent, guard, sol, account and evm.");
    if (!allowed().length) throw new Error("Choose at least one thing that may be used through this name.");
    const had = slots()?.some(s => s.slot === "mount" && s.segment === name);
    await write(now => [...now.filter(s => !(s.slot === "mount" && s.segment === name)), { slot: "mount", segment: name, child: of.child, path: of.path, operations: mask(allowed()) }]);
    setSegment(""); setChild("");
    return `@${p.name}/${name} ${had ? "now leads to its new owner" : "is there"} once the batch settles.`;
  });
  const port = doing(async () => {
    const at = address32(agent()), known = p.chain.state()?.agents?.find(a => a.address === at);
    if (!known) throw new Error("No agent has this address on this network.");
    await write(now => [...now.filter(s => s.slot !== "agent"), { slot: "agent", agent: at, verifier: known.mind.digest.padEnd(100, "0"), operations: String((1n << 58n) - 1n) }]);
    setAgent("");
    return `@${p.name}/agent leads to it.`;
  });
  const custody = (address: string, key: string) => write(now => [...now.filter(s => s.slot !== "custody"), { slot: "custody", charter: address, digest: key.slice(0, 64) }]);
  const mounts = () => (slots() ?? []).filter(s => s.slot === "mount"), has = (k: Slot["slot"]) => slots()?.some(s => s.slot === k);
  return <Panel title={"Names under @" + p.name} note="You decide who has a name under yours, without asking anybody. Taking one out ends every name below it.">
    <Show when={got.loading}><p role="status">Checking the directory for @{name}…</p></Show>
    <Show when={reviewError()}><p class="outcome" data-is="failed" role="alert">{reviewError()}</p></Show>
    <Show when={got.error}><p class="outcome" data-is="failed" role="alert">{said(got.error)} <button type="button" class="text" onClick={() => void refetch()}>Try again</button></p></Show>
    <Show when={slots()}>
      <Show when={mounts().length} fallback={<p class="empty">Nobody has a name under this one.</p>}><ul class="rows"><For each={mounts()}>{m => {
        const remove = doing(async () => { await write(now => now.filter(s => !(s.slot === "mount" && s.segment === m.segment))); });
        return <li><strong>@{p.name}/{m.segment}</strong><div><small>Lets through {lets(m.operations)}</small>
          <details><summary>Owner</summary><Copy text={"@" + m.child + "/" + m.path} what="the owner path" /></details>
          <div class="actions"><button type="button" onClick={() => { setSegment(m.segment); setAllowed(rightsOf(m.operations)); setChild(""); }}>Change</button><Go of={remove} name="Remove" busy={progress() || "Signing…"} quiet /></div></div></li>;
      }}</For></ul></Show>
      <div class="form">
        <Field name="Name below" value={segment()} set={v => { setSegment(v); mount.clear(); }} placeholder="team" />
        <Field name="Owner path" value={child()} set={v => { setChild(v); mount.clear(); }} placeholder="@…/team" help="Whoever is to have it registers a path of their own, for example @me/team, and gives you the full path that the page then shows." />
        <fieldset><legend>May be used through this name</legend><For each={LETS}>{([right, name]) =>
          <label class="check"><input type="checkbox" checked={allowed().includes(right)} onChange={e => setAllowed(e.currentTarget.checked ? [...allowed(), right] : allowed().filter(r => r !== right))} /> {name}</label>}</For></fieldset>
        <Go of={mount} name={mounts().some(m => m.segment === segment().trim().toLowerCase()) ? "Lead it to this owner" : "Add the name"} busy={progress() || "Signing…"} disabled={!segment().trim() || !child().trim()} />
      </div>
      <details class="chapter"><summary>Agent and custody</summary>
        <div class="form">
          <Field name={has("agent") ? "Another agent’s address" : "An agent’s address"} value={agent()} set={v => { setAgent(v); port.clear(); }} help={"Anybody then finds it at @" + p.name + "/agent."} />
          <Go of={port} name="Name the agent" busy={progress() || "Signing…"} disabled={!agent().trim()} quiet />
        </div>
        <ul class="rows"><For each={session.wallets()} fallback={<li><small>Open a <a href="#/you/devices">wallet of three devices</a> to name it here.</small></li>}>{w => {
          const go = doing(() => custody(w.address, w.key));
          return <li><strong>{w.name}</strong><div class="actions"><Go of={go} name={"Name it @" + p.name + "/custody"} busy={progress() || "Signing…"} quiet /></div></li>;
        }}</For></ul>
      </details>
    </Show>
  </Panel>;
}

// --- Receipts ---

/** Keep the receipt of the look-up that a payment went by. Without one, or where the browser has no room, the payment is as good. */
export async function kept(chain: Chain, name: string, receipt: Shown | undefined, use: string, seq?: string): Promise<void> {
  const instance = chain.network()?.instance;
  if (receipt && instance) await keep({ instance, name, batch: receipt.batch, bytes: receipt.bytes, use, seq }).catch(() => {});
}

function save(name: string, bytes: Uint8Array) {
  const a = document.createElement("a");
  a.href = URL.createObjectURL(new Blob([bytes.slice()]));
  a.download = name.replace(/[^a-z0-9-]+/gi, "-") + ".receipt"; a.click();
  setTimeout(() => URL.revokeObjectURL(a.href), 1000);
}

type Read = { of: CheckedReceipt; settled: "solana" | "vault" | "waits"; signature?: string };

/** What a receipt shows. The header is the batch's as this browser checks it, and Solana is asked for the transaction that settled it. */
export function ReceiptView(p: { chain: Chain; session: Session; bytes: Uint8Array }) {
  const [read, { refetch }] = createResource(() => p.bytes, async (bytes): Promise<Read> => {
    // The batch that it is of is not taken from it before it checks: the module refuses a header of another batch.
    if (bytes.length < 48) throw new Error("This is not a receipt of a look-up.");
    const seq = Number(new DataView(bytes.buffer, bytes.byteOffset).getBigUint64(40, true));
    if (!Number.isSafeInteger(seq)) throw new Error("This is not a receipt of a look-up.");
    const b = await p.chain.batch(seq), of = await p.session.checkReceipt(b.raw.header_hex, bytes);
    if (of.header !== b.digest || of.instance !== p.chain.network()?.instance) throw new Error("The receipt is of another network.");
    const at = await fetch(p.chain.url() + "/explore/batch/" + seq, { cache: "no-store" }).then(r => r.json()).then(r => r.ok ?? r).catch(() => undefined), signature: string | undefined = at?.settled?.signature;
    if (signature && await settledBy(p.chain, signature, b.raw.header_hex, b.digest).catch(() => false) === true) return { of, settled: "solana", signature };
    return { of, settled: p.chain.settles(seq).done ? "vault" : "waits" };
  });
  const said_ = (r: CheckedReceipt): Fact[] => {
    const names = named(r), slot = r.slot ? "/" + r.slot : "", facts: Fact[] = [];
    facts.push(names.length ? ["Name", "@" + names.join("/") + slot] : ["Key of a secret name", <Copy text={"key" in r.name ? r.name.key : ""} what="the key" />]);
    if (r.place) {
      facts.push(["Owner", <Copy text={r.place.owner} what="the owner" />], ["Record", "number " + r.place.sequence]);
      if (r.place.solana) facts.push(["Solana", <Copy text={base58(r.place.solana)} what="the Solana address" />]);
      if (r.place.account) facts.push(["Solana²", <Copy text={base58(r.place.account)} what="the Solana² account" />]);
      if (r.slot && !r.end) facts.push(["At " + slot, "Nothing that this path leads to"]);
    }
    if (r.entry) facts.push(["Owner", <Copy text={r.entry.owner} what="the owner" />], ["Record", "number " + r.entry.sequence]);
    if (r.entry === null) facts.push(["Result", "No entry had this key"]);
    if (r.ended) facts.push(["Result", why(names, r.ended)]);
    return facts;
  };
  return <Switch>
    <Match when={read.error}><p class="outcome" data-is="failed" role="alert">{said(read.error)} <button type="button" class="text" onClick={() => void refetch()}>Try again</button></p></Match>
    <Match when={read.loading}><p>Checking the receipt under its batch…</p></Match>
    <Match when={read()}>{r => <div class="receipt" data-settled={r().settled}>
      <p><strong>{r().settled === "waits" ? "So it was in a batch that Solana has not settled yet." : "So it was."}</strong> After <a href={"#/network/batch/" + r().of.batch}>batch {count(BigInt(r().of.batch))}</a>, in the ledger’s own directory.</p>
      <Facts of={[...said_(r().of), ["Settled", r().settled === "solana" ? "Your browser read the settlement from Solana, and it names this batch"
        : r().settled === "vault" ? "The vault has gone past this batch. The transaction was not read" : "Not yet"]]} />
      <p class="fine">It says nothing of any other time. The name may have another owner, or none, by now. <a href="#/docs/privacy">What a receipt proves</a></p>
    </div>}</Match>
  </Switch>;
}

/** The receipts of this browser, and one that somebody handed over. */
export function Receipts(p: { chain: Chain; session: Session }) {
  const [mine, { refetch }] = createResource(() => p.chain.network()?.instance, receipts);
  const [shown, setShown] = createSignal<Uint8Array>();
  let picker: HTMLInputElement | undefined;
  const open = doing(async () => {
    const f = picker?.files?.[0];
    if (!f?.size || f.size > 24 << 20) throw new Error("Choose a receipt file.");
    setShown(new Uint8Array(await f.arrayBuffer()));
  });
  const row = (r: Saved) => <li><strong>{r.name.startsWith("@") ? r.name : "@" + r.name}</strong><div><span>{r.use}</span><small>Looked up after batch {r.batch}{r.seq ? <>, used in <a href={"#/network/batch/" + r.seq}>batch {r.seq}</a></> : ""}</small>
    <div class="actions"><button type="button" onClick={() => setShown(r.bytes)}>Check</button><button type="button" onClick={() => save(r.name, r.bytes)}>Save file</button>
      <button type="button" class="text" onClick={() => void drop(r.id).then(() => refetch())}>Delete</button></div></div></li>;
  return <>
    <h1>Name receipts</h1>
    <p>A receipt shows whom a name was of after one batch, or that it was nobody’s. Anybody checks it with that batch’s header.</p>
    <div class="columns">
      <Panel title="Check a receipt">
        <div class="form"><label class="field"><span>Receipt file</span><input type="file" ref={picker} onChange={() => void open.start()} /></label><Outcome of={open} /></div>
        <Show when={shown()} keyed>{b => <ReceiptView chain={p.chain} session={p.session} bytes={b} />}</Show>
      </Panel>
      <Panel title="Your receipts" note="Kept in this browser with the payments they were for. Each has the name in it.">
        <Show when={mine()?.length} fallback={<p class="empty">Pay somebody by name to have one.</p>}><ul class="rows"><For each={mine()}>{row}</For></ul></Show>
      </Panel>
    </div>
  </>;
}
