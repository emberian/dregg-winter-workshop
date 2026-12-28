// SPDX-License-Identifier: AGPL-3.0-or-later
// Names under names: what a name's owner has in its record, and the receipts of look-ups, which anybody checks under a batch's header.
import { For, Match, Show, Switch, createResource, createSignal, onCleanup } from "solid-js";
import { address32 } from "../../wallet-ext/src/wire";
import { type CheckedReceipt, type Place, type Right, type Slot, type Written, childOf, isLabel, isSlotName, keeps, mask, rightsOf, why } from "../../wallet-ext/src/name-tree";
import type { Shown } from "../../wallet-ext/src/name-tree";
import type { Chain } from "../chain";
import { settledBy } from "../explorer";
import { base58, count, said } from "../format";
import { type Reading, checkNameReceipt, compareNames, current, destinations, lookAgain, publicQuestion, receiptAgent } from "../lib/name_comparison";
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
  const write = async (change: (now: Written[]) => Written[], verify?: (now: Place) => boolean) => {
    if (progress() || got.loading || got.error || !got()) throw new Error("Wait for the record to finish loading.");
    const prior = got()!.place;
    let reviewed = false;
    setProgress("Checking the record…");
    try {
      const { place, batch } = await read();
      // Updates replace the same sealed row, even when the directory clock
      // and next unused index have both advanced since registration.
      if (place.slotIndex === undefined || !/^(0|[1-9][0-9]{0,19})$/.test(place.slotIndex) || BigInt(place.slotIndex) >= 1n << 64n)
        throw new Error("The directory reader did not verify this record’s slot. Refresh the site before editing.");
      if (place.slotIndex !== prior.slotIndex || place.owner !== prior.owner || place.key !== prior.key || place.sequence !== prior.sequence ||
          place.authority !== prior.authority || place.expiry !== prior.expiry)
        throw new Error("The record has changed. Open the name again to review it.");
      const slot = place.slotIndex, slots = change(keeps(place)), q = scoped ? undefined : await ledger.wallet.directoryQuote?.();
      if (!scoped && !q) throw new Error("Open the embedded wallet to change a handle’s record.");
      current(batch);
      reviewed = true;
      setProgress("Waiting for a batch…");
      await session.act(l => l.takeName(scoped ? name.slice(65) : name, {
        mode: scoped ? "scoped_public" : "global_handle", slots, slot, recordSeq: BigInt(place.sequence) + 1n, expiry: place.expiry,
        ...(q ? { evaluation: { automatic: true as const, committee: q.committee } } : {}),
      }));
      if (active && verify) {
        setProgress("Checking the updated record…");
        const next = await refetch();
        if (!active) return;
        if (!next || next.place.slotIndex !== place.slotIndex || next.place.key !== place.key ||
            next.place.owner !== place.owner || BigInt(next.place.sequence) !== BigInt(place.sequence) + 1n || !verify(next.place))
          throw new Error("Update submitted. Open the record again to check the agent before sharing the name.");
      } else if (active) void refetch();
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
    const verifier = known.mind.digest.padEnd(100, "0"), operations = String((1n << 58n) - 1n);
    await write(now => [...now.filter(s => s.slot !== "agent"), { slot: "agent", agent: at, verifier, operations }],
      after => after.slots.some(s => s.slot === "agent" && s.agent === at && s.verifier === verifier &&
        s.operations === operations && s.allowed === operations));
    setAgent("");
    return `@${p.name}/agent leads to it.`;
  });
  const custody = (address: string, key: string) => write(now => [...now.filter(s => s.slot !== "custody"), { slot: "custody", charter: address, digest: key.slice(0, 64) }]);
  const mounts = () => (slots() ?? []).filter(s => s.slot === "mount"), has = (k: Slot["slot"]) => slots()?.some(s => s.slot === k);
  return <Panel title={"Names under @" + p.name} note="You decide who has a name under yours, without asking anybody. Taking one out ends every name below it.">
    {/* The form inside the disclosure disappears while the new record opens. */}
    <Outcome of={port} />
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
          <Go of={port} name="Name the agent" busy={progress() || "Signing…"} disabled={!agent().trim()} quiet children={false} />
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

type Read = Reading & { transaction: boolean };

/** Only the site's configured node and RPC can supply settlement evidence.
 * A vault cursor is weaker than having read the actual transaction. */
async function settlement(chain: Chain, r: Reading): Promise<Read> {
  const at = await fetch(r.url + "/explore/batch/" + r.seq, { cache: "no-store" })
    .then(res => res.json()).then(value => value.ok ?? value).catch(() => undefined);
  const signature = at?.settled?.signature;
  const transaction = r.valid() && typeof signature === "string" &&
    await settledBy(chain, signature, r.header, r.of.header).catch(() => false);
  if (!r.valid()) throw new Error("The network changed. Open the receipt again.");
  return { ...r, transaction };
}

const settled = (chain: Chain, r: Read) => r.transaction ? "solana" : chain.settles(r.seq).done ? "vault" : "waits";
const settlementFact = (chain: Chain, r: Read): Fact => ["Settlement", r.transaction ? "Your browser read the settlement from Solana, and it names this batch"
  : chain.settles(r.seq).done ? "The vault has gone past this batch. The transaction was not read" : "Pending or unconfirmed · " + chain.settles(r.seq).progress];
const batchLink = (r: Read) => <a href={"#/network/batch/" + r.of.batch}>batch {count(BigInt(r.of.batch))}</a>;
const copied = (name: string, value: string): Fact => [name, <Copy text={value} what={name.toLowerCase()} />];

function slotFacts(s: Slot): Fact[] {
  switch (s.slot) {
    case "agent": return [copied("Agent", base58(s.agent)), copied("Agent verifier", s.verifier), ["Agent operations", s.operations], ["Allowed operations", s.allowed]];
    case "chain": return [copied(s.chain === "501" && s.scheme === "1" ? "Solana" : s.chain === "501" && s.scheme === "2" ? "Solana²" : "Chain " + s.chain + " · scheme " + s.scheme,
      s.chain === "501" ? base58(s.address) : s.address), copied("Address verifier", s.verifier)];
    case "pay": return [copied("Payment address", s.address), copied("Detection tag", s.detectionTag), copied("Pool", s.pool)];
    case "custody": return [copied("Custody", base58(s.charter)), copied("Charter digest", s.digest)];
    case "guard": return [copied("Guardian commitment", s.commitment)];
    case "mount": return [copied("/" + s.segment, "@" + s.child + "/" + s.path), ["Granted rights", lets(s.operations) + " (" + s.operations + ")"]];
  }
}

/** Show the selected endpoint only. A denied /agent must never be illustrated
 * by the (possibly still present) agent in the record or another allowed slot. */
function evidence(r: CheckedReceipt): Fact[] {
  const facts: Fact[] = [], names = named(r);
  if (r.place) {
    const p = r.place;
    facts.push(copied("Owner", p.owner), ["Record", "number " + p.sequence], copied("Record key", p.key), ["Lease expiry", p.expiry]);
    if (r.path.length) facts.push(["Path rights", lets(p.authority) + " (" + p.authority + ")"]);
    const shown = destinations(r);
    if (!shown.length) facts.push([r.slot ? "At /" + r.slot : "Destinations", "Missing or not permitted through this path"]);
    facts.push(...shown.flatMap(slotFacts));
    if (r.mounts?.length) facts.push(["Path", <details><summary>Checked delegations</summary>
      <For each={r.mounts}>{m => <div><strong>/{m.segment}</strong>
        <Facts of={[copied("Parent owner", m.owner), ["Parent record", m.sequence], copied("Parent key", m.key), ["Parent expiry", m.expiry],
          copied("Child", "@" + m.child + "/" + m.path), ["Parent rights", m.authority], ["Granted rights", lets(m.operations) + " (" + m.operations + ")"]]} />
      </div>}</For></details>]);
  }
  if (r.entry) facts.push(copied("Owner", r.entry.owner), ["Record", "number " + r.entry.sequence]);
  if (r.entry === null) facts.push(["Result", "No entry had this key"]);
  if (r.ended) facts.push(["Result", why(names, r.ended)]);
  return facts;
}

const verdict = {
  same: "Same destination and effective rights.",
  changed: "The name or its permissions changed.",
  lost: "This path no longer leads to the old destination.",
  absent: "No destination at either check.",
  found: "The name now leads to a destination.",
};

function Compare(p: { chain: Chain; session: Session; then: Read }) {
  const { chain, session, then } = p;
  const [answer, setAnswer] = createSignal<Read>();
  const life = new AbortController();
  onCleanup(() => life.abort());
  const lookup = doing(async () => {
    setAnswer(undefined);
    const wallet = session.me();
    const now = await settlement(chain, await lookAgain(chain, session, then, life.signal));
    current(chain, then, now);
    if (wallet !== session.me()) throw new Error("The wallet changed. Look up the name again.");
    setAnswer(now);
  });
  const fresh = (r: Read) => {
    try { current(chain, then, r); return true; } catch { return false; }
  };
  return <div class="chapter">
    <h3>Where does this name lead now?</h3>
    <p class="fine">A new directory lookup ignores saved contacts. The node can see when you look. This sends no payment and saves no contact.</p>
    <Go of={lookup} name="Look up now" busy="Checking the current directory…" />
    <Show when={answer()} keyed>{now => {
      const diff = compareNames(then.of, now.of);
      return <Show when={fresh(now)} fallback={<p role="status">The ledger moved since {batchLink(now)}. Look up the name again.</p>}>
        <div data-comparison={diff.kind} data-mounts={diff.mounts} data-settled={settled(chain, now)}>
          <p role="status"><strong>{verdict[diff.kind]}</strong> Checked after {batchLink(now)}.</p>
          <Show when={settled(chain, now) === "waits"}><p role="status">Pending settlement. Solana has not confirmed this result here.</p></Show>
          <Show when={diff.mounts === "unavailable"}><p>Only the effective path rights are available. Individual delegations could not be compared.</p></Show>
          <For each={diff.changes}>{change => <p>{change}</p>}</For>
          <Facts of={[...evidence(now.of), settlementFact(chain, now)]} />
          <Show when={diff.kind === "same" && diff.mounts !== "unavailable" && now.of.end?.slot === "agent" && settled(chain, now) !== "waits"}>
            <a href="#/apps/named-agent">Enter the name again to review the agent</a>
          </Show>
        </div>
      </Show>;
    }}</Show>
  </div>;
}

/** A historical check never issues a directory query, even for a public name. */
export function ReceiptView(p: { chain: Chain; session: Session; bytes: Uint8Array }) {
  let active = true;
  onCleanup(() => { active = false; });
  const [read, { refetch }] = createResource(() => p.bytes, async bytes =>
    settlement(p.chain, await checkNameReceipt(p.chain, p.session, bytes, () => active && bytes === p.bytes)));
  return <Switch>
    <Match when={read.error}><p class="outcome" data-is="failed" role="alert">{said(read.error)} <button type="button" class="text" onClick={() => void refetch()}>Try again</button></p></Match>
    <Match when={read.loading}><p>Checking the receipt under its batch…</p></Match>
    <Match when={read()} keyed>{r => {
      const names = named(r.of), slot = r.of.slot ? "/" + r.of.slot : "";
      const name: Fact = names.length ? ["Name", "@" + names.join("/") + slot] : copied("Key of a secret name", "key" in r.of.name ? r.of.name.key : "");
      return <Show when={r.valid()} fallback={<p role="alert">The network changed. Check the receipt again.</p>}>
        <div class="receipt" data-settled={settled(p.chain, r)}>
          <p><strong>{settled(p.chain, r) === "waits" ? "Pending settlement." : "So it was."}</strong> After {batchLink(r)}, in the ledger’s own directory.</p>
          <Facts of={[name, ...evidence(r.of), settlementFact(p.chain, r)]} />
          <p class="fine">This receipt describes one batch. <a href="#/docs/privacy">What a receipt proves</a></p>
          <Show when={settled(p.chain, r) !== "waits" && receiptAgent(r.of)}>{address =>
            <p><a href={"#/apps/agent/" + base58(address())}>Open the original agent to check for payments</a>.
              {" "}This opens the address from this batch even if the name changed. The receipt alone cannot tell you whether a letter arrived or a payment is due.</p>
          }</Show>
          <Show when={publicQuestion(r.of)} fallback={<p>Only public handles and owner paths can be looked up here. No name was queried.</p>}>
            <Compare chain={p.chain} session={p.session} then={r} />
          </Show>
        </div>
      </Show>;
    }}</Match>
  </Switch>;
}

/** The receipts of this browser, and one that somebody handed over. */
export function Receipts(p: { chain: Chain; session: Session }) {
  const [mine, { refetch }] = createResource(() => p.chain.network()?.instance, receipts);
  const [shown, setShown] = createSignal<Uint8Array>();
  const [fileError, setFileError] = createSignal("");
  let selection = 0;
  onCleanup(() => { ++selection; });
  const choose = (bytes?: Uint8Array) => {
    setShown(bytes);
    setFileError("");
    return ++selection;
  };
  const open = async (f?: File) => {
    const mine = choose(), network = p.chain.network();
    if (!f?.size || f.size > 24 << 20) { setFileError("Choose a receipt file."); return; }
    try {
      const bytes = new Uint8Array(await f.arrayBuffer());
      if (mine !== selection) return;
      if (network !== p.chain.network()) throw new Error("The network changed. Choose the receipt again.");
      setShown(bytes);
    } catch (e) { if (mine === selection) setFileError(said(e)); }
  };
  const row = (r: Saved) => <li><strong>{r.name.startsWith("@") ? r.name : "@" + r.name}</strong><div><span>{r.use}</span><small>Looked up after batch {r.batch}{r.seq ? <>, used in <a href={"#/network/batch/" + r.seq}>batch {r.seq}</a></> : ""}</small>
    <div class="actions"><button type="button" onClick={() => choose(r.bytes.slice())}>Check</button><button type="button" onClick={() => save(r.name, r.bytes)}>Save file</button>
      <button type="button" class="text" onClick={() => void drop(r.id).then(() => refetch())}>Delete</button></div></div></li>;
  return <>
    <h1>Name receipts</h1>
    <p>A receipt shows whom a name was of after one batch, or that it was nobody’s. Anybody checks it with that batch’s header.</p>
    <div class="columns">
      <Panel title="Check a receipt">
        <div class="form"><label class="field"><span>Receipt file</span><input type="file" onChange={e => { void open(e.currentTarget.files?.[0]); e.currentTarget.value = ""; }} /></label>
          <Show when={fileError()}><p role="alert">{fileError()}</p></Show></div>
        <Show when={shown()} keyed>{b => <ReceiptView chain={p.chain} session={p.session} bytes={b} />}</Show>
      </Panel>
      <Panel title="Your receipts" note="This browser keeps the name used for each payment or letter. Choose Check to see where it led.">
        <Show when={mine()?.length} fallback={<p class="empty">Pay or write to an agent by name to keep a receipt here.</p>}><ul class="rows"><For each={mine()}>{row}</For></ul></Show>
      </Panel>
    </div>
  </>;
}
