// SPDX-License-Identifier: AGPL-3.0-or-later
// Names: looking somebody up, paying them by theirs, taking one, and what the user calls people. Who a name is of is looked up in this page against the certified ledger.
import { For, type JSX, Match, Show, Switch, createResource, createSignal, onCleanup, onMount } from "solid-js";
import { ed25519 } from "@noble/curves/ed25519.js";
import { turboshake256 } from "@noble/hashes/sha3-addons.js";
import { concat, hex, unhex } from "../../wallet-ext/src/wire";
import { Node, behindRelays } from "../../wallet-ext/src/node";
import { type Letter, namedV2 } from "../../wallet-ext/src/ledger";
import type { Enqueued, LeaseUpload } from "../../wallet-ext/src/custody";
import type { DirectoryQuote } from "../../wallet-ext/src/name-registration";
import type { Chain } from "../chain";
import { base58, count, said, size, sol, units } from "../format";
import { directory, directoryWrite, objectHref } from "../objects";
import { registrations } from "../lib/naming_status";
import { ShadowError } from "../lib/naming_client";
import type { Exchange, ExchangeResult, Start } from "../lib/naming_v2";
import type { Lookup } from "../lib/naming_book";
import { parseNameLocator } from "../lib/zooko_resolver";
import type { Session } from "../session";
import { Copy, type Doing, type Fact, Facts, Field, Go, Lenses, Outcome, Panel, Tabs, bad, doing, good } from "../ui";

// Refresh the contact list when a name is saved, even if the wallet address is unchanged.
const [contactRevision, bumpContacts] = createSignal(0);

/** What the user sees of whoever has a name, before anything is paid. */
export type Somebody = NonNullable<Awaited<ReturnType<Session["find"]>>>;
export function Who(p: { session: Session; of: Somebody; changed: () => void; destination?: "solana" | "payment" | "directory" }) {
  const [petname, setPetname] = createSignal("");
  const save = doing(async () => { await p.session.save(petname().trim() || p.of.name, p.of); setPetname(""); bumpContacts(n => n + 1); p.changed(); });
  const addresses = (): Fact[] => {
    const facts: Fact[] = [], { account, solana } = p.of;
    if (p.of.via === "EdgeName") facts.push(["Found by", "Self-chosen label. Check the public handle."]);
    if (p.of.via === "LocalPetname") facts.push(["Found by", "Private contact name"]);
    if (p.of.slot === "pay") facts.push(["/pay", p.of.payment ? "Payment address verified" : "No payment address"]);
    if (!p.of.slot && p.destination !== "solana") facts.push(["Solana²", account ? <Copy text={base58(account)} what="the Solana² account" /> : "No account"]);
    if (p.of.slot !== "pay" && (p.destination === "solana" || p.destination === "directory"))
      facts.push(["Solana", solana ? <Copy text={base58(solana)} what="the Solana address" /> : "No address"]);
    return facts;
  };
  return <div class="somebody">
    <p><strong>@{p.of.name}</strong> <Show when={p.of.saved} fallback={<span class="quiet">not saved</span>}><span class="saved">Saved contact</span></Show></p>
    <Facts of={addresses()} />
    <Show when={p.of.warning}><p class="banner" role="alert">{p.of.warning} Confirm the change directly before paying.</p></Show>
    <Show when={p.destination === "directory" && !p.of.warning && p.of.account}>
      {a => <p class="fine"><a href={"#/network/account/" + base58(a())}>View account history</a> (shares the account address with the node)</p>}
    </Show>
    <Show when={p.destination === "directory" && p.of.payment && !p.of.warning}>
      <p class="fine">Use <Copy text={"@" + p.of.name} what="the name" head={64} tail={0} /> in <a href="#/you/pay">Payments</a>.</p>
    </Show>
    <Switch>
      <Match when={!p.of.saved && !p.session.me()}><p class="fine">Anybody can take any free name. Check with them that this one is theirs.</p></Match>
      <Match when={!p.of.saved}><p class="fine">Anybody can take any free name. Check with them that this one is theirs. Save a private name to check their identity on future lookups. Use ~ before it to find them.</p>
        <div class="form" onKeyDown={e => { if (e.key === "Enter" && e.target instanceof HTMLInputElement) { e.preventDefault(); void save.start(); } }}><Field name="Save as" value={petname()} set={setPetname} placeholder={p.of.name} /><Go of={save} name="Save" quiet /></div></Match>
    </Switch>
  </div>;
}

type Recovery = { vault: string; secret?: string; upload?: LeaseUpload; startSeq?: string; next?: number; last?: Enqueued; payer?: string; fee?: string; treasury?: string };

function registrationKind(text: string) {
  const value = text.trim().toLowerCase();
  if (value.startsWith("secret:")) return "scoped_secret";
  if (/^(github|web|bsky):/.test(value) || value.includes(".")) return "web_attested";
  return value.includes("/") ? "scoped_public" : "global_handle";
}

/** The price is read from the same certified account the worker will
 * check again before charging. No name is sent to obtain a quote. */
export function YourName(p: { chain: Chain; session: Session }) {
  const { session } = p, [name, setName] = createSignal(""), names = () => session.view()?.names ?? [];
  const [challenge, setChallenge] = createSignal(""), [progress, setProgress] = createSignal("");
  const [saved, setSaved] = createSignal<Recovery[]>([]);
  const [alternative, setAlternative] = createSignal<{ upload: LeaseUpload; vault: string; lease?: { treasury: string; lamports: bigint; slots: bigint } }>();
  let active = true, resume: ((ok: boolean) => void) | undefined;
  onCleanup(() => { active = false; resume?.(false); });
  const [price, { refetch }] = createResource(
    () => session.me() && p.chain.network() ? session.me()!.address + "/" + p.chain.network()!.vault + "/" + p.chain.network()!.instance : undefined,
    async () => {
      setSaved([]); setAlternative(undefined);
      try {
        const l = session.ledger(), wallet = l.wallet;
        const history = await wallet.lists().get("name-registrations");
        if (active && session.ledger() === l && Array.isArray(history)) setSaved(history);
        if (!wallet.directoryQuote) throw new Error("Open the embedded wallet to register a lease.");
        return await wallet.directoryQuote();
      } catch (e) { return { error: said(e) }; }
    });
  const quote = (): DirectoryQuote | undefined => {
    const q = price();
    return q && !("error" in q) ? q : undefined;
  };
  const mode = () => registrationKind(name()), bare = () => mode() === "global_handle";
  const label = () => (bare() ? "@" + name().trim().replace(/^@/,"") : name().trim());
  const ready = () => bare() ? !!quote() && quote()!.lamports !== "0" : mode() !== "web_attested" || !!quote()?.web;
  const isBound = () => quote()?.bound === true;
  const persist = async (target: ReturnType<Session["ledger"]>, record: Recovery, guard?: () => void) => {
    guard?.();
    const store = target.wallet.lists();
    const write = async () => {
      const prior = (await store.get("name-registrations") ?? []) as Recovery[];
      const entries = [record,...prior.filter(e => !record.upload || e.upload?.id !== record.upload.id)];
      guard?.(); await store.set("name-registrations",entries); guard?.();
      const read = await store.get("name-registrations") as Recovery[] | undefined;
      if (JSON.stringify(read?.[0]) !== JSON.stringify(record)) throw new Error("Could not save recovery details.");
      if (active && session.ledger() === target) setSaved(entries);
    };
    if (navigator.locks) await navigator.locks.request("solana2/name-registrations",write);
    else await write();
  };
  const [resuming,setResuming] = createSignal<Recovery>();
  const inbox = doing(async () => {
    const l = session.ledger(), n = p.chain.network(), payer = session.solana.outside(), packet = resuming(), offer = alternative();
    if (!payer || !n) throw new Error("Connect the Solana payer.");
    const current = () => {
      if (!active || session.ledger() !== l || p.chain.network() !== n || session.solana.outside() !== payer)
        throw new Error("The network or payer changed.");
    };
    const custody = await l.custody();
    current();
    if (packet?.upload && packet.next && packet.treasury && packet.vault === n.vault && packet.payer === payer.publicKey) {
      await custody.resumeLease(packet.upload,packet.next,packet.treasury,payer,current,(next,last) => persist(l,{...packet,next,last}));
    } else if (packet?.upload && !packet.next && packet.treasury && packet.vault === n.vault && packet.payer === payer.publicKey) {
      const found = await custody.leaseProgress(packet.upload, packet.startSeq !== undefined ? BigInt(packet.startSeq) : undefined);
      if (found.consumed) {
        const next = Math.max(1, found.next);
        await persist(l, { ...packet, next, ...(found.manifestSeq ? { last: { inbox: "", inboxSeq: found.manifestSeq, signature: "" } } : {}) });
        return "Entry " + packet.startSeq + " was taken in by a settled batch, and its record is closed. It may be your lease. Look the name up; do not pay again. If data parts are still missing, resume below (closed parts are not visible; resending sends data parts only and costs fees and rent only).";
      }
      if (found.next === 0) throw new Error(packet.startSeq !== undefined
        ? (found.outsideWindow ? "Inbox entry " + packet.startSeq + " is older than the 35-entry relay window."
          : found.absent ? "Manifest did not land at inbox entry " + packet.startSeq + "."
          : "Inbox entry " + packet.startSeq + " is not confirmed yet. Check again before paying twice.")
        : "Manifest not among the last 64 entries. Check again before paying twice.");
      const updated: Recovery = {
        ...packet,
        next: found.next,
        ...(found.manifestSeq ? { last: { inbox: "", inboxSeq: found.manifestSeq, signature: "" } } : {}),
      };
      await persist(l,updated);
      if (found.next >= packet.upload.parts.length) return "All parts are already in the Solana inbox. Directory execution is still unconfirmed.";
      await custody.resumeLease(packet.upload,found.next,packet.treasury,payer,current,(next,last) => persist(l,{...updated,next,last}));
    } else if (!packet && offer?.vault === n.vault) {
      if (offer.lease) {
        let pending: Recovery = { vault: n.vault, payer: payer.publicKey, treasury: offer.lease.treasury, fee: String(offer.lease.lamports), upload: offer.upload };
        await persist(l, pending, current);
        await custody.enqueueLease(offer.upload, offer.lease, payer, {
          assertCurrent: current,
          refresh: async () => {},
          beforeFirst(inboxSeq) { pending = { ...pending, startSeq: inboxSeq }; return persist(l, pending, current); },
          confirmed(next, last) { return persist(l, { ...pending, next, last }); },
        });
      } else {
        await custody.enqueueRegistration(offer.upload, payer, current);
      }
      setAlternative(undefined);
    } else throw new Error("Use the original network and payer.");
    return "Sent to the Solana inbox. Directory execution is still unconfirmed.";
  });
  const run = doing(async () => {
    const raw = name().trim(), kind = mode(), q = quote(), bound = q?.bound === true;
    const l = session.ledger(), net = p.chain.network();
    if (!net || !raw) throw new Error("Enter a name first.");
    const current = () => {
      if (!active || net !== p.chain.network() || session.ledger() !== l)
        throw new Error("The network or wallet changed.");
    };
    const offerInbox = bound ? undefined : (upload: LeaseUpload) => {
      current();
      setAlternative({
        upload,
        vault: net.vault,
        ...(kind === "global_handle" && q ? { lease: { treasury: q.treasury, lamports: BigInt(q.lamports), slots: BigInt(q.slots) } } : {}),
      });
    };
    setAlternative(undefined);
    try {
      if (kind === "scoped_public") return await session.act(x => x.takeName(raw, { mode: kind, ...(offerInbox ? { offerInbox } : {}) }));
      if (kind === "scoped_secret") {
        const path = namedV2(raw.slice(7),{mode:kind}).name, salt = hex(crypto.getRandomValues(new Uint8Array(32)));
        await persist(l,{ vault: net.vault, secret: "secret:" + salt + "/" + path },current);
        return await session.act(x => x.takeName(path, { mode: kind, salt, ...(offerInbox ? { offerInbox } : {}) }));
      }
      if (!q) throw new Error("No verified registration terms are available.");
      const { name: handle, origin } = namedV2(raw,{mode:kind});
      const evaluation = { automatic: true as const, committee: q.committee, ...(origin ? { origin } : {}) };
      setProgress("Checking private evaluations…");
      if (kind === "web_attested") {
        if (!origin || !q.web) throw new Error("This network cannot verify that profile.");
        return await session.act(x => x.takeName(handle, {
          mode: kind, evaluation, ...(offerInbox ? { offerInbox } : {}),
          async proveWeb(text,_record,tag) {
            current();
            if (!tag) throw new Error("Missing profile tag.");
            setProgress("Waiting for profile verification…"); setChallenge(text);
            const ok = await new Promise<boolean>(resolve => { resume = resolve; });
            resume = undefined; setChallenge(""); current();
            if (!ok) throw new Error("Profile verification cancelled.");
            const transcript = await new Node(net.sequencer).profileProof(origin,handle,text);
            current();
            return JSON.stringify({ origin, handle, tag, transcript });
          },
        }));
      }
      const entry = await session.act(x => x.takeName(handle, { mode: kind, evaluation, ...(offerInbox ? { offerInbox } : {}) }));
      setName("");
      return entry;
    } finally { resume = undefined; setChallenge(""); setProgress(""); }
  });
  const legacy = doing(async () => {
    const loc = parseNameLocator(label());
    if (loc.kind !== "GlobalHandle") throw new Error("Choose a bare payment name.");
    await session.act(x => x.takeName(loc.handle));
    setName(""); return "It is yours.";
  });
  const busy = () => run.state().is === "busy" || legacy.state().is === "busy" || inbox.state().is === "busy";
  return <Panel title={names().length ? "Your name" : "Take a name"} note="Register a name for this wallet.">
    <Show when={names().length}><ul class="rows"><For each={names()}>{n => <li><strong>@{n}</strong><div><small>Pays into this account</small></div></li>}</For></ul></Show>
    <div class="form">
      <fieldset disabled={busy()}>
        <Field name={names().length ? "Another name" : "Name"} value={name()} set={v => { setName(v); run.clear(); legacy.clear(); inbox.clear(); setAlternative(undefined); }}
          placeholder="@alice" help="Try @alice, @org/pay, secret:inbox, github:alice, alice.bsky.social or your domain." />
      </fieldset>
      <Switch>
        <Match when={bare() && ready()}>
          <p><strong>{sol(quote()!.lamports)}</strong> for up to {count(BigInt(quote()!.slots))} ledger slots{BigInt(quote()!.graceSlots ?? "0") > 0n ? ` (plus ${count(BigInt(quote()!.graceSlots ?? "0"))} grace slots to renew)` : ""}. Paid directly from your Solana² account balance.</p>
          <p class="fine">Paying this global handle lease from your public Solana² account permanently links that public account to {name().trim() ? label() : "@name"} in the batch.</p>
          <Show when={isBound()} fallback={
            <p class="fine">Direct Solana² registration charges nothing if somebody else took {name().trim() ? label() : "the name"} first. If you instead use the optional Solana L1 forced-inbox fallback, that transaction pays on enqueue even if another registration arrives first.</p>
          }>
            <p class="fine">Direct Solana² registration charges nothing if somebody else took {name().trim() ? label() : "the name"} first. If a submission goes unanswered, look the name up first and send again if it is not yours; your payment nonce lets it run once.</p>
          </Show>
        </Match>
        <Match when={mode() === "scoped_public"}><p>This path belongs to your wallet’s public key. Share the full owner path after registration. No global lease fee.</p></Match>
        <Match when={mode() === "scoped_secret"}><p>Your wallet saves a private link. Anyone with the link can read the record. No global lease fee.</p></Match>
        <Match when={mode() === "web_attested" && ready()}><p>Publish a challenge on your profile to verify it. Your handle, site and profile response can become public. No global lease fee.</p></Match>
        <Match when={price.loading}><p>Checking the directory…</p></Match>
        <Match when={!ready()}><p class="fine">{bare() ? "Paid leases" : "Verified profiles"} are unavailable on this connection.</p>
          <button type="button" onClick={() => void refetch()}>Check again</button></Match>
      </Switch>
      <Show when={challenge()} keyed>{text => <>
        <p>Publish this value in your GitHub bio, Bluesky description or the challenge field at /.well-known/dregg/{namedV2(name(),{mode:"web_attested"}).name}.json.</p>
        <Copy text={text} what="the profile challenge" />
        <button type="button" onClick={() => resume?.(true)}>Check published profile</button>
        <button type="button" onClick={() => resume?.(false)}>Cancel</button>
      </>}</Show>
      <Go of={run} name={mode() === "scoped_secret" ? "Create private link" : "Register " + (name().trim() ? label() : "a name")}
        disabled={!name().trim() || !ready() || busy()} busy={progress() || "Registering…"} />
      <Show when={!isBound() && alternative()}>
        <p>{alternative()!.lease ? "The node did not confirm this registration. Check the directory and your Solana² balance first. The optional Solana L1 forced-inbox fallback pays the lease on enqueue even if your registration already ran or another arrives first, plus Solana fees and inbox rent." : "The node did not confirm this registration. Sending the signed record through Solana costs transaction fees and inbox rent."}</p>
        <button type="button" disabled={busy()} onClick={() => { setResuming(undefined); void inbox.start(); }}>Use the Solana inbox</button>
      </Show>
      <Outcome of={inbox} />
      <Show when={bare() && !ready() && directoryWrite(p.chain, "directory")}>
        <div class="fine">A separate payment name is available in the original address book. It does not reserve a directory lease.</div>
        <Go of={legacy} name="Take it" disabled={busy()} busy="Waiting for a batch…" quiet />
      </Show>
    </div>
    <Show when={saved().length}>
      <details><summary>Saved links and lease recovery</summary>
        <p class="fine">Saved before submission. Check the directory and inbox before using a link or retrying a payment.</p>
        <For each={saved()}>{packet => <div>
          <Show when={packet.secret}>{text => <Copy text={text()} what="private link" />}</Show>
          <Show when={packet.upload}>{upload => <>
            <Copy text={upload().id} what="inbox upload ID" />
            <Show when={packet.next && packet.next < upload().parts.length}>
              <p>{packet.next} of {upload().parts.length} transactions confirmed here. Resuming sends only data parts and costs fees and rent.</p>
              <button type="button" disabled={busy()} onClick={() => { setResuming(packet); void inbox.start(); }}>Resume without paying the lease again</button>
            </Show>
            <Show when={!packet.next && packet.treasury}>
              <p>Payment confirmation was not recorded here. Check the Solana inbox before paying again.</p>
              <button type="button" disabled={busy()} onClick={() => { setResuming(packet); void inbox.start(); }}>Check inbox and resume</button>
            </Show>
            <Show when={packet.last}>{e => <p>Last confirmed inbox entry {e().inboxSeq}</p>}</Show>
            <button type="button" onClick={() => {
              const a = document.createElement("a");
              a.href = URL.createObjectURL(new Blob([JSON.stringify({vault:packet.vault,...upload()})],{type:"application/json"}));
              a.download = "lease-" + upload().id + ".json"; a.click(); setTimeout(() => URL.revokeObjectURL(a.href),10000);
            }}>Export recovery packet</button>
          </>}</Show>
        </div>}</For>
      </details>
    </Show>
  </Panel>;
}

/** The people the user saved. */
export function People(p: { session: Session; pick: (name: string) => void; pay?: string }) {
  const [people, { mutate, refetch }] = createResource(
    () => p.session.view() && p.session.me() ? `${p.session.me()!.address}/${contactRevision()}` : undefined,
    () => p.session.people().catch(error => ({ error: said(error) })),
  );
  const list = () => good(people());
  return <Show when={list()?.length} fallback={<Switch>
    <Match when={bad(people())}>{reason => <p class="outcome" data-is="failed" role="alert">Couldn’t load contacts. {reason()} <button type="button" class="text" onClick={() => void refetch()}>Try again</button></p>}</Match>
    <Match when={p.pay}><p class="empty">{people.loading ? "Loading contacts…" : "Look up a name to save your first contact."}</p></Match>
  </Switch>}><div><Show when={!p.pay}><h3>Saved people</h3></Show><ul class="rows">
    <For each={list()}>{x => {
      const drop = doing(async () => { mutate(await p.session.forget(x.owner)); bumpContacts(n => n + 1); });
      return <li><strong>{x.name ? "@" + x.name : "No handle"}</strong><div class="actions"><button type="button" disabled={!x.name} onClick={() => p.pick(x.name ?? "")}>{p.pay ?? "Pay"}</button><Go of={drop} name="Remove" quiet /></div></li>;
    }}</For></ul></div></Show>;
}

/** A payment that waits for a name of this wallet. */
export function Waits(p: { session: Session; of: Letter }) {
  const take = doing(async () => { await p.session.act(l => l.take(p.of.seed)); });
  return <li><strong>A payment</strong><div><span>Sent to your name</span><small>You see how much when you take it. Asking the node before would tell it that this payment is yours. The sender can take it back until then.</small></div><Go of={take} name="Take it" busy="Claiming payment…" /></li>;
}

/** What `@name` stands for, or an address as it was typed. */
export function addressed(session: Session, want: "payment" | "solana") {
  const [text, write] = createSignal(""), [found, setFound] = createSignal<Somebody>();
  const named = () => {
    const s = text().trim();
    if (!s || (want === "payment" && /^[0-9a-f]{65,}$/i.test(s))) return false;
    try { return parseNameLocator(s).kind !== "Direct"; } catch { return true; }
  };
  const look = doing(async () => {
    const query = text(), result = await known(session, query);
    if (text() === query) setFound(result);
  });
  return {
    text, named, found, look, want,
    async solanaAddress(): Promise<string> {
      const query = text().trim(), shown = found();
      if (named()) {
        if (!shown?.solana) throw new Error("Look up a Solana address first.");
        // As it is now: the user may have looked some time ago.
        const now = await session.find("@" + shown.name);
        if (query !== text().trim() || now?.owner !== shown.owner || now.solana !== shown.solana)
          throw new Error("The Solana address of @" + shown.name + " changed. Look it up again.");
        return base58(shown.solana);
      }
      const direct = await session.resolve(query);
      if (query !== text().trim() || direct.kind !== "Direct" || direct.hex.length !== 64)
        throw new Error("Check the recipient. Use ~ to look up a saved contact.");
      return base58(direct.hex);
    },
    write: (v: string) => { write(v); setFound(undefined); look.clear(); },
    /** The address in hex, once a name was looked up and nothing is wrong with it. */
    at: (): string | undefined => { const f = found(); return named() && f && !f.warning ? f[want] ?? undefined : undefined; },
  };
}
export type Addressed = ReturnType<typeof addressed>;
/** Whoever has the name that was typed, or why there is nobody. */
async function known(session: Session, text: string): Promise<Somebody> {
  const f = await session.find(text);
  if (!f) throw new Error(f === null ? "Nobody has that name." : "Nobody has taken a name on this network yet.");
  return f;
}
/** A field for an address or a name. A name is looked up and shown before anything goes to it. */
export function To(p: { session: Session; of: Addressed; name: string; placeholder: string; help?: JSX.Element }) {
  return <><Field name={p.name} value={p.of.text()} set={p.of.write} placeholder={p.placeholder} help={p.help} />
    <Show when={p.of.named()}><Show when={p.of.found()} fallback={<Go of={p.of.look} name="Look it up" busy="Checking it against the ledger…" quiet />}>{f => <Who session={p.session} of={f()} destination={p.of.want} changed={() => void p.of.look.start()} />}</Show></Show></>;
}

/** What the node was asked for the last look-up. Nothing in it is of the name. */
function Seen(p: { of: Extract<Lookup, { kind: "Lookup" }> }) {
  const alone = () => p.of.looks.some(l => l.what === "GET /names/whole");
  return <div class="answer"><h3>Lookup requests</h3>
    <p class="fine">{alone() ? `Your browser searched all ${count(p.of.names)} ${p.of.names === 1 ? "name" : "names"} locally.`
      : p.of.looks.some(l => l.what === "POST /names/ask" || l.what.startsWith("POST /names/v2/ask/")) ? "Your browser sent encrypted queries of the same size for every name."
      : "The node reported an empty directory."} <a href="#/docs/privacy">What the node can see</a></p>
    <details><summary>Request sizes</summary><table class="stacks"><thead><tr><th scope="col">Request</th><th scope="col">Sent</th><th scope="col">Received</th></tr></thead>
      <tbody><For each={p.of.looks}>{l => <tr><td class="mono" data-name="Request">{l.what}</td><td class="n" data-name="Sent">{size(l.up)}</td><td class="n" data-name="Received">{size(l.down)}</td></tr>}</For></tbody></table></details>
  </div>;
}

/** Names on a page of their own. */
export function Names(p: { chain: Chain; session: Session; at?: string }) {
  const objects = directory(p.chain);
  const account = () => objects.all().find(t => t.kind === "directory" && !!t.names);
  return <>
    <p class="crumbs"><a href="#/apps">Apps</a><Show when={account()}>{t => <a href={objectHref(t())}>Directory account</a>}</Show></p>
    <h1>Names</h1>
    <Show when={p.chain.runs().names} fallback={<p class="empty" role="status">Names are unavailable on {p.chain.network()?.name}. <a href="#/network/node">Choose another node</a></p>}>
      <Show when={!p.session.opening() && JSON.stringify([p.at, p.chain.url(), p.chain.network()?.vault, p.chain.network()?.instance, p.chain.network()?.anchor, p.session.me()?.address, p.session.waits()])} keyed>
        {_identity => <NameDirectory chain={p.chain} session={p.session} initial={p.at ?? ""} />}
      </Show>
    </Show>
  </>;
}

type Mode = "handle" | "slot" | "secret" | "web";

function Answer(p: { result: Lookup; session: Session; again: () => void; handle: string }) {
  const result = p.result;
  switch (result.kind) {
    case "WebAttested": return <p>A committee is required for <strong>{result.handle}</strong> on <strong>{result.origin}</strong>. Ownership is unverified. No payment or invitation was sent.</p>;
    case "ScopedSecret": return <p>Rendezvous format accepted ({result.depth} path segments). Secret lookup is unavailable on this directory. Nothing was sent.</p>;
    case "ScopedPublic": return <p>Use a v2 record for <strong>@{result.owner}/{result.path.join("/")}</strong>. This directory has no verified route for this path.</p>;
    case "Direct": return <><p>Direct address. No directory identity was checked.</p><details><summary>Address</summary><Copy text={result.hex} what="the address in hex" /></details></>;
    case "PhishingShadowRefusal": return <p class="banner" role="alert">{new ShadowError(result).message}</p>;
    case "Lookup": return <><Switch>
      <Match when={result.of}>{w => <Who session={p.session} of={w()} destination="directory" changed={p.again} />}</Match>
      <Match when={result.of === null}><p>Nobody has @{p.handle} on this network.</p></Match>
      <Match when={true}><p>The node reports no registered names on this network.</p></Match>
    </Switch><Seen of={result} /></>;
  }
}

/** Binary exchanges work with a pinned snapshot or a record from a contact.
 * Nothing is uploaded here. A committee and a record mirror each answer a file. */
function LivingExchange(p: { session: Session; mode: Mode; text: string; clearSecret: () => void }) {
  const [goal, setGoal] = createSignal<Start["goal"]>(p.mode === "secret" ? "open" : "snapshot");
  const [pin, setPin] = createSignal(""), [ticket, setTicket] = createSignal("");
  const [chain, setChain] = createSignal(""), [scheme, setScheme] = createSignal("");
  const [slot, setSlot] = createSignal("0"), [expiry, setExpiry] = createSignal("");
  let picker: HTMLInputElement | undefined;
  const [answer, setAnswer] = createSignal<ExchangeResult>();
  const step = () => answer()?.data.step;
  const committee = () => p.mode === "web" || p.mode === "handle" || (p.mode === "slot" && !/^@[0-9a-f]{64}\//i.test(p.text.trim()));
  const voucher = () => p.mode === "slot" && /\/(evm|sol)$/i.test(p.text.trim());
  let revision = 0;
  function reset() {
    revision++;
    const current = answer();
    if (current) void p.session.nameExchange({ action: "cancel", id: current.id }).catch(() => {});
    if (picker) picker.value = "";
    setAnswer(undefined); setTicket("");
    run.clear();
  }
  onCleanup(reset);
  const file = async (max: number) => {
    const f = picker?.files?.[0];
    if (!f || !f.size || f.size > max) throw new Error("Choose a nonempty file of the expected size.");
    return new Uint8Array(await f.arrayBuffer());
  };
  const run: Doing = doing(async () => {
    const current = answer(), rev = revision;
    let request: Exchange;
    if (!current) {
      const text = p.text, loc = parseNameLocator(text);
      const mode = loc.kind === "WebAttested" ? "web" : loc.kind === "ScopedPublic" ? "slot" :
        loc.kind === "ScopedSecret" ? "secret" : loc.kind === "GlobalHandle" ? "handle" : undefined;
      if (mode !== p.mode) throw new Error("Enter a name in the selected format.");
      const need = committee(), snapshot = goal() === "snapshot";
      if ((snapshot || need) && !new RegExp("^[a-f0-9]{" + (snapshot ? 64 : 100) + "}$", "i").test(pin()))
        throw new Error("Enter the pin you obtained separately.");
      if (need && !/^(5254303300[\da-f]{2788}|5254303301[\da-f]{10236})$/i.test(ticket())) throw new Error("Enter a private v3 PayWord or signed ticket in hex.");
      request = { action: "begin", text, goal: goal(), pin: pin(), token: ticket(), chain: chain(), scheme: scheme(),
        descriptor: snapshot || need ? await file(64 << 20) : new Uint8Array() };
    } else if (step() === "ready" && goal() === "seal") {
      request = { action: "seal", id: current.id, bytes: await file(16 << 10), slot: slot(), expiry: expiry() };
    } else {
      request = { action: step() === "ready" ? "open" : "reply", id: current.id, bytes: await file(step() === "blind" ? 256 << 10 : 128 << 10) };
    }
    try {
      // Reading a file can outlive its tab. Never clear a newer locator or
      // hand a stale request to the worker. Wipe the file even on this return.
      if (rev !== revision) return;
      if (request.action === "begin") {
        if (p.mode === "secret") p.clearSecret();
        setTicket("");
      }
      const result = await p.session.nameExchange(request);
      if (rev === revision) setAnswer(result);
      else void p.session.nameExchange({ action: "cancel", id: result.id }).catch(() => {});
    } catch (error) {
      if (rev === revision) { setAnswer(undefined); throw error; }
    } finally { if (request.action === "seal") request.bytes.fill(0); }
  });
  const download = () => {
    const a = document.createElement("a");
    a.href = URL.createObjectURL(new Blob([answer()!.bytes.slice()]));
    a.download = "names-" + step() + ".bin";
    a.click();
    setTimeout(() => URL.revokeObjectURL(a.href), 1000);
  };
  const next = () => step() === "blind" ? "Committee replies" : step() === "query" ? "Mirror reply"
    : step() === "ready" ? goal() === "seal" ? "Living record (DRGLPR02)" : "Sealed record"
    : goal() === "snapshot" ? "Directory snapshot" : committee() ? "Committee parameters" : "";
  const opened = () => { const data = answer()?.data; return data?.step === "opened" ? data : undefined; };
  return <div class="stack">
    <p class="fine">A pinned snapshot checks three tables together for the gap, header and sealed record. The mirror sees no lookup label.</p>
    <p class="note"><strong>Local v2 test only.</strong> Use sample records and test tickets. Keep real secrets, payments and recovery details out of these files.</p>
    <Show when={!answer()}>
      <label class="field"><span>Record action</span>
        <select value={goal()} onChange={e => { reset(); setPin(""); setGoal(e.currentTarget.value as Start["goal"]); }}>
          <option value="snapshot">Query a pinned snapshot</option>
          <option value="open">Open a sealed record</option>
          <option value="seal">Seal a record</option>
        </select>
      </label>
      <Show when={goal() === "snapshot" || committee()}>
        <Field name={goal() === "snapshot" ? "Snapshot SHA-256" : "Committee commitment"} value={pin()} set={setPin}
          help="Use a trusted pin obtained separately from the file." />
      </Show>
      <Show when={committee()}>
        <label class="field"><span>Single-use rate ticket</span><span class="box"><input type="password" autocomplete="off" value={ticket()} onInput={e => setTicket(e.currentTarget.value)} /></span></label>
      </Show>
      <Show when={voucher()}>
        <Field name="Voucher chain ID" value={chain()} set={setChain} numeric />
        <Field name="Scheme number" value={scheme()} set={setScheme} numeric />
      </Show>
    </Show>
    <Show when={step() === "ready" && goal() === "seal"}>
      <Field name="Directory slot" value={slot()} set={setSlot} numeric />
      <Field name="Lease expiry epoch" value={expiry()} set={setExpiry} numeric />
    </Show>
    <Show when={answer()?.bytes.length}>
      <button type="button" onClick={download}>Download {step() === "sealed" ? "sealed record" : step() === "blind" ? "blind request for the test committee" : "vPIR query for the test mirror"}</button>
    </Show>
    <Show when={step() === "blind"}><p class="fine">The blind request includes a signature from your single-use ticket. Use it only with your test committee. Keep this tab open until its replies arrive.</p></Show>
    <Show when={step() === "query"}><p class="fine">One reply for gap, header and blob. A failed probe retires this query.</p></Show>
    <Show when={step() === "absent"}><p>No matching record in this snapshot.</p></Show>
    <Show when={opened()} keyed>{r => <>
      <p>{r.pinned ? "Checked against the pinned snapshot." : "The record opened. Its owner and freshness have no ledger confirmation."}</p>
      <details><summary>Record details</summary><Facts of={[
        ["Principal", <Copy text={r.principal} what="the principal" />],
        ["Sequence", r.sequence], ["Lease ends", r.expiry], ["Routes", r.routes.join(", ") || "None"],
        ...Object.entries(r.endpoint ?? {}).map(([key, value]): Fact => [key, <Copy text={value} what={key} />]),
      ]} /></details>
    </>}</Show>
    <Show when={!answer() || step() === "ready" || step() === "blind" || step() === "query"}>
      <Show when={next()} keyed>{name => <label class="field"><span>{name}</span><input type="file" ref={picker} disabled={run.state().is === "busy"} /></label>}</Show>
      <Go of={run} name={!answer() ? "Start local test" : step() === "ready" ? goal() === "seal" ? "Seal record" : "Open record" : "Check reply"} busy="Checking…" />
    </Show>
    <Show when={answer()}><button type="button" class="text" onClick={reset}>Start over</button></Show>
    <p class="fine">The worker processes these files locally. No request is sent automatically. A snapshot needs a mirror reply. Handles and web identities also need committee replies.</p>
  </div>;
}

const utf8 = (s: string) => new TextEncoder().encode(s);
const turbo = (dkLen: number, ...parts: Uint8Array[]) => turboshake256(concat(parts), { D: 0x1f, dkLen });
function frame(b: Uint8Array) {
  const n = new Uint8Array(8);
  new DataView(n.buffer).setBigUint64(0, BigInt(b.length), true);
  return [n, b];
}
const digest = (label: string, ...parts: Uint8Array[]) => turbo(50, ...[utf8(label), ...parts].flatMap(frame));

/** The salted policy opening stays here. The node gets only a signed Lock.
 * Rebuild the Rust structs in declaration order. Never forward the file,
 * an unrelated operation, or an unsafe JS conversion of a signed integer. */
function reviewGift(input: string, instance: string, host: string, handle: string, amount: bigint) {
  const invalid = () => new Error("Choose a signed Mode E lock and its private policy opening.");
  const packet = JSON.parse(input), op = packet?.operation, lock = op?.lock, note = lock?.note;
  const isHex = (s: unknown, bytes?: number): s is string => typeof s === "string" && !!s.length &&
    s.length % 2 === 0 && (bytes === undefined || s.length === 2 * bytes) && !/[^0-9a-f]/.test(s);
  const hash = (v: unknown) => Array.isArray(v) && v.length === 32 && v.every(x => Number.isInteger(x) && x >= 0 && x <= 255);
  if (op?.op !== "lock" || !isHex(packet.sender_salt, 32) || !isHex(op.signature, 64) || !hash(lock?.gate) ||
    !Number.isSafeInteger(lock.incarnation) || lock.incarnation < 0 || !isHex(lock.tag) || !isHex(lock.policy, 50) ||
    !isHex(lock.ciphertext) || !hash(lock.seed_commit) || !hash(lock.memo) || !lock.memo.some(Boolean) || !Array.isArray(lock.published) ||
    !lock.published.length || lock.published.length > 128 || !lock.published.every((x: unknown) => isHex(x)) ||
    note?.asset !== 0 || !Number.isSafeInteger(note.amount) || !isHex(note.owner_hex, 32) || !isHex(note.salt_hex, 24)) throw invalid();
  if (BigInt(note.amount) !== amount) throw new Error("The signed amount differs from your draft.");
  const kind = host === "github.com" ? 1 : host === "bsky.network" ? 2 : 0;
  const origin = turbo(32, utf8("DRGPONB/ORIGIN/v2"), Uint8Array.of(kind), ...frame(utf8(host)));
  const padded = new Uint8Array(64), raw = utf8(handle);
  padded.set(raw);
  const policy = turbo(50, utf8("DRGPONB/POLICY/v2"), origin, frame(raw)[0]!, padded, unhex(packet.sender_salt));
  if (hex(policy) !== lock.policy) throw new Error("The sealed recipient differs from this site or handle. Nothing sent.");
  const { gate, incarnation, tag, ciphertext, seed_commit, published, memo } = lock;
  const body = { gate, incarnation, tag, policy: lock.policy, ciphertext, seed_commit, published,
    note: { asset: 0, amount: note.amount, owner_hex: note.owner_hex, salt_hex: note.salt_hex }, memo };
  const scope = digest("solana-squared.names/v1", concat([unhex(instance), new Uint8Array(18)])).slice(0, 32);
  const message = digest("solana-squared.preonboard-lock/v2", scope, utf8(JSON.stringify(body)));
  if (!ed25519.verify(unhex(op.signature), message, Uint8Array.from(gate), { zip215: false }))
    throw new Error("Signature or network mismatch. Nothing sent.");
  return JSON.stringify({ op: "lock", lock: body, signature: op.signature });
}

// These two RPCs are absent from Node.desk. An unanswered submission is
// deliberately not retried. A listing or proposed batch is not finality.
async function submitOnce(url: string, path: "/names/v2/submit" | "/focil", body: string) {
  const unknown = "No clear receipt. Check the directory or batch before submitting again.";
  const r = await fetch(url + path, { method: "POST", body, headers: { "content-type": "application/json" },
    cache: "no-store", credentials: "omit", referrerPolicy: "no-referrer", redirect: "error", signal: AbortSignal.timeout(300_000) })
    .catch(() => { throw new Error(unknown); });
  const v = await r.json().catch(() => undefined);
  if (typeof v?.error === "string" && v.error.includes("it may have run")) throw new Error(unknown);
  if (v?.error || !r.ok) throw new Error(r.status >= 500 || r.status === 429 ? unknown : "The node declined the request. Check the network and signed data.");
  if (!v?.ok || typeof v.ok !== "object") throw new Error(unknown);
  return v.ok as Record<string, unknown>;
}

function WebGift(p: { chain: Chain; session: Session }) {
  const [target, setTarget] = createSignal(""), [amount, setAmount] = createSignal("");
  const [draft, setDraft] = createSignal<{ host: string; handle: string; amount: bigint }>();
  const [body, setBody] = createSignal<{ instance: string; url: string; lock: string }>(), [sent, setSent] = createSignal<number>();
  let active = true;
  onCleanup(() => { active = false; });
  let picker: HTMLInputElement | undefined;
  const prepare = doing(async () => {
    const s = target().trim(), n = units(amount(), 9);
    const domain = /^[a-z0-9-]+(?:\.[a-z0-9-]+)+$/i.test(s);
    const loc = parseNameLocator(domain ? "web:" + s + "/" + s.split(".")[0] : s);
    if (loc.kind !== "WebAttested") throw new Error("Use github:alice, @bob.bsky.social or a domain.");
    const handle = loc.origin === "bsky.network" ? loc.handle.replace(/\.bsky\.social$/, "") : loc.handle;
    if (!/^[a-z0-9][a-z0-9-]{1,61}[a-z0-9]$/.test(handle)) throw new Error("The claim needs one handle of 3 to 63 letters, digits or hyphens.");
    if (!n || n > BigInt(Number.MAX_SAFE_INTEGER)) throw new Error("Enter a positive SOL amount the signed file can represent exactly.");
    setDraft({ host: loc.origin, handle, amount: n });
  });
  const inspect = doing(async () => {
    const file = picker?.files?.[0], d = draft(), network = p.chain.network();
    setBody(undefined);
    if (!d || !network || !file?.size || file.size > (1 << 20)) throw new Error("Choose a funded gift file of up to 1 MB.");
    try {
      const input = await file.text();
      if (!active || d !== draft() || network !== p.chain.network() || picker?.files?.[0] !== file) return;
      const lock = reviewGift(input, network.instance, d.host, d.handle, d.amount);
      setBody({ instance: network.instance, url: p.chain.url(), lock });
    } catch (e) { if (e instanceof SyntaxError) throw new Error("This file is not a gift packet."); throw e; }
    finally { if (picker) picker.value = ""; }
  });
  const send = doing(async () => {
    const checked = body();
    const current = () => active && checked === body() && checked?.instance === p.chain.network()?.instance && checked?.url === p.chain.url();
    if (!checked || !current() || sent() !== undefined) throw new Error("Check the signed gift on this network first.");
    const receipt = await submitOnce(checked.url, "/names/v2/submit", checked.lock);
    if (!current()) return;
    if (!Number.isSafeInteger(receipt.seq) || Number(receipt.seq) < 0) throw new Error("No batch number returned. Check the lock before retrying.");
    setSent(Number(receipt.seq)); setBody(undefined);
  });
  const clear = () => { setDraft(undefined); setBody(undefined); setSent(undefined); inspect.clear(); prepare.clear(); send.clear(); };
  return <div class="columns">
    <Panel title="Send a web gift" note="Send to someone who has no wallet yet. No message or invitation goes to the site.">
      <div class="form">
        <Show when={draft()} fallback={<>
          <Field name="Web handle or domain" placeholder="github:alice" value={target()} set={v => { clear(); setTarget(v); }}
            help="Also accepts @bob.bsky.social, domain.com or web:domain.com/alice." />
          <Field name="Gift amount" numeric unit="SOL" value={amount()} set={v => { clear(); setAmount(v); }} />
          <Go of={prepare} name="Review recipient" />
        </>}>{d => <>
          <Facts of={[["Site", d().host], ["Claim handle", d().handle], ["Gift", sol(d().amount)]]} />
          <Show when={sent() === undefined} fallback={<p role="status">Lock submitted for <a href={"#/network/batch/" + sent()}>batch {sent()}</a>. Claim and registration are still pending.</p>}>
            <p class="notice">Check the site and handle. The escrow has no sender refund or expiry. This page cannot fund it.</p>
            <Show when={body()} fallback={<>
              <label class="field">Funded gift from your signer
                <input type="file" ref={picker} disabled={inspect.state().is === "busy"} accept=".json" onChange={inspect.clear} />
              </label>
              <Go of={inspect} name="Check signed gift" quiet />
              <details><summary>Signer file format</summary><p class="fine">Use a JSON file with sender_salt and operation. The latter is the signed Mode E lock from the funded invoice. The salt stays here. Never include your wallet key or recovery code.</p></details>
            </>}>
              <p>Recipient, amount and signature match. Confirm funding separately. The node receives the lock, including the amount.</p>
              <Go of={send} name={"Submit gift of " + sol(d().amount)} busy="Submitting…" />
            </Show>
          </Show>
          <button type="button" disabled={inspect.state().is === "busy" || send.state().is === "busy"} onClick={() => { clear(); setAmount(""); setTarget(""); }}>Start over</button>
        </>}</Show>
      </div>
    </Panel>
    <Panel title="How the gift is claimed">
      <ol>
        <li>Fund the escrow with a Mode E signer. It seals the site and handle with a private salt.</li>
        <li>The recipient proves control of the web account with a TLS attestation. The release committee checks the approved claim.</li>
        <li>Their signer submits graduation. Registration and delivery of the shielded note happen together.</li>
      </ol>
      <p class="fine">A web handle alone cannot authorize a claim. This browser cannot collect the attestation or graduate the recipient.</p>
      <details class="chapter"><summary>Inspect a test web record</summary>
        <WebRecord session={p.session} />
      </details>
    </Panel>
  </div>;
}

function WebRecord(p: { session: Session }) {
  const [text, set] = createSignal("");
  return <><Field name="Web identity" value={text()} set={set} placeholder="github:alice" />
    <Show when={text()} keyed>{v => <LivingExchange session={p.session} mode="web" text={v} clearSecret={() => {}} />}</Show></>;
}

// oblivious_naming::forced::upload. The directory expects raw entries,
// not a sealed l1_window_ticket envelope. CleanVault.force cannot carry them.
function directoryUpload(spend: string) {
  const width = 2560 - 42, bytes = unhex(spend);
  if (!bytes.length || bytes.length > 64 * width) throw new Error("This proof exceeds the vault’s 64-part limit. Use a committee member.");
  const parts = Array.from({ length: Math.ceil(bytes.length / width) }, (_, i) => bytes.subarray(i * width, (i + 1) * width));
  const index = (i: number) => Uint8Array.of(i, 0);
  const manifest = concat([utf8("DRGNFRM1"), ...parts.map((b, i) => turbo(32, utf8("DRGNAME/UPLOAD-PART/v1"), index(i), b))]);
  const id = turbo(32, utf8("DRGNAME/UPLOAD/v1"), manifest);
  return { id: hex(id), entries: [hex(manifest), ...parts.map((b, i) => hex(concat([utf8("DRGNFRP1"), id, index(i), b])))] };
}

type Listing = { digest: string; batch: string; slot: string };
function Inclusion(p: { chain: Chain; session: Session }) {
  const [via, setVia] = createSignal<"member" | "vault">("member");
  const [name, setName] = createSignal(""), [member, setMember] = createSignal("");
  const [listing, setListing] = createSignal<Listing>(), [upload, setUpload] = createSignal<ReturnType<typeof directoryUpload>>();
  const [confirmed, setConfirmed] = createSignal(false);
  const [pending, setPending] = createSignal(false);
  const [target, setTarget] = createSignal<{ handle: string; account: string; vault: string; instance: string; spend: string }>();
  const onNetwork = (t: NonNullable<ReturnType<typeof target>>) => active && t === target() &&
    t.vault === p.chain.network()?.vault && t.instance === p.chain.network()?.instance;
  let active = true;
  onCleanup(() => { active = false; });
  const submit = doing(async () => {
    const loc = parseNameLocator("@" + name().trim().replace(/^@/, ""));
    if (loc.kind !== "GlobalHandle") throw new Error("Enter one public handle.");
    const handle = loc.handle, ledger = p.session.ledger(), network = p.chain.network();
    if (!network || p.session.elsewhere() || p.session.waits()) throw new Error("Open your wallet on this network first.");
    const memberURL = member().trim() || p.chain.url();
    const current = () => active && network === p.chain.network() && ledger === p.session.ledger() && !p.session.waits();
    let url = p.chain.url();
    if (via() === "member" && memberURL !== url) {
      if (await behindRelays(url)) throw new Error("Choose the committee member through your relay first.");
      const remote = new Node(memberURL);
      if (/[?#]/.test(remote.url)) throw new Error("Use the member’s base URL.");
      const info = await remote.network();
      if (info.vault !== network.vault || info.anchor !== network.anchor || info.instance !== network.instance)
        throw new Error("The committee endpoint belongs to another network.");
      url = remote.url;
    }
    const account = await ledger.here();
    const had = await p.session.find("@" + handle);
    if (had) throw new Error(had.account === account ? "This handle already pays your wallet." : "That handle is taken.");
    if (!current()) return;
    const { spend } = await ledger.wallet.approve({ name: { name: handle, account, replaces: null } });
    if (!current()) return;
    if (typeof spend !== "string" || !spend || spend.length % 2 || /[^0-9a-f]/.test(spend)) throw new Error("The wallet returned no registration proof.");
    const t = { handle, account, instance: network.instance, vault: network.vault, spend };
    if (via() === "vault") {
      setUpload(directoryUpload(spend)); setTarget(t);
      return;
    }
    setTarget(t);
    const receipt = await submitOnce(url, "/focil", JSON.stringify({ kind: "name", tx_hex: spend }));
    if (!onNetwork(t)) return;
    const { listed, from_batch, from_slot } = receipt;
    if (typeof listed !== "string" || !/^[a-f0-9]{64}$/.test(listed) ||
        typeof from_batch !== "string" || !/^\d{1,20}$/.test(from_batch) ||
        typeof from_slot !== "string" || !/^\d{1,20}$/.test(from_slot))
      throw new Error("No readable listing. Check the handle before submitting again.");
    setListing({ digest: listed, batch: from_batch, slot: from_slot });
  });
  const check = doing(async () => {
    const t = target();
    if (!t || !onNetwork(t)) return;
    setPending(false);
    const f = await p.session.find("@" + t.handle);
    if (!onNetwork(t)) return;
    if (!f) { setPending(true); return; }
    if (f.warning || f.account !== t.account) throw new Error("The registered account differs from the intended account.");
    setConfirmed(true);
    return "The directory confirms @" + t.handle + " pays this wallet. Enter it in Directory to remember it here.";
  });
  const fallback = doing(async () => {
    const t = target();
    if (!t || !onNetwork(t) || confirmed() || !pending()) return;
    setUpload(directoryUpload(t.spend));
  });
  const busy = () => submit.state().is === "busy" || check.state().is === "busy";
  const reset = () => {
    if (busy()) return;
    setTarget(undefined); setListing(undefined); setUpload(undefined); setConfirmed(false); setPending(false); submit.clear(); check.clear(); fallback.clear();
  };
  const download = () => {
    const t = target();
    if (!t || !onNetwork(t) || !upload() || confirmed()) return;
    const a = document.createElement("a");
    a.href = URL.createObjectURL(new Blob([JSON.stringify({ vault: t.vault, ...upload() })], { type: "application/json" }));
    a.download = "directory-inbox.json"; a.click(); setTimeout(() => URL.revokeObjectURL(a.href), 10_000);
  };
  return <div class="columns">
    <Panel title="Register outside the sequencer">
      <fieldset class="balance-lookup" disabled={busy() || !!target()}>
        <Tabs name="Registration path" of={[["member", "Committee (FOCIL)"], ["vault", "Solana vault"]]} value={via()} set={x => { reset(); setVia(x); }} />
        <Field name="New handle" value={name()} set={v => { reset(); setName(v); }} placeholder="@alice" />
        <Show when={via() === "member"} fallback={
          <p class="fine">Prepare a manifest and the ordered parts for OP_ENQUEUE. This wallet only submits sealed actions. Use a vault client that accepts raw directory entries to publish the file.</p>
        }>
          <Field name="Committee member URL" value={member()} set={v => { reset(); setMember(v); }} placeholder={p.chain.url()}
            help="Leave blank to try this node. Only a committee member can list a registration." />
          <p class="fine">The member can test guesses about your handle. Its listing asks producers to include the request while valid. Keep this page open to check the result.</p>
        </Show>
      </fieldset>
      <Show when={good(p.session.view()?.account)} fallback={<a href="#/you">Open your account</a>}>
        <Show when={!target()} fallback={<Outcome of={submit} />}>
          <Go of={submit} name={via() === "member" ? "Request inclusion" : "Prepare vault registration"} busy="Preparing proof…" disabled={!name().trim()} />
        </Show>
      </Show>
      <Show when={listing()}>{x => <>
        <h3>Listed by the member</h3>
        <Facts of={[["First eligible batch", x().batch], ["Starting slot", x().slot],
          ["Latest certified batch", String(p.chain.status()?.certified_seq ?? "Unknown")]]} />
        <details><summary>Listing receipt</summary><Copy text={x().digest} what="listed action digest" /></details>
      </>}</Show>
      <Show when={!confirmed() && upload()}>{u => <>
        <p>One manifest and {count(u().entries.length - 1)} {u().entries.length === 2 ? "part" : "parts"} ready. Nothing queued yet on Solana.</p>
        <button type="button" onClick={download}>Save vault upload</button>
        <details><summary>Track this upload</summary><Copy text={u().id} what="upload ID" /></details>
      </>}</Show>
      <Show when={target()}><Go of={check} name="Check registration" disabled={busy() || confirmed()} quiet />
        <Show when={pending()}>
          <p role="status">No registration found yet. Check after another batch.</p>
          <Show when={!upload() && !listing() && submit.state().is === "failed"}>
            <p class="fine">The member may still include this proof. You can prepare the same proof for a vault client without submitting again. Verify the handle before any upload.</p>
            <Go of={fallback} name="Prepare the same proof for the vault" quiet />
          </Show>
        </Show>
        <button type="button" class="text" disabled={busy()} onClick={reset}>Start over</button>
      </Show>
    </Panel>
    <DirectoryProofs chain={p.chain} upload={upload()?.id} />
  </div>;
}

const journeys = [["handle", "Directory"], ["web", "Web gifts"], ["slot", "Routes"], ["inclusion", "Inclusion"]] as const;
type Journey = typeof journeys[number][0];

// Only a public @handle can arrive by URL. Never put a petname or a web identity there.
function NameDirectory(p: { chain: Chain; session: Session; initial: string }) {
  const [tab, setTab] = createSignal<Journey>("handle"), [initial, setInitial] = createSignal(p.initial);
  return <div class="stack">
    <Tabs name="Names" of={journeys} value={tab()} set={t => { setInitial(""); setTab(t); }} />
    <Show when={directoryWrite(p.chain, "directoryV2")} fallback={<Show when={tab() === "web"}><p role="status">Web gifts require a proof for the directory on this network.</p></Show>}>
      <div class="found" hidden={tab() !== "web"}><WebGift chain={p.chain} session={p.session} /></div>
    </Show>
    <Show when={directoryWrite(p.chain, "directory")} fallback={<Show when={tab() === "inclusion"}><DirectoryProofs chain={p.chain} /></Show>}>
      <div class="found" hidden={tab() !== "inclusion"}><Inclusion chain={p.chain} session={p.session} /></div>
    </Show>
    <Show when={tab() === "handle" || tab() === "slot"}>
      <Show when={tab()} keyed>{mode => <Search chain={p.chain} session={p.session} initial={initial()} routes={mode === "slot"} />}</Show>
    </Show>
  </div>;
}

function Search(p: { chain: Chain; session: Session; initial: string; routes: boolean }) {
  const { session } = p, [mode, setMode] = createSignal<Mode>(p.routes ? "slot" : "handle");
  const [text, setText] = createSignal(""), [found, setFound] = createSignal<{ result: Lookup; handle: string }>();
  const [useFiles, setFiles] = createSignal(false);
  const files = () => mode() === "secret" || useFiles();
  const [turn, changeTurn] = createSignal(1);
  let revision = 0;
  onCleanup(() => { ++revision; });
  const edit = (v: string) => { ++revision; changeTurn(n => n + 1); setText(v); setFound(undefined); go.clear(); };
  const go: Doing = doing(async () => {
    const query = text(), current = revision;
    setFound(undefined);
    const loc = parseNameLocator(query);
    if (loc.kind === "ScopedSecret") throw new Error("Use the private rendezvous form in Routes.");
    if (loc.kind === "WebAttested") throw new Error("Choose Web gifts for a web identity.");
    if (loc.kind === "ScopedPublic" && !p.routes) throw new Error("Choose Routes to check a service.");
    const result = await session.resolve(query).catch(error => {
      if (current === revision) throw error;
    });
    if (!result || current !== revision) return;
    const handle = loc.kind === "ScopedPublic" ? loc.owner : loc.kind === "GlobalHandle" ? loc.handle : query.trim().toLowerCase();
    if (loc.kind === "LocalPetname" && result.kind === "Lookup" && result.of) setText("");
    setFound({ result, handle: result.kind === "Lookup" && result.of === null ? handle : "" });
  });
  const pick = (name: string) => { setFiles(false); setMode(p.routes ? "slot" : "handle"); edit("@" + name); void go.start(); };
  onMount(() => { if (/^[a-z0-9][a-z0-9-]{1,61}[a-z0-9]$/i.test(p.initial)) pick(p.initial); });
  const route = (slot: string) => {
    const name = text().trim().replace(/^@/, "").split("/")[0];
    edit("@" + (name || "org") + "/" + slot);
    setFiles(slot !== "pay" && slot !== "sol");
  };
  const set = (m: Mode) => { setMode(m); setFiles(false); edit(""); };
  return <div class="columns found">
    <Panel title={p.routes ? "Routed services" : "Look somebody up"}>
      <Show when={p.routes} fallback={<p class="fine">The node sees when you look. To check the answer yourself, use a snapshot of the directory.</p>}>
        <Tabs name="Route type" of={[["slot", "Public service"], ["secret", "Private rendezvous"]]} value={mode()} set={set} />
      </Show>
      <form class="form" onSubmit={e => { e.preventDefault(); if (!files()) void go.start(); }}>
        <Show when={mode() === "secret"} fallback={
          <Field name={p.routes ? "Service or saved name" : "Handle or petname"} value={text()} set={edit}
            placeholder={p.routes ? "@org/pay" : "@alice"} help={p.routes ? "Check the specific service before using it. Choose a path to fill it in." : "Use ~ to search by your private name for someone."} />
        }>
          <label class="field"><span>Secret rendezvous</span><span class="box"><input type="password" autocomplete="off" spellcheck={false} value={text()} onInput={e => edit(e.currentTarget.value)} /></span><small>Use a test secret and path. The secret stays in this browser.</small></label>
        </Show>
        <Show when={p.routes && mode() === "slot"}>
          <div class="actions"><For each={["pay", "evm", "agent", "guard", "sol", "custody"]}>{slot =>
            <button type="button" onClick={() => route(slot)}>/{slot}</button>}</For></div>
          <p class="fine">Payments and Solana addresses can use the current directory. Other services need a signed record or pinned snapshot.</p>
        </Show>
        <Show when={mode() !== "secret"}>
          <label class="check"><input type="checkbox" checked={useFiles()} onChange={e => { setFiles(e.currentTarget.checked); edit(text()); }} /> Use a verified snapshot or record file</label>
        </Show>
        <Show when={!files()}><Go of={go} name="Look it up" busy="Checking…" disabled={!text().trim()} /></Show>
      </form>
      <Show when={files() && turn()} keyed>{_turn => <LivingExchange session={session} mode={mode()} text={text()} clearSecret={() => setText("")} />}</Show>
      <Show when={found()} keyed>{f => <div class="found" aria-live="polite">
        <Answer result={f.result} handle={f.handle} session={session} again={() => { if (f.result.kind === "Lookup" && f.result.of) pick(f.result.of.name); }} />
      </div>}</Show>
    </Panel>
    <div class="stack">
      <Show when={!p.routes} fallback={
        <Panel title="Local petname book" note="Save a verified person under a private name. This browser encrypts petnames and lists only public handles.">
          <p class="fine">Lookalike names can impersonate a contact. A collision with a different saved owner blocks lookup or saving. Confirm changes with the person directly.</p>
          <Show when={session.me()} fallback={<a href="#/you">Open your wallet to use contacts</a>}>
            <People session={session} pick={pick} pay="Look up" />
          </Show>
        </Panel>
      }>
        <Show when={directoryWrite(p.chain, "directoryV2") || directoryWrite(p.chain, "directory")} fallback={<p class="empty" role="status">You can look up names. Registration requires a proof for the directory on this network.</p>}>
          <Show when={good(session.view()?.account)} fallback={<Panel title="Register a handle"><p>Give people a name they can pay. Anyone who guesses it can find both public accounts.</p><a href="#/you">Open your account</a></Panel>}>
            <YourName chain={p.chain} session={session} />
          </Show>
          <Show when={session.view()?.letters.length}><Panel title="Payments to your names">
            <ul class="rows"><For each={session.view()?.letters}>{letter => <Waits session={session} of={letter} />}</For></ul>
          </Panel></Show>
        </Show>
      </Show>
    </div>
  </div>;
}

/** An upload ID is a local filter. A name or a private ticket never enters
 * the request. chain.batch checks the certificate and published data. */
export function DirectoryProofs(p: { chain: Chain; upload?: string | undefined }) {
  const [seq, setSeq] = createSignal(""), [id, setId] = createSignal("");
  const [checked, setChecked] = createSignal<{ seq: number; url: string; anchor: string | undefined; receipts: ReturnType<typeof registrations> }>();
  const result = () => {
    const c = checked();
    return c && c.url === p.chain.url() && c.anchor === p.chain.network()?.anchor ? c : undefined;
  };
  const query = doing(async () => {
    const input = seq(), n = input.trim() || (p.chain.state()?.batches ? String(BigInt(p.chain.state()!.batches) - 1n) : "");
    if (!/^(0|[1-9]\d*)$/.test(n) || !Number.isSafeInteger(Number(n))) throw new Error("Choose an existing batch number.");
    const url = p.chain.url(), anchor = p.chain.network()?.anchor;
    setChecked();
    const batch = await p.chain.batch(Number(n));
    if (input !== seq()) return;
    if (url !== p.chain.url() || anchor !== p.chain.network()?.anchor) throw new Error("Network changed. Check the batch again.");
    setChecked({ seq: batch.seq, url, anchor, receipts: registrations(batch.raw.data_hex) });
  });
  const filtered = () => result()?.receipts.filter(r => !id().trim() || r.id === id().trim().toLowerCase());
  return <Panel title="Registration receipts">
    <Lenses verify={<p class="fine">Each secret sketch checks four field projections before decryption. Any failure consumes all three sketches.</p>}
      wire={<Facts of={[["Snapshot", "DRGACT04"], ["Blind request", "DRGBLD04 with request proof and ticket signature"], ["Reply order", "Gap → header → blob"]]} />}>
      <p>Check the batch that processed the last part of your upload. The ID filter runs here on your device.</p>
      <details><summary>Directory protocol</summary>
        <Facts of={[
          ["Committee", "Rank-12 TOPRF with a request circuit proof"],
          ["Private lookup", "3-table vPIR with 4 secret probes each"],
          ["Web gifts", "Mode E allows one claim per authenticated slot"],
        ]} />
      </details>
      <details class="chapter"><summary>Solana vault registration status</summary>
        <p class="fine">Manifest first, then up to 64 parts in any order within the next 2,048 inbox entries. The final part runs before batch actions.</p>
        <div class="form">
          <Field name="Batch number" value={seq()} set={v => { setSeq(v); setChecked(); query.clear(); }}
            placeholder="Latest batch" numeric />
          <Show when={p.upload}><button type="button" onClick={() => setId(p.upload!)}>Use my prepared upload ID</button></Show>
          <details><summary>{id() ? "Filtering by upload ID" : "Filter by upload ID"}</summary>
            <Field name="Upload ID (optional, local only)" value={id()} set={setId} />
          </details>
          <Go of={query} name="Check batch" busy="Checking…" quiet
            disabled={!!id().trim() && !/^[a-f0-9]{64}$/i.test(id().trim())} />
          <Show when={result()}>{r => <>
            <a href={"#/network/batch/" + r().seq}>Checked batch {r().seq}</a>
            <For each={filtered()} fallback={<p role="status">No matching outcome in this batch.</p>}>
              {item => <details><summary>{item.status}</summary><Copy text={item.id} what="upload ID" /></details>}
            </For>
          </>}</Show>
        </div>
      </details>
    </Lenses>
  </Panel>;
}
