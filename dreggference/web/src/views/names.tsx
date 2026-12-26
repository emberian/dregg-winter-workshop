// SPDX-License-Identifier: AGPL-3.0-or-later
// Names: looking somebody up, paying them by theirs, taking one, and what the user calls people. Who a name is of is looked up in this page against the certified ledger.
import { For, type JSX, Match, Show, Switch, createResource, createSignal, onCleanup, onMount } from "solid-js";
import type { Letter } from "../../wallet-ext/src/ledger";
import type { Chain } from "../chain";
import { base58, count, said, size } from "../format";
import { directory, objectHref } from "../objects";
import { registrations } from "../lib/naming_status";
import { ProofLenses } from "./proof_inspector";
import { ShadowError } from "../lib/naming_client";
import type { Exchange, ExchangeResult, Start } from "../lib/naming_v2";
import type { Lookup } from "../lib/naming_book";
import { parseNameLocator } from "../lib/zooko_resolver";
import type { Session } from "../session";
import { Copy, type Doing, type Fact, Facts, Field, Go, Panel, Tabs, bad, doing, good } from "../ui";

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

/** Take a name, or see the one there is. */
export function YourName(p: { chain: Chain; session: Session }) {
  const { session } = p, [name, setName] = createSignal(""), names = () => session.view()?.names ?? [];
  const go = doing(async () => {
    const input = name().trim(), locator = parseNameLocator(input.startsWith("@") ? input : "@" + input);
    if (locator.kind !== "GlobalHandle") throw new Error("Choose a public handle to register.");
    await session.act(x => x.takeName(locator.handle));
    setName(""); return "It is yours.";
  });
  return <Panel title={names().length ? "Your name" : "Take a name"} note="Let people pay you by name instead of copying your address.">
    <Show when={names().length}><ul class="rows"><For each={names()}>{n => <li><strong>@{n}</strong><div><small>Pays into this account</small></div></li>}</For></ul></Show>
    <form class="form" onSubmit={e => { e.preventDefault(); void go.start(); }}>
      <Field name={names().length ? "Another name" : "Name"} value={name()} set={v => { setName(v); go.clear(); }} placeholder="alice" help="Use 3 to 63 letters, digits or hyphens. Start and end with a letter or digit." />
      <Go of={go} name="Take it" busy="Proving it and waiting for a batch…" quiet={names().length > 0} />
    </form>
    <Show when={!names().length}><p class="fine">Already registered a name in another browser? Enter it here to find it again.</p></Show>
    <p class="fine">Anyone who knows or guesses your name can look up your Solana² account and Solana address.</p>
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
      : p.of.looks.some(l => l.what === "POST /names/ask") ? "Your browser sent encrypted queries of the same size for every name."
      : "The node reported an empty directory."} <a href="#/docs/privacy">What the node can see</a></p>
    <table class="stacks"><thead><tr><th scope="col">Request</th><th scope="col">Sent</th><th scope="col">Received</th></tr></thead>
      <tbody><For each={p.of.looks}>{l => <tr><td class="mono" data-name="Request">{l.what}</td><td class="n" data-name="Sent">{size(l.up)}</td><td class="n" data-name="Received">{size(l.down)}</td></tr>}</For></tbody></table>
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
      <Show when={!p.session.opening() && JSON.stringify([p.at, p.chain.network()?.vault, p.session.me()?.address])} keyed>
        {_identity => <NameDirectory chain={p.chain} session={p.session} initial={p.at ?? ""} />}
      </Show>
    </Show>
  </>;
}

const modes = [["handle", "@handle"], ["slot", "@owner/slot"], ["secret", "secret:"], ["web", "Web identity"]] as const;
type Mode = typeof modes[number][0];
const hints = {
  handle: ["@alice", "Enter a handle, a saved name with ~, or a hex or base58 address."],
  slot: ["@alice/pay", "Test v2 for /pay, /custody, /evm, /sol, /agent, /guard or /sub/name. A 64-digit owner root works without a committee."],
  secret: ["secret:…/label", "Use a test secret with 64 hex digits and a path. The secret stays in this browser."],
  web: ["github:alice", "You can also enter @alice.bsky.social or web:site/handle."],
} as const;

function Answer(p: { result: Lookup; session: Session; again: () => void; handle: string }) {
  const result = p.result;
  switch (result.kind) {
    case "WebAttested": return <p>A committee is required for <strong>{result.handle}</strong> on <strong>{result.origin}</strong>. Ownership is unverified. No payment or invitation was sent.</p>;
    case "ScopedSecret": return <p>Rendezvous format accepted ({result.depth} path segments). Secret lookup is unavailable on this directory. Nothing was sent.</p>;
    case "ScopedPublic": return <p>Use a v2 record for <strong>@{result.owner}/{result.path.join("/")}</strong>. This directory has no verified route for this path.</p>;
    case "Direct": return <><p>Direct address. No directory identity was checked.</p><Copy text={result.hex} what="the address in hex" /></>;
    case "PhishingShadowRefusal": return <p class="banner" role="alert">{new ShadowError(result).message}</p>;
    case "Lookup": return <><Switch>
      <Match when={result.of}>{w => <Who session={p.session} of={w()} destination="directory" changed={p.again} />}</Match>
      <Match when={result.of === null}><p>Nobody has <strong>@{p.handle}</strong> on this network.</p></Match>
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
      <Facts of={[
        ["Principal", <Copy text={r.principal} what="the principal" />],
        ["Sequence", r.sequence], ["Lease ends", r.expiry], ["Routes", r.routes.join(", ") || "None"],
        ...Object.entries(r.endpoint ?? {}).map(([key, value]): Fact => [key, <Copy text={value} what={key} />]),
      ]} />
    </>}</Show>
    <Show when={!answer() || step() === "ready" || step() === "blind" || step() === "query"}>
      <Show when={next()} keyed>{name => <label class="field"><span>{name}</span><input type="file" ref={picker} disabled={run.state().is === "busy"} /></label>}</Show>
      <Go of={run} name={!answer() ? "Start local test" : step() === "ready" ? goal() === "seal" ? "Seal record" : "Open record" : "Check reply"} busy="Checking…" />
    </Show>
    <Show when={answer()}><button type="button" class="text" onClick={reset}>Start over</button></Show>
    <p class="fine">The worker processes these files locally. No request is sent automatically. A snapshot needs a mirror reply. Handles and web identities also need committee replies.</p>
  </div>;
}

// Only a public @handle can arrive by URL. Private labels and secrets never go into links.
function NameDirectory(p: { chain: Chain; session: Session; initial: string }) {
  const { session } = p, [mode, setMode] = createSignal<Mode>("handle");
  const [text, setText] = createSignal(""), [found, setFound] = createSignal<{ result: Lookup; handle: string }>();
  const [useFiles, setFiles] = createSignal(false);
  const files = () => mode() === "secret" || mode() === "web" || useFiles();
  const [turn, changeTurn] = createSignal(1);
  let revision = 0;
  const edit = (v: string) => { ++revision; changeTurn(n => n + 1); setText(v); setFound(undefined); go.clear(); };
  const go: Doing = doing(async () => {
    const query = text(), current = revision;
    setFound(undefined);
    if (mode() === "secret") setText("");
    const loc = parseNameLocator(query);
    const tab = loc.kind === "WebAttested" ? "web" : loc.kind === "ScopedPublic" ? "slot" : loc.kind === "ScopedSecret" ? "secret" : "handle";
    if (mode() !== tab) throw new Error("Use the " + modes.find(([key]) => key === tab)![1] + " tab for this address.");
    const result = await session.resolve(query).catch(error => {
      if (current === revision) throw error;
    });
    if (!result || current !== revision) return;
    const handle = loc.kind === "ScopedPublic" ? loc.owner : loc.kind === "GlobalHandle" ? loc.handle : query.trim().toLowerCase();
    if (loc.kind === "LocalPetname" && result.kind === "Lookup" && result.of) setText("");
    setFound({ result, handle: result.kind === "Lookup" && result.of === null ? handle : "" });
  });
  const pick = (name: string) => { setFiles(false); setMode("handle"); edit("@" + name); void go.start(); };
  onMount(() => { if (/^[a-z0-9][a-z0-9-]{1,61}[a-z0-9]$/i.test(p.initial)) pick(p.initial); });
  return <div class="columns">
      <Panel title="Look somebody up" note="Directory lookups hide the name from the node. The node can see when you search.">
        <Tabs name="Name format" of={modes} value={mode()} set={v => { setMode(v); setFiles(false); edit(""); }} />
        <form class="form" onSubmit={e => { e.preventDefault(); if (!files()) void go.start(); }}>
          <Show when={mode() === "secret"} fallback={<Field name="Name" value={text()} set={edit} placeholder={hints[mode()][0]} help={hints[mode()][1]} />}>
            <label class="field"><span>Secret rendezvous</span><span class="box"><input type="password" autocomplete="off" spellcheck={false} placeholder={hints.secret[0]} value={text()} onInput={e => edit(e.currentTarget.value)} /></span><small>{hints.secret[1]}</small></label>
          </Show>
          <Show when={mode() === "handle" || mode() === "slot"}>
            <label><input type="checkbox" checked={useFiles()} onChange={e => { setFiles(e.currentTarget.checked); edit(text()); }} /> Test a v2 record or snapshot</label>
          </Show>
          <Show when={!files()}><Go of={go} name="Look it up" busy="Checking…" /></Show>
        </form>
        <Show when={files() && turn()} keyed>{_turn => <LivingExchange session={session} mode={mode()} text={text()} clearSecret={() => setText("")} />}</Show>
        <Show when={found()} keyed>{f => <div class="found" aria-live="polite">
          <Answer result={f.result} handle={f.handle} session={session} again={() => { if (f.result.kind === "Lookup" && f.result.of) pick(f.result.of.name); }} />
        </div>}</Show>
      </Panel>
      <div class="stack">
        <DirectoryProofs chain={p.chain} />
        <Show when={session.view()?.letters.length}><Panel title="Payments to your names">
          <ul class="rows"><For each={session.view()?.letters}>{letter => <Waits session={session} of={letter} />}</For></ul>
        </Panel></Show>
        <Show when={good(session.view()?.account)} fallback={<Panel title="Take a name"><p class="empty">Register a name for your account so people can pay you by name. Anyone who guesses it can find your Solana² account and Solana address.</p><a href="#/you">Open your account</a></Panel>}><YourName chain={p.chain} session={session} /></Show>
        <Show when={session.me()}><Panel title="People you saved" note={session.hasExtension() ? "Your private names stay encrypted in this browser, under a key that this site can use. Only public handles appear here." : "Your private names stay encrypted in this browser. Only public handles appear here."}><People session={session} pick={pick} pay="Look up" /></Panel></Show>
      </div>
    </div>;
}

/** An upload ID is a local filter. A name or a private ticket never enters
 * the request. chain.batch checks the certificate and published data. */
export function DirectoryProofs(p: { chain: Chain }) {
  const [seq, setSeq] = createSignal(""), [id, setId] = createSignal("");
  const [checked, setChecked] = createSignal<{ seq: number; url: string; anchor: string | undefined; receipts: ReturnType<typeof registrations> }>();
  const result = () => {
    const c = checked();
    return c && c.url === p.chain.url() && c.anchor === p.chain.network()?.anchor ? c : undefined;
  };
  const query = doing(async () => {
    const input = seq(), n = input.trim() || p.chain.state()?.batches || "";
    if (!/^[1-9]\d*$/.test(n) || !Number.isSafeInteger(Number(n))) throw new Error("Choose a positive batch number.");
    const url = p.chain.url(), anchor = p.chain.network()?.anchor;
    setChecked();
    const batch = await p.chain.batch(Number(n));
    if (input !== seq()) return;
    if (url !== p.chain.url() || anchor !== p.chain.network()?.anchor) throw new Error("Network changed. Check the batch again.");
    setChecked({ seq: batch.seq, url, anchor, receipts: registrations(batch.raw.data_hex) });
  });
  const filtered = () => result()?.receipts.filter(r => !id().trim() || r.id === id().trim().toLowerCase());
  return <Panel title="Oblivious naming v2">
    <ProofLenses packet="vpir" verify={<p class="fine">Each secret sketch checks four field projections before decryption. Any failure consumes all three sketches.</p>}
      wire={<Facts of={[["Snapshot", "DRGACT04"], ["Blind request", "DRGBLD03 · ticket signature"], ["Reply order", "Gap → header → blob"]]} />}>
      <Facts of={[
        ["Committee", "Rank-3 TOPRF · bounded proof of knowledge"],
        ["Private lookup", "3-table vPIR · 4 secret probes each"],
        ["Silent pre-onboarding", "Mode E · one claim per authenticated slot"],
      ]} />
      <details class="chapter"><summary>L1 forced inbox · registration status</summary>
        <p class="fine">Manifest first, then up to 64 parts in any order within 512 slots. The final part runs before batch actions.</p>
        <div class="form">
          <Field name="Batch number" value={seq()} set={v => { setSeq(v); setChecked(); query.clear(); }}
            placeholder={p.chain.state()?.batches ?? "Latest"} numeric />
          <Field name="Upload ID (optional, local only)" value={id()} set={setId} />
          <Go of={query} name="Check batch" busy="Checking…" quiet
            disabled={!!id().trim() && !/^[a-f0-9]{64}$/i.test(id().trim())} />
          <Show when={result()}>{r => <>
            <a href={"#/network/batch/" + r().seq}>Checked batch {r().seq}</a>
            <For each={filtered()} fallback={<p role="status">No matching outcome in this batch.</p>}>
              {item => <div class="lens-head"><Copy text={item.id} what="upload ID" /><strong>{item.status}</strong></div>}
            </For>
          </>}</Show>
        </div>
      </details>
    </ProofLenses>
  </Panel>;
}
