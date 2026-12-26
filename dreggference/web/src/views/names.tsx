// SPDX-License-Identifier: AGPL-3.0-or-later
// Names: looking somebody up, paying them by theirs, taking one, and what the user calls people. Who a name is of is looked up in this page against the certified ledger.
import { For, type JSX, Match, Show, Switch, createResource, createSignal, onMount } from "solid-js";
import type { Letter } from "../../wallet-ext/src/ledger";
import type { Chain } from "../chain";
import { base58, count, said, size } from "../format";
import { directory, objectHref } from "../objects";
import type { Session } from "../session";
import { Copy, type Doing, type Fact, Facts, Field, Go, Panel, bad, doing, good } from "../ui";

// Refresh the contact list when a name is saved, even if the wallet address is unchanged.
const [contactRevision, bumpContacts] = createSignal(0);

/** What the user sees of whoever has a name, before anything is paid. */
export type Somebody = NonNullable<Awaited<ReturnType<Session["find"]>>>;
export function Who(p: { session: Session; of: Somebody; changed: () => void; destination?: "solana" | "payment" | "directory" }) {
  const [petname, setPetname] = createSignal("");
  const save = doing(async () => { await p.session.save(petname().trim() || p.of.name); bumpContacts(n => n + 1); p.changed(); });
  const sure = doing(async () => { const was = p.of.savedAs; if (was) { await p.session.save(was, true); bumpContacts(n => n + 1); } p.changed(); });
  const addresses = (): Fact[] => {
    const facts: Fact[] = [], { account, solana } = p.of;
    if (p.destination !== "solana") facts.push(["Solana²", account ? <Copy text={base58(account)} what="the Solana² account" /> : "No account"]);
    if (p.destination === "solana" || p.destination === "directory")
      facts.push(["Solana", solana ? <Copy text={base58(solana)} what="the Solana address" /> : "No address"]);
    return facts;
  };
  return <div class="somebody">
    <p><strong>@{p.of.name}</strong> <Show when={p.of.petname} fallback={<Show when={!p.of.warning}><span class="quiet">not saved</span></Show>}>{n => <span class="saved">Saved as {n()}</span>}</Show></p>
    <Facts of={addresses()} />
    <Show when={p.destination === "directory" && !p.of.warning && p.of.account}>
      {a => <p class="fine"><a href={"#/network/account/" + base58(a())}>View account history</a> (shares the account address with the node)</p>}
    </Show>
    <Show when={p.destination === "directory" && p.of.payment && !p.of.warning}>
      <p class="fine">Use <Copy text={"@" + p.of.name} what="the name" head={64} tail={0} /> in <a href="#/you/pay">Payments</a>.</p>
    </Show>
    <Switch>
      <Match when={p.of.warning}>{w => <><p class="banner" role="alert">{w()}</p>
        <Show when={p.of.savedAs}><p class="fine">Ask them, in a way you trust, whether they changed it. If they did, save the new owner.</p><Go of={sure} name="Save the new owner" quiet /></Show></>}</Match>
      <Match when={!p.of.petname && !p.session.me()}><p class="fine">Anybody can take any free name. Check with them that this one is theirs.</p></Match>
      <Match when={!p.of.petname}><p class="fine">Anybody can take any free name. Check with them that this one is theirs. If you save them, this page warns you when the name changes hands.</p>
        <div class="form" onKeyDown={e => { if (e.key === "Enter" && e.target instanceof HTMLInputElement) { e.preventDefault(); void save.start(); } }}><Field name="Save as" value={petname()} set={setPetname} placeholder={p.of.name} /><Go of={save} name="Save" quiet /></div></Match>
    </Switch>
  </div>;
}

/** Take a name, or see the one there is. */
export function YourName(p: { chain: Chain; session: Session }) {
  const { session } = p, [name, setName] = createSignal(""), names = () => session.view()?.names ?? [];
  const go = doing(async () => { await session.act(x => x.takeName(name())); setName(""); return "It is yours."; });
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
      const drop = doing(async () => { mutate(await p.session.forget(x.petname)); });
      return <li><strong>{x.petname}</strong><div><small>@{x.name}</small></div><div class="actions"><button type="button" onClick={() => p.pick(x.name ?? "")}>{p.pay ?? "Pay"}</button><Go of={drop} name="Remove" quiet /></div></li>;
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
  const named = () => text().trim().startsWith("@");
  const look = doing(async () => {
    const query = text(), result = await known(session, query);
    if (text() === query) setFound(result);
  });
  return {
    text, named, found, look, want,
    write: (v: string) => { write(v); setFound(undefined); look.clear(); },
    /** The address in hex, once a name was looked up and nothing is wrong with it. */
    at: (): string | undefined => { const f = found(); return named() && f && !f.warning ? f[want] ?? undefined : undefined; },
  };
}
export type Addressed = ReturnType<typeof addressed>;
/** Whoever has the name that was typed, or why there is nobody. */
async function known(session: Session, text: string): Promise<Somebody> {
  const f = await session.find(text);
  if (!f) throw new Error(f === null ? `Nobody has the name ${text.trim()}.` : "Nobody has taken a name on this network yet.");
  return f;
}
/** A field for an address or a name. A name is looked up and shown before anything goes to it. */
export function To(p: { session: Session; of: Addressed; name: string; placeholder: string; help?: JSX.Element }) {
  return <><Field name={p.name} value={p.of.text()} set={p.of.write} placeholder={p.placeholder} help={p.help} />
    <Show when={p.of.named()}><Show when={p.of.found()} fallback={<Go of={p.of.look} name="Look it up" busy="Checking it against the ledger…" quiet />}>{f => <Who session={p.session} of={f()} destination={p.of.want} changed={() => void p.of.look.start()} />}</Show></Show></>;
}

/** What the node was asked for the last look-up. Nothing in it is of the name. */
function Seen(p: { of: ReturnType<Session["looked"]> }) {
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
      <Show when={JSON.stringify([p.at, p.chain.network()?.vault, p.session.me()?.address])} keyed>
        {_identity => <NameDirectory chain={p.chain} session={p.session} initial={p.at ?? ""} />}
      </Show>
    </Show>
  </>;
}

// A public @name search can arrive by URL. Local lookups and saved contacts never write it.
function NameDirectory(p: { chain: Chain; session: Session; initial: string }) {
  const { session } = p, [text, setText] = createSignal(""), [found, setFound] = createSignal<{ of: Somebody | null | undefined; name: string; how: ReturnType<Session["looked"]> }>();
  const go: Doing = doing(async () => {
    const query = text(), name = query.trim().replace(/^@/, "").toLowerCase();
    setFound(undefined);
    const of = await session.find(query);
    if (text() === query) setFound({ of, name, how: session.looked() });
  });
  const pick = (name: string) => { setText("@" + name); void go.start(); };
  onMount(() => { if (p.initial) pick(p.initial); });
  return <div class="columns">
      <Panel title="Look somebody up" note="Find a Solana² account or Solana address. The node sees when you search. Your browser hides the name.">
        <form class="form" onSubmit={e => { e.preventDefault(); void go.start(); }}><Field name="Name" value={text()} set={v => { setText(v); setFound(undefined); go.clear(); }} placeholder="@alice" /><Go of={go} name="Look it up" busy="Checking it against the ledger…" /></form>
        <Show when={found()}>{f => <><div class="found" aria-live="polite"><Switch>
          <Match when={f().of}>{w => <Who session={session} of={w()} destination="directory" changed={() => void go.start()} />}</Match>
          <Match when={f().of === null}><p>Nobody has <strong>@{f().name}</strong> on this network.</p></Match>
          <Match when={true}><p>The node reports no registered names on this network.</p></Match></Switch></div><Seen of={f().how} /></>}</Show>
      </Panel>
      <div class="stack">
        <Show when={session.view()?.letters.length}><Panel title="Payments to your names">
          <ul class="rows"><For each={session.view()?.letters}>{letter => <Waits session={session} of={letter} />}</For></ul>
        </Panel></Show>
        <Show when={good(session.view()?.account)} fallback={<Panel title="Take a name"><p class="empty">Register a name for your account so people can pay you by name. Anyone who guesses it can find your Solana² account and Solana address.</p><a href="#/you">Open your account</a></Panel>}><YourName chain={p.chain} session={session} /></Show>
        <Show when={session.me()}><Panel title="People you saved" note="This browser stores your contacts and warns you if a name changes hands."><People session={session} pick={pick} pay="Look up" /></Panel></Show>
      </div>
    </div>;
}
