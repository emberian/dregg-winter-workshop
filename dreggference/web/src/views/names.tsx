// SPDX-License-Identifier: AGPL-3.0-or-later
// Names: looking somebody up, paying them by theirs, taking one, and what the user calls people. Who a name is of is looked up in this page against the certified ledger.
import { For, type JSX, Match, Show, Switch, createResource, createSignal } from "solid-js";
import type { Pin } from "../../wallet-ext/src/names";
import type { Letter } from "../../wallet-ext/src/ledger";
import type { Chain } from "../chain";
import { base58, count, size } from "../format";
import type { Session } from "../session";
import { Copy, type Doing, Field, Go, Panel, doing } from "../ui";

/** What the user sees of whoever has a name, before anything is paid. */
export type Somebody = NonNullable<Awaited<ReturnType<Session["find"]>>>;
export function Who(p: { session: Session; of: Somebody; changed: () => void }) {
  const [petname, setPetname] = createSignal("");
  const save = doing(async () => { await p.session.save(petname().trim() || p.of.name); p.changed(); });
  const sure = doing(async () => { const was = p.of.savedAs; if (was) await p.session.save(was, true); p.changed(); });
  return <div class="somebody">
    <p><strong>@{p.of.name}</strong> <Show when={p.of.petname} fallback={<Show when={!p.of.warning}><span class="quiet">not saved</span></Show>}>{n => <span class="saved">Saved as {n()}</span>}</Show></p>
    <Show when={p.of.account} fallback={<p class="fine">This name says no account to pay.</p>}>{a => <p class="fine">Pays to <Copy text={base58(a())} what="the account's address" head={8} tail={8} /></p>}</Show>
    <Switch>
      <Match when={p.of.warning}>{w => <><p class="banner" role="alert">{w()}</p>
        <Show when={p.of.savedAs}><p class="fine">Ask them, in a way you trust, whether they changed it. If they did, save the new owner.</p><Go of={sure} name="Save the new owner" quiet /></Show></>}</Match>
      <Match when={!p.of.petname && !p.session.me()}><p class="fine">Anybody can take any free name. Check with them that this one is theirs.</p></Match>
      <Match when={!p.of.petname}><p class="fine">Anybody can take any free name. Check with them that this one is theirs. If you save them, this page warns you when the name changes hands.</p>
        <form class="form" onSubmit={e => { e.preventDefault(); void save.start(); }}><Field name="Save as" value={petname()} set={setPetname} placeholder={p.of.name} /><Go of={save} name="Save" quiet /></form></Match>
    </Switch>
  </div>;
}

/** Take a name, or see the one there is. */
export function YourName(p: { chain: Chain; session: Session }) {
  const { session } = p, [name, setName] = createSignal(""), names = () => session.view()?.names ?? [];
  const go = doing(async () => { await session.act(x => x.takeName(name())); setName(""); return "It is yours."; });
  return <Panel title={names().length ? "Your name" : "Take a name"} note="People can pay you by a name in place of a long address.">
    <Show when={names().length}><ul class="rows"><For each={names()}>{n => <li><strong>@{n}</strong><div><small>Pays into this account</small></div></li>}</For></ul></Show>
    <form class="form" onSubmit={e => { e.preventDefault(); void go.start(); }}>
      <Field name={names().length ? "Another name" : "Name"} value={name()} set={setName} placeholder="alice" help="3 to 63 letters, digits and hyphens" />
      <Go of={go} name="Take it" busy="Proving it and waiting for a batch…" quiet={names().length > 0} />
    </form>
    <Show when={!names().length}><p class="fine">If you took a name with this wallet in another browser, enter it here and this browser finds it again.</p></Show>
    <p class="fine">Whoever looks your name up sees your account here and your address on Solana. The ledger does not show the name itself, but somebody who guesses it can check the guess.</p>
  </Panel>;
}

/** The people the user saved. */
export function People(p: { session: Session; pick: (name: string) => void; pay?: string }) {
  const [list, { mutate }] = createResource(() => p.session.view() ? p.session.me()?.address : undefined, () => p.session.people().catch((): Pin[] => []));
  return <Show when={list()?.length} fallback={<Show when={p.pay}><p class="empty">Nobody yet. Look somebody up and save them.</p></Show>}><div><Show when={!p.pay}><h3>Saved people</h3></Show><ul class="rows">
    <For each={list()}>{x => {
      const drop = doing(async () => { mutate(await p.session.forget(x.petname)); });
      return <li><strong>{x.petname}</strong><div><small>@{x.name}</small></div><div class="actions"><button type="button" onClick={() => p.pick(x.name ?? "")}>{p.pay ?? "Pay"}</button><Go of={drop} name="Remove" quiet /></div></li>;
    }}</For></ul></div></Show>;
}

/** A payment that waits for a name of this wallet. */
export function Waits(p: { session: Session; of: Letter }) {
  const take = doing(async () => { await p.session.act(l => l.take(p.of.seed)); });
  return <li><strong>A payment</strong><div><span>Sent to your name</span><small>You see how much when you take it. Asking the node before would tell it that this payment is yours. The sender can take it back until then</small></div><Go of={take} name="Take it" busy="Taking it, a few seconds…" /></li>;
}

/** What `@name` stands for, or an address as it was typed. */
export function addressed(session: Session, want: "payment" | "solana") {
  const [text, write] = createSignal(""), [found, setFound] = createSignal<Somebody>();
  const named = () => text().trim().startsWith("@");
  const look = doing(async () => { setFound(await known(session, text())); });
  return {
    text, named, found, look,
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
    <Show when={p.of.named()}><Show when={p.of.found()} fallback={<Go of={p.of.look} name="Look it up" busy="Checking it against the ledger…" quiet />}>{f => <Who session={p.session} of={f()} changed={() => void p.of.look.start()} />}</Show></Show></>;
}

/** What the node was asked for the last look-up. Nothing in it is of the name. */
function Seen(p: { of: ReturnType<Session["looked"]> }) {
  const alone = () => p.of.looks.some(l => l.what === "GET /names/whole");
  return <div class="answer"><h3>What the node was asked</h3>
    <table class="plain"><thead><tr><th scope="col">Request</th><th scope="col">Sent</th><th scope="col">Received</th></tr></thead>
      <tbody><For each={p.of.looks}>{l => <tr><td class="mono">{l.what}</td><td class="n">{l.up ? size(l.up) : "nothing"}</td><td class="n">{size(l.down)}</td></tr>}</For></tbody></table>
    <p class="fine">{alone() ? `Your browser fetched the whole directory${p.of.names ? `, ${count(p.of.names)} ${p.of.names === 1 ? "name" : "names"},` : ""} and looked in it here. The requests are the same whichever name you look up.`
      : p.of.looks.length > 1 ? "The queries are encrypted under a key that your browser made. The node computes each answer over its whole table and cannot read which row you wanted. The sizes are the same whichever name you look up."
      : "The directory is the one your browser has already, so it looked in that."} The node learns that you looked, and when.</p>
    <p class="fine">Your browser checked the answer against the ledger's state, which the committee signed. A node that shows another owner, or hides a name, is found out.</p></div>;
}

/** Names on a page of their own. */
export function Names(p: { chain: Chain; session: Session; embedded?: boolean }) {
  const { session } = p, [text, setText] = createSignal(""), [found, setFound] = createSignal<{ of: Somebody | null | undefined; name: string; how: ReturnType<Session["looked"]> }>();
  const go: Doing = doing(async () => { const name = text().trim().replace(/^@/, "").toLowerCase(); setFound(undefined); const of = await session.find(text()); setFound({ of, name, how: session.looked() }); });
  const pick = (name: string) => { setText("@" + name); void go.start(); };
  return <><Show when={p.embedded} fallback={<h1>Names</h1>}><h2 class="part">Names</h2></Show>
    <p class="lead">A name stands for somebody's account here, their Solana address and their private payment address. You can look one up without telling the network which.</p>
    <div class="columns"><div class="stack">
      <Panel title="Look somebody up">
        <form class="form" onSubmit={e => { e.preventDefault(); void go.start(); }}><Field name="Name" value={text()} set={v => { setText(v); setFound(undefined); go.clear(); }} placeholder="@alice" /><Go of={go} name="Look it up" busy="Checking it against the ledger…" /></form>
        <Show when={found()}>{f => <><div class="found"><Switch>
          <Match when={f().of}>{w => <Who session={session} of={w()} changed={() => void go.start()} />}</Match>
          <Match when={f().of === null}><p>Nobody has <strong>@{f().name}</strong>. The directory shows the two names around the gap where it would be.</p></Match>
          <Match when={true}><p>Nobody has taken a name on this network yet, says the node.</p></Match></Switch></div><Seen of={f().how} /></>}</Show>
      </Panel></div>
      <div class="stack"><Show when={session.view()?.account} fallback={<Panel title="Take a name"><p class="empty">A name goes with an account. <a href={p.chain.runs().notes ? "#/crossing" : "#/"}>Open yours first</a>.</p></Panel>}><YourName chain={p.chain} session={session} /></Show>
        <Show when={session.me()}><Panel title="People you saved" note="What you call them is kept in this browser. A name that looks like one of these is refused, and you are warned when a saved name has another owner."><People session={session} pick={pick} pay="Look up" /></Panel></Show></div></div></>;
}
