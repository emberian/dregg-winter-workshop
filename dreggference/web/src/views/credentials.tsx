// SPDX-License-Identifier: AGPL-3.0-or-later
// Credentials: a licence from this device's own wallet (`./device_credential.tsx`), and the test issuer's credential with the doors that ask for one.
import { For, Match, Show, Switch, createMemo, createResource, createSignal } from "solid-js";
import type { Review } from "../../wallet-ext/src/core";
import { type Act, type NodeDesk, type NodePolicy, type Policy, demoAttributes, policyOf } from "../../wallet-ext/src/credentials";
import { partsOf } from "../admission";
import type { Chain } from "../chain";
import { base58, count, said, short, size, sol, some, units } from "../format";
import { lens } from "../lens";
import type { Session } from "../session";
import {
  Choice,
  Copy,
  type Fact,
  Facts,
  Field,
  Go,
  Panel,
  bad,
  doing,
  good,
} from "../ui";
import { DeviceCredential } from "./device_credential";

const NAMES = ["Age", "Region", "Person", "Accredited", "Day of issue", "Serial number"];
const reads = (i: number, v: string) => i === 1 ? `${v} (ISO 3166-1)` : i === 2 || i === 3 ? (v === "1" ? "yes" : "no") : i === 4 ? new Date(Number(v) * 86_400_000).toLocaleDateString() : v;
type Door = "faucet" | "poll" | "pool";
const DOORS: Record<Door, string> = { faucet: "The faucet", poll: "The poll", pool: "The gated pool" };

export function Credentials(p: { chain: Chain; session: Session }) {
  const { chain, session } = p;

  const [desk, { refetch }] = createResource(
    () => (chain.state() && chain.runs().credentials ? ([chain.url(), chain.state()!.batches] as const) : undefined),
    () => chain.node().credentials().catch(e => ({ error: said(e) })),
  );
  const now = () => good(desk.latest);
  const [held, { refetch: again }] = createResource(
    () => (chain.state() && chain.runs().credentials ? session.me()?.address : undefined),
    () => session.credentials.list().then(async l => ({ all: l, whole: await session.credentials.whole() })).catch(e => ({ error: said(e) })),
  );
  const mine = () => good(held.latest);
  const changed = async () => { await Promise.all([refetch(), again()]); };

  return <div class="bn">
    <div class="lens-head">
      <div>
        <h1>Credentials &amp; Zero-PII Doors</h1>
        <Show when={lens() !== "trade"}>
          <p class="lead">Show a door or venue that you may pass, and nothing else of who you are.</p>
        </Show>
      </div>
    </div>

    <DeviceCredential session={session} />
    <Show when={bad(desk.latest)}>{e => <p class="banner" role="alert">{e()}</p>}</Show>
    <Show
      when={now()}
      fallback={
        <Show when={!chain.state()}>
          <p class="empty">Connect a node with credentials enabled to enroll test credentials and present at live doors.</p>
        </Show>
      }
    >{d => <div class="columns">
      <div class="stack">
        <Panel title="Your credential">
          <Switch>
            <Match when={!session.me()}><p class="empty">Open a wallet first. The credential is kept on this device, sealed.</p></Match>
            <Match when={session.elsewhere()}><p class="empty">The wallet is on another network.</p></Match>
            <Match when={bad(held.latest)}>{e => <p class="outcome" data-is="failed" role="alert">{e()}</p>}</Match>
            <Match when={mine()}>{h => <><Show when={h().all.length} fallback={<p class="empty">This wallet has none yet.</p>}><Held whole={h().whole} era={d().era} standing={h().all[0]!.standing} /></Show>
              <Enroll session={session} then={changed} any={h().all.length > 0} /></>}</Match>
          </Switch>
        </Panel>
        <Show when={mine()?.all.length}><At desk={d()} session={session} which={mine()!.whole?.[0]?.slot} /></Show>
      </div>
      <div class="stack">
        <Show when={mine()?.all.length}>
          <Faucet desk={d()} session={session} chain={chain} then={refetch} />
          <Poll desk={d()} session={session} chain={chain} then={refetch} />
          <Show when={d().venues.pool} fallback={<Panel title="The gated pool"><p class="empty">This network has no pool that asks for a credential.</p></Panel>}>{pool => <Pool session={session} chain={chain} asks={pool()} />}</Show>
          <Show when={session.credentials.handed()}>{a => <Left admission={a()} />}</Show>
        </Show>
      </div>
    </div>}</Show>
  </div>;
}

function Held(p: { whole: { attrs: string[]; slot: string; issuer: string }[] | undefined; era: string; standing: { era: string; among: number } | null }) {
  const facts = (): Fact[] => {
    const c = p.whole?.[0];
    return [
      ...(c ? [...c.attrs.map((v, i): Fact => [NAMES[i]!, reads(i, v)]), ["Its place in the issuer's list", c.slot] as Fact, ["Issuer", <Copy text={c.issuer} what="the issuer's key" />] as Fact] : []),
      ["Stands", p.standing ? `in the issuer's list of day ${p.standing.era}, one of ${count(p.standing.among)}` : "in no list of today: the issuer has revoked it", p.standing ? "good" : "bad"],
    ];
  };
  return <><Facts of={facts()} /><Show when={!p.whole}><p class="fine">The extension shows what is in it, in its own window. This page is not told.</p></Show></>;
}

function Enroll(p: { session: Session; then: () => Promise<void>; any: boolean }) {
  const [open, setOpen] = createSignal(!p.any), [age, setAge] = createSignal("34"), [region, setRegion] = createSignal("756"), [accredited, setAccredited] = createSignal(false);
  const go = doing(async () => {
    const [a, r] = [age(), region()].map(t => /^\d{1,3}$/.test(t.trim()) ? Number(t) : undefined);
    if (a === undefined || r === undefined) throw new Error("Age and region are numbers of up to three digits.");
    const s = await p.session.credentials.enroll(demoAttributes({ age: a, region: r, human: true, accredited: accredited() }));
    setOpen(false);
    await p.then();
    return `Enrolled, as one of ${count(s.among)}.`;
  });
  return <Show when={open()} fallback={<p class="fine"><button type="button" class="text" onClick={() => setOpen(true)}>Get another test credential</button></p>}>
    <form class="form" onSubmit={e => { e.preventDefault(); void go.start(); }}>
      <div class="pair"><Field name="Age" value={age()} set={setAge} numeric /><Field name="Region, by its ISO number" value={region()} set={setRegion} numeric help="756 is Switzerland." /></div>
      <Choice name="Accredited" of={[["no", "Not accredited"], ["yes", "Accredited"]]} value={accredited() ? "yes" : "no"} set={v => setAccredited(v === "yes")} />
      <Go of={go} name="Get a test credential" busy="Asking the issuer…" />
      <p class="fine">This issuer is for tests, and enrolls anybody under whatever they say. A real one would check a document, once. The issuer knows what it enrolled. Your wallet gives it a hash of the secret that your tags are made of, so it cannot tell whose a tag is, and a vote says no more of you than what is shown with it. The wallet shows its newest credential.</p>
    </form></Show>;
}

/** What the wallet itself says that a venue would get, before anything is proved. */
function At(p: { desk: NodeDesk; session: Session; which: string | undefined }) {
  const doors = () => (["faucet", "poll", "pool"] as const).filter(d => p.desk.venues[d] !== null), [door, setDoor] = createSignal<Door>("faucet");
  const request = createMemo((): { policy: Policy; act: Act } => {
    const at = door(), policy = policyOf(p.desk.issuer, p.desk.venues[at]!), zeros = "00".repeat(32);
    if (at === "faucet") return { policy, act: { faucet: { day: p.desk.faucet.window, to: zeros } } };
    if (at === "poll") return { policy, act: { vote: { poll: p.desk.poll.id, choice: "0", question: p.desk.poll.question, option: p.desk.poll.options[0]! } } };
    // The same credential and scope as a trade there has. The note's part comes with the trade.
    return { policy: { ...policy, association: null }, act: { once: { kind: "door", window: p.desk.era, subject: zeros } } };
  });
  const [review] = createResource(() => JSON.stringify([p.which, request()]), () => p.session.credentials.preview(request()).catch(e => ({ error: said(e) })));
  const named = (r: Review) => r.effects.filter(e => NAMES.includes(e.label)), tag = (r: Review) => r.effects.filter(e => ["The venue knows you by", "Which credential", "The issuer"].includes(e.label));
  return <Panel title="What a venue would get" note="Your wallet reads the venue's question and says what becomes of each attribute. Nothing is proved yet.">
    <div class="form"><Choice name="Venue" of={doors().map(d => [d, DOORS[d]] as const)} value={door()} set={setDoor} />
    <Switch>
      <Match when={bad(review.latest)}>{e => <p class="outcome" data-is="failed" role="alert">{e()}</p>}</Match>
      <Match when={review.state === "ready" && review.latest === undefined}><p class="empty">The extension says it in a window of its own, when you go to a venue.</p></Match>
      <Match when={good(review.latest)?.refused}>{why => <p class="outcome" data-is="failed" role="status">Your credential does not do here: {why()}. The wallet proves nothing, and the venue is not told.</p>}</Match>
      <Match when={good(review.latest)}>{r => <><Facts of={[...named(r()).map((e): Fact => [e.label, e.text, e.level === "warn" ? "bad" : /^proved/.test(e.text) ? "good" : "quiet"]), ...tag(r()).map((e): Fact => [e.label, e.text])]} />
        <Show when={door() === "pool"}><p class="fine">A trade also shows that your note is clean, and not which note it is.</p></Show></>}</Match>
    </Switch></div>
  </Panel>;
}

type Acts = { desk: NodeDesk; session: Session; chain: Chain; then: () => unknown };

function Faucet(p: Acts) {
  const [paid, setPaid] = createSignal<{ day: string; to: string; tag: string }>();
  const claim = (to: () => Promise<string>, first: boolean) => async () => {
    const day = p.desk.faucet.window, at = await to(), r = await p.session.credentials.doors().claim(at);
    if (first) setPaid({ day, to: at, tag: r.tag });
    await Promise.all([p.then(), p.session.refresh()]);
    return `The faucet pays ${base58(at).slice(0, 8)}… under the tag ${short(r.tag, 12, 4)}`;
  };
  const mine = async () => {
    // The faucet pays an account that is there.
    if (p.session.view()?.account === null) await p.session.act(l => l.open());
    return p.session.accountKey();
  };
  const go = doing(claim(mine, true)), other = doing(claim(() => p.session.credentials.elsewhere(), false));
  return <Panel title="The faucet, once a day for each credential" note={`${p.desk.faucet.lamports ? sol(p.desk.faucet.lamports) + " a claim. " : ""}${some(p.desk.faucet.acted, "credential")} came today.`}>
    <div class="form"><Go of={go} name="Claim for my account" busy="Proving on this device…" />
      <Go of={other} name="Claim again for a new address" busy="Proving on this device…" quiet />
      <p class="fine">A claim names the address that is paid. The new address belongs to nobody yet, and the tag is the same whichever it is, so the second claim of a day is refused{paid() ? <>. Yours of day {paid()!.day} is <Copy text={paid()!.tag} what="the tag" /></> : null}.</p></div>
  </Panel>;
}

function Poll(p: Acts) {
  const vote = (i: number) => doing(async () => { const r = await p.session.credentials.doors().vote(i); await p.then(); return `Counted, under the tag ${short(r.tag, 12, 4)}`; });
  return <Panel title="A poll, one vote for each credential" note={p.desk.poll.question}>
    <ul class="log"><For each={p.desk.poll.options}>{(name, i) => { const go = vote(i()); return <li><strong>{name}</strong><span>{some(p.desk.poll.tally[i()] ?? 0, "vote")}</span><Go of={go} name="Vote for this" busy="Proving on this device…" quiet /></li>; }}</For></ul>
  </Panel>;
}

function Pool(p: { session: Session; chain: Chain; asks: NodePolicy }) {
  const [amount, setAmount] = createSignal("0.1");
  const go = doing(async () => {
    const n = units(amount(), 9);
    if (!n) throw new Error("Enter an amount of SOL above zero.");
    const pays = BigInt((await p.chain.node().quote(false, n)).pays);
    return p.session.act(l => l.swap(false, n, pays * 99n / 100n));
  });
  return <Panel title="The gated pool" note={`For people of region ${p.asks.shown[1]} who are ${p.asks.range[0]} or older, and for notes that are not in the bad set.`}>
    <div class="form"><Field name="Give" unit="SOL" value={amount()} set={setAmount} numeric />
      <Go of={go} name="Trade a private note" busy="Proving on this device…" />
      <p class="fine">Your wallet proves the spend, your credential, and that the note is yours and clean. Everybody who makes or checks the batch checks all of it. The credential tag for a pool trade is zero. The venue sees the disclosed attributes and the proof tied to this spend. Get test notes under <a href="#/cash">Private balance</a>.</p></div>
  </Panel>;
}

/** What left the device the last time, by the bytes that were handed in. */
function Left(p: { admission: string }) {
  const read = createMemo(() => { try { return partsOf(p.admission); } catch (e) { return { error: said(e) }; } });
  const facts = (): Fact[] => {
    const r = good(read());
    if (!r) return [];
    const { mask, attributes, range, scope, tag } = r.shown;
    return [
      ...attributes.map((v, i): Fact => mask >> BigInt(i) & 1n ? [NAMES[i]!, reads(i, String(v)), "bad"] : [NAMES[i]!, i === 0 ? `not there. It is proved to be from ${range[0]} to ${range[1]}` : "not there", "quiet"]),
      ["Scope", <Copy text={scope} what="the scope" head={12} />], ["Tag", <Copy text={tag} what="the tag" head={12} />],
    ];
  };
  const sum = () => good(read())?.parts.reduce((n, x) => n + x.bytes, 0) ?? 0;
  return <Panel title="What left this device" note="Read out of the message that your wallet handed in, and not out of what it says about it.">
    <Show when={good(read())} fallback={<p class="outcome" data-is="failed" role="alert">{bad(read())}</p>}>{r => <>
      <Facts of={facts()} />
      <details class="found"><summary>All {size(r().total)} of it, in {r().parts.length} parts</summary>
        <table class="plain-table"><thead><tr><th>Part</th><th>What it is</th><th>Bytes</th></tr></thead>
          <tbody><For each={r().parts}>{x => <tr><td>{x.name}</td><td>{x.what}{x.value !== undefined && <>: {x.value.length > 40 ? <Copy text={x.value} what={x.name} /> : x.value}</>}</td><td>{count(x.bytes)}</td></tr>}</For></tbody></table>
        <p class="fine">The parts add up to {count(sum())} bytes, which is the whole message. Beside it the request names what it is for: the day and the address, the option, or the trade's terms.</p></details>
    </>}</Show>
  </Panel>;
}
