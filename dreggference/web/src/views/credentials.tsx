// SPDX-License-Identifier: AGPL-3.0-or-later
// Credentials: a licence from this device's own wallet (`./device_credential.tsx`), and the test issuer's credential with the doors that ask for one.
import { For, Match, Show, Switch, createMemo, createResource, createSignal } from "solid-js";
import type { Review } from "../../wallet-ext/src/core";
import { type Act, type NodeDesk, type NodePolicy, type Policy, demoAttributes, policyOf } from "../../wallet-ext/src/credentials";
import { partsOf } from "../admission";
import type { Chain } from "../chain";
import { base58, count, said, short, size, sol, some, units } from "../format";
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
import { Locked } from "./passkey";

const NAMES = ["Age", "Region", "Person", "Accredited", "Day of issue", "Serial number"];
const reads = (i: number, v: string) => i === 1 ? `${v} (ISO 3166-1)` : i === 2 || i === 3 ? (v === "1" ? "yes" : "no") : i === 4 ? new Date(Number(v) * 86_400_000).toLocaleDateString(undefined, { timeZone: "UTC" }) : v;
type Door = "faucet" | "poll" | "pool";
const DOORS: Record<Door, string> = { faucet: "The faucet", poll: "The poll", pool: "The gated pool" };

export function Credentials(p: { chain: Chain; session: Session }) {
  const { chain, session } = p;

  const [desk, { refetch }] = createResource(
    () => (chain.state() && chain.runs().credentials ? JSON.stringify([chain.url(), chain.state()!.batches]) : undefined),
    () => chain.node().credentials().catch(e => ({ error: said(e) })),
  );
  const now = () => good(desk.latest);
  const [held, { refetch: again }] = createResource(
    () => (chain.state() && chain.runs().credentials && !session.elsewhere() ? session.me()?.address : undefined),
    () => session.credentials.list().then(async l => ({ all: l, whole: await session.credentials.whole() })).catch(e => ({ error: said(e) })),
  );
  const mine = () => session.me() && !session.elsewhere() ? good(held.latest) : undefined;
  const changed = async () => { await Promise.all([refetch(), again()]); };

  return <>
    <h1>Credentials</h1>
    <Locked session={session} />
    <Show when={chain.runs().credentials} fallback={
      <div class="columns">
        <DeviceCredential session={session} />
        <Panel title="Test credentials">
          <Switch fallback={<p class="empty" role="status">Looking for an issuer…</p>}>
            <Match when={chain.link().is === "down"}><p class="empty" role="status">The node is offline. You can still check a licence on a supported device.</p></Match>
            <Match when={chain.network()}>{n => <p class="empty">{n().name} has no test issuer. On networks that have one, you can try a poll or a faucet and see which details you share.</p>}</Match>
          </Switch>
          <div class="actions"><a href="#/node">Choose a node</a><a href="#/docs/credentials">How credentials work</a></div>
        </Panel>
      </div>
    }>
      <Show when={now()} fallback={<Show when={bad(desk.latest)} fallback={<p class="empty" role="status">Checking the issuer and venues…</p>}>
        {e => <div class="actions"><p class="outcome" data-is="failed" role="alert">{e()}</p>
          <button type="button" disabled={desk.loading} onClick={() => void refetch()}>Try again</button></div>}
      </Show>}>{d => <div class="columns">
        <div class="stack">
          <Panel title="Your credential">
            <Switch fallback={<p class="empty" role="status">Checking your wallet…</p>}>
              <Match when={!session.me()}><p class="empty">Open your wallet to get a test credential and preview what a venue will see.</p>
                <a href="#/wallet">Go to wallet</a></Match>
              <Match when={session.elsewhere()}><p class="empty">Your wallet is on another network. <a href="#/node">Check the node</a></p></Match>
              <Match when={bad(held.latest)}>{e => <div class="actions"><p class="outcome" data-is="failed" role="alert">{e()}</p>
                <button type="button" disabled={held.loading} onClick={() => void again()}>Try again</button></div>}</Match>
              <Match when={mine()}>{h => <>
                <Show when={h().all.length} fallback={<p class="empty">This wallet has none yet.</p>}>
                  <Held whole={h().whole} standing={h().all[0]!.standing} />
                </Show>
                <Enroll session={session} then={changed} any={h().all.length > 0} />
              </>}</Match>
            </Switch>
          </Panel>
          <Show when={mine()?.all.length}><At desk={d()} session={session} which={mine()!.whole?.[0]?.slot} /></Show>
        </div>
        <div class="stack">
          <Show when={mine()?.all.length} fallback={
            <Panel title="Where you can use it">
              <Facts of={[
                ["Poll", d().poll.question],
                ["Daily claim", d().faucet.lamports === null ? "Unavailable" : sol(d().faucet.lamports!)],
                ["Gated pool", d().venues.pool ? "Available" : "Unavailable"],
              ]} />
              <p class="fine">The issuer knows the details you enter. Venues see the attributes they request. A rare combination can identify you. <a href="#/docs/credentials">How credentials work</a></p>
            </Panel>
          }>
            <Poll desk={d()} session={session} then={refetch} />
            <Show when={d().faucet.lamports !== null} fallback={<p class="empty">The faucet on this network does not pay claims.</p>}>
              <Faucet desk={d()} session={session} then={refetch} which={mine()?.whole?.[0]?.slot} />
            </Show>
            <Show when={d().venues.pool}>{pool => <Pool session={session} chain={chain} asks={pool()} />}</Show>
            <Show when={session.credentials.handed()}>{a => <Left admission={a()} />}</Show>
          </Show>
        </div>
      </div>}</Show>
      <DeviceCredential session={session} />
    </Show>
  </>;
}

function Held(p: { whole: { attrs: string[]; slot: string; issuer: string }[] | undefined; standing: { era: string; among: number } | null }) {
  const facts = (): Fact[] => {
    const c = p.whole?.[0];
    return [
      ...(c ? [...c.attrs.map((v, i): Fact => [NAMES[i]!, reads(i, v)]), ["Issuer slot", c.slot] as Fact, ["Issuer", <Copy text={c.issuer} what="the issuer's key" />] as Fact] : []),
      ["Status", p.standing ? `in the issuer's list of day ${p.standing.era}, one of ${count(p.standing.among)}` : "Missing from the issuer’s current list", p.standing ? "good" : "bad"],
    ];
  };
  return <><Facts of={facts()} /><Show when={!p.whole}><p class="fine">Only the wallet extension can display your attributes.</p></Show></>;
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
    <form class="form" onInput={go.clear} onSubmit={e => { e.preventDefault(); void go.start(); }}>
      <p class="fine">Use made-up details. The test issuer receives what you enter and accepts it without checking documents. Your wallet uses the newest credential.</p>
      <div class="pair"><Field name="Age" value={age()} set={setAge} numeric /><Field name="Region, by its ISO number" value={region()} set={setRegion} numeric help="756 is Switzerland." /></div>
      <Choice name="Accredited" of={[["no", "Not accredited"], ["yes", "Accredited"]]} value={accredited() ? "yes" : "no"} set={v => setAccredited(v === "yes")} />
      <Go of={go} name="Get a test credential" busy="Asking the issuer…" />
      <Show when={p.any}><button type="button" class="text" disabled={go.state().is === "busy"} onClick={() => setOpen(false)}>Cancel</button></Show>
    </form></Show>;
}

/** What the wallet itself says that a venue would get, before anything is proved. */
function At(p: { desk: NodeDesk; session: Session; which: string | undefined }) {
  const doors = () => (["faucet", "poll", "pool"] as const).filter(d => p.desk.venues[d] !== null);
  const [selected, setDoor] = createSignal<Door>("faucet");
  const door = () => doors().includes(selected()) ? selected() : "poll";
  const request = createMemo((): { policy: Policy; act: Act } => {
    const at = door(), policy = policyOf(p.desk.issuer, p.desk.venues[at]!), zeros = "00".repeat(32);
    if (at === "faucet") return { policy, act: { faucet: { day: p.desk.faucet.window, to: zeros } } };
    if (at === "poll") return { policy, act: { vote: { poll: p.desk.poll.id, choice: "0", question: p.desk.poll.question, option: p.desk.poll.options[0]! } } };
    // The same credential and scope as a trade there has. The note's part comes with the trade.
    return { policy: { ...policy, association: null }, act: { once: { kind: "door", window: p.desk.era, subject: zeros } } };
  });
  const [review] = createResource(() => JSON.stringify([p.which, request()]), () => p.session.credentials.preview(request()).catch(e => ({ error: said(e) })));
  const named = (r: Review) => r.effects.filter(e => NAMES.includes(e.label)), tag = (r: Review) => r.effects.filter(e => ["The venue knows you by", "Which credential", "The issuer"].includes(e.label));
  return <Panel title="What a venue would get" note="Preview only. Changing venues here sends nothing.">
    <div class="form"><Choice name="Venue" of={doors().map(d => [d, DOORS[d]] as const)} value={door()} set={setDoor} />
    <Switch>
      <Match when={review.loading}><p class="empty" role="status">Checking what this venue asks for…</p></Match>
      <Match when={bad(review.latest)}>{e => <p class="outcome" data-is="failed" role="alert">{e()}</p>}</Match>
      <Match when={review.state === "ready" && review.latest === undefined}><p class="empty">Your wallet extension shows these details when you use the venue.</p></Match>
      <Match when={good(review.latest)?.refused}>{why => <p class="outcome" data-is="failed" role="status">Your credential does not do here: {why()}. The wallet sent nothing.</p>}</Match>
      <Match when={good(review.latest)}>{r => <><Facts of={[...named(r()).map((e): Fact => [e.label, e.text, e.level === "warn" ? "bad" : /^proved/.test(e.text) ? "good" : "quiet"]), ...tag(r()).map((e): Fact => [e.label, e.text])]} />
        <p class="fine">{door() === "pool" ? "A trade also proves that your note qualifies without identifying it. Pool trades have no identifying tag." : "Each credential has one tag per poll and one per faucet day. The venue sees the tag and the details marked as shown."} <a href="#/docs/credentials">Privacy limits</a></p></>}</Match>
    </Switch></div>
  </Panel>;
}

type Acts = { desk: NodeDesk; session: Session; then: () => unknown };

function Faucet(p: Acts & { which: string | undefined }) {
  const [paid, setPaid] = createSignal<{ day: string; which: string | undefined; tag: string }>();
  const claim = (to: () => Promise<string>, first: boolean) => async () => {
    const day = p.desk.faucet.window, which = p.which, at = await to(), r = await p.session.credentials.doors().claim(at);
    if (first) setPaid({ day, which, tag: r.tag });
    await Promise.all([p.then(), p.session.refresh()]);
    return `The faucet pays ${base58(at).slice(0, 8)}… under the tag ${short(r.tag, 12, 4)}`;
  };
  const mine = async () => {
    // The faucet pays an account that is there.
    if (p.session.view()?.account === null) await p.session.act(l => l.open());
    return p.session.accountKey();
  };
  const go = doing(claim(mine, true)), other = doing(claim(() => p.session.credentials.elsewhere(), false));
  return <Panel title="The faucet, once a day for each credential" note={`${p.desk.faucet.lamports ? sol(p.desk.faucet.lamports) + " a claim. " : ""}${some(p.desk.faucet.acted, "claim")} today.`}>
    <div class="form">
      <p class="fine">The faucet sees the receiving address and your daily tag. A failed payout can still use up today’s claim.</p>
      <Go of={go} name="Claim for my account" busy="Proving on this device…" />
      <Show when={p.which !== undefined && paid()?.day === p.desk.faucet.window && paid()?.which === p.which}>
        <p class="fine">Your tag is <Copy text={paid()!.tag} what="the tag" />. A second claim with the same credential uses the same tag, even at a new address. The faucet should reject it.</p>
        <Go of={other} name="Claim again for a new address" busy="Proving on this device…" quiet />
      </Show>
    </div>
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
  return <Panel title="The gated pool" note={`Region ${p.asks.shown[1]}, ages ${p.asks.range[0]} to ${p.asks.range[1]}. Only eligible notes can trade.`}>
    <div class="form"><Field name="Give" unit="SOL" value={amount()} set={setAmount} numeric />
      <p class="fine">The node receives the amount for a quote. The minimum return is 1% below that quote. The venue sees your disclosed attributes and a proof tied to the note you spend, with no identifying tag. <a href="#/cash">View private notes</a></p>
      <Go of={go} name="Trade a private note" busy="Proving on this device…" /></div>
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
  return <Panel title="What left this device" note="Decoded from the last admission your wallet produced.">
    <Show when={good(read())} fallback={<p class="outcome" data-is="failed" role="alert">{bad(read())}</p>}>{r => <>
      <Facts of={facts()} />
      <details class="found"><summary>Inspect {r().parts.length} parts ({size(r().total)})</summary>
        <table class="stacks"><thead><tr><th scope="col">Part</th><th scope="col">Description</th><th scope="col" class="n">Bytes</th></tr></thead>
          <tbody><For each={r().parts}>{x => <tr><td data-name="Part">{x.name}</td><td data-name="Description">{x.what}{x.value !== undefined && <>: {x.value.length > 40 ? <Copy text={x.value} what={x.name} /> : x.value}</>}</td><td data-name="Bytes" class="n">{count(x.bytes)}</td></tr>}</For></tbody></table>
        <p class="fine">The parts add up to {count(sum())} bytes. The request also includes the payout day and address, vote option or trade terms.</p></details>
    </>}</Show>
  </Panel>;
}
