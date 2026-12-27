// SPDX-License-Identifier: AGPL-3.0-or-later
// Credentials: a licence from this device's own wallet (`./device_credential.tsx`), and the test issuer's credential with the doors that ask for one.
import { For, Match, Show, Switch, createMemo, createResource, createSignal, onCleanup } from "solid-js";
import type { Review } from "../../wallet-ext/src/core";
import { type Act, type Credential, type NodeDesk, type NodePolicy, type Policy, demoAttributes, policyOf } from "../../wallet-ext/src/credentials";
import { partsOf } from "../admission";
import { directoryProof } from "../lib/directory_proof";
import { type Door, directory, directoryWrite, doors as doorIds, recordLink } from "../objects";
import { RecordLink } from "./explorer/parts";
import { FlowSettlement } from "./flow_settlement";
import { flowQuote } from "../flow-order";
import type { Chain } from "../chain";
import { base58, count, said, size, sol, some, units } from "../format";
import type { Session } from "../session";
import {
  Choice,
  Copy,
  type Fact,
  Facts,
  Field,
  Go,
  Panel,
  TheoremChip,
  bad,
  doing,
  good,
} from "../ui";
import { DeviceCredential } from "./device_credential";
import { Locked } from "./passkey";

const NAMES = ["Age", "Region", "Person", "Accredited", "Day of issue", "Serial number"];
const reads = (i: number, v: string) => i === 1 ? `${v} (ISO 3166-1)` : i === 2 || i === 3 ? (v === "1" ? "yes" : "no") : i === 4 ? new Date(Number(v) * 86_400_000).toLocaleDateString(undefined, { timeZone: "UTC" }) : v;
const DOORS: Record<Door, string> = { faucet: "The faucet", poll: "The poll", pool: "The gated pool" };

type Listed = Awaited<ReturnType<Session["credentials"]["list"]>>;
type Whole = Awaited<ReturnType<Session["credentials"]["whole"]>>;

export function Credentials(p: { chain: Chain; session: Session; at: string }) {
  const { chain, session } = p;
  const { issuerResult: current, issuer: now, refreshIssuer: refetch, issuerLoading } = directory(chain);
  const writable = () =>
    (chain.runs().proved && chain.status()?.settled_by === "proof" && directoryProof(chain.state(), now()?.account, "credentials"))
    || directoryWrite(chain, "credentials");
  const [device, setDevice] = createSignal(false);
  const doors = () => doorIds.filter(d => now()?.venues[d] != null);
  const door = (): Door => doors().find(id => id === p.at) ?? "faucet";
  const setDoor = (id: Door) => { location.hash = recordLink({ kind: "door", id }).href; };
  const era = () => p.at.startsWith("era/") ? p.at.slice(4) : undefined;
  /** Whose credentials are asked for, and for what: another account, network, issuer or venue has others. */
  const whose = createMemo(() => {
    const d = now(), account = session.me()?.address, network = chain.network();
    if (!d || !account || !network || session.elsewhere()) return;
    return JSON.stringify([account, chain.url(), network.vault, d.issuer, d.venues[door()]!.schema]);
  });
  /** The same, as the issuer's list stands: the wallet is asked again in a new era and when somebody enrols. */
  const identity = createMemo(() => { const w = whose(), d = now(); return w && d ? JSON.stringify([w, d.era, d.enrolled]) : undefined; });
  const [held, { refetch: again }] = createResource(identity, async (_, { value }: { value: { of: string | undefined; result: { all: Listed; whole: Whole } | { error: string } } | undefined }) => {
    const of = whose();
    try {
      const [all, whole] = await Promise.all([session.credentials.list(), session.credentials.whole()]);
      return { of, result: { all, whole } };
    } catch (e) { return value?.of === of && value && !("error" in value.result) ? value : { of, result: { error: said(e) } }; }
  });
  // What the wallet said last stands while it is asked again. The issuer's count moves whenever anybody enrols, and the wallet answers late while it proves:
  // a vote or a claim in progress keeps its form and what came of it.
  const standing = () => held.latest?.of === whose() ? held.latest?.result : undefined;
  const mine = createMemo(() => {
    const h = good(standing()), d = now();
    if (!h?.all || !d) return;
    // Both wallet lists are newest first, as in Wallet.present.
    const matches = (c: { issuer: string; schema: string }) => c.issuer === d.issuer && c.schema === d.venues[door()]!.schema;
    return { summary: h.all.find(matches), whole: h.whole?.find(matches) };
  });
  const changed = async () => { await Promise.all([refetch(), again()]); };
  // A list can change inside an era even when the enrolled count does not.
  const timer = setInterval(() => {
    if (identity() && !held.loading && !issuerLoading() && document.visibilityState === "visible") void changed();
  }, 30_000);
  onCleanup(() => clearInterval(timer));

  return <>
    <nav class="crumbs"><a href="#/apps">Apps</a></nav>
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
          <div class="actions"><a href="#/network/node">Choose a node</a><a href="#/docs/credentials">How credentials work</a></div>
        </Panel>
      </div>
    }>
      <Show when={now()} fallback={<Show when={bad(current())} fallback={<p class="empty" role="status">Checking the issuer and venues…</p>}>
        {e => <div class="actions"><p class="outcome" data-is="failed" role="alert">{e()}</p>
          <button type="button" disabled={issuerLoading()} onClick={() => void refetch()}>Try again</button></div>}
      </Show>}>{d => <>
        <div class="with">
          <span>Test issuer</span>
          <span>{count(d().enrolled)} enrolled</span>
          <RecordLink item={{ kind: "issuer", of: d() }} />
        </div>
        <Show when={p.at && !(era() === d().era || doors().some(id => id === p.at))} fallback={
          <div class="columns found">
          <div class="stack">
            <Show when={!writable()}><p class="empty" role="status">Enrollment, votes and claims require a credential proof on this network.</p></Show>
            <Panel title="Your credential">
              <div class="form">
                <Choice name="Venue" of={doors().map(d => [d, DOORS[d]] as const)} value={door()} set={setDoor} />
                <Show when={door() === "pool"} fallback={<div>
                  <h3>One use per credential</h3>
                  <p>{door() === "poll" ? "One vote in this poll." : "One faucet claim today."} Reusing a credential produces the same tag here, even from a new account.</p>
                  <p class="fine">To prevent repeat claims by one person, the issuer must limit each person to one credential. The test issuer allows more than one.</p>
                </div>}>
                  <div>
                    <h3>Unlinkable market pass</h3>
                    <p>Prove you qualify on every trade. The pool receives zero for both scope and tag, so it cannot match trades by credential.</p>
                    <p class="fine">Poll votes and faucet claims are proved on L1. Gated pool admission is still checked by committee members.</p>
                    <p class="fine">Amounts, timing and rare disclosed details can still identify you. Check what the pool requests before trading.</p>
                  </div>
                </Show>
                <Switch fallback={<p class="empty" role="status">Checking your wallet…</p>}>
                  <Match when={!session.me()}><p class="empty">{writable() ? "Open your wallet to get a test credential and preview what a venue will see." : "Open your wallet to review a stored credential."}</p>
                    <a href="#/you">Go to wallet</a></Match>
                  <Match when={session.elsewhere()}><p class="empty">Your wallet is on another network. <a href="#/network/node">Check the node</a></p></Match>
                  <Match when={bad(standing())}>{e => <div class="actions"><p class="outcome" data-is="failed" role="alert">{e()}</p>
                    <button type="button" disabled={held.loading} onClick={() => void again()}>Try again</button></div>}</Match>
                  <Match when={mine()}>{h => <>
                    <Show when={h().summary} fallback={<p class="empty">No credential for this issuer and venue.</p>}>
                      <Held whole={h().whole} standing={h().summary!.standing} />
                    </Show>
                    <Show when={writable()}><Enroll session={session} then={changed} any={!!h().summary} /></Show>
                  </>}</Match>
                </Switch>
              </div>
            </Panel>
            <Show when={mine()?.summary}><At desk={d()} door={door()} session={session} which={mine()!.whole?.slot} /></Show>
          </div>
          <div class="stack">
            <PolicyDetails chain={chain} desk={d()} door={door()} showEra={era() !== undefined} />
            <Show when={mine()?.summary} fallback={
              <Panel title="Where you can use it">
                <Facts of={[
                  ["Poll", d().poll.question],
                  ["Daily claim", d().faucet.lamports === null ? "Unavailable" : sol(d().faucet.lamports!)],
                  ["Gated pool", d().venues.pool ? "Available" : "Unavailable"],
                ]} />
                <p class="fine">Use fictional details. The issuer knows them. Venues see only the attributes they request. A rare combination can identify you. <a href="#/docs/credentials">How credentials work</a></p>
              </Panel>
            }>
              <Show when={writable() && door() === "poll" && d().venues.poll.schema === mine()?.summary?.schema}><Poll desk={d()} session={session} then={refetch} /></Show>
              <Show when={writable() && door() === "faucet" && d().venues.faucet.schema === mine()?.summary?.schema}><Show when={d().faucet.lamports !== null} fallback={<p class="empty">The faucet on this network does not pay claims.</p>}>
                <Faucet desk={d()} session={session} then={refetch} which={mine()?.whole?.slot} />
              </Show></Show>
              <Show when={writable() && door() === "pool" && d().venues.pool?.schema === mine()?.summary?.schema && d().venues.pool}>{pool => <Pool session={session} chain={chain} asks={pool()} />}</Show>
              <Show when={session.credentials.handed()}>{a => <Left admission={a()} />}</Show>
            </Show>
          </div>
          </div>
        }>
          <p class="empty">This door or era is unavailable. <a href="#/apps/credentials">Show current credentials</a></p>
        </Show>
      </>}</Show>
      <details class="chapter" onToggle={e => { if (e.currentTarget.open) setDevice(true); }}>
        <summary>Use a licence from this device’s wallet</summary>
        <Show when={device()}><DeviceCredential session={session} /></Show>
      </details>
    </Show>
    <details class="chapter">
      <summary>Compare a blind pass, SD-JWT and mobile licence</summary>
      <div class="text">
        <p>A presentation can prove an age range without revealing a birth date. When no attributes are requested, no personal fields need to be disclosed. Each poll or faucet day accepts one tag per credential. Several credentials held by one person can have different tags.</p>
        <p>The issuer of an SD-JWT or ISO 18013-5 mobile driving licence (mDL) can compute your scoped tag. The test issuer uses a post-quantum blind credential. It signs the list with ML-DSA-44 and knows your attributes, but only sees a hash of your secret. <a href="#/docs/credentials">Privacy and trust</a></p>
        <div class="theorem-chips">
          <TheoremChip name="door_sound" path="panzk/lean/PanZk/Zkvm/CredentialGate.lean" />
          <TheoremChip name="door_sybil_bound" path="panzk/lean/PanZk/Zkvm/CredentialGate.lean" />
          <TheoremChip name="gated_trade_sound" path="panzk/lean/PanZk/Zkvm/CredentialGate.lean" />
        </div>
      </div>
    </details>
    <Show when={chain.runs().credentials && writable()}>
      <details class="chapter">
        <summary>Use credentials without the app</summary>
        <div class="text">
          <p>Read the policies, poll and current faucet day from this node. Set <code>NODE</code> to <Copy text={chain.url()} what="the node URL" />.</p>
          <pre>{'curl "$NODE/credentials"'}</pre>
          <p>The wallet submits enrollment to <code>POST /credentials/enroll</code>. Send <code>kind = faucet</code>, <code>window</code>, <code>to</code> and <code>admission</code> to <code>POST /credentials/claim</code>. Voting uses <code>poll</code>, <code>choice</code> and <code>admission</code> at <code>POST /credentials/vote</code>. <a href="#/docs/http-api">HTTP API</a></p>
        </div>
      </details>
    </Show>
  </>;
}

/** Fetch the larger public trees only when their roots are requested. */
function PolicyDetails(p: { chain: Chain; desk: NodeDesk; door: Door; showEra: boolean }) {
  const policy = () => p.desk.venues[p.door]!;
  const network = p.chain.network;
  const source = () => [p.chain.url(), network()?.vault, p.desk.issuer, p.desk.era, p.desk.enrolled].join("/");
  const setsSource = () => source() + "/" + p.chain.state()?.batches;
  const [tree, { refetch: retryTree }] = createResource(() => p.showEra && source(), async key => {
    const t = await p.chain.node().issuerList();
    if (t.era !== p.desk.era || t.attestation.issuer_epoch !== t.era) throw new Error("Issuer era changed.");
    return { key, root: t.attestation.cred_root };
  });
  const [sets, { refetch: retrySets }] = createResource(() => p.door === "pool" && setsSource(), async key => {
    const s = await p.chain.node().associationSets();
    return { key, clean: s.clean_root, bad: s.bad_gap_root };
  });
  const required = () => NAMES.flatMap((name, i) => BigInt(policy().must_show) & (1n << BigInt(i)) ?
    [name + " " + reads(i, policy().shown[i]!)] : []).join(", ");
  return <Panel title={p.showEra ? "Issuer era " + p.desk.era : DOORS[p.door]}>
    <Show when={p.showEra} fallback={<>
      <Facts of={[
        ["Proof profile", policy().profile === "standard128" ? "Standard128" : policy().profile === "everyday80" ? "Everyday80" : policy().profile],
        ["Age range", policy().range.join(" to ")], ["Required attributes", required() || "None"],
        ...(p.door === "poll" ? [["Votes", count(p.desk.poll.acted)]] : p.door === "faucet" ? [["Claims this day", count(p.desk.faucet.acted)]] : []),
      ] as Fact[]} />
      <Show when={p.door === "pool"}>
        <Show when={!sets.error && sets.latest?.key === setsSource() && sets.latest} fallback={
          sets.error ? <p role="alert">Association roots unavailable. <button type="button" class="text" onClick={() => void retrySets()}>Retry</button></p> : <p role="status">Reading association roots…</p>
        }>{s => <details><summary>Note eligibility roots</summary><Facts of={[["Clean set root", <Copy text={s().clean} what="clean set root" />], ["Bad set gap root", <Copy text={s().bad} what="bad set gap root" />]]} /></details>}</Show>
        <a href="#/markets/notes">Private swaps</a>
      </Show>
    </>}>
      <Facts of={[["Schema", p.desk.schema], ["Faucet window", p.desk.faucet.window]]} />
      <Show when={!tree.error && tree.latest?.key === source() && tree.latest} fallback={
        tree.error ? <p role="alert">Issuer root unavailable. <button type="button" class="text" onClick={() => void retryTree()}>Retry</button></p> : <p role="status">Reading issuer root…</p>
      }>{t => <details><summary>Credential root</summary><Copy text={t().root} what="credential root" /></details>}</Show>
      <button type="button" class="text" disabled={tree.loading} onClick={() => void retryTree()}>Refresh issuer root</button>
      <nav class="actions"><For each={doorIds.filter(id => p.desk.venues[id])}>{id => <RecordLink item={{ kind: "door", id }} />}</For></nav>
    </Show>
    <details><summary>Issuer and venue identifiers</summary><Facts of={[
      ["Issuer", <Copy text={p.desk.issuer} what="the issuer’s key" />],
      ["Venue", <Copy text={policy().venue} what="venue identifier" />],
    ]} /></details>
    <p class="fine">The node reports these values. The wallet checks the evidence when you present a credential.</p>
  </Panel>;
}

function Held(p: { whole: Credential | undefined; standing: { era: string; among: number } | null }) {
  const facts = (): Fact[] => {
    const c = p.whole;
    return [
      ...(c ? [...c.attrs.map((v, i): Fact => [NAMES[i]!, reads(i, v)]), ["Issuer slot", c.slot] as Fact] : []),
      ["Status", p.standing ? `in the issuer's list of day ${p.standing.era}, one of ${count(p.standing.among)}` : "The wallet could not confirm standing on the current list", p.standing ? "good" : "bad"],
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
      <p class="fine">Use made-up details. The test issuer receives what you enter and accepts it without checking documents. Your wallet uses the newest matching credential.</p>
      <div class="pair"><Field name="Age" value={age()} set={setAge} numeric /><Field name="Region, by its ISO number" value={region()} set={setRegion} numeric help="756 is Switzerland." /></div>
      <Choice name="Accredited" of={[["no", "Not accredited"], ["yes", "Accredited"]]} value={accredited() ? "yes" : "no"} set={v => setAccredited(v === "yes")} />
      <Go of={go} name="Get a test credential" busy="Asking the issuer…" />
      <Show when={p.any}><button type="button" class="text" disabled={go.state().is === "busy"} onClick={() => setOpen(false)}>Cancel</button></Show>
    </form></Show>;
}

/** What the wallet itself says that a venue would get, before anything is proved. */
function At(p: { desk: NodeDesk; door: Door; session: Session; which: string | undefined }) {
  const request = createMemo((): { policy: Policy; act: Act } => {
    const at = p.door, policy = policyOf(p.desk.issuer, p.desk.venues[at]!), zeros = "00".repeat(32);
    if (at === "faucet") return { policy, act: { faucet: { day: p.desk.faucet.window, to: zeros } } };
    if (at === "poll") return { policy, act: { vote: { poll: p.desk.poll.id, choice: "0", question: p.desk.poll.question, option: p.desk.poll.options[0]! } } };
    // Only use this dry run for attribute eligibility. A real swap binds the note and has zero scope.
    return { policy: { ...policy, association: null }, act: { once: { kind: "door", window: p.desk.era, subject: zeros } } };
  });
  const [review] = createResource(() => JSON.stringify([p.which, p.desk.era, request()]), () => p.session.credentials.preview(request()).catch(e => ({ error: said(e) })));
  const named = (r: Review) => r.effects.filter(e => NAMES.includes(e.label)), tag = (r: Review) => r.effects.filter(e => ["The venue knows you by", "Which credential", "The issuer"].includes(e.label));
  return <Panel title="What a venue would get" note="Preview only. Your wallet checks the issuer’s list without presenting a proof.">
    <div class="form">
    <Switch>
      <Match when={review.loading}><p class="empty" role="status">Checking what this venue asks for…</p></Match>
      <Match when={bad(review.latest)}>{e => <p class="outcome" data-is="failed" role="alert">{e()}</p>}</Match>
      <Match when={review.state === "ready" && review.latest === undefined}><p class="empty">Your wallet extension shows these details when you use the venue.</p></Match>
      <Match when={good(review.latest)?.refused}>{why => <p class="outcome" data-is="failed" role="status">This credential does not qualify because {why()}. No proof was sent.</p>}</Match>
      <Match when={good(review.latest)}>{r => <><Facts of={named(r()).map((e): Fact => [e.label, e.text, e.level === "warn" ? "bad" : /^proved/.test(e.text) ? "good" : "quiet"])} />
        <Show when={p.door !== "pool"}>
          <details><summary>Credential and scoped tag</summary><Facts of={tag(r()).map((e): Fact => [e.label, e.text])} /></details>
        </Show>
        <p class="fine">{p.door === "pool" ? "This preview checks only your attributes. The wallet checks the note when you trade. Pool trades have no identifying tag." : "Each credential has one tag per poll and one per faucet day. The venue sees the tag and the details marked as shown."} <a href="#/docs/credentials">Privacy limits</a></p></>}</Match>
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
    return `The faucet pays ${base58(at).slice(0, 8)}… using today’s tag.`;
  };
  const mine = async () => {
    // The faucet pays an account that is there.
    if (p.session.view()?.account === null) await p.session.act(l => l.open());
    return p.session.accountKey();
  };
  const go = doing(claim(mine, true)), other = doing(claim(() => p.session.credentials.elsewhere(), false));
  return <Panel title="The faucet, once a day for each credential" note={`${p.desk.faucet.lamports ? sol(p.desk.faucet.lamports) + " a claim. " : ""}${some(p.desk.faucet.acted, "claim")} today.`}>
    <div class="form">
      <p class="fine">The L1 proof records your daily claim tag and receiving address on the credential door. A separate faucet service reads that proved claim and sends the payment. A failed payout can still use up today’s claim; retry with the same address.</p>
      <Go of={go} name="Claim for my account" busy="Proving on this device…" />
      <Show when={p.which !== undefined && paid()?.day === p.desk.faucet.window && paid()?.which === p.which}>
        <details><summary>Today’s tag</summary><Copy text={paid()!.tag} what="the tag" /></details>
        <p class="fine">A second claim with the same credential uses the same tag, even at a new address. The faucet should reject it.</p>
        <Go of={other} name="Claim again for a new address" busy="Proving on this device…" quiet />
      </Show>
    </div>
  </Panel>;
}

function Poll(p: Acts) {
  const vote = (i: number) => doing(async () => { await p.session.credentials.doors().vote(i); await p.then(); return "Counted. This credential has voted in this poll."; });
  return <Panel title="A poll, one vote for each credential" note={p.desk.poll.question}>
    <ul class="log"><For each={p.desk.poll.options}>{(name, i) => { const go = vote(i()); return <li><strong>{name}</strong><span>{some(p.desk.poll.tally[i()] ?? 0, "vote")}</span><Go of={go} name="Vote for this" busy="Proving on this device…" quiet /></li>; }}</For></ul>
  </Panel>;
}

function Pool(p: { session: Session; chain: Chain; asks: NodePolicy }) {
  const [amount, setAmount] = createSignal("0.1"), [keeper, setKeeper] = createSignal(false);
  const go = doing(async () => {
    const n = units(amount(), 9);
    if (!n) throw new Error("Enter an amount of SOL above zero.");
    const state = p.chain.state(), pool = state?.pool, market = p.chain.network()?.flow;
    const q = pool && market && flowQuote(market, false, n, BigInt(state?.flowBuyLotFee ?? "0"), BigInt(pool.lamports), BigInt(pool.tokens));
    if (!q) throw new Error("This amount must fund a whole lot at the current price.");
    return p.session.act(l => l.swap(false, n, q.pays * 99n / 100n, undefined, keeper()));
  });
  return <Panel title="The gated pool" note={`Ages ${p.asks.range[0]} to ${p.asks.range[1]}. Only eligible notes can trade.`}>
    <div class="form"><Field name="Give" unit="SOL" value={amount()} set={setAmount} numeric />
      <FlowSettlement chain={p.chain} keeper={keeper()} set={setKeeper} />
      <p class="fine">The wallet sets the minimum at 99% of its local quote, rounded down. The venue sees your disclosed attributes and a proof tied to the note you spend, with no identifying tag. <a href="#/you/notes">View private notes</a></p>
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
    const zero = "00".repeat(32);
    const unlinked = scope === zero && tag === zero;
    return [
      ["Credential link", unlinked ? "None by tag (scope = 0, tag = 0)" :
        scope === zero || tag === zero ? "Unexpected scope or tag. Check the proof." : "Repeat uses can be matched within this scope", unlinked ? "good" : "quiet"],
      ...attributes.map((v, i): Fact => mask >> BigInt(i) & 1n ? [NAMES[i]!, reads(i, String(v)), "bad"] : [NAMES[i]!, i === 0 ? `Hidden, proved within ${range[0]} to ${range[1]}` : "Hidden", "quiet"]),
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
