// SPDX-License-Identifier: AGPL-3.0-or-later
// Base and Robinhood Chain, read from Ethereum, and one transaction with them that is taken whole or not at all (`interchain_atomic.ts`).
// The chains' states are proofs taken from their public nodes. The ledger that the transaction runs on is this page's, in this browser.
import { For, Show, createEffect, createMemo, createSignal, on } from "solid-js";
import { hex } from "../../wallet-ext/src/wire";
import type { Chain as LiveChain } from "../chain";
import captured from "../interchain_capture.json";
import {
  ASSET, type Bytes, type Capture, type ChainName, EXPIRY, type Fault, LADDER, LADDER_CURSOR, LOT_LAMPORTS, type Parts, RECORD_LEVELS, Refusal, type RefusalCode, SOL, type Verdict, type Wish,
  addressOf, assetName, assetPlaces, batchStatement, compose, fieldAt, fillRecord, flip, flowRows, follow, keccak, net, partsOf, quoteCollar, recordLeaf, recordTree, settle, settleCollar, startState, stateDigest, trustOf, verify,
} from "../interchain_atomic";
import { decimal } from "../format";
import { lens, recordQuoteMs } from "../lens";
import type { Session } from "../session";
import { AgentIntentHook, Badge, Copy, Facts, Panel, Plate, Plates, TheoremChip } from "../ui";
import { EvmOnboardingCard } from "./evm_onboarding_card";
import "./interchain_atomic.css";

const CAPTURE = captured as unknown as Capture;
/** A key of this page alone, made when it opens. It signs here and is kept nowhere. */
const SECRET = crypto.getRandomValues(new Uint8Array(32)), MAKER = addressOf(SECRET);
const x = (b: Bytes) => "0x" + hex(b), usd = (cents: bigint) => "$" + (Number(cents) / 100).toFixed(2);
const amount = (a: bigint, n: bigint) => `${n < 0n ? "−" : n > 0n ? "+" : ""}${decimal(n < 0n ? -n : n, assetPlaces(a))}`;

const MARKET = "panzk/lean/Solana/MarketAccount.lean", L2 = "panzk/lean/PanZk/Zkvm/SolanaSquaredL2.lean", WETH9 = "dreggference/lean/Dreggference/Evm/Weth9BlockCircuit.lean", GATE = "dreggference/lean/Dreggference/Evm/WhirOrderGate.lean";
/** The theorem of the rule that refuses, where the rule has one. */
const THEOREM: Partial<Record<RefusalCode, readonly [string, string]>> = {
  MptNodeHashMismatch: ["mptLookup_unique", MARKET], MptPathInvalid: ["mptLookup_unique", MARKET], EvmBlockHashMismatch: ["evmAncestry_unique", MARKET], EvmStorageAbsent: ["evmWord_unique", MARKET],
  EvmStateRootMismatch: ["batch_state", WETH9], EvmBatchMismatch: ["batch_state", WETH9], EvmStorageUnderflow: ["batch_state", WETH9],
  AtomicFlowUnbalanced: ["balanced_net", L2], PortInsolvent: ["net_nonneg_of_portSolvent", L2], NonceMismatch: ["leg_some", L2], AlreadyDone: ["exec_clears", L2], RecordPathMismatch: ["whirOrderGate_outcome", GATE],
};

type Group = { name: string; has: (part: string) => boolean; faults: readonly (readonly [Fault, string])[] };
const GROUPS: readonly Group[] = [
  { name: "L1 → L2 proof", has: n => /^(beacon|payload|branch|code|output|assertion|header|l1|l2)/.test(n), faults: [] },
  { name: "zkSVM", has: n => n === "svm" || n === "fee", faults: [["svm.credit", "Credit one lamport from nowhere"]] },
  { name: "zkEVM", has: n => n.startsWith("evm"), faults: [["evm.overdraw", "Move more than the sender has"], ["evm.root", "Claim another state root after"]] },
  { name: "Shielded pool", has: n => n === "pool" || n === "vc", faults: [["pool.inflate", "Make the note one unit larger"]] },
  { name: "Market", has: n => n === "venue", faults: [["venue.underpay", "Pay the market one unit less"]] },
  { name: "Intent", has: n => n === "terms" || n === "signature", faults: [] },
];
const VC_FAULTS: Group["faults"] = [["vc.absent", "Leave out the credential's port"], ["vc.scope", "Ask for a tag that joins visits"]];
const WINDOW = 64;

function Verdicts(p: { of: Verdict; before: Bytes }) {
  return <Show when={p.of.ok ? p.of : undefined} fallback={<div class="bn-refusal" role="alert" data-testid="ia-verdict" data-code={p.of.ok ? "" : p.of.refusal.code}>
    {(() => { const r = () => p.of.ok ? new Refusal("Malformed", "", "") : p.of.refusal, rule = () => THEOREM[r().code]; return <>
      <strong>{r().code} at {r().part}</strong><span>{r().message}</span>
      <Show when={r().expected}><span class="mono">expected {r().expected.slice(0, 74)}</span></Show>
      <Show when={r().got}><span class="mono">got {r().got.slice(0, 74)}</span></Show>
      <small>Nothing was written: the ledger is still <span class="mono" data-testid="ia-state">{x(p.before).slice(0, 18)}</span>. Refused in {p.of.ms.toFixed(1)} ms.</small>
      <Show when={rule()}>{t => <div class="theorem-chips"><TheoremChip name={t()[0]} path={t()[1]} /></div>}</Show></>; })()}
  </div>}>
    {v => <div class="bn-accept" role="status" data-testid="ia-verdict" data-code="ok">
      <strong>All four legs hold, and every asset adds up to nothing</strong>
      <small>Ledger <span class="mono">{x(p.before).slice(0, 18)}</span> → <span class="mono" data-testid="ia-state">{x(stateDigest(v().executed.state)).slice(0, 18)}</span>, checked in {v().ms.toFixed(1)} ms.</small>
    </div>}
  </Show>;
}

export function InterchainAtomic(p: { at?: string; chain?: LiveChain | undefined; session?: Session | undefined }) {
  const chainOf = (at: string | undefined): ChainName => at === "robinhood" ? "robinhood" : "base";
  const [chain, setChain] = createSignal<ChainName>(chainOf(p.at));
  createEffect(on(() => p.at, at => setChain(chainOf(at)), { defer: true }));
  const [lots, setLots] = createSignal(120), [units, setUnits] = createSignal(200), [floorAt, setFloor] = createSignal(90), [capAt, setCap] = createSignal(115), [confirmedOnly, setConfirmedOnly] = createSignal(false);
  const [fault, setFault] = createSignal<Fault>(), [flips, setFlips] = createSignal<readonly { part: string; byte: number; bit: number }[]>([]);
  const [group, setGroup] = createSignal(GROUPS[0]!), [part, setPart] = createSignal("beacon"), [offset, setOffset] = createSignal(0), [at, setAt] = createSignal(0);

  const base = () => chain() === "base";
  const trust = createMemo(() => trustOf(CAPTURE, chain())), asked = () => ({ ...trust(), confirmedOnly: confirmedOnly() && !base() });
  const proof = createMemo(() => partsOf(CAPTURE, chain())), followed = createMemo(() => follow(proof(), trust()));
  const spot = () => followed().price.usdE8 / 10n ** 6n;
  const strike = (percent: number) => spot() * BigInt(percent) / 100n / 100n * 100n;
  const wish = createMemo((): Wish => base() ? { kind: "swap", lots: BigInt(lots()) } : { kind: "collar", units: BigInt(units()) * 10n ** 7n, floor: strike(floorAt()), cap: strike(capAt()) });
  const start = createMemo(() => startState(chain(), trust(), followed(), MAKER)), before = createMemo(() => stateDigest(start()));
  const clean = createMemo(() => compose(start(), proof(), trust(), followed(), wish(), SECRET, fault()));
  const parts = createMemo((): Parts => flips().reduce((b, f) => flip(b, f.part, f.byte, f.bit), clean()));
  const verdict = createMemo(() => verify(start(), parts(), asked()));
  const rows = createMemo(() => { try { return flowRows(start(), parts(), trust()); } catch { return []; } });
  const flow = () => rows().flatMap(r => r.deltas), assets = () => [...new Set(flow().map(e => e[0]))];
  const collar = createMemo(() => { const w = wish(); if (w.kind !== "collar") return undefined; const q = quoteCollar(w.units, w.floor, w.cap, followed().price.usdE8); recordQuoteMs(q.quoteMs); return { ...q, ...w }; });
  const moved = (row: string, a: bigint) => net(rows().find(r => r.part === row)?.deltas ?? [], a);

  // What was changed by hand is of the transaction that it was changed in.
  createEffect(on(wish, () => setFlips([]), { defer: true }));
  createEffect(on(chain, () => { setFault(undefined); setFlips([]); choose(GROUPS[0]!); }, { defer: true }));
  const inGroup = (g: Group) => Object.keys(clean()).filter(g.has), shown = () => parts()[part()] ?? new Uint8Array();
  const choose = (g: Group, n = inGroup(g)[0]!) => { setGroup(g); setPart(n); setOffset(0); setAt(0); };
  const turn = (name: string, byte: number, bit: number) => setFlips(l => { const had = l.findIndex(f => f.part === name && f.byte === byte && f.bit === bit); return had < 0 ? [...l, { part: name, byte, bit }] : l.filter((_, i) => i !== had); });
  const anywhere = () => {
    const names = inGroup(group()), sizes = names.map(n => clean()[n]!.length); let k = Math.floor(Math.random() * sizes.reduce((a, b) => a + b, 0)), i = 0;
    while (k >= sizes[i]!) k -= sizes[i++]!;
    setPart(names[i]!); setOffset(Math.floor(k / WINDOW) * WINDOW); setAt(k); setFlips([{ part: names[i]!, byte: k, bit: Math.floor(Math.random() * 8) }]);
  };
  const faults = () => group().name === "Shielded pool" && !base() ? [...group().faults, ...VC_FAULTS] : group().faults;
  const reset = () => { setFault(undefined); setFlips([]); };

  /** The rollup's state as far as the checks came. */
  const hops = createMemo(() => {
    const all = followed().steps, v = verdict();
    if (v.ok || v.followed) return all.map(s => ({ ...s, is: "holds" }));
    const names = v.refusal.part.replace(/\[\d+\]$/, ""), bad = all.findIndex(s => s.parts.some(n => n.replace(/\[\d+\]$/, "") === names));
    return all.map((s, i) => ({ ...s, is: i < bad ? "holds" : i === bad ? "refused" : "unread" }));
  });

  // The way back: the fill's record under a root of 65,536, as the gate and the escrow read it.
  const [torn, setTorn] = createSignal(false);
  const back = createMemo(() => {
    const terms = clean().terms; if (!terms) return undefined;
    const order = keccak(new TextEncoder().encode("DRGXC/TERMS/v1"), terms), record = fillRecord(order, EXPIRY - 3600n, start().svm.account, MAKER), others = [1, 2, 3, 4].map(i => keccak(Uint8Array.of(i))), leaf = recordLeaf(order, record);
    const tree = recordTree([others[0]!, others[1]!, leaf, others[2]!, others[3]!], 2), path = tree.path.slice();
    if (torn()) path[200] = path[200]! ^ 1;
    let paid: { to: Bytes; wei: bigint } | undefined, refused: Refusal | undefined;
    try { paid = settle(order, terms, record, 2, path, tree.root); } catch (e) { if (!(e instanceof Refusal)) throw e; refused = e; }
    return { order, leaf, root: tree.root, statement: batchStatement(1n, tree.root), paid, refused };
  });

  const Lab = () => <Panel title="Byte and fault lab" side={<Badge kind="browser">Checked here</Badge>}>
    <div class="form" data-testid="ia-lab">
      <div class="bn-seg" role="group" aria-label="What to change"><For each={GROUPS}>{g => <button type="button" aria-pressed={group() === g} onClick={() => choose(g)}>{g.name}</button>}</For></div>
      <div class="ia-parts">
        <label class="ia-field">Part<select aria-label="Part" onChange={e => choose(group(), e.currentTarget.value)}><For each={inGroup(group())}>{n => <option value={n} selected={part() === n}>{n} · {clean()[n]!.length} B</option>}</For></select></label>
        <div class="actions">
          <button type="button" aria-label="Bytes before" disabled={offset() === 0} onClick={() => setOffset(offset() - WINDOW)}>←</button>
          <span class="mono">{offset()}–{Math.min(offset() + WINDOW, shown().length) - 1}</span>
          <button type="button" aria-label="Bytes after" disabled={offset() + WINDOW >= shown().length} onClick={() => setOffset(offset() + WINDOW)}>→</button>
          <button type="button" class="primary" onClick={anywhere}>Flip a random bit</button>
          <button type="button" disabled={!flips().length && !fault()} onClick={reset}>Reset</button>
        </div>
      </div>
      <div class="byte-grid" role="group" aria-label={`Bytes of ${part()}`}>
        <For each={Array.from({ length: Math.max(0, Math.min(WINDOW, shown().length - offset())) }, (_, i) => offset() + i)}>{i =>
          <button type="button" class="byte-cell" title={`Byte ${i}${fieldAt(part(), i) ? ", " + fieldAt(part(), i) : ""}`} data-selected={at() === i || undefined} data-flipped={shown()[i] !== clean()[part()]?.[i] || undefined}
            onClick={() => { setAt(i); turn(part(), i, 0); }}>{(shown()[i] ?? 0).toString(16).padStart(2, "0")}</button>}</For>
      </div>
      <div class="bit-toggles"><small class="mono">{part()}[{at()}]{fieldAt(part(), at()) ? ` · ${fieldAt(part(), at())}` : ""}</small>
        <For each={[7, 6, 5, 4, 3, 2, 1, 0]}>{bit => <button type="button" class="bit-btn" data-on={((shown()[at()] ?? 0) ^ (clean()[part()]?.[at()] ?? 0)) >> bit & 1 ? true : undefined} onClick={() => turn(part(), at(), bit)}>b{bit}:{(shown()[at()] ?? 0) >> bit & 1}</button>}</For></div>
      <Show when={faults().length}><div class="actions" role="group" aria-label="Faults, signed by whoever makes them"><For each={faults()}>{([id, name]) => <button type="button" data-fault={id} aria-pressed={fault() === id} classList={{ primary: fault() === id }} onClick={() => { setFlips([]); setFault(fault() === id ? undefined : id); }}>{name}</button>}</For></div></Show>
      <Verdicts of={verdict()} before={before()} />
    </div>
  </Panel>;

  const Chain = () => <Panel title={`Ethereum → ${trust().name}`} side={<Badge kind="ok">Mainnet, {CAPTURE.taken.slice(0, 10)}</Badge>}>
    <ol class="ia-hops" data-testid="ia-hops"><For each={hops()}>{h => <li data-is={h.is}><div><strong>{h.title}</strong></div><small>{h.says}<Show when={lens() !== "trade"}> · {h.rule}</Show></small><Copy text={x(h.hash)} head={lens() === "trade" ? 8 : 18} tail={6} what={h.title} /></li>}</For></ol>
    <Show when={!base()}><label class="with"><input type="checkbox" checked={confirmedOnly()} onChange={e => setConfirmedOnly(e.currentTarget.checked)} />Take only an assertion that can no longer be challenged</label></Show>
  </Panel>;

  const Flow = () => <Panel title="One transaction, four legs" side={<Badge kind={verdict().ok ? "ok" : "bad"}>{verdict().ok ? "Balanced" : "Refused"}</Badge>}>
    <div class="scroll"><table class="ia-flow" data-testid="ia-flow">
      <thead><tr><th>Leg</th><For each={assets()}>{a => <th class="n">{assetName(a)}</th>}</For></tr></thead>
      <tbody><For each={rows()}>{r => { const v = verdict(); return <tr data-refused={!v.ok && v.refusal.part.split(".")[0] === r.part || undefined}><td>{r.name}</td><For each={assets()}>{a => <td class="n">{net(r.deltas, a) === 0n ? "·" : amount(a, net(r.deltas, a))}</td>}</For></tr>; }}</For></tbody>
      <tfoot><tr><td>Sum</td><For each={assets()}>{a => <td class="n" data-tone={net(flow(), a) === 0n ? "good" : "bad"}>{net(flow(), a) === 0n ? "0" : amount(a, net(flow(), a))}</td>}</For></tr></tfoot>
    </table></div>
    <Show when={lens() === "trade"}><Verdicts of={verdict()} before={before()} /></Show>
  </Panel>;

  const Swap = () => { const get = () => moved("pool", SOL), give = () => -moved("evm", ASSET.WETH); return <Panel title="Base ETH to a shielded SOL note" class="wide" side={<Badge kind="local">Sample ladder, nothing is sent</Badge>}>
    <div class="form">
      <label class="field"><span>Lots of 0.01 SOL: {lots()}</span><input type="range" aria-label="Lots" min="1" max={LADDER.reduce((n, b) => n + b.lots, 0) - LADDER_CURSOR} value={lots()} onInput={e => setLots(Number(e.currentTarget.value))} /></label>
      <Plates label="The swap">
        <Plate label="You give" value={`${decimal(give(), 9)} WETH`} sub={`$${(Number(give()) / 1e9 * Number(followed().price.usdE8) / 1e8).toFixed(2)} at Base's own price`} />
        <Plate label="Your note" value={`${decimal(get(), 9)} SOL`} sub="after the relayer's tip and the fee" />
        <Plate label="A SOL costs" value={`${(Number(give()) / (lots() * Number(LOT_LAMPORTS))).toFixed(6)} WETH`} sub="on this page's ladder" />
      </Plates>
      <Facts of={[["Order", <Copy text={x(clean().terms ? keccak(new TextEncoder().encode("DRGXC/TERMS/v1"), clean().terms!) : new Uint8Array())} head={18} tail={6} what="the order's id" />], ["Signed by", <><Copy text={x(MAKER)} what="the maker's address" /> (a key of this page, by EIP-712)</>], ["The note", <Copy text={x(clean().pool!.subarray(136, 168))} head={18} tail={6} what="the note's commitment" />]]} />
    </div></Panel>; };

  const Collar = () => <Show when={collar()}>{q => { const worth = (c: bigint) => settleCollar(q().units, q().floor, q().cap, c), top = () => spot() * 2n;
    const points = () => Array.from({ length: 81 }, (_, i) => top() * BigInt(i) / 80n), X = (c: bigint) => 40 + 466 * Number(c) / Number(top()), Y = (v: bigint) => 134 - 116 * Number(v) / Number(q().units * top() * 10n ** 4n / 10n ** 9n);
    const line = (f: (c: bigint) => bigint) => points().map((c, i) => `${i ? "L" : "M"}${X(c).toFixed(1)} ${Y(f(c)).toFixed(1)}`).join(" ");
    return <Panel title="NVDA collar that nothing liquidates" class="wide" side={<Badge kind="local">Sample dealer, nothing is sent</Badge>}>
      <div class="form">
        <div class="viz-box"><svg class="viz-svg" viewBox="0 0 520 156" role="img" aria-label="What the collar is worth at each price of NVDA">
          <line x1="40" y1="134" x2="506" y2="134" class="viz-axis" /><line x1="40" y1="18" x2="40" y2="134" class="viz-axis" /><line x1={X(spot())} y1="18" x2={X(spot())} y2="134" class="viz-grid" />
          <path d={line(c => q().units * c * 10n ** 4n / 10n ** 9n)} class="viz-curve-before" /><path d={line(c => worth(c).holder)} class="viz-curve-after" />
          <text x={X(q().floor) - 4} y="149" text-anchor="end" class="viz-label">floor {usd(q().floor).replace(".00", "")}</text><text x={X(q().cap) + 4} y="149" text-anchor="start" class="viz-label">cap {usd(q().cap).replace(".00", "")}</text><text x={X(spot())} y="13" text-anchor="middle" class="viz-label">now {usd(spot())}</text></svg></div>
        <div class="pair">
          <label class="field"><span>NVDA: {(units() / 100).toFixed(2)}</span><input type="range" aria-label="NVDA" min="10" max="1000" step="10" value={units()} onInput={e => setUnits(Number(e.currentTarget.value))} /></label>
          <label class="field"><span>Floor: {usd(q().floor)}</span><input type="range" aria-label="Floor" min="60" max="97" value={floorAt()} onInput={e => setFloor(Number(e.currentTarget.value))} /></label>
          <label class="field"><span>Cap: {usd(q().cap)}</span><input type="range" aria-label="Cap" min="103" max="140" value={capAt()} onInput={e => setCap(Number(e.currentTarget.value))} /></label>
        </div>
        <Plates label="The collar">
          <Plate label="NVDA on chain" value={usd(spot())} sub={followed().price.feed} />
          <Plate label={q().totalOutlayAtoms < 0n ? "You receive" : "You pay"} value={`$${decimal(q().totalOutlayAtoms < 0n ? -q().totalOutlayAtoms : q().totalOutlayAtoms, 6)}`} sub={q().certAfter.valid ? "price inside the payoffs' hull" : "price outside the hull"} />
          <Plate label="Never less than" value={`$${decimal(worth(0n).holder, 6)}`} sub="at any price, less what you paid" />
        </Plates>
        <div class="scroll"><table><thead><tr><th>Price at the end</th><th class="n">You</th><th class="n">Dealer</th><th class="n">Backing</th></tr></thead><tbody>
          <For each={[0n, q().floor / 2n, q().floor, spot(), q().cap, spot() * 2n]}>{c => <tr><td>{usd(c)}</td><td class="n">${decimal(worth(c).holder, 6)}</td><td class="n">${decimal(worth(c).dealer, 6)}</td><td class="n">${decimal(worth(c).backing, 6)}</td></tr>}</For></tbody></table></div>
      </div></Panel>; }}</Show>;

  return <div class="bn ia">
    <div class="lens-head">
      <div><h1>Interchain</h1><Show when={lens() !== "trade"}><p class="lead">A rollup's state followed from Ethereum's beacon block, and one transaction with it over four kinds of account.</p></Show></div>
      <div class="bn-seg" role="group" aria-label="Chain"><a class="button bn-key" href="#/">Trade &amp; Cash</a>
        <For each={[["base", "Base (8453)"], ["robinhood", "Robinhood Chain (4663)"]] as const}>{([id, name]) => <button type="button" aria-pressed={chain() === id} onClick={() => setChain(id)}>{name}</button>}</For></div>
    </div>
    <Plates label="What was read">
      <Plate label={`${trust().name} block`} value={String(followed().blockNumber)} sub={new Date(Number(followed().timestamp) * 1000).toISOString().replace("T", " ").slice(0, 16) + " UTC"} />
      <Plate label={base() ? "ETH, Uniswap on Base" : "NVDA, Chainlink"} value={usd(spot())} sub="read from the chain's storage" />
      <Plate label="On Ethereum" value={followed().confirmed ? "Final claim" : "Pending claim"} state={followed().confirmed ? "ok" : "wait"} sub={base() ? "the anchor of Base's games" : followed().confirmed ? "assertion confirmed" : "can still be challenged"} />
      <Plate label="This transaction" value={verdict().ok ? "Whole" : "Refused"} state={verdict().ok ? "ok" : "down"} sub={`${verdict().ms.toFixed(1)} ms, ${Object.keys(parts()).length} parts`} />
    </Plates>
    <div class="columns">
      <Show when={base()} fallback={<Collar />}><Swap /></Show>
      <div class="stack"><Flow />
        <Show when={!base()}><Panel title="Credential's port" side={<Badge kind={clean().vc ? "ok" : "bad"}>{clean().vc ? "Bound to the note" : "Missing"}</Badge>}>
          <Facts of={[["Scope", "32 zero bytes: no tag that joins two visits"], ["Port", clean().vc ? <Copy text={x(clean().vc!.subarray(184))} head={14} tail={6} what="the port" /> : "none"], ["From", <a href="#/credentials">a mobile document in your phone's wallet</a>]]} />
          <p class="fine">The port here is this page's sample. An SD-JWT cannot take its place without a scope: the phone writes a digest of the credential into it.</p></Panel></Show>
      </div>
    </div>
    <Show when={lens() !== "trade"} fallback={<><Chain /><details class="settings"><summary>Try to break it</summary><Lab /></details></>}><Lab /><Chain /></Show>
    <Show when={back()}>{b => <Panel title="Settlement back on Base" side={<Badge kind="wait">Not deployed</Badge>}>
      <Facts of={[["Record", <Copy text={x(b().leaf)} head={18} tail={6} what="the record's leaf" />], ["Batch root", <><Copy text={x(b().root)} head={18} tail={6} what="the root" /> over {(1 << RECORD_LEVELS).toLocaleString("en-US")} places</>],
        ["Gate's statement", <Copy text={x(b().statement)} head={18} tail={6} what="the statement" />],
        ["Escrow would", b().paid ? `pay ${decimal(b().paid!.wei / 10n ** 9n, 9)} ETH to the solver` : <span data-tone="bad">refuse: {b().refused!.message}</span>]]} />
      <div class="actions ia-gap"><button type="button" aria-pressed={torn()} onClick={() => setTorn(!torn())}>{torn() ? "Mend the path" : "Flip a bit of the path"}</button></div>
      <p class="fine">The gate's and the escrow's rules, computed here for a sample record. Neither contract is on a chain yet, and no circuit yet proves a batch's root.</p></Panel>}</Show>
    <EvmOnboardingCard chain={p.chain} session={p.session} />
    <Show when={lens() === "verify"}><Panel title="What stands behind each check">
      <div class="theorem-chips"><TheoremChip name="mptLookup_unique" path={MARKET} /><TheoremChip name="evmAncestry_unique" path={MARKET} /><TheoremChip name="evmWord_unique" path={MARKET} /><TheoremChip name="apply_conserves" path={L2} /><TheoremChip name="batch_state" path={WETH9} /><Show when={base()}><TheoremChip name="settled_grounded" path={GATE} /></Show></div>
      <div class="ia-gap" /><Facts of={[["The chains", "real: every byte above is from public nodes, and the page trusts one beacon block root"], ["The ledger", "this page's, in this browser: accounts, ladder and dealer are samples"], ["The legs", "computed again here. A node takes them by proof, and the page makes none"],
        ["zkEVM leg", <>17 public words as <code>batch_state</code> has them. Its circuit is for mainnet's WETH9; {trust().token.symbol} here has other code, <span class="mono">{x(trust().token.codeHash).slice(0, 12)}</span></>],
        ["The transfer", `two real balances of ${trust().token.symbol}, and the state root if one paid the other. Nothing is sent`]]} /></Panel></Show>
    <Show when={lens() === "wire"}>
      <div class="shutter-grid ia-gap" role="region" aria-label="What you know and what goes out"><div class="shutter-pane" data-side="yours"><div class="lens-head"><strong>In this browser</strong></div>
        <Facts of={[["Who signs", <span class="mono">{x(MAKER)}</span>], ["The note opens to", rows().find(r => r.part === "pool")?.deltas.map(([a, n]) => `${amount(a, n)} ${assetName(a)}`).join(", ") ?? ""]]} /></div>
        <div class="shutter-pane" data-side="wire"><div class="lens-head"><strong>In the transaction</strong></div>
          <Facts of={[["Parts", `${Object.keys(parts()).length}, ${Object.values(parts()).reduce((n, b) => n + b.length, 0).toLocaleString("en-US")} bytes`], ["Who sees what", "What the four legs move is public. Who holds the note is not."]]} />
          <pre>{hex(clean().pool!).slice(0, 256)}</pre></div></div>
      <AgentIntentHook intent={base() ? "solana2.interchain.base_swap" : "solana2.interchain.robinhood_collar"}
        schema={{ type: "object", required: ["chain", ...(base() ? ["lots"] : ["units", "floor", "cap"])], properties: { chain: { type: "string", const: chain() }, ...(base() ? { lots: { type: "integer", minimum: 1, maximum: 440, default: lots() } }
          : { units: { type: "string", description: "NVDA, times 10^9", default: String(collar()!.units) }, floor: { type: "string", description: "cents", default: String(collar()!.floor) }, cap: { type: "string", description: "cents", default: String(collar()!.cap) } }) } }}
        cli={`node scripts/interchain-atomic-check.mjs --chain ${chain()} ${base() ? `--lots ${lots()}` : `--units ${collar()!.units} --floor ${collar()!.floor} --cap ${collar()!.cap}`}`}
        sdk={`const t = trustOf(capture, "${chain()}"), proof = partsOf(capture, "${chain()}"), f = follow(proof, t);\nconst s = startState("${chain()}", t, f, addressOf(secret));\nverify(s, compose(s, proof, t, f, ${base() ? `{ kind: "swap", lots: ${lots()}n }` : `{ kind: "collar", units: ${collar()!.units}n, floor: ${collar()!.floor}n, cap: ${collar()!.cap}n }`}, secret), t);`} />
    </Show>
  </div>;
}
