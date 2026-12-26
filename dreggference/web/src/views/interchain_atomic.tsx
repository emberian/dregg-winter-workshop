// SPDX-License-Identifier: AGPL-3.0-or-later
// Base and Robinhood Chain, read from Ethereum, and one transaction with them that is taken whole or not at all (`interchain_atomic.ts`).
// The chains' states are proofs taken from their public nodes. The ledger that the transaction runs on is this page's, in this browser.
import { ErrorBoundary, For, Show, createEffect, createMemo, createSignal, on } from "solid-js";
import { hex } from "../../wallet-ext/src/wire";
import type { Chain as LiveChain } from "../chain";
import captured from "../interchain_capture.json";
import {
  ASSET, type Bytes, type Capture, type ChainName, type Followed, type Trust, EXPIRY, type Fault, LADDER, LADDER_CURSOR, LOT_LAMPORTS, type Parts, RECORD_LEVELS, Refusal, type RefusalCode, SOL, type Verdict, type Wish,
  addressOf, assetName, assetPlaces, batchStatement, compose, fieldAt, fillRecord, flowRows, follow, keccak, net, partsOf, quoteCollar, recordLeaf, recordTree, settle, settleCollar, startState, stateDigest, trustOf, verify,
} from "../interchain_atomic";
import { count, decimal } from "../format";
import type { Session } from "../session";
import { AgentIntentHook, Badge, Copy, type Fact, Facts, Panel, TheoremChip } from "../ui";
import { EvmOnboardingCard } from "./evm_onboarding_card";
import { Orders } from "./layers";
import "./interchain_atomic.css";

const CAPTURE = captured as unknown as Capture;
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
      <small>Local ledger unchanged at <span class="mono" data-testid="ia-state">{x(p.before).slice(0, 18)}</span>. Refused in {p.of.ms.toFixed(1)} ms.</small>
      <Show when={rule()}>{t => <div class="theorem-chips"><TheoremChip name={t()[0]} path={t()[1]} /></div>}</Show></>; })()}
  </div>}>
    {v => <div class="bn-accept" role="status" data-testid="ia-verdict" data-code="ok">
      <strong>Each asset balances across all four transfers.</strong>
      <small>Local ledger <span class="mono">{x(p.before).slice(0, 18)}</span> → <span class="mono" data-testid="ia-state">{x(stateDigest(v().executed.state)).slice(0, 18)}</span>, checked in {v().ms.toFixed(1)} ms.</small>
    </div>}
  </Show>;
}

const CHAINS = ["base", "robinhood"] as const;
const blockTime = (block: Followed) => new Date(Number(block.timestamp) * 1000).toISOString().replace("T", " ").slice(0, 16) + " UTC";
const priceFor = (block: Followed) => usd(block.price.usdE8 / 10n ** 6n);
function readChain(id: ChainName) {
  const trust = trustOf(CAPTURE, id), proof = partsOf(CAPTURE, id);
  return { trust, proof, block: follow(proof, trust) };
}

function ChainRow(p: { id: ChainName }) {
  const { trust, block } = readChain(p.id);
  return <tr>
    <td><a href={"#/markets/interchain/" + p.id}>{trust.name}</a></td>
    <td data-name="Asset">{trust.token.symbol}</td>
    <td data-name="Price" class="n">{priceFor(block)}</td>
    <td data-name="Block" class="n">{count(block.blockNumber)}</td>
    <td data-name="Block time">{blockTime(block)}</td>
    <td data-name="Simulation">{p.id === "base" ? "Private swap" : "Price collar"}</td>
  </tr>;
}

export function InterchainAtomic(p: { at?: string; chain?: LiveChain | undefined; session?: Session | undefined }) {
  const selected = () => CHAINS.find(id => id === p.at);
  const [escrow, setEscrow] = createSignal(false);
  return <div class="stack ia">
    <p class="crumbs"><a href="#/markets">Markets</a>
      <Show when={p.at}> / <a href="#/markets/interchain">Interchain</a></Show>
    </p>
    <Show when={selected()} keyed fallback={<>
      <h1>Interchain</h1>
      <Show when={p.at}><p class="banner" role="alert">Unknown chain. Select a recorded block below.</p></Show>
      <Panel title="Recorded prices" note="Choose a chain to inspect the evidence or simulate a transaction. These are historical observations.">
        <table class="stacks">
          <thead><tr><th>Chain</th><th>Asset</th><th class="n">Price</th><th class="n">Block</th><th>Block time</th><th>Simulation</th></tr></thead>
          <tbody><For each={CHAINS}>{id =>
            <ErrorBoundary fallback={<tr><td colspan={6}>Could not verify the recorded block for {CAPTURE.chains[id].name}.</td></tr>}>
              <ChainRow id={id} />
            </ErrorBoundary>
          }</For></tbody>
        </table>
      </Panel>
      <Show when={p.chain?.runs().layers && p.chain}>{chain => <Orders chain={chain()} />}</Show>
      <details class="settings" onToggle={e => { if (e.currentTarget.open) setEscrow(true); }}>
        <summary>Ethereum escrow preview</summary>
        <p class="note">No Solana² escrow is deployed on Ethereum or Base. A wallet can still send ETH to a custom address. <a href="#/docs/ethereum-orders">How orders work</a></p>
        <Show when={escrow()}><EvmOnboardingCard chain={p.chain} session={p.session} /></Show>
      </details>
    </>}>{id => <>
      <div class="ia-toolbar">
        <h1>{CAPTURE.chains[id].name}</h1>
        <nav class="ia-chains" aria-label="Chain">
          <For each={CHAINS}>{name => <a aria-current={name === id ? "page" : undefined} href={"#/markets/interchain/" + name}>{CAPTURE.chains[name].name}</a>}</For>
        </nav>
      </div>
      <ErrorBoundary fallback={<p role="alert" class="banner">Could not verify the recorded block. Choose another chain.</p>}>
        <Snapshot id={id} />
      </ErrorBoundary>
    </>}</Show>
  </div>;
}

type RecordView = { trust: Trust; proof: Parts; block: Followed };
function Snapshot(p: { id: ChainName }) {
  const [running, setRunning] = createSignal(false);
  const { trust, proof, block } = readChain(p.id);
  const base = p.id === "base", price = priceFor(block);
  const time = blockTime(block);
  const metric = base ? "ETH on Uniswap" : "NVDA on Chainlink";
  const status = block.confirmed ? "Confirmed" : "Pending challenge";
  return <Show when={running()} fallback={<div class="ia-snapshot">
    <div class="stack">
      <Panel title={metric} side={<Badge kind="browser">Historical price</Badge>}>
        <div class="form">
          <strong class="ia-price">{price}</strong>
          <Facts of={[[trust.name + " block", count(block.blockNumber)], ["Block time", time],
            ["Claim on Ethereum", status], ["Source", block.price.feed], ["Feed address", <Copy text={x(trust.oracle)} what="the price source" />]]} />
        </div>
      </Panel>
      <Panel title={base ? "Simulate a swap" : "Simulate a collar"}
        note={base ? "Swap WETH for a private SOL note using sample liquidity. Change the amount and check the transfers."
          : "Choose a floor and a cap for NVDA. Compare the payouts to the holder and a sample dealer."}>
        <div class="actions"><button class="primary" type="button" onClick={() => setRunning(true)}>Run simulation</button>
          <small>Runs locally. No funds move.</small></div>
      </Panel>
    </div>
    <Evidence block={block} trust={trust} />
  </div>}>
    <div class="ia-toolbar ia-sim">
      <p class="note">Local simulation with sample accounts. {metric} at {time} was {price}.</p>
      <button type="button" onClick={() => setRunning(false)}>Close simulation</button>
    </div>
    <ErrorBoundary fallback={<p class="banner" role="alert">Could not run this simulation. Close it to review the recorded block.</p>}>
      <Simulation trust={trust} proof={proof} block={block} />
    </ErrorBoundary>
  </Show>;
}

const STEP_LABELS: Record<string, string> = {
  "AnchorStateRegistry.anchorGame": "Anchor game",
  "RollupCore._assertions": "Rollup assertion",
  outputRoot: "Output root",
};

function Evidence(p: { block: Followed; trust: Trust; verdict?: Verdict }) {
  const hops = createMemo(() => {
    const all = p.block.steps, v = p.verdict;
    if (!v || v.ok || v.followed) return all.map(s => ({ ...s, is: "holds" }));
    const names = v.refusal.part.replace(/\[\d+\]$/, ""), bad = all.findIndex(s => s.parts.some(n => n.replace(/\[\d+\]$/, "") === names));
    return all.map((s, i) => ({ ...s, is: i < bad ? "holds" : i === bad ? "refused" : "unread" }));
  });
  return <Panel title={`Ethereum → ${p.trust.name}`} side={<small>Recorded {CAPTURE.taken.slice(0, 10)}</small>}
    note="Your browser checks the recorded price against a saved Ethereum beacon block root. Select a hash to copy it.">
    <ol class="ia-hops" data-testid="ia-hops">
      <For each={hops()}>{h => <li data-is={h.is}>
        <strong title={h.title}>{STEP_LABELS[h.title] ?? h.title}</strong>
        <small>{h.says}</small>
        <Copy text={x(h.hash)} head={8} tail={6} what={h.title} />
      </li>}</For>
    </ol>
    <details class="settings">
      <summary>Proof rules for this block</summary>
      <Facts of={hops().map((h): Fact => [h.title, <code>{h.rule}</code>])} />
      <div class="theorem-chips"><TheoremChip name="mptLookup_unique" path={MARKET} /><TheoremChip name="evmAncestry_unique" path={MARKET} /><TheoremChip name="evmWord_unique" path={MARKET} /></div>
    </details>
  </Panel>;
}

// The simulation has its own key and accounts. Do not create them or compute a sample quote on first visit.
function Simulation(p: RecordView) {
  const SECRET = crypto.getRandomValues(new Uint8Array(32)), MAKER = addressOf(SECRET);
  const chain = () => p.trust.chain;
  const [lots, setLots] = createSignal(120), [units, setUnits] = createSignal(200), [floorAt, setFloor] = createSignal(90), [capAt, setCap] = createSignal(115), [confirmedOnly, setConfirmedOnly] = createSignal(false);
  const [fault, setFault] = createSignal<Fault>(), [flips, setFlips] = createSignal<readonly { part: string; byte: number; bit: number }[]>([]);
  const [group, setGroup] = createSignal(GROUPS[0]!), [part, setPart] = createSignal("beacon"), [offset, setOffset] = createSignal(0), [at, setAt] = createSignal(0);

  const base = () => chain() === "base";
  const trust = () => p.trust, asked = () => ({ ...trust(), confirmedOnly: confirmedOnly() && !base() });
  const proof = () => p.proof, followed = () => p.block;
  const spot = () => followed().price.usdE8 / 10n ** 6n;
  const strike = (percent: number) => spot() * BigInt(percent) / 100n / 100n * 100n;
  const wish = createMemo((): Wish => base() ? { kind: "swap", lots: BigInt(lots()) } : { kind: "collar", units: BigInt(units()) * 10n ** 7n, floor: strike(floorAt()), cap: strike(capAt()) });
  const start = createMemo(() => startState(chain(), trust(), followed(), MAKER)), before = createMemo(() => stateDigest(start()));
  const clean = createMemo(() => compose(start(), proof(), trust(), followed(), wish(), SECRET, fault()));
  const parts = createMemo((): Parts => {
    const original = clean(), edits = flips();
    if (!edits.length) return original;
    const result: Record<string, Bytes> = { ...original };
    for (const { part, byte, bit } of edits) {
      let bytes = result[part];
      if (!bytes || !Number.isInteger(byte) || byte < 0 || byte >= bytes.length ||
          !Number.isInteger(bit) || bit < 0 || bit > 7) continue;
      // Copy each edited buffer once, on the first write to that part.
      if (bytes === original[part]) result[part] = bytes = bytes.slice();
      bytes[byte] = bytes[byte]! ^ (1 << bit);
    }
    return result;
  });
  const verdict = createMemo(() => verify(start(), parts(), asked()));
  const rows = createMemo(() => { try { return flowRows(start(), parts(), trust()); } catch { return []; } });
  const flow = () => rows().flatMap(r => r.deltas), assets = () => [...new Set(flow().map(e => e[0]))];
  const collar = createMemo(() => { const w = wish(); if (w.kind !== "collar") return undefined; const q = quoteCollar(w.units, w.floor, w.cap, followed().price.usdE8); return { ...q, ...w }; });
  const moved = (row: string, a: bigint) => net(rows().find(r => r.part === row)?.deltas ?? [], a);

  // What was changed by hand is of the transaction that it was changed in.
  createEffect(on(wish, () => setFlips([]), { defer: true }));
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

  const Lab = () => <Panel title="Change the transaction" side={<Badge kind="browser">Checked here</Badge>}>
    <div class="form" data-testid="ia-lab">
      <div class="bn-seg" role="group" aria-label="What to change"><For each={GROUPS}>{g => <button type="button" aria-pressed={group() === g} onClick={() => choose(g)}>{g.name}</button>}</For></div>
      <div class="ia-parts">
        <label class="ia-field">Part<select aria-label="Part" onChange={e => choose(group(), e.currentTarget.value)}><For each={inGroup(group())}>{n => <option value={n} selected={part() === n}>{n} ({clean()[n]!.length} B)</option>}</For></select></label>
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
      <div class="bit-toggles"><small class="mono">{part()}[{at()}]{fieldAt(part(), at()) ? `, ${fieldAt(part(), at())}` : ""}</small>
        <For each={[7, 6, 5, 4, 3, 2, 1, 0]}>{bit => <button type="button" class="bit-btn" data-on={((shown()[at()] ?? 0) ^ (clean()[part()]?.[at()] ?? 0)) >> bit & 1 ? true : undefined} onClick={() => turn(part(), at(), bit)}>b{bit}:{(shown()[at()] ?? 0) >> bit & 1}</button>}</For></div>
      <Show when={faults().length}><div class="actions" role="group" aria-label="Faults, signed by whoever makes them"><For each={faults()}>{([id, name]) => <button type="button" data-fault={id} aria-pressed={fault() === id} classList={{ primary: fault() === id }} onClick={() => { setFlips([]); setFault(fault() === id ? undefined : id); }}>{name}</button>}</For></div></Show>
      <Verdicts of={verdict()} before={before()} />
    </div>
  </Panel>;

  const Chain = () => <>
    <Evidence block={p.block} trust={p.trust} verdict={verdict()} />
    <Show when={!base()}><label class="with"><input type="checkbox" checked={confirmedOnly()} onChange={e => setConfirmedOnly(e.currentTarget.checked)} />Require a confirmed assertion</label></Show>
  </>;

  const Flow = () => <Panel title="Simulated transfers" side={<Badge kind={verdict().ok ? "ok" : "bad"}>{verdict().ok ? "Balanced" : "Refused"}</Badge>}>
    <div class="scroll ia-deltas"><table class="ia-flow" data-testid="ia-flow">
      <thead><tr><th>Leg</th><For each={assets()}>{a => <th class="n">{assetName(a)}</th>}</For></tr></thead>
      <tbody><For each={rows()}>{r => {
        const v = verdict();
        return <tr data-refused={!v.ok && v.refusal.part.split(".")[0] === r.part || undefined}>
          <td>{r.name}</td><For each={assets()}>{a => {
            const delta = net(r.deltas, a);
            return <td class="n" data-name={assetName(a)} data-zero={delta === 0n || undefined}>{amount(a, delta)}</td>;
          }}</For>
        </tr>;
      }}</For></tbody>
      <tfoot><tr><td>Sum</td><For each={assets()}>{a => <td class="n" data-name={assetName(a)} data-tone={net(flow(), a) === 0n ? "good" : "bad"}>{net(flow(), a) === 0n ? "0" : amount(a, net(flow(), a))}</td>}</For></tr></tfoot>
    </table></div>
    <Verdicts of={verdict()} before={before()} />
  </Panel>;

  const Swap = () => { const get = () => moved("pool", SOL), give = () => -moved("evm", ASSET.WETH); return <Panel title="WETH to private SOL" class="wide" side={<Badge kind="local">Sample liquidity</Badge>}>
    <div class="form">
      <label class="field"><span>Lots of 0.01 SOL: {lots()}</span><input type="range" aria-label="Lots" min="1" max={LADDER.reduce((n, b) => n + b.lots, 0) - LADDER_CURSOR} value={lots()} onInput={e => setLots(Number(e.currentTarget.value))} /></label>
      <Facts of={[
        ["Pay", `${decimal(give(), 9)} WETH`],
        ["Value at recorded price", `$${(Number(give()) / 1e9 * Number(followed().price.usdE8) / 1e8).toFixed(2)}`],
        ["After tip and fee", `${decimal(get(), 9)} SOL`],
        ["Per SOL", `${(Number(give()) / (lots() * Number(LOT_LAMPORTS))).toFixed(6)} WETH`],
      ]} />
      <details class="settings"><summary>Order details</summary>
      <Facts of={[["Order", <Copy text={x(clean().terms ? keccak(new TextEncoder().encode("DRGXC/TERMS/v1"), clean().terms!) : new Uint8Array())} head={8} tail={5} what="the order's id" />], ["Signed by", <><Copy text={x(MAKER)} what="the maker's address" /> (local key)</>], ["The note", <Copy text={x(clean().pool!.subarray(136, 168))} head={8} tail={5} what="the note's commitment" />]]} />
      </details>
    </div></Panel>; };

  const Collar = () => <Show when={collar()}>{q => { const worth = (c: bigint) => settleCollar(q().units, q().floor, q().cap, c), top = () => spot() * 2n;
    const points = () => Array.from({ length: 81 }, (_, i) => top() * BigInt(i) / 80n), X = (c: bigint) => 40 + 466 * Number(c) / Number(top()), Y = (v: bigint) => 134 - 116 * Number(v) / Number(q().units * top() * 10n ** 4n / 10n ** 9n);
    const line = (f: (c: bigint) => bigint) => points().map((c, i) => `${i ? "L" : "M"}${X(c).toFixed(1)} ${Y(f(c)).toFixed(1)}`).join(" ");
    return <Panel title="NVDA collar" class="wide" side={<Badge kind="local">Sample dealer</Badge>}>
      <div class="form">
        <div class="viz-box"><svg class="viz-svg" viewBox="0 -8 520 176" role="img" aria-label="What the collar is worth at each price of NVDA">
          <line x1="40" y1="134" x2="506" y2="134" class="viz-axis" /><line x1="40" y1="18" x2="40" y2="134" class="viz-axis" /><line x1={X(spot())} y1="18" x2={X(spot())} y2="134" class="viz-grid" />
          <path d={line(c => q().units * c * 10n ** 4n / 10n ** 9n)} class="viz-curve-before" /><path d={line(c => worth(c).holder)} class="viz-curve-after" />
          <text x={X(q().floor) - 4} y="149" text-anchor="end" class="viz-label">floor {usd(q().floor).replace(".00", "")}</text><text x={X(q().cap) + 4} y="149" text-anchor="start" class="viz-label">cap {usd(q().cap).replace(".00", "")}</text><text x={X(spot())} y="13" text-anchor="middle" class="viz-label">Recorded {usd(spot())}</text></svg></div>
        <div class="ia-strikes">
          <label class="field"><span>NVDA: {(units() / 100).toFixed(2)}</span><input type="range" aria-label="NVDA" min="10" max="1000" step="10" value={units()} onInput={e => setUnits(Number(e.currentTarget.value))} /></label>
          <label class="field"><span>Floor: {usd(q().floor)}</span><input type="range" aria-label="Floor" min="60" max="97" value={floorAt()} onInput={e => setFloor(Number(e.currentTarget.value))} /></label>
          <label class="field"><span>Cap: {usd(q().cap)}</span><input type="range" aria-label="Cap" min="103" max="140" value={capAt()} onInput={e => setCap(Number(e.currentTarget.value))} /></label>
        </div>
        <Facts of={[
          [q().totalOutlayAtoms < 0n ? "Receive" : "Pay", `$${decimal(q().totalOutlayAtoms < 0n ? -q().totalOutlayAtoms : q().totalOutlayAtoms, 6)}`],
          ["Minimum payout", `$${decimal(worth(0n).holder, 6)} before cost`],
          ["Price within payout bounds", q().certAfter.valid ? "Yes" : "No"],
        ]} />
        <div class="scroll"><table class="stacks"><thead><tr><th>Final price</th><th class="n">You</th><th class="n">Dealer</th><th class="n">Backing</th></tr></thead><tbody>
          <For each={[0n, q().floor / 2n, q().floor, spot(), q().cap, spot() * 2n]}>{c => <tr><td data-name="Final price">{usd(c)}</td><td class="n" data-name="You">${decimal(worth(c).holder, 6)}</td><td class="n" data-name="Dealer">${decimal(worth(c).dealer, 6)}</td><td class="n" data-name="Backing">${decimal(worth(c).backing, 6)}</td></tr>}</For></tbody></table></div>
      </div></Panel>; }}</Show>;

  return <>
    <div class="columns">
      <Show when={base()} fallback={<Collar />}><Swap /></Show>
      <div class="stack"><Flow />
        <Show when={!base()}><Panel title="Credential's port" side={<Badge kind={clean().vc ? "ok" : "bad"}>{clean().vc ? "Bound to the note" : "Missing"}</Badge>}>
          <Facts of={[["Scope", "32 zero bytes: no tag that joins two visits"], ["Port", clean().vc ? <Copy text={x(clean().vc!.subarray(184))} head={8} tail={5} what="the port" /> : "none"], ["Credential", <a href="#/docs/credentials">Sample mobile document</a>]]} />
          <p class="fine">This simulation uses a sample credential.</p></Panel></Show>
      </div>
    </div>
    <Chain />
    <details class="settings"><summary>Test a changed transaction</summary><Lab /></details>
    <Show when={back()}>{b => <Panel title="Settlement back on Base" side={<Badge kind="wait">Not deployed</Badge>}>
      <Facts of={[["Record", <Copy text={x(b().leaf)} head={8} tail={5} what="the record's leaf" />], ["Batch root", <><Copy text={x(b().root)} head={8} tail={5} what="the root" /> over {(1 << RECORD_LEVELS).toLocaleString("en-US")} places</>],
        ["Gate's statement", <Copy text={x(b().statement)} head={8} tail={5} what="the statement" />],
        ["Escrow would", b().paid ? `pay ${decimal(b().paid!.wei / 10n ** 9n, 9)} ETH to the solver` : <span data-tone="bad">refuse: {b().refused!.message}</span>]]} />
      <div class="actions ia-gap"><button type="button" aria-pressed={torn()} onClick={() => setTorn(!torn())}>{torn() ? "Mend the path" : "Flip a bit of the path"}</button></div>
      <p class="fine">This example checks a sample record locally. The escrow and its gate are undeployed.</p></Panel>}</Show>
    <details class="settings">
      <summary>Proofs and limits of the simulation</summary>
      <div class="theorem-chips"><TheoremChip name="apply_conserves" path={L2} /><TheoremChip name="batch_state" path={WETH9} /><Show when={base()}><TheoremChip name="settled_grounded" path={GATE} /></Show></div>
      <div class="ia-gap" /><Facts of={[["The chains", "Captured from public nodes. The check trusts one Ethereum beacon block root."], ["The ledger", "Sample accounts and liquidity in this browser."], ["The legs", "Computed locally without generating proofs."],
        ["EVM code", <>The <code>batch_state</code> circuit applies to mainnet WETH9. This {trust().token.symbol} contract has different code, <span class="mono">{x(trust().token.codeHash).slice(0, 12)}</span></>],
        ["The transfer", `two real balances of ${trust().token.symbol}, and the state root if one paid the other. Nothing is sent`]]} />
    </details>
    <details class="settings">
      <summary>Transaction data and local API</summary>
      <div class="shutter-grid ia-gap" role="region" aria-label="Local simulation inputs and outputs"><div class="shutter-pane" data-side="yours"><div><strong>In this browser</strong></div>
        <Facts of={[["Who signs", <span class="mono">{x(MAKER)}</span>], ["The note opens to", rows().find(r => r.part === "pool")?.deltas.map(([a, n]) => `${amount(a, n)} ${assetName(a)}`).join(", ") ?? ""]]} /></div>
        <div class="shutter-pane" data-side="wire"><div><strong>In the transaction</strong></div>
          <Facts of={[["Parts", `${Object.keys(parts()).length}, ${Object.values(parts()).reduce((n, b) => n + b.length, 0).toLocaleString("en-US")} bytes`], ["Who sees what", "What the four legs move is public. Who holds the note is not."]]} />
          <pre>{hex(clean().pool!).slice(0, 256)}</pre></div></div>
      <AgentIntentHook intent={base() ? "solana2.interchain.base_swap" : "solana2.interchain.robinhood_collar"}
        schema={{ type: "object", required: ["chain", ...(base() ? ["lots"] : ["units", "floor", "cap"])], properties: { chain: { type: "string", const: chain() }, ...(base() ? { lots: { type: "integer", minimum: 1, maximum: 440, default: lots() } }
          : { units: { type: "string", description: "NVDA, times 10^9", default: String(collar()!.units) }, floor: { type: "string", description: "cents", default: String(collar()!.floor) }, cap: { type: "string", description: "cents", default: String(collar()!.cap) } }) } }}
        cli={`node scripts/interchain-atomic-check.mjs --chain ${chain()} ${base() ? `--lots ${lots()}` : `--units ${collar()!.units} --floor ${collar()!.floor} --cap ${collar()!.cap}`}`}
        sdk={`const t = trustOf(capture, "${chain()}"), proof = partsOf(capture, "${chain()}"), f = follow(proof, t);\nconst s = startState("${chain()}", t, f, addressOf(secret));\nverify(s, compose(s, proof, t, f, ${base() ? `{ kind: "swap", lots: ${lots()}n }` : `{ kind: "collar", units: ${collar()!.units}n, floor: ${collar()!.floor}n, cap: ${collar()!.cap}n }`}, secret), t);`} />
    </details>
  </>;
}
