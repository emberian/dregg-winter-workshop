// SPDX-License-Identifier: AGPL-3.0-or-later
// Surface 1 — Trade & Cash:
// Unified shielded (`DRGPOOL5` + `DRGRIGHT/v1` bearer positions) & public balance bar,
// plus 4 sub-0.05 ms local-quoting interactive market instruments:
//   1. Dark Swap / Hint-MLWE Flow Curve
//   2. DarkLadder LP Tap-Out & Depth Histogram
//   3. Zero-Liquidation Loans, Collars & Non-Uniform B-Spline Forecasts (deg 0..3, Hull-Projected Q62 LMSR)
//   4. Combinatorial Root-System Bundles (A_n unimodular interval matrix + 2.2 kB GGM envelopes)
// and unified Cash / L1 Bridge / @Names desk.
import { For, Match, Show, Switch, createEffect, createMemo, createResource, createSignal } from "solid-js";
import type { Markets as NodeMarkets } from "../../wallet-ext/src/node";
import type { Chain } from "../chain";
import { TOKEN, decimal, dial, sol, token, units } from "../format";
import { lastProof, lastQuoteMs, lens, recordQuoteMs } from "../lens";
import {
  type DarkLadderBin,
  EXP2_NEG_TABLE_Q62,
  buildClampedKnots,
  quoteCombinatorialHallLocal,
  quoteConstantProductLocal,
  quoteDarkLadderLocal,
  quoteScoringDealerSpline,
  quoteWaterfallLoanLocal,
} from "../quoting";
import type { Session } from "../session";
import {
  AgentIntentHook,
  Badge,
  ByteFlipperVerifier,
  Choice,
  Facts,
  Field,
  Go,
  Panel,
  Plate,
  Plates,
  PrivacyShutter,
  TheoremChip,
  doing,
  good,
} from "../ui";
import { Cash } from "./cash";
import { Crossing } from "./crossing";
import { Markets } from "./markets";
import { Names } from "./names";
import { Offline } from "./node";
import { Wallet } from "./wallet";

export type TradeMode = "flow" | "ladder" | "spline" | "bundles" | "bridge";

const MODES: readonly (readonly [TradeMode, string])[] = [
  ["flow", "Dark Swap / Flow Curve"],
  ["ladder", "DarkLadder LP Tap-Out"],
  ["spline", "Loans, Collars & B-Spline"],
  ["bundles", "Combinatorial Bundles"],
  ["bridge", "Wallet, L1 Bridge & @Names"],
];

export function modeForView(view: string): TradeMode {
  if (view === "markets") return "ladder";
  if (view === "claims") return "spline";
  if (view === "wallet" || view === "crossing" || view === "names") return "bridge";
  return "flow";
}

export function TradeCash(p: { chain: Chain; session: Session; subView?: string }) {
  const [mode, setMode] = createSignal<TradeMode>(modeForView(p.subView ?? ""));
  const [userPickedBridge, setUserPickedBridge] = createSignal(false);
  const [bridgeTab, setBridgeTab] = createSignal<"wallet" | "crossing" | "names">(
    p.subView === "crossing"
      ? "crossing"
      : p.subView === "names"
        ? "names"
        : p.chain.network()?.oneTime === false
          ? "crossing"
          : "wallet",
  );

  createEffect(() => {
    const sub = p.subView ?? "";
    if (sub === "crossing" || sub === "names" || sub === "wallet") {
      setMode("bridge");
      setBridgeTab(sub);
    } else if (sub === "markets") {
      setMode("ladder");
    } else if (sub === "claims") {
      setMode("spline");
    } else if (sub === "" || sub === "cash") {
      setMode("flow");
    }
  });

  createEffect(() => {
    if (p.chain.network()?.oneTime === false && !userPickedBridge() && p.subView !== "names" && p.subView !== "wallet") {
      setBridgeTab("crossing");
    }
  });

  const [marketsRes] = createResource(
    () => (p.chain.state() && p.chain.runs().markets ? p.chain.state()!.batches : undefined),
    () => p.chain.node().markets().catch(() => null),
  );
  const liveMarkets = createMemo<NodeMarkets | null>(had => marketsRes.latest ?? had ?? null);

  const pickBridgeTab = (next: "wallet" | "crossing" | "names") => {
    setUserPickedBridge(true);
    setBridgeTab(next);
  };

  const liveNotes = createMemo(() => p.session.view()?.notes.filter(n => !n.spent) ?? []);
  const shieldedSol = () =>
    liveNotes()
      .filter(n => n.asset === "0")
      .reduce((s, n) => s + BigInt(n.amount), 0n);
  const shieldedToken = () =>
    liveNotes()
      .filter(n => n.asset !== "0")
      .reduce((s, n) => s + BigInt(n.amount), 0n);
  const bearerRightsCount = () => {
    const extra = liveNotes().filter(n => n.asset !== "0" && n.asset !== (p.chain.state()?.of?.asset ?? "1")).length;
    return extra;
  };
  const pubAccount = () => good(p.session.view()?.account);
  const l1Account = () => good(p.session.view()?.solana);

  return (
    <div class="bn">
      <div class="lens-head">
        <div>
          <h1>Trade &amp; Cash</h1>
          <Show when={lens() !== "trade"}>
            <p class="lead">
              Shielded <code>DRGPOOL5</code> notes and bearer <code>DRGRIGHT/v1</code> positions, quoted in this browser in Q62 integers.
            </p>
          </Show>
        </div>
        <div class="bn-seg" role="group" aria-label="Trading instrument">
          <For each={MODES}>
            {([id, label]) => (
              <button type="button" aria-pressed={mode() === id} onClick={() => setMode(id)}>
                {label}
              </button>
            )}
          </For>
          <a class="button" href="#/interchain">Base &amp; Robinhood Chain</a>
        </div>
      </div>

      <Plates label="Unified balances and quoter">
        <Plate
          label="Shielded DRGPOOL5"
          value={p.session.showing() ? `${dial(shieldedSol(), 9)} SOL` : "0 SOL · Sealed"}
          sub={p.session.showing() ? `${dial(shieldedToken(), 6)} ${TOKEN} (${liveNotes().length} notes)` : "Unlock wallet or click Show balance"}
        />
        <Plate
          label="Bearer DRGRIGHT/v1"
          value={`${bearerRightsCount()} sub-assets`}
          sub="2 Td unilateral L1 Pocket Exit"
        />
        <Plate
          label="Public & L1 Solana"
          value={pubAccount() ? `${dial(BigInt(pubAccount()!.lamports), 9)} SOL` : "0 SOL"}
          sub={l1Account() ? `L1 Devnet: ${dial(BigInt(l1Account()!.balance), 9)} SOL` : "1-tx DEPOSIT / SEAL ready"}
        />
        <Plate
          label="Local Q62 Quoter"
          value={lastQuoteMs() === null ? "—" : `${lastQuoteMs()!.toFixed(3)} ms`}
          sub="Last quote, measured here · no request to a node"
        />
      </Plates>

      <Switch>
        <Match when={mode() === "flow"}>
          <FlowCurveInstrument chain={p.chain} session={p.session} />
        </Match>
        <Match when={mode() === "ladder"}>
          <DarkLadderInstrument chain={p.chain} session={p.session} markets={liveMarkets()} />
        </Match>
        <Match when={mode() === "spline"}>
          <BSplineDealerInstrument chain={p.chain} session={p.session} markets={liveMarkets()} />
          <Show when={p.chain.state() && p.chain.runs().markets}>
            <Markets chain={p.chain} session={p.session} venue="claims" embedded />
          </Show>
        </Match>
        <Match when={mode() === "bundles"}>
          <CombinatorialMatrixInstrument chain={p.chain} session={p.session} markets={liveMarkets()} />
        </Match>
        <Match when={mode() === "bridge"}>
          <div class="pick-venue">
            <div class="bn-seg" role="group" aria-label="Custody and bridge view">
              <button type="button" aria-pressed={bridgeTab() === "wallet"} onClick={() => pickBridgeTab("wallet")}>
                Public Account &amp; Links
              </button>
              <button type="button" aria-pressed={bridgeTab() === "crossing"} onClick={() => pickBridgeTab("crossing")}>
                Solana L1 Bridge
              </button>
              <button type="button" aria-pressed={bridgeTab() === "names"} onClick={() => pickBridgeTab("names")}>
                Oblivious @Names
              </button>
            </div>
          </div>
          <Switch>
            <Match when={!p.chain.state()}>
              <Offline chain={p.chain} embedded />
            </Match>
            <Match when={bridgeTab() === "crossing"}>
              <Crossing chain={p.chain} session={p.session} embedded />
            </Match>
            <Match when={bridgeTab() === "names"}>
              <Show when={p.chain.runs().names} fallback={<p class="empty" role="status">{p.chain.network()?.name} has no names.</p>}>
                <Names chain={p.chain} session={p.session} embedded />
              </Show>
            </Match>
            <Match when={true}>
              <Wallet chain={p.chain} session={p.session} embedded />
            </Match>
          </Switch>
        </Match>
      </Switch>
    </div>
  );
}

// --- 1. Dark Swap & Hint-MLWE Homomorphic Flow-Curve Instrument ---

const FLOW_TICK_NUM = [15n, 16n, 17n, 18n, 19n, 20n, 21n, 22n] as const;
const FLOW_TICK_DEN = 18n;
const FLOW_SINGLE_PRESET: readonly number[] = [100, 100, 100, 100, 0, 0, 0, 0];
const FLOW_LADDER_PRESET: readonly number[] = [100, 100, 88, 72, 50, 26, 8, 0];
/** `panzk_zkvm::solana_squared::flow_curve::FlowOrderCiphertext::WIRE_BYTES` (`8 + 32 + 32 + 84,800 + 3,328`). */
const FLOW_ORDER_WIRE_BYTES = 88_200;
/** `panzk_zkvm::solana_squared::flow_curve::FLOW_BATCH_SHARE_PAYLOAD_BYTES` (`256 * 2 * 8`). */
const FLOW_PARTIAL_SHARE_BYTES = 4_096;

type FlowTranche = {
  tickIdx: number;
  priceLabel: string;
  deltaPct: number;
  amountAtoms: bigint;
  leastAtoms: bigint;
};

function FlowCurveInstrument(p: { chain: Chain; session: Session }) {
  const [amountSol, setAmountSol] = createSignal("2.5");
  const [sellTokens, setSellTokens] = createSignal(false);
  const [curveMode, setCurveMode] = createSignal<"single" | "ladder">("single");
  // 8 step-demand weights (0..100%) across price ticks for Hint-MLWE R_q = Z_q[X]/(X^256 + 1) flow curve.
  const [stepsPct, setStepsPct] = createSignal<readonly number[]>(FLOW_SINGLE_PRESET);

  const setModeKind = (nextMode: "single" | "ladder") => {
    setCurveMode(nextMode);
    if (nextMode === "single") {
      // Collapse to a single-limit step function at the current clearing tick (1 FlowCurveOrder).
      const idx = clearing().clearIdx;
      setStepsPct(FLOW_TICK_NUM.map((_, i) => (i <= idx ? 100 : 0)));
    } else if (flowTranches().length <= 1) {
      // Populate a multi-step ladder so the user can shape and submit K separate FlowCurveOrder tranches.
      setStepsPct(FLOW_LADDER_PRESET);
    }
  };

  const hasLivePool = () => {
    const live = p.chain.state()?.pool;
    return Boolean(live && BigInt(live.lamports) > 0n);
  };
  const hasLiveFlow = () => Boolean(p.chain.state()?.of && p.chain.network()?.flow);
  const proofBadge = () => {
    const lp = lastProof();
    const timing = lp ? `Last proof ${lp.ms < 1000 ? lp.ms.toFixed(0) + " ms" : (lp.ms / 1000).toFixed(1) + " s"}` : "Warm WASM SIMD";
    if (hasLivePool() && hasLiveFlow()) return { kind: "live" as const, text: `Live Flow · ${timing}` };
    if (hasLivePool()) return { kind: "browser" as const, text: `Live Pool · ${timing}` };
    return { kind: "local" as const, text: `Local Quoting Preview · ${timing}` };
  };

  const poolReserves = createMemo(() => {
    const live = p.chain.state()?.pool;
    return live && BigInt(live.lamports) > 0n
      ? { lamports: BigInt(live.lamports), tokens: BigInt(live.tokens) }
      : { lamports: 1_250_000_000_000n, tokens: 225_000_000_000n }; // Sample reserves: 1,250 SOL / 225,000 tUSD (180 tUSD/SOL)
  });

  // 8 price ticks centered around the pool's actual spot ratio ([15..22] / 18 of spot = [150..220] on 180 tUSD/SOL).
  const flowPrices = createMemo(() => {
    const r = poolReserves();
    const spot = r.lamports > 0n ? (Number(r.tokens) / 1e6) / (Number(r.lamports) / 1e9) : 180;
    return FLOW_TICK_NUM.map(num => {
      const px = (spot * Number(num)) / Number(FLOW_TICK_DEN);
      return spot >= 10 ? String(Math.round(px)) : px.toFixed(2);
    });
  });

  const giveAtoms = createMemo(() => units(amountSol(), sellTokens() ? 6 : 9) ?? 1_000_000_000n);
  const swapQuote = createMemo(() => {
    const r = poolReserves();
    const res = quoteConstantProductLocal(r.lamports, r.tokens, sellTokens(), giveAtoms(), 30n);
    recordQuoteMs(res.quoteMs);
    return res;
  });

  // Decompose the drawn monotone step curve into exact non-zero `FlowCurveOrder` tranches (`Δpct_i * giveAtoms`).
  const flowTranches = createMemo<readonly FlowTranche[]>(() => {
    const s = stepsPct();
    const r = poolReserves();
    const prices = flowPrices();
    const totalGive = giveAtoms();
    const isSellTokens = sellTokens();
    const raw: { tickIdx: number; priceLabel: string; deltaPct: number }[] = [];
    for (let i = 0; i < FLOW_TICK_NUM.length; i++) {
      const cur = s[i] ?? 0;
      const next = i + 1 < FLOW_TICK_NUM.length ? (s[i + 1] ?? 0) : 0;
      const deltaPct = cur - next;
      if (deltaPct > 0) raw.push({ tickIdx: i, priceLabel: prices[i]!, deltaPct });
    }
    if (!raw.length || totalGive <= 0n || r.lamports <= 0n || r.tokens <= 0n) return [];
    const targetTotal = (s[0] ?? 0) >= 100 ? totalGive : (totalGive * BigInt(s[0] ?? 0)) / 100n;
    const amounts = raw.map(item => (totalGive * BigInt(item.deltaPct)) / 100n);
    let allocated = 0n;
    let largestIdx = 0;
    for (let i = 0; i < amounts.length; i++) {
      allocated += amounts[i]!;
      if (raw[i]!.deltaPct > raw[largestIdx]!.deltaPct) largestIdx = i;
    }
    if (targetTotal > allocated) {
      amounts[largestIdx] = amounts[largestIdx]! + (targetTotal - allocated);
    }
    const out: FlowTranche[] = [];
    for (let i = 0; i < raw.length; i++) {
      const amountAtoms = amounts[i]!;
      if (amountAtoms <= 0n) continue;
      const num = FLOW_TICK_NUM[raw[i]!.tickIdx]!;
      // Exact pool-anchored limit in integer atoms:
      // `!isSellTokens`: give SOL -> receive tUSD => `amount * (tokens / lamports) * (num / 18)`
      // `isSellTokens`: give tUSD -> receive SOL => `amount * (lamports / tokens) * (18 / num)`
      const rawLeast = isSellTokens
        ? (amountAtoms * r.lamports * FLOW_TICK_DEN) / (r.tokens * num)
        : (amountAtoms * r.tokens * num) / (r.lamports * FLOW_TICK_DEN);
      out.push({
        ...raw[i]!,
        amountAtoms,
        leastAtoms: rawLeast > 0n ? rawLeast : 1n,
      });
    }
    return out;
  });

  const submitFlow = doing(async () => {
    if (!hasLiveFlow()) throw new Error("Connect to a flow-enabled node with a pinned epoch key to submit FlowCurveOrder tranches.");
    const tranches = flowTranches();
    if (!tranches.length) throw new Error("Draw at least one non-zero step tranche above 0%.");
    if (!p.session.me()) await p.session.start("new");
    const receipts: string[] = [];
    for (const t of tranches) {
      const msg = await p.session.act(l => l.swap(sellTokens(), t.amountAtoms, t.leastAtoms));
      receipts.push(`@${t.priceLabel} ${TOKEN}/SOL (${t.deltaPct}%): ${msg}`);
    }
    return tranches.length === 1
      ? receipts[0]!
      : `Submitted ${tranches.length} encrypted FlowCurveOrder tranches (${(tranches.length * FLOW_ORDER_WIRE_BYTES).toLocaleString("en-US")} B total): ${receipts.join(" · ")}`;
  });

  // Clearing price intersection against aggregate batch excess demand
  const clearing = createMemo(() => {
    const s = stepsPct();
    const prices = flowPrices();
    // Aggregate supply rises across ticks while trader demand steps follow `s`.
    let clearIdx = 3;
    for (let i = 0; i < FLOW_TICK_NUM.length; i++) {
      const supplyPct = (i * 100) / (FLOW_TICK_NUM.length - 1);
      if ((s[i] ?? 0) >= supplyPct) clearIdx = i;
    }
    const price = prices[clearIdx]!;
    const fillRatio = (s[clearIdx] ?? 0) / 100;
    return { clearIdx, price, fillRatio };
  });

  const setTickStep = (idx: number, pct: number) => {
    if (curveMode() === "single") {
      setStepsPct(FLOW_TICK_NUM.map((_, i) => (i <= idx ? 100 : 0)));
      return;
    }
    const clamped = Math.max(0, Math.min(100, Math.round(pct)));
    setStepsPct(prev => {
      const next = [...prev];
      next[idx] = clamped;
      // Keep demand curve monotone non-increasing across ticks
      for (let i = 0; i < idx; i++) if (next[i]! < clamped) next[i] = clamped;
      for (let i = idx + 1; i < next.length; i++) if (next[i]! > clamped) next[i] = clamped;
      return next;
    });
  };

  const flowPath = createMemo(() => {
    const s = stepsPct();
    const w = 520;
    const h = 150;
    const padL = 38;
    const padB = 22;
    const plotW = w - padL - 14;
    const plotH = h - padB - 12;
    const segs: string[] = [];
    for (let i = 0; i < s.length; i++) {
      const x = padL + (i / (s.length - 1)) * plotW;
      const y = 12 + (1 - s[i]! / 100) * plotH;
      if (i === 0) segs.push(`M${x.toFixed(1)} ${y.toFixed(1)}`);
      else {
        const prevY = 12 + (1 - s[i - 1]! / 100) * plotH;
        segs.push(`L${x.toFixed(1)} ${prevY.toFixed(1)} L${x.toFixed(1)} ${y.toFixed(1)}`);
      }
    }
    return { d: segs.join(" "), padL, plotW, plotH };
  });

  return (
    <>
      <div class="columns">
        <Panel
          title="Dark Swap & Hint-MLWE Flow Curve"
          class="wide"
          side={<Badge kind={proofBadge().kind}>{proofBadge().text}</Badge>}
        >
          <div class="form">
            <div class="pair">
              <Choice
                name="Direction"
                of={[
                  ["buy", `Give SOL → ${TOKEN}`],
                  ["sell", `Give ${TOKEN} → SOL`],
                ]}
                value={sellTokens() ? "sell" : "buy"}
                set={v => setSellTokens(v === "sell")}
              />
              <Field
                name="Escrowed note size"
                unit={sellTokens() ? TOKEN : "SOL"}
                value={amountSol()}
                set={setAmountSol}
                numeric
              />
            </div>

            <Choice
              name="Order curve submission"
              of={[
                ["single", "Single-Limit Step (1 order)"],
                ["ladder", `Multi-Tranche Ladder (${curveMode() === "ladder" ? flowTranches().length : 6} orders)`],
              ]}
              value={curveMode()}
              set={setModeKind}
            />

            <div class="viz-box">
              <div class="lens-head">
                <strong>
                  {curveMode() === "single"
                    ? "Single-Limit Step Order (click a price tick to move limit)"
                    : "Encrypted Step-Demand Flow Curve (click any price tick to shape tranches)"}
                </strong>
                <small class="mono">
                  Batch clear: {clearing().price} {TOKEN}/SOL · {(clearing().fillRatio * 100).toFixed(0)}% filled ·{" "}
                  {flowTranches().length} tranche{flowTranches().length === 1 ? "" : "s"}
                </small>
              </div>
              <svg class="viz-svg" viewBox="0 0 520 156" role="img" aria-label="Hint-MLWE encrypted flow curve">
                <line x1="38" y1="12" x2="38" y2="134" class="viz-axis" />
                <line x1="38" y1="134" x2="506" y2="134" class="viz-axis" />
                <line x1="38" y1="73" x2="506" y2="73" class="viz-grid" />
                {/* Aggregate batch supply diagonal */}
                <path d="M38 134 L506 12" class="viz-curve-before" />
                {/* Trader encrypted monotone step curve */}
                <path d={flowPath().d} class="viz-curve-after" />
                <For each={flowPrices()}>
                  {(price, idx) => {
                    const x = () => 38 + (idx() / (FLOW_TICK_NUM.length - 1)) * 468;
                    const y = () => 12 + (1 - (stepsPct()[idx()] ?? 0) / 100) * 122;
                    return (
                      <g>
                        <rect
                          x={x() - 22}
                          y="10"
                          width="44"
                          height="126"
                          fill="transparent"
                          onClick={e => {
                            const rect = (e.currentTarget as SVGRectElement).getBoundingClientRect();
                            const rel = 1 - (e.clientY - rect.top) / Math.max(1, rect.height);
                            setTickStep(idx(), rel * 100);
                          }}
                        />
                        <circle
                          cx={x()}
                          cy={y()}
                          r={clearing().clearIdx === idx() ? 6 : 4.5}
                          class="viz-knot"
                          onClick={() => setTickStep(idx(), ((stepsPct()[idx()] ?? 0) + 25) % 125)}
                        />
                        <text x={x()} y="149" text-anchor="middle" class="viz-label">
                          {price}
                        </text>
                      </g>
                    );
                  }}
                </For>
                <text x="6" y="20" class="viz-label">
                  100%
                </text>
                <text x="12" y="134" class="viz-label">
                  0%
                </text>
              </svg>
            </div>

            <Plates label="Instant local dark swap quote">
              <Plate
                label="Pool Output"
                value={sellTokens() ? sol(swapQuote().paysAtoms) : token(swapQuote().paysAtoms)}
                sub={`Fee: ${sellTokens() ? token(swapQuote().feeAtoms) : sol(swapQuote().feeAtoms)} (30 bps)`}
              />
              <Plate
                label="Flow-Curve Fill"
                value={`${(clearing().fillRatio * 100).toFixed(0)}% @ ${clearing().price} ${TOKEN}`}
                sub="Uniform batch clearing price"
              />
              <Plate
                label="Slippage / Impact"
                value={`${swapQuote().impactPct.toFixed(3)}%`}
                sub={`Quoted locally in ${swapQuote().quoteMs.toFixed(3)} ms`}
              />
            </Plates>

            <Go
              of={submitFlow}
              name={
                hasLiveFlow()
                  ? flowTranches().length === 1
                    ? "Submit Flow Order"
                    : `Submit ${flowTranches().length} Flow Orders (${(flowTranches().length * FLOW_ORDER_WIRE_BYTES).toLocaleString("en-US")} B)`
                  : flowTranches().length === 1
                    ? "Submit Flow Order (connect flow node)"
                    : `Submit ${flowTranches().length} Flow Orders (connect flow node)`
              }
              busy={`Proving spend & encrypting ${flowTranches().length} FlowCurveOrder tranche${flowTranches().length === 1 ? "" : "s"}…`}
              disabled={!hasLiveFlow() || flowTranches().length === 0}
            />
            <p class="fine">
              Submits {flowTranches().length} encrypted <code>FlowCurveOrder</code> tranche{flowTranches().length === 1 ? "" : "s"} (
              <code>{FLOW_ORDER_WIRE_BYTES.toLocaleString("en-US")} B</code> <code>FlowOrderCiphertext</code> each):{" "}
              {flowTranches()
                .map(
                  t =>
                    `${t.deltaPct}% (${sellTokens() ? token(t.amountAtoms) : sol(t.amountAtoms)}) @ ${t.priceLabel} ${TOKEN}/SOL`,
                )
                .join(" · ") || "none (all ticks 0%)"}
              .
            </p>
            <Show when={!hasLivePool()}>
              <p class="fine">Local quoting preview over sample reserves (1,250 SOL / 225,000 {TOKEN}) — connect a flow-enabled node to submit live <code>FlowCurveOrder</code> swaps.</p>
            </Show>
            <Show when={hasLivePool() && !hasLiveFlow()}>
              <p class="fine">Connected pool reserves are live, but this node advertises no pinned <code>flow</code> epoch key; live shielded swaps require <code>GET /network</code> to include <code>flow</code>.</p>
            </Show>
          </div>
        </Panel>

        <div class="stack">
          <Panel title="DRGRIGHT/v1 Unilateral Pocket Exit" side={<Badge kind="ok">Constructive 2 Td</Badge>}>
            <Facts
              of={[
                ["Custody format", <code>subAsset(home_key, kind)</code>],
                ["Note container", "DRGPOOL5 Diamond-masked (ε_zk = 0)"],
                ["Exit liveness", "100% public compact issuer state; 0 sibling coordination"],
                ["L1 forced window", "DEPOSIT / POST / 2.2 kB SEAL direct vault_node.so log"],
              ]}
            />
          </Panel>
          <Show when={lens() === "verify"}>
            <Panel title="Mechanized Soundness & Row Profile" side={<Badge kind="browser">Verify / Math</Badge>}>
              <div class="theorem-chips">
                <TheoremChip name="exits_pay_no_more_than_the_notes" path="panzk/lean/PanZk/Zkvm/ShieldedFrozenExit.lean" />
              </div>
              <Facts
                of={[
                  ["Pool5Spend NTT muls", "26 over R_q = Z_q[X]/(X^256 + 1) (rank 25, 122-bit 2-prime CRT)"],
                  ["FlowOrderCiphertext", `${FLOW_ORDER_WIRE_BYTES.toLocaleString("en-US")} B (FLOWORD1: 8 B magic + 64 B cm/venue + 84,800 B u + 3,328 B w)`],
                  ["(SLBC, SLRN) rows", "mulRows: 4,864 · andRows: 2,048 · shoutLookups: 1,024"],
                  ["Threshold privacy", `> 2/3 validator stake required; ${FLOW_PARTIAL_SHARE_BYTES.toLocaleString("en-US")} B FlowBatchShare::d_share partial dec/validator`],
                ]}
              />
            </Panel>
          </Show>
        </div>
      </div>

      <Show when={lens() === "verify"}>
        <Panel title="Inline Proof Byte-Flipper Refuter (MosaicPCS / Π_GBF2)" side={<Badge kind="browser">Browser Specimen Verifier</Badge>}>
          <ByteFlipperVerifier initialKind="mosaic_gbf2" compact />
        </Panel>
      </Show>

      <Show when={lens() === "wire"}>
        <PrivacyShutter
          yourFacts={[
            ["Escrow", "the shielded note you fund the order with"],
            ["Private step ticks", stepsPct().map((v, i) => `${flowPrices()[i]}:${v}%`).join(" · ")],
            ["Exact size", sellTokens() ? token(giveAtoms()) : sol(giveAtoms())],
          ]}
          wireFacts={[
            ["Individual order decrypted?", "NEVER (0 individual decryptions)"],
            [
              "FlowOrderCiphertext",
              `${FLOW_ORDER_WIRE_BYTES.toLocaleString("en-US")} B each (FLOWORD1: 84,800 B u + 3,328 B w + 72 B hdr) × ${flowTranches().length} tranche${flowTranches().length === 1 ? "" : "s"} + Pool5Spend proof`,
            ],
            [
              "Validator partial share",
              `${FLOW_PARTIAL_SHARE_BYTES.toLocaleString("en-US")} B FlowBatchShare::d_share per validator; AggregateExcessDemand(X) = ∑_u c_u(X) opened at batch lock`,
            ],
          ]}
          wireHexPreview={`FLOWORD1 (${FLOW_ORDER_WIRE_BYTES.toLocaleString("en-US")} B) | escrow_note_cm (32 B) | venue_id (32 B) | u_comp (84,800 B) | w_comp (3,328 B) + Pool5Spend`}
        />
        <AgentIntentHook
          intent="solana2.dark_swap.submit_flow_order"
          schema={{
            type: "object",
            required: ["sell", "wireBytesPerOrder", "tranches"],
            properties: {
              sell: { type: "boolean", const: sellTokens() },
              wireBytesPerOrder: { type: "integer", const: FLOW_ORDER_WIRE_BYTES },
              tranches: {
                type: "array",
                const: flowTranches().map(t => ({
                  priceTusd: t.priceLabel,
                  deltaPct: t.deltaPct,
                  amount: String(t.amountAtoms),
                  least: String(t.leastAtoms),
                })),
              },
              sealedEnvelopeEndpoint: { type: "string", const: "POST /submit (kind: sealed_gg_envelope)" },
            },
          }}
          cli={`curl -sS -X POST "${p.chain.url()}/swap" -H "content-type: application/json" -d '{"venueId":"<pool>","flowCiphertext":"<88200-byte FLOWORD1 hex>","until":"<slot>","spend":"<hex>","epochKey":"<hex>","keeperCap":"<hex>"}'`}
          sdk={
            flowTranches().length <= 1
              ? `// Wallet request: submitFlowOrder (88,200 B FlowOrderCiphertext; 4,096 B validator partial share)\nawait session.act(l => l.swap(${sellTokens()}, ${flowTranches()[0]?.amountAtoms ?? giveAtoms()}n, ${flowTranches()[0]?.leastAtoms ?? 1n}n));`
              : `// Submits ${flowTranches().length} encrypted FlowCurveOrder tranches (${FLOW_ORDER_WIRE_BYTES.toLocaleString("en-US")} B FlowOrderCiphertext each)\nfor (const [amount, least] of [${flowTranches().map(t => `[${t.amountAtoms}n, ${t.leastAtoms}n]`).join(", ")}]) {\n  await session.act(l => l.swap(${sellTokens()}, amount, least));\n}`
          }
        />
      </Show>

      <Show when={p.chain.state() && p.chain.runs().notes}>
        <Cash chain={p.chain} session={p.session} embedded />
      </Show>
    </>
  );
}

// --- 2. DarkLadder Reversible LP Tap-Out & Depth Histogram ---

const INITIAL_LADDER_BINS: readonly DarkLadderBin[] = [
  { binIndex: 0, owner: 0, ownerLabel: "LP Alpha", priceLamports: 4_800_000n, lots: 4 },
  { binIndex: 1, owner: 1, ownerLabel: "LP Beta", priceLamports: 5_000_000n, lots: 6 },
  { binIndex: 2, owner: 0, ownerLabel: "LP Alpha", priceLamports: 5_200_000n, lots: 8 },
  { binIndex: 3, owner: 2, ownerLabel: "LP Gamma", priceLamports: 5_400_000n, lots: 10 },
  { binIndex: 4, owner: 1, ownerLabel: "LP Beta", priceLamports: 5_600_000n, lots: 9 },
  { binIndex: 5, owner: 0, ownerLabel: "LP Alpha", priceLamports: 5_800_000n, lots: 7 },
  { binIndex: 6, owner: 2, ownerLabel: "LP Gamma", priceLamports: 6_100_000n, lots: 5 },
  { binIndex: 7, owner: 1, ownerLabel: "LP Beta", priceLamports: 6_400_000n, lots: 4 },
];

function DarkLadderInstrument(p: { chain: Chain; session: Session; markets: NodeMarkets | null }) {
  const [cursorBefore, setCursorBefore] = createSignal(18);
  const [deltaLots, setDeltaLots] = createSignal(6);
  const [tappedOut, setTappedOut] = createSignal<ReadonlySet<number>>(new Set());

  const liveBooksCount = () => p.markets?.books.length ?? 0;
  const liveBookOffers = () =>
    (p.markets?.books ?? []).reduce((n, b) => n + b.slots.filter(s => s.maker !== 0 && s.qty !== "0").length, 0);

  const quote = createMemo(() => {
    const q = quoteDarkLadderLocal(INITIAL_LADDER_BINS, cursorBefore(), deltaLots(), tappedOut());
    recordQuoteMs(q.quoteMs);
    return q;
  });

  const toggleOwnerTapOut = (owner: number) => {
    setTappedOut(prev => {
      const next = new Set(prev);
      if (next.has(owner)) next.delete(owner);
      else next.add(owner);
      return next;
    });
  };

  const maxLotsInBin = () => Math.max(1, ...quote().binsAfterTapOut.map(b => b.lots));

  return (
    <>
      <div class="columns">
        <Panel
          title="DarkLadder Reversible Bins & LP Tap-Out"
          class="wide"
          side={<Badge kind="local">Interactive Mechanism &amp; Quoting Simulator</Badge>}
          note={
            liveBooksCount() > 0
              ? `Zero per-fill reports (prefix_optimal) simulated locally. Connected node has ${liveBooksCount()} live orderbook${liveBooksCount() === 1 ? "" : "s"} (${liveBookOffers()} resting offers) and a CLMM pool in the Markets desk below.`
              : "Zero per-fill reports (prefix_optimal) simulated locally in Q62/BigInt — no orders are sent from this simulator."
          }
        >
          <div class="form">
            <div class="viz-box">
              <div class="lens-head">
                <strong>Clickable Depth Ladder &amp; Reversible Bin Histogram</strong>
                <small class="mono">
                  Cursor k: {quote().cursorBefore} → {quote().cursorAfter} / {quote().totalLots} lots · Boundary p ={" "}
                  {sol(quote().boundaryPriceLamports)}
                </small>
              </div>
              <svg class="viz-svg" viewBox="0 0 520 164" role="img" aria-label="DarkLadder bin histogram">
                <line x1="32" y1="136" x2="508" y2="136" class="viz-axis" />
                {(() => {
                  const bins = quote().binsAfterTapOut;
                  const countBins = Math.max(1, bins.length);
                  const colW = 460 / countBins;
                  let runningLots = 0;
                  return (
                    <For each={bins}>
                      {b => {
                        const startLot = runningLots;
                        runningLots += b.lots;
                        const endLot = runningLots;
                        const barH = (b.lots / maxLotsInBin()) * 112;
                        const idx = bins.indexOf(b);
                        const x = 38 + idx * colW;
                        const y = 136 - barH;
                        const filled = endLot <= quote().cursorAfter;
                        return (
                          <g>
                            <rect
                              x={x}
                              y={y}
                              width={Math.max(14, colW - 8)}
                              height={barH}
                              rx="3"
                              class="viz-bin"
                              data-filled={filled || undefined}
                              onClick={() => setDeltaLots(endLot - quote().cursorBefore)}
                            >
                              <title>
                                {b.ownerLabel}: {b.lots} lots @ {sol(b.priceLamports)} (click to sweep cursor to {endLot})
                              </title>
                            </rect>
                            <text x={x + (colW - 8) / 2} y={y - 4} text-anchor="middle" class="viz-label">
                              {b.lots}
                            </text>
                            <text x={x + (colW - 8) / 2} y="151" text-anchor="middle" class="viz-label">
                              {(Number(b.priceLamports) / 1e6).toFixed(1)}m
                            </text>
                            <Show when={quote().cursorAfter > startLot && quote().cursorAfter <= endLot}>
                              <line
                                x1={x + ((quote().cursorAfter - startLot) / b.lots) * (colW - 8)}
                                y1="12"
                                x2={x + ((quote().cursorAfter - startLot) / b.lots) * (colW - 8)}
                                y2="140"
                                class="viz-cursor"
                              />
                            </Show>
                          </g>
                        );
                      }}
                    </For>
                  );
                })()}
              </svg>
            </div>

            <div class="pair">
              <label class="field">
                <span>Opening cursor k₀ ({quote().cursorBefore} lots)</span>
                <input
                  type="range"
                  min="0"
                  max={quote().totalLots}
                  value={quote().cursorBefore}
                  onInput={e => setCursorBefore(Number(e.currentTarget.value))}
                />
              </label>
              <label class="field">
                <span>Signed trade Δk ({deltaLots() >= 0 ? `+${deltaLots()}` : deltaLots()} lots)</span>
                <input
                  type="range"
                  min={-quote().cursorBefore}
                  max={quote().totalLots - quote().cursorBefore}
                  value={deltaLots()}
                  onInput={e => setDeltaLots(Number(e.currentTarget.value))}
                />
              </label>
            </div>

            <Plates label="DarkLadder reversible execution readout">
              <Plate
                label="Signed Quote ΔY"
                value={`${quote().tradePaymentLamports >= 0n ? "+" : "−"}${sol(
                  quote().tradePaymentLamports >= 0n ? quote().tradePaymentLamports : -quote().tradePaymentLamports,
                )}`}
                sub="Telescope-exact reversible potential"
              />
              <Plate
                label="Vault Backing (X, Y)"
                value={`${quote().vaultBaseLots} lots · ${sol(quote().vaultQuoteLamports)}`}
                sub={`Local quote: ${quote().quoteMs.toFixed(3)} ms`}
              />
              <Plate
                label="Dual Certificate"
                value={quote().prefixOptimalHolds ? "p·k = cost + disc ✓" : "Violation"}
                sub={`discount(p) = ${sol(quote().dualDiscountLamports)}`}
              />
            </Plates>
          </div>
        </Panel>

        <div class="stack">
          <Panel
            title="Irrevocable LP Tap-Out (DarkLadder.tap_out)"
            note="Toggle any LP leaving: their lots vanish on BOTH sides of cursor k, while every remaining LP's (X, Y) payout stays invariant."
          >
            <div class="actions">
              <For each={[0, 1, 2]}>
                {owner => {
                  const label = ["LP Alpha", "LP Beta", "LP Gamma"][owner]!;
                  const out = () => tappedOut().has(owner);
                  return (
                    <button
                      type="button"
                      classList={{ primary: out() }}
                      aria-pressed={out()}
                      onClick={() => toggleOwnerTapOut(owner)}
                    >
                      {out() ? `Restore ${label}` : `Tap Out ${label}`}
                    </button>
                  );
                }}
              </For>
            </div>
            <div class="scroll more">
              <table>
                <thead>
                  <tr>
                    <th>LP Owner</th>
                    <th class="n">Base X (drop k)</th>
                    <th class="n">Quote Y (take k)</th>
                  </tr>
                </thead>
                <tbody>
                  <For each={quote().ownerPayouts}>
                    {o => (
                      <tr>
                        <td>{o.ownerLabel}</td>
                        <td class="n">{o.baseLots} lots</td>
                        <td class="n">{sol(o.quoteLamports)}</td>
                      </tr>
                    )}
                  </For>
                </tbody>
              </table>
            </div>
          </Panel>

          <Show when={lens() === "verify"}>
            <Panel title="DarkLadder Mechanized Theorems" side={<Badge kind="browser">Verify / Math</Badge>}>
              <div class="theorem-chips">
                <TheoremChip name="DarkLadder.prefix_optimal" path="docs/notes/DarkLadder.lean" />
                <TheoremChip name="DarkLadder.tap_conserves" path="docs/notes/DarkLadder.lean" />
                <TheoremChip name="DarkLadder.tap_out" path="docs/notes/DarkLadder.lean" />
                <TheoremChip name="DarkLadder.telescope" path="docs/notes/DarkLadder.lean" />
                <TheoremChip name="DarkLadder.adjacent_exits" path="docs/notes/DarkLadder.lean" />
              </div>
            </Panel>
          </Show>
        </div>
      </div>

      <Show when={lens() === "wire"}>
        <AgentIntentHook
          intent="solana2.markets.order_or_ladder_quote"
          schema={{
            type: "object",
            required: ["cursorBefore", "deltaLots", "tappedOutOwners"],
            properties: {
              cursorBefore: { type: "integer", const: quote().cursorBefore },
              deltaLots: { type: "integer", const: deltaLots() },
              tappedOutOwners: { type: "array", items: { type: "integer" } },
            },
          }}
          cli={`curl -sS -X POST "${p.chain.url()}/market" -H "content-type: application/json" -d '{"act":"order","venue":[0,0,0,0],"sell":false,"amount":1000000000,"least":1}'`}
          sdk={`// Local DarkLadder exact simulator:\nconst q = quoteDarkLadderLocal(bins, ${quote().cursorBefore}, ${deltaLots()}, new Set([${[...tappedOut()].join(", ")}]));\n// Live CLMM / Orderbook execution:\nawait session.act(l => l.trade(${p.markets?.books[0] ? JSON.stringify(p.markets.books[0].address) : "null"}, false, 1_000_000_000n, 1n));`}
        />
      </Show>

      <Show when={p.chain.state() && p.chain.runs().markets}>
        <Markets chain={p.chain} session={p.session} embedded />
      </Show>
    </>
  );
}

// --- 3. Zero-Liquidation Loans, Collars & Non-Uniform B-Spline Forecasts (Hull-Projected Q62 LMSR) ---

function BSplineDealerInstrument(p: { chain: Chain; session: Session; markets: NodeMarkets | null }) {
  const DOMAIN_MIN = 100n;
  const DOMAIN_MAX = 260n;
  const SET_UNIT = 1_000_000_000n; // 1 SOL per complete set
  const B_LIQUIDITY = 25_000_000_000n; // 25 SOL Base-2 LMSR depth

  const [degree, setDegree] = createSignal<number>(2);
  const [interiorKnots, setInteriorKnots] = createSignal<readonly bigint[]>([145n, 180n, 215n]);
  const [selectedLeg, setSelectedLeg] = createSignal<number>(2);
  const [buyShares, setBuyShares] = createSignal<number>(5);
  const [washMode, setWashMode] = createSignal<boolean>(false);
  const [loanDebtUsd, setLoanDebtUsd] = createSignal<string>("145");
  const [draggingKnot, setDraggingKnot] = createSignal<number | null>(null);

  const liveClaims = () => p.markets?.claims ?? [];
  const liveCurveMarket = () => liveClaims().find(c => "curve" in c.of.shape);
  const liveLoanMarket = () => liveClaims().find(c => "loan" in c.of.shape);

  const knots = createMemo(() => buildClampedKnots(DOMAIN_MIN, DOMAIN_MAX, interiorKnots(), degree()));
  const legsCount = createMemo(() => knots().length - degree() - 1);

  const netDemand = createMemo(() =>
    Array.from({ length: legsCount() }, (_, i) => {
      // Gentle market demand centered around middle leg (`inv_i = max(q_sold) - q_sold_i` in `ScoringRuleV1`)
      const mid = Math.floor(legsCount() / 2);
      const dist = BigInt(Math.abs(i - mid));
      return (8n - (dist < 8n ? dist : 8n)) * 1_500_000_000n;
    }),
  );

  const deltaVector = createMemo(() => {
    const k = legsCount();
    const qty = BigInt(buyShares()) * SET_UNIT;
    if (washMode()) {
      return new Array<bigint>(k).fill(qty);
    }
    const leg = Math.min(k - 1, Math.max(0, selectedLeg()));
    return Array.from({ length: k }, (_, i) => (i === leg ? qty : 0n));
  });

  const splineQuote = createMemo(() => {
    const q = quoteScoringDealerSpline({
      knots: knots(),
      degree: degree(),
      netDemandAtoms: netDemand(),
      bAtoms: B_LIQUIDITY,
      deltaLegsAtoms: deltaVector(),
      setUnitAtoms: SET_UNIT,
      kappaBps: 12n,
      kappaPrimeBps: 18n,
      curveSamples: 40,
    });
    recordQuoteMs(q.quoteMs);
    return q;
  });

  const updateKnotAt = (idx: number, val: bigint) => {
    const clamped = val < DOMAIN_MIN + 5n ? DOMAIN_MIN + 5n : val > DOMAIN_MAX - 5n ? DOMAIN_MAX - 5n : val;
    setInteriorKnots(prev => {
      const next = [...prev];
      next[idx] = clamped;
      next.sort((a, b) => (a < b ? -1 : a > b ? 1 : 0));
      return next;
    });
  };

  let svgRef!: SVGSVGElement;
  const onPointerMoveSvg = (e: PointerEvent) => {
    const kIdx = draggingKnot();
    if (kIdx === null || !svgRef) return;
    const rect = svgRef.getBoundingClientRect();
    const rel = Math.max(0, Math.min(1, (e.clientX - rect.left - (36 / 540) * rect.width) / ((490 / 540) * rect.width)));
    const xVal = DOMAIN_MIN + BigInt(Math.round(rel * Number(DOMAIN_MAX - DOMAIN_MIN)));
    updateKnotAt(kIdx, xVal);
  };

  const chartPaths = createMemo(() => {
    const c = splineQuote().curve;
    if (!c.length) return { before: "", after: "", area: "", payoff: "" };
    const padL = 36;
    const plotW = 490;
    const plotH = 128;
    const topY = 12;
    let maxD = 1n;
    let maxP = 1n;
    for (const pt of c) {
      if (pt.densityBeforeQ62 > maxD) maxD = pt.densityBeforeQ62;
      if (pt.densityAfterQ62 > maxD) maxD = pt.densityAfterQ62;
      if (pt.traderPayoffAtoms > maxP) maxP = pt.traderPayoffAtoms;
    }
    const xCoord = (x: bigint) => padL + (Number(x - DOMAIN_MIN) / Number(DOMAIN_MAX - DOMAIN_MIN)) * plotW;
    const dCoord = (d: bigint) => topY + (1 - Number(d) / Number(maxD)) * plotH;
    const pCoord = (pay: bigint) => topY + (1 - Number(pay) / Number(maxP)) * plotH;

    const beforePts = c.map((pt, i) => `${i === 0 ? "M" : "L"}${xCoord(pt.x).toFixed(1)} ${dCoord(pt.densityBeforeQ62).toFixed(1)}`).join(" ");
    const afterPts = c.map((pt, i) => `${i === 0 ? "M" : "L"}${xCoord(pt.x).toFixed(1)} ${dCoord(pt.densityAfterQ62).toFixed(1)}`).join(" ");
    const areaPts = `${afterPts} L${xCoord(c.at(-1)!.x).toFixed(1)} ${(topY + plotH).toFixed(1)} L${xCoord(c[0]!.x).toFixed(1)} ${(topY + plotH).toFixed(1)} Z`;
    const payoffPts = c.map((pt, i) => `${i === 0 ? "M" : "L"}${xCoord(pt.x).toFixed(1)} ${pCoord(pt.traderPayoffAtoms).toFixed(1)}`).join(" ");
    return { before: beforePts, after: afterPts, area: areaPts, payoff: payoffPts };
  });

  // Zero-liquidation Waterfall loan payoff preview using exact BigInt integer arithmetic (`quoting.ts`).
  const loanPreview = createMemo(() => {
    const debtUnits = units(loanDebtUsd(), 6) ?? 145_000_000n;
    return [100n, 130n, 145n, 180n, 240n].map(spotWhole => {
      const split = quoteWaterfallLoanLocal(SET_UNIT, debtUnits, spotWhole * 1_000_000n);
      return { spot: spotWhole, ...split };
    });
  });

  return (
    <>
      <div class="columns">
        <Panel
          title="Non-Uniform B-Spline Forecast & Hull-Projected Q62 ScoringDealer"
          class="wide"
          side={
            <Badge kind={splineQuote().certAfter.valid ? (liveCurveMarket() ? "ok" : "local") : "bad"}>
              {splineQuote().certAfter.valid
                ? liveCurveMarket()
                  ? "Live Claim Venue · Price in the hull"
                  : "Simulator · Price in the hull"
                : "Price outside the hull"}
            </Badge>
          }
          note={
            liveClaims().length > 0
              ? `Interactive Q62 hull-projected quoter. Connected node exposes ${liveClaims().length} live claim market${liveClaims().length === 1 ? "" : "s"} in the Claims desk below.`
              : "Interactive mechanism & quoting simulator (Q62 integers in this browser; connect a node with markets to trade live claims)."
          }
        >
          <div class="form">
            <div class="lens-head">
              <div class="bn-seg" role="group" aria-label="B-Spline degree">
                <For each={[0, 1, 2, 3]}>
                  {d => (
                    <button type="button" aria-pressed={degree() === d} onClick={() => setDegree(d)}>
                      deg {d} ({["Step", "Linear", "Quadratic", "Cubic"][d]})
                    </button>
                  )}
                </For>
              </div>
              <button
                type="button"
                aria-pressed={washMode()}
                onClick={() => setWashMode(!washMode())}
              >
                {washMode() ? "Complete-Set Wash (G=0, R=0 ⇒ Fee=0)" : `Single Leg B_${Math.min(legsCount() - 1, selectedLeg())},${degree()}`}
              </button>
            </div>

            <div class="viz-box">
              <div class="lens-head">
                <strong>Implied Density (blue) &amp; Payoff-at-Expiry (green) — drag amber knot handles</strong>
                <small class="mono">
                  Knots: [{interiorKnots().map(String).join(", ")}] {TOKEN}/SOL · {legsCount()} spline legs
                </small>
              </div>
              <svg
                ref={svgRef}
                class="viz-svg"
                viewBox="0 0 540 162"
                role="img"
                aria-label="Non-uniform B-spline probability density and payoff curves"
                onPointerMove={onPointerMoveSvg}
                onPointerUp={() => setDraggingKnot(null)}
                onPointerLeave={() => setDraggingKnot(null)}
              >
                <line x1="36" y1="12" x2="36" y2="140" class="viz-axis" />
                <line x1="36" y1="140" x2="526" y2="140" class="viz-axis" />
                <path d={chartPaths().area} class="viz-area-after" />
                <path d={chartPaths().before} class="viz-curve-before" />
                <path d={chartPaths().after} class="viz-curve-after" />
                <path d={chartPaths().payoff} class="viz-payoff" />
                <For each={interiorKnots()}>
                  {(kVal, idx) => {
                    const x = () => 36 + (Number(kVal - DOMAIN_MIN) / Number(DOMAIN_MAX - DOMAIN_MIN)) * 490;
                    return (
                      <g>
                        <line x1={x()} y1="12" x2={x()} y2="140" class="viz-grid" />
                        <circle
                          cx={x()}
                          cy="140"
                          r="6"
                          class="viz-knot"
                          onPointerDown={e => {
                            (e.currentTarget as SVGCircleElement).setPointerCapture?.(e.pointerId);
                            setDraggingKnot(idx());
                          }}
                        >
                          <title>Drag interior knot #{idx() + 1} ({String(kVal)})</title>
                        </circle>
                        <text x={x()} y="155" text-anchor="middle" class="viz-label">
                          {String(kVal)}
                        </text>
                      </g>
                    );
                  }}
                </For>
                <text x="36" y="155" text-anchor="middle" class="viz-label">
                  {String(DOMAIN_MIN)}
                </text>
                <text x="526" y="155" text-anchor="middle" class="viz-label">
                  {String(DOMAIN_MAX)}
                </text>
              </svg>
            </div>

            <div class="pair">
              <label class="field">
                <span>
                  Active B-Spline Leg ({Math.min(legsCount() - 1, selectedLeg())} of {legsCount() - 1})
                </span>
                <input
                  type="range"
                  min="0"
                  max={Math.max(0, legsCount() - 1)}
                  value={Math.min(legsCount() - 1, selectedLeg())}
                  disabled={washMode()}
                  onInput={e => setSelectedLeg(Number(e.currentTarget.value))}
                />
              </label>
              <label class="field">
                <span>Order Size ({buyShares()} sets)</span>
                <input
                  type="range"
                  min="1"
                  max="25"
                  value={buyShares()}
                  onInput={e => setBuyShares(Number(e.currentTarget.value))}
                />
              </label>
            </div>

            <Plates label="Q62 Hull-projected ScoringDealer quote">
              <Plate
                label="Principal Cost"
                value={sol(splineQuote().principalCostAtoms)}
                sub={`Max expiry payout: ${sol(splineQuote().maxExpiryPayoutAtoms)}`}
              />
              <Plate
                label="κG + κ'R Wash-Inv Fee"
                value={sol(splineQuote().fee.feeAtoms)}
                sub={`G=${decimal(splineQuote().fee.grossDispersionAtoms, 9)} · R=${decimal(splineQuote().fee.residualSpanAtoms, 9)}`}
              />
              <Plate
                label="Carathéodory Cert"
                value={`Rank ${splineQuote().certAfter.caratheodoryRank} ≤ ${splineQuote().certAfter.maxAllowedRank} · Gap ${String(splineQuote().certAfter.kktDualGapQ62)}`}
                sub={`Loss ≤ ${sol(splineQuote().boundedLossAtoms)} over ${splineQuote().stateCount} states · ${splineQuote().quoteMs.toFixed(3)} ms`}
              />
            </Plates>
          </div>
        </Panel>

        <div class="stack">
          <Panel
            title="Zero-Liquidation Waterfall Loan & Collar"
            side={
              <Badge kind={liveLoanMarket() ? "live" : "local"}>
                {liveLoanMarket() ? `Live Loan · ${liveLoanMarket()!.name}` : "Interactive Mechanism & Quoting Simulator"}
              </Badge>
            }
            note="1 SOL collateral split into Senior Lender + Borrower bearer DRGRIGHT/v1 legs using exact BigInt division (lender + borrower = 1 SOL identically)."
          >
            <Field name="Senior debt cap per 1 SOL set" unit={TOKEN} value={loanDebtUsd()} set={setLoanDebtUsd} numeric />
            <div class="scroll more">
              <table>
                <thead>
                  <tr>
                    <th>Terminal Price</th>
                    <th class="n">Lender Leg</th>
                    <th class="n">Borrower Leg</th>
                    <th class="n">Sum</th>
                  </tr>
                </thead>
                <tbody>
                  <For each={loanPreview()}>
                    {row => (
                      <tr>
                        <td>
                          {String(row.spot)} {TOKEN}
                        </td>
                        <td class="n">{dial(row.lenderAtoms, 9)} SOL</td>
                        <td class="n">{dial(row.borrowerAtoms, 9)} SOL</td>
                        <td class="n">{dial(row.totalAtoms, 9)} SOL</td>
                      </tr>
                    )}
                  </For>
                </tbody>
              </table>
            </div>
          </Panel>

          <Show when={lens() === "verify"}>
            <Panel title="Carathéodory Hull & Q62 Verification" side={<Badge kind="browser">Verify / Math</Badge>}>
              <div class="theorem-chips">
                <TheoremChip name="hoard_is_claims" path="panzk/lean/PanZk/Zkvm/PartitionMarket.lean" />
                <TheoremChip name="payout_is_of_state" path="panzk/lean/PanZk/Zkvm/PartitionMarket.lean" />
                <TheoremChip name="hull_bounded_loss" path="panzk/lean/PanZk/Zkvm/ScoringDealer.lean" />
                <TheoremChip name="hull_no_dutch_book" path="panzk/lean/PanZk/Zkvm/ScoringDealer.lean" />
                <TheoremChip name="every_note_has_an_exit" path="panzk/lean/PanZk/Zkvm/PartitionMarket.lean" />
              </div>
              <Facts
                of={[
                  ["63-entry isqrt table", `table[0] = ${String(EXP2_NEG_TABLE_Q62[0])} (2^61), table[1] = ${String(EXP2_NEG_TABLE_Q62[1])}`],
                  ["Dealer potential Ŵ(inv)", `${sol(splineQuote().potentialBeforeAtoms)} → ${sol(splineQuote().potentialAfterAtoms)} (sets minted: ${sol(splineQuote().completeSetsMintedAtoms)})`],
                  ["Hull weights ∑ λ_r", `${String(splineQuote().certAfter.weightsSumQ62)} === 2^62 (${splineQuote().certAfter.dutchBookFree ? "Dutch-book free ✓" : "bad"})`],
                  ["Price minus mixture", `${String(splineQuote().certAfter.kktDualGapQ62)} of 2^62, allowed ${String(splineQuote().certAfter.toleranceQ62)}`],
                  ["Loss from here, at most", `${sol(splineQuote().boundedLossAtoms)}`],
                  ["Founding subsidy -Ŵ(0)", `${sol(splineQuote().foundingSubsidyAtoms)} over ${splineQuote().stateCount} states (${splineQuote().settlement})`],
                ]}
              />
            </Panel>
          </Show>
        </div>
      </div>

      <Show when={lens() === "wire"}>
        <AgentIntentHook
          intent="solana2.claims.order_or_split"
          schema={{
            type: "object",
            required: ["degree", "interiorKnots", "leg", "sets"],
            properties: {
              degree: { type: "integer", minimum: 0, maximum: 3, const: degree() },
              interiorKnots: { type: "array", items: { type: "string" } },
              leg: { type: "integer", const: Math.min(legsCount() - 1, selectedLeg()) },
              sets: { type: "integer", const: buyShares() },
            },
          }}
          cli={`curl -sS -X POST "${p.chain.url()}/market" -H "content-type: application/json" -d '{"act":"claims","of":{"market":[0,0,0,0],"do":"bid","basket":[${Math.min(legsCount() - 1, selectedLeg())},${Math.min(legsCount() - 1, selectedLeg())}],"lots":${buyShares()}}}'`}
          sdk={`await session.act(l => l.claimOrder(${JSON.stringify(liveCurveMarket()?.of.address ?? liveClaims()[0]?.of.address ?? "<claim_market_address>")}, false, [${Math.min(legsCount() - 1, selectedLeg())}, ${Math.min(legsCount() - 1, selectedLeg())}], 50n, ${buyShares()}n, true));`}
        />
      </Show>
    </>
  );
}

// --- 4. Combinatorial Root-System (A_n) Unimodular Bundle Matrix ---

const ROOT_GOODS = ["GPU hour", "Memory hour", "NVMe IOPS", "Bandwidth"] as const;

const HOUSE_ROOT_ORDERS = [
  { sell: true, basket: [0, 0] as const, limitLamports: 38_000_000n, lots: 12n },
  { sell: true, basket: [1, 1] as const, limitLamports: 21_000_000n, lots: 12n },
  { sell: true, basket: [2, 2] as const, limitLamports: 14_000_000n, lots: 12n },
  { sell: true, basket: [3, 3] as const, limitLamports: 9_000_000n, lots: 12n },
  { sell: true, basket: [0, 2] as const, limitLamports: 69_000_000n, lots: 8n },
  { sell: false, basket: [0, 1] as const, limitLamports: 56_000_000n, lots: 6n },
  { sell: false, basket: [1, 3] as const, limitLamports: 42_000_000n, lots: 6n },
];

function CombinatorialMatrixInstrument(p: { chain: Chain; session: Session; markets: NodeMarkets | null }) {
  const [range, setRange] = createSignal<readonly [number, number]>([0, 2]);
  const [sell, setSell] = createSignal(false);
  const [lotsText, setLotsText] = createSignal("4");
  const [limitSol, setLimitSol] = createSignal("0.074");
  const [ggmSealed, setGgmSealed] = createSignal(true);

  const liveHall = () => p.markets?.hall ?? null;
  const goodsList = createMemo(() => {
    const h = liveHall();
    return h && h.market.goods.length > 0 ? h.market.goods.map(g => g.name) : [...ROOT_GOODS];
  });
  const clampedRange = createMemo<readonly [number, number]>(() => {
    const maxIdx = Math.max(0, goodsList().length - 1);
    const [a, b] = range();
    const lo = Math.max(0, Math.min(maxIdx, a));
    const hi = Math.max(lo, Math.min(maxIdx, b));
    return [lo, hi];
  });

  const restingOrders = createMemo(() => {
    const h = liveHall();
    if (!h) return HOUSE_ROOT_ORDERS;
    const src = h.waiting.length ? h.waiting : h.quotes;
    return src.map(o => ({
      sell: o.sell,
      basket: o.basket,
      limitLamports: BigInt(o.limit),
      lots: BigInt(o.lots),
    }));
  });

  const lotsVal = () => units(lotsText(), 0) ?? 1n;
  const limitLamports = () => units(limitSol(), 9) ?? 70_000_000n;
  const hallLevel = () => (liveHall() ? BigInt(liveHall()!.market.level) : 1_000_000n);
  const limitLevels = () => {
    const step = hallLevel();
    return step > 0n ? limitLamports() / step : 0n;
  };

  const hallQuote = createMemo(() => {
    const q = quoteCombinatorialHallLocal(
      goodsList().length,
      [
        ...restingOrders(),
        { sell: sell(), basket: clampedRange(), limitLamports: limitLamports(), lots: lotsVal(), isCandidate: true },
      ],
    );
    recordQuoteMs(q.quoteMs);
    return q;
  });

  const submitHallOrder = doing(async () => {
    const h = liveHall();
    if (!h) throw new Error("Connect to a node with an active bundle hall to submit live orders.");
    const lots = lotsVal();
    const step = BigInt(h.market.level);
    const rawLimit = limitLamports();
    if (lots <= 0n || lots > BigInt(h.market.most)) throw new Error(`Enter whole lots from 1 to ${h.market.most}.`);
    if (rawLimit <= 0n || rawLimit % step !== 0n || rawLimit / step >= BigInt(h.market.levels)) {
      throw new Error(`Prices must be a multiple of ${sol(step)} below ${sol(step * BigInt(h.market.levels))}.`);
    }
    const [a, b] = clampedRange();
    const lvl = rawLimit / step;
    if (!p.session.me()) await p.session.start("new");
    const useSealed = ggmSealed() && p.chain.network()?.sealers != null;
    return p.session.act(l => (useSealed ? l.sealedBasket(sell(), [a, b], lvl, lots) : l.basket(sell(), [a, b], lvl, lots, false)));
  });

  const bundleLabel = ([a, b]: readonly [number, number]) => goodsList().slice(a, b + 1).join(" + ");

  return (
    <div class="columns">
      <Panel
        title={`Combinatorial Root-System (A${goodsList().length}) Incidence Matrix`}
        class="wide"
        side={
          <Badge kind={liveHall() ? "live" : "local"}>
            {liveHall()
              ? `Live Bundle Hall · Batch ${liveHall()!.batch}`
              : "Interactive Mechanism & Quoting Simulator"}
          </Badge>
        }
        note={
          liveHall()
            ? `Live goods and resting quotes from node batch ${liveHall()!.batch} (step ${sol(hallLevel())}).`
            : "Local unimodular circulation solver over sample A₄ goods — connect a node with markets to submit live hall orders."
        }
      >
        <div class="form">
          <div class="matrix-grid">
            <table class="matrix-table" aria-label="Combinatorial root-system bundle matrix">
              <thead>
                <tr>
                  <th>From \ To</th>
                  <For each={goodsList()}>{g => <th>{g}</th>}</For>
                </tr>
              </thead>
              <tbody>
                <For each={goodsList()}>
                  {(fromName, rIdx) => (
                    <tr>
                      <th>{fromName}</th>
                      <For each={goodsList()}>
                        {(_, cIdx) => (
                          <td>
                            <Show
                              when={cIdx() >= rIdx()}
                              fallback={<span class="quiet">·</span>}
                            >
                              {(() => {
                                const sumPrice = () =>
                                  hallQuote()
                                    .pricesLamports.slice(rIdx(), cIdx() + 1)
                                    .reduce((a, b) => a + b, 0n);
                                const active = () => clampedRange()[0] === rIdx() && clampedRange()[1] === cIdx();
                                return (
                                  <button
                                    type="button"
                                    class="matrix-cell"
                                    aria-pressed={active()}
                                    onClick={() => setRange([rIdx(), cIdx()])}
                                  >
                                    <strong>{rIdx() === cIdx() ? goodsList()[rIdx()] : `[${rIdx()}..${cIdx()}] (${cIdx() - rIdx() + 1})`}</strong>
                                    <small>{decimal(sumPrice(), 9)} SOL</small>
                                  </button>
                                );
                              })()}
                            </Show>
                          </td>
                        )}
                      </For>
                    </tr>
                  )}
                </For>
              </tbody>
            </table>
          </div>

          <div class="pair">
            <Choice
              name="Side"
              of={[
                ["buy", `Buy (${bundleLabel(clampedRange())})`],
                ["sell", `Sell (${bundleLabel(clampedRange())})`],
              ]}
              value={sell() ? "sell" : "buy"}
              set={v => setSell(v === "sell")}
            />
            <Choice
              name="Envelope privacy"
              of={[
                ["ggm", p.chain.network()?.sealers ? "Sealed Batch Order (Slot-Encrypted)" : "Sealed Envelope Preview"],
                ["open", "Public Hall Order"],
              ]}
              value={ggmSealed() ? "ggm" : "open"}
              set={v => setGgmSealed(v === "ggm")}
            />
          </div>

          <div class="pair">
            <Field name="Bundle lots" value={lotsText()} set={setLotsText} numeric />
            <Field name={sell() ? "Minimum bundle price" : "Maximum bundle price"} unit="SOL" value={limitSol()} set={setLimitSol} numeric />
          </div>

          <Plates label="Unimodular clearing readout">
            <Plate
              label="Candidate Fill"
              value={`${String(hallQuote().candidateFilledLots)} / ${String(lotsVal())} lots`}
              sub={`@ ${sol(hallQuote().candidateBundlePriceLamports)} per bundle`}
            />
            <Plate
              label="Welfare Certificate"
              value={`Primal ${sol(hallQuote().primalSurplusLamports)}`}
              sub={`Dual ${sol(hallQuote().dualUpperBoundLamports)} · Gap ${String(hallQuote().kktGapLamports)}`}
            />
            <Plate
              label="StrandResidual"
              value={`[${hallQuote().strandResiduals.map(String).join(", ")}]`}
              sub={`Solved in ${hallQuote().quoteMs.toFixed(3)} ms`}
            />
          </Plates>

          <Show when={liveHall()}>
            <Go
              of={submitHallOrder}
              name={ggmSealed() && p.chain.network()?.sealers ? "Submit Sealed Hall Order" : "Submit Public Hall Order"}
              busy={ggmSealed() && p.chain.network()?.sealers ? "Sealing for batch close…" : "Placing hall order…"}
            />
          </Show>
        </div>
      </Panel>

      <div class="stack">
        <Panel
          title="Uniform Per-Good Clearing Vector"
          side={
            <Badge kind={liveHall() ? "live" : "local"}>
              {liveHall() ? "Live Hall · All-or-Nothing" : "Local Preview · Atomic"}
            </Badge>
          }
        >
          <Facts
            of={goodsList().map((name, i) => [
              name,
              `${sol(hallQuote().pricesLamports[i] ?? 0n)} (residual ${String(hallQuote().strandResiduals[i] ?? 0n)})`,
            ])}
          />
        </Panel>
        <Show when={lens() === "verify"}>
          <Panel title="Total Unimodularity & KKT Optimality" side={<Badge kind="browser">Verify / Math</Badge>}>
            <div class="theorem-chips">
              <TheoremChip name="walrasian_certificate_sound" path="panzk/lean/PanZk/Bushel/UnimodularClearing.lean" />
              <TheoremChip name="orders_weak_duality_le" path="panzk/lean/PanZk/Bushel/UnimodularClearing.lean" />
              <TheoremChip name="interval_complete_set_tu" path="panzk/lean/PanZk/Bushel/UnimodularClearing.lean" />
            </div>
          </Panel>
        </Show>
        <Show when={lens() === "wire"}>
          <AgentIntentHook
            intent="solana2.combinatorial_hall.basket_order"
            schema={{
              type: "object",
              required: ["sell", "basket", "lots", "limitLevels", "sealed"],
              properties: {
                sell: { type: "boolean", const: sell() },
                basket: { type: "array", items: { type: "integer" } },
                lots: { type: "string", const: String(lotsVal()) },
                limitLevels: { type: "string", const: String(limitLevels()) },
                sealed: { type: "boolean", const: ggmSealed() },
              },
            }}
            cli={
              ggmSealed()
                ? `curl -sS -X POST "${p.chain.url()}/submit" -H "content-type: application/json" -d '{"kind":"submit_blind_order","lane_hex":"<lane>","order_wire_hex":"<hex>"}'`
                : `curl -sS -X POST "${p.chain.url()}/market" -H "content-type: application/json" -d '{"act":"basket","sell":${sell()},"basket":[${clampedRange()[0]},${clampedRange()[1]}],"limit":${String(limitLevels())},"lots":${String(lotsVal())}}'`
            }
            sdk={
              ggmSealed()
                ? `await session.act(l => l.sealedBasket(${sell()}, [${clampedRange()[0]}, ${clampedRange()[1]}], ${limitLevels()}n, ${lotsVal()}n));`
                : `await session.act(l => l.basket(${sell()}, [${clampedRange()[0]}, ${clampedRange()[1]}], ${limitLevels()}n, ${lotsVal()}n, false));`
            }
          />
        </Show>
      </div>
    </div>
  );
}
