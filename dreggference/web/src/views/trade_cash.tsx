// SPDX-License-Identifier: AGPL-3.0-or-later
// Actions for one resolved object. A changed identity always starts a new draft.
import { For, type JSX, Show, batch, createEffect, createMemo, createResource, createSignal, onCleanup } from "solid-js";
import type { Markets as NodeMarkets } from "../../wallet-ext/src/node";
import type { Chain } from "../chain";
import { TOKEN, base58, count, decimal, plainly, said, short, sol, some, token, units } from "../format";
import { FlowSettlement } from "./flow_settlement";
import { WayOut } from "./way_out";
import { flowLimit, flowLot, lotSize, split } from "../flow-order";
import { usableReserves } from "../objects";
import { recordQuoteMs } from "../lens";
import {
  type DarkLadderBin,
  EXP2_NEG_TABLE_Q62,
  buildClampedKnots,
  quoteDarkLadderLocal,
  quoteScoringDealerSpline,
  quoteWaterfallLoanLocal,
} from "../quoting";
import type { Session } from "../session";
import {
  AgentIntentHook,
  Badge,
  Bar,
  Choice,
  Facts,
  Field,
  Go,
  Panel,
  PrivacyShutter,
  TheoremChip,
  doing,
} from "../ui";
import { orderStop, unavailable as cannotCheck } from "../../wallet-ext/src/flow-window";
import { Cash, privateOrders } from "./cash";
import { Markets } from "./markets";

type Desk = { chain: Chain; session: Session };

// Mount on first use and keep a draft and any pending receipts on collapse.
function Tool(p: { title: string; children: JSX.Element }) {
  const [used, setUsed] = createSignal(false);
  return <details class="chapter" onToggle={e => { if (e.currentTarget.open) setUsed(true); }}>
    <summary>{p.title}</summary>
    <Show when={used()}><div class="stack">{p.children}</div></Show>
  </details>;
}

type ObjectActions = Desk & { kind: string; address: string; at?: string | undefined };

export function TradeCash(p: ObjectActions) {
  // A batch refresh should preserve a form. A new route or network must not reuse it.
  const identity = () => JSON.stringify([p.chain.url(), p.chain.network()?.vault, p.kind, p.address, p.at]);
  return <Show when={identity()} keyed>{_key =>
    <Actions chain={p.chain} session={p.session} kind={p.kind} address={p.address} at={p.at} />
  }</Show>;
}

function Actions(p: ObjectActions) {
  const { chain, session, kind, address, at } = p;
  if (kind === "proved") return <p class="notice">
    This wallet cannot submit an order to the one-time-key pool. <a href="#/docs/trading">Order requirements</a>
  </p>;
  if (kind === "pool") return <p class="empty" role="status">
    This pool takes no public orders. <Show when={privateOrders(chain) && chain.state()?.of}>{of => <a href={"#/markets/notes/" + base58(of().account)}>Open private swaps</a>}</Show>
    <Show when={chain.runs().markets}> To trade in public, go to the <a href="#/markets/clmm">concentrated pool</a>.</Show>
  </p>;
  if (kind === "notes" || kind === "balance") {
    const current = () => {
      const of = chain.state()?.of;
      return of && (kind === "balance" || address === of.account);
    };
    // Observe the producer only while the order form is open. No order
    // terms are sent. The wallet asks again before spending a note.
    const scope = () => {
      const net = chain.network(), s = chain.state(), w = net?.flow?.proofWindow;
      return kind === "notes" && current() && privateOrders(chain) && w && s
        ? [chain.url(), net.vault, s.batches, w.first, w.endExclusive, w.required].join("/") : undefined;
    };
    const [decision, { refetch }] = createResource(scope, async key => {
      const w = chain.network()!.flow!.proofWindow!, batches = chain.state()!.batches;
      try { return { key, stop: orderStop(w, await chain.node().next(), batches) }; }
      catch { return { key, stop: cannotCheck }; }
    });
    // The producer can advance even when the last certified head stalls.
    // Refresh without re-creating either editor or replaying an order.
    createEffect(() => {
      if (!scope() || decision.loading) return;
      const timer = setTimeout(() => void refetch(), 12_000);
      onCleanup(() => clearTimeout(timer));
    });
    const stop = () => {
      const key = scope();
      if (!key) return;
      const d = decision.latest;
      return !decision.loading && d?.key === key ? d.stop : "Checking the next private order batch…";
    };
    const reserves = createMemo(() => chain.link().is === "up" ? usableReserves(chain.state()?.pool) : undefined);
    return <>
      <Show when={kind === "balance"}><h1>Private notes</h1></Show>
      <Show when={current()} fallback={<p class="empty" role="status">
      {kind === "balance" ? "Private notes are unavailable on this network." : "This venue is unavailable."} <a href="#/markets">View markets</a>
    </p>}>
      <Show when={kind === "balance" || reserves()} fallback={<p class="empty" role="status">
        {chain.link().is === "up" ? "No active pool on this network" : "Pool offline"}. <a href="#/network/node">Check node</a>
      </p>}>
        <Cash chain={chain} session={session} kind={kind} at={at ?? ""} stop={stop()}
          check={decision.loading ? undefined : () => void refetch()} />
      </Show>
      <Show when={kind === "notes"}><nav class="actions">
        <a href="#/network/sealed">Private order window</a>
        <Show when={chain.runs().credentials}><a href="#/apps/credentials">Credential requirements</a></Show>
      </nav></Show>
      <Show when={kind === "notes" && privateOrders(chain) && reserves()}>{pool =>
        <Tool title="Split a private order across prices">
          <FlowCurveInstrument chain={chain} session={session} pool={pool()} stop={stop()} />
        </Tool>
      }</Show>
      </Show>
    </>;
  }
  return <Markets chain={chain} session={session} kind={kind} address={address} at={at ?? ""}
    tools={data => {
      switch (kind) {
        case "book": return <Tool title="Compare sell offers across books"><DarkLadderInstrument chain={chain} markets={data()} /></Tool>;
        case "new": return <Tool title="Model forecast and loan payouts"><BSplineDealerInstrument chain={chain} markets={data()} /></Tool>;
      }
    }} />;
}

// Set limits relative to the pool price. Only the network can say what clears.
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
  tick: number;
  unit: bigint;
};

function FlowCurveInstrument(p: Desk & { stop?: string | undefined; pool: { lamports: bigint; tokens: bigint } }) {
  const [amount, setAmount] = createSignal("1");
  const [sellTokens, setSellTokens] = createSignal(false);
  const [curveMode, setCurveMode] = createSignal<"single" | "ladder">("single");
  const [stepsPct, setStepsPct] = createSignal<readonly number[]>(FLOW_SINGLE_PRESET);

  const setModeKind = (nextMode: "single" | "ladder") => {
    setCurveMode(nextMode);
    if (nextMode === "single") {
      const idx = flowTranches()[0]?.tickIdx ?? 3;
      setStepsPct(FLOW_TICK_NUM.map((_, i) => (i <= idx ? 100 : 0)));
    } else if (flowTranches().length <= 1) {
      // Populate a multi-step ladder so the user can shape and submit K separate FlowCurveOrder tranches.
      setStepsPct(FLOW_LADDER_PRESET);
    }
  };

  const flow = () => p.chain.network()?.flow;
  const hasLiveFlow = () => Boolean(p.chain.state()?.of && flow());
  const buyLot = createMemo(() => {
    const market = flow();
    if (market && !sellTokens()) return flowLot(market, false, BigInt(p.chain.state()?.flowBuyLotFee ?? "0"), p.pool.lamports, p.pool.tokens)?.cost;
  });
  const flowPrices = createMemo(() => FLOW_TICK_NUM.map(num =>
    (Number(p.pool.tokens * num * 1000n) / Number(p.pool.lamports * FLOW_TICK_DEN)).toLocaleString("en-US", { maximumSignificantDigits: 5, useGrouping: false })
  ));
  const giveAtoms = createMemo(() => {
    const n = units(amount(), sellTokens() ? 6 : 9);
    return n !== undefined && n > 0n && n < (1n << 62n) ? n : 0n;
  });

  const amountError = () => {
    const market = flow();
    if (!giveAtoms()) return "Enter a positive amount to split.";
    if (sellTokens() && market) {
      const lot = lotSize(market);
      if (lot <= 0n) return "The network has no valid lot size.";
      if (giveAtoms() % lot !== 0n) return `Sell in whole lots of ${token(lot)}.`;
    }
  };

  // Decompose the drawn monotone step curve into exact non-zero `FlowCurveOrder` tranches (`Δpct_i * giveAtoms`).
  const flowTranches = createMemo<readonly FlowTranche[]>(() => {
    const s = stepsPct();
    const r = p.pool;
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
    const market = flow();
    if (!market || !raw.length || amountError() || r.lamports <= 0n || r.tokens <= 0n) return [];
    const unitSize = isSellTokens ? lotSize(market) : 1n;
    const amounts = split(totalGive / unitSize, raw.map(item => item.deltaPct));
    const out: FlowTranche[] = [];
    for (let i = 0; i < raw.length; i++) {
      const amountAtoms = amounts[i]! * unitSize;
      if (!amountAtoms) continue;
      const num = FLOW_TICK_NUM[raw[i]!.tickIdx]!;
      // Exact pool-anchored limit in integer atoms:
      // `!isSellTokens`: give SOL -> receive tUSD => `amount * (tokens / lamports) * (num / 18)`
      // `isSellTokens`: give tUSD -> receive SOL => `amount * (lamports / tokens) * (18 / num)`
      const numerator = isSellTokens ? r.lamports * FLOW_TICK_DEN : r.tokens * num;
      const denominator = isSellTokens ? r.tokens * num : r.lamports * FLOW_TICK_DEN;
      const rawLeast = (amountAtoms * numerator + denominator - 1n) / denominator;
      const limit = flowLimit(market, isSellTokens, amountAtoms, rawLeast, BigInt(p.chain.state()?.flowBuyLotFee ?? "0"));
      if (!limit) return [];
      out.push({ ...raw[i]!, amountAtoms, leastAtoms: rawLeast, tick: limit.tick, unit: limit.unit });
    }
    return out;
  });

  const total = () => flowTranches().reduce((n, t) => n + t.amountAtoms, 0n);
  const [receipts, setReceipts] = createSignal<string[]>([]);
  const [paused, setPaused] = createSignal(false);
  const [keeper, setKeeper] = createSignal(false);
  // Where Solana follows every leg of the notes, an order names what pays it, and each producer has that.
  const told = () => (p.chain.state()?.of?.exit as { legs?: boolean } | undefined)?.legs === true;
  const submitFlow = doing(async () => {
    const useKeeper = keeper();
    const network = p.chain.network(), tranches = flowTranches(), sell = sellTokens();
    if (!hasLiveFlow()) throw new Error("This network cannot take private orders.");
    if (p.stop) throw new Error(p.stop);
    if (!tranches.length || paused()) throw new Error(amountError() ?? "Review the order breakdown before submitting.");
    if (!p.session.me()) await p.session.start("new");
    const ledger = p.session.ledger(), asset = p.session.asset();
    setReceipts([]);
    for (const t of tranches) {
      try {
        if (network !== p.chain.network() || ledger !== p.session.ledger()) throw new Error("Wallet or network changed.");
        if (p.stop) throw new Error(p.stop);
        const entry = await p.session.actEntry(l => l.swap(sell, t.amountAtoms, t.leastAtoms, undefined, useKeeper));
        const terms = `Give ${sell ? token(t.amountAtoms) : sol(t.amountAtoms)}, minimum ${sell ? sol(t.leastAtoms) : token(t.leastAtoms)}`;
        setReceipts(prev => [...prev, `${terms} · ${entry.status === "unconfirmed" ? "Unconfirmed. " : ""}${plainly(entry.detail, asset)}`]);
        if (entry.status === "unconfirmed") {
          throw new Error("Check this order in Activity before retrying just its terms.");
        }
      } catch (e) {
        if (!receipts().length) throw e;
        setPaused(true);
        throw new Error(`Stopped after ${receipts().length} of ${tranches.length} orders. ${said(e)}`);
      }
    }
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
          title="Price limits"
          class="wide"
          note="Each step sets a target relative to the pool price. The order breakdown shows the network tick and price per lot."
        >
          <div class="form">
            <div class="pair">
              <Choice
                name="Direction"
                of={[
                  ["buy", "Give SOL"],
                  ["sell", `Give ${TOKEN}`],
                ]}
                value={sellTokens() ? "sell" : "buy"}
                set={v => setSellTokens(v === "sell")}
              />
              <Field
                name="Amount to split"
                unit={sellTokens() ? TOKEN : "SOL"}
                value={amount()}
                set={setAmount}
                numeric
              />
            </div>

            <Show when={buyLot()}>{cost => <p class="fine">One lot at the current price costs {sol(cost())}, including fees. Each split order needs a whole lot at its limit.</p>}</Show>
            <Choice
              name="How to split the order"
              of={[
                ["single", "One price"],
                ["ladder", "Multiple prices"],
              ]}
              value={curveMode()}
              set={setModeKind}
            />

            <div class="viz-box">
              <div class="lens-head">
                <strong>Limit price in {TOKEN} per SOL</strong>
                <small>Choose a price{curveMode() === "ladder" ? " and a cumulative percentage" : ""}.</small>
              </div>
              <svg class="viz-svg" viewBox="0 0 520 156" role="group" aria-label="Order limits by price">
                <line x1="38" y1="12" x2="38" y2="128" class="viz-axis" />
                <line x1="38" y1="128" x2="506" y2="128" class="viz-axis" />
                <line x1="38" y1="73" x2="506" y2="73" class="viz-grid" />
                <path d={flowPath().d} class="viz-curve-after" />
                <For each={flowPrices()}>
                  {(price, idx) => {
                    const x = () => 38 + (idx() / (FLOW_TICK_NUM.length - 1)) * 468;
                    const y = () => 12 + (1 - (stepsPct()[idx()] ?? 0) / 100) * flowPath().plotH;
                    return (
                      <g>
                        <rect
                          x={x() - 22}
                          y="12"
                          width="44"
                          height="116"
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
                          r="6"
                          tabindex="0"
                          role={curveMode() === "ladder" ? "slider" : "button"}
                          aria-label={`${price} ${TOKEN} per SOL`}
                          aria-valuenow={curveMode() === "ladder" ? stepsPct()[idx()] : undefined}
                          aria-pressed={curveMode() === "single" ? flowTranches()[0]?.tickIdx === idx() : undefined}
                          onKeyDown={e => {
                            const delta: Record<string, number> = { ArrowUp: 1, ArrowRight: 1, ArrowDown: -1, ArrowLeft: -1, Home: -100, End: 100 };
                            if (curveMode() === "single" ? e.key !== "Enter" && e.key !== " " : delta[e.key] === undefined) return;
                            e.preventDefault();
                            setTickStep(idx(), (stepsPct()[idx()] ?? 0) + (delta[e.key] ?? 0));
                          }}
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

          </div>
        </Panel>
        <div class="stack">
          <Panel title="Order breakdown" side={<small>{some(flowTranches().length, "order")}</small>}>
            <Show when={flowTranches().length} fallback={<p class="empty" role="status">
              {amountError() ?? "No executable split. Check the selected percentages, amount and price limits."}
            </p>}>
              <div class="scroll"><table class="stacks">
                <thead><tr><th>You give</th><th class="n">Minimum return</th><th class="n">Limit tick (SOL per lot)</th></tr></thead>
                <tbody><For each={flowTranches()}>{t => <tr>
                  <td data-name="You give">{sellTokens() ? token(t.amountAtoms) : sol(t.amountAtoms)}</td>
                  <td class="n" data-name="Minimum return">{sellTokens() ? sol(t.leastAtoms) : token(t.leastAtoms)}</td>
                  <td class="n" data-name="Limit tick">{t.tick} ({sol(t.unit)})</td>
                </tr>}</For></tbody>
              </table></div>
              <p class="note">Total to send <strong>{sellTokens() ? token(total()) : sol(total())}</strong></p>
            </Show>
            <Show when={hasLiveFlow()} fallback={<p class="notice">This node cannot take private orders. <a href="#/network/node">Choose another node</a></p>}>
              <FlowSettlement chain={p.chain} keeper={keeper()} set={setKeeper} />
              <WayOut session={p.session} into="trade" />
              <p class="fine">Each order goes separately and may fill independently.</p>
              <Show when={p.stop}><p class="fine" role="status">{p.stop}</p></Show>
              <Go of={submitFlow} name={flowTranches().length > 1 ? `Submit ${flowTranches().length} orders` : "Submit private order"}
                busy="Sending orders…" disabled={!!p.stop || !flowTranches().length || paused()} />
              <Show when={receipts().length}><ol aria-label="Order receipts" aria-live="polite">
                <For each={receipts()}>{receipt => <li>{receipt}</li>}</For>
              </ol></Show>
              <Show when={paused()}><button type="button" onClick={() => {
                setAmount(""); setPaused(false); submitFlow.clear();
              }}>Start a new order</button></Show>
            </Show>
          </Panel>
          <Tool title="Proof details">
            <Panel title="Private order proof">
              <div class="theorem-chips">
                <TheoremChip name="exits_pay_no_more_than_the_notes" path="panzk/lean/PanZk/Zkvm/ShieldedFrozenExit.lean" />
              </div>
              <Facts
                of={[
                  ["Pool5Spend NTT muls", "26 over R_q = Z_q[X]/(X^256 + 1) (rank 25, 122-bit 2-prime CRT)"],
                  ["FlowOrderCiphertext", `${FLOW_ORDER_WIRE_BYTES.toLocaleString("en-US")} B (FLOWORD1: 8 B magic + 64 B cm/venue + 84,800 B u + 3,328 B w)`],
                  ["(SLBC, SLRN) rows", "mulRows: 4,864 · andRows: 2,048 · shoutLookups: 1,024"],
                  ["Opening the sum", `takes a threshold of the network’s shares of the Flow key; ${FLOW_PARTIAL_SHARE_BYTES.toLocaleString("en-US")} B FlowBatchShare::d_share partial dec/validator`],
                ]}
              />
            </Panel>
          </Tool>
        </div>
      </div>

      <Tool title="Private order API">
        <PrivacyShutter
          yourTitle="Your order" wireTitle="What leaves your wallet" shared={told() ? "Shared with producers" : keeper() ? "Shared with the keeper" : undefined}
          yourFacts={[
            ["Escrow", "the shielded note you fund the order with"],
            ["Private step ticks", stepsPct().map((v, i) => `${flowPrices()[i]}:${v}%`).join(" · ")],
            ["Total", sellTokens() ? token(total()) : sol(total())],
          ]}
          wireFacts={[
            ["Settlement", told() ? (keeper() ? "Every producer reads each order’s side, size and limit" : "This network takes no order without its terms") : keeper() ? "The keeper reads each order’s side, size and limit" : "The wallet keeps the opening and proves the payout"],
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
        <Show when={flowTranches().length}><AgentIntentHook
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
                  limitTick: t.tick,
                  deltaPct: t.deltaPct,
                  amount: String(t.amountAtoms),
                  least: String(t.leastAtoms),
                })),
              },
            },
          }}
          cli={`curl -sS -X POST "${p.chain.url()}/swap${keeper() && (p.chain.state()?.of?.exit as { legs?: boolean } | undefined)?.legs !== true ? "/keeper" : ""}" -H "content-type: application/json" --data-binary @flow-order.json`}
          sdk={`const ledger = session.ledger();\nfor (const [amount, least] of [${flowTranches().map(t => `[${t.amountAtoms}n, ${t.leastAtoms}n]`).join(", ")}]) {\n  if (ledger !== session.ledger()) throw new Error("Wallet changed.");\n  const entry = await session.actEntry(l => l.swap(${sellTokens()}, amount, least, undefined, ${keeper()}));\n  console.log(entry.detail);\n  if (entry.status === "unconfirmed") break;\n}`}
        /></Show>
      </Tool>
    </>
  );
}

// Use only whole test dollars from actual asks. This cross-book comparison
// omits fees and is not one executable order.
type MarketTool = { chain: Chain; markets: NodeMarkets };
function DarkLadderInstrument(p: MarketTool) {
  const [cursorBefore, setCursorBefore] = createSignal(0);
  const [deltaLots, setDeltaLots] = createSignal(1);
  const [tappedOut, setTappedOut] = createSignal<ReadonlySet<string>>(new Set());
  const bins = createMemo(() => {
    const inputs: DarkLadderBin[] = [];
    let total = 0;
    p.markets.books.forEach((book, owner) => {
      for (const s of book.slots) {
        if (!s.maker || !s.ask) continue;
        const lots = Number(BigInt(s.qty) / 1_000_000n);
        if (lots <= 0) continue;
        total += lots;
        inputs.push({ owner, binIndex: inputs.length, ownerLabel: short(base58(book.address)), lots, priceLamports: BigInt(s.price) });
      }
    });
    return Number.isSafeInteger(total) ? inputs : [];
  });
  const owners = createMemo(() => [...new Set(bins().map(b => p.markets.books[b.owner]!.address))]);
  const excluded = () => new Set(bins().filter(b => tappedOut().has(p.markets.books[b.owner]!.address)).map(b => b.owner));
  const quote = createMemo(() => {
    const q = quoteDarkLadderLocal(bins(), cursorBefore(), deltaLots(), excluded());
    recordQuoteMs(q.quoteMs);
    return q;
  });

  const toggleOwnerTapOut = (owner: string) => {
    const old = tappedOut(), next = new Set(old), q = quote();
    if (old.has(owner)) next.delete(owner);
    else next.add(owner);
    // Match the quoter's price and bin order, including books that may rejoin.
    const ordered = [...bins()].sort((a, b) => Number(a.priceLamports - b.priceLamports) || a.binIndex - b.binIndex);
    const remap = (cursor: number) => {
      let before = 0, after = 0;
      for (const b of ordered) {
        if (before >= cursor) break;
        const book = p.markets.books[b.owner]!.address;
        const filled = old.has(book) ? 0 : Math.min(b.lots, cursor - before);
        // A restored bin is filled only if the surviving prefix passed its position.
        if (!next.has(book)) after += old.has(book) ? b.lots : filled;
        before += filled;
      }
      return after;
    };
    const opening = remap(q.cursorBefore), closing = remap(q.cursorAfter);
    batch(() => {
      setTappedOut(next);
      setCursorBefore(opening);
      setDeltaLots(closing - opening);
    });
  };

  const delta = () => quote().cursorAfter - quote().cursorBefore;
  const offered = createMemo(() => {
    let end = 0;
    return quote().binsAfterTapOut.map(b => { end += b.lots; return { ...b, end }; });
  });
  const max = createMemo(() => Math.max(1, ...offered().map(b => b.lots)));

  return <Show when={bins().length} fallback={<p class="empty">No sell offers to compare in whole {TOKEN}.</p>}>
    <div class="columns">
      <Panel title="Sell offers" class="wide" side={<Badge kind="local">Calculator</Badge>}
        note={<>Compare whole {TOKEN} at current asking prices, before fees. Choose an offer to include it and all cheaper offers. Each book takes orders separately.</>}>
        <div class="form">
          <div class="scroll">
            <table class="stacks">
              <thead><tr><th>Book</th><th class="n">Per {TOKEN}</th><th class="n">For sale</th><th>Cumulative</th></tr></thead>
              <tbody><For each={offered()} fallback={<tr><td colspan="4">Include a book to see offers.</td></tr>}>
                {b => <tr>
                  <td data-name="Book" class="mono"><a href={"#/markets/book/" + base58(p.markets.books[b.owner]!.address)}>{b.ownerLabel}</a></td>
                  <td class="n" data-name="Each">{sol(b.priceLamports)}</td>
                  <td class="n" data-name="For sale">{count(b.lots)} {TOKEN}<Bar of={b.lots / max()} tone="bad" /></td>
                  <td data-name="Cumulative"><button type="button" aria-pressed={quote().cursorAfter === b.end}
                    onClick={() => setDeltaLots(b.end - quote().cursorBefore)}>{count(b.end)} {TOKEN}</button></td>
                </tr>}
              </For></tbody>
            </table>
          </div>
          <div class="pair">
            <label class="field">
              <span>Already taken ({count(quote().cursorBefore)} {TOKEN})</span>
              <input type="range" min="0" max={quote().totalLots} value={quote().cursorBefore}
                onInput={e => setCursorBefore(Number(e.currentTarget.value))} />
            </label>
            <label class="field">
              <span>Change ({delta() > 0 ? "+" : ""}{count(delta())} {TOKEN})</span>
              <input type="range" min={-quote().cursorBefore} max={quote().totalLots - quote().cursorBefore}
                value={delta()} onInput={e => setDeltaLots(Number(e.currentTarget.value))} />
            </label>
          </div>
          <Facts of={[
            ["Total taken", `${count(quote().cursorAfter)} of ${count(quote().totalLots)} ${TOKEN}`],
            ["Change in cost", sol(quote().tradePaymentLamports)],
            ["Remaining", `${count(quote().vaultBaseLots)} ${TOKEN}`],
            ["Next price", quote().vaultBaseLots ? sol(quote().boundaryPriceLamports) : "No more offers"],
          ]} />
        </div>
      </Panel>
      <div class="stack">
        <Panel title="Included books" note="Exclude a book to recalculate the cost and proceeds for the others.">
          <div class="actions">
            <For each={owners()}>{owner =>
              <button type="button" aria-pressed={!tappedOut().has(owner)}
                title={base58(owner)} onClick={() => toggleOwnerTapOut(owner)}>{tappedOut().has(owner) ? "Include" : "Exclude"} {short(base58(owner))}</button>
            }</For>
          </div>
          <div class="scroll more">
            <table class="stacks">
              <thead><tr><th>Book</th><th class="n">Remaining</th><th class="n">Proceeds</th></tr></thead>
              <tbody><For each={quote().ownerPayouts}>{o => <tr>
                <td class="mono" data-name="Book">{o.ownerLabel}</td>
                <td class="n" data-name="Remaining">{count(o.baseLots)} {TOKEN}</td>
                <td class="n" data-name="Proceeds">{sol(o.quoteLamports)}</td>
              </tr>}</For></tbody>
            </table>
          </div>
        </Panel>
        <Tool title="Check the calculation">
          <Facts of={[
            ["Optimal prefix", quote().prefixOptimalHolds ? "Verified" : "Failed"],
            ["Discount at the boundary", sol(quote().dualDiscountLamports)],
            ["Total proceeds", sol(quote().vaultQuoteLamports)],
          ]} />
            <Panel title="Order book proofs">
              <div class="theorem-chips">
                <TheoremChip name="DarkLadder.prefix_optimal" path="docs/notes/DarkLadder.lean" />
                <TheoremChip name="DarkLadder.tap_conserves" path="docs/notes/DarkLadder.lean" />
                <TheoremChip name="DarkLadder.tap_out" path="docs/notes/DarkLadder.lean" />
                <TheoremChip name="DarkLadder.telescope" path="docs/notes/DarkLadder.lean" />
                <TheoremChip name="DarkLadder.adjacent_exits" path="docs/notes/DarkLadder.lean" />
              </div>
            </Panel>
          </Tool>
        </div>
      </div>

      <Tool title="Order book API">
        <AgentIntentHook
          intent="solana2.markets.order_or_ladder_quote"
          schema={{
            type: "object",
            required: ["cursorBefore", "deltaLots", "excludedBooks"],
            properties: {
              cursorBefore: { type: "integer", const: quote().cursorBefore },
              deltaLots: { type: "integer", const: delta() },
              excludedBooks: { type: "array", const: [...tappedOut()] },
            },
          }}
          cli={`curl -sS "${p.chain.url()}/markets"`}
          sdk={`// Whole-token asks, by book index, without fees.\nconst q = quoteDarkLadderLocal(bins, ${quote().cursorBefore}, ${delta()}, new Set([${[...excluded()].join(", ")}]));`}
        />
      </Tool>
    </Show>;
}

// A hypothetical payout curve around the pool price, starting at zero inventory.
// Freeze the reference price while editing so that a refresh never moves a knot.
function BSplineDealerInstrument(p: MarketTool) {
  const sqrt = BigInt(p.markets.clmm.sqrtPrice);
  if (!sqrt) return <p class="empty">The pool has no price for a payout comparison.</p>;
  const spot = (1_000_000_000n << 128n) / (sqrt * sqrt);
  if (spot < 20n) return <p class="empty">The pool price is too small for a payout comparison.</p>;
  const DOMAIN_MIN = spot / 2n;
  const DOMAIN_MAX = spot + spot / 2n;
  const SET_UNIT = 1_000_000_000n;
  const [depth, setDepth] = createSignal(25);
  const liquidity = () => BigInt(depth()) * SET_UNIT;
  const price = (n: bigint) => decimal(n, 6).replaceAll(",", "");
  const [degree, setDegree] = createSignal<number>(2);
  const [interiorKnots, setInteriorKnots] = createSignal<readonly bigint[]>([spot * 3n / 4n, spot, spot * 5n / 4n]);
  const [selectedLeg, setSelectedLeg] = createSignal<number>(2);
  const [buyShares, setBuyShares] = createSignal<number>(5);
  const [washMode, setWashMode] = createSignal<boolean>(false);
  const [loanDebtUsd, setLoanDebtUsd] = createSignal(price(spot));
  const [draggingKnot, setDraggingKnot] = createSignal<number | null>(null);

  const knots = createMemo(() => buildClampedKnots(DOMAIN_MIN, DOMAIN_MAX, interiorKnots(), degree()));
  const legsCount = createMemo(() => knots().length - degree() - 1);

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
      bAtoms: liquidity(),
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
    setInteriorKnots(prev => {
      const lo = (prev[idx - 1] ?? DOMAIN_MIN) + 1n;
      const hi = (prev[idx + 1] ?? DOMAIN_MAX) - 1n;
      return prev.map((v, i) => i !== idx ? v : val < lo ? lo : val > hi ? hi : val);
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

  const loanPreview = createMemo(() => {
    const debtUnits = units(loanDebtUsd(), 6);
    if (!debtUnits) return [];
    return [DOMAIN_MIN, ...interiorKnots(), DOMAIN_MAX].map(at =>
      ({ spot: at, ...quoteWaterfallLoanLocal(SET_UNIT, debtUnits, at) }));
  });
  const tickLabel = (n: bigint) => (Number(n) / 1e6).toLocaleString("en-US", { maximumSignificantDigits: 4 });

  return (
    <>
      <div class="columns">
        <Panel title="Forecast payout" class="wide" side={<Badge kind="local">Local scenario</Badge>}
          note={<>Start from the pool price of {token(spot)} per SOL when you opened this calculator. Model a 1 SOL set with no existing orders. No order is sent.</>}>
          <div class="form">
            <div class="lens-head">
              <div class="choice" role="group" aria-label="B-Spline degree">
                <For each={[0, 1, 2, 3]}>
                  {d => (
                    <button type="button" aria-pressed={degree() === d} onClick={() => setDegree(d)}>
                      {["Step", "Linear", "Quadratic", "Cubic"][d]}
                    </button>
                  )}
                </For>
              </div>
              <Choice name="What to model" of={[["leg", "Single leg"], ["set", "Complete set"]]}
                value={washMode() ? "set" : "leg"} set={v => setWashMode(v === "set")} />
            </div>

            <div class="viz-box">
              <div class="lens-head">
                <strong>Implied density (blue) and payout (green)</strong>
                <small class="mono">
                  Move a knot to change its price in {TOKEN} per SOL.
                </small>
              </div>
              <svg
                ref={svgRef}
                class="viz-svg"
                viewBox="0 0 540 162"
                role="group"
                aria-label="Non-uniform B-spline probability density and payoff curves"
                onPointerMove={onPointerMoveSvg}
                onPointerUp={() => setDraggingKnot(null)}
                onPointerCancel={() => setDraggingKnot(null)}
                onPointerLeave={() => setDraggingKnot(null)}
              >
                <line x1="36" y1="12" x2="36" y2="140" class="viz-axis" />
                <line x1="36" y1="140" x2="526" y2="140" class="viz-axis" />
                <path d={chartPaths().area} class="viz-area-after" />
                <path d={chartPaths().before} class="viz-curve-before" />
                <path d={chartPaths().after} class="viz-curve-after" />
                <path d={chartPaths().payoff} class="viz-payoff" />
                <For each={[0, 1, 2]}>
                  {(_, idx) => {
                    const kVal = () => interiorKnots()[idx()]!;
                    const x = () => 36 + (Number(kVal() - DOMAIN_MIN) / Number(DOMAIN_MAX - DOMAIN_MIN)) * 490;
                    return (
                      <g>
                        <line x1={x()} y1="12" x2={x()} y2="140" class="viz-grid" />
                        <circle
                          cx={x()}
                          cy="140"
                          r="6"
                          class="viz-knot"
                          role="slider"
                          aria-label={`Knot ${idx() + 1}`}
                          tabindex="0"
                          aria-valuenow={Number(kVal()) / 1e6}
                          aria-valuetext={token(kVal())}
                          aria-valuemin={Number((interiorKnots()[idx() - 1] ?? DOMAIN_MIN) + 1n) / 1e6}
                          aria-valuemax={Number((interiorKnots()[idx() + 1] ?? DOMAIN_MAX) - 1n) / 1e6}
                          onKeyDown={e => {
                            const step = (spot + 99n) / 100n;
                            const move: Record<string, bigint> = { ArrowUp: step, ArrowRight: step, ArrowDown: -step, ArrowLeft: -step, Home: -spot, End: spot };
                            if (move[e.key] === undefined) return;
                            e.preventDefault();
                            updateKnotAt(idx(), kVal() + move[e.key]!);
                          }}
                          onPointerDown={e => {
                            (e.currentTarget as SVGCircleElement).setPointerCapture?.(e.pointerId);
                            setDraggingKnot(idx());
                          }}
                        >
                          <title>Knot {idx() + 1} at {token(kVal())}</title>
                        </circle>
                      </g>
                    );
                  }}
                </For>
                <text x="36" y="155" text-anchor="middle" class="viz-label">
                  {tickLabel(DOMAIN_MIN)}
                </text>
                <text x="526" y="155" text-anchor="middle" class="viz-label">
                  {tickLabel(DOMAIN_MAX)}
                </text>
              </svg>
              <small>Knots at {interiorKnots().map(token).join(", ")}</small>
            </div>

            <div class="pair">
              <label class="field">
                <span>
                  Selected leg ({Math.min(legsCount(), selectedLeg() + 1)} of {legsCount()})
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
                <span>Size ({some(buyShares(), "set")})</span>
                <input
                  type="range"
                  min="1"
                  max="25"
                  value={buyShares()}
                  onInput={e => setBuyShares(Number(e.currentTarget.value))}
                />
              </label>
            </div>

            <label class="field">
              <span>Model liquidity ({depth()} SOL)</span>
              <input type="range" min="1" max="100" value={depth()} onInput={e => setDepth(Number(e.currentTarget.value))} />
            </label>
            <Facts of={[
              ["Cost before fees", sol(splineQuote().principalCostAtoms)],
              ["Model fee", sol(splineQuote().fee.feeAtoms)],
              ["Maximum payout", sol(splineQuote().maxExpiryPayoutAtoms)],
            ]} />
          </div>
        </Panel>

        <div class="stack">
          <Panel title="Loan payout" side={<Badge kind="local">Local scenario</Badge>}
            note="Compare how the lender and borrower would split 1 SOL at the prices on the chart.">
            <Field name="Amount owed to the lender" unit={TOKEN} value={loanDebtUsd()} set={setLoanDebtUsd} numeric />
            <div class="scroll more">
              <table class="stacks">
                <thead>
                  <tr>
                    <th>Final price</th>
                    <th class="n">Lender</th>
                    <th class="n">Borrower</th>
                  </tr>
                </thead>
                <tbody>
                  <For each={loanPreview()} fallback={<tr><td colspan="3">Enter a positive debt amount.</td></tr>}>
                    {row => (
                      <tr>
                        <td data-name="Final price">
                          {token(row.spot)}
                        </td>
                        <td class="n" data-name="Lender">{sol(row.lenderAtoms)}</td>
                        <td class="n" data-name="Borrower">{sol(row.borrowerAtoms)}</td>
                      </tr>
                    )}
                  </For>
                </tbody>
              </table>
            </div>
          </Panel>

          <Tool title="Check the model">
            <Panel title="Payout curve proofs">
              <div class="theorem-chips">
                <TheoremChip name="hoard_is_claims" path="panzk/lean/PanZk/Zkvm/PartitionMarket.lean" />
                <TheoremChip name="payout_is_of_state" path="panzk/lean/PanZk/Zkvm/PartitionMarket.lean" />
                <TheoremChip name="hull_bounded_loss" path="panzk/lean/PanZk/Zkvm/ScoringDealer.lean" />
                <TheoremChip name="hull_no_dutch_book" path="panzk/lean/PanZk/Zkvm/ScoringDealer.lean" />
                <TheoremChip name="every_note_has_an_exit" path="panzk/lean/PanZk/Zkvm/PartitionMarket.lean" />
              </div>
              <Facts
                of={[
                  ["Hull certificate", splineQuote().certAfter.valid ? "Verified" : "Failed"],
                  ["Rank", `${splineQuote().certAfter.caratheodoryRank} of ${splineQuote().certAfter.maxAllowedRank}`],
                  ["63-entry isqrt table", `table[0] = ${String(EXP2_NEG_TABLE_Q62[0])} (2^61), table[1] = ${String(EXP2_NEG_TABLE_Q62[1])}`],
                  ["Dealer potential Ŵ(inv)", `${sol(splineQuote().potentialBeforeAtoms)} → ${sol(splineQuote().potentialAfterAtoms)} (sets minted: ${sol(splineQuote().completeSetsMintedAtoms)})`],
                  ["Hull weights ∑ λ_r", `${String(splineQuote().certAfter.weightsSumQ62)} === 2^62 (${splineQuote().certAfter.dutchBookFree ? "Dutch-book free ✓" : "bad"})`],
                  ["Price minus mixture", `${String(splineQuote().certAfter.kktDualGapQ62)} of 2^62, allowed ${String(splineQuote().certAfter.toleranceQ62)}`],
                  ["Loss from here, at most", `${sol(splineQuote().boundedLossAtoms)}`],
                  ["Founding subsidy -Ŵ(0)", `${sol(splineQuote().foundingSubsidyAtoms)} over ${splineQuote().stateCount} states (${splineQuote().settlement})`],
                ]}
              />
            </Panel>
          </Tool>
        </div>
      </div>

      <Tool title="Forecast model code">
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
          cli={`curl -sS "${p.chain.url()}/markets"`}
          sdk={`const knots = [${knots().map(x => x + "n").join(", ")}];\nconst q = quoteScoringDealerSpline({ knots, degree: ${degree()}, bAtoms: ${liquidity()}n, deltaLegsAtoms: [${deltaVector().map(x => x + "n").join(", ")}], setUnitAtoms: ${SET_UNIT}n });`}
        />
      </Tool>
    </>
  );
}
