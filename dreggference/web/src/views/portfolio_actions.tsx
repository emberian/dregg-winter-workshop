// SPDX-License-Identifier: AGPL-3.0-or-later
import { For, Show, createEffect, createMemo, createResource, createSignal, onCleanup } from "solid-js";
import { unconfirmed } from "../../wallet-ext/src/node";
import { address32, hex } from "../../wallet-ext/src/wire";
import { isKey, LIMIT, type PortfolioPlan } from "../../wallet-ext/src/portfolio";
import { cutoff, portfolioFee, termsOf, type PortfolioIntent, type PortfolioSnapshot, type Position } from "../../wallet-ext/src/portfolio-order";
import type { PortfolioReview } from "../../wallet-ext/src/portfolio-payment";
import { base58, count, said, short, sol } from "../format";
import { marketReady } from "../lib/settlement";
import { Copy, Facts, Field, Go, Outcome, Panel, doing, good } from "../ui";
import type { Desk } from "./market_instruments";

type Here = { desk: Desk; owner: string | undefined };
const snapshot = (d: Desk): PortfolioSnapshot => d.all;
const account = (d: Desk) => good(d.session.view()?.account);

export function portfolioOwner(d: Desk) {
  const at = () => {
    const me = d.session.me()?.address, net = d.chain.network();
    if (me && net && !d.session.elsewhere()) return JSON.stringify([me, net.vault, net.instance]);
  };
  const [key] = createResource(at, async id => {
    try { return { id, here: await d.session.accountKey() }; } catch { return undefined; }
  });
  return () => key.latest?.id === at() ? key.latest?.here : undefined;
}

function missing(p: Here) {
  const d = p.desk, m = snapshot(d);
  if (d.refreshing || d.chain.link().is !== "up" || m.slot !== d.chain.state()?.slot)
    return "Waiting for a current market snapshot.";
  if (!isKey(m.marginShape) || !Array.isArray(m.marginPositions))
    return "This node has no margin proof key or capacity for public portfolios.";
  if (!d.chain.network()?.oneTime) return "This network has no one-time account support.";
  if (!p.owner || !account(d)?.mine || account(d)?.plain || d.session.elsewhere())
    return "Open your public Solana² account on this network to continue.";
}

function Review(p: Here & { intent: PortfolioIntent | undefined; reason: string | undefined }) {
  const [seen, set] = createSignal<{ id: string; review: PortfolioReview }>();
  const [hold, pause] = createSignal(false);
  let live = true;
  onCleanup(() => { live = false; });
  const id = createMemo(() => {
    const d = p.desk, a = account(d), n = d.chain.network();
    return JSON.stringify([p.owner, d.chain.url(), n?.vault, n?.instance, a?.nonce, a?.under,
      a?.lamports, snapshot(d).marginShape, p.intent]);
  });
  createEffect(() => { id(); set(undefined); });
  const current = () => {
    const s = seen();
    if (!p.reason && s && s.id === id() && BigInt(p.desk.all.slot) < BigInt(s.review.expected.until)) return s.review;
  };
  const check = doing(async () => {
    const at = id(), act = p.intent;
    set(undefined);
    if (!act || p.reason || hold()) return;
    submit.clear();
    const intent = act.kind === "fund" ? { ...act, salt: hex(crypto.getRandomValues(new Uint8Array(32))) } : act;
    const review = await p.desk.session.ledger().previewPortfolio(intent);
    if (!live || p.reason || at !== id() || review.expected.holder !== p.owner ||
        review.expected.shapeHex !== snapshot(p.desk).marginShape)
      throw new Error("The account, terms or proof key changed. Check again.");
    set({ id: at, review });
  });
  const submit = doing(async () => {
    const request = current();
    if (!request || hold()) return;
    set(undefined);
    try {
      const entry = await p.desk.session.actEntry(l => l.submitPortfolio(request));
      pause(true);
      return entry.seq ? "Signed batch " + entry.seq + ". Check Activity for settlement." : entry.detail;
    } catch (e) {
      // An unanswered POST can still be included until expiry.
      if (unconfirmed(e)) pause(true);
      throw e;
    } finally { p.desk.refresh(); }
  });
  const fund = () => p.intent?.kind === "fund";
  return <>
    <Show when={!hold() && submit.state().is !== "busy"}>
      <Show when={!p.reason} fallback={<p role="status" class="notice">{p.reason}</p>}>
        <Go of={check} quiet name={fund() ? "Check funding" : "Check payment"} busy="Checking proof capacity and account…" disabled={!p.intent} />
        <Show when={current()}>{r => {
          const q = () => r().expected;
          return <div class="margin-market">
            <h3>Review on {p.desk.chain.network()?.name}</h3>
            <Facts of={[
              ["Escrow", <Copy text={base58(q().home)} what="escrow" />],
              ["Claimant", <Copy text={base58(q().claimant)} what="claimant" />],
              ["Refund account", <Copy text={base58(q().payer)} what="refund account" />],
              ["Fee", sol(q().fee)],
              [fund() ? "Total debit" : "You receive", sol(BigInt(q().lamports) * (fund() ? -1n : 1n))],
              ["Valid through slot", q().until],
            ]} />
            <p class="fine">The node accepted this request for proof. Signing can still fail if the account or proof capacity changes.</p>
            <Go of={submit} name={fund() ? "Approve and lock " + sol(q().posted) : "Approve receipt of " + sol(q().lamports)} />
          </div>;
        }}</Show>
      </Show>
    </Show>
    <Show when={submit.state().is === "busy"}><p role="status">Waiting for your wallet and the node…</p></Show>
    <Outcome of={submit} />
    <Show when={hold()}><p class="fine">Check <a href="#/you">Activity</a> before starting another payment.</p></Show>
  </>;
}

function claimant(input: string) {
  const s = input.trim();
  try {
    const key = s.length <= 44 ? address32(s) : s;
    return isKey(key) ? key : undefined;
  } catch { return undefined; }
}

export function Funding(p: Here & { plan: PortfolioPlan; prompt: boolean }) {
  const [to, edit] = createSignal("");
  const target = () => claimant(to());
  const debit = () => p.plan.posted + portfolioFee;
  const reason = () => {
    const d = p.desk;
    if (p.prompt) return "Prompt cover is for comparison only. Public positions settle after both outcomes.";
    if (!p.plan.markets.every(m => m.issuer)) return "Planning only. Funding requires two public issuers.";
    if (!p.plan.posted) return "There is no shortfall to fund.";
    if (debit() >= LIMIT) return "The reserve and fee exceed the ledger limit.";
    for (const m of p.plan.markets) {
      try {
        if (BigInt(d.all.slot) + 1n >= cutoff(m.issuer!)) return "Funding is closed for " + m.name + ".";
      } catch (e) { return said(e); }
    }
    const why = missing(p);
    if (why) return why;
    if (!p.plan.markets.every(m => marketReady(d.chain, d.all, "claims", m.address, m.issuer)))
      return "Both issuer accounts need current L1 proof support.";
    if (BigInt(account(d)!.lamports) < debit()) return "Insufficient balance. You need " + sol(debit()) + " including the fee.";
  };
  const intent = createMemo<PortfolioIntent | undefined>(() => {
    const key = target();
    if (!key || key === p.owner || p.plan.markets.some(m => m.address === key)) return;
    return { kind: "fund", markets: p.plan.markets.map(m => m.address), coef: p.plan.coef.map(row => row.map(String)),
      claimant: key, terms: termsOf(p.plan), salt: "" };
  });
  return <>
    <h3>Fund a public position</h3>
    <Show when={!reason()}>
      <p>Lock {sol(p.plan.posted)} until both markets resolve or fail. The fee is {count(portfolioFee)} lamports. Each party can collect their own share.</p>
      <Field name="Claimant’s Solana² account" value={to()} set={edit}
        help="Use the public ledger account of the person you’ll pay. Your wallet receives the refund." />
      <Show when={to() && !intent()}><p role="alert">Enter a valid, distinct Solana² account.</p></Show>
    </Show>
    <Review desk={p.desk} owner={p.owner} reason={reason()} intent={intent()} />
  </>;
}

const amount = (v: unknown): v is string => typeof v === "string" && /^\d{1,19}$/.test(v) && BigInt(v) < LIMIT;
function readable(v: Position) {
  return isKey(v.address) && isKey(v.payer) && isKey(v.claimant) && amount(v.lockedLamports) &&
    Array.isArray(v.markets) && v.markets.length === 2 && v.markets.every(isKey);
}

function PositionRow(p: Here & { position: Position }) {
  const pos = () => p.position;
  const side = () => p.owner === pos().claimant ? "claim" : "refund";
  const payout = () => side() === "claim" ? pos().liabilityOwed : pos().excessCollateralRefund;
  const reason = () => {
    const d = p.desk, v = pos();
    const why = missing(p);
    if (why) return why;
    if (!marketReady(d.chain, d.all, "polytopeMargin", v.address, v) || !v.markets.every(key =>
        marketReady(d.chain, d.all, "claims", key, d.all.bearerPartitions?.find(x => x.address === key))))
      return "The escrow and both issuer accounts need current L1 proof support.";
    if (v.settled || v.paidAlone === side()) return "Your share has been released. Check Activity for settlement.";
    if (!amount(payout())) return "Waiting for both outcomes or their deadlines.";
    if (payout() === "0") return "This outcome pays you zero. No payment is needed.";
  };
  return <div class="margin-market">
    <h3>{side() === "claim" ? "Claim" : "Refund"} · {short(base58(pos().address))}</h3>
    <Facts of={[
      ["Escrow", <Copy text={base58(pos().address)} what="escrow" />],
      ["Still locked", sol(pos().lockedLamports)],
      ["Your share", amount(payout()) ? sol(payout()!) : "Pending"],
      ...pos().markets.map((key, i): [string, string] =>
        ["Market " + (i ? "B" : "A"), p.desk.all.bearerPartitions?.find(v => v.address === key)?.name ?? short(base58(key))]),
    ]} />
    <Review desk={p.desk} owner={p.owner} intent={{ kind: "release", escrow: pos().address, only: side() }} reason={reason()} />
  </div>;
}

export function Positions(p: Here) {
  // Key rows by escrow so a refresh never moves a review to another position.
  const rows = createMemo(() => {
    const all = snapshot(p.desk).marginPositions;
    if (!Array.isArray(all) || !p.owner) return [];
    return all.filter(v => v && readable(v) && (v.claimant === p.owner || v.payer === p.owner));
  });
  return <Show when={rows().length}>
    <Panel class="market-desk margin-desk" title="Your public positions">
      <p class="fine">After both markets finish, the claimant and the payer can collect separately without a fee. Balances shown here come from the node.</p>
      <For each={[...new Set(rows().map(v => v.address))]}>{key =>
        <PositionRow desk={p.desk} owner={p.owner} position={rows().find(v => v.address === key)!} />
      }</For>
    </Panel>
  </Show>;
}
