// SPDX-License-Identifier: AGPL-3.0-or-later
import { For, Show, createEffect, createMemo, createResource, createSignal, onCleanup } from "solid-js";
import { unconfirmed } from "../../wallet-ext/src/node";
import { address32, hex } from "../../wallet-ext/src/wire";
import { isKey, isPortfolioMarket, LIMIT, type PortfolioPlan } from "../../wallet-ext/src/portfolio";
import { cutoff, portfolioFee, termsOf, type PortfolioIntent, type PortfolioSnapshot, type Position } from "../../wallet-ext/src/portfolio-order";
import type { Share } from "../../wallet-ext/src/portfolio-proof";
import type { PortfolioReview } from "../../wallet-ext/src/portfolio-payment";
import { base58, count, said, short, sol } from "../format";
import { marketReady } from "../lib/settlement";
import { PLACE } from "../chain";
import { Copy, CopyButton, Facts, Field, Go, Outcome, Panel, doing, good } from "../ui";
import type { Desk } from "./market_instruments";

type Here = { desk: Desk; owner: string | undefined };
const snapshot = (d: Desk): PortfolioSnapshot & { marginUnavailable?: string | null } => d.all;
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
    return typeof m.marginUnavailable === "string" && m.marginUnavailable
      ? "Public portfolio payments are unavailable. " + m.marginUnavailable
      : "This node has no margin proof key or capacity for public portfolios.";
  if (!d.chain.network()?.oneTime) return "This network has no one-time account support.";
  if (!p.owner || !account(d)?.mine || account(d)?.plain || d.session.elsewhere())
    return "Open your public Solana² account on this network to continue.";
}

function Review(p: Here & { intent: PortfolioIntent | undefined; reason: string | undefined }) {
  const [seen, set] = createSignal<{ id: string; review: PortfolioReview }>();
  const [hold, pause] = createSignal<string>();
  let live = true;
  onCleanup(() => { live = false; });
  const id = createMemo(() => {
    const d = p.desk, a = account(d), n = d.chain.network();
    const intent = p.intent, m = snapshot(d);
    const position = intent?.kind === "release" && Array.isArray(m.marginPositions)
      ? m.marginPositions.find(v => v?.address === intent.escrow) : undefined;
    return JSON.stringify([p.owner, d.chain.url(), n?.vault, n?.instance, a?.nonce, a?.under,
      a?.lamports, m.marginShape, intent, position]);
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
      pause(request.expected.home);
      return entry.seq ? "Signed batch " + entry.seq + ". Check Activity for settlement." : entry.detail;
    } catch (e) {
      // An unanswered POST can still be included until expiry.
      if (unconfirmed(e)) pause(request.expected.home);
      throw e;
    } finally { p.desk.refresh(); }
  });
  // Only the funding form has an empty intent while the claimant is unconfirmed.
  const fund = () => p.intent?.kind !== "release";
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
            <p class="fine">A restored wallet may need to change its signing key first. A key change moves no funds. Review again after each change.</p>
            <Go of={submit} name={fund() ? "Approve and lock " + sol(q().posted) : "Approve receipt of " + sol(q().lamports)} />
          </div>;
        }}</Show>
      </Show>
    </Show>
    <Show when={submit.state().is === "busy"}><p role="status">Waiting for your wallet and the node…</p></Show>
    <Outcome of={submit} />
    <Show when={hold()}>{home => <>
      <p class="fine">Check <a href="#/you">Activity</a> before starting another payment.</p>
      <Show when={fund()}><a href={positionLink(home())}>Check this position</a></Show>
    </>}</Show>
  </>;
}

export function publicAddress(input: string) {
  const s = input.trim();
  try {
    const key = s.length <= 44 ? address32(s) : s;
    return isKey(key) ? key : undefined;
  } catch { return undefined; }
}

export function Funding(p: Here & {
  plan: PortfolioPlan; prompt: boolean; proposal?: { payer: string; claimant: string } | undefined;
}) {
  const [to, edit] = createSignal("");
  const target = () => publicAddress(to());
  const debit = () => p.plan.posted + portfolioFee;
  const reason = () => {
    const d = p.desk;
    if (p.proposal && p.owner !== p.proposal.payer)
      return "Only the named payer can fund this proposal. Open that account here and revisit the link.";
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
    if (p.proposal && (p.owner !== p.proposal.payer || key !== p.proposal.claimant)) return;
    if (!key || key === p.owner || p.plan.markets.some(m => m.address === key)) return;
    return { kind: "fund", markets: p.plan.markets.map(m => m.address), coef: p.plan.coef.map(row => row.map(String)),
      claimant: key, terms: termsOf(p.plan), salt: "" };
  });
  return <>
    <h3>Fund a public position</h3>
    <Show when={!reason()}>
      <p>Lock {sol(p.plan.posted)} until both markets resolve or fail. The fee is {count(portfolioFee)} lamports. Each party can collect their own share.</p>
      <Field name={p.proposal ? "Confirm the claimant’s account" : "Claimant’s Solana² account"} value={to()} set={edit}
        help={p.proposal ? "Enter the address received independently from the claimant. Don’t copy it from this link."
          : "Use the public ledger account of the person you’ll pay. Your wallet receives the refund."} />
      <Show when={to() && !intent()}><p role="alert">{p.proposal
        ? "The address does not match the proposed claimant." : "Enter a valid, distinct Solana² account."}</p></Show>
    </Show>
    <Review desk={p.desk} owner={p.owner} reason={reason()} intent={intent()} />
  </>;
}

const amount = (v: unknown): v is string => typeof v === "string" && /^\d{1,19}$/.test(v) && BigInt(v) < LIMIT;
function readable(v: Position) {
  return isKey(v.address) && isKey(v.payer) && isKey(v.claimant) && amount(v.lockedLamports) &&
    Array.isArray(v.markets) && v.markets.length === 2 && v.markets.every(isKey) &&
    new Set([v.address, v.payer, v.claimant, ...v.markets]).size === 5 &&
    typeof v.settled === "boolean" && (v.paidAlone === null || v.paidAlone === "claim" || v.paidAlone === "refund");
}

const positionLink = (home: string) => "#/markets/portfolio/" + base58(home);

function PositionRow(p: Here & { position: Position }) {
  const pos = () => p.position;
  const side = (): Share | undefined => p.owner === pos().claimant ? "claim" : p.owner === pos().payer ? "refund" : undefined;
  const link = () => positionLink(pos().address);
  const issuers = createMemo(() => pos().markets.map(key => {
    const matches = p.desk.all.bearerPartitions?.filter(v => v.address === key);
    const issuer = matches?.length === 1 ? matches[0] : undefined;
    return issuer && isPortfolioMarket(issuer) ? issuer : undefined;
  }));
  const payout = () => side() === "claim" ? pos().liabilityOwed : pos().excessCollateralRefund;
  const reason = () => {
    const d = p.desk, v = pos();
    const why = missing(p);
    if (why) return why;
    if (v.proofMode !== "l1_proof" || !marketReady(d.chain, d.all, "polytopeMargin", v.address, v) ||
        !issuers().every(x => x && marketReady(d.chain, d.all, "claims", x.address, x)))
      return "The escrow and both issuer accounts need current L1 proof support.";
    if (!amount(payout()) || issuers().some(x => !x || (!x.prices && BigInt(d.all.slot) < BigInt(x.deadline))))
      return "Waiting for both outcomes or their deadlines.";
    if (payout() === "0") return "This outcome pays you zero. No payment is needed.";
    if (v.settled || v.paidAlone === side()) return "Your share has been released. Check Activity for settlement.";
  };
  return <div class="margin-market">
    <h3>{side() === "claim" ? "Claim" : side() === "refund" ? "Refund" : "Position"} · {short(base58(pos().address))}</h3>
    <Facts of={[
      ["Escrow", <Copy text={base58(pos().address)} what="escrow" />],
      ["Claimant", <Copy text={base58(pos().claimant)} what="claimant" />],
      ["Refund account", <Copy text={base58(pos().payer)} what="refund account" />],
      ["Still locked", sol(pos().lockedLamports)],
      [side() === "claim" ? "Your claim" : "Claim", amount(pos().liabilityOwed) ? sol(pos().liabilityOwed!) : "Pending"],
      [side() === "refund" ? "Your refund" : "Refund", amount(pos().excessCollateralRefund) ? sol(pos().excessCollateralRefund!) : "Pending"],
      ...pos().markets.map((key, i): [string, string] => {
        const issuer = issuers()[i];
        return ["Market " + (i ? "B" : "A"), issuer
          ? issuer.name + " · " + short(base58(key)) + " · Deadline slot " + issuer.deadline +
            (issuer.prices ? " · Resolved" : BigInt(p.desk.all.slot) >= BigInt(issuer.deadline) ? " · Equal split" : " · Pending")
          : short(base58(key)) + " · Terms unavailable"];
      }),
    ]} />
    <p>{pos().settled ? "All payments released." : pos().paidAlone === "claim" ? "Claim released." :
      pos().paidAlone === "refund" ? "Refund released." : "No payments released."} Check Activity for L1 settlement.</p>
    <nav class="actions"><a href={link()}>View position</a>
      <CopyButton text={new URL(link(), PLACE).href} name="Copy position link" />
    </nav>
    <Show when={side()} keyed fallback={<p>Only the named claimant and refund account can collect.</p>}>{only =>
      <Review desk={p.desk} owner={p.owner} intent={{ kind: "release", escrow: pos().address, only }} reason={reason()} />
    }</Show>
  </div>;
}

// A shared URL names one public escrow. It never selects a wallet, a side,
// or an alternative position if this home is absent from the snapshot.
export function SharedPosition(p: Here & { address: string }) {
  const match = createMemo(() => {
    const home = publicAddress(p.address), rows = snapshot(p.desk).marginPositions;
    if (!home || !Array.isArray(rows) || (p.address !== home && p.address !== base58(home))) return;
    const found = rows.filter(v => v?.address === home);
    if (found.length === 1 && readable(found[0]!)) return found[0];
  });
  return <Panel class="market-desk margin-desk" title="Public position">
    <p class="fine">This public link shows the node’s listing. Anyone can read it. Only a beneficiary can sign for their own share.</p>
    <Show when={match()} fallback={<p role="status">This position is unavailable on this network. Check the link and network.</p>}>
      {v => <PositionRow desk={p.desk} owner={p.owner} position={v()} />}
    </Show>
  </Panel>;
}

export function Positions(p: Here) {
  // Key rows by escrow so a refresh never moves a review to another position.
  const rows = createMemo(() => {
    const all = snapshot(p.desk).marginPositions;
    if (!Array.isArray(all) || !p.owner) return [];
    const homes = new Set<string>(), duplicates = new Set<string>();
    for (const v of all) {
      if (v && homes.has(v.address)) duplicates.add(v.address);
      if (v) homes.add(v.address);
    }
    return all.filter(v => v && !duplicates.has(v.address) && readable(v) && (v.claimant === p.owner || v.payer === p.owner));
  });
  return <Show when={rows().length}>
    <Panel class="market-desk margin-desk" title="Your public positions">
      <p class="fine">After both markets finish, the claimant and the payer can collect separately without a fee. Balances shown here come from the node.</p>
      <For each={rows().map(v => v.address)}>{key =>
        <PositionRow desk={p.desk} owner={p.owner} position={rows().find(v => v.address === key)!} />
      }</For>
    </Panel>
  </Show>;
}
