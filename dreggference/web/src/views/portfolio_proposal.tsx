// SPDX-License-Identifier: AGPL-3.0-or-later
import { For, Show, createMemo, createSignal } from "solid-js";
import { cutoff, portfolioFee } from "../../wallet-ext/src/portfolio-order";
import type { PortfolioPlan } from "../../wallet-ext/src/portfolio";
import { PLACE } from "../chain";
import { base58, count, said, sol } from "../format";
import { proposalFor, type Proposal } from "../lib/portfolio_proposal";
import { CopyButton, Facts, Field, bad, good } from "../ui";
import type { Desk } from "./market_instruments";
import { publicAddress } from "./portfolio_actions";

export function ShareProposal(p: { desk: Desk; plan: PortfolioPlan; owner: string | undefined }) {
  const [payer, pay] = createSignal(""), [claimant, claim] = createSignal("");
  const proposal = createMemo(() => {
    if (!payer() || !claimant()) return;
    try {
      return proposalFor(p.desk.chain.network(), p.desk.all, p.plan,
        publicAddress(payer()) ?? "", publicAddress(claimant()) ?? "");
    } catch (e) { return { error: said(e) }; }
  });
  return <details class="margin-market">
    <summary>Share a proposal before funding</summary>
    <p>Enter both public Solana² accounts, then review the payout to copy a link. Anyone with the link can read the proposal.</p>
    <Field name="Proposed payer and refund account" value={payer()} set={pay} />
    <Show when={p.owner}>{me =>
      <button class="text" type="button" onClick={() => pay(base58(me()))}>I’m the payer</button>
    }</Show>
    <Field name="Proposed claimant account" value={claimant()} set={claim} />
    <Show when={p.owner}>{me =>
      <button class="text" type="button" onClick={() => claim(base58(me()))}>I’m the claimant</button>
    }</Show>
    <Show when={bad(proposal())}>{e => <p role="alert">{e()}</p>}</Show>
    <Show when={good(proposal())}>{q =>
      <p><a class="button" href={"#/markets/portfolio/" + q().path}>Review proposal</a></p>
    }</Show>
  </details>;
}

export function ProposalTerms(p: { proposal: Proposal }) {
  const plan = () => p.proposal.plan;
  return <>
    <p>This unsigned proposal creates no escrow. Anyone can make a link. Verify both accounts and the terms with the other participant before funding.</p>
    <CopyButton text={new URL("#/markets/portfolio/" + p.proposal.path, PLACE).href} name="Copy proposal link" />
    <p class="fine">Send the link to the other participant. It can be reused. Check Activity before funding again.</p>
    <Facts of={[
      ["Payer and refund account", base58(p.proposal.payer)],
      ["Claimant", base58(p.proposal.claimant)],
      ["Reserve", sol(plan().posted)],
      ["Funding fee", count(portfolioFee) + " lamports"],
      ["Total debit", sol(plan().posted + portfolioFee)],
      ["Last funding slot", String(p.proposal.lastSlot)],
    ]} />
    <p>Both issuers must finish before either person can collect. Each unresolved issuer switches to its own failure split at its deadline. The claimant receives the shortfall and the payer receives the remaining reserve.</p>
    <div class="desk-split">
      <For each={plan().markets}>{(m, i) => {
        const v = m.issuer!, units = plan().coef[i()]!;
        return <div class="margin-market">
          <h3>Market {i() ? "B" : "A"} · {m.name}</h3>
          <Facts of={[
            ["Issuer", base58(m.address)], ["Feed", base58(v.feed.address)],
            ["Funding closes at slot", String(cutoff(v))],
            ["Publication slot", v.publicationSlot], ["Deadline slot", v.deadline],
            ["Payout per set", count(m.q) + " lamports"],
            ...m.legs.map((leg, j): [string, string] => [
              (j ? "At or above " : "Below ") + v.cut + " · " + leg,
              count(units[j]!) + (units[j] === 1n || units[j] === -1n ? " unit" : " units") +
                " · " + count(plan().failure[i()]![j]!) + " lamports per unit on failure",
            ]),
          ]} />
          <details><summary>Two of three reporters must agree at publication</summary>
            <Facts of={v.feed.reporters.map((r, j) => ["Reporter " + (j + 1), base58(r)])} />
          </details>
        </div>;
      }}</For>
    </div>
  </>;
}
