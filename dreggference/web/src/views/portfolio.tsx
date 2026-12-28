// SPDX-License-Identifier: AGPL-3.0-or-later
import { For, Index, Show, createMemo, createSignal } from "solid-js";
import type { Desk } from "./market_instruments";
import { proposalPositions, readProposal, type Proposal } from "../lib/portfolio_proposal";
import { ProposalTerms, ShareProposal } from "./portfolio_proposal";
import { matchesHall } from "../lib/partition_open";
import { Funding, Positions, SharedPosition, portfolioOwner } from "./portfolio_actions";
import { planPair, portfolioMarkets, units, type PortfolioPlan, type RangeMarket } from "../../wallet-ext/src/portfolio";
import { base58, count, said, short, sol } from "../format";
import { Choice, Copy, Facts, Field, Panel, bad, good } from "../ui";

function position(m: RangeMarket | undefined, high: boolean): { address: string; values: string[] } {
  return { address: m?.address ?? "", values: m?.legs.map((_, i) => i === (high ? m.legs.length - 1 : 0) ? "-1" : "0") ?? [] };
}

function Results(p: { plan: PortfolioPlan; desk: Desk; owner: string | undefined; proposal?: Proposal }) {
  const plan = () => p.plan;
  const [reserve, select] = createSignal("final"), [page, turn] = createSignal(0);
  const prompt = () => reserve() === "prompt";
  const posted = () => prompt() ? plan().prompt : plan().posted;
  const pages = () => Math.ceil(plan().scenarios.length / 9);
  const index = () => Math.min(page(), pages() - 1);
  return <>
    <h3>Collateral needed</h3>
    <Facts of={[
      ["Separate markets", sol(plan().separate)],
      ["Together at settlement", sol(plan().posted)],
      ["With prompt payments", sol(plan().prompt)],
    ]} />
    <p class="fine">{plan().shared
      ? "Both markets read the same observation. Only overlapping outcomes can occur together."
      : "We allow every combination across the two observations."}
      {" "}Either market can fail on its own. Prompt cover also allows each unpaid offset to count as zero until it arrives.</p>
    <Show when={!p.proposal}><Choice name="Reserve for scenarios" of={[["final", "At settlement"], ["prompt", "Prompt cover"]]} value={reserve()} set={select} /></Show>
    <p class="desk-line"><span>Reserved {sol(posted())}</span><strong>{sol(plan().separate - posted())} less than separate</strong></p>
    <h3>Final payouts in lamports</h3>
    <p class="fine">The claimant gets the shortfall after offsets. The payer gets the rest of the reserve. A positive net pays no extra. Fees are separate.</p>
    <div class="scroll">
      <table class="scenario" aria-label="Final payouts in lamports">
        <thead><tr><th>Market A / Market B</th><th class="n">Net</th><th class="n">Claimant</th><th class="n">Refund</th></tr></thead>
        <tbody><For each={plan().scenarios.slice(index() * 9, index() * 9 + 9)}>{r =>
          <tr><th scope="row">{r.a} / {r.b}</th>
            <td data-name="Net" class="n" classList={{ debit: r.net < 0n }}>{count(r.net)}</td>
            <td data-name="Claimant" class="n">{count(r.claim)}</td>
            <td data-name="Refund" class="n">{count(prompt() ? r.promptRefund : r.refund)}</td></tr>
        }</For></tbody>
      </table>
    </div>
    <Show when={pages() > 1}><div class="desk-line">
      <button type="button" disabled={!index()} onClick={() => turn(index() - 1)}>Previous</button>
      {index() + 1} of {pages()}
      <button type="button" disabled={index() + 1 >= pages()} onClick={() => turn(index() + 1)}>Next</button>
    </div></Show>
    <details><summary>Failure split per set</summary>
      <p class="fine">A missed deadline splits the set across its outcomes, rounded down at each cumulative share.</p>
      <For each={plan().markets}>{(m, i) =>
        <Facts of={m.legs.map((name, j) => [(i() ? "B · " : "A · ") + name, count(plan().failure[i()]![j]!) + " lamports"])} />
      }</For>
    </details>
    <Show when={!p.proposal && !prompt() && plan().posted > 0n && plan().markets.every(m => m.issuer)}>
      <ShareProposal plan={plan()} desk={p.desk} owner={p.owner} />
    </Show>
    <Funding plan={plan()} desk={p.desk} owner={p.owner} prompt={prompt()} proposal={p.proposal} />
  </>;
}

function SharedProposal(p: { desk: Desk; address: string; owner: string | undefined }) {
  const proposal = createMemo(() => {
    try { return readProposal(p.address, p.desk.chain.network(), p.desk.all); }
    catch (e) { return { error: said(e) }; }
  });
  const matches = createMemo(() => proposalPositions(p.address, p.desk.chain.network(), p.desk.all));
  return <Panel title="Two-market proposal" class="market-desk margin-desk">
    <Show when={matches().length > 0}>
      <h3>Positions with these terms</h3>
      <p>The node lists these escrow addresses for the same participants and terms. Check Activity for settlement before funding again. Each address is a separate position.</p>
      <ul class="rows"><For each={matches()}>{address => <li>
        <a href={"#/markets/portfolio/" + base58(address)}>View position {base58(address)}</a>
      </li>}</For></ul>
      <Show when={bad(proposal())}><p role="status">Funding is closed. Open a position to check its payments.</p></Show>
    </Show>
    <Show when={!matches().length && bad(proposal())}>{e => <p role="alert">{e()}</p>}</Show>
    <Show when={good(proposal())}>{q => <>
      <ProposalTerms proposal={q()} />
      <Results plan={q().plan} desk={p.desk} owner={p.owner} proposal={q()} />
    </>}</Show>
  </Panel>;
}

export function PortfolioPage(p: { desk: Desk; address: string }) {
  const owner = portfolioOwner(p.desk);
  return <>
    <Show when={p.desk.refreshing}><p role="status">Updating markets. Payments are paused.</p></Show>
    <div inert={!!p.desk.refreshing} class="market-desk">
      <p>Network · {p.desk.chain.network()?.name} · Slot {p.desk.all.slot}</p>
      <Show when={owner()} fallback={<p><a href="#/you">Open your account</a> to find your positions or collect a payment.</p>}>
        {key => <Facts of={[["Your Solana² account", <Copy text={base58(key())} what="your Solana² account" />]]} />}
      </Show>
      <Show when={p.address} fallback={<>
        <p><a href="#/markets/new">Open a public binary market</a></p>
        <Planner desk={p.desk} owner={owner()} />
      </>}>{address => <>
        <Show when={address().startsWith("proposal/")} fallback={
          <SharedPosition desk={p.desk} owner={owner()} address={address()} />
        }>
          <SharedProposal desk={p.desk} owner={owner()} address={address()} />
        </Show>
        <p><a href="#/markets/portfolio">View all your positions</a></p>
      </>}</Show>
    </div>
  </>;
}

export function PortfolioPlanner(p: { desk: Desk }) {
  const owner = portfolioOwner(p.desk);
  return <Planner desk={p.desk} owner={owner()} />;
}

function Planner(p: { desk: Desk; owner: string | undefined }) {
  const markets = createMemo(() => portfolioMarkets(p.desk.all));
  const initial = p.desk.hallRoute
    ? markets().find(m => m.issuer?.basisOf === p.desk.claim && m.issuer?.hall && matchesHall(p.desk.hallRoute!, m.issuer.hall.address))
    : markets().find(m => m.issuer && m.issuer.basisOf === p.desk.claim) ??
      markets().find(m => m.address === p.desk.claim) ?? (p.desk.claim ? undefined : markets()[0]);
  const other = !initial ? undefined : markets().find(m => m.address !== initial?.address && m.rule === initial?.rule) ??
    markets().find(m => m.address !== initial?.address);
  // Store only public identities and the visitor's input. Refresh terms from
  // the snapshot and never replace an absent selection with a different one.
  const [rows, edit] = createSignal([position(initial, false), position(other, true)]);
  const market = (i: number) => markets().find(m => m.address === rows()[i]!.address);
  const result = createMemo(() => {
    const a = market(0), b = market(1);
    if (!a || !b) return { error: "Select two current markets. One of the selections is missing or closed." };
    try { return planPair([a, b], [rows()[0]!.values.map(units), rows()[1]!.values.map(units)]); }
    catch (e) { return { error: said(e) }; }
  });
  return <>
    <Positions desk={p.desk} owner={p.owner} />
    <Panel class="market-desk margin-desk" title="Plan a two-market payout" side={<small>Amounts in SOL</small>}>
    <Show when={markets().length >= 2} fallback={<p class="empty">Two open range markets are needed for a local comparison. This node lists {markets().length} with usable terms.</p>}>
      <p>Enter negative units to pay on an outcome, positive units to offset payments, or zero to leave it out. These entries don’t buy or sell claims.</p>
      <div class="desk-split">
        <div>
          <Index each={rows()}>{(row, i) => {
            const label = "Market " + (i ? "B" : "A");
            return <div class="margin-market">
              <label class="field">{label}
                <select value={row().address} onChange={e => {
                  const target = markets().find(m => m.address === e.currentTarget.value);
                  edit(prev => prev.map((r, j) => j === i ? position(target, !!i) : r));
                }}>
                  <option value="" disabled selected={!market(i)}>Select a market</option>
                  <For each={markets()}>{m => <option value={m.address} selected={row().address === m.address} disabled={rows()[1-i]!.address === m.address}>
                    {m.issuer ? "Public" : "Private"} · {m.name} · {short(base58(m.address))}
                  </option>}</For>
                </select>
              </label>
              <Show when={market(i)}>{m => <>
                <p class="fine">{sol(m().q)} per set · {m().issuer ? "Public issuer" : "Private · planning only"}</p>
                <Index each={m().legs}>{(leg, j) =>
                  <Field name={label + " · " + leg()} value={row().values[j] ?? ""} set={s =>
                    edit(prev => prev.map((r, k) => k === i ? { ...r, values: r.values.map((v, n) => n === j ? s : v) } : r))} />
                }</Index>
                <Show when={m().issuer}>{v => <details>
                  <summary>Feed and settlement terms</summary>
                  <p class="fine">Two of three reporters must publish at slot {v().publicationSlot}. Below {count(BigInt(v().cut))} the first outcome wins. At or above it the second wins. Deadline slot {v().deadline}.</p>
                  <Facts of={[["Issuer", <Copy text={base58(v().address)} what="issuer" />], ["Feed", <Copy text={base58(v().feed.address)} what="feed" />]]} />
                </details>}</Show>
              </>}</Show>
            </div>;
          }}</Index>
        </div>
        <div>
          <Show when={bad(result())}>{e => <p role="alert">{e()}</p>}</Show>
          <Show when={good(result())}>{v => <Results plan={v()} desk={p.desk} owner={p.owner} />}</Show>
        </div>
      </div>
    </Show>
  </Panel></>;
}
