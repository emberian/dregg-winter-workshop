// SPDX-License-Identifier: AGPL-3.0-or-later
import { ErrorBoundary, Match, Show, Switch } from "solid-js";
import type { Chain } from "../chain";
import type { Session } from "../session";
import { directory, KINDS, type Kind } from "../objects";
import { venueTakesActs } from "../lib/settlement";
import { Copy, Facts, Panel } from "../ui";
import { Incomplete } from "./explorer/things";
import { Cover, Dealer, FeedPanel, Ladder, LiveGauge, Margin, Sweep } from "./market_instruments";

export function Clearing(p: { chain: Chain; session: Session; kind: string; address?: string }) {
  const dir = directory(p.chain), all = () => dir.markets();
  const item = () => p.address ? dir.at(p.address) : undefined;
  const claim = () => { const t = item(); return t?.kind === "scoring-dealer" ? t.market : undefined; };
  const desk = { chain: p.chain, session: p.session, get all() { return all()!; }, get claim() { return claim(); }, refresh: dir.retry };
  const proved = () => p.chain.runs().proved || p.chain.status()?.settled_by === "proof";
  const ladderCanSweep = () => {
    const a = all(), d = a?.darkLadder;
    return !!d?.backed && venueTakesActs(proved(), d.proofMode, a?.venueProofs?.length ? a.venueProofs : p.chain.state()?.venueProofs, d.address, "darkLadder", d.l1Proved);
  };
  const root = () => p.kind === "root-book" || p.kind === "blind-combinatorial";
  const cleared = () => {
    const book = all()?.rootBook, last = book?.lastClear;
    if (!root() || !book || !last || last.indicative !== false || last.proofMode !== "l1_proof") return;
    if (p.chain.status()?.settled_by !== "proof" || !/^\d+$/.test(last.seq) || !p.chain.settles(Number(last.seq)).done) return;
    return { venue: book.venue, ...last };
  };
  return <ErrorBoundary fallback={<p role="alert">The node’s clearing data could not be read.</p>}>
    <Show when={p.address} fallback={<>
      <nav class="crumbs"><a href="#/markets">Markets</a></nav>
      <h1>{root() ? "RootBook" : KINDS[p.kind as Kind].many}</h1>
      <Show when={dir.read()} fallback={<p role="status">Reading markets…</p>}>
        <Show when={!dir.silent().includes("the markets")} fallback={<Incomplete chain={p.chain} />}>
          <Show when={cleared()} fallback={<p role="status">Inactive on this network.</p>}>
            {last => <Panel title="Last settled clearing">
              <Facts of={[["Venue ID", <Copy text={last().venue} what="venue ID" />],
                ["Orders", last().orders], ["Batch", <a href={"#/network/batch/" + last().seq}>{last().seq}</a>]]} />
            </Panel>}
          </Show>
          <Show when={all() && p.kind === "polytope-margin"}><Margin desk={desk} /></Show>
          <Show when={all() && (p.kind === "dark-ladder" || p.kind === "autopoietic-venue")}><LiveGauge desk={desk} /><FeedPanel desk={desk} /></Show>
        </Show>
      </Show>
    </>}>
      <Switch>
        <Match when={p.kind === "dark-ladder" && all()?.darkLadder}>
          <div class="columns"><Ladder desk={desk} /><Show when={ladderCanSweep()}><Sweep desk={desk} /></Show></div>
          <LiveGauge desk={desk} />
        </Match>
        <Match when={p.kind === "autopoietic-venue" && all()?.autopoieticVenues?.some(v => v.address === p.address)}>
          <LiveGauge desk={desk} initialAddress={p.address} />
          <FeedPanel desk={desk} />
        </Match>
        <Match when={all()?.claims.find(m => m.of.address === claim())}>{m => <Dealer desk={desk} market={m()} />}</Match>
        <Match when={all()?.polytopeCovers?.find(v => v.escrow === p.address)}>{c =>
          <><Panel title="Collateral and settlement"><Cover desk={desk} cover={c()} expanded /></Panel><Margin desk={desk} hideCovers /></>}
        </Match>
      </Switch>
    </Show>
  </ErrorBoundary>;
}
