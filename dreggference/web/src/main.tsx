// SPDX-License-Identifier: AGPL-3.0-or-later
import { For, type JSX, Match, Show, Suspense, Switch, createEffect, createMemo, createResource, createSignal, lazy, on } from "solid-js";
import { render } from "solid-js/web";
import { address32 } from "../wallet-ext/src/wire";
import { type Chain, PLACE, createChain } from "./chain";
import { methodLabel, networkMethod } from "./lib/settlement";
import { appEnabled } from "./lib/action_outcome";
import { swapPrivacySummary } from "./lib/own_account";
import { base58, count, decimal, lasts, short, sol, some, token } from "./format";
import { THEMES, type ThemePref, proverPhase, setTheme, theme } from "./lens";
import { type Session, createSession } from "./session";
import { type Home, live } from "./explorer";
import { KINDS, PLACES, type Kind, type Thing, chainHeads, directory, directoryWrite, doors, families, kinds, label, objectHref, outsideProof, recordLink, usableReserves } from "./objects";
import { medianMs, settlementSeries } from "./views/explorer/pace";
import { Badge, DepthBar, Metric, MetricStrip, SparklineSvg, bad, onceOpen } from "./ui";
import { Names } from "./views/names";
import { Receipts } from "./views/name-tree";
import { Tagged } from "./views/links";
import { Offline } from "./views/node";
import { Ledger, Search, NetworkTabs } from "./views/ledger";
import { Incomplete, Things } from "./views/explorer/things";
import { ObjectPage } from "./views/explorer/account";
import { Toasts } from "./views/toasts";
import { Ask, Take } from "./views/take";

/** The commit of this page's WebAssembly modules, which check what a node says (`scripts/commit.mjs`). */
const MODULES = (import.meta.env.VITE_MODULES_COMMIT as string | undefined) ?? "";
/** Whether the server did not give a part of the site. */
const [missing, setMissing] = createSignal(false);
/** A part of the site, fetched by who opens it. A browser may never ask again for a module that did not come, so the page itself begins again once the server answers: it is where it was, since the address
 *  says which part it is and the browser keeps the wallet. When that did not help three times in a minute it is left to the visitor. */
const part = <T extends Parameters<typeof lazy>[0]>(load: T) => lazy((async () => {
  try { return await load(); } catch {
    setMissing(true);
    const AT = "solana2/begun", now = Date.now(), begun = (JSON.parse(sessionStorage.getItem(AT) ?? "[]") as number[]).filter(t => now - t < 60_000);
    while (begun.length < 3) {
      await new Promise(r => setTimeout(r, 1_000));
      if (await fetch(location.pathname, { cache: "no-store", signal: AbortSignal.timeout(10_000) }).then(r => r.ok, () => false)) { sessionStorage.setItem(AT, JSON.stringify([...begun, now])); location.reload(); break; }
    }
    return new Promise(() => {});
  }
}) as T);

const Docs = part(() => import("./views/docs").then(m => ({ default: m.DocsHome })));
const Agents = part(() => import("./views/agents").then(m => ({ default: m.Agents })));
const Credentials = part(() => import("./views/credentials").then(m => ({ default: m.Credentials })));
const Gate = part(() => import("./views/gate").then(m => ({ default: m.Gate })));
const Layers = part(() => import("./views/layers").then(m => ({ default: m.Layers })));
const Optimize = part(() => import("./views/optimize").then(m => ({ default: m.Optimize })));
const Studio = part(() => import("./views/studio").then(m => ({ default: m.Studio })));
const LaunchesView = part(() => import("./views/launchpad").then(m => ({ default: m.LaunchesView })));
const You = part(() => import("./views/wallet").then(m => ({ default: m.You })));
const TradeCash = part(() => import("./views/trade_cash").then(m => ({ default: m.TradeCash })));
const Clearing = part(() => import("./views/clearing").then(m => ({ default: m.Clearing })));
const Programs = part(() => import("./views/programs"));
const SolanaPrograms = part(() => import("./views/solana_programs").then(m => ({ default: m.SolanaPrograms })));
const Kernels = part(() => import("./views/kernel_evm").then(m => ({ default: m.Kernels })));
const NamedAgent = part(() => import("./views/named_agent").then(m => ({ default: m.NamedAgent })));
const NewApp = part(() => import("./views/protocol_actions").then(m => ({ default: m.NewApp })));
const ObjectActions = part(() => import("./views/protocol_actions").then(m => ({ default: m.ObjectActions })));
const LedgerState = part(() => import("./views/ledger_state").then(m => ({ default: m.LedgerState })));
const OpenTreasury = part(() => import("./views/ledger_state").then(m => ({ default: m.OpenTreasury })));
const DeviceWallet = part(() => import("./views/devices").then(m => ({ default: m.DeviceWallet })));
const Interchain = part(() => import("./views/interchain_atomic").then(m => ({ default: m.InterchainAtomic })));

// The server can provide a direct URL for a minted piece.
const made = document.querySelector('meta[name="solana2-route"]')?.getAttribute("content");
if (made && !location.hash && /^[\w/-]+$/.test(made)) history.replaceState(null, "", PLACE + "#/" + (made.startsWith("studio/") ? "apps/" : "") + made);
function read() {
  const [place = "", kind = "", address = "", ...rest] = location.hash.replace(/^#\/?/, "").split("/");
  return { place, kind, address, at: [kind, address, ...rest].join("/").replace(/\/+$/, ""), child: rest.join("/") };
}

function Theme() {
  return <label class="theme"><span>Theme</span>
    <select aria-label="Theme" onChange={e => setTheme(e.currentTarget.value as ThemePref)}>
      <For each={THEMES}>{([id, name]) => <option value={id} selected={theme() === id}>{name}</option>}</For>
    </select>
  </label>;
}

type Context = { chain: Chain; session: Session };

/** Icons identify the destination. Only measured series are drawn as charts. */
const marks = {
  swap: "M3 7h15l-4-4m7 14H6l4 4",
  claims: "M2 18C7 18 6 6 12 6s5 12 10 12M2 21h20",
  dealer: "M4 19V9m5 10V4m5 15v-7m5 7V7",
  ladder: "M3 19h5v-5h5V9h5V4h3M4 5h5M4 9h2",
  lp: "M4 9a8 8 0 0 1 14-2l2 2m0-5v5h-5m5 6a8 8 0 0 1-14 2l-2-2m0 5v-5h5",
  margin: "M12 3 3 8v9l9 5 9-5V8L12 3Zm-9 5 9 5 9-5m-9 5v9",
  bounty: "M6 4h12v6a6 6 0 1 1-12 0V4Zm0 2H2c0 5 2 6 4 6m12-6h4c0 5-2 6-4 6m-6 4v5m-4 0h8",
  agent: "M5 7h14a2 2 0 0 1 2 2v9a2 2 0 0 1-2 2H5a2 2 0 0 1-2-2V9a2 2 0 0 1 2-2Zm7 0V3h2M8 12v3m8-3v3",
  names: "M16 12a4 4 0 1 1-8 0 4 4 0 1 1 8 0Zm0-4v6c0 4 6 2 6-2a10 10 0 1 0-5 8",
  credential: "M12 2 4 5v6q0 7 8 11 8-4 8-11V5l-8-3ZM8 11l3 3 5-5",
  studio: "M3 4h18v16H3zM3 17l6-6 4 4 3-3 5 5M16 8h.1",
  chains: "m10 7 3-3a5 5 0 0 1 7 7l-3 3m-3 3-3 3a5 5 0 0 1-7-7l3-3m1 6 8-8",
};

function Destination(p: { mark: keyof typeof marks; title: string; href: string; value: JSX.Element; note?: JSX.Element; children?: JSX.Element }) {
  return <a class="destination" href={p.href}>
    <svg aria-hidden="true" width="19" height="19" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.7" stroke-linecap="round" stroke-linejoin="round">
      <path d={marks[p.mark]} />
    </svg>
    <h3>{p.title}</h3>
    <span class="go-to" aria-hidden="true">→</span>
    <strong>{p.value}</strong>
    <Show when={p.note != null}><small>{p.note}</small></Show>
    {p.children}
  </a>;
}

/** Round only the compact overview. The vault and object pages keep every digit. */
function CompactSol(p: { value: string | bigint }) {
  const exact = () => sol(p.value);
  const compact = () => {
    const value = BigInt(p.value);
    if (value === 0n || value % 1_000_000n === 0n) return exact();
    if (value < 1_000_000n) return "<0.001 SOL";
    return "≈" + decimal((value + 500_000n) / 1_000_000n, 3) + " SOL";
  };
  return <span title={exact()} aria-label={exact()}>{compact()}</span>;
}

function NetworkStrip(p: { chain: Chain }) {
  const { chain } = p, home = live<Home>(chain, () => ""), status = chain.status;
  const vault = () => status()?.vault, work = () => status()?.proving;
  const slots = () => (vault() as { queue_slots_left?: number | null } | null)?.queue_slots_left;
  const provers = () => new Set(work()?.flatMap(job => job.provers)).size;
  const longest = () => work()?.reduce((max, job) => Math.max(max, job.for_ms ?? -1), -1) ?? -1;
  const timed = createMemo(() => settlementSeries(home.value(), 30));
  const median = createMemo(() => medianMs(timed()));
  const batch = (seq: number) => <a href={"#/network/batch/" + seq}>#{count(seq)}</a>;
  const method = () => methodLabel[networkMethod(chain)];
  return <section class="network-readings" aria-label="Network activity">
    <MetricStrip label="Settlement and liquidity">
      <Metric label="Certified batch" value={!status() ? "Unavailable" : status()?.certified_seq == null ? "None yet" : batch(status()!.certified_seq!)}
        note={vault()?.seq ? <>Settled {batch(vault()!.seq - 1)}</> : vault() ? "None settled" : "Settlement unavailable"} />
      <Metric label="Solana vault TVL" value={<a href="#/network/vault">{vault() ? <CompactSol value={vault()!.held_lamports} /> : "Unavailable"}</a>}
        note={vault()?.frozen ? <Badge kind="bad">Frozen</Badge> : vault()?.solvent === false ? <Badge kind="bad">Below obligations</Badge> : <a href="#/docs/about">{method()}</a>} />
      <Show when={median() != null}><Metric label="Median settlement" value={<a href="#/network/batches">{lasts(median()!)}</a>}
        note={<>{some(timed().length, "batch", "batches")}
          <SparklineSvg values={timed().map(x => x.ms)} label={"Settlement time over the last " + timed().length + " timed batches, oldest first"} /></>} /></Show>
      <Show when={work()}><Metric label="Active provers" value={<a href="#/network/provers">{count(provers())}</a>}
        note={longest() >= 0 ? "Oldest lease " + lasts(longest()) : some(work()!.length, "active job")} /></Show>
      <Metric label="L1 inbox" value={<a href="#/network/moves">{vault() ? count(vault()!.deposits_waiting) + " waiting" : "Unavailable"}</a>}
        note={<>
          <Show when={slots() != null}>{slots() === 0 ? <Badge kind="wait">Inclusion due</Badge> : some(slots()!, "slot") + " left"}</Show>
        </>} />
    </MetricStrip>
    <nav class="network-links" aria-label="Network details">
      <a href="#/network/batches">{count(BigInt(chain.state()?.batches ?? "0"))} batches</a>
      <Show when={home.value()}>{h => <>
        <a href="#/network/accounts">{some(h().totals.accounts, "account")}</a>
        <a href="#/network/batches">{some(h().totals.transactions, "transaction")}</a>
      </>}</Show>
      <a href="#/network/participants">{status()?.producers ? some(status()!.producers!.list.length, "producer") : "Participants"}</a>
      <a href="#/network/node">{home.error() ? "Index unavailable" : "Node status"} →</a>
    </nav>
  </section>;
}

function MarketDeck(p: { chain: Chain }) {
  const { chain } = p, dir = directory(chain);
  const markets = () => dir.silent().includes("the markets") ? undefined : dir.markets();
  const reserves = createMemo(() => chain.state()?.of && usableReserves(chain.state()?.pool));
  const waiting = createMemo(() => {
    const state = chain.state();
    return state?.window.filter(order => !order.shut && BigInt(order.until) >= BigInt(state.slot)).length;
  });
  // What no proof covers takes no orders here, and is found among the accounts.
  const open = () => dir.all().filter(t => !outsideProof(t));
  const claims = () => (markets()?.claims ?? []).filter(c => open().some(t => t.kind === "claims" && t.address === c.of.address));
  const curves = () => claims().filter(c => "curve" in c.of.shape);
  const dealers = createMemo(() => claims().flatMap(c => c.dealer ? [c.dealer] : []));
  const ladder = () => markets()?.darkLadder, venues = () => markets()?.autopoieticVenues;
  const covers = createMemo(() => markets()?.polytopeCovers?.filter(c => !c.settled));
  const locked = () => covers()?.reduce((n, c) => n + BigInt(c.lockedLamports ?? c.posted), 0n) ?? 0n;
  const missing = () => !dir.read() ? "Loading…" : dir.silent().includes("the markets") ? "Unavailable" : "Inactive";
  const route = (kind: Kind) => {
    const items = dir.all().filter(t => t.kind === kind);
    return items.length === 1 ? objectHref(items[0]!) : "#/markets/" + kind;
  };
  return <section class="deck-section">
    <header><h2>Markets</h2><a href="#/markets">All markets →</a></header>
    <div class="market-grid">
      <Destination mark="swap" title="Private swaps" href={route("notes")}
        value={reserves() ? <CompactSol value={reserves()!.lamports} /> : "No active reserves"}
        note={reserves() ? token(reserves()!.tokens) + " in pool" : "SOL / tUSD"}>
        <Show when={reserves()}><span class="market-sub">{some(waiting() ?? 0, "offer")} waiting</span></Show>
      </Destination>
      <Destination mark="lp" title="Token launches" href="#/markets/launches" value="On a curve" note="Launch a token, or buy one privately" />
      <Show when={!dir.read() || !markets() || claims().length}><Destination mark="claims" title="Claim markets" href={route("claims")}
        value={markets() ? some(claims().length, "market") : missing()}
        note={markets() ? some(curves().length, "B-spline curve") : "B-spline payouts"}>
        <Show when={claims().length}><span class="market-sub">{count(claims().filter(c => !c.outcome).length)} unresolved</span></Show>
      </Destination></Show>
      <Show when={!dir.read() || dealers().length}><Destination mark="dealer" title="Scoring dealers" href={route("scoring-dealer")}
        value={dealers().length ? <CompactSol value={dealers().reduce((n, d) => n + BigInt(d.cash), 0n)} /> : missing()}
        note={dealers().length ? "Cash across " + some(dealers().length, "dealer") : "Basket pricing"}>
        <Show when={dealers().length}><span class="market-sub">{count(dealers().reduce((n, d) => n + BigInt(d.trades), 0n))} trades</span></Show>
      </Destination></Show>
      <Show when={!dir.read() || ladder()}><Destination mark="ladder" title="DarkLadder" href={route("dark-ladder")}
        value={ladder()?.backed ? count(BigInt(ladder()!.baseLots)) + " of " + count(ladder()!.totalLots) + " open lots" : ladder() ? "Backing unavailable" : missing()}
        note={ladder()?.backed ? sol(ladder()!.quoteLamports) + " in vault" : "Order depth"}>
        <Show when={ladder()?.backed && ladder()}>{l =>
          <DepthBar label="Open depth" value={BigInt(l().baseLots)} limit={BigInt(l().totalLots)} reading={l().totalLots ? decimal(BigInt(l().baseLots) * 1000n / BigInt(l().totalLots), 1) + "%" : "No lots"} />
        }</Show>
      </Destination></Show>
      <Show when={!dir.read() || venues()?.length}><Destination mark="lp" title="Autopoietic LP" href={route("autopoietic-venue")}
        value={venues()?.length ? decimal(venues()!.reduce((n, v) => n + BigInt(v.lockedDregg), 0n), 6) + " $DREGG" : markets() && !venues() ? "Unreported" : missing()}
        note={venues()?.length ? "Locked across " + some(venues()!.length, "venue") : "$DREGG liquidity rewards"}>
        <Show when={venues()?.length}><span class="market-sub">{count(venues()!.reduce((n, v) => n + BigInt(v.totalShares), 0n))} LP shares</span></Show>
      </Destination></Show>
      <Show when={!dir.read() || covers()?.length}><Destination mark="margin" title="Polytope margin" href={route("polytope-margin")}
        value={covers()?.length ? <CompactSol value={locked()} /> : markets() && !covers() ? "Unreported" : missing()}
        note={covers()?.length ? (covers()!.every(c => c.lockedLamports != null) ? "Locked in " : "Collateral in ") + some(covers()!.length, "open escrow") : "Portfolio collateral"}>
        <Show when={covers()?.length}><span class="market-sub">{sol(covers()!.reduce((n, c) => n + BigInt(c.savings), 0n))} saved</span></Show>
      </Destination></Show>
    </div>
    <nav class="related" aria-label="Other markets">
      <For each={["pool", "proved", "clmm", "book", "hall"] as const}>{kind =>
        <Show when={open().some(t => t.kind === kind)}><a href={route(kind)}>{KINDS[kind].many}</a></Show>
      }</For>
    </nav>
  </section>;
}

function AppDeck(p: { chain: Chain }) {
  const { chain } = p, dir = directory(chain);
  // /chains includes full histories. Read once per visit, separately from the batch poll.
  const [heads] = createResource(() => chain.runs().markets && chain.network(), () => chainHeads(chain));
  const followed = () => !heads.error && heads.latest?.network === chain.network() ? heads.latest?.rows : undefined;
  const listing = () => dir.all().find(t => t.kind === "directory");
  const agents = () => chain.state()?.agents;
  const bounties = createMemo(() => dir.all().filter(t => t.kind === "contract" || t.kind === "kernel"));
  const pots = createMemo(() => chain.state()?.provenContracts?.filter(c => c.treasury && BigInt(c.bounty) > 0n) ?? []);
  // Compare the same bounty at two observations. New and removed bounties are not improvements.
  const firstCost = new Map<string, bigint>();
  const costs = createMemo(() => {
    const rows = bounties().flatMap(t => t.kind === "contract" ? [BigInt(t.of.cost)] : []);
    const weights = bounties().flatMap(t => t.kind === "kernel" && t.of.weight != null ? [BigInt(t.of.weight)] : []);
    let savedRows = 0n, savedWeight = 0n;
    for (const t of bounties()) {
      const raw = t.kind === "kernel" ? t.of.weight : t.of.cost;
      if (raw == null) continue;
      const id = chain.network()?.vault + "/" + t.kind + "/" + t.address;
      const now = BigInt(raw), first = firstCost.get(id) ?? now;
      firstCost.set(id, first);
      if (now < first) {
        if (t.kind === "kernel") savedWeight += first - now;
        else savedRows += first - now;
      }
    }
    const savings = [savedRows && count(savedRows) + " rows", savedWeight && count(savedWeight) + " weight"].filter(Boolean);
    if (savings.length) return savings.join(", ") + " saved since opening";
    return [rows.length ? count(rows.reduce((a, b) => a + b)) + " rows" : "",
      weights.length ? count(weights.reduce((a, b) => a + b)) + " weight" : ""].filter(Boolean).join(", ");
  });
  const availability = (runs: boolean) => !runs ? "Inactive" : dir.read() ? "Unavailable" : "Loading…";
  return <section class="deck-section">
    <header><h2>Apps and infrastructure</h2><a href="#/apps">All apps →</a></header>
    <div class="app-grid">
      <Show when={appEnabled(chain, "contracts")}>
        <Show when={chain.runs().provenTreasuries} fallback={
          <Destination mark="bounty" title="PrAOD bounties" href={bounties().length === 1 ? objectHref(bounties()[0]!) : bounties().length ? "#/apps" : "#/apps/contract/new"}
          value={bounties().length ? sol(bounties().reduce((n, t) => n + BigInt(t.of.bounty), 0n)) + " left" : dir.read() ? "No open bounties" : "Loading…"}
          note={costs() ? "Supercompiler, " + costs() : "Reduce circuit rows or kernel weight"} />
        }>
          {/* Where contracts move by proofs, the bounty is a treasury's: it pays whoever proves a cheaper circuit for its payments (views/bounty.tsx). */}
          <Destination mark="bounty" title="Make a contract cheaper" href={pots().length === 1 ? "#/apps/optimize/" + pots()[0]!.address : "#/apps/optimize"}
          value={pots().length ? sol(pots().reduce((n, c) => n + BigInt(c.bounty), 0n)) + " in the pot" : chain.state() ? "No open bounties" : "Loading…"}
          note="Paid to whoever proves the same payments in fewer rows" />
        </Show>
      </Show>
      <Show when={appEnabled(chain, "agents")}>
        <Destination mark="agent" title="Autonomous agents" href={agents()?.length ? "#/apps/agent" : "#/apps/agent/new"}
        value={agents() ? some(agents()!.length, "agent") : availability(appEnabled(chain, "agents"))}
        note={agents()?.length ? count(agents()!.reduce((n, a) => n + a.inbox.length, 0)) + " letters waiting" : "Create an agent"} />
      </Show>
      <Show when={chain.runs().names}>
        <Destination mark="names" title="@Handle directory" href="#/apps/names"
        value={listing()?.names ? some(listing()!.names!.v2?.count ?? 0, "name") : availability(chain.runs().names)}
        note="Oblivious name lookup" />
      </Show>
      <Show when={chain.runs().credentials}><Destination mark="credential" title="Zero-PII credentials" href="#/apps/credentials"
        value={dir.issuer() ? count(dir.issuer()!.enrolled) + " enrolled" : !chain.runs().credentials ? "Device only" : dir.issuerLoading() ? "Loading…" : "Unavailable"}
        note="Prove eligibility without personal details" /></Show>
      <Show when={chain.runs().studio}>
        <Destination mark="studio" title="Studio" href="#/apps/studio"
        value={listing()?.studio ? some(listing()!.studio!.pieces, "piece") : availability(chain.runs().studio)}
        note={directoryWrite(chain, "studio") ? "Browse or mint a piece" : "Browse pieces"} />
      </Show>
      <Show when={followed()?.length}><Destination mark="chains" title="Interchain" href="#/network/chains"
        value={followed() ? some(followed()!.length, "followed chain") : heads.loading ? "Loading…" : "Chains unavailable"}
        note="Inspect chain heads and finality" /></Show>
    </div>
  </section>;
}

/** The first visit in six steps, in an order in which each has what the next needs. What the wallet did is in its own list, so a step that is done shows as done after a reload too. */
function FirstVisit(p: Context) {
  const { chain, session } = p, did = (...titles: string[]) => session.view()?.activity.some(e => e.status === "done" && titles.includes(e.title)) ?? false;
  const swaps = () => directory(chain).all().find(t => t.kind === "notes");
  // An order's own entry is confirmed by what Solana has finalized, which can be minutes after its batch. The notes that it bought are in the balance before.
  const bought = () => { const v = session.view(); return !!v?.activity.some(e => e.offer && !e.offer.sell && e.status === "unconfirmed") && v.notes.some(n => n.asset !== "0"); };
  // A step that is offered stays, also while the newest batch is not verified yet.
  const names = onceOpen(() => directoryWrite(chain, "directoryV2"));
  const steps = createMemo(() => [
    { name: "Open an account", href: "#/you", done: !!session.me() && session.view()?.account != null, says: "A key in this browser, and test SOL from the faucet." },
    { name: "Deposit from Solana", href: "#/you/crossing", done: did("Added from Solana"), says: "SOL at your Solana address moves into the vault." },
    ...(names() ? [{ name: "Take a name", href: "#/apps/names", done: !!session.view()?.names.length || did("Took a name", "Directory registration"), says: "Others can pay you privately by it. The batch does not say which name you took. Its proof takes a few minutes, and a withdrawal made after it waits for that." }] : []),
    { name: "Make a private note", href: "#/you/notes", done: did("Paid into the private balance"), says: "The deposit is public. What you do with the note is not." },
    { name: "Swap privately", href: swaps() ? objectHref(swaps()!) : "#/markets/notes", done: did("Private swap", "Private swap (trade now)", "Collect a private swap") || bought(), says: swapPrivacySummary((chain.state()?.of?.exit as { legs?: boolean } | undefined)?.legs) },
    { name: "Withdraw to Solana", href: "#/you/pay", done: did("Sent to Solana", "Shielded exit"), says: "Solana pays once it has checked the proof of the batch." },
  ]);
  const next = () => steps().findIndex(x => !x.done);
  return <Show when={chain.runs().notes}><section class="first-visit" aria-label="Six steps through the network">
    <ol><For each={steps()}>{(x, i) => <li data-is={x.done ? "done" : i() === next() ? "next" : undefined}>
      <a href={x.href}><b>{x.name}</b><span>{x.done ? "Done" : x.says}</span></a></li>}</For></ol>
  </section></Show>;
}

function Overview(p: Context) {
  const { chain, session } = p;
  return <div class="overview">
    <div class="deck-head">
      <h1>Network overview</h1>
      <a class="slot" href="#/network/node">
        <Badge kind={chain.link().is === "up" ? "ok" : "wait"}>{chain.link().is === "up" ? "Connected" : "Last reading"}</Badge>
        <Show when={chain.status()?.l1_slot != null}>Solana slot {count(chain.status()!.l1_slot)}</Show>
      </a>
    </div>
    <p class="lead">Solana² is a network of its own that settles on Solana. You bring SOL in, pay, trade and hold it there in public or in private, and take it back out.{networkMethod(chain) === "proof" ? " Solana checks a proof of every batch before it pays anything out." : ""} The SOL here is test SOL, without value. <a href="#/docs/about">How it works</a></p>
    <div class="deck-tools">
      <div class="lookup"><Search chain={chain} at="/" /></div>
      <nav class="start-here" aria-label="Quick actions">
        <a class="button primary" href="#/you">{session.me() ? "Your holdings" : "Open a wallet"}</a>
        <Show when={import.meta.env.VITE_BRIDGE_ROUTES}><a class="button" href="#/markets/interchain/bridge">Private bridge</a></Show>
        <a class="button" href="#/markets/notes">Trade privately</a>
      </nav>
    </div>
    <FirstVisit chain={chain} session={session} />
    <NetworkStrip chain={chain} />
    <Incomplete chain={chain} />
    <MarketDeck chain={chain} />
    <AppDeck chain={chain} />
  </div>;
}

function AppLinks(p: { chain: Chain }) {
  const issuer = directory(p.chain).issuer;
  const records = () => directory(p.chain).all().find(t => t.kind === "directory");
  return <>
    <Show when={p.chain.runs().names}><li><a href="#/apps/names">Names</a><span>{records()?.names?.v2?.count ?? "–"}</span></li></Show>
    <Show when={p.chain.runs().studio}><li><a href="#/apps/studio">Studio</a><span>{records()?.studio?.pieces ?? "–"} pieces</span></li></Show>
    <li><a href="#/apps/credentials">Credentials</a><span>{p.chain.runs().credentials ? "Issuer and venues" : "Device only"}</span></li>
    <Show when={issuer()}>{d => <For each={doors.filter(id => d().venues[id])}>{id => {
      const link = recordLink({ kind: "door", id });
      return <li><a href={link.href}>{link.text}</a><span>{id === "poll" ? count(d().poll.acted) + " votes" : count(d().faucet.acted) + " claims"}</span></li>;
    }}</For>}</Show>
    <li><a href="#/apps/gate">Withdrawal policy</a><span>Demo</span></li>
  </>;
}

function Actions(p: Context & { item: Thing; at: string; floor?: string | null | undefined; available?: (() => string | undefined) | undefined }) {
  const { chain, session, item } = p;
  switch (item.kind) {
    case "kernel": return <Kernels chain={chain} floor={p.floor} address={item.address} />;
    case "dark-ladder": case "autopoietic-venue": case "scoring-dealer": case "polytope-margin":
      return <Clearing chain={chain} session={session} kind={item.kind} address={item.address} />;
    case "devices": return <DeviceWallet chain={chain} session={session} address={item.address} />;
    case "treasury": return <ObjectActions chain={chain} kind={item.kind} target={{ address: item.address, descriptor: item.of.descriptor, get available() { return p.available?.(); } }} />;
    case "agent": case "contract": case "identity": {
      const current = () => directory(chain).at(item.address);
      const principal = () => { const now = current(); return now?.kind === "contract" ? now.of.principal : "0"; };
      return <>
        <Show when={appEnabled(chain, item.kind === "agent" ? "agents" : "contracts")}>
          <Show when={item.kind === "agent" || !chain.runs().provenContracts} fallback={<a href="#/apps/treasury/new">Create a treasury</a>}>
            <nav class="actions"><a href={"#/apps/" + item.kind + "/new"}>{item.kind === "agent" ? "Create an agent" : item.kind === "identity" ? "Create a replaceable verifier" : "Create a circuit bounty"}</a></nav>
          </Show>
          <Show when={item.kind === "contract"}><ObjectActions chain={chain} kind="contract" target={{ address: item.address, available: principal() }} /></Show>
          {item.kind === "agent" ? <Agents chain={chain} session={session} at={item.address} embedded /> : <Optimize chain={chain} floor={p.floor} session={session} at={item.address} embedded />}
        </Show>
      </>;
    }
    case "directory": return <nav class="actions"><Show when={chain.runs().names}><a href="#/apps/names">Look up names</a></Show><Show when={chain.runs().studio}><a href="#/apps/studio">Browse pieces</a></Show></nav>;
    case "store": return <a href={"#/markets/hall/" + base58(item.hall)}>View orders in the bundle hall</a>;
    case "child": return <><LedgerState chain={chain} child={item.of} /><Layers chain={chain} /></>;
    default: return <TradeCash chain={chain} session={session} kind={item.kind} address={item.address} at={p.at} />;
  }
}

function App() {
  const chain = createChain(), session = createSession(chain), [route, setRoute] = createSignal(read());
  const dir = directory(chain);
  const [search, setSearch] = createSignal(false);
  const place = () => route().place, section = () => ["take", "ask"].includes(place()) ? "you" : place();
  const kind = () => route().kind, address = () => route().address, at = () => route().at;
  const catalog = () => place() === "apps" || place() === "markets";
  const account = () => place() === "network" && kind() === "account";
  const registered = () => kinds.find(k => k === kind() && KINDS[k].place === place());
  const object = () => (account() || registered()) && address().length <= 44 && address();
  const lookup = () => {
    if (!object()) return;
    try { return dir.at(address32(address())); } catch { return; }
  };
  // A failed catalogue request is not a delisting. Retain the draft only on
  // the same network and route, with the actions disabled until data returns.
  const selection = createMemo<{ id: string; network: ReturnType<Chain["network"]>; item: Thing } | undefined>(previous => {
    const id = object(), network = chain.network();
    if (!id || !network) return;
    const item = lookup();
    if (item) return { id, network, item };
    if (previous?.network !== network || previous.id !== id) return;
    const kind = previous.item.kind;
    if (dir.silent().includes("the markets") && ["clmm", "book", "hall", "store", "claims", "dark-ladder", "autopoietic-venue", "scoring-dealer", "polytope-margin"].includes(kind) ||
        dir.silent().includes("the ledgers inside") && kind === "child") return previous;
  });
  // Resolve generic account references to the same URL as the venue list.
  createEffect(() => {
    const t = lookup();
    if (t && account() && KINDS[t.kind].place !== "network") {
      history.replaceState(null, "", objectHref(t));
      setRoute(read());
    }
  });
  // Replace the transient filter URL. Back should return to the list the reader came from.
  createEffect(() => {
    const filter = catalog() && !address() ? registered() : place() === "network" && kind() === "accounts" ? address() : undefined;
    if (!filter || !dir.read() || chain.link().is !== "up") return;
    const entries = dir.all().filter(t => t.kind === filter);
    if (entries.length === 1) {
      history.replaceState(null, "", objectHref(entries[0]!));
      setRoute(read());
    }
  });
  const studioAt = () => at().slice("studio/".length);
  addEventListener("hashchange", () => { setSearch(false); setRoute(read()); scrollTo(0, 0); });
  addEventListener("keydown", e => {
    if (e.key === "/" && !e.altKey && !e.metaKey && !e.ctrlKey && !document.querySelector("dialog[open]") &&
      !(e.target as HTMLElement)?.closest?.("input, textarea, select, [contenteditable]")) {
      e.preventDefault();
      setSearch(true);
      document.querySelector<HTMLInputElement>(".lookup input")?.focus();
    }
  });
  createEffect(on(() => [chain.state(), chain.status()], () => session.moved()));
  createEffect(() => dir.rememberWallets(session.wallets()));
  createEffect(on(() => chain.network()?.vault, v => { if (v) void session.resume(); }));
  createEffect(() => {
    if (place() === "docs") return;
    const family = families.find(f => f === section());
    document.title = (lookup() ? label(lookup()!) : family === undefined ? "Page not found" : PLACES[family]) + " - Solana²";
  });
  /** The page's checking code and the node, where they are of different commits. It is said only beside a check that failed: most commits change no format. */
  const builds = () => {
    const node = chain.status()?.build ?? "";
    return /^[0-9a-f]{40}/.test(MODULES) && /^[0-9a-f]{40}$/.test(node) && !MODULES.startsWith(node) ? { page: MODULES.slice(0, 9), node: node.slice(0, 9) } : undefined;
  };
  const unavailable = () => <><h1>Page not found</h1><a href="#/">Return to overview</a></>;
  return <>
    <a class="skip" href="#main" onClick={e => { e.preventDefault(); document.getElementById("main")!.focus(); }}>Skip to content</a>
    <header class="top">
      <div class="top-inner">
        <a class="brand" href="#/"><img src="solana2.svg" width="28" height="28" alt="" /><span>Solana²</span></a>
        <nav aria-label="Main"><For each={families}>{id =>
          <a href={"#/" + id} aria-current={section() === id ? "page" : undefined}>{PLACES[id]}</a>
        }</For></nav>
        <a class="network" title={chain.network()?.name} href="#/network/node" data-link={chain.link().is}>
          {chain.link().is === "down" ? "Offline" : chain.network()?.name ?? "Connecting…"}
        </a>
        <Show when={place()}>
          <button type="button" class="search-trigger" aria-expanded={search()} aria-label="Search the network" title="Search (/)" onClick={() => {
            setSearch(!search());
            document.querySelector<HTMLInputElement>(".lookup input")?.focus();
          }}><svg width="18" height="18" viewBox="0 0 20 20" fill="none" stroke="currentColor" stroke-width="1.8" aria-hidden="true">
            <circle cx="8.5" cy="8.5" r="6" /><path d="M13 13l5 5" /></svg></button>
        </Show>
        <Show when={session.me()} fallback={<a class="button primary" href="#/you">Open wallet</a>}>
          {me => <a class="button account-link" href="#/you" title={me().address} aria-label="Your wallet">{short(me().address, 4, 4)}</a>}</Show>
      </div>
    </header>
    <main id="main" tabindex="-1" data-escape-saved={chain.savedExit()}>
      <Show when={place() ? search() : !chain.state()}>
        <div class="lookup" onKeyDown={e => { if (e.key === "Escape") { setSearch(false); document.querySelector<HTMLButtonElement>(".search-trigger")?.focus(); } }}>
          <Search chain={chain} at={place() + "/" + at()} />
        </div>
      </Show>
      <Show when={proverPhase() === "proving"}><p role="status" class="banner news">Creating a proof on this device…</p></Show>
      <Show when={missing()}><p class="banner" role="alert">A part of this page did not load, because the server did not answer. It is asked for again. If nothing happens, reload the page.</p></Show>
      <Show when={bad(chain.light()) ? builds() : undefined}>{b => <p class="banner" role="alert">This page cannot check what {chain.network()?.name ?? "the network"} signed last, so parts of it will fail or stay empty. Its checking code is of build <span class="mono">{b().page}</span> and the node runs <span class="mono">{b().node}</span>: one may not read the other’s formats. Reload the page. If this stays, the site is of another release than the network. <a href="#/network/node">Builds and header check</a></p>}</Show>
      <Show when={chain.link().is === "down" && chain.state()}><p class="banner" role="status">The network does not answer at the moment. This page keeps trying, and shows what it read last.</p></Show>
      <Show when={chain.link().is === "down" && chain.network() && !(place() === "you" && at() === "escape")}>
        <p class="banner" role="status">If the vault has frozen, <a href="#/you/escape">Frozen exit</a> can recover your balances directly on Solana.</p>
      </Show>
      <Show when={session.elsewhere()}>{name => <p class="banner" role="alert">Your wallet is set to {name()}, and this page reads {chain.network()?.name}. Open the wallet, choose “Another node”, and enter {chain.url()}.</p>}</Show>
      <Show when={chain.restarted()}><div class="banner news" role="status">{chain.network()?.name} has a new vault since you were here. What you had under the old one, balances, names and pieces, is not on it. Your wallet is still in this browser. <Show when={chain.before()}>{at => <>The network before this one still runs: <a href={at()}>open it there and withdraw</a>. </>}</Show><button type="button" class="text" onClick={() => chain.arrived()}>All right</button></div></Show>
      <Show when={chain.status()?.vault?.frozen}><p class="banner" role="alert">This vault is closed for good, because no batch settled for too long. Nothing more can be sent here. SOL, bridged tokens, private notes and unclaimed payment links can leave directly on Solana from <a href="#/you/escape">Frozen exit</a> (for both passkey and recovery-code wallets) or by <code>solana-squared escape</code>. Settled withdrawals, and deposits that no batch took, need no key of yours. <a href="#/docs/architecture">What leaves, and how</a></p></Show>
      <Switch fallback={unavailable()}>
        <Match when={place() === "docs"}><Suspense fallback={<div role="status"><h1>Documentation</h1><p>Loading the guide…</p></div>}>
          <Docs at={at()} chain={chain} session={session} />
        </Suspense></Match>
        <Match when={place() === "apps" && kind() === "optimize"}><Optimize chain={chain} session={session} at={address()} /></Match>
        <Match when={place() === "apps" && kind() === "gate"}><Gate /></Match>
        <Match when={place() === "markets" && kind() === "launches"}><LaunchesView chain={chain} session={session} symbol={address()} /></Match>
        <Match when={place() === "markets" && kind() === "interchain"}><Interchain at={address()} chain={chain} session={session} /></Match>
        <Match when={place() === "apps" && kind() === "credentials"}><Credentials chain={chain} session={session} at={at().slice("credentials/".length)} /></Match>
        <Match when={place() === "network" && kind() === "receipts"}><Receipts chain={chain} session={session} /></Match>
        <Match when={place() === "network" && !account() && kind() !== "accounts"}><Ledger chain={chain} session={session} at={at()} /></Match>
        <Match when={!families.some(f => f === section())}>{unavailable()}</Match>
        <Match when={place() === "markets" && ["pool", "proved", "notes"].includes(kind()) && chain.link().is === "down"}>
          <h1>Pool offline</h1><p role="status">Connect to a node to see current reserves and prices. <a href="#/network/node">Check connection</a></p>
        </Match>
        <Match when={place() === "apps" && kind() === "named-agent" && at()} keyed>{path =>
          <NamedAgent chain={chain} session={session} base={PLACE} invite={path.slice("named-agent/".length)} />
        }</Match>
        <Match when={place() === "apps" && (at() === "new" || ["agent", "identity", "contract", "treasury", "across"].includes(kind()) && address() === "new")}>
          <Show when={appEnabled(chain, "agents") && (at() === "new" || kind() === "agent") || appEnabled(chain, "contracts") && kind() !== "agent"}
            fallback={<><h1>App accounts are unavailable on this network</h1><a href="#/apps">View apps</a></>}>
            <NewApp chain={chain} kind={kind()} />
          </Show>
        </Match>
        {/* The way out of a frozen vault is for when no node answers, so it is the one page of an account that does not wait for one. */}
        <Match when={!chain.state() && !(place() === "you" && at() === "escape")}><Offline chain={chain} /></Match>
        <Match when={place() === ""}><Overview chain={chain} session={session} /></Match>
        <Match when={place() === "you"}><You chain={chain} session={session} at={at()} /></Match>
        <Match when={place() === "take" && at()}>{path => <Tagged chain={chain} tag={path().split("/")[1]}><Take chain={chain} session={session} seed={path().split("/")[0]!} /></Tagged>}</Match>
        <Match when={place() === "ask" && at()}>{path => <Tagged chain={chain} tag={path().split("/")[2]}><Ask chain={chain} session={session} at={path()} /></Tagged>}</Match>
        <Match when={place() === "apps" && kind() === "programs"}>
          <Programs chain={chain} />
        </Match>
        <Match when={place() === "apps" && kind() === "solana"}><SolanaPrograms chain={chain} session={session} at={address()} /></Match>
        <Match when={place() === "apps" && kind() === "studio"}>
          <Tagged chain={chain} tag={/^\d+\//.test(studioAt()) ? studioAt().split("/")[1] : undefined}>
            <Studio chain={chain} session={session} at={studioAt()} />
          </Tagged>
        </Match>
        <Match when={place() === "apps" && kind() === "names"}><Names chain={chain} session={session} at={address()} /></Match>
        <Match when={place() === "markets" && kind() === "portfolio"}>
          <h1>Portfolio margin</h1>
          <TradeCash chain={chain} session={session} kind="portfolio" address={at().slice("portfolio/".length)} />
        </Match>
        <Match when={place() === "markets" && at() === "new" && !chain.runs().markets}>
          <h1>Claim markets are unavailable on this network</h1>
        </Match>
        <Match when={place() === "markets" && at() === "new"}><h1>Open a claim market</h1><TradeCash chain={chain} session={session} kind="new" address="" /></Match>
        <Match when={place() === "markets" && ["pool", "proved", "notes"].includes(kind()) && dir.read() && !dir.all().some(t => t.kind === kind())}>
          <h1>No active pool on this network</h1><a href="#/markets">View markets</a>
        </Match>
        <Match when={place() === "markets" && !address() && (["root-book", "blind-combinatorial"].includes(kind()) ||
          ["dark-ladder", "autopoietic-venue", "scoring-dealer", "polytope-margin"].includes(kind()) && dir.read() && !dir.all().some(t => t.kind === kind()))}>
          <Clearing chain={chain} session={session} kind={kind()} />
        </Match>
        <Match when={place() === "apps" && kind() === "kernel" && (address() === "new" ||
          !address() && dir.read() && !dir.all().some(t => t.kind === kind()))}>
          <Show when={appEnabled(chain, "contracts")} fallback={<h1>Contracts are unavailable on this network</h1>}>
            <Kernels chain={chain} />
          </Show>
        </Match>
        <Match when={place() === "apps" && (at() === "ledgers" || at() === "child" && dir.read() && !dir.all().some(t => t.kind === "child"))}>
          <h1>Child ledgers</h1><LedgerState chain={chain} />
        </Match>
        <Match when={place() === "apps" && kind() === "treasury" && (address() === "open" || address() && !lookup() || !address() && dir.read() && !dir.all().some(t => t.kind === "treasury"))}>
          <h1>Treasuries</h1><OpenTreasury chain={chain} at={address() && address() !== "open" ? address() : undefined} />
        </Match>
        {/* Another address is another page, with its own answers and its own errors. */}
        <Match when={object()} keyed>{id =>
          <Show when={account() || selection()?.item.kind === registered()} fallback={
            <><h1>Object lookup</h1><Incomplete chain={chain} />
              <Show when={dir.read()} fallback={<p role="status">Looking up the account…</p>}>
                <Show when={kind() === "book"} fallback={<p>This address is not listed under that type on this network.</p>}>
                  <p>No order book is open at this address. A book closes when its maker takes the last offer out, and what it held is then in the maker’s account.</p>
                  <p><a href="#/markets">View markets</a> <a href="#/you">Your account</a></p>
                </Show>
                <a href={"#/network/account/" + id}>Look up the account</a>
              </Show></>
          }>
            <ObjectPage chain={chain} session={session} address={id} selected={selection()?.item} actions={(t, available, floor) => <Actions floor={floor?.()} available={available} chain={chain} session={session} item={t} at={route().child} />} />
          </Show>
        }</Match>
        <Match when={catalog() && (!at() || registered() && !address())}>
          <div class="section-head"><h1>{place() === "apps" ? "Apps" : "Markets"}</h1>
            <Show when={place() === "markets"}><nav class="actions">
              <Show when={chain.runs().markets}><a href="#/markets/portfolio">Portfolio margin</a></Show>
              <a href="#/network/chains">Followed chains</a>
              <a href="#/network/sealed">Sealed orders</a>
              <a href="#/markets/interchain">Interchain</a>
            </nav></Show>
          </div>
          <Show when={place() === "apps"}><nav class="actions">
            <Show when={appEnabled(chain, "agents") && chain.runs().names}><a href="#/apps/named-agent">Write to an agent by name</a></Show>
            <Show when={appEnabled(chain, "agents") || appEnabled(chain, "contracts")}><a href="#/apps/new">Create an app account</a></Show>
            <Show when={appEnabled(chain, "programCalls")}><a href="#/apps/programs">Deploy or call a program</a></Show>
            <Show when={chain.network()?.solana}><a href="#/apps/solana">Solana programs</a></Show>
            <a href="#/apps/ledgers">Child ledgers</a>
            <Show when={appEnabled(chain, "contracts")}>
              <Show when={chain.runs().provenTreasuries} fallback={<a href="#/apps/treasury/open">Open treasury</a>}>
                <a href="#/apps/optimize">Optimization bounties</a>
                <a href="#/apps/treasury/new">Create a treasury</a>
              </Show>
              <a href="#/apps/across/new">Transfer across instances</a>
              <Show when={chain.runs().contracts}><a href="#/apps/kernel/new">Create kernel bounty</a></Show>
            </Show>
          </nav></Show>
          <Show when={place() === "apps"}><ul class="app-links"><AppLinks chain={chain} /></ul></Show>
          <Show when={place()} keyed>{family => <Things chain={chain} kind={kind()} place={family as "apps" | "markets"} />}</Show>
        </Match>
        <Match when={place() === "network" && kind() === "accounts"}>
          <NetworkTabs at="accounts" /><h1>Accounts</h1>
          <p class="lead">Browse known objects or search any account by address.</p>
          <Things chain={chain} kind={address()} />
        </Match>
      </Switch>
    </main>
    <Toasts chain={chain} session={session} />
    <footer><nav><a href="#/docs/about">How it works</a><a href="#/docs/build">Build</a>
      <a href="https://github.com/emberian/dregg-winter-workshop" target="_blank" rel="noopener">Source code</a><Show when={chain.before()}>{at => <a href={at()}>Withdraw from the earlier network</a>}</Show></nav>
      <Theme />
    </footer>
  </>;
}
render(() => <App />, document.getElementById("app")!);
