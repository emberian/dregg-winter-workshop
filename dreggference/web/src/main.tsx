// SPDX-License-Identifier: AGPL-3.0-or-later
// Solana² in a browser, as one terminal of four surfaces: trading and cash, bounties, agents and credentials, and the studio with the explorer.
// The same page is read through one of three lenses, which the header switches.
import { For, Match, Show, Switch, createEffect, createSignal, lazy, on } from "solid-js";
import { render } from "solid-js/web";
import { type Chain, PLACE, type Runs, createChain } from "./chain";
import { count, short } from "./format";
import { LENSES, PROVER_STAGES, THEMES, type ThemePref, lastProof, lastQuoteMs, lens, proverPhase, proverPlan, provesOn, setLens, setTheme, theme } from "./lens";
import { createSession } from "./session";
import { Outcome, doing } from "./ui";
import { Keys } from "./views/keys";
import { Names } from "./views/names";
import { Tagged } from "./views/links";
import { NodePage, Offline } from "./views/node";
import { Toasts } from "./views/toasts";
import { Ask, Take } from "./views/take";
import { TradeCash } from "./views/trade_cash";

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

/** What a page needs is fetched by who opens it. Trading and cash are there from the start. */
const Docs = part(() => import("./views/docs"));
const Agents = part(() => import("./views/agents").then(m => ({ default: m.Agents })));
const Credentials = part(() => import("./views/credentials").then(m => ({ default: m.Credentials })));
const Gate = part(() => import("./views/gate").then(m => ({ default: m.Gate })));
const Layers = part(() => import("./views/layers").then(m => ({ default: m.Layers })));
const Optimize = part(() => import("./views/optimize").then(m => ({ default: m.Optimize })));
const Studio = part(() => import("./views/studio").then(m => ({ default: m.Studio })));
const Ledger = part(() => import("./views/ledger").then(m => ({ default: m.Ledger })));
const About = part(() => import("./views/about").then(m => ({ default: m.About })));
const Interchain = part(() => import("./views/interchain_atomic").then(m => ({ default: m.InterchainAtomic })));
const Build = part(() => import("./views/build").then(m => ({ default: m.Build })));

/** The four surfaces, each with the pages that are its own. The first page of a surface is where its name in the header leads. */
const SURFACES = [
  { name: "Trade & Cash", pages: ["", "wallet", "cash", "markets", "claims", "crossing", "interchain"] },
  { name: "Bounties", pages: ["optimize"] },
  { name: "Agents & Credentials", pages: ["credentials", "agents", "names"] },
  { name: "Studio & Explorer", pages: ["studio", "ledger", "node", "docs", "build", "about"] },
] as const;
const NAMES: Record<string, string> = { "": "Trade & Cash", wallet: "Wallet", cash: "Swap", markets: "Markets", claims: "Claims and loans", crossing: "Move SOL", interchain: "Interchain", optimize: "Bounties", credentials: "Credentials", agents: "Agents",
  names: "Names", studio: "Studio", ledger: "Explorer", node: "Node", docs: "Docs", build: "Build", about: "How it works", layers: "Layers", gate: "Withdrawals that a model approves", keys: "Your wallet", take: "A payment for you", ask: "A request for SOL" };
/** What a page needs its network to have. Trading and cash say for themselves what is not there. */
const NEEDS: Partial<Record<string, keyof Runs>> = { agents: "agents", layers: "layers", optimize: "contracts", studio: "studio", names: "names", credentials: "credentials" };
const TRADE: readonly string[] = SURFACES[0].pages;
const surfaceOf = (view: string) => SURFACES.find(s => (s.pages as readonly string[]).includes(view));

// A page that the server made for a path, such as `/studio/<id>`, says in its head which part of the site it is. From there on the site is one page again, at its own place,
// and what comes after # says which part of it.
const made = document.querySelector('meta[name="solana2-route"]')?.getAttribute("content");
if (made && !location.hash && /^[\w/-]+$/.test(made)) history.replaceState(null, "", PLACE + "#/" + made);
const read = () => { const [view = "", ...rest] = location.hash.replace(/^#\/?/, "").split("/"); return { view, at: rest.join("/") }; };

/** The lens and the theme, which are the whole page's. */
function Controls() {
  return <div class="df-controls">
    <div class="df-lens" role="group" aria-label="Lens"><For each={LENSES}>{([id, name]) => <button type="button" aria-pressed={lens() === id} onClick={() => setLens(id)}>{name}</button>}</For></div>
    <label class="df-theme"><span class="unseen">Theme</span><select aria-label="Theme" onChange={e => setTheme(e.currentTarget.value as ThemePref)}>
      <For each={THEMES}>{([id, name]) => <option value={id} selected={theme() === id}>{name}</option>}</For></select></label>
  </div>;
}

/** Under the header: what the network last made final, and what this browser quotes and proves with. Every number is one that was read or measured. */
function Telemetry(p: { chain: Chain }) {
  const { chain } = p, s = () => chain.status(), plan = proverPlan();
  const batch = () => { const l = chain.state()?.batches; return l && l !== "0" ? "batch " + count(BigInt(l) - 1n) : "no batch yet"; };
  /** By whose stake the last batch is final, where producers vote on it. */
  const stake = () => { const f = s()?.producers?.final; return f?.signed && f.total ? `final by ${f.signed} of ${f.total} stake` : undefined; };
  return <div class="bn-telemetry" role="status" aria-label="Network and prover">
    <div class="bn-telemetry-inner">
      <a class="bn-metronome" href="#/node" data-link={chain.link().is}><i class="bn-pulse" data-link={chain.link().is} aria-hidden="true" />
        <Show when={chain.link().is !== "down"} fallback="No connection"><Show when={chain.network()} fallback="Connecting…">{n => <>
          <span>{n().name}</span><span>{batch()}</span>
          <Show when={s()}>{st => <><span>{st().certified_seq === null ? "none certified" : `certified ${st().certified_seq}`}</span><span>Solana slot {count(st().l1_slot)}</span>
            <span>{stake() ?? (st().settled_by === "proof" ? "settled by proof" : st().settled_by === "committee" ? "settled by committee" : "")}</span></>}</Show></>}</Show></Show></a>
      <span class="bn-prover-strip" data-phase={proverPhase()}>
        <span title="What a proof runs on in this browser">{provesOn(lastProof() ?? plan)}</span>
        <For each={PROVER_STAGES}>{(stage, i) => <><Show when={i() > 0}><span aria-hidden="true">→</span></Show><span class="bn-phase" data-active={proverPhase() === "proving"}>{stage}</span></>}</For>
        <Show when={proverPhase() === "proving"} fallback={<Show when={lastProof()?.ms}>{ms => <span>last proof {ms() < 1000 ? ms().toFixed(0) + " ms" : (ms() / 1000).toFixed(1) + " s"}</span>}</Show>}><span>proving…</span></Show>
        <Show when={lastQuoteMs()}>{ms => <span class="bn-quote-pill" title="How long the last quote took in this browser">quote {ms().toFixed(3)} ms</span>}</Show>
      </span>
    </div>
  </div>;
}

function App() {
  const chain = createChain(), session = createSession(chain), [route, setRoute] = createSignal(read());
  /** An address that no page has. */
  const nowhere = () => NAMES[route().view] === undefined;
  const view = () => nowhere() ? "" : route().view;
  const surface = () => surfaceOf(view());
  /** What this page needs and the network does not have. */
  const lacks = () => { const need = NEEDS[view()]; return need && chain.network() && !chain.runs()[need] ? need : undefined; };
  addEventListener("hashchange", () => { setRoute(read()); scrollTo(0, 0); });
  createEffect(on(() => [chain.state(), chain.status()], () => session.moved()));
  // Whoever has been here before finds their wallet open.
  createEffect(on(() => chain.network()?.vault, v => { if (v) void session.resume(); }));
  // A page of the documentation has a title of its own.
  createEffect(() => { if (view() !== "docs") document.title = (nowhere() ? "No such page" : NAMES[view()]) + " - Solana²"; });
  const open = doing(() => session.start("new"));
  return <>
    <a class="skip" href="#main" onClick={e => { e.preventDefault(); document.getElementById("main")!.focus(); }}>Skip to content</a>
    <header class="top">
      <div class="top-inner">
        <a class="brand" href="#/"><img src="solana2.svg" width="28" height="28" alt="" /><span>Solana²</span></a>
        <nav aria-label="Main"><For each={SURFACES}>{s => <a href={"#/" + s.pages[0]} aria-current={!nowhere() && surface() === s ? "page" : undefined}>{s.name}</a>}</For></nav>
        <Controls />
        <Show when={session.me()} fallback={<Show when={chain.network()?.oneTime === false} fallback={<Show when={chain.network() && view() !== "wallet" && !session.opening()}><a class="button primary" href="#/wallet">Open wallet</a></Show>}>
          <button type="button" class="primary top-btn" disabled={open.state().is === "busy"} onClick={() => void open.start()}>Open wallet</button></Show>}>
          {me => <a class="button pill" href="#/keys" title={me().address} aria-label="Your wallet">{session.hasExtension() ? "Cipherclerk " : ""}<i aria-hidden="true" />{short(me().address, 4, 4)}</a>}</Show>
      </div>
    </header>
    <Telemetry chain={chain} />
    <main id="main" tabindex="-1" data-surface={surface()?.name}>
      <Outcome of={open} />
      <Show when={missing()}><p class="banner" role="alert">A part of this page did not load, because the server did not answer. It is asked for again. If nothing happens, reload the page.</p></Show>
      <Show when={chain.link().is === "down" && chain.state()}><p class="banner" role="status">The network does not answer at the moment. This page keeps trying, and shows what it read last.</p></Show>
      <Show when={session.elsewhere()}>{name => <p class="banner" role="alert">Your wallet is set to {name()}, and this page reads {chain.network()?.name}. Open the wallet, choose “Another node”, and enter {chain.url()}.</p>}</Show>
      <Show when={chain.restarted()}><div class="banner news" role="status">{chain.network()?.name} has a new vault since you were here. What you had under the old one, balances, names and pieces, is not on it. Your wallet is still in this browser. <button type="button" class="text" onClick={() => chain.arrived()}>All right</button></div></Show>
      <Show when={chain.status()?.vault?.frozen}><p class="banner" role="alert">This vault is closed for good, because no batch settled for too long. Nothing more can be sent here. {chain.network()?.oneTime ? <>Your account still has what the last settled batch says, but this wallet cannot take it out to Solana yet. Keep your wallet or its recovery code.</> : <>An account under a Solana or Ed25519 key can leave for Solana as the last settled batch has it, with the command <code>solana-squared escape</code>.</>} <a href="#/docs/architecture">What leaves, and how</a></p></Show>
      <Show when={!nowhere() && surface() && surface()!.pages.length > 1 && surface() !== SURFACES[0]}>
        <nav class="subnav" aria-label={surface()!.name}><For each={surface()!.pages}>{id => <a href={"#/" + id} aria-current={view() === id ? "page" : undefined}>{NAMES[id]}</a>}</For></nav></Show>
      <Switch>
        <Match when={nowhere()}><h1>There is no such page</h1><p class="lead">The site has changed, or part of the address is missing. The header has every surface.</p></Match>
        <Match when={view() === "gate"}><Gate /></Match>
        <Match when={view() === "node"}><NodePage chain={chain} /></Match>
        <Match when={view() === "docs"}><Docs at={route().at} /></Match>
        <Match when={view() === "interchain"}><Interchain at={route().at} chain={chain} session={session} /></Match>
        <Match when={TRADE.includes(view())}><TradeCash chain={chain} session={session} subView={view()} /></Match>
        <Match when={view() === "studio" && chain.network() && /^\d+\/./.test(route().at)}><Tagged chain={chain} tag={route().at.split("/")[1]}><Show when={chain.state()} fallback={<Offline chain={chain} />}><Studio chain={chain} session={session} at={route().at} /></Show></Tagged></Match>
        <Match when={lacks()}><h1>{NAMES[view()]}</h1><p class="empty" role="status">{chain.network()?.name} does not run this part.</p></Match>
        <Match when={view() === "optimize"}><Optimize chain={chain} session={session} at={route().at} /></Match>
        <Match when={view() === "agents"}><Agents chain={chain} session={session} at={route().at} /></Match>
        <Match when={view() === "credentials"}><Credentials chain={chain} session={session} /></Match>
        <Match when={!chain.state()}><Offline chain={chain} /></Match>
        <Match when={view() === "keys"}><Keys chain={chain} session={session} /></Match>
        <Match when={view() === "take" && route().at}>{at => <Tagged chain={chain} tag={at().split("/")[1]}><Take chain={chain} session={session} seed={at().split("/")[0]!} /></Tagged>}</Match>
        <Match when={view() === "ask" && route().at}>{at => <Tagged chain={chain} tag={at().split("/")[2]}><Ask chain={chain} session={session} at={at()} /></Tagged>}</Match>
        <Match when={view() === "layers"}><h1>Networks on this network</h1><Layers chain={chain} /></Match>
        <Match when={view() === "studio"}><Studio chain={chain} session={session} at={route().at} /></Match>
        <Match when={view() === "names"}><Names chain={chain} session={session} /></Match>
        <Match when={view() === "ledger"}><Ledger chain={chain} session={session} at={route().at} /></Match>
        <Match when={view() === "build"}><Build chain={chain} session={session} /></Match>
        <Match when={view() === "about"}><About chain={chain} /></Match>
        <Match when={true}><Offline chain={chain} /></Match>
      </Switch>
    </main>
    <Toasts chain={chain} session={session} />
    <footer><a href="#/docs">Documentation</a><a href="https://github.com/emberian/dregg-winter-workshop" target="_blank" rel="noopener">Source code</a></footer>
  </>;
}
render(() => <App />, document.getElementById("app")!);
