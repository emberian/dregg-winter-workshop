// SPDX-License-Identifier: AGPL-3.0-or-later
import { For, Match, Show, Switch, createEffect, createSignal, lazy, on } from "solid-js";
import { render } from "solid-js/web";
import { type Chain, PLACE, type Runs, createChain } from "./chain";
import { count, short } from "./format";
import { LENSES, THEMES, type ThemePref, lastProof, lens, proverPhase, provesOn, setLens, setTheme, theme } from "./lens";
import { createSession } from "./session";
import { Choice, Outcome, Sheet, doing } from "./ui";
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

const TRADE: readonly string[] = ["cash", "markets", "claims", "wallet", "crossing", "interchain"];
const PRIMARY = ["", "ledger", "studio", "optimize", "docs"];
const MENU = [TRADE, ["ledger", "studio", "optimize", "names", "agents", "credentials"], ["node", "about", "docs", "build", "layers", "keys"]];
const NAMES: Record<string, string> = { "": "Trade", wallet: "Wallet", cash: "Swap", markets: "Markets", claims: "Claims", crossing: "Move SOL", interchain: "Interchain", optimize: "Bounties", credentials: "Credentials", agents: "Agents",
  names: "Names", studio: "Studio", ledger: "Explorer", node: "Node", docs: "Docs", build: "Build", about: "How it works", layers: "Layers", gate: "Withdrawals that a model approves", keys: "Wallet keys", take: "A payment for you", ask: "A request for SOL" };
/** What a page needs its network to have. Trading and cash say for themselves what is not there. */
const NEEDS: Partial<Record<string, keyof Runs>> = { agents: "agents", layers: "layers", optimize: "contracts", studio: "studio", names: "names" };
// A page that the server made for a path, such as `/studio/<id>`, says in its head which part of the site it is. From there on the site is one page again, at its own place,
// and what comes after # says which part of it.
const made = document.querySelector('meta[name="solana2-route"]')?.getAttribute("content");
if (made && !location.hash && /^[\w/-]+$/.test(made)) history.replaceState(null, "", PLACE + "#/" + made);
const read = () => { const [view = "", ...rest] = location.hash.replace(/^#\/?/, "").split("/"); return { view, at: rest.join("/") }; };

function Menu(p: { current: string; chain: Chain }) {
  const [open, setOpen] = createSignal(false);
  return <>
    <button class="menu-trigger" type="button" aria-label="Menu" aria-haspopup="dialog" aria-expanded={open()} onClick={() => setOpen(true)}>
      <svg viewBox="0 0 20 20" width="20" height="20" aria-hidden="true"><path d="M2 5h16M2 10h16M2 15h16" stroke="currentColor" stroke-width="1.6" /></svg>
    </button>
    <Sheet open={open()} close={() => setOpen(false)} title="Menu">
      <nav class="directory" aria-label="All pages">
        <For each={MENU}>{pages => <div><For each={pages}>{id =>
          <a href={"#/" + id} aria-current={id === p.current ? "page" : undefined} onClick={() => setOpen(false)}>{NAMES[id]}</a>
        }</For></div>}</For>
      </nav>
      <div class="preferences">
        <label>Theme<select aria-label="Theme" onChange={e => setTheme(e.currentTarget.value as ThemePref)}>
          <For each={THEMES}>{([id, name]) => <option value={id} selected={theme() === id}>{name}</option>}</For>
        </select></label>
        <span>Lens</span>
        <Choice name="Lens" of={LENSES} value={lens()} set={setLens} />
        <Show when={lastProof()}>{proof => <small>Last proof on this device took {(proof().ms / 1000).toFixed(2)} s using {provesOn(proof())}.</small>}</Show>
        <Show when={p.chain.status()}>{s => <small>Solana slot {count(s().l1_slot)}{s().certified_seq !== null && `, certified batch ${s().certified_seq}`}</small>}</Show>
      </div>
    </Sheet>
  </>;
}

function Network(p: { chain: Chain }) {
  const batch = () => p.chain.state()?.batches;
  return <a class="network" href="#/node" data-link={p.chain.link().is}>
    <Show when={p.chain.link().is !== "down"} fallback="Offline">
      <Show when={p.chain.network()} fallback="Connecting…">{n => <>
        <span>{n().name}</span>
        <Show when={batch() && batch() !== "0"}><span>Batch {count(BigInt(batch()!) - 1n)}</span></Show>
      </>}</Show>
    </Show>
  </a>;
}

function App() {
  const chain = createChain(), session = createSession(chain), [route, setRoute] = createSignal(read());
  /** An address that no page has. */
  const nowhere = () => NAMES[route().view] === undefined;
  const view = () => nowhere() ? "" : route().view;
  const current = () => view() || (chain.network()?.oneTime && (!chain.runs().notes || !chain.state()?.pool) ? "wallet" : "cash");
  const trading = () => !nowhere() && TRADE.includes(current());
  /** What this page needs and the network does not have. */
  const lacks = () => { const need = NEEDS[view()]; return need && chain.network() && !chain.runs()[need] ? need : undefined; };
  addEventListener("hashchange", () => { setRoute(read()); scrollTo(0, 0); });
  createEffect(on(() => [chain.state(), chain.status()], () => session.moved()));
  // Whoever has been here before finds their wallet open.
  createEffect(on(() => chain.network()?.vault, v => { if (v) void session.resume(); }));
  // A page of the documentation has a title of its own.
  createEffect(() => { if (view() !== "docs") document.title = (nowhere() ? "No such page" : NAMES[current()]) + " - Solana²"; });
  const open = doing(() => session.start("new"));
  return <>
    <a class="skip" href="#main" onClick={e => { e.preventDefault(); document.getElementById("main")!.focus(); }}>Skip to content</a>
    <header class="top">
      <div class="top-inner">
        <a class="brand" href="#/"><img src="solana2.svg" width="28" height="28" alt="" /><span>Solana²</span></a>
        <nav aria-label="Main"><For each={PRIMARY}>{id =>
          <a href={"#/" + id} aria-current={(id === "" ? trading() : id === view()) ? "page" : undefined}>{NAMES[id]}</a>
        }</For></nav>
        <Network chain={chain} />
        <Show when={session.me()} fallback={<Show when={chain.network()?.oneTime === false} fallback={<Show when={chain.network() && view() !== "wallet" && !session.opening()}><a class="button primary" href="#/wallet">Open wallet</a></Show>}>
          <button type="button" class="primary top-btn" disabled={open.state().is === "busy"} onClick={() => void open.start()}>Open wallet</button></Show>}>
          {me => <a class="button account-link" href="#/keys" title={me().address} aria-label="Your wallet"><Show when={session.hasExtension()}><span>Cipherclerk</span></Show>{short(me().address, 4, 4)}</a>}</Show>
        <Menu current={current()} chain={chain} />
      </div>
    </header>
    <main id="main" tabindex="-1">
      <Show when={trading()}>
        <nav class="subnav" aria-label="Trade"><For each={TRADE}>{id =>
          <a href={"#/" + id} aria-current={current() === id ? "page" : undefined}>{NAMES[id]}</a>
        }</For></nav>
      </Show>
      <Show when={proverPhase() === "proving"}><p role="status" class="banner news">Creating a proof on this device…</p></Show>
      <Outcome of={open} />
      <Show when={missing()}><p class="banner" role="alert">A part of this page did not load, because the server did not answer. It is asked for again. If nothing happens, reload the page.</p></Show>
      <Show when={chain.link().is === "down" && chain.state()}><p class="banner" role="status">The network does not answer at the moment. This page keeps trying, and shows what it read last.</p></Show>
      <Show when={session.elsewhere()}>{name => <p class="banner" role="alert">Your wallet is set to {name()}, and this page reads {chain.network()?.name}. Open the wallet, choose “Another node”, and enter {chain.url()}.</p>}</Show>
      <Show when={chain.restarted()}><div class="banner news" role="status">{chain.network()?.name} has a new vault since you were here. What you had under the old one, balances, names and pieces, is not on it. Your wallet is still in this browser. <button type="button" class="text" onClick={() => chain.arrived()}>All right</button></div></Show>
      <Show when={chain.status()?.vault?.frozen}><p class="banner" role="alert">This vault is closed for good, because no batch settled for too long. Nothing more can be sent here. {chain.network()?.oneTime ? <>Your account still has what the last settled batch says, but this wallet cannot take it out to Solana yet. Keep your wallet or its recovery code.</> : <>An account under a Solana or Ed25519 key can leave for Solana as the last settled batch has it, with the command <code>solana-squared escape</code>.</>} <a href="#/docs/architecture">What leaves, and how</a></p></Show>
      <Switch>
        <Match when={nowhere()}><h1>There is no such page</h1><p class="lead">Check the address or <a href="#/">return to Trade</a>.</p></Match>
        <Match when={view() === "gate"}><Gate /></Match>
        <Match when={view() === "node"}><NodePage chain={chain} /></Match>
        <Match when={view() === "docs"}><Docs at={route().at} /></Match>
        <Match when={view() === "interchain"}><Interchain at={route().at} chain={chain} session={session} /></Match>
        <Match when={trading()}><TradeCash chain={chain} session={session} subView={view()} at={route().at} /></Match>
        <Match when={view() === "studio" && chain.network() && /^\d+\/./.test(route().at)}><Tagged chain={chain} tag={route().at.split("/")[1]}><Show when={chain.state()} fallback={<Offline chain={chain} />}><Studio chain={chain} session={session} at={route().at} /></Show></Tagged></Match>
        <Match when={lacks()}><h1>{NAMES[view()]}</h1><p class="empty" role="status">{chain.network()?.name} does not support {NAMES[view()]?.toLowerCase()}.</p>
          <a href="#/node">Choose another node</a></Match>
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
    <footer><nav><a href="#/about">How it works</a><a href="#/docs">Documentation</a><a href="#/build">Build</a></nav><a href="https://github.com/emberian/dregg-winter-workshop" target="_blank" rel="noopener">Source code</a></footer>
  </>;
}
render(() => <App />, document.getElementById("app")!);
