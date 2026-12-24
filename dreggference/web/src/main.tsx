// SPDX-License-Identifier: AGPL-3.0-or-later
// Solana² in a browser: an account that pays and is paid, SOL in from Solana and out to it, the ledger as this browser checks it, and what a developer needs.
// A network with a shielded pool has private notes and accounts that cross in place of the wallet's page.
import { For, Match, Show, Switch, createEffect, createSignal, lazy, on } from "solid-js";
import { render } from "solid-js/web";
import { type Chain, createChain } from "./chain";
import { count, short } from "./format";
import { createSession } from "./session";
import { Outcome, doing } from "./ui";
import { About } from "./views/about";
import { Build } from "./views/build";
import { Cash } from "./views/cash";
import { Crossing } from "./views/crossing";
import { Gate } from "./views/gate";
import { Ledger } from "./views/ledger";
import { NodePage, Offline } from "./views/node";
import { Optimize } from "./views/optimize";
import { Ask, Take } from "./views/take";
import { Wallet } from "./views/wallet";

/** The text of the documentation is fetched by who reads it. */
const Docs = lazy(() => import("./views/docs"));

const NAMES: Record<string, string> = { wallet: "Wallet", cash: "Private balance", crossing: "Move SOL", ledger: "Explorer", build: "Build", about: "How it works", docs: "Docs", gate: "Withdrawals that a model approves", optimize: "Contracts", node: "Node", take: "A payment for you", ask: "A request for SOL" };
/** A ledger that Solana checks by a proof has accounts under one-time keys, and no pool and no notes. */
const views = (chain: Chain): readonly string[] => {
  const all = chain.network()?.oneTime === false ? ["cash", "crossing", "ledger", "optimize", "build", "about", "docs"] : ["wallet", "ledger", "optimize", "build", "about", "docs"];
  // Contracts are in the menu where there is one to work with. The page is there under its address either way.
  return chain.state()?.contracts?.length || chain.state()?.cells?.length ? all : all.filter(v => v !== "optimize");
};
const read = () => { const [view = "", ...rest] = location.hash.replace(/^#\/?/, "").split("/"); return { view, at: rest.join("/") }; };

function App() {
  const chain = createChain(), session = createSession(chain), [route, setRoute] = createSignal(read());
  const view = () => NAMES[route().view] ? route().view : views(chain)[0]!;
  addEventListener("hashchange", () => { setRoute(read()); scrollTo(0, 0); });
  createEffect(on(() => [chain.state(), chain.status()], () => session.moved()));
  // Whoever has been here before finds their wallet open.
  createEffect(on(() => chain.network()?.vault, v => { if (v) void session.resume(); }));
  // A page of the documentation has a title of its own.
  createEffect(() => { if (view() !== "docs") document.title = NAMES[view()] + " - Solana²"; });
  const open = doing(() => session.start("new"));
  const light = () => { const l = chain.state()?.batches; return l && l !== "0" ? "batch " + count(BigInt(l) - 1n) : "no batches yet"; };
  return <>
    <a class="skip" href="#main" onClick={e => { e.preventDefault(); document.getElementById("main")!.focus(); }}>Skip to content</a>
    <header class="top">
      <a class="brand" href="#/"><img src="/solana2.svg" width="26" height="26" alt="" />Solana²</a>
      <nav aria-label="Main"><For each={views(chain)}>{id => <a href={"#/" + id} aria-current={view() === id ? "page" : undefined}>{NAMES[id]}</a>}</For></nav>
      <a class="where-now" href="#/node" data-link={chain.link().is}>{chain.link().is === "connecting" ? "Connecting…" : chain.link().is === "down" ? "No connection" : <><span>{chain.network()?.name}</span> <small>{light()}</small></>}</a>
      <Show when={chain.network()?.oneTime === false}><Show when={session.me()} fallback={<button type="button" class="primary" disabled={open.state().is === "busy"} onClick={() => void open.start()}>Open wallet</button>}>
        {me => <button type="button" title={me().address} onClick={() => void session.disconnect()}>Sign out {short(me().address, 4, 4)}</button>}</Show></Show>
    </header>
    <main id="main" tabindex="-1">
      <Outcome of={open} />
      <Show when={chain.link().is === "down" && chain.state()}><p class="banner" role="status">The network does not answer at the moment. This page keeps trying, and shows what it read last.</p></Show>
      <Show when={session.elsewhere()}>{name => <p class="banner" role="alert">Your wallet is set to {name()}, and this page reads {chain.network()?.name}. Open the wallet, choose “Another node”, and enter {chain.url()}.</p>}</Show>
      <Show when={chain.status()?.vault?.frozen}><p class="banner" role="alert">This vault is closed for good, because no batch settled for too long. Nothing more can be sent here. Accounts can leave for Solana as the last settled batch has them, with the command <code>solana-squared escape</code>.</p></Show>
      <Switch>
        <Match when={view() === "gate"}><Gate /></Match>
        <Match when={view() === "node"}><NodePage chain={chain} /></Match>
        <Match when={view() === "docs"}><Docs at={route().at} /></Match>
        <Match when={!chain.state()}><Offline chain={chain} /></Match>
        <Match when={view() === "take" && route().at}>{seed => <Take chain={chain} session={session} seed={seed()} />}</Match>
        <Match when={view() === "ask" && route().at}>{at => <Ask chain={chain} session={session} at={at()} />}</Match>
        <Match when={view() === "optimize"}><Optimize chain={chain} session={session} at={route().at} /></Match>
        <Match when={view() === "crossing"}><Crossing chain={chain} session={session} /></Match>
        <Match when={view() === "ledger"}><Ledger chain={chain} at={route().at} /></Match>
        <Match when={view() === "build"}><Build chain={chain} session={session} /></Match>
        <Match when={view() === "about"}><About chain={chain} /></Match>
        <Match when={view() === "cash"}><Cash chain={chain} session={session} /></Match>
        <Match when={true}><Wallet chain={chain} session={session} /></Match>
      </Switch>
    </main>
    <footer><a href="#/docs">Documentation</a><a href="https://github.com/emberian/dregg-winter-workshop" target="_blank" rel="noopener">Source code</a></footer>
  </>;
}
render(() => <App />, document.getElementById("app")!);
