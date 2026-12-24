// SPDX-License-Identifier: AGPL-3.0-or-later
// Solana² in a browser: an account that pays and is paid, SOL in from Solana and out to it, the ledger as this browser checks it, and what a developer needs.
// A network with a shielded pool has private notes and accounts that cross in place of the wallet's page.
import { For, Match, Show, Switch, createEffect, createResource, createSignal, lazy, on } from "solid-js";
import { render } from "solid-js/web";
import { type Chain, type Runs, createChain } from "./chain";
import { count, short } from "./format";
import { createSession } from "./session";
import { Outcome, doing } from "./ui";
import { About } from "./views/about";
import { Agents } from "./views/agents";
import { Build } from "./views/build";
import { Cash } from "./views/cash";
import { Credentials } from "./views/credentials";
import { Crossing } from "./views/crossing";
import { Elsewhere, Playground } from "./views/elsewhere";
import { Gate } from "./views/gate";
import { Keys } from "./views/keys";
import { Layers } from "./views/layers";
import { Ledger } from "./views/ledger";
import { Names } from "./views/names";
import { Tagged, onDevnet } from "./views/links";
import { Markets } from "./views/markets";
import { NodePage, Offline } from "./views/node";
import { Optimize } from "./views/optimize";
import { Studio } from "./views/studio";
import { Ask, Take } from "./views/take";
import { Wallet } from "./views/wallet";

/** The text of the documentation is fetched by who reads it. */
const Docs = lazy(() => import("./views/docs"));

const NAMES: Record<string, string> = { wallet: "Wallet", cash: "Private balance", markets: "Markets", crossing: "Move SOL", layers: "Layers", studio: "Studio", names: "Names", ledger: "Explorer", build: "Build", about: "How it works", docs: "Docs", agents: "Agents", playground: "Playground", gate: "Withdrawals that a model approves", optimize: "Contracts", credentials: "Credentials", node: "Node", keys: "Your wallet", take: "A payment for you", ask: "A request for SOL" };
/** What a page needs its network to have. */
const NEEDS: Partial<Record<string, keyof Runs>> = { cash: "notes", crossing: "notes", markets: "markets", agents: "agents", layers: "layers", optimize: "contracts", studio: "studio", names: "names" };
/** The pages of a network, and one that leads to what another network of this site has beside them. The money comes first: in accounts under one-time keys, or in private notes. */
const views = (chain: Chain): readonly string[] => {
  const has = chain.runs(), s = chain.state(), all = [...(chain.network()?.oneTime === false ? [] : ["wallet"]), "cash", "crossing", "markets", "agents", "layers", "optimize", "studio", "names", "playground", "ledger", "build", "about", "docs"];
  return all.filter(v => {
    if (v === "playground") return beside(chain).length > 0;
    const need = NEEDS[v];
    // Contracts are in the menu where there is one to work with. The page is there under its address either way.
    if (v === "optimize" && has.contracts && !s?.contracts?.length && !s?.cells?.length) return false;
    return !need || has[need];
  });
};
/** The pages that another network of this site has and this one does not. */
const beside = (chain: Chain) => ["cash", "markets", "agents", "layers", "optimize", "studio", "names"].filter(v => !chain.runs()[NEEDS[v]!] && chain.other(NEEDS[v]!));
const read = () => { const [view = "", ...rest] = location.hash.replace(/^#\/?/, "").split("/"); return { view, at: rest.join("/") }; };

function App() {
  const chain = createChain(), session = createSession(chain), [route, setRoute] = createSignal(read());
  /** An address that no page has. */
  const nowhere = () => route().view !== "" && !NAMES[route().view];
  const view = () => {
    const v = NAMES[route().view] ? route().view : chain.network()?.oneTime === false ? "cash" : "wallet";
    // Each network has one of the two for its money, and a link to the other's leads there.
    return v === "wallet" && chain.network()?.oneTime === false ? "cash" : v;
  };
  /** What this page needs and the network does not have. */
  const lacks = () => { const need = NEEDS[view()]; return need && !chain.runs()[need] ? need : undefined; };
  addEventListener("hashchange", () => { setRoute(read()); scrollTo(0, 0); });
  createEffect(on(() => [chain.state(), chain.status()], () => session.moved()));
  // Whoever has been here before finds their wallet open.
  createEffect(on(() => chain.network()?.vault, v => { if (v) void session.resume(); }));
  // A page of the documentation has a title of its own.
  createEffect(() => { if (view() !== "docs") document.title = (nowhere() ? "No such page" : NAMES[view()]) + " - Solana²"; });
  // On a phone the row of pages is longer than the screen: it shows the one that is open.
  let row: HTMLElement | undefined;
  createEffect(on(() => [view(), views(chain).length], () => queueMicrotask(() => {
    const a = row?.querySelector<HTMLElement>("[aria-current]");
    if (row && a) row.scrollLeft = a.offsetLeft - row.offsetLeft - (row.clientWidth - a.offsetWidth) / 2;
  })));
  const open = doing(() => session.start("new"));
  // Not every network has an issuer of credentials.
  const [issues] = createResource(() => chain.runs().names && chain.network()?.vault, () => chain.node().credentials().then(() => true, () => false));
  const light = () => { const l = chain.state()?.batches; return l && l !== "0" ? "batch " + count(BigInt(l) - 1n) : "no batches yet"; };
  return <>
    <a class="skip" href="#main" onClick={e => { e.preventDefault(); document.getElementById("main")!.focus(); }}>Skip to content</a>
    <header class="top" classList={{ long: views(chain).length > 7 }}>
      <a class="brand" href="#/"><img src="/solana2.svg" width="26" height="26" alt="" />Solana²</a>
      <nav aria-label="Main" ref={row}><For each={issues() ? [...views(chain).slice(0, -2), "credentials", ...views(chain).slice(-2)] : views(chain)}>{id => <a href={"#/" + id} aria-current={view() === id && !nowhere() ? "page" : undefined}>{NAMES[id]}</a>}</For></nav>
      <Show when={chain.networks().length > 1}><label class="which"><span class="unseen">Network</span><select onChange={e => chain.go(e.currentTarget.value, "#/")}>
        <Show when={!chain.networks().some(n => n.url === chain.url())}><option selected>{chain.network()?.name ?? "Another node"}</option></Show>
        <For each={chain.networks()}>{n => <option value={n.url} selected={n.url === chain.url()}>{n.name}</option>}</For></select></label></Show>
      <a class="where-now" href="#/node" data-link={chain.link().is}>{chain.link().is === "connecting" ? "Connecting…" : chain.link().is === "down" ? "No connection" : <><Show when={chain.networks().length < 2}><span>{chain.network()?.name}</span></Show> <small>{light()}</small></>}</a>
      <Show when={chain.network()?.oneTime === false}><Show when={session.me()} fallback={<button type="button" class="primary" disabled={open.state().is === "busy"} onClick={() => void open.start()}>Open wallet</button>}>
        {me => <a class="button" href="#/keys" title={me().address}>Your wallet <span class="wide-only">{short(me().address, 4, 4)}</span></a>}</Show></Show>
    </header>
    <main id="main" tabindex="-1">
      <Outcome of={open} />
      <Show when={chain.link().is === "down" && chain.state()}><p class="banner" role="status">The network does not answer at the moment. This page keeps trying, and shows what it read last.</p></Show>
      <Show when={session.elsewhere()}>{name => <p class="banner" role="alert">Your wallet is set to {name()}, and this page reads {chain.network()?.name}. Open the wallet, choose “Another node”, and enter {chain.url()}.</p>}</Show>
      <Show when={chain.restarted() && chain.network()?.oneTime === false}><div class="banner news" role="status">{chain.network()!.name} began anew since you were here. What you had on it, balances, names and pieces, is gone. Your wallet is still in this browser. <button type="button" class="text" onClick={() => chain.arrived()}>All right</button></div></Show>
      <Show when={chain.status()?.vault?.frozen}><p class="banner" role="alert">This vault is closed for good, because no batch settled for too long. Nothing more can be sent here. {chain.network()?.oneTime ? <>Your account still has what the last settled batch says, but this wallet cannot take it out to Solana yet. Keep your wallet or its recovery code.</> : <>An account under a Solana or Ed25519 key can leave for Solana as the last settled batch has it, with the command <code>solana-squared escape</code>.</>} <a href="#/docs/architecture">What leaves, and how</a></p></Show>
      <Switch>
        <Match when={nowhere()}><h1>There is no such page</h1><p class="lead">The site has changed, or part of the address is missing. The menu has every page.</p></Match>
        <Match when={view() === "gate"}><Gate /></Match>
        <Match when={view() === "node"}><NodePage chain={chain} /></Match>
        <Match when={view() === "docs"}><Docs at={route().at} /></Match>
        <Match when={view() === "playground" && chain.networks().length}><Playground chain={chain} pages={beside(chain).map(v => [v, NAMES[v]!, NEEDS[v]!] as const)} /></Match>
        <Match when={chain.network() && lacks()}>{need => <Elsewhere chain={chain} name={NAMES[view()]!} need={need()} />}</Match>
        <Match when={!chain.state()}><Offline chain={chain} /></Match>
        <Match when={view() === "keys"}><Keys chain={chain} session={session} /></Match>
        <Match when={view() === "take" && route().at}>{at => <Tagged chain={chain} tag={at().split("/")[1]}><Take chain={chain} session={session} seed={at().split("/")[0]!} /></Tagged>}</Match>
        <Match when={view() === "ask" && route().at}>{at => <Tagged chain={chain} tag={at().split("/")[2]}><Ask chain={chain} session={session} at={at()} /></Tagged>}</Match>
        <Match when={view() === "optimize"}><Optimize chain={chain} session={session} at={route().at} /></Match>
        <Match when={view() === "markets"}><Markets chain={chain} session={session} /></Match>
        <Match when={view() === "agents"}><Agents chain={chain} session={session} at={route().at} /></Match>
        <Match when={view() === "layers"}><h1>Networks on this network</h1><Layers chain={chain} /></Match>
        <Match when={view() === "credentials"}><Credentials chain={chain} session={session} /></Match>
        <Match when={view() === "crossing"}><Crossing chain={chain} session={session} /></Match>
        <Match when={view() === "studio"}><Studio chain={chain} session={session} at={route().at} /></Match>
        <Match when={view() === "names"}><Names chain={chain} session={session} /></Match>
        <Match when={view() === "ledger"}><Ledger chain={chain} session={session} at={route().at} /></Match>
        <Match when={view() === "build"}><Build chain={chain} session={session} /></Match>
        <Match when={view() === "about"}><About chain={chain} /></Match>
        <Match when={view() === "cash"}><Cash chain={chain} session={session} /></Match>
        <Match when={true}><Wallet chain={chain} session={session} /></Match>
      </Switch>
      <Show when={chain.networks().length > 1 && chain.network() && !onDevnet(chain)}><p class="notice">Everything on {chain.network()!.name} is for trying out. Its Solana is a runtime of ours and not Devnet, its SOL and tokens are made up, and it begins anew when it restarts.</p></Show>
    </main>
    <footer><a href="#/docs">Documentation</a><a href="https://github.com/emberian/dregg-winter-workshop" target="_blank" rel="noopener">Source code</a></footer>
  </>;
}
render(() => <App />, document.getElementById("app")!);
