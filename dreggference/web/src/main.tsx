// SPDX-License-Identifier: AGPL-3.0-or-later
// Solana² in a browser: an account that pays and is paid, SOL in from Solana and out to it, the ledger as this browser checks it, and what a developer needs.
// A network with private notes has a page for them beside the public account's.
import { For, Match, Show, Switch, createEffect, createSignal, lazy, on } from "solid-js";
import { render } from "solid-js/web";
import { type Chain, type Runs, createChain } from "./chain";
import { count, short } from "./format";
import { createSession } from "./session";
import { Outcome, doing } from "./ui";
import { Cash } from "./views/cash";
import { Crossing } from "./views/crossing";
import { Elsewhere, Playground } from "./views/elsewhere";
import { Keys } from "./views/keys";
import { Names } from "./views/names";
import { Tagged, onDevnet } from "./views/links";
import { NodePage, Offline } from "./views/node";
import { Toasts } from "./views/toasts";
import { Ask, Take } from "./views/take";
import { Wallet } from "./views/wallet";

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

/** What a page needs is fetched by who opens it. The money's pages are there from the start. */
const Docs = part(() => import("./views/docs"));
const Agents = part(() => import("./views/agents").then(m => ({ default: m.Agents })));
const Credentials = part(() => import("./views/credentials").then(m => ({ default: m.Credentials })));
const Gate = part(() => import("./views/gate").then(m => ({ default: m.Gate })));
const Layers = part(() => import("./views/layers").then(m => ({ default: m.Layers })));
const Markets = part(() => import("./views/markets").then(m => ({ default: m.Markets })));
const Optimize = part(() => import("./views/optimize").then(m => ({ default: m.Optimize })));
const Studio = part(() => import("./views/studio").then(m => ({ default: m.Studio })));
const Ledger = part(() => import("./views/ledger").then(m => ({ default: m.Ledger })));
const About = part(() => import("./views/about").then(m => ({ default: m.About })));
const Build = part(() => import("./views/build").then(m => ({ default: m.Build })));

const NAMES: Record<string, string> = { wallet: "Wallet", cash: "Swap", markets: "Markets", crossing: "Move SOL", layers: "Layers", studio: "Studio", names: "Names", ledger: "Explorer", build: "Build", about: "How it works", docs: "Docs", agents: "Agents", playground: "Playground", gate: "Withdrawals that a model approves", optimize: "Contracts", credentials: "Credentials", node: "Node", keys: "Your wallet", take: "A payment for you", ask: "A request for SOL" };
/** What a page needs its network to have. */
const NEEDS: Partial<Record<string, keyof Runs>> = { cash: "notes", crossing: "notes", markets: "markets", agents: "agents", layers: "layers", optimize: "contracts", studio: "studio", names: "names", credentials: "credentials" };
/** The pages of a network, but for the demonstrations ("layers", "gate"), whose servers play a part of it: those are at their addresses. And one that leads to what another network of this site has beside them. The money comes first: in accounts under one-time keys, in private notes, or in both. */
const views = (chain: Chain): readonly string[] => {
  const has = chain.runs(), s = chain.state(), all = [...(chain.network()?.oneTime === false ? [] : ["wallet"]), "cash", "crossing", "markets", "agents", "optimize", "studio", "names", "credentials", "playground", "ledger", "build", "about", "docs"];
  return all.filter(v => {
    if (v === "playground") return beside(chain).length > 0;
    const need = NEEDS[v];
    // Contracts are in the menu where there is one to work with. The page is there under its address either way.
    // A public account of one-time keys adds and withdraws SOL on the wallet's page. One of another kind has a page for that.
    if (v === "crossing" && chain.network()?.oneTime) return false;
    if (v === "optimize" && has.contracts && !s?.contracts?.length && !s?.cells?.length) return false;
    return !need || has[need];
  });
};
/** The pages that have a place of their own in the menu, which on a phone is a bar under the thumb. The others are behind the last place, each with what it is for. */
const FIRST = ["wallet", "cash", "markets", "crossing", "ledger", "playground"];
const FOR: Partial<Record<string, string>> = { crossing: "Between Solana and here", agents: "A balance that nobody has the key of", optimize: "Paid for a cheaper circuit", studio: "Mint a picture with its proof", names: "Be paid by a name",
  credentials: "Show that you may, and nothing else", build: "Read accounts from your program", about: "And what you trust", docs: "Guides and reference" };
const ICONS: Record<string, string> = { wallet: "M4 7h14a2 2 0 0 1 2 2v8a2 2 0 0 1-2 2H5a1 1 0 0 1-1-1V6a2 2 0 0 1 2-2h10M16 13h.01", cash: "M7 4v14M7 18l-3-3M7 18l3-3M17 20V6M17 6l-3 3M17 6l3 3", markets: "M5 20v-7M10 20V9M15 20v-5M20 20V5", crossing: "M4 9h15l-4-4M20 15H5l4 4", ledger: "M10.5 17a6.5 6.5 0 1 0 0-13 6.5 6.5 0 0 0 0 13zM15.5 15.5 20 20", playground: "M9 4h6M10 4v6L5 19a1 1 0 0 0 1 1.5h12a1 1 0 0 0 1-1.5l-5-9V4", more: "M5 12h.01M12 12h.01M19 12h.01" };
const Icon = (p: { of: string }) => <svg class="icon" viewBox="0 0 24 24" width="22" height="22" aria-hidden="true"><path d={ICONS[p.of] ?? ICONS.more!} fill="none" stroke="currentColor" stroke-width={p.of === "more" ? 3 : 1.7} stroke-linecap="round" stroke-linejoin="round" /></svg>;
/** The pages that another network of this site has and this one does not. */
const beside = (chain: Chain) => ["cash", "markets", "agents", "optimize", "studio", "names", "credentials"].filter(v => !chain.runs()[NEEDS[v]!] && chain.other(NEEDS[v]!));
// The site is one page, and what comes after # says which part of it.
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
  addEventListener("hashchange", () => { setRoute(read()); if (more) more.open = false; scrollTo(0, 0); });
  createEffect(on(() => [chain.state(), chain.status()], () => session.moved()));
  // Whoever has been here before finds their wallet open.
  createEffect(on(() => chain.network()?.vault, v => { if (v) void session.resume(); }));
  // A page of the documentation has a title of its own.
  createEffect(() => { if (view() !== "docs") document.title = (nowhere() ? "No such page" : NAMES[view()]) + " - Solana²"; });
  const pages = () => views(chain), first = () => pages().filter(v => FIRST.includes(v)), rest = () => pages().filter(v => !FIRST.includes(v));
  let more: HTMLDetailsElement | undefined;
  addEventListener("pointerdown", e => { if (more?.open && !more.contains(e.target as Node)) more.open = false; });
  addEventListener("keydown", e => { if (e.key === "Escape" && more?.open) { more.open = false; more.querySelector("summary")!.focus(); } });
  const open = doing(() => session.start("new"));
  const light = () => { const l = chain.state()?.batches; return l && l !== "0" ? "batch " + count(BigInt(l) - 1n) : "no batches yet"; };
  return <>
    <a class="skip" href="#main" onClick={e => { e.preventDefault(); document.getElementById("main")!.focus(); }}>Skip to content</a>
    <header class="top">
      <a class="brand" href="#/"><img src="solana2.svg" width="28" height="28" alt="" /><span>Solana²</span></a>
      <nav aria-label="Main"><For each={first()}>{id => <a href={"#/" + id} aria-current={view() === id && !nowhere() ? "page" : undefined}><Icon of={id} />{NAMES[id]}</a>}</For>
        <Show when={rest().length}><details class="menu" ref={more}><summary data-here={(!nowhere() && rest().includes(view())) || undefined}><Icon of="more" />More</summary>
          <div><For each={rest()}>{id => <a href={"#/" + id} aria-current={view() === id && !nowhere() ? "page" : undefined}>{NAMES[id]}<small>{FOR[id]}</small></a>}</For></div></details></Show></nav>
      <Show when={chain.networks().length > 1}><label class="which" data-link={chain.link().is}><span class="unseen">Network</span><select onChange={e => chain.go(e.currentTarget.value, "#/")}>
        <Show when={!chain.networks().some(n => n.url === chain.url())}><option selected>{chain.network()?.name ?? "Another node"}</option></Show>
        <For each={chain.networks()}>{n => <option value={n.url} selected={n.url === chain.url()}>{n.name.replace(/^Solana² /, "")}</option>}</For></select></label></Show>
      <a class="where-now" href="#/node" data-link={chain.link().is}>{chain.link().is === "connecting" ? "Connecting…" : chain.link().is === "down" ? "No connection" : <><Show when={chain.networks().length < 2}><span>{chain.network()?.name}</span></Show> <small>{light()}</small></>}</a>
      <Show when={session.me()} fallback={<Show when={chain.network()?.oneTime === false} fallback={<Show when={chain.network() && view() !== "wallet" && !session.opening()}><a class="button primary" href="#/">Open account</a></Show>}>
        <button type="button" class="primary" disabled={open.state().is === "busy"} onClick={() => void open.start()}>Open wallet</button></Show>}>
        {me => <a class="button pill" href="#/keys" title={me().address} aria-label="Your wallet"><i aria-hidden="true" />{short(me().address, 4, 4)}</a>}</Show>
    </header>
    <main id="main" tabindex="-1">
      <Outcome of={open} />
      <Show when={missing()}><p class="banner" role="alert">A part of this page did not load, because the server did not answer. It is asked for again. If nothing happens, reload the page.</p></Show>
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
        <Match when={view() === "studio" && chain.network() && /^\d+\/./.test(route().at)}><Tagged chain={chain} tag={route().at.split("/")[1]}><Show when={chain.state()} fallback={<Offline chain={chain} />}><Studio chain={chain} session={session} at={route().at} /></Show></Tagged></Match>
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
    <Toasts chain={chain} session={session} />
    <footer><a href="#/docs">Documentation</a><a href="https://github.com/emberian/dregg-winter-workshop" target="_blank" rel="noopener">Source code</a></footer>
  </>;
}
render(() => <App />, document.getElementById("app")!);
