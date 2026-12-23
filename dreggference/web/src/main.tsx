// SPDX-License-Identifier: AGPL-3.0-or-later
// Solana² in a browser: private cash or payments by proof, whichever the network has, accounts that cross to Solana and back, the ledger, and the gate
// that a model's receipt opens.
import { For, Match, Show, Switch, createEffect, createSignal, on } from "solid-js";
import { render } from "solid-js/web";
import { type Chain, createChain } from "./chain";
import { count, short } from "./format";
import { createSession } from "./session";
import { doing } from "./ui";
import { Cash } from "./views/cash";
import { Crossing } from "./views/crossing";
import { Gate } from "./views/gate";
import { Ledger } from "./views/ledger";
import { NodePage, Offline } from "./views/node";
import { Pay, Take } from "./views/pay";

const ALL = { cash: "Cash", pay: "Pay", take: "A payment", crossing: "Crossing", ledger: "Ledger", gate: "AI gate" };
/** A ledger that Solana checks by a proof has accounts under one-time keys, and no pool and no notes. */
const views = (chain: Chain) => [chain.network()?.oneTime ? "pay" : "cash", "crossing", "ledger", "gate"] as const;
const read = () => { const [view = "", ...rest] = location.hash.replace(/^#\/?/, "").split("/"); return { view, at: rest.join("/") }; };

function App() {
  const chain = createChain(), session = createSession(chain), [route, setRoute] = createSignal(read());
  const view = () => route().view || views(chain)[0];
  addEventListener("hashchange", () => { setRoute(read()); scrollTo(0, 0); });
  createEffect(on(() => [chain.state(), chain.status()], () => session.moved()));
  createEffect(() => { document.title = (ALL[view() as keyof typeof ALL] ?? "Node") + " · Solana²"; });
  const connect = doing(session.connect);
  const dot = () => { const l = chain.link().is; return l === "up" && chain.status()?.vault?.frozen ? "frozen" : l; };
  return <>
    <header class="top">
      <a class="brand" href="#/"><img src="/solana2.svg" width="26" height="26" alt="" />Solana²</a>
      <nav aria-label="Main"><For each={views(chain)}>{id => <a href={"#/" + id} aria-current={view() === id ? "page" : undefined}>{ALL[id]}</a>}</For></nav>
      <a class="chip" href="#/node" data-link={dot()} aria-label="Node">
        <i aria-hidden="true" /><span>{chain.link().is === "connecting" ? "Connecting" : chain.link().is === "down" ? "Offline" : chain.network()?.name}</span>
        <Show when={chain.link().is === "up" && Number(chain.state()?.batches ?? 0)}>{n => <b>batch {count(n() - 1)}</b>}</Show>
      </a>
      <Show when={session.me()} fallback={<button type="button" class="primary" disabled={!chain.network() || connect.state().is === "busy"} onClick={() => void connect.start()}>{connect.state().is === "busy" ? "In the wallet…" : "Connect wallet"}</button>}>
        {me => <button type="button" class="chip" title={me().address + ". Press to disconnect."} onClick={() => void session.disconnect()}>{short(me().address, 4, 4)}</button>}
      </Show>
    </header>
    <main>
      <Show when={connect.state().is === "failed"}><p class="banner" role="alert">{(connect.state() as { text: string }).text}</p></Show>
      <Show when={session.elsewhere()}>{name => <p class="banner" role="alert">Your wallet is pinned to {name()}, and this page reads {chain.network()?.name}. Open the wallet, choose “Another node”, and give it {chain.url()}.</p>}</Show>
      <Show when={chain.status()?.vault?.frozen}><p class="banner" role="alert">This vault is frozen for good, because its committee stopped settling. Accounts leave it for Solana by what the last settled batch has of them: <code>solana-squared escape</code>.</p></Show>
      <Switch fallback={<Show when={chain.network()?.oneTime} fallback={<Cash chain={chain} session={session} />}><Pay chain={chain} session={session} /></Show>}>
        <Match when={route().view === "gate"}><Gate /></Match>
        <Match when={route().view === "node"}><NodePage chain={chain} /></Match>
        <Match when={!chain.state()}><Offline chain={chain} /></Match>
        <Match when={route().view === "take" && route().at}>{seed => <Take chain={chain} session={session} seed={seed()} />}</Match>
        <Match when={route().view === "crossing"}><Crossing chain={chain} session={session} /></Match>
        <Match when={route().view === "ledger"}><Ledger chain={chain} at={route().at} /></Match>
      </Switch>
    </main>
    <footer><span>Test networks, test values.</span><a href="https://github.com/emberian/dregg-winter-workshop" target="_blank" rel="noopener">Source</a></footer>
  </>;
}
render(() => <App />, document.getElementById("app")!);
