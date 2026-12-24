// SPDX-License-Identifier: AGPL-3.0-or-later
// What another network of this site has and this one does not.
import { For, type JSX, Show } from "solid-js";
import type { Chain, Runs } from "../chain";
import { Panel } from "../ui";

/** What each is, and what a network needs for it. */
const IS: Record<keyof Runs, string> = {
  notes: "Private notes are in a pool, and this network has none.",
  markets: "A network has markets from its first batch, and its committee checks their orders.",
  agents: "An agent's moves are checked by a network's committee.",
  proved: "Solana checks a proof of each batch.",
  contracts: "A contract that takes improvements from strangers is checked by a network's committee.",
  names: "Names are in a directory that a network keeps, and this one keeps none yet.",
  studio: "Pieces are in a collection that a network keeps, and this one keeps none yet.",
  credentials: "A network that takes credentials names their issuer in its first batch.",
  layers: "A network below another one settles in it as Solana² settles on Solana.",
};

/** A button to the network of this site that has `need`, with the page or part of it that is asked for there. */
export const Go = (p: { chain: Chain; need: keyof Runs; hash?: string; children?: JSX.Element }) => <Show when={p.chain.other(p.need)}>{to =>
  <button type="button" class="text" onClick={() => p.chain.go(to().url, p.hash)}>{p.children ?? <>Open it on {to().name}</>}</button>}</Show>;

export function Elsewhere(p: { chain: Chain; name: string; need: keyof Runs }) {
  return <>
    <h1>{p.name}</h1>
    <p class="lead">{IS[p.need]}</p>
    <Show when={p.chain.other(p.need)} fallback={<p class="lead">{p.chain.network()?.name} does not have this. <a href="#/node">Read another node</a>, or <a href="#/docs/localnet">run a network that does</a>.</p>}>{to => <>
      <p class="lead">{p.chain.network()?.name} does not have this, and {to().name} does. The two are separate networks: your account and balance here are not there.</p>
      <p><button type="button" class="primary" onClick={() => p.chain.go(to().url)}>Go to {to().name}</button></p></>}</Show>
  </>;
}

/** What a visitor does with each. */
const DOES: Partial<Record<keyof Runs, string>> = {
  notes: "Hold SOL and test dollars in notes that only your wallet can read, swap them, and pay somebody privately.",
  markets: "Order a bundle of goods that clears at one price, trade in a concentrated pool, or leave an order in a book.",
  agents: "Give an agent a balance that nobody has the key of, and see what it decides.",
  layers: "Send a program's account from Solana into a network inside a network, and bring it home.",
  contracts: "Offer a contract a cheaper circuit. If the proof holds, it switches over and pays you.",
  studio: "Draw a picture from a secret, and mint it with a proof that a public program drew it.",
  credentials: "Show that you are old enough, once a day or once a poll, and nothing else about you.",
  names: "Take a name for your account, and look others up without telling the network whom.",
};

/** The other network of this site, for whoever is on the one that has less. */
export function Playground(p: { chain: Chain; pages: readonly (readonly [page: string, name: string, need: keyof Runs])[] }) {
  const to = () => p.chain.networks().find(n => n.url !== p.chain.url());
  return <>
    <h1>{p.pages.length ? to()!.name : "You are on " + p.chain.network()?.name}</h1>
    <Show when={p.pages.length} fallback={<p class="lead">Its pages are in the menu.</p>}>
      <p class="lead">{to()!.name} is a second network of this site, with the parts that {p.chain.network()?.name} does not run yet. Your wallet is the same there and your balance is not: you get test money to begin with.</p>
      <div class="columns"><For each={p.pages}>{([page, name, need]) => <Panel title={name}><p class="fine">{DOES[need]}</p><p><button type="button" onClick={() => p.chain.go(p.chain.other(need)!.url, "#/" + page)}>Open {name}</button></p></Panel>}</For></div>
      <p class="notice">Its Solana is a runtime of ours and not Devnet, its SOL and tokens are made up, and it begins anew when it restarts. Its batches settle by the signatures of a committee that one operator runs.<Show when={p.chain.runs().proved}> On {p.chain.network()?.name}, Solana checks a proof of each batch instead.</Show></p>
    </Show>
  </>;
}
