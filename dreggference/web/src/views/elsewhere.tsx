// SPDX-License-Identifier: AGPL-3.0-or-later
// What another network of this site has and this one does not.
import { type JSX, Show } from "solid-js";
import type { Chain, Runs } from "../chain";

/** What each is, and what a network needs for it. */
const IS: Record<keyof Runs, string> = {
  notes: "Private notes are in a pool, and this network has none.",
  markets: "A network has markets from its first batch, and its committee checks their orders.",
  agents: "An agent's moves are checked by a network's committee.",
  proved: "Solana checks a proof of each batch.",
  contracts: "A contract that takes improvements from strangers is checked by a network's committee.",
  names: "Names are in a directory that a network keeps, and this one keeps none yet.",
  studio: "Pieces are in a collection that a network keeps, and this one keeps none yet.",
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
