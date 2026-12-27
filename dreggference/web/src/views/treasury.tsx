// SPDX-License-Identifier: AGPL-3.0-or-later
import { Show } from "solid-js";
import type { ProvenContract } from "../../wallet-ext/src/node";
import { sol } from "../format";
import { Copy, Facts, Panel } from "../ui";

export function BoundContract(p: { account: ProvenContract }) {
  const c = () => p.account;
  return <>
    <Panel title={c().treasury ? "Treasury under a floor" : "Circuit bounty"}>
      <Show when={c().treasury}>{rule =>
        <p>Each payment releases {rule().flexible ? "up to" : "exactly"} <strong>{sol(rule().cap)}</strong> to the owner’s account.
          The first circuit sets this rule permanently.</p>
      }</Show>
      <Facts of={[
        ["Address", <Copy text={c().address} what="contract address" />],
        ["Owner account", <Copy text={c().owner} what="owner account" />],
        ["Principal", sol(c().principal)], ["Released", sol(c().released)],
        ["Bounty remaining", sol(c().bounty)], ["Reward per row saved", sol(c().reward)],
        ["Active verifier", c().cost + " constraint rows"],
      ]} />
      <p>A replacement must prove it accepts the same payments with fewer constraint rows.
        Its proof names the finder. Rewards come only from the bounty.</p>
      <details class="chapter">
        <summary>Verifier and proof data</summary>
        <Facts of={[
          ["First circuit", <Copy text={c().first} what="first circuit" />],
          ["Active circuit", <Copy text={c().circuit} what="active circuit" />],
          ["Payment descriptor", <Copy text={c().shapes[0]!} what="payment descriptor" />],
          ["Upgrade descriptor", <Copy text={c().shapes[1]!} what="upgrade descriptor" />],
        ]} />
      </details>
    </Panel>
    <Panel title="Submit a move">
      <p>Use <code>solana-squared treasury</code> to fund, pay or upgrade a treasury.
        To submit a proof you have already prepared, include the contract opening and the signed payment in the same transaction.</p>
      <a href="#/apps/across/new">Submit a contract proof</a>
    </Panel>
  </>;
}
