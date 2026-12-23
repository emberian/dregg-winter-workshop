// SPDX-License-Identifier: AGPL-3.0-or-later
// What a visitor should know before they believe any of this: what Solana checks, what it takes the operator's word for, and how far things are.
import { Show, createResource } from "solid-js";
import { type Chain, checker } from "../chain";
import { about, base58, count, decimal } from "../format";
import { type Fact, Facts, Panel } from "../ui";
import { Seen } from "./links";

export function About(p: { chain: Chain }) {
  const n = () => p.chain.network()!, vault = () => p.chain.status()?.vault;
  const [committee] = createResource(() => p.chain.network()?.anchor, async a => (await checker()).call<{ committeeSize: number; quorum: number }>({ anchor: { anchor: a } }));
  return <div class="narrow text">
    <h1>What Solana checks, and what you trust</h1>
    <p>Solana² is a ledger of its own whose SOL is held by a program on Solana. Payments here are grouped into batches. For each batch the operator makes a proof that every rule was kept, and the program on Solana takes the batch only when it has checked that proof.</p>
    <p>This is a test network on Solana Devnet. Its SOL has no value. It can stop or start over at any time, and then what you hold here is gone.</p>
    <h2>Solana checks by proof</h2>
    <ul>
      <li>Every payment was signed by the key of the account that paid.</li>
      <li>No SOL was made or lost, and deposits were taken in the order they came.</li>
      <li>A withdrawal belongs to a settled batch and is paid once.</li>
    </ul>
    <p>The proof is built for 80 bits of security. It has not been audited.</p>
    <h2>You trust the operator for</h2>
    <ul>
      <li><strong>Keeping the network running.</strong> The operator decides which payments go into a batch and when. It can leave yours out, and it can stop.</li>
      <li><strong>Publishing the data.</strong> {committee() ? `${committee()!.quorum} of ${committee()!.committeeSize}` : "Most of the"} committee keys sign that each batch's data is public. The operator holds all of them, so that is one party's word.</li>
      <li><strong>The program itself.</strong> The operator can replace the program on Solana, and with it take what the vault holds.</li>
      <li><strong>This page.</strong> The page and the wallet in it are served by the operator.</li>
    </ul>
    <h2>Everybody can see</h2>
    <p>Accounts, amounts and who paid whom are public. Nothing on this network is private.</p>
    <h2>How long things take</h2>
    <p>A payment is done here in a few seconds. Solana settles its batch in {about(p.chain.settles((vault()?.seq ?? 0)).seconds)}, one batch after another, so a queue of batches takes longer. A withdrawal is paid after that.</p>
    <Panel title="On Solana Devnet"><Facts of={[["Vault", <Seen chain={p.chain} of={base58(n().vault)} is="address"><span class="mono">{base58(n().vault)}</span></Seen>], ["Program", <Seen chain={p.chain} of={base58(n().bridge)} is="address"><span class="mono">{base58(n().bridge)}</span></Seen>],
      ...(vault() ? [["Held in the vault", decimal(BigInt(vault()!.held_lamports), 9) + " SOL"], ["Batches settled", count(vault()!.seq)]] as Fact[] : [])]} /></Panel>
    <Show when={vault()?.wind_slots_left != null}><p class="fine">If no batch settles for about a month, anybody may close the vault for good, and accounts leave it by the last settled batch.</p></Show>
  </div>;
}
