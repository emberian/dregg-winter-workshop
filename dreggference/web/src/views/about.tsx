// SPDX-License-Identifier: AGPL-3.0-or-later
// What this is, for somebody who has heard of none of it: one proof a batch that Solana checks, what proofs of proofs add, who may make them, the proof that is
// being built to make the check cheap, and what is still somebody's word. Each part says whether it runs on this network. The facts are those of
// `panzk/docs/SOLANA_SQUARED.md` and `docs/notes/last-proof.md`: change them here when they change there.
import { type JSX, Show, createResource } from "solid-js";
import { type Chain, type Checked, checker } from "../chain";
import { about, base58, count, decimal, short } from "../format";
import { type Fact, Facts, Panel } from "../ui";
import { Seen } from "./links";

const Here = () => <p class="standing">Runs on this network.</p>;
const Tested = (p: { children?: JSX.Element }) => <p class="standing">Built and tested, but not on this network. {p.children}</p>;
/** The fingerprint of a state, without the half of it that is always empty. */
const print = (root: string) => <span class="mono">{short(root.replace(/0{36}$/, ""), 8, 8)}</span>;

export function About(p: { chain: Chain }) {
  const { chain } = p, n = () => chain.network()!, vault = () => chain.status()?.vault;
  const [committee] = createResource(() => chain.network()?.anchor, async a => (await checker()).call<{ committeeSize: number; quorum: number }>({ anchor: { anchor: a } }));
  const last = () => chain.batches().find((b): b is Checked => !("error" in b) && chain.settles(b.seq).done);
  const proves = () => n().oneTime;
  return <div class="narrow text">
    <h1>How Solana² works</h1>
    <p>Solana² is a network of its own that answers to Solana. Accounts and payments are here. Solana holds the SOL, and one fingerprint of all the accounts: a short number that changes if anything in any account changes.</p>
    <p>Solana does not repeat the payments made here. It lets the fingerprint change only when it is shown a <strong>proof</strong> that everything behind the change followed the rules. A program on Solana checks that proof itself, so nobody has to be believed about the payments, not even whoever runs this network.</p>

    <h2>From a payment to a proof</h2>
    <ol>
      <li><strong>You pay.</strong> Your account's key signs, and within a few seconds the payment is in a batch with others.</li>
      <li><strong>The batch becomes one proof.</strong> It says: start from this fingerprint, apply payments that their owners signed, take in these deposits, pay out these withdrawals, make or lose no SOL, and you arrive at that fingerprint.</li>
      <li><strong>Solana checks the proof.</strong> That takes about 78 million units of computation. One Solana transaction may use 1.4 million, so the check is spread over a hundred or so. It costs the same for one payment as for a full batch.</li>
      <li><strong>The fingerprint changes.</strong> The batch is settled, and Solana can pay its withdrawals.</li>
    </ol>
    <Show when={proves()} fallback={<p class="standing">This network settles by its committee's signatures instead. Solana does not check a proof of its batches.</p>}><Here /></Show>
    <Show when={last()}>{b => <Panel title="The last batch that Solana settled"><Facts of={[["Batch", <a href={"#/ledger/" + b().seq}>{count(b().seq)}</a>], ["Fingerprint before", print(b().header.prevState)], ["Fingerprint after", print(b().header.postState)]]} /></Panel>}</Show>

    <h2>Proofs about proofs</h2>
    <p>Checking a proof is a computation like any other, so it can be proved too. And what Solana does for this network, this network can do for another.</p>
    <div class="nest" role="img" aria-label="Solana keeps a fingerprint of Solana². Solana² keeps a fingerprint of a network inside it, which can keep one of the next.">
      <div><b>Solana</b> keeps the fingerprint of
        <div><b>Solana²</b>, which can keep the fingerprint of
          <div><b>a network inside it</b>, and so on</div></div></div></div>
    <h3>A network inside the network</h3>
    <p>To Solana², an inner network is one account that holds a fingerprint and some SOL. The inner network does as much as it likes, then brings one proof to change its fingerprint. It can never take out more than its account holds.</p>
    <Tested />
    <h3>Many batches, one proof</h3>
    <p>Batches that follow each other can be proved together. Solana then does the expensive check once for all of them.</p>
    <Tested />
    <h3>One proof that has checked two others</h3>
    <p>A proof can say "I checked these two proofs, and both are good". Whoever checks it needs neither of the two, and the step can be repeated.</p>
    <Tested>This one is still too large for Solana to check.</Tested>
    <h3>Accounts that travel</h3>
    <p>An account of a Solana program can leave Solana, be used here by the very same program, and go home with what changed. While it is away, Solana keeps its place empty and locked, so it is never in two places. It can go on into an inner network and come back from there.</p>
    <Tested>Here, only SOL crosses.</Tested>

    <h2>Who can make a proof</h2>
    <p>Anybody who has a batch's data, and the data of every batch is public. A proof is worth the same whoever made it, because Solana checks the proof and not its maker. A wrong one is refused. Solana also takes a finished batch from anybody who brings it.</p>
    <p class="standing">On this network the operator makes every proof, and Solana also wants the operator's signatures on each batch. <a href="#/build">Run a prover on a network of your own</a></p>

    <h2>The last proof</h2>
    <p>The proofs here are quick to make, but not in a form that Solana checks cheaply. So we are building one more: a proof, shaped for what Solana does cheaply, that says "the batch's proof was checked, and it is good". Solana would check only that one. An unfinished version, which leaves out part of the check, took 2 million units where the same batch's own proof took 55 million.</p>
    <p class="standing">Being built. It has not carried a complete real batch, and this network does not use it.</p>

    <h2>What you still trust here</h2>
    <p>This is a test network on Solana Devnet, its SOL has no value, and one operator runs it. The proofs cover the payments. These things they do not cover:</p>
    <ul>
      <li><strong>That it keeps running.</strong> The operator decides which payments go into a batch and when. It can leave yours out, and it can stop.</li>
      <li><strong>That the data is public.</strong> Without a batch's data nobody else can continue from it. {committee() ? `${committee()!.quorum} of ${committee()!.committeeSize}` : "Most"} committee keys sign that it was published, and the operator holds all of them.</li>
      <li><strong>The program on Solana.</strong> The operator can replace it, and with it take what it holds.</li>
      <li><strong>This page.</strong> The operator serves it, and the wallet in it.</li>
      <li><strong>The code.</strong> The proofs are built for 80 bits of security, and nobody outside has audited them.</li>
    </ul>
    <p>The network can stop or start over at any time, and then what you hold here is gone.</p>

    <h2>Also good to know</h2>
    <ul>
      <Show when={proves()}><li>Accounts, amounts and who paid whom are public. A proof here shows that the rules were kept. It hides nothing.</li></Show>
      <li>A payment is done here in a few seconds. Solana settles a batch in {about(chain.settles(vault()?.seq ?? 0).seconds)}, one after another, so batches that queue take longer. Withdrawals are paid after that.</li>
      <Show when={vault()?.wind_slots_left != null}><li>If no batch settles for about a month, anybody may close the network for good, and accounts leave it for Solana as the last settled batch has them.</li></Show>
    </ul>
    <Panel title="On Solana Devnet"><Facts of={[["Vault", <Seen chain={chain} of={base58(n().vault)} is="address"><span class="mono">{base58(n().vault)}</span></Seen>], ["Program", <Seen chain={chain} of={base58(n().bridge)} is="address"><span class="mono">{base58(n().bridge)}</span></Seen>],
      ...(vault() ? [["SOL held", decimal(BigInt(vault()!.held_lamports), 9)], ["Batches settled", count(vault()!.seq)]] as Fact[] : [])]} /></Panel>
    <p><a href="https://github.com/emberian/dregg-winter-workshop/blob/main/panzk/docs/SOLANA_SQUARED.md" target="_blank" rel="noopener">The full description, with the theorems behind it</a></p>
  </div>;
}
