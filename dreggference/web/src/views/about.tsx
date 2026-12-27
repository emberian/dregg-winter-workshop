// SPDX-License-Identifier: AGPL-3.0-or-later
// Settlement and trust follow docs/guide/{architecture,provers,ledgers,user-manual}. The node and the explorer supply the current vault's figures.
import { Match, Show, Switch, createResource } from "solid-js";
import type { Chain, Runs } from "../chain";
import { type Home, type Vault, apart, live } from "../explorer";
import { base58, count, short, size, sol, some } from "../format";
import { directory, objectHref } from "../objects";
import { Copy, type Fact, Facts, Panel } from "../ui";
import { Seen, onDevnet } from "./links";

function LatestBatch(p: { chain: Chain }) {
  const seq = () => p.chain.status()?.vault?.seq;
  const [checked] = createResource(() => seq() || undefined, n => p.chain.batch(n - 1));
  const batch = () => checked.error ? undefined : checked.latest;
  const index = live<Home>(p.chain, () => seq() ? "" : undefined);
  const row = () => index.value()?.newest.find(b => b.seq + 1 === seq());
  const proof = () => { const s = row()?.settled; return s?.by === "proof" ? s : undefined; };
  return <Show when={seq()}>{n => <Panel title="Latest settled batch" side={<a href={"#/network/batch/" + (n() - 1)}>Batch {count(n() - 1)}</a>}>
    <Show when={batch()?.seq === n() - 1 ? batch() : undefined} fallback={<Show when={checked.error} fallback={<p class="empty" role="status">Checking the batch…</p>}>
      <p class="note" role="status">This browser couldn’t verify the batch header. <a href="#/network/node">Check the node</a></p>
    </Show>}>{b => <Facts of={[
      ["Previous root", <Copy text={b().header.prevState} what="the previous state root" head={12} tail={0} />],
      ["New root", <Copy text={b().header.postState} what="the new state root" head={12} tail={0} />],
    ]} />}</Show>
    <Show when={proof()}>{s => <Facts of={[
      ...(s().seq > s().first ? [["Batches in proof", count(s().first) + " to " + count(s().seq)]] as Fact[] : []),
      ["Proof size", size(s().proof_bytes)],
      ["On Solana", some(s().transactions, "transaction")],
      ["Compute units", count(s().units)],
      ["Fees", sol(BigInt(s().fees))],
      ...(row()?.made_slot != null ? [["Time to settle", apart(row()!.made_slot!, s().slot, index.value()!.slot_ms)]] as Fact[] : []),
    ]} />}</Show>
  </Panel>}</Show>;
}

function Standing(p: { chain: Chain; need: keyof Runs; hash: string; there: string }) {
  return <Show when={p.chain.runs()[p.need]} fallback={<span class="standing">{p.there} <small>Unavailable on this network.</small></span>}>
    <a href={p.hash}>{p.there}</a>
  </Show>;
}

export function About(p: { chain: Chain }) {
  const { chain } = p, vault = () => chain.status()?.vault;
  const app = (kind: "agent" | "contract" | "child") => {
    const matches = directory(chain).all().filter(t => t.kind === kind);
    return matches.length === 1 ? objectHref(matches[0]!) : "#/apps";
  };
  const record = live<Vault>(chain, () => "/vault");
  const details = () => { const v = record.value(); return v?.read ? v : undefined; };
  const mode = () => details()?.settles_by ?? chain.status()?.settled_by;
  const members = () => details()?.committee;
  const key = (hex: string, name: string) => onDevnet(chain) ? <Seen chain={chain} of={base58(hex)} is="address"><span class="mono" title={base58(hex)}>{short(base58(hex))}</span></Seen> : <Copy text={base58(hex)} what={name} />;
  return <>
    <h1>How Solana² works</h1>
    <div class="columns">
      <article class="text wide">
        <p class="lead">Solana² groups payments into batches and runs them off Solana. A vault on Solana holds the SOL and records one fingerprint of all accounts and balances, called the state root.</p>
        <h2>How a payment settles<Show when={chain.network()}>{n => <> on {n().name}</>}</Show></h2>
        <p>Your wallet signs the payment. {!chain.status() ? "The sequencer or a producer" : chain.producers() ? "A producer selected by stake" : "The sequencer"} chooses which payments go into a batch. The vault checks the order of batches and that no more SOL leaves than came in.</p>
        <Switch fallback={<p>Depending on the vault, Solana verifies a proof, relies on a quorum’s signatures, or runs the actions itself. <a href="#/docs/architecture/two-kinds-of-vault">Compare settlement methods</a></p>}>
          <Match when={mode() === "proof"}><p><strong>The vault checks a proof and signatures.</strong> The proof shows that applying the ledger rules to the previous state gives the new root. Even if a quorum signs an invalid batch, the vault rejects it.</p></Match>
          <Match when={mode() === "committee"}><p><strong>The vault relies on signatures.</strong> {chain.producers() ? "Producers with more than two thirds of the stake" : members() ? `${members()!.quorum} of ${members()!.size} committee members` : "Committee members"} must certify the result. The vault accepts their word for the payments. A dishonest quorum could spend from your account.</p></Match>
          <Match when={mode() === "run"}><p><strong>Solana runs the batch itself.</strong> The vault executes the actions before accepting the new root.</p></Match>
        </Switch>
        <p>Once the vault records the new root, the batch is settled. A Solana program can <a href="#/docs/build">check your balance against that root</a>.</p>

        <h2>How recursive proofs work</h2>
        <p>A prover runs a verifier on two consecutive batch proofs and produces one proof that both checks passed. Another prover can pair that proof with the next one. A vault configured for this can settle up to 64 batches by checking a single proof. <a href="#/docs/provers/when-more-batches-come-than-solana-takes-one-by-one">How batches share a proof</a></p>
        <p>A whole ledger can also occupy one account. On a network that settles by proof, the parent ledger’s proof checks the child’s proof. Even with several <a href="#/docs/ledgers">layers of ledgers</a>, Solana checks one proof.<Show when={mode() === "committee"}> Here the committee checks the child’s proof instead.</Show></p>

        <h2>What you still trust</h2>
        <ul>
          <li><strong>Inclusion.</strong> Whoever makes a batch can omit your payment. While other batches keep settling, you can’t force a withdrawal.<Show when={chain.producers()}> If a third of the stake stops voting, finality stops too. <a href="#/docs/consensus">How producers vote</a></Show></li>
          <li><strong>Control of the vault.</strong> Whoever holds the upgrade key can replace the program and its rules. On public Devnet one operator holds this key and the keys of every node that makes or signs batches, however many there are.</li>
          <li><strong>Your wallet.</strong> You rely on your device and whoever serves the wallet code. There has been no independent audit.</li>
        </ul>

        <h2>Limits and recovery</h2>
        <details class="chapter">
          <summary>What can other people see?</summary>
          <p>A batch proof hides nothing. Public balances, amounts and addresses are visible.<Show when={chain.runs().notes}> A private note hides its owner. Pool deposits and withdrawals remain visible, and the operator can read the terms of a private order.</Show> <a href="#/docs/privacy">Privacy by action</a></p>
        </details>
        <details class="chapter">
          <summary>What if batches stop settling?</summary>
          <p>After the waiting period, anyone can freeze the vault permanently.<Show when={vault()?.wind_slots_left != null && !vault()?.frozen}> The node reports {some(vault()!.wind_slots_left!, "slot")} left if nothing settles.</Show> To recover a balance you need your account record and its path under the last settled root. The root alone is insufficient.</p>
          <p>The browser wallet can’t submit a frozen-vault exit. Check your <a href="#/you/keys">recovery options</a> before you deposit. The command-line tool supports recovery codes, but has no passkey exit. Funds in pools, order books, markets, agents and bounty contracts must return to a key account while batches still settle. <a href="#/docs/architecture/what-you-keep-when-everybody-is-gone">Recovery by account type</a></p>
        </details>
        <details class="chapter">
          <summary>What has been proved in Lean?</summary>
          <p>Lean proofs cover the batch program’s relation to the ledger rules and conservation of assets. The vault program on public Devnet is written in Rust, and no theorem is about it. No single theorem connects an accepted proof all the way to a run of the program. The web wallet and the nodes are outside those proofs too. <a href="#/docs/architecture/what-is-proved">Theorems and assumptions</a></p>
          <p>The <a href="#/docs/monitoring/what-it-costs">Devnet measurements</a> put a batch at {"about 60 million"} compute units. An experimental verifier checked a second proof of verification in 2.53 million units for 28 actions on a test machine. The deployed program has no instruction for this <a href="#/docs/architecture/the-last-proof">last proof</a>.</p>
        </details>
      </article>
      <aside class="stack">
        <Show when={chain.network()} fallback={<p class="empty" role="status">
          <a href="#/network/node">Connect to a node</a> to see its settlement method and latest batch.
        </p>}>{network => <>
          <Panel title={network().name} side={<a href="#/network/vault">View vault</a>}>
            <Show when={onDevnet(chain) || network().name === "Playground"}>
              <p class="note">{onDevnet(chain) ? "Solana Devnet uses test SOL with no monetary value." : "The operator runs Solana locally. The SOL here is for testing and balances can disappear on restart."}</p>
            </Show>
            <Facts of={[
              ["Settlement", mode() === "proof" ? "Proof and signatures" : mode() === "run" ? "Execution on Solana" : mode() === "committee" ? "Quorum signatures" : "Unknown"],
              ["Vault", key(network().vault, "vault address")], ["Program", key(network().bridge, "program address")],
              ...(vault() ? [["Vault balance", sol(vault()!.held_lamports)], ["Batches settled", count(vault()!.seq)]] as Fact[] : []),
            ]} />
          </Panel>
          <LatestBatch chain={chain} />
          <Panel title="Explore this network">
            <nav class="guide-links" aria-label="Network features">
              <a href="#/you/pay">Send a payment</a>
              <a href="#/network/accounts">Browse accounts</a>
              <Standing chain={chain} need="layers" hash={app("child")} there="Move a program account between ledgers" />
              <Standing chain={chain} need="markets" hash="#/markets" there="Trade on a market" />
              <Standing chain={chain} need="agents" hash={app("agent")} there="Write to an agent" />
              <Standing chain={chain} need="contracts" hash={app("contract")} there="Find a bounty" />
              <Standing chain={chain} need="studio" hash="#/apps/studio" there="Create a piece in Studio" />
              <Standing chain={chain} need="names" hash="#/apps/names" there="Register a name" />
            </nav>
          </Panel>
        </>}</Show>
        <nav class="guide-links" aria-label="Further reading">
          <a href="#/docs/architecture">Architecture and trust</a>
          <a href="https://github.com/emberian/dregg-winter-workshop/blob/main/panzk/docs/SOLANA_SQUARED.md" target="_blank" rel="noopener">Protocol specification</a>
        </nav>
      </aside>
    </div>
  </>;
}
