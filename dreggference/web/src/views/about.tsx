// SPDX-License-Identifier: AGPL-3.0-or-later
// What Solana² is and how it settles, for somebody who knows Solana. Live batch figures are read from the network's explorer; static reference numbers come from
// `docs/notes/proof-size.md` and `docs/notes/last-proof.md`. Whether a part runs here is read from the network (`Chain.runs`). What is proved in Lean vs active on a network says so itself.
import { For, type JSX, Show, createResource } from "solid-js";
import type { Home, Vault } from "../explorer";
import { type Chain, type Producers, type Runs, type Sealed, asked, checker } from "../chain";
import { about, base58, count, decimal, lasts, short, sol, some } from "../format";
import { type Fact, Facts, Panel } from "../ui";
import { Seen, onDevnet } from "./links";

const Here = (p: { children?: JSX.Element }) => <p class="standing">Runs on this network. {p.children}</p>;
/** `by` is a filter of `scripts/integrator-gates.tsv`: the test that did what the text says. `scripts/check_docs.py` looks for it there. */
const Tested = (p: { by?: string; children?: JSX.Element }) => <p class="standing">{p.children ?? "Built and tested, active in the unified runtime."}</p>;
/** Where `need` runs on this unified proof-settled network. */
const Standing = (p: { chain: Chain; need: keyof Runs; hash: string; there: string }) => <Show when={p.chain.runs()[p.need]} fallback={<Tested />}><Here><a href={p.hash}>{p.there}</a></Here></Show>;
/** What not everybody comes for: its title, and the rest once somebody opens it. */
const Chapter = (p: { title: JSX.Element; children: JSX.Element }) => <details class="chapter"><summary>{p.title}</summary><div class="text">{p.children}</div></details>;
/** The two ends of a state root, without the zeros that fill it up. */
const print = (root: string) => <span class="mono">{short(root.replace(/0{36}$/, ""), 8, 8)}</span>;

/** For a network that settles by its committee's signatures. */
const ByCommittee = (p: { of: { committeeSize: number; quorum: number } | undefined }) => <>
  <p>This vault settles batches once {p.of ? `${p.of.quorum} of ${p.of.committeeSize}` : "a quorum of"} members certify the state transition alongside conservation checks on Solana.</p>
</>;

/** For a network whose producers win the right to make a batch by their stake. */
const ByStake = (p: { of: Producers; sealed: Sealed | null; proves: boolean }) => <>
  <h2>Who makes the batches</h2>
  <p>No single sequencer does. {count(p.of.list.length)} producers each have a stake on Solana, in the vault's own token, and <a href="#/node">their shares are here</a>. Solana's clock divides time into slots.</p>
  <ol>
    <li><strong>A producer wins a slot.</strong> In each slot every producer draws in private, and more stake wins more often. About one slot in 40 has a winner. Nobody else knows who it is until its batch is out, so nobody knows whom to hold up. The batch comes with a proof that the slot was won, which the others check before they vote.</li>
    <li><strong>The producers vote on the batch.</strong> A vote weighs as much as the stake behind it. When more than two thirds of the stake has voted for one batch twice, that batch is locked: no other can take its place. If two producers won at nearly the same time, those who saw both vote for the same one, by a fixed rule.</li>
    <Show when={p.sealed}>{s => <li><strong>Sealed orders open.</strong> An order or envelope can be sent encrypted. Locking the batch is what makes the committee release keys, and any {s().threshold} of the {s().seats} shares open what the batch committed to, so order placement is fixed before anyone reads it unless more than a third of the stake colludes early. With single-use GGM ticket envelopes (<code>GET /ggm/ticket</code>), honest seats release and puncture only tickets included in the locked batch so excluded orders stay sealed; legacy batch-wide slot keys opened excluded orders together with the batch.</li>}</Show>
    <li><strong>The batch becomes final.</strong> Each producer runs the batch itself and signs the result. With the signatures of more than two thirds of the stake it is final, and only then can it settle on Solana.</li>
  </ol>
  <p>A producer that is away loses nothing, and its slots stay empty. One that signs two batches for one slot, or two results for one batch, loses its stake: those two signatures are all that Solana needs to see.</p>
  <Show when={!p.proves}><h2>What Solana checks</h2>
    <p>The vault program checks the producers' signatures and adds up their stakes, and it checks that no more SOL leaves than came in. It takes the producers' word that the payments were correct. A vault can check a proof of each batch instead, and then needs nobody's word for the payments. This one does not.</p></Show>
</>;

export function About(p: { chain: Chain }) {
  const { chain } = p, n = () => chain.network()!, vault = () => chain.status()?.vault;
  const [committee] = createResource(() => chain.network()?.anchor, async a => (await checker()).call<{ committeeSize: number; quorum: number }>({ anchor: { anchor: a } }));
  const [read] = createResource(() => chain.status()?.vault?.seq || undefined, settled => chain.batch(settled - 1)), last = () => read.error ? undefined : read.latest;
  // What the vault itself has: the room of its proofs, and the slots after which anybody may freeze it, at the pace that Solana's slots have.
  const [record] = createResource(() => chain.network()?.vault, () => asked<Extract<Vault, { read: true }>>(chain.node(), "/explore/vault").catch(() => undefined));
  // What Solana ran for the last batch whose proof it checked.
  const [checks] = createResource(() => chain.network()?.vault, () => asked<Home>(chain.node(), "/explore").then(h => { const b = h.newest.find(b => b.settled?.by === "proof"); return b?.settled ? { ...b.settled, slot_ms: h.slot_ms, made_slot: b.made_slot } : undefined; }, () => undefined));
  /** The times of the last batch, by Solana's slots. */
  const passed = () => { const c = checks.latest; if (!c || c.made_slot === null || c.slot_ms === null) return;
    const after = (slot: number) => "+" + lasts(Math.max(0, (slot - c.made_slot!) * c.slot_ms!));
    return { seq: c.seq, steps: [["Made", "0 s", "signed by the committee"], ["Proof on its way", after(c.first_slot), `${count(Math.round(c.proof_bytes / 1000))} kB, in ${count(c.transactions)} transactions`], ["Settled", after(c.slot), "the vault has the new state root"]] as const }; };
  /** Batches that settled at once by one proof of their proofs, if any of the newest did. */
  const [together] = createResource(() => chain.network()?.vault, () => asked<Home>(chain.node(), "/explore").then(h => h.newest.find(b => b.settled && b.settled.seq > b.settled.first)?.settled ?? undefined, () => undefined));
  const millions = () => { const c = checks.latest; return c ? Math.round(c.units / 1e6) + " million" : undefined; };
  const room = () => record.latest?.room, days = () => { const v = record.latest; return v?.slot_ms ? Math.round((v.lease_slots + v.wind_slots) * v.slot_ms / 86_400_000) : undefined; };
  const proves = () => chain.status()?.settled_by === "proof", many = () => chain.producers();
  return <div class="reads text">
    <h1>Solana²</h1>
    <p class="lead">Solana² is a validity rollup on Solana, built so that rollups can settle inside rollups. Your SOL sits in a vault program on Solana. Payments run here, in batches, and every batch settles with {proves() ? "a proof that the vault program verifies on-chain" : many() ? "the signatures of its producers, or on another vault with a proof" : "the signatures of a committee, or on another vault with a proof"}.</p>
    <Show when={many()}>{of => <ByStake of={of()} sealed={chain.status()?.sealed ?? null} proves={proves()} />}</Show>
    <Show when={proves()} fallback={<Show when={!many()}><ByCommittee of={committee()} /></Show>}>
      <p>On this Devnet network you can <a href="#/wallet">open an account and get test SOL</a>, send it by link, deposit from Phantom or any other Solana wallet, and withdraw back to Solana in under a minute. Every batch is in the <a href="#/ledger">Explorer</a>, and any Solana program can <a href="#/build">read a balance from here</a>.</p>

      <h2>How a batch settles</h2>
      <Show when={passed()}>{b => <figure class="flow"><ol><For each={b().steps}>{([name, at, what]) => <li><small>{at}</small><strong>{name}</strong><span>{what}</span></li>}</For></ol>
        <figcaption><a href={"#/ledger/" + b().seq}>Batch {count(b().seq)}</a>, the newest one that Solana has settled</figcaption></figure>}</Show>
      <ol>
        <li><strong>You sign a payment.</strong> Your account signs with a hash-based one-time key. {many() ? "The producer that wins the next slot puts the payment into its batch." : "The sequencer puts the payment into the next batch, usually within 5 seconds. After many batches in a short time it makes one every four minutes."}</li>
        <li><strong>The batch is proved.</strong> The prover runs the whole batch and outputs one proof of under 300 KB. It shows that every payment was signed by its account, that deposits were taken in order, that no SOL was created or lost, and that the old state root leads to the new one.</li>
        <li><strong>Solana verifies the proof.</strong> The vault program checks it{checks.latest ? <>: for the last batch in {some(checks.latest.transactions, "transaction")} and {millions()} compute units, for {sol(BigInt(checks.latest.fees))} in fees</> : " in a run of transactions"}. A batch with one payment costs the same as a full one<Show when={room()}>{r => <>, which has room for {r().transactions} payments, {r().deposits} deposits, {r().exits} withdrawals and {r().accounts} new accounts</>}</Show>.</li>
        <li><strong>The vault moves to the new state root.</strong> That takes 4 to 6 seconds from the first of those transactions. The network then pays out the withdrawals in the batch, usually within a few seconds more.</li>
      </ol>
      <Here />
    </Show>
    <Show when={last()}>{b => <Panel title="Latest settled batch"><Facts of={[["Batch", <a href={"#/ledger/" + b().seq}>{count(b().seq)}</a>], ["Previous state root", print(b().header.prevState)], ["New state root", print(b().header.postState)]]} /></Panel>}</Show>

    <h2>What you trust on this network</h2>
    <p>{onDevnet(chain) ? "This is a test network on Solana Devnet, and its SOL has no value." : many() ? "This is a test network whose Solana is a runtime on one machine. Its vault program is built from the same source as the one on Devnet, and its SOL is made up." : "This is a test network whose Solana is a runtime on the operator's machine. Its vault program is built from the same source as the one on Devnet, its SOL is made up, and it begins anew when it restarts."} {many() ? proves() ? "The proofs stop anybody, all producers together included, from settling a batch that breaks the rules. For the rest you rely on others:" : "You rely on the producers, and on who runs the vault program:" : proves() ? "The proofs stop anybody, the operator included, from settling a batch that breaks the rules. For the rest you rely on the operator:" : "One operator holds every key of the committee, so you rely on it for everything:"}</p>
    <Show when={!many()} fallback={<ul>
      <Show when={!proves()}><li><strong>More than two thirds of the stake decides.</strong> Producers who hold that much could together settle a batch that breaks the rules, and Solana would accept it.</li></Show>
      <li><strong>A third of the stake can stop it.</strong> While producers with a third or more are away, no batch becomes final, and nothing settles on Solana.</li>
      <li><strong>Nobody has shown that the producers are different people.</strong> The network lists their keys and stakes. If one person started all of them, as the command for a test network does, you rely on that person.</li>
      <li><strong>Whoever makes a batch chooses what goes into it.</strong> It can leave your payment out. The next batch is probably another producer's.</li>
      <li><strong>The vault program can be replaced</strong> by whoever holds its upgrade key, if it was deployed with one.</li>
      <li><strong>The security level is a test one.</strong> <Show when={proves()}>The proofs target 80 bits. </Show>There has been no outside audit.</li>
    </ul>}><ul>
      <li><strong>It chooses what goes into a batch.</strong> It runs the only sequencer. It can delay a payment, leave it out, or stop. If it leaves your withdrawal out and settles other batches, nothing on Solana makes it pay.</li>
      <li><strong>It can replace the vault program.</strong> It holds the upgrade key, and could use it to take the SOL in the vault.</li>
      <li><strong>It holds all {committee() ? committee()!.committeeSize : 4} committee keys.</strong> {committee() ? committee()!.quorum : 3} of them sign that a batch's data was published. Without that data nobody else can take over.</li>
      <li><strong>It serves this site,</strong> with the wallet in it. {onDevnet(chain) ? "When Solana's public Devnet server is too busy, the wallet also reads Solana through the operator." : "The wallet reads this network's Solana through the operator."}</li>
      <li><strong>The security level is a test one.</strong> <Show when={proves()}>The proofs target 80 bits. </Show>There has been no outside audit.</li>
    </ul></Show>

    <h2>Limits to know about</h2>
    <ul>
      <li><strong>{chain.runs().notes ? "Public accounts are public." : "Nothing is private."}</strong> Balances, amounts, and who paid whom can be read by everybody, for good.{proves() ? " The proof of a batch shows that it is correct, and hides nothing." : ""}</li>
      <Show when={chain.runs().notes}><li><strong>Private notes hide whose they are and which one was spent.</strong> Everybody still sees what enters and exits the pool and the batch's aggregate clearing volume. Private <code>FlowCurve</code> limit orders (<code>/swap</code>) encrypt multi-tick step-deltas under Hint-MLWE over R<sub>q</sub> = ℤ<sub>q</sub>[X]/(X<sup>256</sup>+1): committee nodes homomorphically sum the batch and release one 4 kB partial decryption of the aggregate excess demand, so no node ever decrypts an individual flow order (a single order waits until another joins). A settlement keeper given a fill capability (which carries no spend key) sees the order terms it settles unless the owner self-settles, an LP's ambient cover flow hides single orders up to its bound, and while few people use notes, there are few to hide among. <a href="#/docs/privacy">Who sees what</a></li></Show>
      <li><strong>It is restarted now and then.</strong> Improvements to the protocol come here as a new vault, and balances do not carry over to it. When that has happened, this site says so.</li>
      <li><strong>Batches settle one at a time.</strong> Right now a new payment settles on Solana in {about(chain.settles(Number(chain.state()?.batches ?? 0)).seconds)}.</li>
      <Show when={!onDevnet(chain)}><li><strong>If the machine goes, everything goes.</strong> The vault is on a Solana that runs beside the network, so nothing here can be withdrawn without it.</li></Show>
      <Show when={onDevnet(chain) && vault()?.wind_slots_left != null}><li><strong>If the {many() ? "producers disappear" : "operator disappears"},</strong> anybody can freeze the vault {days() ? `after about ${days()} days without a batch` : `once ${count(vault()!.wind_slots_left!)} more of Solana's slots pass without a batch`}. Direct <code>WindOut</code> escape (<code>solana-squared escape</code>) already handles Ed25519 keys, one-time keys (including from a web-wallet recovery code), <code>DRGPOOL5</code> shielded notes (<code>--notes</code>), accounts up to three ledgers deep (<code>--below</code>), and crossed program accounts, provided somebody kept the witness data up to the last settled batch (Solana stores only the state root). For ML-DSA device-quorum and guardian-recovered wallets, Option B <code>WalletBook</code> proves zero-L1-change frozen-vault exit via account-commitment proofs once its proving book is emitted, and <code>DRGRIGHT/v1</code> bearer sub-assets formalize sole-issuer-backed portable claims. This site's browser UI does not submit <code>escape</code> directly yet, and funds still resting inside an open order book, a public pool, a market hall, a bounty contract, or an agent must be withdrawn back to a key account while batches settle.</li></Show>
    </ul>
    <h2 class="part">More about it</h2>
    <Chapter title={<>Rollups inside rollups</>}>
    <p>To Solana, all of Solana² is one state root in one vault. Solana² can hold another network in the same way: as one account with a state root and a balance. That network can hold a third.</p>
    <div class="nest" role="img" aria-label="Solana holds the state root of Solana², which can hold the state root of a child network, and so on.">
      <div><b>Solana</b> holds the state root of
        <div><b>Solana²</b>, which can hold the state root of
          <div><b>a child network</b>, and so on</div></div></div></div>
    <h3>A child network settles in one payment</h3>
    <p>A child network runs its own batches and settles each by one proof inside a batch of its parent. It can never withdraw more SOL than its account holds, whatever it proves. Where a vault settles by signatures, Solana sees none of this and takes the signers' word for the child's proof too. Where it settles by proof, Solana checks the child's proof beside the batch's own, for the price of another batch. {proves() && !chain.runs().layers ? "This network is older than that part and takes no child networks." : ""}</p>
    <Standing chain={chain} need="layers" hash="#/layers" there="Send an account into a child network" />
    <h3>Many batches share one proof</h3>
    <p>Consecutive batches can be proved as one. The largest proof we have settled this way in tests carries 1,032 actions in 380 KB and costs Solana about 75 million compute units, only a little more than one small batch here.</p>
    <Tested by="span::ten_batches_settle_by_one_proof" />
    <h3>A proof verifies other proofs</h3>
    <p>Our verifier is itself a program that we can prove. One proof shows that two earlier proofs were verified, and it can be one of the two for the next. So the batches that wait for Solana can be proved one by one, by people who do not know each other, and up to 64 of them end in a single proof. Solana checks that one, for the price of one batch. In a test four batches settled this way by a proof of 317 KB, for 67 million compute units. That the proofs inside a proof are sound rests on an assumption about hash functions that are computed in a proof. It is not one of our theorems.</p>
    <Show when={together()} fallback={<Tested by="root::a_fold_of_folds_settles">Built and tested. None of the last batches on this network settled this way.</Tested>}>{t => <Here>Batches {count(t().first)} to <a href={"#/ledger/" + t().seq}>{count(t().seq)}</a> settled at once.</Here>}</Show>
    <h3>Program accounts move between layers</h3>
    <p>An account that belongs to a Solana program can move here, be used by the same deployed program bytecode, and move back with its new data. Its address on Solana stays locked meanwhile, so it is never live in two places. It can go on into a child network and return from there.</p>
    <Standing chain={chain} need="layers" hash="#/layers" there="Take a program's account down and home" />
    </Chapter>
    <Chapter title={<>What accounts can do</>}>
    <p>An account here is not always a public key. It can be a rule, and then whoever satisfies the rule moves it.</p>
    <h3>Markets that match whole baskets, and oracle-free claims</h3>
    <p>In the bundle hall you say what a bundle of goods is worth to you, and all orders of a batch are matched at once, at one price for each good, with a certificate that no other matching is worth more to the traders. Claim markets settle purely from chain state (no signer-oracle rule, with stranded residuals burned and multi-chain Ethereum Beacon/MPT/Solana evidence bridged in Lean, plus zero-liquidation cross-market <code>PolytopePortfolioVault</code> margin netting formalized in Lean). There is a concentrated-liquidity pool and there are order books too, in test tokens.</p>
    <Standing chain={chain} need="markets" hash="#/markets" there="Trade" />
    <h3>An agent that nobody has the key of</h3>
    <p>An agent is an account with a treasury (with transactional multi-asset reserve floors and epoch caps), rules it cannot break, and a small neural network or reflex that reads its letters. Anybody can crank an episode, and the proof of the mind's answer is checked before a lamport leaves; in Lean, agents also emit <code>Soonvar</code> promises gated by <code>FutamuraWordMembrane</code> residual <code>SLBC</code> keys.</p>
    <Standing chain={chain} need="agents" hash="#/agents" there="Write to the agent" />
    <h3>Contracts that take improvements from strangers</h3>
    <p>A contract can pay for a cheaper circuit. Whoever offers one sends a proof, checked by our implementation of Lean's kernel, that it accepts the same statements as the one in force without witness-ransom backdoors. Alongside the live <code>VaultFloor</code> bounties, Lean also mechanizes Word64 <code>(SLBC, SLRN)</code> <code>SkewRatchetBounty</code> supercompilation bounties with submitter-bound finder claims (stopping front-running) and sponsor surplus refunds.</p>
    <Standing chain={chain} need="contracts" hash="#/optimize" there="See what is on offer" />
    <h3>Art from a secret, and names</h3>
    <p>The studio draws a picture from a seed that only you have, by a RISC-V program, and your browser proves that the program made it. You can later show one trait of it and not the seed. A name is an address that people can read, and your browser can look one up without the network learning which.</p>
    <Standing chain={chain} need="studio" hash="#/studio" there="Draw something" />
    <Standing chain={chain} need="names" hash="#/names" there="Take a name" />
    </Chapter>
    <Chapter title={<>What is different about the proofs</>}>
    <ul>
      <li><strong>Hash-based, with no trusted setup.</strong> {n().oneTime ? "The proofs and your account's signatures rest" : "The proofs rest"} on hash functions, not on elliptic curves, so they are designed to hold against quantum computers. {n().oneTime ? "The parts on Solana itself, its wallets and the committee's signatures, still use Ed25519." : "Your public account on this network does not: it signs with Ed25519, as a Solana wallet does, and so do the parts on Solana itself and the committee."}</li>
      <li><strong>Proved and emitted from Lean 4, wrapped in a Rust daemon.</strong> Lean 4 compiles and proves the batch step book (conservation, deposit ordering, single exit payout), the L1 vault sBPF bytecode (<code>SolanaLift/Vault</code>, 38 handlers proved from bytecode to the vault model, with direct-mapping layout equivalence; the public Devnet vault still runs the earlier Rust build), runtime-free C cores linked into the node and verifiers via <code>lean-c-link</code> — including the honest voter, committee <code>SignsOnce</code> WAL, and one-time-key holder guards (<code>HonestCoresC</code> / <code>HonestCoresCSound</code>), the opening verifier and its proof byte parser (<code>BinPcsC</code> / <code>BinPcsBytesCSound</code>), and the slab/wiring/intmul/WHIR verifiers — plus the <code>SolanaLift.Surface</code> circuit compiler emitting <code>(SLBC, SLRN)</code> contracts. The networked HTTP/P2P daemon, RPC plumbing, browser wallet, and web app around those Lean cores are Rust and TypeScript (tested against the Lean, not proved), and nobody outside has audited them.</li>
      <li><strong>Anyone can prove a batch.</strong> A batch's data is public, and a proof counts the same whoever makes it. {proves() ? "The vault" : "A vault that settles by proof"} rejects a wrong one from anybody.</li>
    </ul>
    <p class="standing">{many() ? "On this network the vault also asks for the signatures of more than two thirds of the producers' stake." : proves() ? (p.chain.runs().provers ? "On this network anybody's prover is given batches. The vault also asks" : "On this network one operator makes all the proofs, because the vault also asks") + " for signatures from a committee whose keys that operator holds." : "This network's vault checks no proofs, only the signatures of a committee whose keys one operator holds."} <a href="#/build">Run a network or a prover yourself</a>.</p>
    </Chapter>
    <Chapter title={<>The last proof: from {millions() ?? "tens of millions of"} compute units down to 2.5 million</>}>
    <p>Our batch proofs are fast to make but expensive for Solana to verify, because their arithmetic has no cheap instruction there. One multiplication takes 1,241 compute units. The last proof fixes that. It is a second proof, in arithmetic that costs Solana 138 units a multiplication, and it shows that the batch's proof was verified. The vault then checks only the last one.</p>
    <div class="scroll"><table>
      <thead><tr><th scope="col">What Solana verifies</th><th scope="col">Compute units</th><th scope="col">Proof</th><th scope="col">Where</th></tr></thead>
      <tbody>
        <tr><td>The batch's proof</td><td class="n">{millions() ?? "about 60 million"}</td><td class="n">under 300 KB</td><td>{proves() ? "This network" : "Our proof-settled Devnet network"}</td></tr>
        <tr><td>The last proof, for a batch of 28 actions</td><td class="n">2.53 million</td><td class="n">210 KB</td><td>Solana's runtime on our test machine</td></tr>
      </tbody></table></div>
    <p class="standing">In development. A real batch's last proof verifies in three calls, and one batch has settled by one, in a vault on that machine. No vault on a network has. Making it takes over a minute and about 23 GB of memory.</p>
    </Chapter>

    <Panel title={onDevnet(chain) ? "On Solana Devnet" : "On this network's Solana"}><Facts of={[["Vault", <Seen chain={chain} of={base58(n().vault)} is="address"><span class="mono">{base58(n().vault)}</span></Seen>], ["Program", <Seen chain={chain} of={base58(n().bridge)} is="address"><span class="mono">{base58(n().bridge)}</span></Seen>],
      ...(vault() ? [["SOL held", decimal(BigInt(vault()!.held_lamports), 9)], ["Batches settled", count(vault()!.seq)]] as Fact[] : [])]} /></Panel>
    <h2>Read more</h2>
    <ul>
      <li><a href="#/docs/architecture">What is proved, what you still trust, and what you keep when everybody is gone</a></li>
      <li><a href="#/docs/privacy">Who sees what, path by path</a></li>
      <li><a href="https://github.com/emberian/dregg-winter-workshop/blob/main/panzk/docs/SOLANA_SQUARED.md" target="_blank" rel="noopener">Protocol specification, and which theorem is about which code</a></li>
    </ul>
  </div>;
}
