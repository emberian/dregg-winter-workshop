// SPDX-License-Identifier: AGPL-3.0-or-later
// For somebody who writes Solana programs or wants to run a part of a network: what Solana can read of this one, how to pay into it, and the commands.
import { For, Show, createResource, createSignal } from "solid-js";
import type { Chain } from "../chain";
import { base58, count, sol } from "../format";
import caller from "../../../../dsig-v2/crates/solana-squared-caller-sbf/src/lib.rs?raw";
import { type Said, ask } from "../reading";
import type { Session } from "../session";
import { CopyButton, Facts, Field, Go, Panel, doing } from "../ui";

const Code = (p: { text: string; what: string }) => <div class="snippet"><pre tabindex="0">{p.text}</pre><CopyButton text={p.text} name={"Copy " + p.what} /></div>;

/** The function that takes the lamports out of the answer, from the source of the program that is tested with it. */
const LAMPORTS = caller.split("// <shown: lamports>\n")[1]!.split("// </shown>")[0]!.trimEnd();

const calls = (vault: string, program: string, node: string, field: string) => `// data: [82, 0], then the account's path: GET ${node}/light/account/<address in hex>,
// field ${field}, without its first byte. About 256,000 compute units.
const SOLANA_SQUARED: Pubkey = pubkey!("${program}");
const VAULT: Pubkey = pubkey!("${vault}");

invoke(&Instruction { program_id: SOLANA_SQUARED, accounts: vec![AccountMeta::new_readonly(VAULT, false)], data }, &[vault.clone()])?;
let (program, said) = get_return_data().ok_or(ProgramError::InvalidAccountData)?;
require!(program == SOLANA_SQUARED);
let has = lamports(&said, &account.to_bytes()).ok_or(ProgramError::InvalidAccountData)?;

${LAMPORTS}`;

const pays = (vault: string, program: string) => `// The deposit's record is a new account at [b"SSQDEPST", vault, index], where index is the vault's u64 at byte 376.
// Accounts: payer (signer, writable), vault (writable), record (writable), System program.
const SOLANA_SQUARED: Pubkey = pubkey!("${program}");
const VAULT: Pubkey = pubkey!("${vault}");

let index = &vault.try_borrow_data()?[376..384];
let (record, _) = Pubkey::find_program_address(&[b"SSQDEPST", VAULT.as_ref(), index], &SOLANA_SQUARED);

let mut data = vec![33u8];                       // DEPOSIT
data.extend(lamports.to_le_bytes());
data.extend(account.to_bytes());                 // the Solana² account
data.extend([0u8; 18]);
data.extend(refund_to.to_bytes());               // who gets it back if no batch ever takes it`;

const CLONE = "git clone https://github.com/emberian/dregg-winter-workshop && cd dregg-winter-workshop && scripts/emit-all --run solana-squared-node";
const LOCAL = `(cd dsig-v2/crates/solana-squared-sbf && cargo build-sbf --arch v3 -- --locked)
cargo run --release -p solana-squared-node --bin solana-squared -- localnet up --dir net --program dsig-v2/crates/solana-squared-sbf/target/deploy/solana_squared_sbf.so`;
const PROVE = "cargo run --release -p solana-squared-node --bin solana-squared -- prove --key-file prover.key --sequencer ";
const PRODUCERS = "cargo run --release -p solana-squared-node --bin solana-squared -- localnet up --profile samasika --dir net4 --program dsig-v2/crates/solana-squared-sbf/target/deploy/solana_squared_sbf.so";
const PRODUCE = "cargo run --release -p solana-squared-node --bin solana-squared -- keygen --out-dir net --producers 40,25,20,10,5";
const ONION = "cargo run --release -p solana-squared-node --bin solana-squared -- onion-gateway --network net/network.toml --bind-addr 127.0.0.1:18990";

export function Build(p: { chain: Chain; session: Session }) {
  const { chain, session } = p, n = () => chain.network()!, [address, setAddress] = createSignal(""), [found, setFound] = createSignal<Said>();
  /** Without one of the visitor's own, the account that was opened last. */
  const [opened] = createResource(() => chain.status()?.vault?.seq, async settled => {
    for (let seq = settled - 1; seq >= Math.max(0, settled - 8); seq--) for (const s of (await chain.batch(seq)).steps) for (const i of s.items) if (i.is === "created" && i.account) return base58(i.account);
    return "";
  });
  const example = () => opened.error ? "" : opened.latest ?? "";
  const read = doing(async () => { setFound(undefined); const a = address().trim() || example(); if (!a) throw new Error("Enter an account's address."); setAddress(a); setFound(await ask(chain, a)); });
  return <>
    <h1>Build with Solana²</h1>
    <p class="lead">Your Solana program can read any balance here, checked against the state root in the vault, and can pay SOL into any account here. {n().programs.length ? "This network runs some Solana programs too, and their accounts move in and out." : "Solana programs do not run on this network yet."} <a href="#/docs">The documentation</a> has all of it, for programs and for operators.</p>
    <Panel title="Read a balance from Solana" note="The vault program takes an account's Merkle path, checks it against the settled state root, and returns the balance. Try it now. You need no wallet, because this only simulates the transaction.">
      <form class="form" onSubmit={e => { e.preventDefault(); void read.start(); }}>
        <Field name="Account" value={address()} set={v => { setAddress(v); setFound(undefined); }} placeholder={example() || "An account's address"} />
        <div class="actions"><Go of={read} name="Ask Solana" busy="Asking Solana…" disabled={!address().trim() && !example()} /><Show when={session.me()}><button type="button" onClick={() => void session.accountKey().then(k => { setAddress(base58(k)); setFound(undefined); })}>Use my account</button></Show></div></form>
      <Show when={found()}>{f => <div class="answer"><Facts of={[["Balance", sol(f().lamports)], ...(f().signed == null ? [] : [["Updates signed", count(f().signed!)] as [string, string]]), ["As of batch", count(f().batches - 1n)], ["Cost", `${count(f().units)} compute units, ${count(f().path)} bytes of instruction data`]]} /></div>}</Show>
      <h3>From your program</h3>
      <Code text={calls(base58(n().vault), base58(n().bridge), chain.url(), n().oneTime ? "escape.one_time" : "escape.signer")} what="the call" />
      <p class="fine"><a href="#/docs/solana-programs">Every field of the answer, calls into Solana² and out of it, and accounts that cross</a></p>
    </Panel>
    <Panel title="Pay into an account from Solana" note="A deposit is one instruction of about 11,000 compute units. The next batch credits it, usually within 10 seconds. Solana also holds about 0.0009 SOL of rent for the deposit's record, and returns it to the payer after the batch has settled.">
      <Code text={pays(base58(n().vault), base58(n().bridge))} what="the instruction" />
      <p class="fine">Make sure that the account exists first. Nobody holds the key of an account that a deposit creates. If two deposits land at the same moment, one fails with nothing taken: read the index again and resend.</p>
    </Panel>
    <Panel title="Read the network over HTTP" note="The node answers JSON with the evidence, so that you can check it instead of trusting it. This site's own Explorer does.">
      <table class="plain-table"><thead><tr><th scope="col">Request</th><th scope="col">Answer</th></tr></thead><tbody>
        <For each={[["/network", "What a client pins: the vault, the program, the committee, relays, and ticket slab root"], ["/state", "The last batch's header, its signatures and a sample of its data"], ["/light/batch/0", "One batch with all of its data"], ["/status", "What is certified, what Solana has settled, what the vault holds, who makes batches, what became of sealed orders"], ["/ggm/ticket", "One single-use ~2 kB common-matrix GGM ticket with committee columns for SealedGgEnvelope"], ["/v1/oblivious/l1-snapshot", "Identical vault and recent payout snapshot for relay-backed wallets without naming an address"]] as const}>{([at, what]) => <tr><td><a href={chain.url() + at} target="_blank" rel="noopener" class="mono">{at}</a></td><td>{what}</td></tr>}</For>
        <tr><td class="mono">/light/account/&lt;hex&gt;</td><td>An account, with its path under the last batch</td></tr>
        <tr><td class="mono">POST /swap</td><td>Hint-MLWE encrypted <code>FlowCurveOrder</code> cleared by homomorphic batch summation</td></tr></tbody></table>
      <p class="fine"><a href="#/docs/http-api">Every request and action</a></p>
    </Panel>
    <Panel title="Run a network or a prover" note="You need your own machine with Rust and Lean 4. Start with the source:">
      <Code text={CLONE} what="the command" />
      <h3>Your own network</h3>
      <p class="fine">All of it on one machine, with a Solana of its own and two local <code>dregg-onion</code> relays beside the light client. Omit <code>--program</code> to use the Lean-emitted sBPF vault program when it supports the network's instructions. Your copy of this site then reads it at 127.0.0.1.</p>
      <Code text={LOCAL} what="the commands" />
      <h3>Private access through relays</h3>
      <p class="fine">Routes wallet reads, submissions, and Solana RPC calls through two committee-vouched <code>dregg-onion</code> relays with fixed padding sizes (<a href="#/docs/privacy">privacy model</a>):</p>
      <Code text={ONION} what="the command" />
      <h3>A prover</h3>
      <p class="fine">It asks a network's operator for batches and proves them, on the processor, or on a graphics card if you build it with <code>--features vulkan</code> and add <code>--gpu</code>. A batch takes one to two seconds on a desktop graphics card. {chain.runs().provers ? "This network takes proofs from anybody. Your prover makes a key for itself, and nobody has to register it. Its batches settle sooner by it, and go on without it." : "This network accepts no outside provers."}</p>
      <Code text={PROVE + (chain.runs().provers ? chain.url() : "<a network's address>")} what="the command" />
      <h3>Staking and block production</h3>
      <p class="fine">With several producers, each stakes, and a lottery weighted by stake picks who makes the next batch. {chain.producers() ? <>This network works that way: <a href="#/node">its producers and their stakes</a>. It takes batches only from the producers it was started with.</> : "This network has a single operator, so a stake decides nothing here."} This starts one with four producers on your machine:</p>
      <Code text={PRODUCERS} what="the command" />
      <p class="fine">This makes only the keys of a network with five producers, to run on machines of your choice:</p>
      <Code text={PRODUCE} what="the command" />
      <p class="fine">Guides: <a href="#/docs/localnet">a local network</a>, <a href="#/docs/operating">a public one</a>, <a href="#/docs/provers">provers</a>, <a href="#/docs/monitoring">monitoring and recovery</a>.</p>
    </Panel>
    <Show when={chain.state()?.contracts?.length}><Panel title="A contract that pays for its own improvement" note="Whoever finds a cheaper circuit for it that does the same is paid at once, on a proof and nobody's permission."><p><a href="#/optimize">Open the contract</a></p></Panel></Show>
  </>;
}
