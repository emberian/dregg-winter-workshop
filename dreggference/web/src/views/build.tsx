// SPDX-License-Identifier: AGPL-3.0-or-later
// For somebody who writes Solana programs or wants to run a part of a network: what Solana can read of this one, how to pay into it, and the commands.
import { For, Show, createSignal } from "solid-js";
import type { Chain } from "../chain";
import { base58, count, short, sol } from "../format";
import caller from "../../../../dsig-v2/crates/solana-squared-caller-sbf/src/lib.rs?raw";
import { type Said, ask } from "../reading";
import type { Session } from "../session";
import { Copy, CopyButton, Facts, Field, Go, Panel, doing } from "../ui";

const Code = (p: { text: string; what: string }) => <div class="snippet"><pre tabindex="0">{p.text}</pre><CopyButton text={p.text} name={"Copy " + p.what} /></div>;

/** The function that takes the lamports out of the answer, from the source of the program that is tested with it. */
const LAMPORTS = caller.split("// <shown: lamports>\n")[1]!.split("// </shown>")[0]!.trimEnd();

const calls = (vault: string, program: string, node: string) => `// data: [82, 0], then the account's path: GET ${node}/light/account/<address in hex>,
// first available of escape.one_time, escape.signer, escape.self, without its first byte. About 256,000 compute units.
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

function ReadBalance(p: { chain: Chain; session: Session }) {
  const [address, setAddress] = createSignal(""), [found, setFound] = createSignal<Said>();
  const read = doing(async () => {
    const a = address().trim();
    if (!a) throw new Error("Enter a Solana² account address.");
    setFound(undefined);
    setAddress(a);
    setFound(await ask(p.chain, a));
  });
  function fill(value: string) {
    setAddress(value);
    setFound(undefined);
    read.clear();
    recent.clear();
    own.clear();
  }
  // Checking up to eight batches can require eight network requests. Only do this on request.
  const recent = doing(async () => {
    const settled = p.chain.status()?.vault?.seq ?? 0;
    for (let seq = settled - 1; seq >= Math.max(0, settled - 8); seq--) {
      for (const step of (await p.chain.batch(seq)).steps) for (const i of step.items) {
        if (i.is === "created" && i.account) return fill(base58(i.account));
      }
    }
    throw new Error("No account opened in the last eight settled batches. Paste an address from the account list.");
  });
  const own = doing(async () => fill(base58(await p.session.accountKey())));
  const busy = () => [read, recent, own].some(task => task.state().is === "busy");
  return <Panel title="Read a balance" note="Simulate a Solana call to the vault. It checks the account against the last settled state root. No wallet, signature or fee is required.">
    <form onSubmit={e => { e.preventDefault(); if (!busy()) void read.start(); }}>
      <fieldset class="balance-lookup" disabled={busy()}>
        <Field name="Solana² account address" value={address()} set={fill} placeholder="Paste a base58 address" />
        <div class="actions">
          <Go of={read} name="Ask Solana" busy="Asking Solana…" disabled={!address().trim()} />
          <Show when={p.session.me()}><Go of={own} name="Use my account" busy="Reading account…" quiet /></Show>
          <Show when={p.chain.status()?.vault?.seq}><Go of={recent} name="Find a recent account" busy="Checking batches…" quiet /></Show>
        </div>
      </fieldset>
    </form>
    <Show when={read.state().is === "failed" || recent.state().is === "failed"}>
      <p class="fine"><a href="#/network/accounts">Browse accounts</a></p>
    </Show>
    <Show when={found()}>{f => <div class="answer" role="status"><Facts of={[
      ["Account", <a class="who" href={"#/network/account/" + address()}>{short(address())}</a>],
      ["Balance", sol(f().lamports)],
      ...(f().signed == null ? [] : [["Updates signed", count(f().signed!)] as [string, string]]),
      ["Settled at", f().batches > 0n ? <a href={"#/network/batch/" + (f().batches - 1n)}>Batch {count(f().batches - 1n)}</a> : "Genesis"],
      ["Compute units", count(f().units)], ["Instruction data", count(f().path) + " bytes"],
    ]} /></div>}</Show>
  </Panel>;
}

export function Build(p: { chain: Chain; session: Session }) {
  const { chain } = p, provers = () => chain.network() && chain.runs().provers;
  const endpoints = [
    ["/network", "Vault, committee and supported features"],
    ["/status", "Node status and settlement progress"],
    ["/state", "Latest header, certificate and data sample"],
    ["/light/batch/0", "Published data for batch 0"],
    ["/v1/oblivious/l1-snapshot", "Vault and recent payouts without an account lookup"],
  ] as const;
  return <>
    <h1>Build with Solana²</h1>
    <Show when={chain.runs().programCalls}><p><a href="#/apps/programs">Deploy or call a bounded program</a> with a signed Surface or EVM request.</p></Show>
    <div class="columns">
      <div class="stack wide">
        <Show when={chain.network()} fallback={<p class="empty" role="status">
          <a href="#/network/node">Connect to a node</a> to simulate a balance read and generate Rust calls for its vault.
        </p>} keyed>{network => <>
          <ReadBalance chain={chain} session={p.session} />
          <Panel title="Call the vault from Rust" side={<a href="#/docs/solana-programs">Program guide</a>}>
            <details class="chapter">
              <summary>Read an account</summary>
              <p class="note">Fetch a fresh Merkle path before sending. The path expires as soon as the next batch settles.</p>
              <Code text={calls(base58(network.vault), base58(network.bridge), chain.url())} what="the call" />
              <p class="fine"><a href="#/docs/solana-programs/read-an-account">Read the return data by account type</a></p>
            </details>
            <details class="chapter">
              <summary>Deposit SOL into an account</summary>
              <p><strong>Check that the account already exists.</strong> Nobody has the key to an account created by a deposit. If two deposits use the same index, one fails. Read the index again before retrying.</p>
              <p class="note">The instruction costs about 11,000 compute units. The payer gets about 0.0009 SOL of rent back after settlement.</p>
              <Code text={pays(base58(network.vault), base58(network.bridge))} what="the instruction" />
            </details>
            <p class="fine">Before transferring anything other than SOL, <a href="#/docs/solana-programs/before-you-send-anything-but-sol">check whether the account can return</a>.</p>
          </Panel>
        </>}</Show>
        <Panel title="Run a node or prover">
          <details class="chapter">
            <summary>Build and start a local network</summary>
            <p>Check the <a href="#/docs/localnet/what-you-need">build requirements</a> first. Fetch the source and generate the files the node needs.</p>
            <Code text={CLONE} what="setup commands" />
            <h3>Start Solana and the network</h3>
            <Code text={LOCAL} what="startup commands" />
            <h3>Connect through two relays</h3>
            <p class="note">Run the gateway beside your local network. <a href="#/docs/operating/hide-who-asks">How relays handle requests</a></p>
            <Code text={ONION} what="the gateway command" />
          </details>
          <details class="chapter">
            <summary>Prove batches</summary>
            <p>{provers() ? "This network accepts proofs from outside provers." : "Choose a network that accepts outside provers and set SEQUENCER_URL to its address."} Match the node’s build and <a href="#/docs/provers">prepare a prover</a>.</p>
            <Code text={PROVE + (provers() ? "'" + chain.url().replaceAll("'", "'\\''") + "'" : '"${SEQUENCER_URL:?Set the sequencer URL first}"')} what="the prover command" />
          </details>
          <details class="chapter">
            <summary>Start multiple producers</summary>
            <p>After the local build, start a network with four producers. The <a href="#/docs/consensus">slot lottery</a> gives more chances to producers with more stake.</p>
            <Code text={PRODUCERS} what="the four-producer command" />
            <p>For a separate <a href="#/docs/operating">public network</a>, generate keys for five producers in a fresh directory.</p>
            <Code text={PRODUCE} what="the key generation command" />
          </details>
        </Panel>
      </div>
      <aside class="stack">
        <Show when={chain.network()}>{network => <Panel title={network().name} side={<a href="#/network/node">Node settings</a>}>
          <Facts of={[
            ["Node URL", <Copy text={chain.url()} what="node URL" head={32} tail={8} />],
            ["Vault", <Copy text={base58(network().vault)} what="vault address" />],
            ["Program", <Copy text={base58(network().bridge)} what="program address" />],
          ]} />
          <p class="fine"><a href="#/network/vault">Inspect the vault</a></p>
        </Panel>}</Show>
        <Panel title="HTTP requests" side={<a href="#/docs/http-api">API reference</a>} note="Open a GET request to inspect the node’s JSON response.">
          <dl class="api-requests">
            <For each={endpoints}>{([at, what]) => <>
              <dt><a href={chain.url() + at} target="_blank" rel="noopener" class="mono">{at}</a></dt>
              <dd>{what}</dd>
            </>}</For>
          </dl>
          <nav class="guide-links" aria-label="More requests">
            <a href="#/docs/http-api/an-account">Read an account with its proof</a>
            <a href="#/docs/user-manual/what-a-private-order-is">Submit a private order</a>
            <a href="#/docs/user-manual/d-seal-an-action-until-its-place-is-fixed">Seal an action with a single-use ticket</a>
            <Show when={chain.state()?.contracts?.length}><a href="#/apps">Find contracts in Apps</a></Show>
          </nav>
        </Panel>
      </aside>
    </div>
  </>;
}
