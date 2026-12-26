// SPDX-License-Identifier: AGPL-3.0-or-later
import { For, Match, Show, Switch, createSignal } from "solid-js";
import { hex, unhex } from "../../wallet-ext/src/wire";
import type { Chain } from "../chain";
import { base58, said, size, sol } from "../format";
import { accountKey, decodeAccount, mptLookup, type Executed, type Trust, type State } from "../interchain_atomic";
import { type EvmAccount, type KernelAct, evmCreate, evmStep, evmTerms, kernelAction, kernelCreate, kernelTerms, refundLimit } from "../lib/kernel_evm";
import { type KernelContract, directory } from "../objects";
import { Choice, Copy, Facts, Panel, type Fact } from "../ui";
import { KernelDesk, KernelPreview } from "./optimize";
import { Dispatch, Input, SaltFee } from "./dispatch";
import "./interchain_atomic.css";

const key = (s: string) => <Copy text={s} what="hex value" />;
const address = (s: string) => <Copy text={base58(s)} what="address" />;
const Files = () => <>
  <Input name="slbc_hex" label="Circuit (SLBC hex)" area />
  <Input name="slrn_hex" label="Execution order (SLRN hex)" area />
</>;
const Authorization = () => <>
  <Input name="signer_pubkey_hex" label="Signer public key" help="Leave blank for a one-time signature." />
  <Input name="auth_hex" label="Account authorization in hex" area />
</>;
function Kernel(p: { chain: Chain; contract: KernelContract; floor: string | null | undefined }) {
  const c = () => p.contract, limit = () => refundLimit(c());
  const [act, select] = createSignal<KernelAct>("kernel_bounty_fund"), [local, setLocal] = createSignal(false);
  const titles = { kernel_bounty_fund: "funding", kernel_bounty_improve: "improvement", kernel_bounty_pay: "payment", kernel_bounty_refund: "refund" };
  const prepare = (f: FormData) => {
    const request = kernelAction(act(), c(), f);
    const facts: Fact[] = [["Kernel bounty", address(request.address_hex)]];
    if (request.kind === "kernel_bounty_fund") facts.push(["Total debit with fee", sol(request.principal.n + request.bounty.n + request.fee.n)]);
    else if (request.kind !== "kernel_bounty_improve") facts.push(["Solana recipient", address(request.to_hex)], ["Amount", sol(request.lamports.n)]);
    else facts.push(["Finder", address(request.finder_hex)], ["Payout", request.to ? "Local account" : "Solana"]);
    return { request, facts };
  };
  return <>
    <KernelDesk contract={p.contract} floor={p.floor} />
    <div class="columns">
    <Panel title="Kernel actions">
      <Choice name="Kernel action" of={[["kernel_bounty_fund", "Fund"], ["kernel_bounty_pay", "Pay"], ["kernel_bounty_refund", "Refund"], ["kernel_bounty_improve", "Improve"]]}
        value={act()} set={a => { select(a); setLocal(false); }} />
      <Show when={act()} keyed>{kind =>
        <Dispatch chain={p.chain} name={titles[kind]} prepare={prepare}
          scope={[c().address, c().principal, c().bounty, c().weight].join("/")}>
          <Switch>
            <Match when={kind === "kernel_bounty_fund"}>
              <div class="pair"><Input name="principal" label="Principal in lamports" initial="0" />
                <Input name="bounty" label="Bounty in lamports" initial="0" /></div>
              <Input name="from" label="Funding account in hex" />
              <Input name="from_new_commitment" label="Next commitment in hex" />
              <SaltFee /><Authorization />
            </Match>
            <Match when={kind === "kernel_bounty_improve"}>
              <p class="fine">This sends the offer in the clear. Use hunt-bounties for a sealed offer.</p>
              <Files /><Input name="certificate_hex" label="SLPASS01 certificate in hex" area />
              <Input name="finder_hex" label="Finder public key in hex" />
              <Input name="salt" label="Transaction salt in hex" />
              <label><input type="checkbox" name="local" checked={local()} onChange={e => setLocal(e.currentTarget.checked)} /> Credit a local account instead of paying on Solana</label>
              <Show when={local()}>
                <Input name="to" label="Finder account in hex" />
                <Input name="to_new_commitment" label="Next commitment in hex (optional)" /><Authorization />
              </Show>
            </Match>
            <Match when={kind === "kernel_bounty_pay" || kind === "kernel_bounty_refund"}>
              <p class="fine">{kind === "kernel_bounty_pay" ? "The owner releases principal to Solana." : "The sponsor can reclaim only the surplus above the maximum remaining prizes."}</p>
              <Input name="to_hex" label="Solana recipient in hex" />
              <Input name="lamports" label="Lamports" />
              <Input name="signature_hex" label={(kind === "kernel_bounty_pay" ? "Owner" : "Sponsor") + " signature in hex"} area />
            </Match>
          </Switch>
        </Dispatch>}
      </Show>
    </Panel>
    <Panel title="Reward terms">
      <Facts of={[["Principal", sol(c().principal)], ["Bounty", sol(c().bounty)], ["Reward per unit saved", sol(c().reward)],
        ["Refundable now", limit() === undefined ? "Unknown" : sol(limit()!)], ["Weight", c().weight ?? "Unknown"],
        ["Given words", c().given], ["Contract number", c().number]]} />
      <Show when={c().weights}>{w => <Facts of={[["Multiply", w().mul], ["AND", w().and], ["Shifted", w().shifted], ["Shout", w().shout]]} />}</Show>
      <For each={[["Circuit", c().slbc], ["Execution order", c().slrn]] as const}>{([name, data]) =>
        <Show when={data}><p>{name} ({size(data.length / 2)}) {key(data)}</p></Show>}</For>
    </Panel>
  </div></>;
}

function Create(p: { chain: Chain; evm: boolean }) {
  return <div class="columns">
    <Show when={p.evm} fallback={<Panel title="Register a kernel">
      <Dispatch chain={p.chain} name="kernel bounty" scope="kernel" prepare={f => {
        const request = kernelCreate(f), t = kernelTerms(request.terms_hex);
        return { request, facts: [["Owner", address(t.owner)], ["Sponsor", address(t.sponsor)], ["Reward per unit", sol(t.reward)],
          ["Given words", String(t.given)], ["Weights", t.weights.join(", ")], ["Step / node limits", t.steps + " / " + t.nodes], ["Number", String(t.number)]] };
      }}>
        <Input name="terms_hex" label="Kernel terms in hex" area help="136 bytes from write_kernel_bounty_terms" />
        <Files />
      </Dispatch>
    </Panel>}>
      <Panel title="Initial state">
        <Dispatch chain={p.chain} name="EVM account" scope="evm" prepare={f => {
          const request = evmCreate(f), t = evmTerms(request.terms_hex);
          return { request, facts: [["Chain", String(t.chain)], ["Token", key(t.token)], ["Reserve", key(t.reserve)],
            ["Code hash", key(t.code)], ["Balances slot", String(t.balances)], ["Asset", String(t.asset)], ["Units", String(t.unit)],
            ["Initial state", request.initial_root_hex ? key(request.initial_root_hex) : "Local vault"]] };
        }}>
          <Input name="terms_hex" label="EVM terms in hex" area help="Canonical evm_vk_account terms" />
          <Input name="number" label="Account number" initial="0" />
          <Input name="initial_supply_hex" label="Local reserve supply (optional)" help="32 bytes in hex. Defaults to zero." />
          <Input name="initial_root_hex" label="Existing state root (optional)" help="32 bytes in hex. Leave the supply blank to use an existing root." />
          <Input name="circuit_slcl_hex" label="Pinned SLCL or SLBC circuit in hex (optional)" area />
        </Dispatch>
      </Panel>
    </Show>
    <Panel title={p.evm ? "Token contract" : "Starting balance"}>
      <p>{p.evm ? "The terms specify the chain, token, reserve, code hash and balance layout. Only attach a circuit whose digest is pinned in those terms."
        : "A new kernel starts with zero principal and bounty. After creation, open its account to fund it. The reward applies to the weight saved by a certified replacement."}</p>
      <a href={p.evm ? "#/docs/http-api/evm-accounts" : "#/docs/http-api/kernel-bounties"}>Request format and proof scope</a>
    </Panel>
  </div>;
}

function TokenProof(p: { account: EvmAccount }) {
  const [result, setResult] = createSignal<{ root: string; storage: string; code: string }>(), [error, setError] = createSignal("");
  return <details class="chapter"><summary>Inspect storage root and code hash</summary>
    <p class="fine">Paste the token’s account proof for this state root. The browser checks the path locally against the root reported by this node.</p>
    <form class="form" onInput={() => { setResult(); setError(""); }} onSubmit={e => {
      e.preventDefault(); setResult(); setError("");
      try {
        const a = p.account, raw = String(new FormData(e.currentTarget).get("path")).trim();
        const proof = raw.split(/\s+/).map(n => unhex(n.toLowerCase().replace(/^0x/, "")));
        const leaf = mptLookup(unhex(a.root), accountKey(unhex(a.token)), proof, "Token");
        if (!leaf) throw new Error("The proof shows no token at this address.");
        const token = decodeAccount(leaf, "Token");
        setResult({ root: a.root, storage: hex(token.storageRoot), code: hex(token.codeHash) });
      } catch (e) { setError(said(e)); }
    }}>
      <Input name="path" label="Account proof" area help="One RLP node in hex per line, from the root to the token." />
      <button type="submit">Check account path</button>
      <Show when={error()}><p role="alert">{error()}</p></Show>
      <Show when={result()?.root === p.account.root && result()}>{v =>
        <Facts of={[["Storage root", key(v().storage)], ["Code hash", key(v().code)]]} />}</Show>
    </form>
  </details>;
}

/** The same account fields as the connected desk, with a local shape key.
 * The browser replay computes public words, never a node-ready circuit proof. */
export function LiftedTransition(p: { before: State; result: Executed; trust: Trust }) {
  const from = () => p.before.evm, to = () => p.result.state.evm;
  return <details class="settings" data-testid="ia-transition">
    <summary>Lifted EVM state change</summary>
    <Facts of={[
      ["Token", <>{p.trust.token.symbol} {key(hex(p.trust.token.address))}</>],
      ["State root", <>{key(hex(from().commitment))} → {key(hex(to().commitment))}</>],
      ["Account sequence", `${from().nonce} → ${to().nonce}`],
      ["SSQMOSVK1 shape key", key(hex(from().vk))],
      ["Transfer digest", key(hex(p.result.publicWords.slice(96, 128)))],
      ["Public words", String(p.result.publicWords.length / 8)],
    ]} />
    <p class="fine">This local EvmVkAccount uses the captured token code hash and transfer layout. A connected account needs a trie witness or an admitted WETH9 circuit proof.</p>
    <a href="#/apps/evm/new">Open EVM accounts</a>
  </details>;
}

function Step(p: { chain: Chain; account: EvmAccount }) {
  const a = () => p.account;
  const [payer, setPayer] = createSignal(false), [pool, setPool] = createSignal(false), [change, setChange] = createSignal(false);
  return <div class="columns">
    <Panel title="Lifted EVM account" class="ia-account" side={<small>Connected node</small>}>
      <Facts of={[["State root", key(a().root)], ["Step sequence", a().seq], ["Chain ID", a().chain],
        ["Token", key(a().token)], ["Reserve", key(a().reserve)], ["Units per asset", a().unit],
        ["SSQMOSVK1 key", key(a().vk)], ["Witness", a().verifiedWeth9 ? "Trie or verified WETH9 circuit" : "Token storage trie"],
        ["Gas used", "Not published by this node"]]} />
      <For each={a().port}>{v => <p>{v.amount} units of asset {v.asset}</p>}</For>
      <TokenProof account={a()} />
      <details class="chapter"><summary>Circuits admitted by this node</summary>
        <For each={directory(p.chain).evm()?.admittedCircuits} fallback={<p>None listed.</p>}>{d => <p>{key(d)}</p>}</For>
      </details>
    </Panel>
    <Panel title="Advance one step" note="Use a proof for the current sequence and root. The ledger fee is in lamports.">
      <Dispatch chain={p.chain} name="step" scope={[a().address, a().root, a().seq].join("/")} prepare={f => {
        const request = evmStep(a(), f);
        return { request, facts: [["Account", address(a().address)], ["Next step", String(BigInt(a().seq) + 1n)],
          ["Current root", key(a().root)], ["Proposed root", key(request.after_root_hex)], ["Signed movement", String(request.moved.n)],
          ["Fee", sol(request.fee.n)], ["Proof", request.evm_proof_hex.startsWith("01") ? "WETH9 circuit" : "Trie witness"]] };
      }}>
        <Input name="moved" label="Signed movement in asset units" />
        <Input name="after_root_hex" label="Resulting state root in hex" />
        <Input name="evm_proof_hex" label="EVM proof in hex" area />
        <SaltFee />
        <label><input name="payer" type="checkbox" onChange={e => setPayer(e.currentTarget.checked)} /> Include a signed payer</label>
        <Show when={payer()}>
          <Input name="payer_account" label="Payer account in hex" /><Input name="new_commitment" label="Next commitment in hex" />
          <Input name="amount_delta" label="Signed payer amount" />
          <Input name="lamports_delta" label="Additional lamport change" initial="0" />
          <Input name="signer_pubkey_hex" label="Payer public key in hex" /><Input name="signature_hex" label="Payer signature in hex" area />
        </Show>
        <Show when={a().asset === "0"}>
          <label><input name="pool_spend" type="checkbox" onChange={e => setPool(e.currentTarget.checked)} /> Include a shielded pool spend</label>
          <Show when={pool()}>
            <Input name="out" label="Pool payout in lamports" /><Input name="spend_wire_hex" label="Spend proof in hex" area />
            <Input name="admission_hex" label="Credential admission in hex (optional)" area />
            <label><input name="change" type="checkbox" checked={change()} onChange={e => setChange(e.currentTarget.checked)} /> Include change</label>
            <Show when={change()}>
              <Input name="commitment_hex" label="Note commitment in hex" /><Input name="leaf_index" label="Leaf index" />
              <Input name="ciphertext_hex" label="Ciphertext in hex" area /><Input name="body_hex" label="Note body in hex" area />
              <Input name="sealed_hex" label="Sealed data in hex (optional)" area />
            </Show>
          </Show>
        </Show>
      </Dispatch>
    </Panel>
  </div>;
}

export function KernelEvm(p: { chain: Chain; kind: string; address?: string; floor?: string | null | undefined }) {
  const dir = directory(p.chain), evm = () => p.kind === "evm";
  const item = () => p.address ? dir.at(p.address) : undefined;
  const contract = () => { const t = item(); return t?.kind === "kernel" ? t.of : undefined; };
  const account = () => { const t = item(); return t?.kind === "evm" ? t.of : undefined; };
  return <>
    <Show when={!p.address}><nav class="crumbs"><a href="#/apps">Apps</a></nav>
      <h1>{evm() ? "Create EVM account" : "Create kernel bounty"}</h1></Show>
    <Show when={evm()}>
      <p class="note">Model a four-leg transaction with captured block proofs in the atomic composer. <a href="#/markets/interchain/base">Base swap</a> or <a href="#/markets/interchain/robinhood">Robinhood collar</a></p>
    </Show>
    <Show when={!evm() && !p.address}><KernelPreview /></Show>
    <Show when={!evm()}><p class="note">Kernel actions require a direct node. The public front refuses them. Use external signatures in hex and keep private keys out of these fields. <a href="#/network/node">Check node</a></p></Show>
    <Switch>
      <Match when={evm() && dir.evm() === undefined}><p role="status">Reading EVM accounts…</p></Match>
      <Match when={evm() && dir.evm() === null}><p role="alert">EVM account data unavailable. <button type="button" onClick={() => void dir.refreshEvm()}>Retry</button></p></Match>
      <Match when={account()}>{a => <Step chain={p.chain} account={a()} />}</Match>
      <Match when={contract()}>{c => <Kernel chain={p.chain} contract={c()} floor={p.floor} />}</Match>
      <Match when={!p.address && !evm() && !p.chain.runs().contracts}><p role="status">Kernel bounties are inactive on this network.</p></Match>
      <Match when={!p.address}><Create chain={p.chain} evm={evm()} /></Match>
    </Switch>
  </>;
}
