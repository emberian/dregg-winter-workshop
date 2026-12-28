// SPDX-License-Identifier: AGPL-3.0-or-later
import { For, Match, Show, Switch, createSignal } from "solid-js";
import { hex } from "../../wallet-ext/src/wire";
import type { Chain } from "../chain";
import { base58, size, sol } from "../format";
import type { Executed, State, Trust } from "../interchain_atomic";
import { type KernelAct, kernelAction, kernelCreate, kernelTerms, refundLimit } from "../lib/kernel_evm";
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
              <Input name="signature_hex" label={(kind === "kernel_bounty_pay" ? "Owner" : "Sponsor") + " signature in hex"} area
                help="On a proof network, over the leg of the signer's own account in this payment. See the request format." />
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

function Create(p: { chain: Chain }) {
  return <div class="columns">
    <Panel title="Register a kernel">
      <Dispatch chain={p.chain} name="kernel bounty" scope="kernel" prepare={f => {
        const request = kernelCreate(f), t = kernelTerms(request.terms_hex);
        return { request, facts: [["Owner", address(t.owner)], ["Sponsor", address(t.sponsor)], ["Reward per unit", sol(t.reward)],
          ["Given words", String(t.given)], ["Weights", t.weights.join(", ")], ["Step / node limits", t.steps + " / " + t.nodes], ["Number", String(t.number)]] };
      }}>
        <Input name="terms_hex" label="Kernel terms in hex" area help="136 bytes from write_kernel_bounty_terms" />
        <Files />
      </Dispatch>
    </Panel>
    <Panel title="Starting balance">
      <p>A new kernel starts with zero principal and bounty. After creation, open its account to fund it.</p>
      <a href="#/docs/http-api/kernel-bounties">Request format and proof scope</a>
    </Panel>
  </div>;
}

/** The account fields of a lifted token state, with a local shape key.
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
    <p class="fine">This local model uses the captured token code hash and transfer layout. A registered EVM program needs a proof for its pinned circuit and custody ports.</p>
    <a href="#/apps/programs">Deploy or call an EVM circuit</a>
  </details>;
}

export function Kernels(p: { chain: Chain; address?: string; floor?: string | null | undefined }) {
  const dir = directory(p.chain);
  const contract = () => { const t = p.address ? dir.at(p.address) : undefined; return t?.kind === "kernel" ? t.of : undefined; };
  return <>
    <Show when={!p.address}><nav class="crumbs"><a href="#/apps">Apps</a></nav><h1>Create kernel bounty</h1><KernelPreview /></Show>
    <p class="note">Kernel actions require a direct node. The public front refuses them. Use external signatures in hex and keep private keys out of these fields. <a href="#/network/node">Check node</a></p>
    <Switch>
      <Match when={contract()}>{c => <Kernel chain={p.chain} contract={c()} floor={p.floor} />}</Match>
      <Match when={!p.address && !p.chain.runs().contracts}><p role="status">Kernel bounties are inactive on this network.</p></Match>
      <Match when={!p.address}><Create chain={p.chain} /></Match>
    </Switch>
  </>;
}
