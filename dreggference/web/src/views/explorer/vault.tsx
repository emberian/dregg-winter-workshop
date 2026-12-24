// SPDX-License-Identifier: AGPL-3.0-or-later
// The vault as Solana has it: what it holds and owes, who may settle, when anybody could freeze it, and what a holder can do then without the network's help.
import { For, Show } from "solid-js";
import type { Chain } from "../../chain";
import { type Vault as At, apart, between, live } from "../../explorer";
import { base58, count, decimal, some, sol } from "../../format";
import { Copy, type Fact, Facts, Panel } from "../../ui";
import { Above, Key, Sent, When, acted, day, seconds } from "./parts";

/** $DREGG has six decimals. */
const stake = (n: string) => decimal(BigInt(n), 6) + " DREGG";

function Alone(p: { chain: Chain; v: At & { read: true } }) {
  const v = () => p.v, now = () => p.chain.status()?.l1_slot ?? v().slot, wait = () => v().freezes_slot === null ? undefined : between(now(), v().freezes_slot!, v().slot_ms);
  return <Panel title="If the network stops" note={v().frozen ? "The vault is frozen for good. What the last settled batch says of an account is what its holder can take out." : "What the vault program on Solana lets a holder do without the operator."}>
    <dl class="rights">
      <dt>Collect a withdrawal</dt><dd><b data-tone="good">Now.</b> Once a batch has settled, anybody can have Solana pay what it pays out. The SOL can only go to the address in the batch.</dd>
      <Show when={!v().frozen} fallback={<><dt>Take the account's SOL</dt><dd><b data-tone="good">Now.</b> The holder signs where it should go, and shows the vault the account's path under the last settled state. The command is <code>solana-squared escape</code>, for accounts under a key whose file you have. The wallet of this site cannot do it yet.</dd>
        <dt>Take back a deposit</dt><dd><b data-tone="good">Now,</b> if no batch had taken it in. Anybody can have Solana send it back.</dd></>}>
        <dt>Settle a batch</dt><dd><b data-tone="good">Now,</b> for whoever has the batch, its {v().settles_by === "proof" ? "signatures and its proof" : "signatures"}. It does not have to be the operator.</dd>
        <dt>Freeze the vault</dt><dd><Show when={v().freezes_slot !== null} fallback="Never: this vault was opened without a time for it."><Show when={v().freezes_slot! > now()} fallback={<b data-tone="bad">Now: no batch has settled for too long.</b>}><b>In {apart(now(), v().freezes_slot!, v().slot_ms)},</b>{wait() !== undefined && <> on {day(Date.now() + wait()!)},</>} if no batch settles before then. Each batch starts the time again.</Show></Show></dd>
        <dt>Take the account's SOL</dt><dd>After that. The holder signs where it should go, and shows the vault the account's path in the last settled state. Any node that kept that state can give the path. The wallet of this site cannot do it yet. Deposits that no batch took go back.</dd></Show>
    </dl></Panel>;
}

export function Vault(p: { chain: Chain }) {
  const { chain } = p, at = live<At>(chain, () => "/vault"), v = () => { const x = at.value(); return x?.read ? x : undefined; }, s = () => chain.status()?.vault;
  const how = (x: At & { read: true }) => x.settles_by === "proof" ? "A proof of each batch, which the vault checks" : x.settles_by === "run" ? "Running each batch on Solana" : "The committee's signatures";
  const events = () => (v()?.events ?? []).flatMap(e => e.acts.flatMap(a => { const text = acted(a); return text && !["deposit", "entry", "paid", "settled"].includes(a.is) ? [{ e, text }] : []; }));
  const now = () => chain.status()?.l1_slot ?? v()!.slot, last = () => between(v()!.last_settled_slot, now(), v()!.slot_ms);
  return <Show when={v()} fallback={<p class={at.error() ? "banner" : "empty wait"} role="status">{at.error() ?? "Reading the vault from Solana…"}</p>}>{v => <>
    <p class="lead">{v().frozen ? "The vault is frozen for good." : <>The vault holds {sol(v().held_lamports)}{s()?.owed_lamports != null && (s()!.solvent ? <>, which covers all {sol(s()!.owed_lamports!)} that accounts here have</> : <b data-tone="bad">, and owes {sol(s()!.owed_lamports!)}</b>)}.</>}</p>
    <div class="columns"><div class="stack wide"><Alone chain={chain} v={v()} />
      <Show when={v().committee}>{c => <Panel title={chain.producers() ? "Producers" : "Committee"} note={<>A batch needs the signatures of {c().quorum} of {c().size} members. They say that its data was published{v().settles_by === "proof" ? "; that its payments are correct is proved" : ", and that its payments are correct"}.</>}>
        <table><thead><tr><th scope="col">Member</th><th scope="col">Key</th><th scope="col" class="n">Signed, of the last {count(c().counted)}</th></tr></thead>
          <tbody><For each={c().members}>{(m, i) => <tr><td>{i() + 1}</td><td><Copy text={base58(m.key)} what="the member's key" head={8} tail={6} /></td><td class="n">{count(m.signed)}</td></tr>}</For></tbody></table>
        <p class="fine">Epoch {count(c().epoch)}. The first {c().quorum} signatures to arrive go into a batch, so a member that is always a moment later signs few. At each hand-over the members make new keys and give up the old ones.</p></Panel>}</Show>
      <Show when={events().length}><Panel title="What else happened to the vault">
        <table class="stacks"><thead><tr><th scope="col">When</th><th scope="col">What</th><th scope="col">Transaction</th></tr></thead><tbody><For each={events()}>{x => <tr><td class="n"><When at={seconds(x.e.at)} /></td><td>{x.text}</td><td><Sent chain={chain} of={x.e.signature} /></td></tr>}</For></tbody></table></Panel></Show>
    </div><div class="stack">
      <Panel title="On Solana"><Facts of={[["Vault", <Above chain={chain} of={v().vault} />], ["Program", <Above chain={chain} of={v().program} />], ["State", <Key of={v().state} what="the state's root" />], ["Batches settled", count(v().next_batch)],
        ["Last one", v().next_batch === 0 ? "none yet" : last() === undefined ? apart(v().last_settled_slot, now(), null) + " ago" : <When at={Date.now() - last()!} />], ["Deposits", `${count(v().deposits)}, ${v().waiting.length ? count(v().waiting.length) : "none"} waiting`],
        ["Settles by", how(v())], ...(v().room ? [["Room in a batch", `${some(v().room!.transactions, "transaction")}, ${some(v().room!.deposits, "deposit")}, ${some(v().room!.exits, "withdrawal")}`]] : [])] as Fact[]} /></Panel>
      <Panel title="Stake" note="The operator's stake is lost if it signs two different batches for one place."><Facts of={[["Staked", stake(v().staked)], ["Least", stake(v().min_bond)]]} />
        <For each={v().stakers}>{x => <Facts of={[["Staker", <Above chain={chain} of={x.key} />], ["Has", stake(x.bonded) + (x.convicted ? ", convicted" : "")], ...(x.unbonding !== "0" ? [["Leaving", stake(x.unbonding)]] : [])] as Fact[]} />}</For></Panel>
    </div></div>
  </>}</Show>;
}
