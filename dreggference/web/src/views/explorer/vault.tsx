// SPDX-License-Identifier: AGPL-3.0-or-later
// The vault as Solana has it: what it holds and owes, who may settle, when anybody could freeze it, and what a holder can do then without the network's help.
import { For, Show } from "solid-js";
import type { Chain } from "../../chain";
import { type Vault as At, apart, between, live } from "../../explorer";
import { base58, count, decimal, some, sol } from "../../format";
import { Copy, type Fact, Facts, Panel, TheoremChip } from "../../ui";
import { Finality, ProducersPanel } from "../producers";
import { Above, Key, Reference, Sent, When, acted, day, seconds } from "./parts";

/** $DREGG has six decimals. */
const stake = (n: string) => decimal(BigInt(n), 6) + " DREGG";

function Alone(p: { chain: Chain; v: At & { read: true } }) {
  const v = () => p.v, now = () => p.chain.status()?.l1_slot ?? v().slot, wait = () => v().freezes_slot === null ? undefined : between(now(), v().freezes_slot!, v().slot_ms);
  return <Panel title="If the network stops" side={<a href="#/docs/user-manual/when-no-batch-comes-any-more">Recovery guide</a>}>
    <dl class="rights">
      <dt>Collect a withdrawal</dt>
      <dd>Anyone can claim a settled withdrawal. The SOL goes to the address in the batch.</dd>
      <Show when={!v().frozen} fallback={<>
        <dt>Recover a deposit</dt><dd>Anyone can return a deposit that no batch took.</dd>
      </>}>
        <dt>Settle a batch</dt><dd>Anyone with the batch and its {v().settles_by === "proof" ? "signatures and proof" : "signatures"} can submit it.</dd>
        <dt>Freeze the vault</dt>
        <dd><Show when={v().freezes_slot !== null} fallback="This vault has no freeze deadline.">
          <Show when={v().freezes_slot! > now()} fallback={<b data-tone="bad">The freeze deadline has passed.</b>}>
            Anyone can freeze the vault in <strong>{apart(now(), v().freezes_slot!, v().slot_ms)}</strong>{wait() !== undefined && <> on {day(Date.now() + wait()!)}</>} if no further batch settles.
          </Show>
        </Show></dd>
      </Show>
      <dt>Recover SOL after a freeze</dt>
      <dd>Use <code>solana-squared escape</code> with your key file or recovery code and evidence from the last settled state. The web wallet cannot do this. Funds left in pools, order books and other markets cannot be recovered this way.</dd>
    </dl>
  </Panel>;
}

export function Vault(p: { chain: Chain }) {
  const { chain } = p, at = live<At>(chain, () => "/vault"), v = () => { const x = at.value(); return x?.read ? x : undefined; }, s = () => chain.status()?.vault;
  const how = (x: At & { read: true }) => x.settles_by === "proof" ? "A proof of each batch, which the vault checks" : x.settles_by === "run" ? "Running each batch on Solana" : "The committee's signatures";
  const events = () => (v()?.events ?? []).flatMap(e => e.acts.flatMap(a => { const text = acted(a); return text && !["deposit", "entry", "paid", "settled"].includes(a.is) ? [{ e, text }] : []; }));
  const now = () => chain.status()?.l1_slot ?? v()!.slot, last = () => between(v()!.last_settled_slot, now(), v()!.slot_ms);
  return <Show when={v()} fallback={<p class={at.error() ? "banner" : "empty wait"} role="status">{at.error() ?? (at.value() ? "This node could not read the vault on Solana." : "Reading the vault from Solana…")}</p>}>{v => <>
    <Show when={v().frozen}><p class="banner" role="alert">The vault is permanently frozen.</p></Show>
    <div class="columns"><div class="stack wide">
      <Panel title="Vault on Solana" side={<a href="#/network/moves">View transfers</a>}>
        <Facts of={[
          ["Held", <strong>{sol(v().held_lamports)}</strong>],
          ["Owed to accounts", s()?.owed_lamports == null ? "Unavailable" : sol(s()!.owed_lamports!), s()?.solvent === false ? "bad" : undefined],
          ["Vault", <Above chain={chain} of={v().vault} />], ["Program", <Above chain={chain} of={v().program} />], ["State", <Key of={v().state} what="the state's root" />], ["Batches settled", count(v().next_batch)],
        ["Last settlement", v().next_batch === 0 ? "none yet" : last() === undefined ? apart(v().last_settled_slot, now(), null) + " ago" : <When at={Date.now() - last()!} />], ["Deposits", `${count(v().deposits)}, ${v().waiting.length ? count(v().waiting.length) : "none"} waiting`],
        ["Settlement method", how(v())], ...(v().room ? [["Batch limits", `${some(v().room!.transactions, "transaction")}, ${some(v().room!.deposits, "deposit")}, ${some(v().room!.exits, "withdrawal")}`]] : [])] as Fact[]} /></Panel>
      <p class="fine"><a href="#/network/participants">Committee and stake</a> <a href="#/network/batches">Settled batches</a></p>
      <Show when={events().length}><Panel title="Vault events">
        <table class="stacks"><thead><tr><th scope="col">When</th><th scope="col">Event</th><th scope="col">Transaction</th></tr></thead><tbody><For each={events()}>{x => <tr><td data-name="When"><When at={seconds(x.e.at)} /></td><td data-name="Event">{x.text}</td><td data-name="Transaction"><Sent chain={chain} of={x.e.signature} /></td></tr>}</For></tbody></table></Panel></Show>
    </div><div class="stack">
      <Alone chain={chain} v={v()} />
    </div></div>
    <Reference chain={chain} paths={["/explore/vault"]}>
      <p>In the vault model, a frozen vault has enough lamports to pay its holders. <a href="#/docs/architecture/what-is-proved">What the proof covers</a></p>
      <TheoremChip name="windout_solvent" path="panzk/lean/PanZk/Zkvm/SolanaSquaredBook/WindOut.lean" />
    </Reference>
  </>}</Show>;
}

/** The node reports producers and votes. Membership and stake come from the vault. */
export function Participants(p: { chain: Chain }) {
  const { chain } = p, at = live<At>(chain, () => "/vault");
  const vault = () => { const v = at.value(); return v?.read ? v : undefined; };
  return <>
    <Show when={chain.producers()}>{of => <div class="columns">
      <div class="stack wide"><ProducersPanel of={of()} /></div>
      <Finality of={of()} />
    </div>}</Show>
    <Show when={vault()} fallback={<p class="empty" role="status">
      {at.error() ?? (at.value() ? "Committee and stake data unavailable." : "Loading committee and stake…")}
    </p>}>{v => <div class="columns">
      <div class="stack wide">
      <Show when={v().committee?.size ? v().committee : undefined} fallback={<p class="empty">This vault does not list a committee quorum.</p>}>{c => <Panel title="Committee" note={<>{c().quorum} of {c().size} members must sign each batch.</>}>
        <table class="stacks"><thead><tr><th scope="col">Member</th><th scope="col">Key</th><th scope="col" class="n">Signed in last {count(c().counted)}</th></tr></thead>
          <tbody><For each={c().members}>{(m, i) => <tr><td data-name="Member">{i() + 1}</td><td data-name="Key"><Copy text={base58(m.key)} what="the member's key" head={8} tail={6} /></td><td class="n" data-name={"Signed in last " + count(c().counted)}>{count(m.signed)}</td></tr>}</For></tbody></table>
        <p class="fine">Epoch {count(c().epoch)}. Only the first {c().quorum} signatures count toward each batch. Members rotate keys at each handover.</p></Panel>}</Show>
      </div>
      <Panel title="Stake" note="The operator's stake is lost if it signs two different batches for one place."><Facts of={[["Staked", stake(v().staked)], ["Minimum", stake(v().min_bond)]]} />
        <For each={v().stakers}>{x => <Facts of={[["Staker", <Above chain={chain} of={x.key} />], ["Bonded", stake(x.bonded) + (x.convicted ? ", convicted" : "")], ...(x.unbonding !== "0" ? [["Leaving", stake(x.unbonding)]] : [])] as Fact[]} />}</For></Panel>
    </div>}</Show>
    <p class="fine"><a href="#/network/vault">View vault on Solana</a></p>
    <Reference chain={chain} paths={["/status", "/explore/vault"]}>
      <p>The chain selection theorem assumes bounds on how often honest producers win slots. <a href="#/docs/consensus">Assumptions and limits</a></p>
      <TheoremChip name="Run.theorem2_ssq" path="panzk/lean/PanZk/Zkvm/Samasika/Theorem2.lean" />
    </Reference>
  </>;
}
