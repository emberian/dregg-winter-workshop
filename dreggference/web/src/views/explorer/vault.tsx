// SPDX-License-Identifier: AGPL-3.0-or-later
// The vault as Solana has it: what it holds and owes, who may settle, when anybody could freeze it, and what a holder can do then without the network's help.
import { For, Show, createSignal } from "solid-js";
import type { Chain } from "../../chain";
import { type Vault as At, apart, between, live } from "../../explorer";
import { base58, count, decimal, some, sol } from "../../format";
import { FOLLOWER, followerPlace } from "../../lib/way_out";
import { Badge, Copy, DepthBar, type Fact, Facts, Metric, MetricStrip, Panel, ProvenanceFooter, TheoremChip } from "../../ui";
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
        <dt>Settle a batch</dt><dd>Anyone with the batch and its signatures and proof can submit it.</dd>
        <dt>Freeze the vault</dt>
        <dd><Show when={v().freezes_slot !== null} fallback="This vault has no freeze deadline.">
          <Show when={v().freezes_slot! >= now()} fallback={<b data-tone="bad">The freeze deadline has passed.</b>}>
            Anyone can freeze the vault in <strong>{apart(now(), v().freezes_slot!, v().slot_ms)}</strong>{wait() !== undefined && <> on {day(Date.now() + wait()!)}</>} if no further batch settles.
          </Show>
        </Show></dd>
      </Show>
      <dt>Where to ask when the network is gone</dt>
      <dd>{followerPlace()}<Show when={FOLLOWER}> <Copy text={FOLLOWER} what="backup follower URL" head={40} tail={0} /></Show> <a href="#/docs/following/leave-with-what-you-kept">Leave through a follower</a></dd>
      <dt>Recover SOL and bridged tokens after a freeze</dt>
      <dd>Open <a href="#/you/escape">Frozen exit</a> in the web wallet (works for passkey and recovery-code wallets alike, covering SOL, bridged tokens, private notes, and un-opened payment links using either a light client or coded ZODA stripes) — or run <code>solana-squared escape</code> with <code>--recovery-code</code>, <code>--link</code>, <code>--signer-key</code>, or a browser-exported <code>--bundle</code>.</dd>
    </dl>
  </Panel>;
}

export function Vault(p: { chain: Chain }) {
  const { chain } = p, at = live<At>(chain, () => "/vault"), v = () => { const x = at.value(); return x?.read ? x : undefined; }, s = () => chain.status()?.vault;
  // /status and /explore/vault can straddle a settlement or a deposit.
  const matched = () => {
    const status = s(), vault = v();
    return status && vault && status.seq === vault.next_batch && status.held_lamports === vault.held_lamports &&
      status.inbox === vault.taken && status.deposits_waiting === vault.waiting.length ? status : undefined;
  };
  const [expanded, setExpanded] = createSignal(false);
  const events = () => (v()?.events ?? []).flatMap(e => e.acts.flatMap(a => { const text = acted(a); return text && !["deposit", "entry", "paid", "settled"].includes(a.is) ? [{ e, text }] : []; }));
  const now = () => chain.status()?.l1_slot ?? v()!.slot, last = () => between(v()!.last_settled_slot, now(), v()!.slot_ms);
  return <Show when={v()} fallback={<p class={at.error() ? "banner" : "empty wait"} role="status">{at.error() ?? (at.value() ? "This node could not read the vault on Solana." : "Reading the vault from Solana…")}</p>}>{v => <>
    <Show when={v().frozen}><p class="banner" role="alert">The vault is permanently frozen.</p></Show>
    <div class="vault-state">
      <MetricStrip label="Solana vault state">
        <Metric label="Held on Solana" value={sol(v().held_lamports)} />
        <Metric label="Owed to accounts" value={matched()?.owed_lamports == null ? "Unavailable" : sol(matched()!.owed_lamports!)} />
        <Metric label="Last settled batch" value={v().next_batch ?
          <a href={"#/network/batch/" + (v().next_batch - 1)}>#{count(v().next_batch - 1)}</a> : "None yet"} />
        <Metric label="Deposits waiting" value={<a href="#/network/moves">{count(v().waiting.length)}</a>} />
      </MetricStrip>
      <Show when={matched()?.owed_lamports != null && matched()}>{status =>
        <DepthBar label="Vault obligations" value={BigInt(status().owed_lamports!)} limit={BigInt(v().held_lamports)}
          reading={sol(status().owed_lamports!) + " of " + sol(v().held_lamports)} />
      }</Show>
    </div>
    <div class="columns"><div class="stack wide">
      <Panel title="Vault on Solana" side={<Show when={matched()?.solvent != null}>
        <Badge kind={matched()?.solvent ? "ok" : "bad"}>{matched()?.solvent ? "Obligations covered" : "Below obligations"}</Badge>
      </Show>}>
        <Facts of={[
          ["Vault", <Above chain={chain} of={v().vault} />], ["Program", <Above chain={chain} of={v().program} />], ["State", <Key of={v().state} what="the state's root" />], ["Batches settled", count(v().next_batch)],
        ["Last settlement", v().next_batch === 0 ? "none yet" : last() === undefined ? apart(v().last_settled_slot, now(), null) + " ago" : <When at={Date.now() - last()!} />], ["Deposits", `${count(v().deposits)}, ${v().waiting.length ? count(v().waiting.length) : "none"} waiting`],
        ["Settlement method", "A proof of each batch, which the vault checks"], ...(v().room ? [["Batch limits", `${some(v().room!.transactions, "transaction")}, ${some(v().room!.deposits, "deposit")}, ${some(v().room!.exits, "withdrawal")}`]] : [])] as Fact[]} /></Panel>
      <nav class="related relation" aria-label="Vault activity"><a href="#/network/participants">Committee and stake</a>
        <a href="#/network/batches">Settled batches</a><a href="#/network/moves">Transfers</a></nav>
      <Show when={events().length}><Panel title="Vault events">
        <table class="stacks"><thead><tr><th scope="col">When</th><th scope="col">Event</th><th scope="col">Transaction</th></tr></thead><tbody><For each={expanded() ? events() : events().slice(0, 5)}>{x => <tr><td data-name="When"><When at={seconds(x.e.at)} /></td><td data-name="Event">{x.text}</td><td data-name="Transaction"><Sent chain={chain} of={x.e.signature} /></td></tr>}</For></tbody></table>
        <Show when={events().length > 5}><button type="button" class="text" aria-expanded={expanded()} onClick={() => setExpanded(!expanded())}>
          {expanded() ? "Show latest five" : "Show all " + count(events().length) + " events"}
        </button></Show>
      </Panel></Show>
    </div><div class="stack">
      <Alone chain={chain} v={v()} />
    </div></div>
    <ProvenanceFooter paths={["/explore/vault", "/status"]}>
      <p>In the vault model, a frozen vault has enough lamports to pay its holders. <a href="#/docs/architecture/what-is-proved">What the proof covers</a></p>
      <TheoremChip name="windout_solvent" path="panzk/lean/PanZk/Zkvm/SolanaSquaredBook/WindOut.lean" />
    </ProvenanceFooter>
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
      <Panel title="Stake" note="Whoever signs two blocks for one slot, or two different finality statements with the same number, loses the stake that is still at risk."><Facts of={[["Staked", stake(v().staked)], ["Minimum", stake(v().min_bond)]]} />
        <For each={v().stakers}>{x => <Facts of={[["Staker", <Above chain={chain} of={x.key} />], ["Bonded", stake(x.bonded) + (x.convicted ? ", convicted" : "")], ...(x.unbonding !== "0" ? [["Leaving", stake(x.unbonding)]] : [])] as Fact[]} />}</For></Panel>
    </div>}</Show>
    <p class="fine"><a href="#/network/vault">View vault on Solana</a></p>
    <Reference chain={chain} paths={["/status", "/explore/vault"]}>
      <p>The chain selection theorem assumes bounds on how often honest producers win slots. <a href="#/docs/consensus">Assumptions and limits</a></p>
      <TheoremChip name="Run.theorem2_ssq" path="panzk/lean/PanZk/Zkvm/Samasika/Theorem2.lean" />
    </Reference>
  </>;
}
