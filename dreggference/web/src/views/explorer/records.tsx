// SPDX-License-Identifier: AGPL-3.0-or-later
// Node reports outside the account tree. Never allocate a single-use ticket to inspect its slab.
import { For, Match, Show, Switch, createMemo, createResource } from "solid-js";
import { watchProposal } from "../../lib/next_proposal";
import { type Chain, asked } from "../../chain";
import { base58, count, said, some } from "../../format";
import { type RecordSpan, chainHeads, ticketSlabs } from "../../objects";
import { Copy, Facts, Panel, type Fact } from "../../ui";
import { SealedOrders } from "../producers";
import { BookScope, RecordLink, Reference } from "./parts";

type Page = { chain: Chain; at: string };
type Manifest = { ticket_slab?: { epoch: number; threshold: number; tickets: number; roots_hex: string[] } | null };

export function Envelopes(p: Page) {
  const { chain } = p;
  const pin = () => chain.network()?.tickets;
  const stock = () => chain.status()?.ticket_slabs;
  const proposal = watchProposal(chain, () => !!chain.state()?.of, true);
  const slabs = createMemo(() => ticketSlabs(chain.status(), !!pin()));
  const orders = () => chain.state()?.window ?? [];
  const selected = () => slabs().find(s => p.at === "slab/" + s.slab);
  const intent = () => orders().find(o => p.at === "order/" + o.intent);
  const [manifest, { refetch }] = createResource(() => pin() && chain.network(), async network =>
    ({ network, first: (await asked<Manifest>(chain.node(), "/manifest")).ticket_slab }));
  const first = () => !manifest.error && manifest.latest?.network === chain.network() ? manifest.latest?.first : undefined;
  const unknown = <span class="quiet">Unreported</span>;
  const notes = () => chain.state()?.of;
  return <>
    <Show when={p.at}><p class="crumbs"><a href="#/network/sealed">All sealed orders</a></p></Show>
    <Show when={p.at && !selected() && !intent()}>
      <p class="notice">{p.at.startsWith("slab/") ? chain.status() ? "The node does not list this slab." : "Looking up ticket slabs…" :
          "The current window does not list this order."}</p>
    </Show>
    <Show when={slabs().length}>
      <Panel title="Single-use tickets" side={<a href="#/docs/trading/an-order-under-a-ticket">Seal an envelope</a>}>
        <Show when={chain.status()?.inputs}>{i =>
          <p>{some(i().sealed, "input set")} sealed. {i().opening ? "Opening the current set." : "No opening in progress."}</p>
        }</Show>
        <table class="stacks">
          <thead><tr><th scope="col">Slab</th><th scope="col">Epoch</th><th scope="col">Members registered</th><th scope="col">Issued</th></tr></thead>
          <tbody><For each={slabs()}>{s => <tr>
            <td data-name="Slab"><RecordLink item={{ kind: "slab", of: s }} />{s.wanted && " (requested)"}</td>
            <td data-name="Epoch">{s.slab === 0 ? first()?.epoch ?? s.epoch ?? "Unreported" : s.epoch}</td>
            <td data-name="Members registered">{s.slab === 0 ? first()?.roots_hex.length ?? s.registered ?? "Unreported" : s.registered ?? "Pending"}</td>
            <td data-name="Issued">{s.given == null ? "Unreported" : count(s.given) + " of " + count(stock()!.tickets)}</td>
          </tr>}</For></tbody>
        </table>
        <p class="fine">Issued tickets may go unused. The node reports openings by round for slot orders, with no per-slab total for envelopes.</p>
        <Show when={selected() ?? (slabs().length === 1 && !p.at ? slabs()[0] : undefined)}>{s =>
          <Show when={s().slab === 0} fallback={<p>Slab {s().slab} belongs to epoch {s().epoch}. The status report omits its member roots.</p>}>
            <Facts of={[["First slab digest", pin() ? <Copy text={pin()!} what="the first slab digest" /> : unknown]]} />
            <Show when={first()} fallback={<Show when={manifest.error}><p role="alert">Member roots unavailable. <button type="button" class="text" onClick={() => void refetch()}>Retry</button></p></Show>}>{m => <>
              <p>Opening requires {m().threshold} of {m().roots_hex.length} members.</p>
              <details class="settings"><summary>Member roots from the manifest</summary>
                <ol><For each={m().roots_hex}>{root => <li><Copy text={root} what="the member root" /></li>}</For></ol>
              </details>
            </>}</Show>
          </Show>
        }</Show>
      </Panel>
    </Show>
    <Show when={notes() || orders().length}>
      <Panel title="Private order window" side={<Show when={notes()}>{n => <a href={"#/markets/notes/" + base58(n().account)}>Private swaps</a>}</Show>}>
        <Show when={proposal.window()}>{w => <>
          <Facts of={[
            ["Next proposal", proposal.seq() ?? unknown],
            ["Batches with opening keys", w().first + "–" + (BigInt(w().endExclusive) - 1n)],
          ]} />
          <Show when={proposal.stop() || proposal.ahead()}>{line => <p role="status">{line()}</p>}</Show>
          <Show when={proposal.check()}>{check =>
            <button type="button" class="text" onClick={() => check()()}>Check next proposal</button>
          }</Show>
        </>}</Show>
        <Show when={orders().length} fallback={<p class="empty">No orders in the current window.</p>}>
          <table class="stacks">
            <thead><tr><th scope="col">Order</th><th scope="col">Last slot</th><th scope="col">Status</th></tr></thead>
            <tbody><For each={intent() ? [intent()!] : orders()}>{o => <tr>
              <td data-name="Order"><RecordLink item={{ kind: "order", of: o }} /></td>
              <td data-name="Last slot">{count(BigInt(o.until))}</td>
              <td data-name="Status">{o.shut ? <>Window closed without a trade<small class="under">{o.shut}</small></> :
                BigInt(o.until) < BigInt(chain.state()!.slot) ? "Expired" : "Waiting"}</td>
            </tr>}</For></tbody>
          </table>
          <Show when={intent()}>{o => <Copy text={o().intent} what="the public order identifier" />}</Show>
        </Show>
      </Panel>
    </Show>
    <Show when={chain.status()?.sealed} fallback={<p class="empty">This node has no slot order data.</p>}>
      {s => <SealedOrders chain={chain} of={s()} now={proposal.round()} many={!!chain.producers()} />}
    </Show>
    <Reference chain={chain} paths={["/status", "/next", "/state", "/network", ...(pin() ? ["/manifest"] : [])]}>
      <BookScope />
      <p>Registration, ticket counts and pending intents are node reports. Reading them does not verify a member’s keys.</p>
    </Reference>
  </>;
}

function Head(p: { row: RecordSpan }) {
  const r = () => p.row;
  return <Panel title={r().chain} side={<a href="#/markets">Markets</a>}>
    <Facts of={[
      ...(r().genesis ? [["Genesis", <Copy text={r().genesis!} what="genesis hash" />]] : [["Chain ID", r().id.slice(4)]]),
      ["Recorded", some(r().recorded, r().genesis ? "slot" : "block")],
      [r().genesis ? "Latest slot" : "Latest block", r().newest === undefined ? "None" : count(r().newest!)],
      ...(r().hash ? [["Hash", <Copy text={r().hash!} what="latest hash" />]] : []),
      ...(r().parents !== undefined ? [["Parent hashes to follow", count(r().parents!)]] : []),
    ] as Fact[]} />
    <Show when={r().finality}>{f => <Facts of={[
      ["Finalized beacon slot", count(f().slot)],
      ["Sync committee root", <Copy text={f().committee} what="committee root" />],
      ["Next committee", f().next ? <Copy text={f().next!} what="next committee root" /> : "Pending"],
    ]} />}</Show>
    <p class="fine">The node reports the records delivered so far. This feed does not report whether a relayer is online.</p>
  </Panel>;
}

export function Chains(p: Page) {
  const { chain } = p;
  const [records, { refetch }] = createResource(
    () => chain.network() && chain.runs().markets && chain.state() ? chain.url() + "/" + chain.state()!.batches : undefined,
    () => chainHeads(chain));
  const rows = () => !records.error && records.latest?.network === chain.network() ? records.latest?.rows : undefined;
  const selected = () => p.at ? rows()?.find(r => r.id === p.at) : rows()?.length === 1 ? rows()![0] : undefined;
  return <>
    <p class="lead">Market rules can use prices from other chains. <a href="#/docs/markets/nobody-says-the-number">How markets use chain evidence</a></p>
    <Show when={p.at}><a href="#/network/chains">All followed chains</a></Show>
    <Switch fallback={<p class="empty" role="status">Loading chain records…</p>}>
      <Match when={!chain.runs().markets}><p class="empty">This network has no markets.</p></Match>
      <Match when={records.error}><p class="banner" role="alert">
        Chain records unavailable. {said(records.error)}{" "}
        <button type="button" class="text" onClick={() => void refetch()}>Retry</button>
      </p></Match>
      <Match when={rows()}>{all => <>
        <Show when={!p.at && all().length > 1}>
          <table class="stacks">
            <thead><tr><th scope="col">Chain</th><th scope="col">Recorded</th><th scope="col">Latest height</th></tr></thead>
            <tbody><For each={all()}>{row => <tr>
              <td data-name="Chain"><RecordLink item={{ kind: "chain", of: row }} /> <Show when={row.genesis}>{g => <Copy text={g()} what="genesis hash" />}</Show></td>
              <td data-name="Recorded">{some(row.recorded, row.genesis ? "slot" : "block")}</td>
              <td data-name="Latest height">{row.newest === undefined ? "–" : count(row.newest)}</td>
            </tr>}</For></tbody>
          </table>
        </Show>
        <Show when={selected()}>{row => <Head row={row()} />}</Show>
        <Show when={!selected() && (p.at || !all().length)}><p class="empty">{p.at ? "The node does not list this chain." : "The node reports no followed chains."}</p></Show>
      </>}</Match>
    </Switch>
    <Reference chain={chain} paths={["/chains"]}>
      <BookScope />
      <p>The browser decodes the node’s stored heads. It does not verify external consensus or the freshness of a price.</p>
    </Reference>
  </>;
}
