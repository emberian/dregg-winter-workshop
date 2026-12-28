// SPDX-License-Identifier: AGPL-3.0-or-later
import { For, Show, createMemo, createSignal } from "solid-js";
import type { Markets } from "../../wallet-ext/src/node";
import type { PortfolioMarket } from "../../wallet-ext/src/portfolio";
import type { Chain } from "../chain";
import { base58, short, sol, units } from "../format";
import { hallLink, listed, open, review, sources, type Review, type Terms } from "../lib/partition_open";
import { marketReady } from "../lib/settlement";
import { Facts, Field, Go, Panel, doing } from "../ui";

type Desk = { chain: Chain; of: Markets };

function enrolled(p: Desk) {
  return p.chain.network()?.oneTime ? sources(p.of).filter(v =>
    marketReady(p.chain, p.of, "claims", v.address, v) &&
    !!v.hall && marketReady(p.chain, p.of, "hall", v.hall.address, v.hall)) : [];
}

export function OpenLink(p: Desk) {
  return <Show when={enrolled(p).length}>
    <p><a class="button" href="#/markets/new">Open a public binary market</a></p>
  </Show>;
}

const whole = (s: string) => {
  if (!/^[1-9]\d{0,19}$/.test(s.trim())) throw new Error("Use positive whole numbers for the cutoff and slots.");
  return BigInt(s);
};

export function PartitionOpen(p: Desk & { refresh: () => void }) {
  const choices = createMemo(() => enrolled(p));
  const [feed, select] = createSignal(""), [cut, cutoff] = createSignal(""), [price, setPrice] = createSignal("0.1");
  const [close, setClose] = createSignal(""), [deadline, setDeadline] = createSignal("");
  const [preview, show] = createSignal<Review>(), [created, confirmed] = createSignal<Review>();
  const selected = () => choices().find(x => x.feed.address === feed());
  const choose = (v?: PortfolioMarket) => {
    select(v?.feed.address ?? "");
    setClose(v?.publicationSlot ?? "");
    setDeadline(v ? String(BigInt(v.publicationSlot) + 50n) : "");
  };
  choose(choices()[0]);
  const data = () => {
    const source = selected(), q = units(price(), 9);
    if (!source) throw new Error("Choose a current reporter feed.");
    if (!q) throw new Error("Enter a positive set price with up to nine decimal places.");
    const terms: Terms = { feed: feed(), cut: whole(cut()), q, closes: whole(close()), deadline: whole(deadline()) };
    return { source, terms };
  };
  const inspect = doing(async () => {
    const { source, terms } = data();
    show(await review(p.chain.node(), terms, source, p.of.slot));
  });
  const create = doing(async () => {
    const r = preview();
    if (!r) throw new Error("Review your terms first.");
    const { source, terms } = data();
    await open(p.chain.node(), terms, source, p.of.slot, r);
    confirmed(r);
    p.refresh();
  });
  const find = doing(async () => {
    const r = preview();
    if (!r || !listed(await p.chain.node().markets(), r)) throw new Error("The node has not listed both reviewed accounts yet.");
    confirmed(r);
    p.refresh();
  });
  const busy = () => [inspect, create, find].some(job => job.state().is === "busy");
  const reset = () => { show(undefined); confirmed(undefined); inspect.clear(); create.clear(); find.clear(); };

  return <Show when={created()} fallback={<div class="columns">
    <Panel title="Public binary market" note="Open an empty issuer and a single trading batch. Opening spends nothing. Orders and accounts will be public.">
      <Show when={choices().length || preview()} fallback={<p role="status">This node has no enrolled feed with enough time left for new orders. <a href="#/markets">View markets</a></p>}>
        <fieldset class="form" disabled={busy()} onInput={reset}>
          <label>Reporter feed
            <select value={feed()} onChange={e => { reset(); choose(choices().find(v => v.feed.address === e.currentTarget.value)); }}>
              <option value="">Choose a feed</option>
              <For each={choices()}>{v => <option value={v.feed.address} selected={feed() === v.feed.address}>Slot {v.publicationSlot} · {short(base58(v.feed.address))}</option>}</For>
            </select>
          </label>
          <Field name="Cutoff" value={cut()} set={cutoff} numeric help="A whole number in the reporters’ units." />
          <Field name="Price per set" unit="SOL" value={price()} set={setPrice} numeric />
          <Field name="Stop taking orders at slot" value={close()} set={setClose} numeric />
          <Field name="Resolution deadline slot" value={deadline()} set={setDeadline} numeric />
          <p>Current slot {p.of.slot}. Leave one order slot after creation. Allow at least five slots after publication for resolution.</p>
        </fieldset>
        <Show when={!preview()}>
          <Go of={inspect} name="Review market" busy="Checking terms…" disabled={!selected() || !cut()} />
        </Show>
      </Show>
    </Panel>
    <div class="stack">
      <Panel title="Who decides the outcome">
        <p>Two of the three reporters must sign the same number in the publication slot. You are relying on their report. The proof checks the signatures and payout rule. It cannot establish that the reported number is true.</p>
        <Show when={selected()}>{v => <Facts of={[
          ["Feed", <code>{base58(v().feed.address)}</code>], ["Publication slot", v().publicationSlot],
          ...v().feed.reporters.map((a, i): [string, string] => ["Reporter " + (i + 1), base58(a)]),
        ]} />}</Show>
      </Panel>
      <Show when={preview()}>{r => <Panel title="Confirm permanent terms">
        <Facts of={[
          ["Issuer", <code>{base58(r().address)}</code>], ["Hall", <code>{base58(r().hall)}</code>],
          ["Last order slot", String(BigInt(r().closes) - 1n)], ["Publication slot", r().publicationSlot],
          ["Below " + r().cut, "First claim pays " + sol(r().q)],
          [r().cut + " or above", "Second claim pays " + sol(r().q)],
        ]} />
        <p>The other claim pays zero. If publication fails or the issuer has no resolution before slot {r().deadline}, each set pays {sol(r().failurePrices[0]!)} to the first claim and {sol(r().failurePrices[1]!)} to the second from that slot onward.</p>
        <Go of={create} name="Open public market" busy="Waiting for the node…" disabled={!selected() || busy() || create.state().is === "unconfirmed"} />
        <Show when={create.state().is === "unconfirmed"}>
          <Go of={find} name="Check the listing" quiet disabled={busy()} />
        </Show>
      </Panel>}</Show>
    </div>
  </div>}>{r => <Panel title="Market listed">
    <p>The node lists both accounts. This confirms the listing at the node. L1 settlement is separate.</p>
    <Facts of={[["Issuer", base58(r().address)], ["Hall", base58(r().hall)], ["Cutoff", r().cut], ["Set price", sol(r().q)]]} />
    <p><a class="button" href={hallLink(r().basisOf, r().hall)}>View or share this hall</a></p>
    <p><a href="#/markets/portfolio">Plan a two-market payout</a></p>
    <button type="button" class="text" onClick={reset}>Open another market</button>
  </Panel>}</Show>;
}
