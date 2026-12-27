// SPDX-License-Identifier: AGPL-3.0-or-later
import { createResource, createSignal, For, Show } from "solid-js";
import type { Session } from "../session";
import type { Chain } from "../chain";
import { CopyButton, Field, Go, doing } from "../ui";
import { envelope } from "../../wallet-ext/src/payword";

export function StreamingTabs(p: { chain: Chain; session: Session }) {
  const [request, setRequest] = createSignal(""), [mine, setMine] = createSignal(""), [tick, setTick] = createSignal("");
  const [price, setPrice] = createSignal(""), [count, setCount] = createSignal("16"), [life, setLife] = createSignal("100");
  const [tabs, { refetch }] = createResource(() => p.session.me()?.address, () => p.session.tabs());
  const slot = () => BigInt(p.chain.state()?.slot ?? "0");
  const total = () => /^[1-9]\d{0,18}$/.test(price()) && /^(?:[1-9]|1[0-6])$/.test(count()) ? BigInt(price()) * BigInt(count()) : 0n;
  const receive = doing(async () => setMine(await p.session.tabRequest()) && "Send this request to the payer.");
  const open = doing(async () => {
    try {
      return await p.session.act(l => l.openTab(request(), BigInt(price()), BigInt(count()), BigInt(life())));
    } finally { await refetch(); }
  });
  const close = doing(async () => {
    const result = await p.session.act(l => l.closeTab({ token: tick() }));
    setTick("");
    return result;
  });
  return <>
    <h3>Streaming tabs</h3>
    <p>Fund a private note once. Each tick authorizes a cumulative payment. The recipient can close once using the latest tick. At expiry the payer can reclaim the whole deposit if the tab is still open.</p>
    <Show when={tabs.error}><p role="alert">Could not read saved tabs. Reopen your wallet.</p></Show>
    <For each={tabs()}>{t => {
      const expired = () => slot() >= BigInt(t.expirySlot);
      const advance = doing(async () => {
        const text = await p.session.act(l => l.advanceTab(t.commitment));
        await refetch();
        return text;
      });
      const refund = doing(async () => {
        const text = await p.session.act(l => l.closeTab({ refund: t.commitment }));
        await refetch();
        return text;
      });
      return <section class="card">
        <h3>Tick {t.k} of {t.maxTicks}</h3>
        <p>{String(BigInt(t.k) * BigInt(t.unitPrice))} of {t.deposit} lamports authorized for {t.payeeOwnerRoot.slice(0, 12)}…</p>
        <p>Expires at slot {t.expirySlot}. Current slot {String(slot())}.</p>
        <Show when={expired()} fallback={<Go of={advance} disabled={t.k === t.maxTicks} name="Release next tick" />}>
          <Go of={refund} name="Reclaim unspent deposit" />
        </Show>
        <Show when={t.frame}>
          <p>Share privately. The token includes the tab terms and return address.</p>
          <CopyButton text={envelope(t)} name="Copy latest tick" />
        </Show>
      </section>;
    }}</For>
    <h3>Pay by the tick</h3>
    <Field name="Recipient’s tab request" value={request()} set={setRequest} placeholder="DRGPAYW/v1/request/…" />
    <Field name="Price per tick" unit="lamports" numeric value={price()} set={setPrice} />
    <Field name="Number of ticks" numeric value={count()} set={setCount} help="Choose 1 to 16." />
    <Field name="Lifetime" unit="slots" numeric value={life()} set={setLife} />
    <p>Keep this wallet and its local tab data until the tab closes. A seed alone cannot recover a deposit.</p>
    <Go of={open} name={`Fund tab · ${total()} lamports`} disabled={!total() || !request().trim() || !/^[1-9]\d*$/.test(life())} />
    <h3>Receive a stream</h3>
    <Go of={receive} name="Create tab request" quiet />
    <Show when={mine()}><CopyButton text={mine()} name="Copy tab request" /></Show>
    <Field name="Latest payment tick" area value={tick()} set={setTick} placeholder="DRGPAYW/v1/…" help="Close before expiry. The wallet checks the tick and shows the amount before you approve." />
    <Go of={close} name="Review and close tab" disabled={!tick().trim()} />
  </>;
}
