// SPDX-License-Identifier: AGPL-3.0-or-later
// The network at a glance: how much it has done, what that cost on Solana, and how long Solana took to settle each of the newest batches. The table under it has the same numbers.
import { For, Show, createEffect, createMemo, createSignal } from "solid-js";
import type { Chain } from "../../chain";
import type { Home, Row } from "../../explorer";
import { count, lasts, some } from "../../format";
import { did, took } from "./batches";

/** The ticks of an axis from zero that has `most` under its last. */
export function ticks(most: number): number[] {
  const raw = Math.max(most, 1) / 3, ten = 10 ** Math.floor(Math.log10(raw)), by = [1, 2, 5, 10].map(n => n * ten).find(n => n >= raw)!;
  return Array.from({ length: Math.ceil(most / by) + 1 }, (_, i) => i * by);
}

/** Use the same timed, settled batches on the overview and on the full plot. */
export function settlementSeries(h: Home | undefined, limit = 50) {
  return (h?.newest ?? []).map(r => ({ r, ms: took(r, h!.slot_ms) }))
    .filter((x): x is { r: Row; ms: number } => x.ms !== undefined).slice(0, limit).reverse();
}

export function medianMs(bars: readonly { ms: number }[]) {
  const l = bars.map(b => b.ms).sort((a, b) => a - b), i = Math.floor(l.length / 2);
  return l.length % 2 ? l[i] : l.length ? (l[i - 1]! + l[i]!) / 2 : undefined;
}

export function Glance(p: { chain: Chain; of: Home; settled: number }) {
  const h = () => p.of, bars = createMemo(() => settlementSeries(h(), matchMedia("(max-width: 760px)").matches ? 30 : 50));
  const axis = () => ticks(Math.max(1, ...bars().map(b => b.ms / 1000))), top = () => axis().at(-1)!;
  const [at, setAt] = createSignal<number>();
  const caption = createMemo(() => {
    const index = at(), selected = index === undefined ? undefined : bars()[index];
    if (selected) return `Batch ${count(selected.r.seq)} took ${lasts(selected.ms)}. ${did(selected.r, p.chain.network()?.oneTime !== false)}`;
    const ms = medianMs(bars());
    return ms === undefined ? "" : `Median ${lasts(ms)} across ${bars().length} batches`;
  });
  const tick = (el: HTMLElement, t: number) => createEffect(() => { el.style.bottom = `${t / top() * 100}%`; });
  return <>
    <p class="lead">
      <strong>{count(p.settled)} of {some(h().batches, "batch", "batches")} settled</strong>{" "}
      on Solana. {some(h().totals.transactions, "transaction")} across {some(h().totals.accounts, "account")}.
    </p>
    <Show when={bars().length > 5}><section class="panel pace" aria-label="Settlement time"><header>
      <h2>Settlement time in seconds</h2>
      <small>{caption()}</small>
    </header>
      <div class="plot" onPointerLeave={() => setAt(undefined)}>
        <div class="axis" aria-hidden="true"><For each={axis()}>{t => <span ref={el => tick(el, t)}>{count(t)}</span>}</For></div>
        <div class="bars"><For each={axis()}>{t => <i ref={el => tick(el, t)} />}</For>
          <For each={bars()}>{(b, i) => <a href={"#/network/batch/" + b.r.seq} aria-label={`Batch ${b.r.seq} settled after ${lasts(b.ms)}`} data-at={at() === i() || undefined} onPointerEnter={() => setAt(i())} onFocus={() => setAt(i())} onBlur={() => setAt(undefined)}><b ref={el => createEffect(() => { el.style.height = `${b.ms / 1000 / top() * 100}%`; })} /></a>}</For></div>
      </div>
      <div class="ends" aria-hidden="true"><span>batch {count(bars()[0]!.r.seq)}</span><span>batch {count(bars().at(-1)!.r.seq)}</span></div>
    </section></Show>
  </>;
}
