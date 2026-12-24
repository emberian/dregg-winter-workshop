// SPDX-License-Identifier: AGPL-3.0-or-later
// The network at a glance: how much it has done, what that cost on Solana, and how long Solana took to settle each of the newest batches. The table under it has the same numbers.
import { For, type JSX, Show, createMemo, createSignal } from "solid-js";
import type { Chain } from "../../chain";
import type { Home, Row } from "../../explorer";
import { count, lasts, round, some } from "../../format";
import { did, took } from "./batches";

const Tile = (p: { name: string; value: JSX.Element; under?: JSX.Element }) => <div class="tile"><span>{p.name}</span><strong>{p.value}</strong><Show when={p.under}><small>{p.under}</small></Show></div>;
/** The ticks of an axis from zero that has `most` under its last. */
export function ticks(most: number): number[] {
  const raw = Math.max(most, 1) / 3, ten = 10 ** Math.floor(Math.log10(raw)), by = [1, 2, 5, 10].map(n => n * ten).find(n => n >= raw)!;
  return Array.from({ length: Math.ceil(most / by) + 1 }, (_, i) => i * by);
}

export function Glance(p: { chain: Chain; of: Home; settled: number }) {
  const h = () => p.of, bars = createMemo(() => h().newest.map(r => ({ r, ms: took(r, h().slot_ms) })).filter((x): x is { r: Row; ms: number } => x.ms !== undefined).slice(0, matchMedia("(max-width: 760px)").matches ? 30 : 50).reverse());
  const middle = () => { const l = bars().map(b => b.ms).sort((a, b) => a - b); return l[l.length >> 1]; };
  const axis = () => ticks(Math.max(...bars().map(b => b.ms / 1000))), top = () => axis().at(-1)!;
  const [at, setAt] = createSignal<number>();
  const shown = () => at() === undefined ? undefined : bars()[at()!];
  return <>
    <div class="tiles">
      <Tile name="Batches settled" value={count(p.settled)} under={p.settled < h().batches ? `of ${count(h().batches)}` : "all of them"} />
      <Tile name="Transactions" value={count(h().totals.transactions)} under={`in ${some(h().totals.accounts, "account")}`} />
      <Show when={middle()}>{ms => <Tile name="Time to settle" value={lasts(ms())} under={`the middle one of ${bars().length}`} />}</Show>
      <Show when={h().settled}><Tile name="Fees on Solana" value={`${(Number(h().totals.l1_fees) / h().settled / 1e9).toFixed(5)} SOL`} under={`a batch, for ${round(BigInt(h().totals.l1_units) / BigInt(h().settled))} compute units`} /></Show>
    </div>
    <Show when={bars().length > 5}><section class="panel pace" aria-label="How long Solana took"><header><h2>Seconds from a batch to its settlement</h2><small>{shown() ? <>Batch {count(shown()!.r.seq)}: {lasts(shown()!.ms)}. {did(shown()!.r, p.chain.network()?.oneTime !== false)}</> : `the newest ${bars().length} batches`}</small></header>
      <div class="plot" onPointerLeave={() => setAt(undefined)}>
        <div class="axis" aria-hidden="true"><For each={axis()}>{t => <span style={{ bottom: `${t / top() * 100}%` }}>{count(t)}</span>}</For></div>
        <div class="bars"><For each={axis()}>{t => <i style={{ bottom: `${t / top() * 100}%` }} />}</For>
          <For each={bars()}>{(b, i) => <a href={"#/ledger/" + b.r.seq} aria-label={`Batch ${b.r.seq} settled after ${lasts(b.ms)}`} data-at={at() === i() || undefined} onPointerEnter={() => setAt(i())} onFocus={() => setAt(i())} onBlur={() => setAt(undefined)}><b style={{ height: `${b.ms / 1000 / top() * 100}%` }} /></a>}</For></div>
      </div>
      <div class="ends" aria-hidden="true"><span>batch {count(bars()[0]!.r.seq)}</span><span>batch {count(bars().at(-1)!.r.seq)}</span></div>
    </section></Show>
  </>;
}
