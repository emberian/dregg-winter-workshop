// SPDX-License-Identifier: AGPL-3.0-or-later
// Liquidity between two prices of the concentrated pool: put some in, see what it is and what it earned, take it out.
import { Show, createMemo, createSignal } from "solid-js";
import type { Chain } from "../chain";
import { TOKEN, decimal, sol, token, units } from "../format";
import { quoteClmmRangeLocal } from "../quoting";
import type { Session } from "../session";
import type { Markets, PoolRange } from "../../wallet-ext/src/node";
import { Field, Go, Panel, Rows, doing } from "../ui";

/** Lamports for a million base units, which is one token, from a pool's square root in Q64.64. */
export const priceOf = (root: string): bigint => { const r = BigInt(root); return r * r * 1_000_000n >> 128n; };
/** The square root in Q64.64 of a price in lamports for one token. */
export function rootOf(price: bigint): bigint {
  const n = (price << 128n) / 1_000_000n;
  let x = 1n << BigInt(n.toString(2).length + 1 >> 1);
  for (let y = (x + n / x) >> 1n; y < x; y = (x + n / x) >> 1n) x = y;
  return x;
}
type Two = { lamports: string; tokens: string };
const both = (a: Two) => [a.lamports !== "0" && sol(a.lamports), a.tokens !== "0" && token(a.tokens)].filter(Boolean).join(" and ") || "nothing";

export function Ranges(p: { chain: Chain; session: Session; of: Markets; ready: boolean }) {
  const now = () => priceOf(p.of.clmm.sqrtPrice), near = (percent: bigint) => decimal(now() * (100n + percent) / 100n, 9);
  const [low, setLow] = createSignal(near(-5n)), [high, setHigh] = createSignal(near(5n)), [coins, setCoins] = createSignal("0.5"), [tokens, setTokens] = createSignal("100");
  const ask = () => {
    const a = units(low(), 9), b = units(high(), 9), lamports = units(coins(), 9), t = units(tokens(), 6);
    return a && b && a < b && lamports !== undefined && t !== undefined && (lamports || t) ? { lower: String(rootOf(a)), upper: String(rootOf(b)), lamports: String(lamports), tokens: String(t) } : undefined;
  };
  const quote = createMemo(() => {
    const q = ask();
    if (!q) return undefined;
    const res = quoteClmmRangeLocal(BigInt(p.of.clmm.sqrtPrice), BigInt(q.lower), BigInt(q.upper), BigInt(q.lamports), BigInt(q.tokens));
    return { liquidity: res.liquidity, takes: { lamports: String(res.takesLamports), tokens: String(res.takesTokens) }, in: res.inRange };
  });
  const add = doing(async () => {
    const q = ask(), got = quote();
    if (!q) throw new Error("Enter two prices, the lower one first, and an amount above zero.");
    if (!got || got.liquidity <= 0n) throw new Error("Amount is below minimum range liquidity.");
    return p.session.act(x => x.addRange(q, got.liquidity * 99n / 100n));
  });
  const mine = () => p.of.clmm.ranges.filter(r => r.owner === p.session.me()?.publicKey);
  return <>
    <Panel title="Add liquidity" note="Earn a share of trading fees while the price is in your range.">
      <div class="form" onInput={add.clear}>
        <p class="fine">Current price <b>{decimal(now(), 9)} SOL per {TOKEN}</b></p>
        <div class="pair"><Field name="Lower price" unit={`SOL/${TOKEN}`} value={low()} set={setLow} numeric />
          <Field name="Upper price" unit={`SOL/${TOKEN}`} value={high()} set={setHigh} numeric /></div>
        <div class="pair"><Field name="Maximum SOL" unit="SOL" value={coins()} set={setCoins} numeric />
          <Field name={`Maximum ${TOKEN}`} unit={TOKEN} value={tokens()} set={setTokens} numeric /></div>
        <p class="quote" role="status">
          {!ask() ? "Enter two prices in ascending order and at least one positive amount." :
            !quote()?.liquidity ? "These amounts provide no liquidity in this range. Adjust the amounts or prices." :
              <>Estimated deposit <b>{both(quote()!.takes)}</b>. The pool returns unused funds when you withdraw.{quote()!.in ? "" : " The price is outside this range, so it earns no fees yet."}</>}
        </p>
        <p class="fine">Price changes affect your mix of tokens. Even with fees, you may receive less than if you held both tokens.</p>
        <Show when={p.ready} fallback={<p class="empty">Get test money first.</p>}><Go of={add} name="Add liquidity" busy="Waiting for the batch…" disabled={!quote()?.liquidity} /></Show>
      </div>
    </Panel>
    <Show when={mine().length}><Panel title="Your ranges"><ul class="log"><Rows each={mine()} by={r => r.id}>{r => <Mine session={p.session} of={r} in={BigInt(r.lower) <= BigInt(p.of.clmm.sqrtPrice) && BigInt(p.of.clmm.sqrtPrice) < BigInt(r.upper)} />}</Rows></ul></Panel></Show>
  </>;
}

function Mine(p: { session: Session; of: PoolRange; in: boolean }) {
  const out = doing(() => p.session.act(x => x.takeRange(p.of.id, true))), fees = doing(() => p.session.act(x => x.takeRange(p.of.id, false)));
  const there = () => p.of.liquidity !== "0";
  return <li><strong>{decimal(priceOf(p.of.lower), 9)} to {decimal(priceOf(p.of.upper), 9)} SOL/{TOKEN}</strong><span>{!there() ? "Withdrawn" : p.in ? "Earning fees" : "Out of range"}</span>
    <Show when={there()}><p>Current position {both(p.of.is)}</p></Show>
    <p>Fees and unused funds {both(p.of.due)}</p>
    <Go of={out} name={there() ? "Withdraw all" : "Collect remaining funds"} quiet /><Show when={there() && p.of.due.lamports !== "0"}><Go of={fees} name="Collect fees" quiet /></Show></li>;
}
