// SPDX-License-Identifier: AGPL-3.0-or-later
// Liquidity between two prices of the concentrated pool: put some in, see what it is and what it earned, take it out.
import { Show, createResource, createSignal } from "solid-js";
import type { Chain } from "../chain";
import { TOKEN, decimal, sol, token, units } from "../format";
import type { Session } from "../session";
import type { Markets, PoolRange } from "../../wallet-ext/src/node";
import { Field, Go, Panel, Rows, bad, doing, good } from "../ui";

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
type Quote = { liquidity: string; takes: Two; in: boolean };
const both = (a: Two) => [a.lamports !== "0" && sol(a.lamports), a.tokens !== "0" && token(a.tokens)].filter(Boolean).join(" and ") || "nothing";
/** Parts of 10,000 that the price can move before the batch, and the range still fits what was put in. */
const SLACK = 100;

export function Ranges(p: { chain: Chain; session: Session; of: Markets; ready: boolean }) {
  const now = () => priceOf(p.of.clmm.sqrtPrice), near = (percent: bigint) => decimal(now() * (100n + percent) / 100n, 9);
  const [low, setLow] = createSignal(near(-5n)), [high, setHigh] = createSignal(near(5n)), [coins, setCoins] = createSignal("0.5"), [tokens, setTokens] = createSignal("100");
  const ask = () => {
    const a = units(low(), 9), b = units(high(), 9), lamports = units(coins(), 9), t = units(tokens(), 6);
    return a && b && a < b && lamports !== undefined && t !== undefined && (lamports || t) ? { lower: String(rootOf(a)), upper: String(rootOf(b)), lamports: String(lamports), tokens: String(t) } : undefined;
  };
  const [quote] = createResource(() => { const q = ask(); return q && { ...q, at: p.of.slot }; }, ({ at: _, ...q }) => p.chain.node().marketQuote<Quote>({ venue: "range", ...q, slack: SLACK }).catch(e => ({ error: (e as Error).message })));
  const add = doing(async () => {
    const q = ask(), got = good(quote.latest);
    if (!q) throw new Error("Enter two prices, the lower one first, and an amount above zero.");
    if (!got) throw new Error(bad(quote.latest) ?? "The pool has not answered yet.");
    return p.session.act(x => x.addRange(q, BigInt(got.liquidity)));
  });
  const mine = () => p.of.clmm.ranges.filter(r => r.owner === p.session.me()?.publicKey);
  return <>
    <Panel title="Put liquidity in" note="Choose two prices. While the pool's price is between them you earn a part of its fee on every trade, by your part of the liquidity there. When the price leaves, your range earns nothing until it comes back. The pool has 256 places: when they are full, a range worth more than the least takes its place, and what that one came to waits for its owner.">
      <div class="form">
        <div class="pair"><Field name="Lower price" unit={`SOL for one ${TOKEN}`} value={low()} set={setLow} numeric /><Field name="Upper price" unit={`SOL for one ${TOKEN}`} value={high()} set={setHigh} numeric help={`The price is ${decimal(now(), 9)} now.`} /></div>
        <div class="pair"><Field name="Put in at most" unit="SOL" value={coins()} set={setCoins} numeric /><Field name="And at most" unit={TOKEN} value={tokens()} set={setTokens} numeric /></div>
        <p class="quote" role="status">{!ask() ? "Enter two prices, the lower one first, and the amounts." : bad(quote.latest) ?? (good(quote.latest) ? <>At this price your range would hold <b>{both(good(quote.latest)!.takes)}</b>. What it does not need is kept for you, and comes back when you take the range out.{good(quote.latest)!.in ? "" : " The price is outside it now, so it earns nothing yet."}</> : "Asking…")}</p>
        <Show when={p.ready} fallback={<p class="empty">Get test money first.</p>}><Go of={add} name="Put it in" busy="Waiting for the batch…" /></Show>
        <p class="fine">You get back another mix than you put in when the price has moved. That can be worth less than keeping the two, even with the fees.</p>
      </div>
    </Panel>
    <Show when={mine().length}><Panel title="Your ranges"><ul class="log"><Rows each={mine()} by={r => r.id}>{r => <Mine session={p.session} of={r} in={BigInt(r.lower) <= BigInt(p.of.clmm.sqrtPrice) && BigInt(p.of.clmm.sqrtPrice) < BigInt(r.upper)} />}</Rows></ul></Panel></Show>
  </>;
}

function Mine(p: { session: Session; of: PoolRange; in: boolean }) {
  const out = doing(() => p.session.act(x => x.takeRange(p.of.id, true))), fees = doing(() => p.session.act(x => x.takeRange(p.of.id, false)));
  const there = () => p.of.liquidity !== "0";
  return <li><strong>{decimal(priceOf(p.of.lower), 9)} to {decimal(priceOf(p.of.upper), 9)}</strong><span>{!there() ? "out of the pool" : p.in ? "earning" : "the price is outside"}</span>
    <Show when={there()}><p>It holds {both(p.of.is)}.</p></Show>
    <p>Fees and change: {both(p.of.due)}.</p>
    <Go of={out} name={there() ? "Take it all out" : "Take the rest out"} quiet /><Show when={there() && p.of.due.lamports !== "0"}><Go of={fees} name="Take the fees" quiet /></Show></li>;
}
