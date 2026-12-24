// SPDX-License-Identifier: AGPL-3.0-or-later
// Markets whose claims add up: a loan nobody can be liquidated of, a price in tranches, ranges, and a forecast.
import { For, Show, createMemo, createResource, createSignal } from "solid-js";
import type { Chain } from "../chain";
import { TOKEN, count, sol, some, token, units } from "../format";
import type { Session } from "../session";
import type { Claim } from "../../wallet-ext/src/ledger";
import type { ClaimMarket, ClaimWatch, Markets } from "../../wallet-ext/src/node";
import { Choice, Facts, Field, Go, Panel, bad, doing, good } from "../ui";
import { Activity } from "./cash";

const number = (m: ClaimMarket, n: string | bigint) => m.reads === "tokens_for_sol" ? `${token(n)} for one SOL` : `${sol(n)} for one ${TOKEN}`;
/** What kind of market it is, in a sentence. */
const about = (m: ClaimMarket) => {
  const s = m.of.shape;
  if ("loan" in s) return `Each set is ${sol(m.of.q)} of collateral. At the end the lenders are paid first, out of it, up to ${s.loan.owed.map(o => token(o)).join(" and ")} together, and the borrower has the rest. Nobody is asked for more before that, whatever the price does.`;
  if ("tranches" in s) return `At the end each set pays out the price. The first leg has it up to ${sol(s.tranches.attach[0]!)}, the next what is over that, and the last what is left of the ${sol(m.of.q)}.`;
  if ("ranges" in s) return `One leg is paid all of a set: the one whose range the number is in.`;
  return `The legs near the number share a set, the nearest most. Hold those around what you expect.`;
};
/** Numbers to show the legs at: around the one now, and where the market's own points are. */
const points = (m: ClaimMarket) => {
  if (m.watch.given) return m.of.legs.map((_, i) => BigInt(i));
  if (m.watch.asks.of === "touches") return [0n, 1n];
  const s = m.of.shape, now = BigInt(m.now), own = "loan" in s ? [] : "tranches" in s ? s.tranches.attach.map(BigInt) : "ranges" in s ? s.ranges.cuts.map(BigInt) : [];
  const all = own.length ? [...own.map(c => c * 99n / 100n), own.at(-1)! * 101n / 100n, now] : [40n, 60n, 80n, 100n, 125n, 160n].map(p => now * p / 100n);
  return [...new Set(all.map(String))].map(BigInt).sort((a, b) => a < b ? -1 : 1);
};

/** What a market's number says: a price, an answer, how often, or on condition of another question the leg that is paid. */
const came = (m: ClaimMarket, n: string | bigint) => m.watch.given ? m.of.legs[Number(n)] ?? "" : m.watch.asks.of === "touches" ? (BigInt(n) ? "it was" : "it was not") : m.watch.asks.of === "within" ? `${n} times` : number(m, n);
/** A question about the price, in words. */
function asks(m: ClaimMarket, w: ClaimWatch): string {
  const when = w.count === 1 ? `after slot ${w.from}` : `over ${w.count} batches, ${w.every === "1" ? "one after another" : `every ${w.every} slots`}, from slot ${w.from} to ${w.until}`, a = w.asks;
  return a.of === "touches" ? `whether the price is ever at ${number(m, BigInt(a.level))} or ${a.up ? "over" : "under"} it, ${when}`
    : a.of === "within" ? `how often the price is from ${number(m, BigInt(a.lo))} to ${number(m, BigInt(a.hi))}, ${when}`
    : `${{ last: "the price", mean: "the mean price", least: "the lowest price", most: "the highest price" }[a.of]} ${when}`;
}

export function ClaimsView(p: { chain: Chain; session: Session; of: Markets; ready: boolean }) {
  const [at, setAt] = createSignal(p.of.claims[0]?.of.address ?? ""), m = () => p.of.claims.find(c => c.of.address === at()) ?? p.of.claims[0];
  return <Show when={m()} fallback={<p class="empty">This network has no markets of claims.</p>}>{m => <>
    <div class="pick-venue"><Choice name="Claims" of={p.of.claims.map(c => [c.of.address, c.name] as const)} value={m().of.address} set={setAt} /></div>
    <One chain={p.chain} session={p.session} of={m()} ready={p.ready} slot={BigInt(p.of.slot)} />
  </>}</Show>;
}

function One(p: { chain: Chain; session: Session; of: ClaimMarket; ready: boolean; slot: bigint }) {
  const m = () => p.of, address = () => m().of.address, over = () => m().outcome !== null;
  const [mine, { refetch }] = createResource(() => p.session.me() ? [address(), m().notes, m().sets, p.session.me()!.publicKey] as const : undefined, ([a]) => p.session.ledger().claimsIn(a).catch(e => ({ error: (e as Error).message })));
  const legs = createMemo(() => { const l = good(mine.latest) ?? []; return m().of.legs.map((name, leg) => ({ name, leg, notes: l.filter((c: Claim) => c.leg === leg).map((c: Claim) => BigInt(c.amount)) })); });
  const most = (l: readonly bigint[]) => l.reduce((a, b) => b > a ? b : a, 0n), sum = (l: readonly bigint[]) => l.reduce((a, b) => a + b, 0n);
  // A whole set comes of one note of each leg.
  const whole = () => legs().reduce<bigint | undefined>((a, l) => { const n = most(l.notes); return a === undefined || n < a ? n : a; }, undefined) ?? 0n;
  const [table] = createResource(() => ({ address: address(), at: points(m()) }), q => p.chain.node().marketQuote<{ pays: string[][] }>({ venue: "claims", address: q.address, at: q.at.map(Number) }).then(r => ({ at: q.at, pays: r.pays })).catch(e => ({ error: (e as Error).message })));

  const [sets, setSets] = createSignal("1"), [from, setFrom] = createSignal<"open" | "note">("open");
  const many = () => { const n = units(sets(), 0); return n && n < 1_000_000n ? n : undefined; };
  const make = doing(async () => {
    const n = many();
    if (!n) throw new Error("Enter a whole number of sets.");
    const said = await p.session.act(l => l.claimSets(address(), n, m().of.legs.map(() => null), from() === "note"));
    void refetch(); return said;
  });
  const [back, setBack] = createSignal("1");
  const giveBack = doing(async () => {
    const n = units(back(), 0);
    if (!n || n > whole()) throw new Error(`You can give back up to ${some(Number(whole()), "set")}.`);
    const said = await p.session.act(l => l.claimBack(address(), n));
    void refetch(); return said;
  });

  return <div class="columns">
    <div class="wide">
      <Panel title={m().name} note={about(m())}>
        <Facts of={[
          ["The number", m().reads === "tokens_for_sol" ? `${TOKEN} for one SOL in the concentrated pool` : `SOL for one ${TOKEN} in the concentrated pool`],
          ["Now", number(m(), m().now)],
          ["It is", asks(m(), m().watch)],
          ...(m().watch.given ? [["If", `${asks(m(), m().watch.given!.watch)}. When not, the last leg is paid all`] as [string, string]] : []),
          ["Batches looked at", over() ? "all that it needed" : `${m().watch.taken} of ${m().watch.count}${m().watch.given ? `, and ${m().watch.given!.taken} of ${m().watch.given!.watch.count} for the condition` : ""}. This is slot ${p.slot}`],
          ["Who says it", "nobody. Every node reads the pool's price in the ledger's own state after each of those batches, and settles the market in the first batch where that is enough"],
          ["Sets made", `${count(BigInt(m().sets))}, for ${sol(BigInt(m().sets) * BigInt(m().of.q))}`],
          ...(m().outcome ? [["It came to", m().outcome!.number === null ? "nothing: its batches were not made in time, and each leg is paid an even part" : came(m(), m().outcome!.number!)] as [string, string]] : []),
        ]} />
      </Panel>
      <Panel title="What one of each leg is paid" note={`Every row adds up to ${sol(m().of.q)}, the price of a set. That much is there from the start, so whoever is owed is paid.`}>
        <Show when={!bad(table.latest)} fallback={<p class="empty">{bad(table.latest)}</p>}>
          <div class="scroll"><table><thead><tr><th>At</th><For each={m().of.legs}>{l => <th class="n">{l}</th>}</For></tr></thead><tbody>
            <Show when={m().outcome}>{o => <tr data-here><td>The outcome</td><For each={o().pays}>{x => <td class="n">{sol(x)}</td>}</For></tr>}</Show>
            <For each={good(table.latest)?.pays}>{(row, i) => <tr><td>{came(m(), good(table.latest)!.at[i()]!)}</td><For each={row}>{x => <td class="n">{sol(x)}</td>}</For></tr>}</For></tbody></table></div>
        </Show>
      </Panel>
    </div>
    <div class="stack">
      <Show when={!over()}><Panel title="Make sets" note="You pay for whole sets and get one of every leg. Keep what you want of it and pay the rest on.">
        <div class="form">
          <Field name="How many sets" value={sets()} set={setSets} numeric />
          <Choice name="Pay from" of={[["open", "Your account"], ["note", "A private note"]]} value={from()} set={setFrom} />
          <p class="fine">{from() === "note" ? "Everybody sees that sets were made, and neither who paid nor who has the legs." : "Everybody sees that your account paid for sets, and not who has the legs."} The proof is made on this device.</p>
          <Show when={many()}>{n => <p class="quote">It costs <b>{sol(n() * BigInt(m().of.q))}</b> and a fee of 0.000005 SOL. All legs of a set can be given back for the same at any time.</p>}</Show>
          <Show when={p.ready || (from() === "note" && p.session.me())} fallback={<p class="empty">Get test money first.</p>}><Go of={make} name="Make them" busy="Proving on this device…" /></Show>
        </div>
      </Panel></Show>
      <Panel title="Your claims" note="Only this wallet can read whose they are, until you redeem one.">
        <Show when={p.session.me()} fallback={<p class="empty">Open a wallet to have claims.</p>}>
          <Show when={!bad(mine.latest)} fallback={<p class="empty">{bad(mine.latest)}</p>}>
            <Show when={legs().some(l => l.notes.length)} fallback={<p class="empty">{mine.loading ? "Looking through the notes…" : "You have none here."}</p>}>
              <ul class="log"><For each={legs().filter(l => l.notes.length)}>{l => <Leg session={p.session} of={m()} leg={l.leg} name={l.name} has={sum(l.notes)} most={most(l.notes)} done={() => void refetch()} />}</For></ul>
              <Show when={whole() > 0n}><div class="form"><Field name={`Give sets back, up to ${count(whole())}`} value={back()} set={setBack} numeric /><Go of={giveBack} name={`Give back for ${sol(m().of.q)} each`} busy="Proving on this device…" quiet /></div></Show>
            </Show>
          </Show>
        </Show>
      </Panel>
      <Activity session={p.session} />
    </div>
  </div>;
}

/** What the wallet has of one leg, and what can be done with it. A payment is of one note. */
function Leg(p: { session: Session; of: ClaimMarket; leg: number; name: string; has: bigint; most: bigint; done: () => void }) {
  const each = () => p.of.outcome ? BigInt(p.of.outcome.pays[p.leg] ?? "0") : undefined;
  const [to, setTo] = createSignal(""), [amount, setAmount] = createSignal("1");
  const redeem = doing(async () => { const said = await p.session.act(l => l.claimPaid(p.of.of.address, p.leg, p.most, p.of.outcome!.number)); p.done(); return said; });
  const pay = doing(async () => {
    const n = units(amount(), 0);
    if (!n || n > p.most) throw new Error(`One payment takes up to ${count(p.most)}.`);
    if (!/^[0-9a-f]+$/i.test(to().trim())) throw new Error("Enter a payment address: whoever is paid finds theirs under Private cash.");
    const said = await p.session.act(l => l.claimTo(p.of.of.address, p.leg, n, to().trim().toLowerCase())); p.done(); return said;
  });
  return <li><strong>{count(p.has)} of {p.name}</strong>
    <Show when={each() !== undefined}><span>{each() ? `worth ${sol(p.has * each()!)}` : "paid nothing"}</span>
      <Show when={each()}><Go of={redeem} name={`Redeem ${count(p.most)}`} busy="Proving on this device…" /><p class="fine">Redeeming pays your account, so everybody sees that it held {count(p.most)} of {p.name}.</p></Show></Show>
    <details><summary>Pay some of it on</summary><div class="form"><Field name="How many" value={amount()} set={setAmount} numeric /><Field name="Payment address" value={to()} set={setTo} area />
      <Go of={pay} name="Pay it on" busy="Proving on this device…" quiet /><p class="fine">The ledger shows neither which leg it was, how many, nor to whom.</p></div></details></li>;
}
