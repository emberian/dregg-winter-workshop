// SPDX-License-Identifier: AGPL-3.0-or-later
// Markets whose claims add up: a loan nobody can be liquidated of, a price in tranches, ranges, and a forecast.
import { For, Show, createMemo, createResource, createSignal } from "solid-js";
import type { Chain } from "../chain";
import { TOKEN, TOKEN_PLACES, count, decimal, sol, some, token, units } from "../format";
import { recordQuoteMs } from "../lens";
import { quoteCombinatorialHallLocal } from "../quoting";
import type { Session } from "../session";
import type { ClaimsToOpen } from "../../wallet-ext/src/ledger";
import type { Claim } from "../../wallet-ext/src/wallet";
import { type ClaimMarket, type ClaimOrder, type ClaimWatch, type ClaimsEnded, type Markets, U64 } from "../../wallet-ext/src/node";
import { Choice, Facts, Field, Go, Panel, Rows, bad, doing, good } from "../ui";
import { Activity } from "./cash";

const number = (m: ClaimMarket, n: string | bigint) => m.reads === "rule" ? count(BigInt(n)) : m.reads === "tokens_for_sol" ? `${token(n)} for one SOL` : `${sol(n)} for one ${TOKEN}`;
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
  const s = m.of.shape, now = BigInt(m.now ?? 0), own = "curve" in s ? [...new Set(s.curve.knots)].map(BigInt) : "loan" in s ? [] : "tranches" in s ? s.tranches.attach.map(BigInt) : "ranges" in s ? s.ranges.cuts.map(BigInt) : [];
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
    : m.reads === "rule" ? `what its rule reads, ${when}`
    : `${{ last: "the price", mean: "the mean price", least: "the lowest price", most: "the highest price" }[a.of]} ${when}`;
}

export function ClaimsView(p: { chain: Chain; session: Session; of: Markets; ready: boolean }) {
  const [at, setAt] = createSignal((p.of.claims.find(c => c.outcome === null) ?? p.of.claims[0])?.of.address ?? ""), m = () => p.of.claims.find(c => c.of.address === at()) ?? p.of.claims[0];
  const [opens, setOpens] = createSignal(false), [past, setPast] = createSignal(false);
  // Those that are over are behind a button, but for the one that is looked at.
  const list = createMemo(() => p.of.claims.filter(c => past() || c.outcome === null || c.of.address === m()?.of.address).sort((a, b) => Number(a.outcome !== null) - Number(b.outcome !== null) || a.name.localeCompare(b.name)));
  const hidden = () => p.of.claims.length - list().length;
  return <>
    <div class="pick-venue"><Choice name="Claims" of={[...list().map(c => [c.of.address, c.outcome ? `${c.name} (over)` : c.name] as const), ["", "Open your own"] as const]} value={opens() || !m() ? "" : m()!.of.address} set={v => { setOpens(v === ""); if (v) setAt(v); }} />
      <Show when={past() || hidden()}><p class="fine"><button type="button" class="text" onClick={() => setPast(!past())}>{past() ? "Hide those that are over" : `Show ${some(hidden(), "market")} that ${hidden() === 1 ? "is" : "are"} over`}</button></p></Show></div>
    <Show when={!opens() && m()} fallback={<Open session={p.session} of={p.of} opened={a => { setAt(a); setOpens(false); }} />}>{m => <One chain={p.chain} session={p.session} of={m()} ready={p.ready} slot={BigInt(p.of.slot)} />}</Show>
  </>;
}

/** A market of one's own on the pool's price. */
function Open(p: { session: Session; of: Markets; opened: (address: string) => void }) {
  type Kind = "touch" | "ranges" | "loan";
  const now = () => { const r = BigInt(p.of.clmm.sqrtPrice); return r ? (1_000_000_000n << 128n) / (r * r) : 0n; };
  const near = (percent: bigint) => decimal(now() * percent / 100n / 10_000n, TOKEN_PLACES - 4).replaceAll(",", "");
  const [kind, setKind] = createSignal<Kind>("touch"), [name, setName] = createSignal(""), [level, setLevel] = createSignal(near(95n)), [cuts, setCuts] = createSignal([90n, 100n, 110n].map(near).join(", "));
  const [owed, setOwed] = createSignal([6n, 8n].map(near).join(", ")), [price, setPrice] = createSignal("0.1"), [ahead, setAhead] = createSignal("10"), [times, setTimes] = createSignal("10"), [every, setEvery] = createSignal("1");
  const whole = (text: string, what: string, least: bigint, most: bigint) => { const n = units(text, 0); if (n === undefined || n < least || n > most) throw new Error(`${what}: a whole number from ${least} to ${most}.`); return n; };
  /** Amounts of the token, each over the one before. */
  const rising = (text: string, what: string) => {
    const l = text.split(",").map(x => units(x.trim(), TOKEN_PLACES));
    if (!l.length || l.length > 8 || l.some((n, i) => !n || i > 0 && n <= l[i - 1]!)) throw new Error(`${what}: up to eight amounts with commas between, each over the one before.`);
    return l as bigint[];
  };
  const made = (): ClaimsToOpen => {
    const q = units(price(), 9), watch = { every: whole(every(), "Slots between", 1n, 1_000n), count: Number(whole(times(), "How many batches", 1n, 64n)) };
    if (!q || q > 100_000_000_000n) throw new Error("A set costs more than nothing, and 100 SOL at most.");
    const of = (title: string, legs: string[], shape: ClaimsToOpen["shape"], asks: ClaimsToOpen["watch"]["asks"]): ClaimsToOpen => {
      const named = name().trim() || title;
      if (new TextEncoder().encode(named).length > 48) throw new Error("The name is too long: 48 letters at most.");
      return { name: named, reads: "tokens_for_sol", legs, q, shape, watch: { ...watch, asks } };
    };
    if (kind() === "touch") {
      const at = units(level(), TOKEN_PLACES);
      if (!at || at === now()) throw new Error("Enter a price that is not the one now.");
      return of(`Whether SOL is ever at ${token(at)}`, ["It is not", "It is"], { kind: "ranges", cuts: [new U64(1n)] }, { of: "touches", up: at > now(), level: new U64(at) });
    }
    if (kind() === "ranges") {
      const l = rising(cuts(), "The prices"), t = l.map(x => decimal(x, TOKEN_PLACES));
      return of("Where the price is", [`Under ${t[0]}`, ...t.slice(1).map((x, i) => `${t[i]} to ${x}`), `${t.at(-1)} and over`], { kind: "ranges", cuts: l.map(x => new U64(x)) }, { of: "mean" });
    }
    const l = rising(owed(), "What is owed");
    return of("A loan on SOL", [...l.map((_, i) => l.length === 1 ? "Lender" : `Lender ${i + 1}`), "Borrower"], { kind: "loan", unit: new U64(1_000_000_000n), owed: l.map(x => new U64(x)) }, { of: "mean" });
  };
  const open = doing(async () => {
    const of = made(), start = whole(ahead(), "Begins after", 3n, 10_000n);
    let at = "";
    const said = await p.session.act(l => l.openClaims(of, start, a => { at = a; }));
    if (at) p.opened(at);
    return said;
  });
  return <div class="columns"><div class="wide"><Panel title="Open a market" note="It is on the price of the concentrated pool, which every node reads in the ledger's own state. Nobody can say another number, and you neither: once it is open it is everybody's. It costs nothing to open.">
    <div class="form">
      <Choice name="What it asks" of={[["touch", "Whether a price is reached"], ["ranges", "Where the price is"], ["loan", "A loan on SOL"]]} value={kind()} set={setKind} />
      <Show when={kind() === "touch"}><Field name={`The price of one SOL. It is ${token(now())} now`} unit={TOKEN} value={level()} set={setLevel} numeric /></Show>
      <Show when={kind() === "ranges"}><Field name={`Prices of one SOL between the ranges. It is ${token(now())} now`} unit={TOKEN} value={cuts()} set={setCuts} /></Show>
      <Show when={kind() === "loan"}><Field name="What the lenders of a set are owed: the first, the first two, and so on" unit={TOKEN} value={owed()} set={setOwed} help={`A set is the collateral. ${price() || "0"} SOL is ${token(now() * (units(price(), 9) ?? 0n) / 1_000_000_000n)} now. What is over goes to the borrower.`} /></Show>
      <Field name="A set costs" unit="SOL" value={price()} set={setPrice} numeric />
      <div class="pair"><Field name="Begins after" unit="batches" value={ahead()} set={setAhead} numeric /><Field name="Looks at" unit="batches" value={times()} set={setTimes} numeric /></div>
      <Field name="Slots from one look to the next" value={every()} set={setEvery} numeric help={kind() === "touch" ? "It ends at the first look that finds the price there." : "Its number is the mean of all of them, so whoever moves the pool for one batch moves it by a part."} />
      <Field name="Its name, if you want another" value={name()} set={setName} />
      <Show when={p.session.me()} fallback={<p class="empty">Open a wallet first.</p>}><Go of={open} name="Open it" busy="Waiting for its batch…" /></Show>
    </div></Panel></div>
    <div class="stack"><Activity session={p.session} /></div></div>;
}

function One(p: { chain: Chain; session: Session; of: ClaimMarket; ready: boolean; slot: bigint }) {
  const m = () => p.of, address = () => m().of.address, over = () => m().outcome !== null;
  /** Batches until the last one that it looks at. One is made when somebody sends something, and not by the clock. */
  const left = () => { const last = [m().watch, ...(m().watch.given ? [m().watch.given!.watch] : [])].reduce((a, w) => BigInt(w.until) > a ? BigInt(w.until) : a, 0n) - p.slot; return last > 0n ? last : 0n; };
  const early = () => m().watch.asks.of === "touches" && !m().watch.given;
  const [mine, { refetch }] = createResource(() => p.session.me() ? [address(), m().notes, m().sets, p.session.me()!.publicKey] as const : undefined, ([a]) => p.session.ledger().claimsIn(a).catch(e => ({ error: (e as Error).message })));
  const legs = createMemo(() => { const l = good(mine.latest) ?? []; return m().of.legs.map((name, leg) => ({ name, leg, notes: l.filter((c: Claim) => c.leg === leg).map((c: Claim) => BigInt(c.amount)) })); });
  const most = (l: readonly bigint[]) => l.reduce((a, b) => b > a ? b : a, 0n), sum = (l: readonly bigint[]) => l.reduce((a, b) => a + b, 0n);
  // A whole set comes of one note of each leg.
  const whole = () => legs().reduce<bigint | undefined>((a, l) => { const n = most(l.notes); return a === undefined || n < a ? n : a; }, undefined) ?? 0n;
  const [table] = createResource(() => ({ address: address(), at: points(m()) }), q => p.chain.node().marketQuote<{ pays: string[][] }>({ venue: "claims", address: q.address, at: q.at.map(Number) }).then(r => ({ at: q.at, pays: r.pays })).catch(e => ({ error: (e as Error).message })));

  const [sets, setSets] = createSignal("1"), [from, setFrom] = createSignal<"open" | "note">("open");
  const many = () => { const n = units(sets(), 0); return n && n < 1_000_000n ? n : undefined; };
  /** Whether the public account has less than the sets cost with the fee. */
  const short = () => { const a = good(p.session.view()?.account), n = many(); return from() === "open" && !!n && !!a && BigInt(a.lamports) < n * BigInt(m().of.q) + 5_000n; };
  const make = doing(async () => {
    const n = many();
    if (!n) throw new Error("Enter a whole number of sets.");
    const said = await p.session.act(l => l.claimSets(address(), n, m().of.legs.map(() => null), from() === "note"));
    setSets("1"); void refetch(); return said;
  });
  const [back, setBack] = createSignal("1");
  const giveBack = doing(async () => {
    const n = units(back(), 0);
    if (!n || n > whole()) throw new Error(`You can give back up to ${some(Number(whole()), "set")}.`);
    const said = await p.session.act(l => l.claimBack(address(), n));
    await refetch(); return said;
  });

  return <div class="columns">
    <div class="wide">
      <Panel title={m().name} note={about(m())}>
        <Facts of={[
          ["The number", m().reads === "rule" ? "what the market's rule reads in the ledger's own state" : m().reads === "tokens_for_sol" ? `${TOKEN} for one SOL in the concentrated pool` : `SOL for one ${TOKEN} in the concentrated pool`],
          ["Now", m().now === null ? "not known before it is settled" : number(m(), m().now!)],
          ["It is", asks(m(), m().watch)],
          ...(m().watch.given ? [["If", `${asks(m(), m().watch.given!.watch)}. When not, the last leg is paid all`] as [string, string]] : []),
          ["Batches looked at", over() ? "all that it needed" : `${m().watch.taken} of ${m().watch.count}${m().watch.given ? `, and ${m().watch.given!.taken} of ${m().watch.given!.watch.count} for the condition` : ""}. This is slot ${p.slot}`],
          ["Who says it", "nobody. Every node reads the pool's price in the ledger's own state after each of those batches, and settles the market in the first batch where that is enough"],
          ["Sets made", `${count(BigInt(m().sets))}, for ${sol(BigInt(m().sets) * BigInt(m().of.q))}`],
          ...(m().outcome ? [["It came to", m().outcome!.number === null ? "nothing: its batches were not made in time, and each leg is paid an even part" : came(m(), m().outcome!.number!)] as [string, string]] : []),
        ]} />
        <Show when={!over()}><p class="standing">{left() === 0n ? "It ends with one of the next batches." : <>It ends after {some(Number(left()), "more batch", "more batches")}{early() ? ", or sooner if the price gets there" : ""}.</>} The network makes a batch when somebody sends something, so while nobody does, this market stands still. Anything you do here, such as making or giving back one set, takes it one batch on.</p></Show>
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
      <Show when={m().of.hall && m().hall}><Trade chain={p.chain} session={p.session} of={m()} ready={p.ready} over={over()} done={() => void refetch()} /></Show>
      <Show when={!over()}><Panel title="Make sets" note="You pay for whole sets and get one of every leg. Keep what you want of it and pay the rest on.">
        <div class="form">
          <Field name="How many sets" value={sets()} set={setSets} numeric />
          <Choice name="Pay from" of={[["open", "Your account"], ["note", "A private note"]]} value={from()} set={setFrom} />
          <p class="fine">{from() === "note" ? "Everybody sees that sets were made, and neither who paid nor who has the legs." : "Everybody sees that your account paid for sets, and not who has the legs."} The proof is made on this device.</p>
          <Show when={many()}>{n => <p class="quote">It costs <b>{sol(n() * BigInt(m().of.q))}</b> and a fee of 0.000005 SOL. All legs of a set can be given back for the same at any time.</p>}</Show>
          <Show when={p.ready || (from() === "note" && p.session.me())} fallback={<p class="empty">Get test money first.</p>}><Go of={make} name={short() ? "Not enough SOL" : "Make them"} busy="Proving on this device…" disabled={short()} /></Show>
        </div>
      </Panel></Show>
      <Panel title="Your claims" note="Only this wallet can read whose they are, until you redeem one.">
        <Show when={p.session.me()} fallback={<p class="empty">Open a wallet to have claims.</p>}>
          <Show when={!bad(mine.latest)} fallback={<p class="empty">{bad(mine.latest)}</p>}>
            <Show when={legs().some(l => l.notes.length)} fallback={<p class="empty">{mine.loading ? "Looking through the notes…" : "You have none here."}</p>}>
              <ul class="log"><Rows each={legs().filter(l => l.notes.length)} by={l => String(l.leg)}>{l => <Leg session={p.session} of={m()} leg={l.leg} name={l.name} has={sum(l.notes)} most={most(l.notes)} reading={mine.loading || giveBack.state().is === "busy"} done={() => void refetch()} />}</Rows></ul>
              <Show when={!over()}><p class="fine">The ledger ends the market {left() === 0n ? "with one of the next batches" : `after ${some(Number(left()), "more batch", "more batches")}`}. Then you can redeem them here.</p></Show>
              <Show when={whole() > 0n}><div class="form"><Field name={`Give sets back, up to ${count(whole())}`} value={back()} set={setBack} numeric /><Go of={giveBack} name={`Give back for ${sol(m().of.q)} each`} busy="Proving on this device…" quiet /></div></Show>
            </Show>
          </Show>
        </Show>
      </Panel>
      <Activity session={p.session} />
    </div>
  </div>;
}

/** Orders for the legs, and for legs that are next to each other, at one price a leg. */
function Trade(p: { chain: Chain; session: Session; of: ClaimMarket; ready: boolean; over: boolean; done: () => void }) {
  const terms = () => p.of.of.hall!, hall = () => p.of.hall!, legs = () => p.of.of.legs, me = () => p.session.me()?.publicKey, level = () => BigInt(terms().level);
  const named = ([a, b]: readonly [number, number]) => legs().slice(a, b + 1).join(" + ");
  // All legs together are a set, which anybody makes and gives back at its price.
  const runs = () => legs().flatMap((_, a) => legs().slice(a).map((_, i) => [a, a + i] as const)).filter(([a, b]) => b - a + 1 < legs().length).sort((x, y) => (x[1] - x[0]) - (y[1] - y[0]));
  const [sell, setSell] = createSignal(false), [what, setWhat] = createSignal("0-0"), [lots, setLots] = createSignal("1"), [limit, setLimit] = createSignal("50"), [note, setNote] = createSignal(false);
  const basket = () => { const [a, b] = what().split("-").map(Number); return [a!, b!] as [number, number]; }, noted = () => note() && !sell();
  const many = () => { const x = units(lots(), 0); return x && x <= BigInt(hall().most) ? x : undefined; }, at = () => { const x = units(limit(), 0); return x && x < BigInt(terms().levels) ? x : undefined; };
  const localClaimQuote = createMemo(() => {
    const n = many(), l = at();
    if (!n || !l || p.over) return undefined;
    const resting = hall().waiting.map(w => ({
      sell: w.sell,
      basket: w.basket,
      limitLamports: BigInt(w.limit) * level(),
      lots: BigInt(w.lots),
    }));
    // A complete set is minted for `q`, so buyers of legs that make a set together can meet at prices that sum to `q`. This quote merges none.
    const res = quoteCombinatorialHallLocal(
      legs().length,
      [...resting, { sell: sell(), basket: basket(), limitLamports: l * level(), lots: n, isCandidate: true }],
      { setPriceLamports: BigInt(p.of.of.q), maxSets: BigInt(hall().most), preSets: 0n },
    );
    recordQuoteMs(res.quoteMs);
    return res;
  });
  const place = doing(async () => {
    const n = many(), l = at();
    if (!n) throw new Error(`Enter a whole number from 1 to ${hall().most}.`);
    if (!l) throw new Error(`Enter a whole number of hundredths of a set, up to ${terms().levels - 1}.`);
    const said = await p.session.act(x => x.claimOrder(p.of.of.address, sell(), basket(), l, n, noted()));
    p.done(); return said;
  });
  const order = (o: ClaimOrder) => `${o.sell ? "Sell" : "Buy"} ${o.lots} of ${named(o.basket)}, ${o.sell ? "from" : "up to"} ${sol(BigInt(o.limit) * level())} each`;
  const mine = () => hall().ended.filter(d => d.owner === me());
  const say = () => {
    const got = localClaimQuote();
    if (!got) return "Enter how many, and your limit.";
    const each = got.candidateBundlePriceLamports;
    return got.candidateFilledLots === 0n ? "With what is in the hall now, this order would get nothing."
      : <>With what is in the hall now, {got.candidateFilledLots === many() ? "all" : `${got.candidateFilledLots} of ${many()}`} would {sell() ? "sell" : "be filled"} at <b>{sol(each)}</b> each ({got.quoteMs.toFixed(3)} ms local).</>;
  };
  return <Panel title="Buy and sell legs" side={<Show when={!p.over}><small>batch {hall().batch}, closes at slot {hall().closes}</small></Show>}
    note={`All orders of a batch meet at one price a leg, and the legs' prices add up to ${sol(p.of.of.q)}. What buyers of different legs pay together makes new sets, so a leg can be bought when nobody sells it.`}>
    <Show when={!p.over} fallback={<p class="empty">The market has its outcome, and its legs are no longer traded.</p>}>
      <div class="form">
        <Choice name="Side" of={[["buy", "Buy"], ["sell", "Sell"]]} value={sell() ? "sell" : "buy"} set={v => setSell(v === "sell")} />
        <Choice name="What" of={runs().map(r => [r.join("-"), named(r)] as const)} value={what()} set={setWhat} />
        <div class="pair"><Field name="How many" value={lots()} set={setLots} numeric /><Field name={sell() ? "At least, for each" : "At most, for each"} unit="% of a set" value={limit()} set={setLimit} numeric /></div>
        <Show when={!sell()}><Choice name="Pay from" of={[["open", "Your account"], ["note", "A private note"]]} value={note() ? "note" : "open"} set={v => setNote(v === "note")} /></Show>
        <Show when={many() && at()}><p class="quote" role="status">{say()}</p>
          <p class="fine">{sell() ? <>You get <b>{sol(at()! * level())}</b> or more for each that is sold. What is not comes back.</> : <>It costs at most <b>{sol(many()! * at()! * level())}</b> and a fee of 0.000005 SOL. What the prices leave comes back.</>}
            {" "}<Show when={!sell() && at()! > 100n}>The price is never over a whole set's, so you have it for certain. Making sets costs as much and gives you the other legs too. </Show>Everybody sees the order and that it is this wallet's, and not {sell() ? "which notes it sells" : note() ? "which note paid" : "where the claims go after"}.</p></Show>
        <Show when={p.ready || (noted() && me())} fallback={<p class="empty">Get test money first.</p>}><Go of={place} name="Place the order" busy={sell() || note() ? "Proving on this device…" : "Placing your order…"} /></Show>
      </div>
    </Show>
    <Show when={hall().waiting.length}><h3>Waiting</h3><ul class="log"><For each={hall().waiting}>{w => <li><strong>{order(w)}</strong><span>{w.owner === me() ? "yours, " : ""}{p.over ? `goes back from slot ${w.late}` : `batch ${w.batch}`}</span></li>}</For></ul></Show>
    <Show when={mine().length}><h3>Yours to take out</h3><ul class="log"><Rows each={mine()} by={d => d.deposit}>{d => <Ended session={p.session} of={p.of} end={d} done={p.done} />}</Rows></ul></Show>
    <Show when={hall().last}>{r => <><h3>Last prices, batch {r().batch}</h3><Facts of={legs().map((name, i) => [name, `${sol(r().prices[i] ?? "0")}, ${(Number(r().prices[i] ?? 0) * 100 / Number(p.of.of.q)).toFixed(0)}%`] as [string, string])} />
      <p class="fine">{r().sets === "0" ? "No sets were made for it." : r().sets.startsWith("-") ? `${some(-Number(r().sets), "set")} went back to the market.` : `${some(Number(r().sets), "set")} made for it.`}</p></>}</Show>
  </Panel>;
}

/** What an order of this wallet came to. */
function Ended(p: { session: Session; of: ClaimMarket; end: ClaimsEnded; done: () => void }) {
  const take = doing(async () => { const said = await p.session.act(l => l.claimTake(p.of.of.address, p.end)); p.done(); return said; });
  const parts = () => [...(p.end.lamports === "0" ? [] : [sol(p.end.lamports)]), ...p.end.legs.map(x => `${x.amount} of ${p.of.of.legs[x.leg]}`)].join(", ");
  return <li><strong>{parts()}</strong><span>batch {p.end.batch}</span><Go of={take} name="Take it out" busy={p.end.legs.length ? "Proving on this device…" : "Taking it out…"} quiet /></li>;
}

/** What the wallet has of one leg, and what can be done with it. A payment is of one note. */
function Leg(p: { session: Session; of: ClaimMarket; leg: number; name: string; has: bigint; most: bigint; reading: boolean; done: () => void }) {
  const each = () => p.of.outcome ? BigInt(p.of.outcome.pays[p.leg] ?? "0") : undefined;
  const [to, setTo] = createSignal(""), [amount, setAmount] = createSignal("1");
  const redeem = doing(async () => { const said = await p.session.act(l => l.claimPaid(p.of.of.address, p.leg, p.most, p.of.outcome!.number)); p.done(); return said; });
  const pay = doing(async () => {
    const n = units(amount(), 0);
    if (!n || n > p.most) throw new Error(`One payment takes up to ${count(p.most)}.`);
    if (!/^[0-9a-f]+$/i.test(to().trim())) throw new Error("Enter a payment address: whoever is paid finds theirs under Swap, Receive.");
    const said = await p.session.act(l => l.claimTo(p.of.of.address, p.leg, n, to().trim().toLowerCase())); p.done(); return said;
  });
  return <li><strong>{count(p.has)} of {p.name}</strong>
    <Show when={each() !== undefined}><span>{each() ? `worth ${sol(p.has * each()!)}` : "paid nothing"}</span>
      <Show when={each()}><Go of={redeem} name={`Redeem ${count(p.most)}`} busy="Proving on this device…" disabled={p.reading} /><p class="fine">Redeeming pays your account, so everybody sees that it held {count(p.most)} of {p.name}.</p></Show></Show>
    <details><summary>Pay some of it on</summary><div class="form"><Field name="How many" value={amount()} set={setAmount} numeric /><Field name="Payment address" value={to()} set={setTo} area />
      <Go of={pay} name="Pay it on" busy="Proving on this device…" quiet /><p class="fine">The ledger shows neither which leg it was, how many, nor to whom.</p></div></details></li>;
}
