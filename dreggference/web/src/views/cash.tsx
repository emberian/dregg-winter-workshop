// SPDX-License-Identifier: AGPL-3.0-or-later
// Shielded notes: what the wallet holds, a private swap, an order in the open, a payment out to Solana, and an address to be paid at.
import { For, Match, Show, Switch, createEffect, createMemo, createSignal, on } from "solid-js";
import type { Chain } from "../chain";
import { TOKEN, ago, base58, dial, money, plainly, size, sol, some, token, units } from "../format";
import type { Session } from "../session";
import type { Cleared } from "../../wallet-ext/src/node";
import { To, addressed } from "./names";
import { Choice, Copy, type Fact, Facts, Field, Go, Panel, bad, doing, good } from "../ui";

type Way = "swap" | "order" | "send" | "receive";

export function Cash(p: { chain: Chain; session: Session }) {
  const { chain, session } = p, [way, setWay] = createSignal<Way>("swap");
  const pool = () => chain.state()?.pool, asset = () => chain.state()?.of?.asset ?? null;
  const live = createMemo(() => session.view()?.notes.filter(n => !n.spent) ?? []);
  const held = (native: boolean) => live().filter(n => (n.asset === "0") === native).reduce((s, n) => s + BigInt(n.amount), 0n);
  const shown = () => session.showing() && session.view() !== undefined;
  const price = () => { const l = pool(); return l && BigInt(l.lamports) > 0n ? Number(l.tokens) / 1e6 / (Number(l.lamports) / 1e9) : undefined; };
  const show = doing(session.show);
  return <>
    <h1>Private balance</h1>
    <Show when={bad(chain.light())}>{e => <p class="banner" role="alert">This page does not accept the node's last state: {e()}</p>}</Show>
    <Show when={shown()}><p class="balance">{dial(held(true), 9)} <span>SOL</span> {dial(held(false), 6)} <span>{TOKEN}</span></p></Show>
    <Show when={price()}>{x => <p class="fine">The pool trades one SOL for {x().toFixed(2)} {TOKEN}. For bundles of goods, a pool with ranges and order books, see <a href="#/markets">Markets</a>.</p>}</Show>
    <div class="columns">
      <Panel title="Trade and pay" class="wide">
        <Choice name="What to do" of={[["swap", "Private swap"], ["order", "Public order"], ["send", "Send to Solana"], ["receive", "Receive"]]} value={way()} set={setWay} />
        <Show when={pool() || way() === "receive" || way() === "send"} fallback={<p class="empty">This network has no pool.</p>}>
          <Switch>
            <Match when={way() === "swap"}><Trade chain={chain} session={session} open={false} /></Match>
            <Match when={way() === "order"}><Trade chain={chain} session={session} open={true} /></Match>
            <Match when={way() === "send"}><Send session={session} /></Match>
            <Match when={way() === "receive"}><Receive session={session} asset={asset()} /></Match>
          </Switch>
        </Show>
      </Panel>
      <div class="stack">
        <Panel title="Your notes" side={<Show when={shown()}><small>{some(chain.state()?.of?.records.length ?? 0, "payment")} tried</small></Show>}>
          <Switch>
            <Match when={!session.me()}><p class="empty">Open a wallet first. Its keys, notes and proofs stay on this device.</p></Match>
            <Match when={session.elsewhere()}><p class="empty">The wallet is on another network.</p></Match>
            <Match when={!session.showing()}><p class="empty">Your wallet finds your notes by trying each payment on the ledger with its key. This page then sees which ones are yours.</p><Go of={show} name="Show my notes" /></Match>
            <Match when={!session.view()?.notes.length}><p class="empty">No notes yet. Choose Receive to get test notes.</p></Match>
            <Match when={true}><ul class="notes"><For each={session.view()!.notes}>{n => <li data-spent={n.spent || undefined}><strong>{money(n.asset, n.amount, asset())}</strong><span>note {n.leafIndex}{n.spent ? ", spent" : ""}</span><Copy text={n.commitment} what="the note's commitment" /></li>}</For></ul></Match>
          </Switch>
          <Show when={session.trouble()}><p class="outcome" data-is="failed" role="alert">{session.trouble()}</p></Show>
        </Panel>
        <Waits session={session} />
        <Show when={chain.state()?.cleared}>{c => <LastClearing of={c()} />}</Show>
        <Activity session={session} />
      </div>
    </div>
  </>;
}

/** Offers whose price has not come. The notes are the wallet's all along. */
function Waits(p: { session: Session }) {
  const all = () => p.session.view()?.waiting ?? [], amounts = (w: { sell: boolean; amount: string; least: string }) => w.sell ? [token(BigInt(w.amount)), sol(BigInt(w.least))] : [sol(BigInt(w.amount)), token(BigInt(w.least))];
  const one = (id: string) => doing(() => p.session.act(x => x.renew(id)));
  return <Show when={all().length}><Panel title="Waiting offers">
    <ul class="log"><For each={all()}>{w => { const back = one(w.id); return <li><strong>{amounts(w)[0]} for at least {amounts(w)[1]}</strong>
      <span>{w.over ? "over" : `until slot ${w.until}`}</span><p>{w.over ? "No batch fills it any more. Your note was never spent." : "Your note is not spent. Each batch tries again when the price moves."}</p>
      <Go of={back} name="Take back" busy="Proving on this device…" quiet /></li>; }}</For></ul>
  </Panel></Show>;
}

/** The last batch of private swaps, in what everybody can see of it. */
function LastClearing(p: { of: Cleared }) {
  const c = () => p.of, price = () => Number(c().rate[1]) / 1e6 / (Number(c().rate[0]) / 1e9), back = () => Number(c().rate[3]) / 1e6 / (Number(c().rate[2]) / 1e9);
  const facts = (): Fact[] => [
    ["Offers filled", String(c().filled)],
    ["Price for all", price().toFixed(3) === back().toFixed(3) ? `${price().toFixed(3)} ${TOKEN} for one SOL` : `${price().toFixed(3)} ${TOKEN} to who gave SOL, ${back().toFixed(3)} from who bought it`],
    ["Traded with the pool", c().sell ? `${token(BigInt(c().amount))} for ${sol(BigInt(c().paid))}` : `${sol(BigInt(c().amount))} for ${token(BigInt(c().paid))}`],
    ["Not filled", c().passed.length ? `${c().passed.length}: the proof shows that the price was not past their limits` : "none"],
    ...(c().leftOut.length ? [["Left out", `${some(c().leftOut.length, "offer")} waited, and the batch does not say why`, "bad"] as Fact] : []),
  ];
  return <Panel title="Last private batch" note={c().filled === 1
    ? "Everybody sees this. Only one offer was filled, so what the pool traded is its amount. Whose it was, and its limit, are not shown."
    : "Everybody sees this. Who traded, each amount and each limit stay between the traders and the nodes that make the batch."}><Facts of={facts()} /></Panel>;
}

export function Activity(p: { session: Session }) {
  return <Show when={p.session.view()?.activity.length}><Panel title="Activity">
    <ul class="log"><For each={p.session.view()!.activity.slice(0, 10)}>{e => <li data-is={e.status}>
      <strong>{e.title}</strong><span>{e.status === "working" ? "under way" : <>{e.seq !== undefined && <a href={"#/ledger/" + e.seq}>batch {e.seq}</a>} {ago(e.at)}</>}</span><p>{plainly(e.detail, p.session.asset())}</p></li>}</For></ul>
  </Panel></Show>;
}

/** A trade with the public pool: by a shielded note, or by the wallet's public account. */
function Trade(p: { chain: Chain; session: Session; open: boolean }) {
  const [sell, setSell] = createSignal(false), [amount, setAmount] = createSignal("1"), [slack, setSlack] = createSignal("1"), [limit, setLimit] = createSignal("");
  const to = addressed(p.session, "payment");
  const give = createMemo(() => { const n = units(amount(), sell() ? 6 : 9); return n || undefined; }), below = createMemo(() => { const n = units(slack(), 2); return n !== undefined && n < 10_000n ? n : undefined; });
  const [quote, setQuote] = createSignal<{ give: bigint; pays: bigint } | { error: string }>();
  let asked = 0;
  createEffect(on([give, sell, () => p.chain.state()?.batches], async () => {
    const mine = ++asked, n = give();
    if (!n) { setQuote(undefined); return; }
    try { const pays = BigInt((await p.chain.node().quote(sell(), n)).pays); if (mine === asked) setQuote({ give: n, pays }); }
    catch (e) { if (mine === asked) setQuote({ error: (e as Error).message }); }
  }));
  const named = () => units(limit(), sell() ? 9 : 6);
  const pays = () => good(quote())?.pays, least = () => !p.open && limit().trim() ? named() || undefined : pays() !== undefined && below() !== undefined ? pays()! * (10_000n - below()!) / 10_000n : undefined;
  const out = (n: bigint) => sell() ? sol(n) : token(n);
  /** How much worse than the pool's price the trade is, in percent. */
  const impact = () => {
    const l = p.chain.state()?.pool, n = give(), got = pays();
    if (!l || !n || !got) return;
    const [a, b] = sell() ? [Number(l.tokens), Number(l.lamports)] : [Number(l.lamports), Number(l.tokens)];
    return (1 - Number(got) / (Number(n) * b / a)) * 100;
  };
  const account = () => good(p.session.view()?.account);
  const go = doing(async () => {
    const n = give(), l = least(), other = to.named() ? to.at() : to.text().trim().toLowerCase();
    if (!n) throw new Error("Enter an amount above zero.");
    if (!l && limit().trim() && !p.open) throw new Error("The least you take is an amount above zero.");
    if (!l) throw new Error(bad(quote()) ?? (pays() === undefined ? "The price has not come yet. Try again in a moment." : "The limit is zero. Give more."));
    if (to.named() && !other) throw new Error("Look the name up first.");
    if (other && !/^(?:[0-9a-f]{2})+$/.test(other)) throw new Error("The other wallet's address is bytes in hex.");
    return p.session.act(x => p.open ? x.order(sell(), n, l) : x.swap(sell(), n, l, other || undefined));
  });
  return <div class="form">
    <Choice name="Direction" of={[["buy", "SOL → " + TOKEN], ["sell", TOKEN + " → SOL"]]} value={sell() ? "sell" : "buy"} set={v => setSell(v === "sell")} />
    <div class="pair"><Field name="Give" unit={sell() ? TOKEN : "SOL"} value={amount()} set={setAmount} numeric /><Field name="Accept at most this much less" unit="%" value={slack()} set={setSlack} numeric /></div>
    <Show when={!p.open}><Field name="Or take at least (optional)" unit={sell() ? "SOL" : TOKEN} value={limit()} set={setLimit} numeric help="With more than the pool pays now, your offer waits for its price." /></Show>
    <Show when={!p.open}><To session={p.session} of={to} name="Pay the result to somebody else (optional)" placeholder="@name, or their shielded address" /></Show>
    <p class="quote" role="status">{bad(quote()) ?? (pays() === undefined ? "Enter an amount." : <>The pool pays <b>{out(pays()!)}</b> now, {impact()?.toFixed(2)}% off its price with fees. You accept no less than {least() === undefined ? "–" : out(least()!)}.</>)}</p>
    <Show when={!p.open || account()} fallback={<p class="empty">An order in the open is made by your public account. <a href="#/markets">Open it with test money</a>, or <a href="#/crossing">bring SOL from Solana</a>.</p>}>
      <Go of={go} name={p.open ? "Place the order" : "Swap"} busy={p.open ? "Working…" : "Proving on this device…"} disabled={!p.session.me()} />
    </Show>
    <p class="fine">{p.open ? "Everybody sees this order and your public account. It is filled in the next batch or not at all." : "Offers that go opposite ways meet inside the batch, all at one price, and only the difference goes to the pool. The nodes that make the batch see your offer. Everybody else sees the totals. If the price does not reach your limit, nothing is spent and you can take the offer back."}</p>
  </div>;
}

function Send(p: { session: Session }) {
  const [amount, setAmount] = createSignal(""), to = addressed(p.session, "solana");
  const go = doing(async () => {
    const n = units(amount(), 9);
    if (!n) throw new Error("Enter an amount of SOL above zero.");
    if (to.named() && !to.at()) throw new Error("Look the name up first.");
    return p.session.act(x => x.exit(to.named() ? base58(to.at()!) : to.text().trim(), n));
  });
  return <div class="form">
    <div class="pair"><Field name="Amount" unit="SOL" value={amount()} set={setAmount} numeric /><To session={p.session} of={to} name="To the Solana address" placeholder="Any address, or @name" /></div>
    <Go of={go} name="Send" busy="Proving on this device…" disabled={!p.session.me()} />
    <p class="fine">Solana sees the amount and who is paid, and not whose note it was. It pays once the batch has settled and somebody asks it to. Let whoever is paid do that, or the network where it does: if you ask, under <a href="#/crossing">Move SOL</a>, your wallet's address is on Solana beside the payment.</p>
  </div>;
}

function Receive(p: { session: Session; asset: string | null }) {
  const [address, setAddress] = createSignal<string>();
  const make = doing(async () => { setAddress(await p.session.address()); });
  const faucet = doing(async () => {
    const e = await p.session.act(x => x.faucet());
    if (!p.session.showing()) await p.session.show();
    return e;
  });
  return <div class="form">
    <Go of={make} name="New address" quiet disabled={!p.session.me()} />
    <Show when={address()}>{a => <p class="address"><Copy text={a()} head={28} tail={12} what="the shielded address" /><small>{size(a().length / 2)}, for one payer. Nothing in two of your addresses says that they are of one wallet.</small></p>}</Show>
    <Show when={p.asset !== null}><Go of={faucet} name="Get test notes" disabled={!p.session.me()} /><p class="fine">The network's faucet pays SOL and {TOKEN} as two new notes. They are worth nothing.</p></Show>
  </div>;
}
