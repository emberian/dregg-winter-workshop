// SPDX-License-Identifier: AGPL-3.0-or-later
// Token launches: open one, buy and sell on its curve from a pocket that does not say whose it is, and take the SOL out again.
import { For, Show, createMemo, createSignal, onCleanup, onMount } from "solid-js";
import { type Launch, type LaunchPocket, type Launches, SYMBOL, affordable, launches, price, slack } from "../../wallet-ext/src/launchpad";
import type { Chain } from "../chain";
import { count, decimal, said, sol, some, units } from "../format";
import type { Session } from "../session";
import { Choice, Facts, Field, Go, Panel, doing } from "../ui";
import "./launchpad.css";

type Desk = { chain: Chain; session: Session };
const whole = (s: string) => /^[1-9][0-9]{0,15}$/.test(s.replaceAll(",", "")) ? BigInt(s.replaceAll(",", "")) : undefined;
/** Lamports for a token, to three places below one lamport. */
const each = (lamports: bigint, tokens: bigint) => tokens ? decimal(lamports * 1000n / tokens, 3) + " lamports" : "";

export function LaunchesView(p: Desk & { symbol: string }) {
  const { chain, session } = p;
  const [all, setAll] = createSignal<Launches>(), [trouble, setTrouble] = createSignal<string>();
  const ready = () => !!session.me() && !session.waits() && !session.elsewhere();
  let asked = 0, live = true;
  const refresh = async () => {
    const now = ++asked;
    try {
      const got = ready() ? await session.ledger().launches() : launches(await chain.node().launches());
      if (live && now === asked) { setAll(got); setTrouble(undefined); }
    } catch (e) { if (live && now === asked) setTrouble(said(e)); }
  };
  onMount(() => {
    void refresh();
    const t = setInterval(() => { if (!document.hidden) void refresh(); }, 2_000);
    onCleanup(() => { live = false; clearInterval(t); });
  });
  /** One act of the wallet, and what the launches are after it. */
  const act = (run: Parameters<Session["act"]>[0]) => session.act(run).finally(refresh);
  const one = createMemo(() => all()?.venues.find(v => v.symbol === p.symbol));
  return <div class="launches">
    <Show when={trouble()}>{t => <p class="banner" role="alert">{t()} <button class="text" type="button" onClick={() => void refresh()}>Retry</button></p>}</Show>
    <Show when={all()} fallback={<Show when={!trouble()}><p class="empty" role="status">Reading the launches…</p></Show>}>{a =>
      <Show when={p.symbol} fallback={<>
        <h1>Token launches</h1>
        <p class="lead">A new token starts on a curve: each one bought costs a little more than the last, and until it reaches its goal you can sell back to it. At the goal all the SOL opens a trading pool with one price. The pool buys back about a quarter of what was sold, and then waits for buyers.</p>
        <ul class="launch-list">
          <For each={a().venues} fallback={<li class="empty">Nobody has launched a token here yet.</li>}>{v => <li>
            <a href={"#/markets/launches/" + v.symbol}>
              <h2>{v.symbol}</h2>
              <span>{v.pool ? "Graduated" : "On the curve"}</span>
              <Progress v={v} />
              <Show when={v.mine?.length}><small>You have {some(v.mine!.length, "pocket")} here.</small></Show>
            </a>
          </li>}</For>
        </ul>
        <Create ready={ready()} full={!a().next} fee={a().fee} act={act} taken={s => a().venues.some(v => v.symbol === s)} />
      </>}>
        <nav class="actions"><a href="#/markets/launches">All launches</a></nav>
        <Show when={one()} fallback={<p class="empty">No token called {p.symbol} was launched on this network.</p>}>{v => <OneLaunch v={v()} chain={chain} session={session} ready={ready()} act={act} />}</Show>
      </Show>}
    </Show>
  </div>;
}

function Progress(p: { v: Launch }) {
  const part = () => p.v.pool ? 100 : Number(BigInt(p.v.sol) * 1000n / BigInt(p.v.goal)) / 10;
  return <div class="launch-progress">
    <progress max={100} value={part()} aria-label="Of the goal" />
    <span>{p.v.pool ? sol(p.v.sol) + " in the pool" : `${sol(p.v.sol)} of ${sol(p.v.goal)}`}</span>
  </div>;
}

type Act = (run: Parameters<Session["act"]>[0]) => Promise<string>;

function Create(p: { ready: boolean; full: boolean; fee: string; act: Act; taken: (symbol: string) => boolean }) {
  const [symbol, setSymbol] = createSignal(""), [supply, setSupply] = createSignal("1000000"), [goal, setGoal] = createSignal("0.02"), [keeps, setKeeps] = createSignal("0"), [first, setFirst] = createSignal("0.005");
  const [made, setMade] = createSignal<string>();
  const start = doing(async () => {
    const n = whole(supply()), g = units(goal(), 9), k = units(keeps(), 2), s = symbol().toUpperCase(), f = units(first(), 9);
    if (!SYMBOL.test(s)) throw new Error("A symbol is 2 to 10 letters or digits and begins with a letter.");
    if (p.taken(s)) throw new Error(s + " is launched already.");
    if (!n || n < 1000n || n > 10n ** 15n) throw new Error("The supply is a whole number of tokens, 1,000 or more.");
    if (!g || g < n || g > 10n ** 15n) throw new Error("The goal has to be a lamport or more for each token: at least " + sol(n) + ".");
    if (k === undefined || k > 1000n) throw new Error("You can keep up to 10% of the supply.");
    if (!f || f * 128n < g) throw new Error("Your first pocket holds at least " + sol((g + 127n) / 128n) + ".");
    setMade(undefined);
    const text = await p.act(l => l.createLaunch(s, n, g, n * k / 10_000n, f));
    setMade(s);
    return text;
  });
  return <Panel title="Launch a token" note="The curve is the same for every launch: it sells about four fifths of what you do not keep on the way to the goal, and the pool opens near the price it ended at. Nobody can change it afterwards.">
    <div class="form">
      <Field name="Symbol" value={symbol()} set={v => setSymbol(v.toUpperCase())} placeholder="LAB" />
      <Field name="Supply" unit="tokens" value={supply()} set={setSupply} numeric />
      <Field name="Goal" unit="SOL" value={goal()} set={setGoal} numeric />
      <Field name="You keep" unit="%" value={keeps()} set={setKeeps} numeric help="Up to 10%, locked for 256 epochs of this network. Everybody sees it." />
      <Field name="Your first pocket" unit="SOL" value={first()} set={setFirst} numeric help="Yours to trade with, or to take out again." />
      <p class="fine">A launch costs {sol(p.fee)} from your private notes. It keeps its place for good, so the price doubles after every eighth. Everybody sees which pockets of it are the creator's.</p>
      <Go of={start} name="Launch" disabled={!p.ready || p.full} />
      <Show when={!p.ready}><p class="fine"><a href="#/you">Open an account</a> to launch a token.</p></Show>
      <Show when={p.full}><p class="fine">This network has all 64 launches that it has room for.</p></Show>
      <Show when={made()}>{s => <p><a href={"#/markets/launches/" + s()}>Go to {s()}</a></p>}</Show>
    </div>
  </Panel>;
}

function OneLaunch(p: Desk & { v: Launch; ready: boolean; act: Act }) {
  const v = () => p.v, kept = () => BigInt(v().grant);
  const buy1 = () => { const some = BigInt(v().supply) / 1000n || 1n, x = price(v(), some); return x === undefined ? "None left" : each(x, some); };
  const sell1 = () => { const some = BigInt(v().supply) / 1000n || 1n, x = price(v(), -some); return x === undefined || BigInt(v().supply) - kept() - BigInt(v().tokens) < some ? undefined : each(x, some); };
  return <>
    <h1>{v().symbol}</h1>
    <Progress v={v()} />
    <Facts of={[
      ["Price to buy", buy1()],
      ...(sell1() ? [["Price to sell", sell1()] as [string, string]] : []),
      ["Bought so far", `${count(BigInt(v().supply) - kept() - BigInt(v().tokens))} of ${count(BigInt(v().supply))}`],
      ["Kept by the creator", kept() ? `${count(kept())}, locked until slot ${count(BigInt(v().cliffSlot))}` : "Nothing locked"],
      ["Trades", count(BigInt(v().trades))],
      ...(v().pool ? [["The pool buys back", `${count(BigInt(v().pool!.buys))} ${v().symbol} at ${count(BigInt(v().pool!.bid))} lamports each`] as [string, string]] : []),
    ]} />
    <Show when={p.ready} fallback={<p class="empty"><a href="#/you">Open an account</a> to buy {v().symbol}.</p>}>
      <For each={(v().mine ?? []).map(q => q.index)}>{index =>
        <Show when={v().mine?.find(q => q.index === index)}>{q => <PocketPanel v={v()} q={q()} act={p.act} />}</Show>}
      </For>
      <Join v={v()} session={p.session} act={p.act} />
    </Show>
  </>;
}

function Join(p: { v: Launch; session: Session; act: Act }) {
  const [amount, setAmount] = createSignal("");
  const fund = doing(async () => {
    const n = units(amount(), 9);
    if (!n || n < 2n) throw new Error("Enter an amount of SOL.");
    const text = await p.act(l => l.fundLaunch(p.v.home, n));
    setAmount("");
    return text;
  });
  return <Panel title={p.v.mine?.length ? "Another pocket" : "Buy " + p.v.symbol} note={"Put SOL from your private notes into a pocket of this launch, and trade from there. Everybody sees what a pocket has and does, and which pockets here are one person's" + (p.v.byMe ? ". Yours are known as the creator's." : ", but not who that is, or which note paid. The node that you use can guess it.")}>
    <div class="form">
      <Field name="From your private notes" unit="SOL" value={amount()} set={setAmount} numeric help={"At least " + sol(p.v.least) + "."} />
      <Go of={fund} name="Put in" disabled={p.v.nextIndex === null} />
      <p class="fine">No private notes yet? <a href="#/you/notes">Make one</a> from your account.</p>
    </div>
  </Panel>;
}

function PocketPanel(p: { v: Launch; q: LaunchPocket; act: Act }) {
  const [side, setSide] = createSignal<"buy" | "sell">("buy"), [amount, setAmount] = createSignal("");
  const tokens = () => { const n = whole(amount()); return n === undefined ? undefined : side() === "buy" ? n : -n; };
  const now = () => { const t = tokens(); return t === undefined ? undefined : price(p.v, t); };
  const most = () => side() === "buy" ? affordable(p.v, BigInt(p.q.cash) * 98n / 100n) : BigInt(p.q.tokens);
  /** While the launch buys the tokens back, nobody leaves them in a place. */
  const stays = () => price(p.v, -BigInt(p.q.tokens)) !== undefined;
  const trade = doing(async () => {
    const t = tokens(), x = now();
    if (t === undefined) throw new Error("Enter a whole number of tokens.");
    if (x === undefined) throw new Error(t > 0n ? "The launch does not have that many left." : "The launch has no SOL for that many now.");
    if (t < 0n && -t > BigInt(p.q.tokens)) throw new Error("This pocket has " + count(BigInt(p.q.tokens)) + " " + p.v.symbol + ".");
    if (t > 0n && x > BigInt(p.q.cash)) throw new Error("That costs " + sol(x) + ", and this pocket has " + sol(p.q.cash) + ".");
    const text = await p.act(l => l.tradeLaunch(p.v, p.q, t, slack(t, x)));
    setAmount("");
    return text;
  });
  const leave = doing(() => p.act(l => l.leaveLaunch(p.v, p.q))), back = doing(() => p.act(l => l.unparkLaunch(p.v, p.q))), release = doing(() => p.act(l => l.releaseLaunch(p.v, p.q)));
  return <Panel title={p.q.parked ? "Your parked " + p.v.symbol : "Your pocket"} class="pocket">
    <p class="pocket-balance"><Show when={!p.q.parked}><strong data-cash={p.q.cash}>{sol(p.q.cash)}</strong></Show><strong data-tokens={p.q.tokens}>{count(BigInt(p.q.tokens))} {p.v.symbol}</strong></p>
    <Show when={!p.q.parked} fallback={<div class="form"><Go of={back} name="Bring back to sell" /></div>}>
      <div class="form">
        <Choice name="Side" of={[["buy", "Buy"], ["sell", "Sell"]] as const} value={side()} set={s => { setSide(s); setAmount(""); }} />
        <Field name={side() === "buy" ? "Tokens to buy" : "Tokens to sell"} unit={p.v.symbol} value={amount()} set={setAmount} numeric
          help={<button class="text" type="button" onClick={() => setAmount(String(most()))}>{(side() === "buy" ? "Most you can buy: " : "All: ") + count(most())}</button>} />
        <Show when={now()}>{x => <p role="status">{side() === "buy" ? "Costs about " : "Brings about "}{sol(x())}</p>}</Show>
        <Go of={trade} name={(side() === "buy" ? "Buy " : "Sell ") + p.v.symbol} />
        <p class="fine">You sign one exact price. If somebody trades first, your wallet signs again within 2% of the price you saw; beyond that nothing leaves your pocket. Orders are not hidden: whoever makes the next batch sees yours first and can trade ahead of it, inside those 2%.</p>
      </div>
      <Show when={BigInt(p.q.cash) > 1n}>
        <Go of={leave} name="Take the SOL out" quiet disabled={stays()} />
        <Show when={BigInt(p.q.tokens) > 0n}><p class="fine">{stays() ? "Sell your " + p.v.symbol + " first." : "The launch has no SOL for all your " + p.v.symbol + " now. They stay here for you, and you can bring them back to sell."}</p></Show>
      </Show>
      <Show when={p.v.byMe && BigInt(p.v.grant) > 0n}><Go of={release} name={"Take the creator's " + p.v.symbol} quiet /></Show>
    </Show>
  </Panel>;
}
