// SPDX-License-Identifier: AGPL-3.0-or-later
// Shielded notes: what the wallet holds, a private swap, a payment out to Solana, and an address to be paid at.
import { For, type JSX, Match, Show, Switch, createEffect, createMemo, createRoot, createSignal, on, onCleanup } from "solid-js";
import { FlowSettlement } from "./flow_settlement";
import { StreamingTabs } from "./streaming_tabs";
import { WayOut } from "./way_out";
import type { Chain } from "../chain";
import { actionMethod, flowProof, flowReadiness } from "../lib/settlement";
import { TOKEN, ago, base58, decimal, dial, money, plainly, said, size, sol, some, token, units } from "../format";
import type { Session } from "../session";
import { LEAST_PRIVATE_ORDERS, type Entry } from "../../wallet-ext/src/ledger";
import { Unconfirmed, type Cleared, type ClearedFlow } from "../../wallet-ext/src/node";
import { invoiceHolding } from "../lib/invoice_note";
import { InvoiceDrawer } from "./named_invoice";
import { Unsaved } from "./keys";
import { To, addressed } from "./names";
import { kept } from "./name-tree";
import { ByPasskey, Locked } from "./passkey";
import { flowLimit, flowLot, flowQuote, lotSize } from "../flow-order";
import { Choice, Copy, CopyButton, Facts, Field, Go, Lines, Panel, Rows, Sum, Tabs, Turn, bad, doing, good, onceOpen, type Doing, type Fact } from "../ui";
import { TransportBadge, transportSummary } from "./transport";

/** Lamports the network takes for a payment into notes. */
const FEE = 5_000n;

type Way = "pay" | "tabs" | "add" | "swap" | "limit" | "send" | "receive";
const PRIVATE = [["swap", "Swap"], ["limit", "Limit order"]] as const;
const BALANCE = [["add", "Add SOL"], ["receive", "Receive"], ["send", "Send to Solana"], ["pay", "Pay privately"], ["tabs", "Streaming tabs"]] as const;

export function privateOrders(chain: Chain) {
  return chain.state()?.of?.asset !== "0" && !!chain.network()?.flow && actionMethod(chain) === "proof" && flowProof(chain.state());
}
/** Whether they are refused, and not only unknown until the light client has the newest batch. */
export function privateOrdersRefused(chain: Chain) {
  const method = actionMethod(chain);
  return method === "unsupported" || (method === "proof" && flowReadiness(chain.state()) === "unsupported");
}

export function Cash(p: { chain: Chain; session: Session; kind: "notes" | "balance"; at: string; stop?: string | undefined; check?: (() => void) | undefined }) {
  const { chain, session, kind } = p;
  const ways: readonly (readonly [Way, string])[] = kind === "notes" ? PRIVATE : BALANCE;
  const [requested, setWay] = createSignal<Way>(ways.find(([id]) => id === p.at)?.[0] ?? ways[0]![0]);
  const [eyes, setEyes] = createSignal<"mine" | "all">("mine");
  const pool = () => chain.state()?.pool, asset = () => chain.state()?.of?.asset ?? null;
  const available = createMemo(() => {
    if (kind === "notes") return ways;
    if (asset() === "0") return ways.filter(([id]) => id === "receive" || id === "pay");
    return chain.state()?.of?.payWord === true ? ways : ways.filter(([id]) => id !== "tabs");
  });
  const way = () => available().some(([id]) => id === requested()) ? requested() : available()[0]![0];
  const live = createMemo(() => session.view()?.notes.filter(n => !n.spent) ?? []);
  const assets = createMemo(() => {
    const balances = new Map<string, bigint>();
    for (const n of live()) if (BigInt(n.amount)) balances.set(n.asset, (balances.get(n.asset) ?? 0n) + BigInt(n.amount));
    return [...balances].map(([id, amount]) => ({ id, amount }));
  });
  const notesOf = (native: boolean) => live().filter(n => n.asset === (native ? "0" : asset() === "0" ? null : asset()) && BigInt(n.amount) > 0n);
  const held = (native: boolean) => notesOf(native).reduce((s, n) => s + BigInt(n.amount), 0n);
  const count = (native: boolean) => notesOf(native).length;
  const shown = () => session.showing() && session.view() !== undefined;
  const price = () => { const l = pool(); return l && BigInt(l.lamports) > 0n && BigInt(l.tokens) > 0n ? Number(l.tokens) / 1e6 / (Number(l.lamports) / 1e9) : undefined; };
  // Keep the normal wallet disclosure rules. Recompute from the
  // wallet's own view after consent, and drop old matches on a new head.
  const selected = createMemo(() => {
    const target = kind === "balance" && eyes() === "mine" && session.invoiceNote?.();
    if (!target || !session.showing() || session.elsewhere()) return;
    const n = chain.network(), s = chain.link().is === "up" ? chain.state() : undefined;
    return invoiceHolding(target, session.view(), { holder: session.me()?.address, vault: n?.vault, anchor: n?.anchor,
      batches: s?.batches, commitment: s?.commitment, showing: session.showing() });
  });
  const show = doing(session.show);
  const mergeSol = doing(() => session.act(x => x.mergeNotes("0")));
  const mergeToken = doing(() => {
    const id = asset();
    if (!id) throw new Error("No token asset on this network.");
    return session.act(x => x.mergeNotes(id));
  });
  // The wallet in this page is this page. The extension shows its notes to no site that its user has not let see them.
  createEffect(on(() => session.view() !== undefined && !session.elsewhere() && !session.showing() && !session.hasExtension() && !!chain.state()?.of, yes => { if (yes) void show.start(); }));
  const hand: Hand = {
    held: native => shown() ? held(native) : undefined,
    count: native => shown() ? count(native) : 0,
    merge: native => native ? mergeSol : mergeToken,
    show,
    partial: () => chain.state()?.of?.recordsWhole === false,
    add: () => {
      if (kind === "balance") setWay("add");
      else location.hash = "#/you/notes";
    },
  };
  const trade = () => privateOrders(chain), orders = onceOpen(trade, () => privateOrdersRefused(chain));
  const notesURL = () => "#/markets/notes/" + base58(chain.state()!.of!.account);
  return <div class="stage">
    <div class="stage-head">
      <Show when={shown() && live().length}>
        <p class="balance-of">Private balance</p>
        <p class="balance">{dial(held(true), 9)} <span>SOL</span> <Show when={asset() !== "0"}>{dial(held(false), 6)} <span>{TOKEN}</span></Show></p>
        <Show when={asset() === "0"}>
          <For each={assets().filter(a => a.id !== "0")}>{a => <p>{money(a.id, a.amount)}</p>}</For>
        </Show>
      </Show>
      <Locked session={session} />
      <Show when={bad(chain.light())}>{e => <p class="banner" role="alert">Could not verify the latest state. {e()} <a href="#/network/node">Check node</a></p>}</Show>
    </div>
    <section class="card" aria-label={kind === "balance" ? "Manage private notes" : "Private order"}>
      <Show when={kind === "balance" || orders()} fallback={<h2>Private orders</h2>}>
        <Tabs name={kind === "notes" ? "Order type" : "Private notes"} of={available()} value={way()} set={setWay} />
      </Show>
      <Show when={kind === "notes" && orders() && p.stop}>
        <p role="status">{p.stop}</p>
        <nav class="actions">
          <Show when={p.check}>{check => <button class="text" type="button" onClick={() => check()()}>Check again</button>}</Show>
          <a href="#/you/notes">Manage your notes</a>
        </nav>
      </Show>
      <Show when={price() || kind === "balance" || asset() === "0"} fallback={<p class="empty">{pool() ? "This pool has no liquidity." : "This network has no pool."} <a href="#/markets">View markets</a></p>}>
        <Switch>
          <Match when={kind === "notes" && asset() === "0"}>
            <p class="empty">This pool accepts private payments. Its verifier does not settle swaps.</p>
            <Show when={shown()} fallback={<Go of={show} name="Show my notes" />}>
              <PrivatePayment assets={assets()} session={session} pool={asset()} />
            </Show>
          </Match>
          <Match when={kind === "notes" && !orders()}>
            <p class="empty">Private orders are unavailable on {chain.network()?.name}. <Show when={chain.network()?.flow}>This account needs an L1 proof for private swaps.</Show></p>
            <a href="#/network/node">Choose another node</a>
          </Match>
          <Match when={way() === "swap"}><Trade chain={chain} session={session} hand={hand} stop={p.stop} is="swap" /></Match>
          <Match when={way() === "limit"}><Trade chain={chain} session={session} hand={hand} stop={p.stop} is="limit" /></Match>
          <Match when={way() === "pay"}>
            <Show when={shown()} fallback={<Go of={show} name="Show my notes" />}>
              <PrivatePayment assets={assets()} session={session} pool={asset()} />
            </Show>
          </Match>
          <Match when={way() === "tabs"}><StreamingTabs chain={chain} session={session} /></Match>
          <Match when={way() === "add"}><Add session={session} /></Match>
          <Match when={way() === "send"}><Send chain={chain} session={session} hand={hand} /></Match>
          <Match when={way() === "receive"}>
            <Receive session={session} hand={hand} />
            <Show when={asset() !== "0"}><InvoiceDrawer session={session} chain={chain} /></Show>
          </Match>
        </Switch>
      </Show>
    </section>
    <div class="stage-side">
      <Unsaved session={session} holds={live().length > 0} />
      <Waits session={session} />
      <Show when={kind === "balance"}>
        <Show when={trade()}><p><a href={notesURL()}>Trade with private notes</a></p></Show>
      <Show when={session.me() && !session.elsewhere()}><Panel title="Your notes">
        <Discovery chain={chain} session={session} />
        <Show when={selected()}>{found =>
          <div class="notice">
            <p role="status">Saved invoice · {found().text}</p>
            <Show when={found().note?.spent === false}>
              <p>Pay privately lets the wallet choose an eligible note for the amount you enter.</p>
            </Show>
            <button type="button" class="text" onClick={() => session.selectInvoiceNote(undefined)}>Clear selection</button>
          </div>
        }</Show>
        <Switch fallback={<><Tabs name="Whose eyes" of={[["mine", "What you see"], ["all", "What everybody sees"]]} value={eyes()} set={setEyes} />
          <Show when={eyes() === "mine"} fallback={<Outside chain={chain} session={session} />}><ul class="notes"><For each={session.view()!.notes}>{n => <li data-spent={n.spent || undefined}><strong>{money(n.asset, n.amount, asset())}</strong><span>note {n.leafIndex}{n.spent ? ", spent" : ""}</span><Show when={selected()?.note === n}><span>From this invoice</span></Show><details><summary>Commitment</summary><Copy text={n.commitment} what="the note's commitment" /></details></li>}</For></ul>
          <Show when={count(true) > 2}><Go of={mergeSol} name={`Merge ${count(true)} SOL notes`} busy="Merging notes…" quiet /></Show>
          <Show when={count(false) > 2}><Go of={mergeToken} name={`Merge ${count(false)} ${TOKEN} notes`} busy="Merging notes…" quiet /></Show></Show></>}>
          <Match when={bad(session.view()?.batch)}>{error => <p class="banner" role="alert">Couldn’t verify notes. {error()}</p>}</Match>
          <Match when={!session.showing()}><p class="empty">Your wallet finds your notes by trying each payment on the ledger with its key. This page then sees which ones are yours.</p><Go of={show} name="Show my notes" quiet /></Match>
          <Match when={!session.view()}><p class="empty"><span class="skeleton wide" /></p></Match>
          <Match when={!session.view()!.notes.length && chain.state()?.of?.recordsWhole === false}><p class="empty" role="status">Waiting for this node to finish loading payment history. Wait a moment, or <a href="#/network/node">ask another node</a>.</p></Match>
          <Match when={!session.view()!.notes.length}><p class="empty">No notes yet. {asset() === "0" ? "Share a shielded address to receive a private payment." : "Add SOL from your public account."}</p></Match>
        </Switch>
        <Show when={chain.state()?.of?.recordsWhole === false && session.view()?.notes.length}><p class="notice">This node does not have every payment that there was. If one of your notes is missing here, wait a moment or <a href="#/network/node">ask another node</a>.</p></Show>
        <Show when={session.trouble()}><p class="outcome" data-is="failed" role="alert">{session.trouble()}</p></Show>
      </Panel></Show>
      <Show when={session.elsewhere()}><p class="empty">The wallet is on another network.</p></Show>
      <Activity session={session} />
      </Show>
      <Show when={kind === "notes"}>
        <p><a href="#/you/notes">Manage your private notes</a></p>
        <Show when={chain.state()?.cleared}>{c => <LastClearing of={c()} />}</Show>
      </Show>
    </div>
  </div>;
}

/** What the wallet has to give, and how it comes to have something. */
type Hand = { held: (native: boolean) => bigint | undefined; count: (native: boolean) => number; merge: (native: boolean) => Doing; show: Doing; partial: () => boolean;
  /** To the form by which the public account pays into notes, where a wallet gets its first ones so. */
  add: () => void };
/** The action's button, or what comes before it: a wallet, a look at its notes, or something in it. */
function Do(p: { session: Session; hand: Hand; needs?: boolean; children: JSX.Element }) {
  const open = doing(() => p.session.start("new"));
  const empty = () => p.needs !== false && p.hand.held(true) === 0n && p.hand.held(false) === 0n;
  return <Switch fallback={p.children}>
    <Match when={p.session.opening()}><div class="go"><button type="button" class="primary" disabled>Reading your wallet…</button></div></Match>
    <Match when={!p.session.me()}><Go of={open} name="Open a wallet to start" busy="Making your keys…" quiet={p.session.waits()} />
      <Show when={!p.session.hasExtension() && p.session.passkeys() !== "no"}><details open={p.session.waits()}><summary>Use a passkey</summary><ByPasskey session={p.session} name={p.session.waits() ? "Open my wallet" : "Open a wallet with a passkey"} quiet={!p.session.waits()} then={from => p.session.start(from)} /></details></Show></Match>
    <Match when={p.needs !== false && p.hand.held(true) === undefined}><Go of={p.hand.show} name="Show my balance" busy="Looking for your notes…" /></Match>
    <Match when={empty() && p.hand.partial()}><p class="empty" role="status">Waiting for this node to finish loading payment history. Try again in a moment.</p></Match>
    <Match when={empty()}><div class="go"><button type="button" class="primary" onClick={p.hand.add}>Add SOL first</button></div></Match>
  </Switch>;
}

/** Offers whose price has not come. The notes are the wallet's all along. */
function Waits(p: { session: Session }) {
  const all = () => p.session.view()?.waiting ?? [], amounts = (w: { sell: boolean; amount: string; least: string }) => w.sell ? [token(BigInt(w.amount)), sol(BigInt(w.least))] : [sol(BigInt(w.amount)), token(BigInt(w.least))];
  const one = (id: string, cleared = false) => doing(() => p.session.act(x => cleared ? x.settleFlow(id) : x.renew(id)));
  const waitOn = (id: string) => doing(() => p.session.act(x => x.waitOnFlow(id)));
  const tradeNow = (id: string) => doing(() => p.session.act(x => x.tradeNowFlow(id)));
  return <Show when={all().length}><Panel title="Waiting offers">
    <ul class="log"><Rows each={all()} by={w => w.id + String(w.cleared) + String(w.over) + String(w.unknown) + String(w.opened) + String(w.waited) + String(w.windowNonPublic)}>{w => {
      // One state for each button as long as the row stands: a call in the button's own place would make another at every read.
      const back = one(w.id, w.cleared), wait = waitOn(w.id), now = tradeNow(w.id);
      const np = w.windowNonPublic ?? 0, pm = w.windowPublicMaker ?? 0;
      const crowd = `${np} of 3 non-public ${np === 1 ? "order" : "orders"} in the window${pm > 0 ? ` (+ ${pm} public standing maker, not counted)` : ""}.`;
      return <li><strong>{amounts(w)[0]} for at least {amounts(w)[1]}</strong>
      <span>{w.cleared ? "Listed for collection" : w.opened ? "Not paid" : w.waited ? "Wait ran out" : w.over ? "Window closed" : w.unknown ? "Checking the order" : `until slot ${w.until}`}</span>
      <p>{w.cleared ? "Prove the payout to release both notes."
        : w.opened ? "It was summed with others in a batch, and the sum paid none of them. Nothing of yours was spent. Take the note back and offer it again."
        : w.waited ? `${crowd} Wait on, trade now though the others in the batch may work out your order, or take it back. Your choice goes into the signed order.`
        : w.over ? "Check the settled notes in Activity before taking back this offer."
        : w.unknown ? "The node has not shown this order in the current window."
        : `${crowd} Your note is unspent until the order clears.`}</p>
      <div class="actions">
        <Show when={w.waited}>
          <Go of={wait} name="Wait on" busy="Waiting on…" quiet />
          <Go of={now} name="Trade now (others may work out your order)" busy="Proving on this device…" quiet />
        </Show>
        <Go of={back} name={w.cleared ? "Collect payout" : "Take back"} busy="Proving on this device…" quiet />
      </div></li>;
    }}</Rows></ul>
  </Panel></Show>;
}

/** The visitor's own notes as the ledger has them for everybody else. */
function Outside(p: { chain: Chain; session: Session }) {
  const of = () => p.chain.state()!.of!;
  return <><ul class="notes"><For each={p.session.view()!.notes}>{n => <li><strong>Payment {n.leafIndex}</strong><details><summary>Commitment</summary><Copy text={n.commitment} what="the note commitment" /></details></li>}</For></ul>
    <p class="fine">Everybody has {some(of().records.length, "payment")} and {some(of().spent.length, "mark")} of spent notes. Payments between notes hide the amount and the owner, and a mark does not say which payment was spent. When SOL goes in, everybody sees from which public account and how much. When it leaves for Solana, everybody sees to whom and how much.</p></>;
}

/** What a clearing took, in words: the pool's fee of what crossed with it, the proposer's, and what the venue's reserve gained or gave. */
function fees(f: ClearedFlow): string {
  const abs = (n: bigint) => n < 0n ? -n : n;
  const said = (n: bigint, of: (n: bigint) => string) => n === 0n ? [] : [`the venue's reserve ${n > 0n ? "gained" : "gave"} ${of(abs(n))}`];
  const clearing = BigInt(f.clearingFee ?? "0"), residual = BigInt(f.settlerFee) - clearing;
  const taken = [];
  if (clearing > 0n) taken.push(`${sol(clearing)} in clearing fees from buyers`);
  if (f.poolFee !== "0") taken.push(`${sol(f.poolFee)} to the pool`);
  if (residual > 0n) taken.push(`${sol(residual)} to the ledger from the crossing`);
  return [...(taken.length ? taken : ["none"]), ...said(BigInt(f.reserveGain[0]), sol), ...said(BigInt(f.reserveGain[1]), token)].join(", ");
}

/** The last batch of private swaps, in what everybody can see of it. */
function LastClearing(p: { of: Cleared }) {
  const c = () => p.of, price = () => Number(c().rate[1]) / 1e6 / (Number(c().rate[0]) / 1e9), back = () => Number(c().rate[3]) / 1e6 / (Number(c().rate[2]) / 1e9);
  const facts = (): Fact[] => [
    ["Offers filled", String(c().filled)],
    ["Price for all", price().toFixed(3) === back().toFixed(3) ? `${price().toFixed(3)} ${TOKEN} for one SOL` : `${price().toFixed(3)} ${TOKEN} to who gave SOL, ${back().toFixed(3)} from who bought it`],
    ["Traded with the pool", c().amount === "0" ? "nothing: the offers had all of each other" : c().sell ? `${token(BigInt(c().amount))} for ${sol(BigInt(c().paid))}` : `${sol(BigInt(c().amount))} for ${token(BigInt(c().paid))}`],
    ...(c().flow ? [["Fees", fees(c().flow!)] as Fact] : []),
    ["Not filled", c().passed.length ? `${c().passed.length}: the proof shows that the price was not past their limits` : "none"],
    ...(c().leftOut.length ? [["Left out", `${some(c().leftOut.length, "offer")} waited, and the batch does not say why`, "bad"] as Fact] : []),
  ];
  return <Panel title="Last private batch" note={c().filled === 1
    ? "Only one offer filled. The pool trade can reveal its size."
    : "The batch totals are public. Anyone who knows all the other orders can work out the remaining one."}><Facts of={facts()} /></Panel>;
}

export function CheckOrder(p: { session: Session; entry: Entry }) {
  const check = doing(async () => {
    try { await p.session.ledger().checkOrder(p.entry.id); }
    catch (e) { throw new Error("No fresh receipt. " + said(e)); }
    await p.session.refresh(true);
  });
  return <Show when={(p.entry.offer || p.entry.draft) && p.entry.status !== "working"}>
      <Show when={p.entry.flowOutcome}>{out => <details>
        <summary>Finalized vault evidence</summary>
        <p>At settlement count {out().settlements}, the certified header put the next batch at {out().certifiedNext}. Inbox entries consumed {out().consumed}.</p>
        <Copy text={out().root} what="the state root" />
        <Show when={out().change}>{c => <p>Change commitment <Copy text={c().commitment} what="the change commitment" /></p>}</Show>
        <Show when={out().state === "credited"}>
          <p>SOL commitment <Copy text={out().money!.commitment} what="the SOL commitment" /></p>
          <p>Asset commitment <Copy text={out().goods!.commitment} what="the asset commitment" /></p>
        </Show>
        <p>This check shows the notes at that root. It cannot identify the clearing batch or prove a withdrawal.</p>
      </details>}</Show>
    <Go of={check} name="Check settled notes" busy="Checking the vault…" quiet />
  </Show>;
}

export function Activity(p: { session: Session }) {
  return <Show when={p.session.view()?.activity.length}><Panel title="Activity">
    <ul class="log"><For each={p.session.view()!.activity.filter((e, i) => i < 10 || e.offer || e.draft)}>{e => <li data-is={e.status}>
      <strong>{e.title}</strong><span>{e.status === "working" ? "under way" : <>{e.status === "unconfirmed" && (e.offer || e.draft) && "Unconfirmed · "}{e.seq !== undefined && <a href={"#/network/batch/" + e.seq}>batch {e.seq}</a>} {ago(e.at)}</>}</span><p>{plainly(e.detail, p.session.asset())}</p>
      <CheckOrder session={p.session} entry={e} />
    </li>}</For></ul>
  </Panel></Show>;
}

/** How long the form of an order that was sent looks for what comes of it. A lone order is paid out within seconds. */
const LOOKS = 20_000;
/** What `look` finds, as soon as it does, or nothing within `ms`. */
const found = <T,>(look: () => T | undefined, ms: number) => new Promise<T | undefined>(resolve => createRoot(dispose => {
  const end = (x?: T) => { clearTimeout(late); resolve(x); queueMicrotask(dispose); }, late = setTimeout(() => end(), ms);
  createEffect(() => { const x = look(); if (x !== undefined) end(x); });
}));

/** A trade with the pool: by a shielded note at its price now, or by one that waits for a price. */
function Trade(p: { stop?: string | undefined; chain: Chain; session: Session; hand: Hand; is: "swap" | "limit" }) {
  const [sell, setSell] = createSignal(false), [amount, setAmount] = createSignal("1"), [slack, setSlack] = createSignal("1"), [limit, setLimit] = createSignal(""), [setting, setSetting] = createSignal(false), [else_, setElse] = createSignal(false);
  const [keeper, setKeeper] = createSignal(false), [typed, setTyped] = createSignal(false);
  /** Where Solana follows every leg of the notes, no order goes without its terms told to the producers. */
  const mustTell = () => (p.chain.state()?.of?.exit as { legs?: boolean } | undefined)?.legs === true && !keeper();
  /** The private orders that wait now. The standing maker's terms are public, so it hides nobody. */
  const others = () => { const s = p.chain.state(); return s?.window?.filter(w => !w.shut && w.crowd !== "public_maker" && BigInt(w.until) >= BigInt(s.slot)).length ?? 0; };
  /** With too few of them the owner says before the proof whether to trade at once. The word is in the proof, so to ask afterwards costs a second one. */
  const lone = () => others() < LEAST_PRIVATE_ORDERS - 1, [how, setHow] = createSignal<"" | "now" | "wait">("");
  // The example amount is one that this wallet can give.
  createEffect(() => { const h = p.hand.held(!sell()), n = units(amount(), sell() ? 6 : 9); if (!typed() && !sell() && h && n && n > h) setAmount(decimal(h, 9).replaceAll(",", "")); });
  const write = (v: string) => { setTyped(true); setAmount(v); };
  const to = addressed(p.session, "payment"), gives = () => sell() ? TOKEN : "SOL", gets = () => sell() ? "SOL" : TOKEN;
  const give = createMemo(() => { const n = units(amount(), sell() ? 6 : 9); return n || undefined; }), below = createMemo(() => { const n = units(slack(), 2); return n !== undefined && n < 10_000n ? n : undefined; });
  const buyLotFee = () => BigInt(p.chain.state()?.flowBuyLotFee ?? "0");
  const buyLot = createMemo(() => {
    const market = p.chain.network()?.flow, pool = p.chain.state()?.pool;
    if (!sell() && market && pool) return flowLot(market, false, buyLotFee(), BigInt(pool.lamports), BigInt(pool.tokens))?.cost;
  });
  const localQuote = createMemo(() => {
    const l = p.chain.state()?.pool, n = give();
    if (!l || !n) return undefined;
    const market = p.chain.network()?.flow;
    const q = market && flowQuote(market, sell(), n, buyLotFee(), BigInt(l.lamports), BigInt(l.tokens));
    return q ? { give: n, pays: q.pays } : { error: "The order must fund a whole lot at the current price." };
  });
  const named = () => units(limit(), sell() ? 9 : 6);
  const pays = () => good(localQuote())?.pays, least = () => p.is === "limit" ? named() || undefined : pays() !== undefined && below() !== undefined ? pays()! * (10_000n - below()!) / 10_000n : undefined;
  const orderError = () => {
    const n = give(), l = least(), market = p.chain.network()?.flow;
    if (!n || n >= 1n << 62n) return "Enter a positive amount within the order limit.";
    if (!market) return "This node cannot take private orders.";
    if (lotSize(market) <= 0n) return "This market has no valid lot size.";
    if (sell() && n % lotSize(market) !== 0n) return `Sell in whole lots of ${token(lotSize(market))}.`;
    if (l && l >= 1n << 62n) return "The minimum exceeds the order limit.";
    if (!l) return p.is === "limit" ? "Enter a positive minimum." : bad(localQuote()) ?? "Check the amount and price tolerance.";
    if (!flowLimit(market, sell(), n, l, buyLotFee())) return "No tick on this market satisfies that amount and minimum.";
  };
  const out = (n: bigint) => sell() ? sol(n) : token(n);
  const clearingFee = () => {
    const market = p.chain.network()?.flow, n = give(), l = least();
    return market && n && l ? flowLimit(market, sell(), n, l, buyLotFee())?.fee : undefined;
  };
  const go = doing(async () => {
    const n = give(), l = least(), other = to.named() ? to.at() : to.text().trim().toLowerCase();
    if (!privateOrders(p.chain)) throw new Error("The newest batch is not verified yet. Try again in a moment.");
    const error = p.stop || orderError();
    if (error || !n || !l) throw new Error(error ?? "Check the order.");
    if (to.named() && !other) throw new Error("Look the name up first.");
    if (other && !/^(?:[0-9a-f]{2})+$/.test(other)) throw new Error("The other wallet's address is bytes in hex.");
    if (lone() && !how()) throw new Error("Choose whether to trade now or to wait for others.");
    const tradeNow = lone() && how() === "now", native = sell(), had = p.hand.held(native);
    const entry = await p.session.actEntry(x => x.swap(sell(), n, l, other || undefined, keeper(), { tradeNow }));
    const detail = plainly(entry.detail, p.session.asset()), offer = entry.offer;
    // The node answers before the batch, so the wallet has no more to say yet. What came of the order shows here a moment later: among the wallet's own notes, or in the list of orders that wait.
    if (entry.status === "unconfirmed" && offer?.recovery === "pending" && had !== undefined && !other) {
      const came = await found(() => {
        const now = p.hand.held(native);
        if (now !== undefined && now > had) return `You got ${native ? sol(now - had) : token(now - had)}. It is in your private balance.`;
        if (!tradeNow && p.chain.state()?.window?.some(w => w.intent === offer.intent && !w.shut)) return "Your order waits for others to trade with. Your notes show it, and there you can also trade at once.";
      }, LOOKS);
      if (came) return came;
    }
    if (entry.status === "unconfirmed") throw new Unconfirmed(detail);
    return detail;
  });
  const has = () => p.hand.held(!sell());
  const short = () => { const n = give(), h = has(); return n !== undefined && h !== undefined && n > h; };
  /** For one SOL, by this very amount. */
  const rate = () => { const n = give(), got = pays(); if (!n || !got) return; const [sol_, usd] = sell() ? [Number(got) / 1e9, Number(n) / 1e6] : [Number(n) / 1e9, Number(got) / 1e6]; return usd / sol_; };
  const turn = () => { const got = pays(); setTyped(true); setSell(!sell()); setLimit(""); if (got) setAmount(decimal(got, sell() ? 6 : 9).replaceAll(",", "")); };
  return <><div class="form" onInput={go.clear}>
    <div class="sums"><Sum name="You give" label="Give" of={gives()} value={amount()} set={write} places={sell() ? 6 : 9} most={has()} has={has() === undefined ? undefined : dial(has()!, sell() ? 6 : 9) + " " + gives()} />
      <Turn turn={turn} />
      <Show when={p.is === "limit"} fallback={<Sum name="At the pool’s price" label="Estimated return" of={gets()} value={pays() === undefined ? "" : decimal(pays()!, sell() ? 9 : 6)} />}>
        <Sum name="You want at least" of={gets()} value={limit()} set={setLimit} has={pays() === undefined ? undefined : `Current estimate ${out(pays()!)}`} /></Show></div>
    <p class="fine">You trade with the other orders in your batch. The pool takes only what rounding leaves. All get one price, never a worse one than your minimum comes to. If too few want the other side, only part of your order fills, or none, and the rest of what you give comes back.</p>
    <Show when={buyLot()}>{cost => <p class="fine">One lot at the pool’s price costs {sol(cost())}, including fees.</p>}</Show>
    <FlowSettlement chain={p.chain} keeper={keeper()} set={setKeeper} />
    <Show when={lone()}>
      <Choice name="When to trade" of={[["now", "Trade now"], ["wait", "Wait for others"]]} value={how()} set={setHow} />
      <p class="fine">{others() ? "One other private order is waiting." : "No other private order is waiting."} {how() === "now" ? "Yours trades in the next batch. The others in that batch may work out your order."
        : how() === "wait" ? `Yours waits until ${LEAST_PRIVATE_ORDERS} are there. Then no other trader can work it out from the batch’s sum alone. You can still trade at once later, which takes another proof.`
        : "Trade at once, or wait for company that hides your order better."}</p>
    </Show>
    <WayOut session={p.session} into="trade" />
    <Show when={orderError()}>{e => <p class="outcome" data-is="failed" role="alert">{e()}</p>}</Show>
    <Lines of={[
      rate() !== undefined && p.is !== "limit" && ["Price", `1 SOL = ${rate()!.toFixed(2)} ${TOKEN}`],
      clearingFee() !== undefined && ["Clearing fee included", sol(clearingFee()!)],
      p.is !== "limit" && ["Minimum if filled whole", <>{least() === undefined ? "–" : out(least()!)} <button type="button" class="text" aria-expanded={setting()} onClick={() => setSetting(!setting())}>{slack() || "0"}% less</button></>],
      p.is === "limit" && ["While waiting", "you can take the offer back before clearing. Even a zero fill can require collection"]]} />
    <Show when={setting() && p.is !== "limit"}><div class="slack"><Choice name="Accept at most this much less" of={[["0.1", "0.1%"], ["0.5", "0.5%"], ["1", "1%"], ["3", "3%"]]} value={slack()} set={setSlack} /><Field name="Accept at most this much less" unit="%" value={slack()} set={setSlack} numeric /></div></Show>
    <Show when={else_()} fallback={<p class="fine"><button type="button" class="text" onClick={() => setElse(true)}>Send proceeds to another wallet</button></p>}>
      <To session={p.session} of={to} name="Pay the result to" placeholder="@name, or their shielded address" /></Show>
    <Do session={p.session} hand={p.hand}><Go of={go} name={short() ? `Not enough ${gives()}` : mustTell() ? "Allow the keeper to go on" : lone() && !how() ? "Choose when to trade" : p.is === "limit" ? "Leave the offer" : "Swap"} busy="Approve it in the wallet. This device then proves it…" disabled={!!p.stop || !privateOrders(p.chain) || short() || mustTell() || (lone() && !how()) || !!orderError()} /></Do>
  </div></>;
}

export function Discovery(p: { chain: Chain; session: Session }) {
  const history = () => p.chain.state()?.of;
  const mirrors = () => p.chain.network()?.syncMirrors?.length;
  const tx = () => p.chain.transport();
  const info = () => transportSummary(p.chain);
  return <details class="settings">
    <summary>Note discovery, {bad(p.session.view()?.batch) ? "Verification failed" : !p.session.showing() ? "Hidden" :
      history()?.recordsWhole === false ? "Partial history" : mirrors() ? "Split-key FMD + vPIR" : tx()?.mode === "onion" ? "Onion + vPIR buckets" : "Local scan"}</summary>
    <Facts of={[
      ["Shielded pool", "DRGPOOL5"],
      ["Transport", <TransportBadge chain={p.chain} />, info().tone],
      ["Payment records", history() ? String(history()!.records.length) : "Unavailable"],
      ["Discovery", mirrors() ? `${mirrors()} FMD mirrors · 16 active vPIR reads` : tx()?.mode === "onion" ? "vPIR nullifier buckets over onion" : "On this device"],
    ]} />
    <p class="fine">{mirrors() ? "Your wallet distributes split-key FMD subkeys across independent mirrors, verifies active 4-probe vPIR note and nullifier-bucket replies before decrypting, and routes private traffic through dregg-onion." : info().detail} <a href="#/docs/privacy">What stays private</a></p>
  </details>;
}

// Round amounts for the editor, never a claim about the distribution in the pool.
const denominations = [1_000_000n, 10_000_000n, 100_000_000n, 1_000_000_000n];

/** Each shield pays its own fee and has a separate receipt. A later refusal
 * cannot roll back the earlier deposits. Never retry an uncertain payment. */
function Add(p: { session: Session }) {
  const [amount, setAmount] = createSignal(""), [split, setSplit] = createSignal(false);
  const [completed, setCompleted] = createSignal(0);
  const account = () => good(p.session.view()?.account), open = doing(() => p.session.start("new"));
  const most = () => { const a = account(); return a ? BigInt(a.lamports) > FEE ? BigInt(a.lamports) - FEE : 0n : undefined; };
  const plan = createMemo(() => {
    const total = units(amount(), 9);
    if (!total) return [];
    if (!split()) return [total];
    let left = total;
    const notes: bigint[] = [];
    for (const n of [...denominations].reverse()) {
      while (left >= n && notes.length < 8) { notes.push(n); left -= n; }
    }
    return notes;
  });
  const net = () => plan().reduce((a, b) => a + b, 0n);
  const fees = () => BigInt(plan().length) * FEE;
  const short = () => net() + fees() > BigInt(account()?.lamports ?? "0");
  let active = true;
  onCleanup(() => { active = false; });
  const go = doing(async () => {
    const notes = plan(), wallet = p.session.ledger();
    if (!notes.length || short()) throw new Error("Check the amount and fees.");
    setCompleted(0);
    for (const n of notes) {
      if (!active || p.session.ledger() !== wallet) break;
      let recorded = false;
      try {
        await p.session.actEntry(async x => {
          const entry = await x.shield(n);
          if (entry.status !== "done") throw new Error(entry.detail || "Deposit unconfirmed.");
          recorded = true;
          setCompleted(k => k + 1);
          return entry;
        }, true);
      } catch (error) {
        setAmount("");
        const known = completed() ? completed() + " of " + notes.length + " confirmed. " : "";
        const reason = recorded ? "Balance refresh failed." : "Could not confirm the next deposit.";
        throw new Error(known + reason + " Check activity before trying again. " + said(error));
      }
    }
    if (!active || p.session.ledger() !== wallet) return;
    setAmount(""); setSplit(false);
    if (!p.session.showing()) {
      try { await p.session.show(); }
      catch { return some(completed(), "note") + " added. Reopen Notes to check the balance."; }
    }
    return some(completed(), "note") + " added.";
  });
  const busy = () => go.state().is === "busy";
  return <div class="form" onInput={go.clear}>
    <fieldset class="balance-lookup" disabled={busy()}>
      <Sum name="You add" label="Amount" of="SOL" value={amount()} set={v => { setAmount(v); setSplit(false); }} most={most()} has={most() === undefined ? undefined : dial(most()!, 9) + " SOL in your public account"} />
      <button type="button" aria-pressed={split()} disabled={!units(amount(), 9)} onClick={() => { setSplit(!split()); go.clear(); }}>
        {split() ? "Use one exact note" : "Split into standard notes"}
      </button>
    </fieldset>
    <Show when={split()}>
      <p class="fine">Up to eight separate deposits, largest first. Each needs approval. Confirmed deposits stay paid if you stop.</p>
      <p role="status">{plan().map(sol).join(" + ") || "Enter at least 0.001 SOL."}</p>
    </Show>
    <Lines of={[
      split() && ["Left out of this amount", sol((units(amount(), 9) ?? 0n) - net())],
      ["Fee", sol(fees()), "quiet"], ["Total from public account", sol(net() + fees())],
    ]} />
    <WayOut session={p.session} into="notes" />
    <p class="fine">Deposits and exit amounts are public. Round amounts can reduce exact matches. Timing can still link payments.</p>
    <Show when={p.session.me()} fallback={<Go of={open} name="Open a wallet to start" busy="Making your keys…" />}>
      <Show when={account()} fallback={<p class="empty">This comes out of your public account. <a href="#/you">Open it and add SOL</a>.</p>}>
        <Go of={go} name={short() ? "Not enough SOL for this deposit" : split() ? "Add " + some(plan().length, "note") : "Add to your private balance"}
          busy={"Confirmed " + completed() + " of " + plan().length + "…"} disabled={short() || !plan().length} />
      </Show>
    </Show>
  </div>;
}

function Send(p: { chain: Chain; session: Session; hand: Hand }) {
  const [amount, setAmount] = createSignal(""), to = addressed(p.session, "solana");
  const sendAmount = () => units(amount(), 9);
  const sendable = () => { const h = p.hand.held(true); return h === undefined ? undefined : h > FEE ? h - FEE : 0n; };
  const go = doing(async () => {
    const n = sendAmount();
    if (!n) throw new Error("Enter an amount of SOL above zero.");
    const target = await to.solanaAddress();
    const detail = await p.session.act(x => x.exit(target, n)), by = to.receipt();
    if (by) await kept(p.chain, by.name, by, "Sent " + sol(n) + " to Solana");
    setAmount("");
    return detail || "Sent. Once the batch has settled it can be paid out on Solana. Follow it under Move SOL.";
  });
  return <><div class="form" onInput={go.clear}>
    <Sum name="You send" label="Amount" of="SOL" value={amount()} set={setAmount} most={sendable()} has={p.hand.held(true) === undefined ? undefined : dial(p.hand.held(true)!, 9) + " SOL"} />
    <Show when={p.hand.count(true) > 2}>
      <p class="fine" role="status">Your SOL is spread across {p.hand.count(true)} notes; the wallet merges them automatically when a send needs more than two.</p>
    </Show>
    <Lines of={[
      ["Fee", sol(FEE), "quiet"],
      sendAmount() ? ["Total from notes", sol(sendAmount()! + FEE)] : false,
    ]} />
    <Show when={sendable()}>{cap => <>
      <Show when={sendAmount() !== undefined && p.session.view()?.notes.some(n => !n.spent && n.asset === "0" && (BigInt(n.amount) === sendAmount() || BigInt(n.amount) === sendAmount()! + FEE))}>
        <p class="notice" role="status">This matches an entire note. A public deposit for the same amount could identify you.</p>
      </Show>
      <div class="actions"><For each={denominations.filter(n => n <= cap())}>{n =>
        <button type="button" onClick={() => { setAmount(decimal(n, 9)); go.clear(); }}>{sol(n)}</button>}</For></div>
      <p class="fine">Choose a round amount to leave change in the pool. Timing and repeated transfers can still link deposits and exits.</p>
    </>}</Show>
    <To session={p.session} of={to} name="To the Solana address" placeholder="Any address, or @name" />
    <Do session={p.session} hand={p.hand}><Go of={go} name="Send to Solana" busy="Proving on this device…" /></Do></div>
    <p class="fine">Only SOL can leave to Solana here. Private {TOKEN} stays in notes until you swap it to SOL.</p>
    <p class="fine">The amount and recipient are public on Solana. The payment must be collected after settlement. Collecting it yourself under <a href="#/you/crossing">Move SOL</a> also reveals your wallet address on Solana.</p></>;
}

function Receive(p: { session: Session; hand: Hand }) {
  const [address, setAddress] = createSignal<string>();
  const make = doing(async () => { setAddress(await p.session.address()); });
  return <div class="form">
    <p class="fine">Give each payer an address of its own. Nothing in two of your addresses says that they are of one wallet.</p>
    <Do session={p.session} hand={p.hand} needs={false}><Go of={make} name="New address" busy="Making it…" /></Do>
    <Show when={address()}>{a => <><CopyButton text={a()} name="Copy shielded address" /><details><summary>Address for one payer</summary><p class="code">{a()}</p><small>{size(a().length / 2)}</small></details></>}</Show>
  </div>;
}

function PrivatePayment(p: { session: Session; assets: { id: string; amount: bigint }[]; pool: string | null }) {
  const [asset, setAsset] = createSignal(""), [amount, setAmount] = createSignal(""), [address, setAddress] = createSignal("");
  const selected = () => p.assets.find(a => a.id === asset());
  const enough = () => /^[1-9][0-9]{0,19}$/.test(amount()) && BigInt(amount()) <= (selected()?.amount ?? 0n);
  const merge = doing(() => p.session.act(l => l.mergeNotes(asset())));
  const pay = doing(async () => {
    const done = await p.session.act(l => l.payNote(asset(), BigInt(amount()), address()));
    setAddress("");
    setAmount("");
    return done;
  });
  return <div class="form">
    <Show when={p.assets.length} fallback={<p>No spendable private notes yet.</p>}>
      <label class="field">Asset and available balance
        <select value={asset()} onChange={e => setAsset(e.currentTarget.value)}>
          <option value="">Choose an asset</option>
          <For each={p.assets}>{a => <option value={a.id}>{money(a.id, a.amount, p.pool)}</option>}</For>
        </select>
      </label>
      <Field name="Amount" numeric value={amount()} set={setAmount} unit={asset() === "0" ? "lamports" : "base units"} />
      <Field name="Recipient’s shielded address" area value={address()} set={setAddress} />
      <Go of={pay} name="Review payment" disabled={!enough() || !address().trim()} />
      <Show when={selected() && (p.session.view()?.notes.filter(n => !n.spent && n.asset === asset()).length ?? 0) > 2}>
        <Go of={merge} name="Merge notes of this asset" quiet />
      </Show>
    </Show>
  </div>;
}
