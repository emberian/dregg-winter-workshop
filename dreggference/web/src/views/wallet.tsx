// SPDX-License-Identifier: AGPL-3.0-or-later
// Open an account, send or request SOL, and follow the batch that settles each payment.
import { For, type JSX, Match, Show, Switch, createEffect, createResource, createSignal } from "solid-js";
import type { Entry } from "../../wallet-ext/src/ledger";
import { Solana } from "../../wallet-ext/src/node";
import { address32 } from "../../wallet-ext/src/wire";
import { type Chain, asked } from "../chain";
import { type Home, live } from "../explorer";
import { about, ago, base58, count, decimal, lasts, plainly, said, short, sol, some, units } from "../format";
import type { Session } from "../session";
import { Code2D, Copy, CopyButton, Facts, Field, Go, Lines, Outcome, Panel, Rows, Sheet, Sum, Tabs, bad, doing, good } from "../ui";
import { did, took } from "./explorer/batches";
import { RecoveryCode, SignOut, Unsaved } from "./keys";
import { Seen, askFor, linkTo, onDevnet } from "./links";
import { People, To, Waits, Who, YourName, addressed } from "./names";
import { ByPasskey, Locked } from "./passkey";
import { Connected, DevnetFirst, FEE, PickWallet, payable, rentAt, solanaBalance, solanaRent, toPayIn } from "./outside";

type Way = "send" | "add" | "withdraw" | "request" | "name";
const WAYS: readonly (readonly [Way, string])[] = [["send", "Send"], ["add", "Add SOL"], ["withdraw", "Withdraw"], ["request", "Request"], ["name", "Your name"]];

export function Wallet(p: { chain: Chain; session: Session }) {
  const { chain, session } = p, [way, setWay] = createSignal<Way>("send"), [asks, setAsks] = createSignal(false), [step, setStep] = createSignal("");
  const account = () => good(session.view()?.account), none = () => session.view()?.account === null, other = () => account() && !account()!.mine;
  /** The account request can outlive the sheet that launched it. */
  const opens = doing(() => opened(chain, session, setStep));
  createEffect(() => { if (session.me()) setAsks(false); });
  const home = live<Home>(chain, () => "");
  /** Use the median observed settlement time. Do not advertise a default when the index has no measurements. */
  const settles = () => {
    const h = home.value();
    if (!h) return;
    const ms = h.newest.slice(0, 9).map(r => took(r, h.slot_ms)).filter(x => x !== undefined).sort((a, b) => a - b);
    if (!ms.length) return;
    return lasts((ms[(ms.length - 1) >> 1]! + ms[ms.length >> 1]!) / 2);
  };
  const gate: Gate = {
    settles,
    empty: () => account()?.mine === true && spendable(session) === 0n && opens.state().is !== "busy",
    add: () => setWay("add"),
    ready: () => account()?.mine === true,
    busy: () => !chain.network() ? "Connecting…" : opens.state().is === "busy" ? step() : bad(session.view()?.account) ? "Account unavailable"
      : session.opening() || (session.me() && !session.view()) ? "Reading your account…" : undefined,
    name: () => none() ? (chain.network()?.oneTime ? "Open it and get test SOL" : "Open a public account") : session.waits() ? "Open your account" : "Open an account", go: () => { if (session.me()) void opens.start(); else setAsks(true); } };
  const task = () => {
    switch (way()) {
      case "send": return chain.runs().names ? "Send SOL" : "Send SOL with a link";
      case "add": return "Add SOL";
      case "withdraw": return "Withdraw to Solana";
      case "request": return "Request SOL";
      case "name": return "Your name";
    }
  };
  return <div class="stage">
    <div class="stage-head">
      <Switch fallback={<><h1 class="balance-of">Public balance</h1><p class="balance"><span class="skeleton" aria-label="Reading your account" /></p></>}>
        <Match when={session.elsewhere()}><h1>Your account</h1><p class="lead">Your wallet is on another network, so its account here is not shown.</p></Match>
        <Match when={!session.me() && !session.opening()}><h1>{session.waits() ? "Welcome back" : task()}</h1>
          <Show when={session.trouble()}>{e => <p class="banner" role="alert">{e()}</p>}</Show>
          <p class="lead">{session.waits() ? "Use your passkey to reopen your account." : chain.network() ? `Open an account to continue on ${chain.network()!.name}.` : "Connecting to the network…"}</p></Match>
        <Match when={none()}><h1>{chain.restarted() ? "Open your account again" : "Your account is not open yet"}</h1><p class="lead">Open a public account on {chain.network()?.name}. The wallet will request {chain.network()?.oneTime ? "test SOL" : "private test notes"} from the faucet.</p></Match>
        <Match when={other()}><h1>Your account</h1><p class="banner" role="alert">This account is under a key that is not this wallet's, so it cannot pay from here. Do not send SOL to it.</p></Match>
        <Match when={account()}>{a => <><h1 class="balance-of">Public balance</h1><p class="balance">{decimal(BigInt(a().lamports), 9)} <span>SOL</span></p><Locked session={session} /></>}</Match>
        <Match when={session.trouble() ?? bad(session.view()?.account)}>{e => <><h1>Your account</h1><p class="banner" role="alert">{e()}</p><p><button type="button" onClick={() => void session.refresh()}>Try again</button></p></>}</Match>
      </Switch>
      <Show when={account() && session.trouble()}><p class="outcome" data-is="failed" role="alert">Not up to date: {session.trouble()}</p></Show>
      <Outcome of={opens} />
    </div>
    <Show when={!session.elsewhere() && !other()}><section class="card" aria-label="Pay and be paid">
      <Tabs name="What to do" of={WAYS.filter(([v]) => v !== "name" || (chain.runs().names && account()))} value={way()} set={setWay} />
      <Switch>
        <Match when={way() === "send"}><Send chain={chain} session={session} gate={gate} /></Match>
        <Match when={way() === "add"}><Add chain={chain} session={session} gate={gate} /></Match>
        <Match when={way() === "withdraw"}><Withdraw chain={chain} session={session} gate={gate} /></Match>
        <Match when={way() === "request"}><Request chain={chain} session={session} gate={gate} /></Match>
        <Match when={way() === "name"}><YourName chain={chain} session={session} /></Match>
      </Switch>
    </section></Show>
    <div class="stage-side">
      <Unsaved session={session} holds={BigInt(account()?.lamports ?? 0) > 0n} />
      <Waiting chain={chain} session={session} />
      <Show when={session.view()?.activity.length} fallback={<Latest chain={chain} home={home} />}><Activity chain={chain} session={session} /></Show>
      <Show when={session.me() && !session.elsewhere()}><Settings chain={chain} session={session} /></Show>
      <p class="notice">Test SOL has no monetary value. <Show when={chain.status()?.settled_by === "committee"}>The vault accepts committee signatures to settle batches. </Show><Show when={chain.status()?.settled_by === "proof"}>Solana checks a proof of each batch. </Show><a href="#/about">How settlement works</a></p>
    </div>
    <Sheet title={session.waits() ? "Open your account" : "Open an account"} open={asks()} close={() => setAsks(false)}><Begin chain={chain} session={session} then={() => opens.start()} /></Sheet>
  </div>;
}

/** What stands between a visitor and an action: until there is an account, the action's button opens one. What was typed stays. */
type Gate = { settles: () => string | undefined; empty: () => boolean; add: () => void; ready: () => boolean; busy: () => string | undefined; name: () => string; go: () => void };
const Do = (p: { gate: Gate; pays?: boolean; children: JSX.Element }) => <Show when={!p.pays || !p.gate.empty()} fallback={<div class="go"><button type="button" class="primary" onClick={() => p.gate.add()}>Add SOL first</button></div>}><Show when={p.gate.ready()} fallback={<div class="go"><button type="button" class="primary" disabled={p.gate.busy() !== undefined} onClick={() => p.gate.go()}>{p.gate.busy() ?? p.gate.name()}</button></div>}>{p.children}</Show></Show>;

/** The newest batches, for whoever has done nothing yet: what this network does all the time. */
function Latest(p: { chain: Chain; home: ReturnType<typeof live<Home>> }) {
  const { chain, home } = p;
  return <Panel title="Latest batches" side={<a href="#/ledger">Explorer</a>}>
    <Switch fallback={<p class="empty" role="status">Loading batches…</p>}>
      <Match when={home.error()}>{err => <p class="outcome" data-is="failed" role="alert">Couldn’t load batches. {err()} <a href="#/node">Check node</a></p>}</Match>
      <Match when={home.value()}>{h => <Show when={h().newest.length} fallback={<p class="empty">No batches yet.</p>}>
        <ul class="rows latest"><For each={h().newest.slice(0, 5)}>{r => {
          const ms = () => took(r, h().slot_ms);
          return <li>
            <a href={"#/ledger/" + r.seq}>#{count(r.seq)}</a>
            <div>{did(r, chain.network()?.oneTime !== false)}</div>
            <small>{ms() !== undefined ? "Settled in " + lasts(ms()!) : r.settled || chain.settles(r.seq).done ? "Settled" : "Pending"}</small>
          </li>;
        }}</For></ul>
      </Show>}</Match>
    </Switch>
  </Panel>;
}

/** Open the account, if there is none, and have the faucet pay it. */
async function opened(chain: Chain, session: Session, tell: (what: string) => void): Promise<void> {
  if (session.view()?.account !== null) { if (good(session.view()?.account)) chain.arrived(); return; }
  tell("Opening your account…");
  await session.act(x => x.open());
  chain.arrived();
  tell(chain.network()?.oneTime ? "Getting test SOL…" : "Getting test notes…");
  await session.act(x => x.faucet());
}

function Begin(p: { chain: Chain; session: Session; then: () => Promise<void> }) {
  const { session } = p, [code, setCode] = createSignal(""), [restoring, setRestoring] = createSignal(false);
  // The account is opened by the page under this sheet, which goes as soon as there is a key.
  const run = (from: Parameters<Session["start"]>[0]) => async () => { await session.start(from); void p.then(); };
  const fresh = doing(run("new")), again = doing(async () => run({ code: code() })()), has = () => session.solana.found().length > 0;
  const byPasskey = async (from: "passkey" | "my passkey") => { await session.start(from); void p.then(); };
  // First is what works for this visitor at once: the passkey that opened their account here, the Solana wallet in this browser, the passkeys of this device, or a key in this browser.
  const passkeys = () => session.passkeys() !== "no", first = () => session.waits() ? "passkey" : has() ? "solana" : session.passkeys() === "yes" ? "passkey" : "here";
  const bySolana = () => <div class="option"><PickWallet session={session} quiet={first() !== "solana"} name={w => "Continue with " + w} then={async () => { await session.start("solana"); void p.then(); }} />
    <Show when={has()}><p class="fine">You sign a message once. The account is then there wherever you use that wallet.</p></Show></div>;
  const here = () => <div class="option"><Go of={fresh} name="Open an account here" busy="Making your keys…" quiet={first() !== "here"} />
    <p class="fine">This browser stores your key. Save your recovery code to use the wallet elsewhere.</p></div>;
  const key = () => <Show when={passkeys()}><div class="option"><ByPasskey session={session} name={session.waits() ? "Open my account" : "Open an account with a passkey"} busy="Waiting for your passkey…" quiet={first() !== "passkey"} then={byPasskey} />
    <p class="fine">{session.waits() ? "This browser remembers which passkey opens your account, and none of its keys." : "A passkey has no recovery code. Losing it means losing access to the account."}</p></div></Show>;
  return <>
    <p class="fine">A new account on {p.chain.network()?.name} requests {p.chain.network()?.oneTime ? "test SOL" : "private test notes"} from the faucet. Availability depends on its limits.</p>
    <Show when={session.trouble()}><p class="banner" role="alert">{session.trouble()}</p></Show>
    <Show when={!session.hasExtension()} fallback={<><p class="fine">The Solana² Cipherclerk is installed in this browser. It shows you each request before it signs.</p><Go of={fresh} name="Connect the extension" busy="Waiting for the extension…" /></>}>
      <Switch fallback={<>{here()}{key()}{bySolana()}</>}><Match when={first() === "passkey"}>{key()}{here()}{bySolana()}</Match><Match when={first() === "solana"}>{bySolana()}{key()}{here()}</Match></Switch>
      <div class="option"><Show when={restoring()} fallback={<button type="button" class="text" onClick={() => setRestoring(true)}>I have a recovery code</button>}>
        <form class="form" onInput={again.clear} onSubmit={e => { e.preventDefault(); void again.start(); }}><Field name="Recovery code" value={code()} set={setCode} area /><Go of={again} name="Open it" busy="Making your keys…" quiet /></form></Show></div>
    </Show>
  </>;
}

/** An amount that the account has with its fee. */
function amountOf(session: Session, text: string): bigint {
  const n = units(text, 9), has = BigInt(good(session.view()?.account)?.lamports ?? 0);
  if (!n) throw new Error("Enter an amount of SOL above zero.");
  if (n + FEE > has) throw new Error(has > FEE ? `You can send up to ${sol(has - FEE)}. The fee is ${sol(FEE)}.` : "Your balance is too small. Add SOL first.");
  return n;
}
const Amount = (p: { name: string; value: string; set: (v: string) => void; most?: bigint | undefined }) =>
  <Sum name={p.name} label="Amount" of="SOL" value={p.value} set={p.set} most={p.most} has={p.most !== undefined && p.most > 0n ? `Up to ${sol(p.most)}` : undefined} />;
const spendable = (session: Session) => { const n = BigInt(good(session.view()?.account)?.lamports ?? 0) - FEE; return n > 0n ? n : 0n; };

function Send(p: { chain: Chain; session: Session; gate: Gate }) {
  const [amount, setAmount] = createSignal(""), [made, setMade] = createSignal<string>();
  const [to, setTo] = createSignal(""), [found, setFound] = createSignal<Awaited<ReturnType<Session["find"]>>>();
  const write = (v: string) => { setTo(v); setFound(undefined); find.clear(); };
  const look = async () => {
    const query = to(), f = await p.session.find(query);
    if (to() !== query) return;
    if (!f) throw new Error(f === null ? `Nobody has the name ${to().trim()}.` : "Nobody has taken a name on this network yet.");
    setFound(f);
  };
  const find = doing(look);
  const pay = doing(async () => {
    const who = found(), n = amountOf(p.session, amount());
    if (!who) return;
    await p.session.act(x => x.pay(who, n));
    setAmount(""); write("");
    return `Sent. It waits for @${who.name} to take it.`;
  });
  const go = doing(async () => {
    const n = amountOf(p.session, amount()), before = new Set(p.session.view()?.links.map(l => l.id));
    await p.session.act(x => x.give(n));
    setMade(p.session.view()?.links.find(l => !before.has(l.id))?.seed);
    setAmount("");
  });
  const step = () => !to().trim() ? go : found() ? pay : find;
  const names = () => p.chain.runs().names;
  return <Show when={made()} fallback={<><form class="form" onInput={() => { go.clear(); pay.clear(); }} onSubmit={e => { e.preventDefault(); if (p.gate.ready()) void step().start(); else if (!p.gate.busy()) p.gate.go(); }}>
      <Amount name="You send" value={amount()} set={setAmount} most={spendable(p.session)} />
      <Show when={names()}><Field name="To" value={to()} set={write} placeholder="@name" help="Leave blank to create a payment link." /></Show>
      <Show when={found()}>{f => <Who session={p.session} of={f()} changed={() => void find.start()} />}</Show>
      <Show when={!to().trim()}><p class="fine">Anyone with the link can claim the SOL. Share it privately. You can reclaim the payment until someone takes it.</p></Show>
      <Show when={found() && !found()?.payment}><p class="outcome" role="alert" data-is="failed">This name has no payment address.</p></Show>
      <Show when={p.chain.network()?.oneTime === false && p.gate.ready()}>
        <p class="fine">Link payments use a separate wallet account. Funding it from your public balance costs an additional {sol(FEE)}.</p>
      </Show>
      <Lines of={[["Payment fee", sol(FEE)], p.gate.settles() !== undefined && ["Median settlement", p.gate.settles()]]} />
      <Do gate={p.gate} pays><Switch>
        <Match when={!to().trim()}><Go of={go} name="Make the link" busy="Creating link…" /></Match>
        <Match when={!found()}><Go of={find} name="Look it up" busy="Checking it against the ledger…" /></Match>
        <Match when={found()?.payment && !found()?.warning}><Go of={pay} name={`Send to @${found()!.name}`} busy="Sending…" /></Match>
      </Switch></Do></form>
      <Show when={pay.state().is === "done" && !to()}><p class="outcome" data-is="done" role="status">{(pay.state() as { text: string }).text}</p></Show>
      <Show when={names() && p.gate.ready()}><People session={p.session} pick={n => { write("@" + n); void find.start(); }} /></Show></>}>
      {seed => <div class="form shares"><h2>Your link is ready</h2><Share chain={p.chain} seed={seed()} /><p class="fine">Send this link privately. Anyone who has it can claim the payment.</p><p class="fine"><button type="button" class="text" onClick={() => setMade(undefined)}>Make another</button></p></div>}</Show>;
}
function Share(p: { chain: Chain; seed: string }) {
  const link = () => linkTo(p.chain, p.seed);
  return <><Code2D text={link()} what="The link as a QR code" /><div class="actions"><CopyButton text={link()} name="Copy the link" primary />
    <Show when={typeof navigator.share === "function"}><button type="button" onClick={() => void navigator.share({ url: link() }).catch(() => {})}>Share…</button></Show></div></>;
}

interface Offer { lamports: string; left_today: number }
function Add(p: { chain: Chain; session: Session; gate: Gate }) {
  return <Show when={p.gate.ready()} fallback={<div class="form"><p class="fine">Deposit test SOL from a wallet on {onDevnet(p.chain) ? "Solana Devnet" : "the Solana network used by " + p.chain.network()?.name}.</p><Do gate={p.gate}><></></Do></div>}><AddTo chain={p.chain} session={p.session} /></Show>;
}
function AddTo(p: { chain: Chain; session: Session }) {
  const { session, chain } = p, { solana } = session, [amount, setAmount] = createSignal(""), [here, setHere] = createSignal("");
  const { balance, now, refetch } = solanaBalance(chain, session), own = () => {
    const value = good(session.view()?.solana)?.balance;
    return value === undefined ? undefined : BigInt(value);
  };
  const [offer, { refetch: askAgain }] = createResource(() => chain.network()?.oneTime && chain.url(), () => asked<Offer>(chain.node(), "/faucet").catch(e => ({ error: said(e) })));
  const had = () => session.view()?.activity.some(e => e.title.startsWith("Test SOL") && e.status === "done");
  const rent = solanaRent(chain), most = (n: bigint | undefined) => { const r = rent(); return n === undefined || !r ? undefined : payable(n, r); };
  const need = async (text: string, has: Promise<bigint>) => toPayIn(units(text, 9), await has, await rentAt(chain.network()!));
  const from = doing(async () => {
    const n = await need(amount(), now()), detail = await session.act(x => x.deposit(n, solana.outside()));
    setAmount(""); void refetch();
    return detail || "Deposit received.";
  });
  const move = doing(async () => {
    const n = await need(here(), new Solana(chain.network()!.rpc, chain.network()!.sequencer).balance(session.me()!.address));
    const detail = await session.act(x => x.deposit(n));
    setHere("");
    return detail || "Deposit received.";
  });
  const free = doing(async () => (await session.act(x => x.faucet())) || "Test SOL received.");
  return <>
    <Show when={!chain.network()?.oneTime}>
      <p class="fine">This network’s faucet issues private notes. They don’t increase your public balance. <Show when={chain.runs().markets}><a href="#/markets">Get public test funds in Markets</a>.</Show></p>
    </Show>
    <Show when={solana.outside()} fallback={<div class="form"><p class="fine">Pay in from a Solana wallet in this browser.</p><PickWallet session={session} quiet name={w => "Connect " + w} /></div>}>
      <form class="form" onInput={from.clear} onSubmit={e => { e.preventDefault(); void from.start(); }}>
        <Amount name="You add" value={amount()} set={setAmount} most={most(balance())} /><Connected session={session} />
        <Show when={balance() === 0n}><p class="fine">This wallet has no SOL on this network. <Show when={onDevnet(chain)}><a href="https://faucet.solana.com" target="_blank" rel="noopener">Get Devnet SOL</a>.</Show></p></Show>
        <Lines of={[["Fee on Solana", sol(FEE)], rent() && ["Lent until it settles", sol(rent()!.record)]]} />
        <DevnetFirst session={session} chain={chain} /><Go of={from} name="Add it" busy="Waiting for your wallet and Solana…" /></form></Show>
    <Show when={chain.network()?.oneTime && !had()}><h3>Test SOL from the faucet</h3>
      <Switch fallback={<p class="empty">Asking the faucet…</p>}>
        <Match when={bad(offer())}>{e => <p class="empty">Couldn’t reach the faucet. {e()} <button type="button" class="text" onClick={() => void askAgain()}>Try again</button></p>}</Match>
        <Match when={good(offer())?.left_today === 0}><p class="empty">The faucet has reached its daily limit. Try tomorrow or deposit from Solana.</p></Match>
        <Match when={good(offer()) && !/^\d+$/.test(good(offer())!.lamports)}><p class="empty">No faucet amount available.</p></Match>
        <Match when={good(offer())}>{o => <Go of={free} name={`Get ${sol(o().lamports)}`} busy="Waiting for Solana…" quiet />}</Match>
      </Switch></Show>
    <h3>This wallet on Solana</h3>
    <p class="fine"><Copy text={session.me()!.address} what="this wallet's Solana address" head={8} tail={8} /> on {onDevnet(chain) ? "Devnet" : chain.network()?.name}</p>
    <Show when={own() !== undefined} fallback={<p class="empty">{bad(session.view()?.solana) ?? "Reading balance…"}</p>}>
      <p class="fine">Balance {sol(own()!)}. You can also send test SOL to this address before depositing.</p>
    </Show>
    <Show when={(most(own()) ?? 0n) > 0n}><form class="form" onInput={move.clear} onSubmit={e => { e.preventDefault(); void move.start(); }}><Amount name="You move in" value={here()} set={setHere} most={most(own())} /><Go of={move} name="Move it in" busy="Waiting for Solana…" quiet /></form></Show>
  </>;
}

function Withdraw(p: { chain: Chain; session: Session; gate: Gate }) {
  const { session, chain } = p, rent = solanaRent(chain), [amount, setAmount] = createSignal(""), [typed, setTyped] = createSignal(false);
  const who = addressed(session, "solana"), own = () => session.solana.outside()?.address ?? "";
  const to = () => who.named() ? (who.at() ? base58(who.at()!) : "") : typed() ? who.text() : own();
  const go = doing(async () => {
    const n = amountOf(session, amount());
    if (!to().trim()) throw new Error(who.named() ? "Look the name up first." : "Enter the Solana address to pay.");
    const least = rent()?.least;
    if (least !== undefined && n < least) throw new Error(`Withdraw ${sol(least)} or more. Solana does not open an address with less.`);
    if (address32(to()) === await session.accountKey()) throw new Error("That is your Solana² account. Enter the recipient’s Solana address.");
    await session.act(x => x.withdraw(n, to()));
    setAmount("");
    return "Withdrawal submitted. Follow it under In progress.";
  });
  return <form class="form" onInput={go.clear} onSubmit={e => { e.preventDefault(); if (p.gate.ready()) void go.start(); else if (!p.gate.busy()) p.gate.go(); }}>
      <Amount name="You withdraw" value={amount()} set={setAmount} most={spendable(session)} />
      <To session={session} of={{ ...who, text: () => typed() ? who.text() : own(), write: v => { setTyped(true); who.write(v); } }} name="Solana address" placeholder={(onDevnet(chain) ? "Devnet address" : "Solana address") + (chain.runs().names ? " or @name" : "")} />
      <Show when={session.me() && !session.solana.outside() && session.solana.found().length}><PickWallet session={session} quiet name={w => `Use my ${w} address`} /></Show>
      <Lines of={[["Withdrawal fee", sol(FEE)], p.gate.settles() !== undefined && ["Median settlement", p.gate.settles()]]} />
      <p class="fine">The recipient can claim the SOL once the batch settles. Solana shows the address and amount.</p>
      <Do gate={p.gate} pays><Go of={go} name="Withdraw" busy="Sending…" /></Do>
    </form>;
}

/** Until the account's address may be given out. */
const NotYet = (p: { session: Session }) => <>Solana is still settling the batch that has your new account, {about(p.session.addressReady().seconds)} left. Ask for SOL after that.</>;

function Request(p: { chain: Chain; session: Session; gate: Gate }) {
  const [amount, setAmount] = createSignal(""), [key] = createResource(() => p.session.me()?.address, () => p.session.accountKey());
  const link = () => { const n = units(amount(), 9); return key() && (amount() === "" || n) ? askFor(p.chain, key()!, n ? decimal(n, 9).replaceAll(",", "") : undefined) : undefined; };
  return <div class="form">
    <Sum name="You ask for" label="Amount, if you want to set one" of="SOL" value={amount()} set={setAmount} has="Empty for any amount" />
    <p class="fine">Share a link or QR code. The payer needs a Solana wallet on {onDevnet(p.chain) ? "Devnet" : "the network used by " + p.chain.network()?.name}.</p>
    <Do gate={p.gate}><Show when={p.session.addressReady().done} fallback={<p class="empty" role="status"><NotYet session={p.session} /></p>}>
      <Show when={link()} fallback={<p class="outcome" data-is="failed">{key() ? "Enter an amount of SOL, or none." : ""}</p>}>{l => <div class="shares"><Code2D text={l()} what="The request as a QR code" /><div class="actions"><CopyButton text={l()} name="Copy the link" primary /></div></div>}</Show></Show></Do>
  </div>;
}

/** What has not arrived yet: SOL on its way to Solana, and links that nobody has opened. */
function Waiting(p: { chain: Chain; session: Session }) {
  const exits = () => p.session.view()?.exits.filter(x => !x.claimed) ?? [], links = () => p.session.view()?.links.filter(l => !l.taken) ?? [], letters = () => p.session.view()?.letters ?? [];
  return <Show when={exits().length + links().length + letters().length}><Panel title="In progress"><ul class="rows">
    <Rows each={letters()} by={l => l.number}>{l => <Waits session={p.session} of={l} />}</Rows>
    <Rows each={exits()} by={x => x.id}>{x => {
      const at = () => p.chain.settles(Number(x.seq)), claim = doing(async () => { await p.session.act(l => l.claim(x.id, p.session.solana.outside())); });
      return <li><strong>{sol(x.lamports)}</strong><div><span>To {short(base58(x.to), 4, 4)} on Solana</span>
        <Show when={x.settled || at().done} fallback={<small>Waiting for Solana to settle <a href={"#/ledger/" + x.seq}>batch {x.seq}</a>, {about(at().seconds)} left</small>}>
          <small>Batch settled. Awaiting payout.</small></Show></div>
        <Show when={x.settled && p.session.overdue(x.id)}><Go of={claim} name="Pay it out" busy="Waiting for Solana…" quiet /></Show></li>;
    }}</Rows>
    <Rows each={links()} by={x => x.id}>{x => {
      const back = doing(async () => { await p.session.act(l => l.take(x.seed)); }), tell = doing(async () => { await p.session.act(l => l.tell(x.id)); });
      return <li><strong>{sol(x.lamports)}</strong><div><Show when={x.name} fallback={<><span>Unclaimed link</span><small>Anyone with the link can claim it</small></>}>{n => <><span>{x.untold ? "Paid" : "Sent"} to @{n()}</span><small>{x.untold ? "They were not told, so they cannot take it yet" : "Not taken yet"}</small></>}</Show></div>
        <div class="actions"><Show when={!x.name}><CopyButton text={linkTo(p.chain, x.seed)} name="Copy the link" /></Show><Show when={x.untold}><Go of={tell} name="Tell them" busy="Telling them, a few seconds…" /></Show><Go of={back} name="Take it back" busy="Taking it back…" quiet /></div></li>;
    }}</Rows>
  </ul></Panel></Show>;
}

function Activity(p: { chain: Chain; session: Session }) {
  const [all, setAll] = createSignal(false), list = () => p.session.view()?.activity ?? [];
  const state = (e: Entry) => {
    if (e.status !== "done") return e.status === "working" ? "In progress" : "Did not go through";
    if (e.exit?.claimed) return "Arrived on Solana";
    if (e.seq === undefined || e.title.startsWith("Paid out")) return "Done";
    const at = p.chain.settles(Number(e.seq));
    return at.done ? "Settled on Solana" : `Done here. Solana settles it in ${about(at.seconds)}`;
  };
  return <Show when={list().length}><Panel title="Activity"><ul class="rows activity">
    <For each={all() ? list() : list().slice(0, 8)}>{e => <li data-is={e.status}><div><span>{e.title}</span>
      <small>{state(e)}, <Show when={e.seq !== undefined}><a href={"#/ledger/" + e.seq}>batch {e.seq}</a>, </Show>{ago(e.at)}<Show when={e.signature}>{s => <>, <Seen chain={p.chain} of={s()} is="tx">Solana transaction</Seen></>}</Show></small>
      <Show when={e.detail}><small>{plainly(e.detail, null)}</small></Show></div>
      <Show when={e.moved}>{n => <strong>{n().startsWith("-") ? "" : "+"}{sol(n())}</strong>}</Show></li>}</For>
  </ul><Show when={list().length > 8 && !all()}><p class="fine"><button type="button" class="text" onClick={() => setAll(true)}>Show all {some(list().length, "entry", "entries")}</button></p></Show></Panel></Show>;
}

function Settings(p: { chain: Chain; session: Session }) {
  const { session } = p, [key] = createResource(() => session.me()?.address, () => session.accountKey().catch(() => undefined));
  const [passkey] = createResource(() => session.me()?.address, () => session.ofPasskey());
  return <details class="settings"><summary>Wallet settings</summary>
    <Facts of={[["Solana² account", !key() ? "–" : session.addressReady().done ? <Copy text={base58(key()!)} what="your account's address" head={12} tail={8} /> : <NotYet session={session} />], ["Solana address", <Copy text={session.me()!.address} what="this wallet's Solana address" head={12} tail={8} />]]} />
    <p class="fine">Use Request to receive SOL in your Solana² account. An ordinary transfer on Solana to that account can lose your funds.</p>
    <Show when={!session.hasExtension() && passkey() !== undefined} fallback={<Show when={session.hasExtension()}><p class="fine">Cipherclerk manages your keys and recovery code.</p></Show>}>
      <Show when={!passkey()} fallback={<><h3>Passkey</h3><p class="fine">Use the same passkey to reopen this wallet. There is no recovery code. Keep the passkey as long as you hold a balance.</p></>}>
        <RecoveryCode session={session} /></Show>
    </Show>
    <p class="fine"><a href="#/keys">Keys and account recovery</a></p>
    <SignOut chain={p.chain} session={session} />
  </details>;
}
