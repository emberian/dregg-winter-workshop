// SPDX-License-Identifier: AGPL-3.0-or-later
// An account on a network whose batches Solana checks by a proof: how one is opened, what it holds, and SOL into it, on to somebody else, and out to
// Solana. What was done is followed until Solana has settled it.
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

export function Wallet(p: { chain: Chain; session: Session; embedded?: boolean }) {
  const { chain, session } = p, [way, setWay] = createSignal<Way>("send"), [asks, setAsks] = createSignal(false), [step, setStep] = createSignal("");
  const account = () => good(session.view()?.account), none = () => session.view()?.account === null, other = () => account() && !account()!.mine;
  /** From the keys to an account with test SOL in it. It goes on when the sheet that began it has closed. */
  const opens = doing(() => opened(chain, session, setStep));
  createEffect(() => { if (session.me()) setAsks(false); });
  // Somebody who comes back to a key without an account is one press from it. Whoever has just made the key has pressed already.
  const home = live<Home>(chain, () => "");
  /** How long Solana took to settle the newest batches, the middle one of them. Before the index has any, what this page has seen. */
  const settles = () => { const all = (home.value()?.newest ?? []).slice(0, 9).map(r => took(r, home.value()!.slot_ms)).filter(x => x !== undefined).sort((a, b) => a - b);
    const behind = Number(chain.state()?.batches ?? 0) - (chain.status()?.vault?.seq ?? 0); return all.length && behind < 2 ? about(all[all.length >> 1]! / 1000) : about(chain.settles(Number(chain.state()?.batches ?? 0)).seconds); };
  const gate: Gate = { settles, empty: () => account()?.mine === true && spendable(session) === 0n && opens.state().is !== "busy", add: () => setWay("add"),  ready: () => account()?.mine === true, busy: () => opens.state().is === "busy" ? step() : session.opening() || (session.me() && !session.view()) ? "Reading your account…" : undefined,
    name: () => none() ? "Open it and get test SOL" : session.waits() ? "Open your account" : "Open an account", go: () => { if (session.me()) void opens.start(); else setAsks(true); } };
  const Title = (t: { class?: string; children: JSX.Element }) =>
    <Show when={p.embedded} fallback={<h1 class={t.class}>{t.children}</h1>}><h2 class={t.class}>{t.children}</h2></Show>;
  return <div class="stage">
    <div class="stage-head">
      <Switch fallback={<><Title class="balance-of">Balance</Title><p class="balance"><span class="skeleton" aria-label="Reading your account" /></p></>}>
        <Match when={session.elsewhere()}><Title>Your account</Title><p class="lead">Your wallet is on another network, so its account here is not shown.</p></Match>
        <Match when={!session.me() && !session.opening()}><Title>{session.waits() ? "Welcome back" : "Send SOL with a link"}</Title>
          <Show when={session.trouble()}>{e => <p class="banner" role="alert">{e()}</p>}</Show>
          <p class="lead">Whoever opens the link has the SOL in seconds. Payments run on Solana², and Solana checks a proof of every batch.</p></Match>
        <Match when={none()}><Title>{chain.restarted() ? "Open your account again" : "Your account is not open yet"}</Title><p class="lead">Opening it is free. The faucet then sends you test SOL, which takes about ten seconds.</p></Match>
        <Match when={other()}><Title>Your account</Title><p class="banner" role="alert">This account is under a key that is not this wallet's, so it cannot pay from here. Do not send SOL to it.</p></Match>
        <Match when={account()}>{a => <><Title class="balance-of">Balance</Title><p class="balance">{decimal(BigInt(a().lamports), 9)} <span>SOL</span></p><Locked session={session} /></>}</Match>
        <Match when={session.trouble() ?? bad(session.view()?.account)}>{e => <><Title>Your account</Title><p class="banner" role="alert">{e()}</p><p><button type="button" onClick={() => void session.refresh()}>Try again</button></p></>}</Match>
      </Switch>
      <Restarted chain={chain} />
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
      <p class="notice">{onDevnet(chain) ? "This is a test network on Solana Devnet" : "This is a test network"}, and SOL here has no value. {chain.producers() ? `${chain.producers()!.list.length} producers with a stake on Solana make its batches.` : "One operator runs it."} <a href="#/about">How it works, and what you trust</a></p>
    </div>
    <Sheet title={session.waits() ? "Open your account" : "Open an account"} open={asks()} close={() => setAsks(false)}><Begin chain={chain} session={session} then={() => opens.start()} /></Sheet>
  </div>;
}

/** What stands between a visitor and an action: until there is an account, the action's button opens one. What was typed stays. */
type Gate = { settles: () => string; empty: () => boolean; add: () => void; ready: () => boolean; busy: () => string | undefined; name: () => string; go: () => void };
const Do = (p: { gate: Gate; pays?: boolean; children: JSX.Element }) => <Show when={!p.pays || !p.gate.empty()} fallback={<div class="go"><button type="button" class="primary" onClick={() => p.gate.add()}>Add SOL first</button></div>}><Show when={p.gate.ready()} fallback={<div class="go"><button type="button" class="primary" disabled={p.gate.busy() !== undefined} onClick={() => p.gate.go()}>{p.gate.busy() ?? p.gate.name()}</button></div>}>{p.children}</Show></Show>;

/** The newest batches, for whoever has done nothing yet: what this network does all the time. */
function Latest(p: { chain: Chain; home: ReturnType<typeof live<Home>> }) {
  const { chain, home } = p;
  return <Show when={!home.error()}><Panel title="Latest batches" side={<a href="#/ledger">Explorer</a>}>
    <Show when={home.value()} fallback={<p class="empty"><span class="skeleton wide" /></p>}>{h => <ul class="rows latest"><For each={h().newest.slice(0, 5)}>{r => <li>
      <a href={"#/ledger/" + r.seq}>{count(r.seq)}</a><div><span>{did(r, chain.network()?.oneTime !== false)}</span></div>
      <small>{!chain.settles(r.seq).done ? "Solana is checking it" : r.settled && took(r, h().slot_ms) !== undefined ? "settled in " + lasts(took(r, h().slot_ms)!) : "settled"}</small></li>}</For></ul>}</Show>
  </Panel></Show>;
}

/** To whoever had an account on the network that was here before. */
const Restarted = (p: { chain: Chain }) => <Show when={p.chain.restarted()}><p class="banner news" role="status">This test network was restarted with a new vault since you were here. The balances of the old one did not carry over, so everybody opens a new account and starts again with test SOL. Your wallet and its recovery code or passkey are the same, and it makes new signing keys for each network. Old payment links are empty.</p></Show>;

/** Open the account, if there is none, and have the faucet pay it. */
async function opened(chain: Chain, session: Session, tell: (what: string) => void): Promise<void> {
  if (session.view()?.account !== null) { if (good(session.view()?.account)) chain.arrived(); return; }
  tell("Opening your account…");
  await session.act(x => x.open());
  chain.arrived();
  tell("Getting test SOL…");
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
    <p class="fine">Its key stays in this browser. A recovery code, which you save, opens it elsewhere.</p></div>;
  const key = () => <Show when={passkeys()}><div class="option"><ByPasskey session={session} name={session.waits() ? "Open my account" : "Open an account with a passkey"} busy="Waiting for your passkey…" quiet={first() !== "passkey"} then={byPasskey} />
    <p class="fine">{session.waits() ? "This browser remembers which passkey opens your account, and none of its keys." : "Your face, fingerprint or security key opens it on every device that has the passkey, and no browser keeps a key. If you lose the passkey, the account is lost too."}</p></div></Show>;
  return <>
    <p class="fine">It is free, and the faucet pays 0.02 test SOL into a new one: three accounts a day from one internet connection.</p>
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
  const write = (v: string) => { setTo(v); setFound(undefined); };
  const look = async () => {
    const f = await p.session.find(to());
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
      <Show when={!to().trim() || (found()?.payment && !found()?.warning)}><Amount name="You send" value={amount()} set={setAmount} most={spendable(p.session)} /></Show>
      <Show when={names()}><Field name="To" value={to()} set={write} placeholder="@name, or empty to make a link" help="Looking a name up does not tell the network which one" /></Show>
      <Show when={found()}>{f => <Who session={p.session} of={f()} changed={() => void find.start()} />}</Show>
      <Show when={!to().trim()}><Lines of={[["Goes to", "whoever opens the link first"], ["Ready in", "seconds, or minutes if it is busy"], ["Settled on Solana", p.gate.settles() + " later"], ["Fee", sol(FEE)]]} /></Show>
      <Do gate={p.gate} pays><Switch>
        <Match when={!to().trim()}><Go of={go} name="Make the link" busy="Making it, a few seconds…" /></Match>
        <Match when={!found()}><Go of={find} name="Look it up" busy="Checking it against the ledger…" /></Match>
        <Match when={found()?.payment && !found()?.warning}><Go of={pay} name={`Send to @${found()!.name}`} busy="Sending it, a few seconds…" /></Match>
      </Switch></Do></form>
      <p class="fine">Nobody needs an account to open it, and you can take it back until somebody does.</p>
      <Show when={pay.state().is === "done" && !to()}><p class="outcome" data-is="done" role="status">{(pay.state() as { text: string }).text}</p></Show>
      <Show when={names() && p.gate.ready()}><People session={p.session} pick={n => { write("@" + n); void find.start(); }} /></Show></>}>
      {seed => <div class="form shares"><h2>Your link is ready</h2><Share chain={p.chain} seed={seed()} /><p class="fine">The link is the money. Send it privately, to one person. It stays in the list on this page.</p><p class="fine"><button type="button" class="text" onClick={() => setMade(undefined)}>Make another</button></p></div>}</Show>;
}
function Share(p: { chain: Chain; seed: string }) {
  const link = () => linkTo(p.chain, p.seed);
  return <><Code2D text={link()} what="The link as a QR code" /><div class="actions"><CopyButton text={link()} name="Copy the link" primary />
    <Show when={typeof navigator.share === "function"}><button type="button" onClick={() => void navigator.share({ url: link() }).catch(() => {})}>Share…</button></Show></div></>;
}

interface Offer { lamports: string; above: string; left_today: number }
function Add(p: { chain: Chain; session: Session; gate: Gate }) {
  return <Show when={p.gate.ready()} fallback={<div class="form"><p class="fine">Pay in from Phantom, Solflare or any Solana wallet on Devnet. The SOL goes to an account of yours here, so open that first.</p><Do gate={p.gate}><></></Do></div>}><AddTo chain={p.chain} session={p.session} /></Show>;
}
function AddTo(p: { chain: Chain; session: Session }) {
  const { session, chain } = p, { solana } = session, [amount, setAmount] = createSignal(""), [here, setHere] = createSignal("");
  const { balance, now, refetch } = solanaBalance(chain, session), own = () => BigInt(good(session.view()?.solana)?.balance ?? 0);
  const [offer, { refetch: askAgain }] = createResource(() => chain.url(), () => asked<Offer>(chain.node(), "/faucet").catch(e => ({ error: said(e) })));
  const had = () => session.view()?.activity.some(e => e.title.startsWith("Test SOL") && e.status === "done");
  const rent = solanaRent(chain), most = (n: bigint | undefined) => { const r = rent(); return n === undefined || !r ? undefined : payable(n, r); };
  const need = async (text: string, has: Promise<bigint>) => toPayIn(units(text, 9), await has, await rentAt(chain.network()!));
  const from = doing(async () => { const n = await need(amount(), now()); await session.act(x => x.deposit(n, solana.outside())); setAmount(""); void refetch(); return "Added."; });
  const move = doing(async () => { const n = await need(here(), new Solana(chain.network()!.rpc, chain.network()!.sequencer).balance(session.me()!.address)); await session.act(x => x.deposit(n)); setHere(""); return "Added."; });
  const free = doing(async () => { await session.act(x => x.faucet()); return "Added."; });
  return <>
    <Show when={solana.outside()} fallback={<div class="form"><p class="fine">Pay in from a Solana wallet in this browser.</p><PickWallet session={session} quiet name={w => "Connect " + w} /></div>}>
      <form class="form" onInput={from.clear} onSubmit={e => { e.preventDefault(); void from.start(); }}>
        <Amount name="You add" value={amount()} set={setAmount} most={most(balance())} /><Connected session={session} />
        <Show when={balance() === 0n}><p class="fine">It has no SOL on Devnet. <a href="https://faucet.solana.com" target="_blank" rel="noopener">Solana's faucet</a> gives some.</p></Show>
        <Lines of={[["Fee on Solana", sol(FEE)], rent() && ["Lent until it settles", sol(rent()!.record)]]} />
        <DevnetFirst session={session} chain={chain} /><Go of={from} name="Add it" busy="Waiting for your wallet and Solana…" /></form></Show>
    <Show when={!had()}><h3>Free test SOL</h3>
      <Switch fallback={<p class="empty">Asking the faucet…</p>}>
        <Match when={bad(offer())}>{e => <p class="empty">The faucet does not answer: {e()} <button type="button" class="text" onClick={() => void askAgain()}>Try again</button></p>}</Match>
        <Match when={good(offer())?.left_today === 0}><p class="empty">The faucet has given out all it may today. Come back tomorrow, or add SOL from a Solana wallet.</p></Match>
        <Match when={good(offer())}>{o => <Go of={free} name={`Get ${sol(o().lamports)}`} busy="Waiting for Solana…" quiet />}</Match>
      </Switch></Show>
    <h3>From anywhere else</h3>
    <p class="fine">Send Devnet SOL to <Copy text={session.me()!.address} what="this wallet's Devnet address" head={8} tail={8} />, then move it in here. The address holds {sol(own())} now.</p>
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
    if (address32(to()) === await session.accountKey()) throw new Error("That is your account here and not an address on Solana, where nobody could spend the SOL.");
    await session.act(x => x.withdraw(n, to()));
    setAmount("");
    return "On its way. It usually arrives within half a minute, and you can close this page.";
  });
  return <form class="form" onInput={go.clear} onSubmit={e => { e.preventDefault(); if (p.gate.ready()) void go.start(); else if (!p.gate.busy()) p.gate.go(); }}>
      <Amount name="You withdraw" value={amount()} set={setAmount} most={spendable(session)} />
      <To session={session} of={{ ...who, text: () => typed() ? who.text() : own(), write: v => { setTyped(true); who.write(v); } }} name="Solana address" placeholder={chain.runs().names ? "An address on Devnet, or @name" : "An address on Devnet"} />
      <Show when={session.me() && !session.solana.outside() && session.solana.found().length}><PickWallet session={session} quiet name={w => `Use my ${w} address`} /></Show>
      <Lines of={[["Paid out on Solana", p.gate.settles() + ", once it has checked the proof"], ["Fee", sol(FEE)]]} />
      <Do gate={p.gate} pays><Go of={go} name="Withdraw" busy="Sending it, a few seconds…" /></Do>
    </form>;
}

/** Until the account's address may be given out. */
const NotYet = (p: { session: Session }) => <>Solana is still settling the batch that has your new account, {about(p.session.addressReady().seconds)} left. Ask for SOL after that.</>;

function Request(p: { chain: Chain; session: Session; gate: Gate }) {
  const [amount, setAmount] = createSignal(""), [key] = createResource(() => p.session.me()?.address, () => p.session.accountKey());
  const link = () => { const n = units(amount(), 9); return key() && (amount() === "" || n) ? askFor(p.chain, key()!, n ? decimal(n, 9).replaceAll(",", "") : undefined) : undefined; };
  return <div class="form">
    <Sum name="You ask for" label="Amount, if you want to set one" of="SOL" value={amount()} set={setAmount} has="Empty for any amount" />
    <p class="fine">Anybody with a Solana wallet can pay it, straight into your account here, and needs no account of their own.</p>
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
        <Show when={x.settled || at().done} fallback={<small>Step 1 of 2: Solana is checking the proof of <a href={"#/ledger/" + x.seq}>batch {x.seq}</a>, {about(at().seconds)} left</small>}>
          <small>Step 2 of 2: the proof is checked, and the payout is on its way</small></Show></div>
        <Show when={x.settled && p.session.overdue(x.id)}><Go of={claim} name="Pay it out" busy="Waiting for Solana…" quiet /></Show></li>;
    }}</Rows>
    <Rows each={links()} by={x => x.id}>{x => {
      const back = doing(async () => { await p.session.act(l => l.take(x.seed)); }), tell = doing(async () => { await p.session.act(l => l.tell(x.id)); });
      return <li><strong>{sol(x.lamports)}</strong><div><Show when={x.name} fallback={<><span>Link not opened yet</span><small>Whoever has the link can take it</small></>}>{n => <><span>{x.untold ? "Paid" : "Sent"} to @{n()}</span><small>{x.untold ? "They were not told, so they cannot take it yet" : "Not taken yet"}</small></>}</Show></div>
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
    <Facts of={[["Account here", !key() ? "–" : session.addressReady().done ? <Copy text={base58(key()!)} what="your account's address" head={12} tail={8} /> : <NotYet session={session} />], ["Address on Devnet", <Copy text={session.me()!.address} what="this wallet's Devnet address" head={12} tail={8} />]]} />
    <p class="fine">The account here is not an address on Solana: SOL sent to it by an ordinary transfer is lost. Use Request to be paid into it.</p>
    <Show when={!session.hasExtension()} fallback={<p class="fine">The keys and the recovery code are with the Solana² Cipherclerk extension.</p>}>
      <Show when={!passkey()} fallback={<><h3>Passkey</h3><p class="fine">Your passkey for {location.hostname} makes the keys of this account each time you open it, on any device that has the passkey. There is no recovery code. Do not delete the passkey while the account holds SOL.</p></>}>
        <RecoveryCode session={session} /></Show>
    </Show>
    <SignOut chain={p.chain} session={session} />
  </details>;
}
