// SPDX-License-Identifier: AGPL-3.0-or-later
// An account on a network whose batches Solana checks by a proof: how one is opened, what it holds, and SOL into it, on to somebody else, and out to
// Solana. What was done is followed until Solana has settled it.
import { For, Match, Show, Switch, createResource, createSignal } from "solid-js";
import type { Entry } from "../../wallet-ext/src/ledger";
import { Solana } from "../../wallet-ext/src/node";
import { type Chain, asked } from "../chain";
import { about, ago, base58, decimal, plainly, said, short, sol, some, units } from "../format";
import type { Session } from "../session";
import { Code2D, Copy, CopyButton, Facts, Field, Go, Panel, bad, doing, good } from "../ui";
import { Seen, askFor, linkTo } from "./links";
import { People, To, Waits, Who, YourName, addressed } from "./names";
import { Connected, DevnetFirst, FEE, PickWallet, payable, rentAt, solanaBalance, solanaRent, toPayIn } from "./outside";

type Way = "send" | "add" | "withdraw" | "request" | "name";
const WAYS: readonly (readonly [Way, string])[] = [["send", "Send"], ["add", "Add SOL"], ["withdraw", "Withdraw"], ["request", "Request"], ["name", "Your name"]];

export function Wallet(p: { chain: Chain; session: Session }) {
  const { chain, session } = p, [way, setWay] = createSignal<Way>();
  const account = () => good(session.view()?.account);
  return <div classList={{ narrow: !session.view(), desk: !!session.view() }}><div>
    <Switch fallback={<><h1>Your account</h1><p class="empty" role="status">Reading your account…</p></>}>
      <Match when={session.elsewhere()}><h1>Your account</h1><p class="empty">Your wallet is on another network, so its account here is not shown.</p></Match>
      <Match when={!session.me() && !session.opening()}><Begin chain={chain} session={session} /></Match>
      <Match when={session.trouble() && !session.view()}><h1>Your account</h1><p class="banner" role="alert">{session.trouble()}</p><p><button type="button" onClick={() => void session.refresh()}>Try again</button></p></Match>
      <Match when={bad(session.view()?.account)}>{e => <><h1>Your account</h1><p class="banner" role="alert">{e()}</p><p><button type="button" onClick={() => void session.refresh()}>Try again</button></p></>}</Match>
      <Match when={session.view()?.account === null}><h1>{chain.restarted() ? "Open your account again" : "Your account is not open yet"}</h1><Restarted chain={chain} /><Open chain={chain} session={session} /></Match>
      <Match when={account() && !account()!.mine}><h1>Your account</h1><p class="banner" role="alert">This account is under a key that is not this wallet's, so it cannot pay from here. Do not send SOL to it.</p></Match>
      <Match when={account()}>{a => <>
        <h1 class="balance-of">Balance</h1>
        <p class="balance">{decimal(BigInt(a().lamports), 9)} <span>SOL</span></p>
        <Show when={session.trouble()}><p class="outcome" data-is="failed" role="alert">Not up to date: {session.trouble()}</p></Show>
        <div class="ways" role="group" aria-label="What to do"><For each={WAYS}>{([v, name]) => <button type="button" aria-expanded={way() === v} onClick={() => setWay(way() === v ? undefined : v)}>{name}</button>}</For></div>
        <Switch>
          <Match when={way() === "send"}><Send session={session} /></Match>
          <Match when={way() === "add"}><Add chain={chain} session={session} /></Match>
          <Match when={way() === "withdraw"}><Withdraw chain={chain} session={session} /></Match>
          <Match when={way() === "request"}><Request chain={chain} session={session} /></Match>
          <Match when={way() === "name"}><YourName chain={chain} session={session} /></Match>
        </Switch>
      </>}</Match>
    </Switch>
    </div><div class="beside">
    <Waiting chain={chain} session={session} />
    <Activity chain={chain} session={session} />
    </div><div class="under">
    <Show when={session.me() && !session.elsewhere()}><Settings session={session} /></Show>
    <p class="notice">This is a test network on Solana Devnet, and SOL here has no value. {chain.producers() ? `${chain.producers()!.list.length} producers with a stake on Solana make its batches.` : "One operator runs it."} <a href="#/about">How it works, and what you trust</a></p>
    </div></div>;
}

/** To whoever had an account on the network that was here before. */
const Restarted = (p: { chain: Chain }) => <Show when={p.chain.restarted()}><p class="banner news" role="status">This test network was restarted with a new vault since you were here. The balances of the old one did not carry over, so everybody starts again with test SOL. Old payment links are empty.</p></Show>;

/** Open the account, if there is none, and have the faucet pay it. */
async function opened(chain: Chain, session: Session, tell: (what: string) => void): Promise<void> {
  if (session.view()?.account !== null) { if (good(session.view()?.account)) chain.arrived(); return; }
  tell("Opening your account…");
  await session.act(x => x.open());
  chain.arrived();
  tell("Getting test SOL…");
  await session.act(x => x.faucet());
}

function Begin(p: { chain: Chain; session: Session }) {
  const { chain, session } = p, [step, setStep] = createSignal("Making your keys…"), [code, setCode] = createSignal(""), [restoring, setRestoring] = createSignal(false);
  const run = (from: Parameters<Session["start"]>[0]) => async () => { setStep("Making your keys…"); await session.start(from); await opened(chain, session, setStep); };
  const fresh = doing(run("new")), again = doing(async () => run({ code: code() })());
  return <>
    <h1>Open an account</h1>
    <Restarted chain={chain} />
    <p class="lead">Solana² is a validity rollup on Solana: payments run here, and Solana checks a proof of every batch. Send SOL by link in seconds, deposit from Phantom or any Solana wallet, and withdraw to Solana in under a minute. A new account gets 0.02 test SOL.</p>
    <Show when={session.trouble()}><p class="banner" role="alert">{session.trouble()}</p></Show>
    <Show when={!session.hasExtension()} fallback={<Panel title="With the Solana² Cipherclerk" note="The extension is installed in this browser. It shows you each request before it signs."><Go of={fresh} name="Connect the extension" busy={step()} /></Panel>}>
      <div class="options">
        <Panel title="With a Solana wallet" note="You sign a message once. Your account is then there wherever you use that wallet, and you can add and withdraw SOL with it.">
          <PickWallet session={session} name={w => "Continue with " + w} then={async () => { await session.start("solana"); await opened(chain, session, setStep); }} /></Panel>
        <Panel title="Without a wallet" note="The account's keys are kept in this browser. A recovery code opens it elsewhere.">
          <Go of={fresh} name="Open an account here" busy={step()} />
          <Show when={restoring()} fallback={<p class="fine"><button type="button" class="text" onClick={() => setRestoring(true)}>I have a recovery code</button></p>}>
            <form class="form" onInput={again.clear} onSubmit={e => { e.preventDefault(); void again.start(); }}><Field name="Recovery code" value={code()} set={setCode} area /><Go of={again} name="Open it" busy={step()} quiet /></form></Show>
        </Panel>
      </div>
    </Show>
  </>;
}

function Open(p: { chain: Chain; session: Session }) {
  const [step, setStep] = createSignal(""), go = doing(() => opened(p.chain, p.session, setStep));
  return <><p class="lead">Opening it is free. The faucet then sends you test SOL, which takes about ten seconds.</p><Go of={go} name="Open it and get test SOL" busy={step()} /></>;
}

/** An amount that the account has with its fee. */
function amountOf(session: Session, text: string): bigint {
  const n = units(text, 9), has = BigInt(good(session.view()?.account)?.lamports ?? 0);
  if (!n) throw new Error("Enter an amount of SOL above zero.");
  if (n + FEE > has) throw new Error(has > FEE ? `You can send up to ${sol(has - FEE)}. The fee is ${sol(FEE)}.` : "Your balance is too small. Add SOL first.");
  return n;
}
const Amount = (p: { value: string; set: (v: string) => void; most?: bigint | undefined }) =>
  <Field name="Amount" unit="SOL" value={p.value} set={p.set} numeric help={p.most !== undefined && p.most > 0n ? <>Up to {sol(p.most)}. <button type="button" class="text" onClick={e => { e.preventDefault(); p.set(decimal(p.most!, 9).replaceAll(",", "")); }}>Use all</button></> : undefined} />;
const spendable = (session: Session) => { const n = BigInt(good(session.view()?.account)?.lamports ?? 0) - FEE; return n > 0n ? n : 0n; };

function Send(p: { session: Session }) {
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
  return <Panel title="Send" note="To somebody's name, or as a link with a QR code that anybody can open, with or without an account. You can take it back until it is taken.">
    <Show when={made()} fallback={<><form class="form" onInput={() => { go.clear(); pay.clear(); }} onSubmit={e => { e.preventDefault(); void step().start(); }}>
      <Field name="To" value={to()} set={write} placeholder="@name, or empty to make a link" help="Looking a name up does not tell the network which one" />
      <Show when={found()}>{f => <Who session={p.session} of={f()} changed={() => void find.start()} />}</Show>
      <Show when={!to().trim() || (found()?.payment && !found()?.warning)}><Amount value={amount()} set={setAmount} most={spendable(p.session)} /></Show>
      <Switch>
        <Match when={!to().trim()}><Go of={go} name="Make the link" busy="Making it, a few seconds…" /></Match>
        <Match when={!found()}><Go of={find} name="Look it up" busy="Checking it against the ledger…" /></Match>
        <Match when={found()?.payment && !found()?.warning}><Go of={pay} name={`Send to @${found()!.name}`} busy="Sending it, a few seconds…" /></Match>
      </Switch></form>
      <Show when={pay.state().is === "done" && !to()}><p class="outcome" data-is="done" role="status">{(pay.state() as { text: string }).text}</p></Show>
      <People session={p.session} pick={n => { write("@" + n); void find.start(); }} /></>}>
      {seed => <div class="form"><Share seed={seed()} /><p class="fine">The link is the money. Send it privately, to one person. It stays in the list below.</p><p class="fine"><button type="button" class="text" onClick={() => setMade(undefined)}>Make another</button></p></div>}</Show>
  </Panel>;
}
function Share(p: { seed: string }) {
  const link = () => linkTo(p.seed);
  return <><Code2D text={link()} what="The link as a QR code" /><div class="actions"><CopyButton text={link()} name="Copy the link" primary />
    <Show when={typeof navigator.share === "function"}><button type="button" onClick={() => void navigator.share({ url: link() }).catch(() => {})}>Share…</button></Show></div></>;
}

interface Offer { lamports: string; above: string; left_today: number }
function Add(p: { chain: Chain; session: Session }) {
  const { session, chain } = p, { solana } = session, [amount, setAmount] = createSignal(""), [here, setHere] = createSignal("");
  const { balance, now, refetch } = solanaBalance(chain, session), own = () => BigInt(good(session.view()?.solana)?.balance ?? 0);
  const [offer, { refetch: askAgain }] = createResource(() => chain.url(), () => asked<Offer>(chain.node(), "/faucet").catch(e => ({ error: said(e) })));
  const had = () => session.view()?.activity.some(e => e.title.startsWith("Test SOL") && e.status === "done");
  const rent = solanaRent(chain), most = (n: bigint | undefined) => { const r = rent(); return n === undefined || !r ? undefined : payable(n, r); };
  const need = async (text: string, has: Promise<bigint>) => toPayIn(units(text, 9), await has, await rentAt(chain.network()!));
  const from = doing(async () => { const n = await need(amount(), now()); await session.act(x => x.deposit(n, solana.outside())); setAmount(""); void refetch(); return "Added."; });
  const move = doing(async () => { const n = await need(here(), new Solana(chain.network()!.rpc, chain.network()!.sequencer).balance(session.me()!.address)); await session.act(x => x.deposit(n)); setHere(""); return "Added."; });
  const free = doing(async () => { await session.act(x => x.faucet()); return "Added."; });
  return <Panel title="Add SOL">
    <h3>From a Solana wallet</h3>
    <Show when={solana.outside()} fallback={<PickWallet session={session} quiet name={w => "Connect " + w} />}>
      <form class="form" onInput={from.clear} onSubmit={e => { e.preventDefault(); void from.start(); }}><Connected session={session} />
        <Show when={balance() === 0n}><p class="fine">It has no SOL on Devnet. <a href="https://faucet.solana.com" target="_blank" rel="noopener">Solana's faucet</a> gives some.</p></Show>
        <Amount value={amount()} set={setAmount} most={most(balance())} /><DevnetFirst session={session} chain={chain} /><Go of={from} name="Add it" busy="Waiting for your wallet and Solana…" /></form></Show>
    <p class="fine">Your wallet shows you a transaction on Devnet, with a fee of {sol(FEE)}. <Show when={rent()}>{r => <>Solana also keeps {sol(r().record)} until the deposit has settled, and then returns it. </>}</Show></p>
    <Show when={!had()}><h3>Free test SOL</h3>
      <Switch fallback={<p class="empty">Asking the faucet…</p>}>
        <Match when={bad(offer())}>{e => <p class="empty">The faucet does not answer: {e()} <button type="button" class="text" onClick={() => void askAgain()}>Try again</button></p>}</Match>
        <Match when={good(offer())?.left_today === 0}><p class="empty">The faucet has given out all it may today. Come back tomorrow, or add SOL from a Solana wallet.</p></Match>
        <Match when={good(offer())}>{o => <Go of={free} name={`Get ${sol(o().lamports)}`} busy="Waiting for Solana…" quiet />}</Match>
      </Switch></Show>
    <h3>From anywhere else</h3>
    <p class="fine">Send Devnet SOL to <Copy text={session.me()!.address} what="this wallet's Devnet address" head={8} tail={8} />, then move it in here. The address holds {sol(own())} now.</p>
    <Show when={(most(own()) ?? 0n) > 0n}><form class="form" onInput={move.clear} onSubmit={e => { e.preventDefault(); void move.start(); }}><Amount value={here()} set={setHere} most={most(own())} /><Go of={move} name="Move it in" busy="Waiting for Solana…" quiet /></form></Show>
  </Panel>;
}

function Withdraw(p: { chain: Chain; session: Session }) {
  const { session, chain } = p, rent = solanaRent(chain), [amount, setAmount] = createSignal(""), [typed, setTyped] = createSignal(false);
  const who = addressed(session, "solana"), own = () => session.solana.outside()?.address ?? "";
  const to = () => who.named() ? (who.at() ? base58(who.at()!) : "") : typed() ? who.text() : own();
  const go = doing(async () => {
    const n = amountOf(session, amount());
    if (!to().trim()) throw new Error(who.named() ? "Look the name up first." : "Enter the Solana address to pay.");
    const least = rent()?.least;
    if (least !== undefined && n < least) throw new Error(`Withdraw ${sol(least)} or more. Solana does not open an address with less.`);
    await session.act(x => x.withdraw(n, to()));
    setAmount("");
    return "On its way. It usually arrives within half a minute, and you can close this page.";
  });
  return <Panel title="Withdraw to Solana" note={<>Solana pays it once it has checked the proof of its batch, {about(chain.settles(Number(chain.state()?.batches ?? 0)).seconds)} from now.</>}>
    <form class="form" onInput={go.clear} onSubmit={e => { e.preventDefault(); void go.start(); }}>
      <Amount value={amount()} set={setAmount} most={spendable(session)} />
      <To session={session} of={{ ...who, text: () => typed() ? who.text() : own(), write: v => { setTyped(true); who.write(v); } }} name="Solana address" placeholder="An address on Devnet, or @name" />
      <Show when={!session.solana.outside() && session.solana.found().length}><PickWallet session={session} quiet name={w => `Use my ${w} address`} /></Show>
      <Go of={go} name="Withdraw" busy="Sending it, a few seconds…" />
    </form>
  </Panel>;
}

/** Until the account's address may be given out. */
const NotYet = (p: { session: Session }) => <>Solana is still settling the batch that has your new account, {about(p.session.addressReady().seconds)} left. SOL should not be sent to the account before that.</>;

function Request(p: { chain: Chain; session: Session }) {
  const [amount, setAmount] = createSignal(""), [key] = createResource(() => p.session.me()?.address, () => p.session.accountKey());
  const link = () => { const n = units(amount(), 9); return key() && (amount() === "" || n) ? askFor(key()!, n ? decimal(n, 9).replaceAll(",", "") : undefined) : undefined; };
  return <Panel title="Request SOL" note="Send the link or show the code. Anybody with a Solana wallet can pay it, straight into your account here, and needs no account of their own.">
    <Show when={p.session.addressReady().done} fallback={<p class="empty" role="status"><NotYet session={p.session} /></p>}><div class="form"><Field name="Amount, if you want to set one" unit="SOL" value={amount()} set={setAmount} numeric />
      <Show when={link()} fallback={<p class="outcome" data-is="failed">{key() ? "Enter an amount of SOL, or none." : ""}</p>}>{l => <><Code2D text={l()} what="The request as a QR code" /><div class="actions"><CopyButton text={l()} name="Copy the link" primary /></div></>}</Show></div></Show>
  </Panel>;
}

/** What has not arrived yet: SOL on its way to Solana, and links that nobody has opened. */
function Waiting(p: { chain: Chain; session: Session }) {
  const exits = () => p.session.view()?.exits.filter(x => !x.claimed) ?? [], links = () => p.session.view()?.links.filter(l => !l.taken) ?? [], letters = () => p.session.view()?.letters ?? [];
  return <Show when={exits().length + links().length + letters().length}><Panel title="In progress"><ul class="rows">
    <For each={letters()}>{l => <Waits session={p.session} of={l} />}</For>
    <For each={exits()}>{x => {
      const at = () => p.chain.settles(Number(x.seq)), claim = doing(async () => { await p.session.act(l => l.claim(x.id, p.session.solana.outside())); });
      return <li><strong>{sol(x.lamports)}</strong><div><span>To {short(base58(x.to), 4, 4)} on Solana</span>
        <Show when={x.settled || at().done} fallback={<small>Step 1 of 2: Solana is checking the proof of <a href={"#/ledger/" + x.seq}>batch {x.seq}</a>, {about(at().seconds)} left</small>}>
          <small>Step 2 of 2: the proof is checked, and the payout is on its way</small></Show></div>
        <Show when={x.settled && p.session.overdue(x.id)}><Go of={claim} name="Pay it out" busy="Waiting for Solana…" quiet /></Show></li>;
    }}</For>
    <For each={links()}>{x => {
      const back = doing(async () => { await p.session.act(l => l.take(x.seed)); });
      return <li><strong>{sol(x.lamports)}</strong><div><Show when={x.name} fallback={<><span>Link not opened yet</span><small>Whoever has the link can take it</small></>}>{n => <><span>Sent to @{n()}</span><small>Not taken yet</small></>}</Show></div>
        <div class="actions"><Show when={!x.name}><CopyButton text={linkTo(x.seed)} name="Copy the link" /></Show><Go of={back} name="Take it back" busy="Taking it back…" quiet /></div></li>;
    }}</For>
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

function Settings(p: { session: Session }) {
  const { session } = p, [code, setCode] = createSignal<string>(), [leaving, setLeaving] = createSignal(false), [key] = createResource(() => session.me()?.address, () => session.accountKey().catch(() => undefined));
  const show = doing(async () => { setCode(await session.backup()); }), leave = doing(async () => { await session.disconnect(); setCode(undefined); setLeaving(false); });
  const unopened = () => session.view()?.links.filter(l => !l.taken) ?? [], empties = doing(async () => { for (const l of unopened()) await session.act(x => x.take(l.seed)); await leave.start(); });
  return <details class="settings"><summary>Wallet settings</summary>
    <Facts of={[["Account here", !key() ? "–" : session.addressReady().done ? <Copy text={base58(key()!)} what="your account's address" head={12} tail={8} /> : <NotYet session={session} />], ["Address on Devnet", <Copy text={session.me()!.address} what="this wallet's Devnet address" head={12} tail={8} />]]} />
    <Show when={!session.hasExtension()} fallback={<p class="fine">The keys and the recovery code are with the Solana² Cipherclerk extension.</p>}>
      <h3>Recovery code</h3>
      <Show when={code()} fallback={<><p class="fine">It opens this account in any browser. Without it, clearing this site's data loses the account, unless you opened it with a Solana wallet.</p><Go of={show} name="Show the recovery code" quiet /></>}>
        {c => <><p class="code">{c()}</p><div class="actions"><CopyButton text={c()} name="Copy" /><button type="button" onClick={() => setCode(undefined)}>Hide</button></div><p class="fine">Whoever has it can spend from this account.</p></>}</Show>
    </Show>
    <h3>Sign out</h3>
    <Show when={leaving()} fallback={<button type="button" onClick={() => setLeaving(true)}>Sign out of this browser</button>}>
      <p class="fine">This removes the keys and the activity list from this browser. You need the recovery code or your Solana wallet to come back.</p>
      <Show when={unopened().length}><p class="fine">You have {some(unopened().length, "link", "links")} that nobody has opened, with {sol(unopened().reduce((n, l) => n + BigInt(l.lamports), 0n))}. Whoever has a link can still open it after you sign out. Only this browser can take the SOL back, so do that now if you want it in your account.</p></Show>
      <div class="actions"><Show when={unopened().length}><Go of={empties} name="Take it back and sign out" busy="Taking it back…" /></Show><Go of={leave} name="Sign out" quiet={unopened().length > 0} /><button type="button" onClick={() => setLeaving(false)}>Stay</button></div></Show>
  </details>;
}
