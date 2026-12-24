// SPDX-License-Identifier: AGPL-3.0-or-later
// The two pages that people send each other: a payment that waits for whoever opens it, and a request to be paid from Solana.
import { Match, Show, Switch, createEffect, createResource, createSignal, on } from "solid-js";
import { address32 } from "../../wallet-ext/src/wire";
import { type Chain, asked, checker } from "../chain";
import { about, said, short, sol, units } from "../format";
import type { Session } from "../session";
import { Code2D, Field, Go, doing } from "../ui";
import { Seen, askedFor, payCode } from "./links";
import { ByPasskey } from "./passkey";
import { Connected, DevnetFirst, PickWallet, onPhone, payable, rentAt, solanaBalance, solanaRent, toPayIn } from "./outside";

/** Somebody was sent a link. */
export function Take(p: { chain: Chain; session: Session; seed: string }) {
  const { chain, session } = p, ok = () => /^[0-9a-f]{64}$/.test(p.seed);
  const [holds, { refetch }] = createResource(() => ok() && chain.state() ? { seed: p.seed, batches: chain.state()!.batches } : undefined, ({ seed }) => session.payment(seed).then(n => ({ n }), e => ({ error: said(e) })));
  const there = () => { const h = holds.latest; return h && "n" in h && h.n !== null && h.n !== "0" ? h.n : undefined; };
  /** A link from before links named their network may be of another one of this site. */
  const elsewhere = () => chain.networks().find(n => n.url !== chain.url());
  const [taken, setTaken] = createSignal<string>();
  const take = async (from: "new" | "solana" | "passkey" | "my passkey") => {
    const n = there();
    if (!session.me()) await session.start(from);
    await session.act(x => x.take(p.seed));
    setTaken(n); void refetch();
  };
  const go = doing(() => take("new"));
  /** Where the device holds passkeys, that is the way to take it that leaves nothing to write down. */
  const byPasskey = () => !session.me() && !session.opening() && !session.hasExtension() && session.passkeys() !== "no", first = () => byPasskey() && (session.waits() || session.passkeys() === "yes");
  const [ofPasskey] = createResource(() => session.me()?.address, () => session.ofPasskey());
  return <div class="narrow alone">
    <Switch fallback={<><h1>A payment for you</h1><p class="empty" role="status">Looking it up…</p></>}>
      <Match when={!ok()}><h1>This link is incomplete</h1><p class="lead">Part of it is missing. Ask whoever sent it to copy it again.</p></Match>
      <Match when={taken()}>{n => <><h1>You received {sol(n())}</h1><p class="lead">It is in your account, and you can send it on or withdraw it to Solana.</p><p><a class="button primary" href="#/">Open your account</a></p>
        <Show when={!session.hasExtension() && ofPasskey() !== undefined}><p class="fine">{ofPasskey() ? "Your passkey opens the account, here and wherever else you have it. There is nothing to write down." : "The account's keys are in this browser. Copy the recovery code from Wallet settings if you want to keep it."}</p></Show></>}</Match>
      <Match when={there()}>{n => <><h1>Somebody sent you {sol(n())}</h1>
        <p class="lead">{session.me() || session.waits() ? "It goes into your account." : "You need no account or wallet to take it. One is opened for you."}</p>
        <Show when={first()}><ByPasskey session={session} name={`Take ${sol(n())} with ${session.waits() ? "your" : "a"} passkey`} busy="Taking it, a few seconds…" then={take} />
          <p class="or">Or without a passkey, into a new account whose keys this browser keeps:</p></Show>
        <Go of={go} name={`Take ${sol(n())}`} busy="Taking it, a few seconds…" disabled={session.opening()} quiet={first()} />
        <Show when={byPasskey() && !first()}><p class="or">Or into an account that a passkey opens:</p><ByPasskey session={session} name={`Take ${sol(n())} with a passkey`} busy="Taking it, a few seconds…" quiet then={take} /></Show>
        <Show when={!session.me() && !session.opening() && !session.hasExtension() && session.solana.found().length}><p class="or">Or put it into the account of your Solana wallet:</p><PickWallet session={session} quiet then={() => take("solana")} /></Show></>}</Match>
      <Match when={holds.latest && "error" in holds.latest && holds.latest.error}>{e => <><h1>This payment cannot be looked up</h1><p class="banner" role="alert">{e()}</p><p><button type="button" onClick={() => void refetch()}>Try again</button></p></>}</Match>
      <Match when={holds.latest && "n" in holds.latest && holds.latest.n === null}><h1>Nothing is at this link</h1><p class="lead">No batch of {chain.network()?.name} has a payment for it. If it was made a moment ago, it appears here by itself. It may also be of <Show when={elsewhere()} fallback="a network that was restarted since.">{to => <>another network: <button type="button" class="text" onClick={() => chain.go(to().url)}>look on {to().name}</button>.</>}</Show></p><p><a class="button" href="#/">Open your account</a></p></Match>
      <Match when={holds.latest}><h1>This link is empty</h1><p class="lead">Somebody has taken the SOL already, or the sender took it back.</p><p><a class="button" href="#/">Open your account</a></p></Match>
    </Switch>
    <p class="notice">This is SOL on a test network and has no value. <a href="#/about">How it works</a></p>
  </div>;
}

/** Pay with a wallet app: by its camera from another screen, or by a press on the phone that has it. It is offered where the network answers such requests. */
function ByPhone(p: { chain: Chain; session: Session; address: string; lamports: bigint }) {
  const at = () => payCode(p.chain.node().url, p.address, p.lamports);
  const [answers] = createResource(() => at()?.asks, () => asked<{ pay?: boolean }>(p.chain.node(), "/faucet").then(f => f.pay === true, () => false));
  // The page hears of the payment as everybody does: the account holds more.
  const [holds, { refetch }] = createResource(() => answers.latest ? p.address : undefined, a => p.session.holds(address32(a)).then(x => x === null ? undefined : BigInt(x), () => undefined));
  const [first, setFirst] = createSignal<bigint>();
  createEffect(() => { const n = holds.latest; if (n !== undefined && first() === undefined) setFirst(n); });
  createEffect(on(() => p.chain.state()?.batches, () => { if (answers.latest) void refetch(); }, { defer: true }));
  const came = () => { const n = holds.latest, f = first(); return n !== undefined && f !== undefined && n > f ? n - f : undefined; };
  return <Show when={answers.latest && at()}>{x => <>
    <Show when={onPhone()} fallback={<><p class="or">Or scan this with the wallet app on your phone. It has to be set to Devnet.</p><Code2D text={x().code} what="The request as a Solana Pay code" /></>}>
      <p class="or">Or pay in the wallet app that this phone opens. It has to be set to Devnet.</p><p><a class="button" href={x().code}>Open my wallet app</a></p></Show>
    <Show when={came()}>{n => <p class="outcome" data-is="done" role="status">{sol(n())} has arrived in their account.</p>}</Show></>}</Show>;
}

/** Somebody is asked to pay from their Solana wallet into an account here. */
export function Ask(p: { chain: Chain; session: Session; at: string }) {
  const { chain, session } = p, asked = () => askedFor(p.at), [typed, setTyped] = createSignal(""), [paid, setPaid] = createSignal<{ n: bigint; signature: string }>();
  const { balance, now, refetch } = solanaBalance(chain, session), lamports = () => asked()?.lamports;
  const rent = solanaRent(chain), most = () => { const b = balance(), r = rent(); return b !== undefined && r ? payable(b, r) : undefined; };
  // The page checks for itself that somebody has the account, before anybody pays into it.
  const [there] = createResource(() => asked() && chain.state() ? asked()!.address : undefined, async address => {
    try { address32(address); await checker(); return { ok: (await chain.node().account(address32(address))) !== null }; } catch (e) { return { error: said(e) }; }
  });
  const go = doing(async () => {
    const n = toPayIn(lamports() ?? units(typed(), 9), await now(), await rentAt(chain.network()!));
    setPaid({ n, signature: await session.payIn(asked()!.address, n) }); void refetch();
  });
  return <div class="narrow alone">
    <Switch fallback={<><h1>A request for SOL</h1><p class="empty" role="status">Looking up the account…</p></>}>
      <Match when={!asked()}><h1>This link is incomplete</h1><p class="lead">Part of it is missing. Ask whoever sent it to copy it again.</p></Match>
      <Match when={paid()}>{x => <><h1>You paid {sol(x().n)}</h1><p class="lead">Solana has it, and it reaches their account within a few seconds. <Seen chain={chain} of={x().signature} is="tx">See the transaction</Seen></p></>}</Match>
      <Match when={there.latest && "error" in there.latest && there.latest.error}>{e => <><h1>The account cannot be looked up</h1><p class="banner" role="alert">{e()}</p></>}</Match>
      <Match when={there.latest && "ok" in there.latest && !there.latest.ok}><h1>Nobody has this account on {chain.network()?.name}</h1><p class="lead">SOL sent to it would be lost, so this page does not send any. Ask for a new link.</p></Match>
      <Match when={there.latest}>
        <h1>Pay {lamports() ? sol(lamports()!) : "SOL"} to {short(asked()!.address, 4, 4)}</h1>
        <p class="lead">You pay with an ordinary transaction from your Solana wallet, on Devnet. It arrives in their Solana² account.</p>
        <Show when={session.solana.outside()} fallback={<><PickWallet session={session} name={w => "Connect " + w} /><Show when={lamports()}>{n => <ByPhone chain={chain} session={session} address={asked()!.address} lamports={n()} />}</Show></>}>
          <form class="form" onInput={go.clear} onSubmit={e => { e.preventDefault(); void go.start(); }}><Connected session={session} />
            <Show when={!lamports()}><Field name="Amount" unit="SOL" value={typed()} set={setTyped} numeric help={most() !== undefined ? `Up to ${sol(most()!)}` : undefined} /></Show>
            <DevnetFirst session={session} chain={chain} />
            <Go of={go} name={lamports() ? `Pay ${sol(lamports()!)}` : "Pay"} busy="Waiting for your wallet and Solana…" /></form></Show>
      </Match>
    </Switch>
    <p class="notice">This is SOL on a test network and has no value. Solana settles what is done here in {about(chain.settles(Number(chain.state()?.batches ?? 0)).seconds)}. <a href="#/about">How it works</a></p>
  </div>;
}
