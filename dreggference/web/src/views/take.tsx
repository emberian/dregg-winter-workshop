// SPDX-License-Identifier: AGPL-3.0-or-later
// The two pages that people send each other: a payment that waits for whoever opens it, and a request to be paid from Solana.
import { Match, Show, Switch, createEffect, createResource, createSignal, on } from "solid-js";
import { address32 } from "../../wallet-ext/src/wire";
import { type Chain, asked } from "../chain";
import { base58, decimal, money, said, short, sol, units } from "../format";
import type { Session } from "../session";
import { Code2D, Facts, Field, Go, doing, good } from "../ui";
import { Seen, askedFor, onDevnet, payCode } from "./links";
import { verifiedAccount } from "./explorer/account";
import { ByPasskey } from "./passkey";
import { Connected, DevnetFirst, PickWallet, onPhone, payable, rentAt, solanaBalance, solanaRent, toPayIn } from "./outside";

/** Somebody was sent a link. */
export function Take(p: { chain: Chain; session: Session; seed: string }) {
  const { chain, session } = p, ok = () => /^[0-9a-f]{64}$/.test(p.seed);
  const [holds, { refetch }] = createResource(() => ok() && chain.state() ? { seed: p.seed, batches: chain.state()!.batches } : undefined,
    ({ seed }) => session.payment(seed).then(a => {
      if (!a) return { n: null };
      const asset = a.tokens === "0" ? undefined : a.asset;
      const mint = asset && chain.network()?.bridgedMints?.find(m => m.asset === asset);
      const denomination = mint ? decimal(BigInt(a.tokens), mint.decimals) + " SPL · " + base58(mint.mint) : undefined;
      const n = a.lamports === "0" ? "0" : sol(a.lamports) + (asset ? " + " + money(asset, a.tokens) : "");
      return { asset, denomination, n };
    }, e => ({ error: said(e) })));
  /** What is being taken. Its batch empties the link before the wallet has seen that it was its own, and the page would call it empty meanwhile. */
  const [taking, setTaking] = createSignal<string>();
  const there = () => { const h = holds.latest; return taking() ?? (h && "n" in h && h.n !== null && h.n !== "0" ? h.n : undefined); };
  /** A link from before links named their network may be of another one of this site. */
  const elsewhere = () => chain.networks().find(n => n.url !== chain.url());
  const [taken, setTaken] = createSignal<string>();
  const take = async (from: "new" | "solana" | "passkey" | "my passkey") => {
    const seed = p.seed, network = chain.network();
    if (!there() || !enabled()) throw new Error("Check the payment and the connection before claiming it.");
    setTaking(there());
    try {
      if (!session.me()) await session.start(from);
      if (seed !== p.seed || network !== chain.network() || !enabled()) throw new Error("Review the payment again on this network.");
      const entry = await session.actEntry(x => x.take(seed), true);
      if (seed !== p.seed || network !== chain.network()) return;
      if (entry.status === "done" && entry.moved) setTaken(taking() ?? sol(entry.moved));
    } finally {
      // Where it did not go through, what the link holds now says whether it can be tried again.
      await refetch();
      setTaking(undefined);
    }
  };
  const otherToken = () => {
    const a = good(session.view()?.account), h = holds.latest;
    return a && a.tokens !== "0" && h && "asset" in h && h.asset && a.asset !== h.asset;
  };
  const enabled = () => chain.link().is === "up" && !chain.status()?.vault?.frozen && !session.elsewhere() && !otherToken();
  const go = doing(() => take("new"));
  /** Where the device holds passkeys, that is the way to take it that leaves nothing to write down. */
  const byPasskey = () => !session.me() && !session.opening() && !session.hasExtension() && session.passkeys() !== "no", first = () => byPasskey() && (session.waits() || session.passkeys() === "yes");
  const [ofPasskey] = createResource(() => session.me()?.address, () => session.ofPasskey());
  return <div class="narrow alone">
    <Switch fallback={<><h1>A payment for you</h1><p class="empty" role="status">Looking it up…</p></>}>
      <Match when={!ok()}><h1>This link is incomplete</h1><p class="lead">Ask the sender for the complete link.</p></Match>
      <Match when={taken()}>{n => <><h1>You received {n()}</h1><p class="lead">You can send it on or withdraw it to Solana.</p><p><a class="button primary" href="#/you">Open your account</a></p>
        <Show when={!session.hasExtension() && ofPasskey() !== undefined}><p class="fine">{ofPasskey() ? "Use the same passkey to reopen your account." : "Save the recovery code in Keys and recovery before clearing this browser’s data."}</p></Show></>}</Match>
      <Match when={there() && !taking() && otherToken()}><h1>A payment for you</h1><p role="status">Your account holds another token. <a href="#/you/move">Move it out</a> before taking this payment.</p></Match>
      <Match when={there() && !taking() && !enabled()}><h1>A payment for you</h1><p role="status">Connect an account on this network while the vault is open to claim it.</p></Match>
      <Match when={there()}>{n => <><h1>Somebody sent you {n()}</h1>
        <Show when={holds.latest && "denomination" in holds.latest && holds.latest.denomination}>{value => <Facts of={[["Tokens", value()]]} />}</Show>
        <p class="lead">{session.me() || session.waits() ? `Claim this payment on ${chain.network()?.name}.` : "You can claim this payment without a wallet. Choose how to open your account."}</p>
        <Show when={first()}><ByPasskey session={session} name={`Take ${n()} with ${session.waits() ? "your" : "a"} passkey`} busy="Claiming payment…" then={take} />
          <p class="or">Or store the keys in this browser and save a recovery code.</p></Show>
        <Go of={go} name={`Take ${n()}`} busy="Claiming payment…" disabled={session.opening()} quiet={first()} />
        <Show when={byPasskey() && !first()}><p class="or">Or use a passkey to reopen your account later.</p><ByPasskey session={session} name={`Take ${n()} with a passkey`} busy="Claiming payment…" quiet then={take} /></Show>
        <Show when={!session.me() && !session.opening() && !session.hasExtension() && session.solana.found().length}><p class="or">Or sign in with your Solana wallet.</p><PickWallet session={session} quiet then={() => take("solana")} /></Show></>}</Match>
      <Match when={holds.latest && "error" in holds.latest && holds.latest.error}>{e => <><h1>This payment cannot be looked up</h1><p class="banner" role="alert">{e()}</p><p><button type="button" onClick={() => void refetch()}>Try again</button></p></>}</Match>
      <Match when={holds.latest && "n" in holds.latest && holds.latest.n === null}><h1>Nothing is at this link</h1><p class="lead">No payment found on {chain.network()?.name}. New payments appear automatically. <Show when={elsewhere()} fallback="Old links expire when a test network restarts.">{to => <button type="button" class="text" onClick={() => chain.go(to().url)}>Check {to().name}</button>}</Show></p><p><a class="button" href="#/you">Open your account</a></p></Match>
      <Match when={holds.latest}><h1>This link is empty</h1><p class="lead">Somebody has taken the payment already, or the sender took it back.</p><p><a class="button" href="#/you">Open your account</a></p></Match>
    </Switch>
    <p class="notice">Test SOL has no monetary value. <a href="#/docs/user-manual">How it works</a></p>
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
    <Show when={onPhone()} fallback={<><p class="or">Or scan with your phone’s wallet app. Set the wallet to {onDevnet(p.chain) ? "Devnet" : "the Solana network used by " + p.chain.network()?.name} first.</p><Code2D text={x().code} what="The request as a Solana Pay code" /></>}>
      <p class="or">Or open your wallet app. Set it to {onDevnet(p.chain) ? "Devnet" : "the Solana network used by " + p.chain.network()?.name} first.</p><p><a class="button" href={x().code}>Open my wallet app</a></p></Show>
    <Show when={came()}>{n => <p class="outcome" data-is="done" role="status">The recipient’s balance increased by {sol(n())}. Check your wallet for confirmation.</p>}</Show></>}</Show>;
}

/** Somebody is asked to pay from their Solana wallet into an account here. */
export function Ask(p: { chain: Chain; session: Session; at: string }) {
  const { chain, session } = p, asked = () => askedFor(p.at), [typed, setTyped] = createSignal(""), [paid, setPaid] = createSignal<{ n: bigint; signature: string }>();
  const { balance, now, refetch } = solanaBalance(chain, session), lamports = () => asked()?.lamports;
  const rent = solanaRent(chain), most = () => { const b = balance(), r = rent(); return b !== undefined && r ? payable(b, r) : undefined; };
  // The page checks for itself that somebody has the account, before anybody pays into it.
  const [there, { refetch: retry }] = createResource(() => asked() && chain.state() ? asked()!.address : undefined, async address => {
    try {
      const { account } = await verifiedAccount(chain, address32(address), chain.network()!.anchor);
      return { ok: account?.shown.nonce != null };
    } catch (e) { return { error: said(e) }; }
  });
  const enabled = () => chain.link().is === "up" && !chain.status()?.vault?.frozen;
  const go = doing(async () => {
    const network = chain.network(), link = p.at, address = asked()!.address;
    const n = toPayIn(lamports() ?? units(typed(), 9), await now(), await rentAt(chain.network()!), onDevnet(chain));
    if (!enabled() || network !== chain.network() || link !== p.at) throw new Error("Review the payment again on this network.");
    const signature = await session.payIn(address, n);
    if (network === chain.network() && link === p.at) setPaid({ n, signature });
    void refetch();
  });
  return <div class="narrow alone">
    <Switch fallback={<><h1>A request for SOL</h1><p class="empty" role="status">Looking up the account…</p></>}>
      <Match when={!asked()}><h1>This link is incomplete</h1><p class="lead">Ask the sender for the complete link.</p></Match>
      <Match when={paid()}>{x => <><h1>You paid {sol(x().n)}</h1><p class="lead">Your deposit is on Solana. A batch credits the recipient’s account. <Show when={onDevnet(chain)}><Seen chain={chain} of={x().signature} is="tx">See the transaction</Seen></Show></p></>}</Match>
      <Match when={there.latest && "error" in there.latest && there.latest.error}>{e => <><h1>Couldn’t check the account</h1><p class="banner" role="alert">{e()}</p><button type="button" onClick={() => void retry()}>Try again</button></>}</Match>
      <Match when={there.latest && "ok" in there.latest && !there.latest.ok}><h1>This account cannot receive a deposit on {chain.network()?.name}</h1><p class="lead">Ask for a link to an open payment account.</p></Match>
      <Match when={there.latest && !enabled()}><h1>A request for SOL</h1><p role="status">Payments are unavailable while the vault is closed or the network is offline.</p></Match>
      <Match when={there.latest}>
        <h1>Pay {lamports() ? sol(lamports()!) : "SOL"} to {short(asked()!.address, 4, 4)}</h1>
        <p class="lead">Check the recipient before paying from your Solana wallet.</p>
        <Facts of={[
          ["Network", chain.network()?.name],
          ["Solana² account", <code>{asked()!.address}</code>],
        ]} />
        <Show when={session.solana.outside()} fallback={<><PickWallet session={session} name={w => "Connect " + w} /><Show when={lamports()}>{n => <ByPhone chain={chain} session={session} address={asked()!.address} lamports={n()} />}</Show></>}>
          <form class="form" onInput={go.clear} onSubmit={e => { e.preventDefault(); void go.start(); }}><Connected session={session} />
            <Show when={!lamports()}><Field name="Amount" unit="SOL" value={typed()} set={setTyped} numeric help={most() !== undefined ? `Up to ${sol(most()!)}` : undefined} /></Show>
            <DevnetFirst session={session} chain={chain} />
            <Go of={go} name={lamports() ? `Pay ${sol(lamports()!)}` : "Pay"} busy="Waiting for your wallet and Solana…" /></form></Show>
      </Match>
    </Switch>
    <p class="notice">Test SOL has no monetary value. <a href="#/docs/user-manual">How it works</a></p>
  </div>;
}
