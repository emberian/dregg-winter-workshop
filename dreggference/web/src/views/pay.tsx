// SPDX-License-Identifier: AGPL-3.0-or-later
// A network whose batches Solana checks by a proof: an account under one-time keys, test SOL, a payment to whoever gets a link, and SOL out to any
// Solana address. What each of them did is followed until Solana has settled it.
import { For, type JSX, Match, Show, Switch, createResource, createSignal } from "solid-js";
import type { Entry } from "../../wallet-ext/src/ledger";
import { type Chain, asked, checker } from "../chain";
import { ago, base58, count, decimal, dial, plainly, sol, some, units } from "../format";
import type { Session } from "../session";
import { Choice, Copy, type Fact, Facts, Field, Go, Panel, Plate, bad, doing, good } from "../ui";

type Way = "link" | "address" | "faucet";
/** Lamports an update of an account costs whoever pays, and the least that an address Solana has never seen can hold. */
const FEE = 5_000n, LEAST_NEW = 890_880n;
/** What a batch takes to be checked on Solana, measured on Devnet. */
const MINUTES = 2.25;
export const linkTo = (seed: string) => location.origin + location.pathname + "#/take/" + seed;

export function Pay(p: { chain: Chain; session: Session }) {
  const { chain, session } = p, [way, setWay] = createSignal<Way>("link");
  const account = () => good(session.view()?.account), solana = () => good(session.view()?.solana), light = () => good(chain.light());
  return <>
    <h1>Accounts and payments that Solana checks by proof</h1>
    <p class="lead">Solana² is a small ledger beside Solana. You hold an account here and pay from it in seconds. Every few payments make a batch, and Solana takes a batch
      only when its own program has checked a proof that the batch keeps the rules. You can take your SOL back to Solana when its batch has settled.</p>
    <dl class="plates">
      <Plate name="Your SOL here" value={account() ? dial(BigInt(account()!.lamports), 9) : undefined} note={session.me() ? account() ? "test SOL, as batch " + account()!.seq + " has it" : "no account yet" : "connect a wallet"} />
      <Plate name="Your SOL on Solana" value={solana() ? dial(BigInt(solana()!.balance), 9) : undefined} note="Devnet" />
      <Plate name="Last batch" value={light() ? count(BigInt(light()!.seq)) : undefined} tone={bad(chain.light()) ? "bad" : undefined} note={bad(chain.light()) ?? (light() ? `checked here in ${light()!.ms.toFixed(1)} ms` : "none certified yet")} />
      <Plate name="Settled on Solana" value={chain.status()?.vault?.seq ? "to " + count(chain.status()!.vault!.seq - 1) : undefined} note={waiting(chain)} />
    </dl>
    <div class="columns">
      <div class="stack wide">
        <Switch>
          <Match when={!session.me()}><Panel title="Begin" note="Open a wallet, get an account with some test SOL, and pay somebody. You need nothing but this page. If you have the Solana² Cipherclerk extension, it is used instead.">
            <Begin session={session} chain={chain} /></Panel></Match>
          <Match when={session.elsewhere()}><Panel title="Your wallet"><p class="empty">The wallet is on another network.</p></Panel></Match>
          <Match when={bad(session.view()?.account)}>{e => <Panel title="Your account"><p class="outcome" data-is="failed" role="alert">{e()}</p></Panel>}</Match>
          <Match when={session.view()?.account === null}><Open session={session} /></Match>
          <Match when={account() && !account()!.mine}><Panel title="Your account"><p class="outcome" data-is="failed" role="alert">Somebody else made an account at your address, under their key. Pay nothing into it. A new wallet has a new address.</p></Panel></Match>
          <Match when={account()}><Panel title="Pay">
            <Choice name="What to do" of={[["link", "Pay by a link"], ["address", "Pay to a Solana address"], ["faucet", "Test SOL"]]} value={way()} set={setWay} />
            <Switch>
              <Match when={way() === "link"}><Give session={session} /></Match>
              <Match when={way() === "address"}><Leave session={session} /></Match>
              <Match when={way() === "faucet"}><Faucet session={session} chain={chain} /></Match>
            </Switch>
          </Panel></Match>
        </Switch>
        <Links session={session} />
        <Exits chain={chain} session={session} />
        <Did chain={chain} session={session} />
      </div>
      <Trust chain={chain} />
    </div>
  </>;
}

function waiting(chain: Chain): string {
  const v = chain.status()?.vault, n = Number(chain.state()?.batches ?? 0) - (v?.seq ?? 0);
  return !v ? "Solana not seen yet" : n > 0 ? `${some(n, "batch", "batches")} waiting, about ${minutes(n)}` : "nothing waits";
}
const minutes = (batches: number) => { const m = Math.ceil(batches * MINUTES); return m === 1 ? "a minute" : m + " minutes"; };

function Begin(p: { chain: Chain; session: Session }) {
  const go = doing(p.session.connect);
  return <Go of={go} name="Open a wallet" busy="In the wallet…" disabled={!p.chain.network()} />;
}

function Open(p: { session: Session }) {
  const go = doing(async () => {
    await p.session.act(x => x.open());
    return p.session.act(x => x.faucet());
  });
  return <Panel title="Open an account" note="An account here is at your Solana address, under one-time keys that your wallet made. The faucet then gives you test SOL. It takes about ten seconds.">
    <Go of={go} name="Open it and get test SOL" busy="Opening it, then waiting for Solana…" /></Panel>;
}

interface Offer { lamports: string; above: string; left_today: number }
function Faucet(p: { chain: Chain; session: Session }) {
  const [offer] = createResource(() => p.chain.status() && p.chain.url(), () => asked<Offer>(p.chain.node(), "/faucet").catch(() => null));
  const go = doing(async () => p.session.act(x => x.faucet()));
  return <div class="form">
    <Show when={offer()} fallback={<p class="empty">The faucet does not answer.</p>}>{o => <>
      <p class="quote">It gives {sol(o().lamports)} to your account here, and {sol(o().above)} to your address on Solana Devnet, for fees there. Once an account.</p>
      <Go of={go} name="Get test SOL" busy="Waiting for Solana…" disabled={o().left_today === 0} />
      <p class="fine">{o().left_today === 0 ? "It has paid all it may today." : `It can pay ${some(o().left_today, "more account", "more accounts")} today.`} Test SOL is worth nothing.</p>
    </>}</Show>
  </div>;
}

/** An amount that the account has with its fee. */
function amountOf(session: Session, text: string): bigint {
  const n = units(text, 9), has = BigInt(good(session.view()?.account)?.lamports ?? 0);
  if (!n) throw new Error("Enter an amount of SOL above zero.");
  if (n + FEE > has) throw new Error(`Your account has ${sol(has)}, and the fee is ${sol(FEE)}.`);
  return n;
}

function Give(p: { session: Session }) {
  const [amount, setAmount] = createSignal("0.005");
  const go = doing(async () => { const n = amountOf(p.session, amount()); return p.session.act(x => x.give(n)); });
  return <div class="form">
    <div class="pair"><Field name="Amount" unit="SOL" value={amount()} set={setAmount} numeric /></div>
    <Go of={go} name="Make the payment" busy="In the wallet, then in a batch…" />
    <p class="fine">You get a link to send. Whoever opens it takes the SOL into their own account, which is made for them if they have none. Until somebody has, you can take it back.</p>
  </div>;
}

function Leave(p: { session: Session }) {
  const [amount, setAmount] = createSignal("0.002"), [to, setTo] = createSignal("");
  const go = doing(async () => {
    const n = amountOf(p.session, amount());
    if (n < LEAST_NEW) throw new Error(`An address on Solana holds ${sol(LEAST_NEW)} or more.`);
    return p.session.act(x => x.withdraw(n, to()));
  });
  return <div class="form">
    <div class="pair"><Field name="Amount" unit="SOL" value={amount()} set={setAmount} numeric /><Field name="To the Solana address" value={to()} set={setTo} placeholder="Yours, unless you name another" /></div>
    <Go of={go} name="Send to Solana" busy="In the wallet, then in a batch…" />
    <p class="fine">When Solana has settled the batch, claim the SOL below: that is a transaction on Devnet, which your wallet signs and pays for.</p>
  </div>;
}

function Links(p: { session: Session }) {
  return <Show when={p.session.view()?.links.length}><Panel title="Payments by a link">
    <ul class="exits"><For each={p.session.view()!.links}>{x => {
      const back = doing(async () => p.session.act(l => l.take(x.seed)));
      return <li><strong>{sol(x.lamports)}</strong><Show when={!x.taken} fallback={<span class="quiet">taken</span>}>
        <span class="waits">waits for whoever has</span><Copy text={linkTo(x.seed)} what="the link" head={34} tail={6} /><Go of={back} name="Take it back" quiet /></Show></li>;
    }}</For></ul>
    <p class="fine">A link is money: whoever has it can take it. Send it to one person, and not in public.</p>
  </Panel></Show>;
}

/** Where a batch is on its way to being settled. */
function Track(p: { chain: Chain; seq: string; children?: JSX.Element }) {
  const v = () => p.chain.status()?.vault?.seq ?? 0, seq = () => Number(p.seq), settled = () => v() > seq();
  return <ol class="track"><li data-done="">certified in <a href={"#/ledger/" + p.seq}>batch {p.seq}</a></li>
    <li data-done={settled() ? "" : undefined}>{settled() ? "settled on Solana" : `Solana checks its proof: about ${minutes(seq() - v() + 1)}`}</li>{p.children}</ol>;
}

function Exits(p: { chain: Chain; session: Session }) {
  return <Show when={p.session.view()?.exits.length}><Panel title="On the way to Solana">
    <ul class="exits"><For each={p.session.view()!.exits}>{x => {
      const claim = doing(async () => { await p.session.act(l => l.claim(x.id)); });
      return <li><strong>{sol(x.lamports)}</strong><Track chain={p.chain} seq={x.seq}><li data-done={x.claimed ? "" : undefined}>claimed</li></Track>
        <Show when={x.settled && !x.claimed}><Go of={claim} name="Claim" busy="Waiting for Solana…" /></Show></li>;
    }}</For></ul>
  </Panel></Show>;
}

/** A signature of Devnet in what the wallet says of a thing it did. */
const signed = (e: Entry) => e.detail.match(/[1-9A-HJ-NP-Za-km-z]{80,90}/)?.[0];
export const onDevnet = (chain: Chain) => chain.network()?.rpc.includes("devnet") === true;
export const Seen = (p: { chain: Chain; of: string; is: "tx" | "address"; children: JSX.Element }) =>
  <Show when={onDevnet(p.chain)} fallback={p.children}><a href={`https://explorer.solana.com/${p.is}/${p.of}?cluster=devnet`} target="_blank" rel="noopener">{p.children}</a></Show>;

function Did(p: { chain: Chain; session: Session }) {
  return <Show when={p.session.view()?.activity.length}><Panel title="What you did">
    <ul class="log"><For each={p.session.view()!.activity.slice(0, 12)}>{e => <li data-is={e.status}>
      <strong>{e.title}</strong><span>{e.status === "working" ? "under way" : ago(e.at)}</span>
      <p>{plainly(e.detail, null)} <Show when={signed(e)}>{s => <Seen chain={p.chain} of={s()} is="tx">See it on Solana</Seen>}</Show></p>
      <Show when={e.status === "done" && e.seq !== undefined && !e.detail.startsWith("Solana paid")}><Track chain={p.chain} seq={e.seq!} /></Show></li>}</For></ul>
  </Panel></Show>;
}

/** What a visitor should know before they believe any of this. */
export function Trust(p: { chain: Chain }) {
  const n = () => p.chain.network()!, vault = () => p.chain.status()?.vault;
  const [committee] = createResource(() => p.chain.network()?.anchor, async a => (await checker()).call<{ committeeSize: number; quorum: number }>({ anchor: { anchor: a } }));
  return <div class="stack">
    <Panel title="What this is"><p class="note">An experiment on Solana's Devnet, run by one operator. The SOL is test SOL and worth nothing. The network may stop or begin again at any time, and then what you hold here is gone.</p>
      <Facts of={[["Vault", <Seen chain={p.chain} of={base58(n().vault)} is="address">{base58(n().vault).slice(0, 12)}…</Seen>], ["Program", <Seen chain={p.chain} of={base58(n().bridge)} is="address">{base58(n().bridge).slice(0, 12)}…</Seen>],
        ...(vault() ? [["In the vault", decimal(BigInt(vault()!.held_lamports), 9) + " SOL"]] as Fact[] : [])]} /></Panel>
    <Panel title="What Solana checks"><ul class="plain">
      <li>For every batch, a proof of 80 bits that it keeps the ledger's rules: each payment signed by the key of the account that pays, no SOL made or lost, deposits taken in their order.</li>
      <li>That {committee() ? `${committee()!.quorum} of the committee's ${committee()!.committeeSize} keys` : "a quorum of the committee"} signed it.</li>
      <li>That an exit is one of a settled batch, and is paid once.</li>
    </ul></Panel>
    <Panel title="What you take on trust"><ul class="plain">
      <li>All the committee's keys are one operator's, so its signatures are one party's word. Only that word says that a batch's data can be had by everybody.</li>
      <li>The operator picks what goes into a batch and when. It can leave a payment out, and it can stop.</li>
      <li>The operator can replace the vault's program on Solana, and by that take what the vault holds.</li>
      <li>This page and the wallet in it come from the operator too. The wallet's keys are in this browser alone: clear its data and they are gone.</li>
    </ul></Panel>
    <Panel title="What everybody sees"><p class="note">All of it. Accounts, amounts and who paid whom are public here. Nothing on this network is shielded.</p></Panel>
  </div>;
}

/** Somebody was sent a link. */
export function Take(p: { chain: Chain; session: Session; seed: string }) {
  const { chain, session } = p, ok = () => /^[0-9a-f]{64}$/.test(p.seed);
  const [holds, { refetch }] = createResource(() => ok() && chain.state() ? { seed: p.seed, batches: chain.state()!.batches } : undefined, ({ seed }) => session.payment(seed).then(n => ({ n }), e => ({ error: (e as Error).message })));
  const there = () => { const h = holds.latest; return h && "n" in h && h.n !== null && h.n !== "0" ? h.n : undefined; };
  const [taken, setTaken] = createSignal<string>();
  const go = doing(async () => {
    const n = there();
    if (!session.me()) await session.connect();
    await session.act(x => x.take(p.seed));
    setTaken(n); void refetch();
  });
  return <>
    <h1>{taken() ? "It is yours" : "Somebody sent you test SOL"}</h1>
    <div class="columns">
      <Panel title={taken() ? "Taken" : "The payment"} class="wide"><Switch fallback={<p class="empty">Looking for it on the ledger…</p>}>
        <Match when={!ok()}><p class="outcome" data-is="failed">This link is cut short. Ask for it again.</p></Match>
        <Match when={taken()}>{n => <><p class="amount">{sol(n())}</p><p class="empty">It is in your account. <a href="#/pay">Pay somebody, or send it on to Solana</a>.</p></>}</Match>
        <Match when={there()}>{n => <><p class="amount">{sol(n())}</p>
          <Go of={go} name="Take it" busy="In the wallet, then in a batch…" />
          <p class="fine">{session.me() ? "It goes into your account here." : "You need nothing but this page: it opens a wallet here first, and then an account."} Your wallet asks you before it signs.</p></>}</Match>
        <Match when={holds.latest && "error" in holds.latest && holds.latest.error}>{e => <p class="outcome" data-is="failed">{e()}</p>}</Match>
        <Match when={holds.latest}><p class="empty">Nothing is in this link. Somebody has taken it, or it is not in a batch yet.</p></Match>
      </Switch></Panel>
      <Trust chain={chain} />
    </div>
  </>;
}
