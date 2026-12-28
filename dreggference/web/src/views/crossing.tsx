// SPDX-License-Identifier: AGPL-3.0-or-later
// One account, one life that moves: SOL between Solana and the ledger, what is on its way home, and where an account is now.
import { For, Match, Show, Switch, createSignal } from "solid-js";
import type { Crossing as Where, TokenSource } from "../../wallet-ext/src/ledger";
import { Solana } from "../../wallet-ext/src/node";
import { acceptsTokenAccounts } from "../../wallet-ext/src/programs";
import type { Chain } from "../chain";
import { base58, count, decimal, money, size, sol, units } from "../format";
import { PAYMENT_FEE, mostOut } from "../lib/own_account";
import type { Session } from "../session";
import { Copy, CopyButton, Facts, Field, Go, Outcome, Panel, Rows, bad, doing, good, type Fact } from "../ui";
import { Activity } from "./cash";
import type { BridgedMint } from "../../wallet-ext/src/wallet";
import { linkTo, onDevnet } from "./links";
import { depositFloor, payable, rentAt, solanaRent, toPayIn } from "./outside";
import { WayOut } from "./way_out";

export function Crossing(p: { chain: Chain; session: Session }) {
  const { session } = p, asset = () => p.chain.state()?.of?.asset ?? null, vault = () => p.chain.status()?.vault;
  const [amount, setAmount] = createSignal("");
  const lamports = () => { const n = units(amount(), 9); if (!n) throw new Error("Enter an amount of SOL above zero."); return n; };
  // A deposit leaves on Solana its fee, the rent of its record and what an address holds at the least. The form says how much that lets through, and not the program's number for an error.
  const rent = solanaRent(p.chain), most = () => { const s = solana(), r = rent(); return s && r ? payable(BigInt(s.balance), r) : undefined; };
  // A transfer to this address need not produce a batch here. Check the balance on Solana at the click.
  const refresh = doing(session.refresh);
  const deposit = doing(async () => {
    const net = p.chain.network()!, wallet = session.ledger(), amount = lamports();
    const [balance, cost] = await Promise.all([new Solana(net.rpc, net.sequencer).balance(session.me()!.address), rentAt(net)]);
    if (wallet !== session.ledger()) throw new Error("Wallet or network changed. Check the deposit again.");
    return session.act(x => x.deposit(toPayIn(amount, balance, cost, onDevnet(p.chain))));
  });
  const withdraw = doing(async () => {
    const n = lamports(), a = account();
    if (a && n > mostOut(BigInt(a.lamports))) throw new Error(`You can withdraw up to ${sol(mostOut(BigInt(a.lamports)))}. The fee is ${sol(PAYMENT_FEE)}.`);
    return session.act(x => x.withdraw(n));
  });
  const wallet = doing(() => session.start("new"));
  const open = doing(async () => session.act(x => x.open()));
  const account = () => good(session.view()?.account), none = () => session.view()?.account === null, solana = () => good(session.view()?.solana);
  const tokens = () => {
    const n = p.chain.network();
    return n && acceptsTokenAccounts(n) ? n.bridgedMints ?? [] : [];
  };
  const connected = () => session.me() && !session.elsewhere();
  return <>
    <h1>{tokens().length ? "Move SOL and tokens" : "Move SOL"}</h1>
    <Show when={connected()}>
      <div class="bridge">
        <Panel title="On Solana" side={<Go of={refresh} name="Refresh balance" busy="Reading…" quiet />}>
          <p class="amount">{solana() ? sol(solana()!.balance) : "–"}</p>
          <Facts of={[["Address", <Copy text={session.me()!.address} what="your address" />], ["Vault", vault() ? <a href="#/network/vault">{count(vault()!.seq)} batches settled</a> : "–", "quiet"]]} />
          <Show when={bad(session.view()?.solana)}>{e => <p class="outcome" data-is="failed">{e()}</p>}</Show>
        </Panel>
        <div class="moves">
          <Field name="Amount" unit="SOL" value={amount()} set={v => { setAmount(v); deposit.clear(); withdraw.clear(); }} numeric placeholder="0" />
          <Go of={deposit} name="Deposit to Solana²" busy="Depositing…" disabled={none() && p.chain.network()?.solana === null} />
          <Show when={most() !== undefined}>
            <Show when={most()! > 0n} fallback={
              <p class="fine">This address has {sol(solana()!.balance)} on Solana, which is too little for a deposit — Solana needs more than {sol(depositFloor(rent()!))} for its fee, deposit record, and account minimum. <Show when={onDevnet(p.chain)} fallback={<>Send more test SOL to this address on Solana first.</>}>Get Devnet SOL from <a href="https://faucet.solana.com" target="_blank" rel="noopener">faucet.solana.com</a> (or with <code>solana airdrop</code>) and send it to the address on the left.</Show></p>
            }>
              <p class="fine">You can deposit up to {sol(most()!)}. The rest of the balance on Solana covers its fee and deposit record.</p>
            </Show>
          </Show>
          <Go of={withdraw} name="Withdraw to Solana" busy="Withdrawing…" quiet disabled={!account()} />
          <Show when={mostOut(BigInt(account()?.lamports ?? 0)) || undefined}>{n => <p class="fine"><button type="button" class="text" onClick={() => { setAmount(decimal(n(), 9).replaceAll(",", "")); withdraw.clear(); deposit.clear(); }}>Withdraw it all</button>, {sol(n())} after the fee.</p>}</Show>
          <WayOut session={session} into="account" />
        </div>
        <Panel title="On Solana²">
          <Switch fallback={<p class="empty" role="status">Reading account…</p>}>
            <Match when={bad(session.view()?.account)}>{e => <p class="outcome" data-is="failed">{e()}</p>}</Match>
            <Match when={account()}>{a => <>
              <p class="amount">{sol(a().lamports)}</p>
              <Facts of={[
                ...(a().tokens === "0" ? [] : [["Tokens", money(a().asset, a().tokens, asset())] as Fact]),
                ["Kind", a().plain ? "Solana account, used by messages" : a().held ? "Solana account of a program" : a().mine ? "public account under your key" : "under somebody else's key: pay nothing into it", a().plain || a().held || a().mine ? "quiet" : "bad"],
                ["Shown by", <a href={"#/network/batch/" + a().seq}>batch {a().seq}</a>, "quiet"]]} />
            </>}</Match>
            <Match when={none()}>
              <p class="amount">No account yet</p>
              <Go of={open} name="Open a public account" quiet />
              <p class="fine">Open a public account before trading. <Show when={p.chain.network()?.solana}>If you bring SOL without opening one, it becomes a Solana account here, which calls the network's programs. Your address has room for one of the two.</Show></p>
            </Match>
          </Switch>
        </Panel>
      </div>
      <Show when={account()?.mine && p.chain.network()?.oneTime && p.chain.network()?.proved && !p.chain.network()?.escape?.direct}>
        <For each={p.chain.network()?.bridgedMints}>{mint => <TokenMove mint={mint} chain={p.chain} session={session} />}</For>
      </Show>
      <Show when={account()?.mine && tokens().length}>
        <Panel title="Deposit bridged tokens" note="This moves the whole account to Solana², including tokens that arrive before the transaction runs. You pay SOL for fees and rent. The vault controls the account on Solana until it returns.">
          <Rows each={tokens()} by={m => [p.chain.network()?.vault, session.me()?.address, m.mint, m.decimals].join("/")}>{m => {
            const [source, setSource] = createSignal<TokenSource>();
            const check = doing(async () => {
              setSource(undefined); move.clear();
              const wallet = session.ledger(), net = p.chain.network()!, owner = session.me()!.publicKey;
              const { tokenSource } = await import("../frozen-token");
              const from = await tokenSource(net, owner, m.mint);
              if (wallet !== session.ledger()) throw new Error("Wallet or network changed. Check the balance again.");
              if (!from.amount) throw new Error("Your associated token account is empty.");
              setSource(from);
            });
            const move = doing(async () => {
              const from = source();
              if (!from) throw new Error("Check your balance first.");
              const wallet = session.ledger(), { crossToken } = await import("../frozen-token");
              if (wallet !== session.ledger()) throw new Error("Wallet or network changed. Check the deposit again.");
              try {
                await session.actEntry(x => x.depositToken(m.mint, from, crossToken), true);
                return "Deposited " + decimal(from.amount, m.decimals) + " tokens.";
              } finally { setSource(undefined); }
            });
            return <div class="form">
              <Facts of={[["Mint", <Copy text={base58(m.mint)} what="mint address" head={10} tail={10} />]]} />
              <Go of={check} name="Check token balance" busy="Reading Solana…" disabled={move.state().is === "busy"} quiet />
              <Show when={source()} fallback={<Outcome of={move} />}>{from => <>
                <Facts of={[["Token account", <Copy text={base58(from().ata)} what="token account" />]]} />
                <Go of={move} name={"Deposit all " + decimal(from().amount, m.decimals) + " tokens"} busy="Depositing tokens…" />
              </>}</Show>
            </div>;
          }}</Rows>
        </Panel>
      </Show>
      <Show when={session.view()?.exits.length}><Panel title="Withdrawals to Solana">
        <ul class="exits"><Rows each={session.view()!.exits} by={x => x.id}>{x => { const claim = doing(async () => { await session.act(l => l.claim(x.id)); }); return <li>
          <strong>{x.token ? decimal(BigInt(x.token.amount), x.token.decimals) + " SPL · " + base58(x.token.mint) : sol(x.lamports)}</strong>
          <span class="quiet">{x.claimed ? "Paid out on Solana" : x.settled ? "Settled, and ready to be paid out" : <>Solana has not settled <a href={"#/network/batch/" + x.seq}>batch {x.seq}</a> yet</>}</span>
          <Show when={x.settled && !x.claimed}><Show when={x.ofNote}><small>This came from a private note. Claiming it publicly links your address with the recipient’s address on Solana. The recipient or anyone else can claim it instead.</small></Show><Go of={claim} name={x.ofNote ? "Claim with my address visible" : "Pay it out"} quiet={x.ofNote} /></Show></li>; }}</Rows></ul>
      </Panel></Show>
    </Show>
    <div class="columns">
      <Show when={!connected()}>
        <Panel title="Deposit or withdraw" side={<a href="#/network/moves">Recent transfers</a>}>
          <p class="note">Move test SOL between your Solana and Solana² accounts on {p.chain.network()?.name}. Check both balances before choosing a direction.</p>
          <Show when={!session.me() && !session.opening()} fallback={<p class="empty" role="status">{session.elsewhere() ? "Your wallet is on another network." : "Opening wallet…"}</p>}>
            <Go of={wallet} name="Open a wallet" busy="Making your keys…" />
          </Show>
        </Panel>
      </Show>
      <Lookup session={session} />
      <Show when={connected()}><Activity session={session} /></Show>
    </div>
  </>;
}

function TokenMove(p: { mint: BridgedMint; chain: Chain; session: Session }) {
  const b = p.mint, [amount, setAmount] = createSignal(""), [to, setTo] = createSignal(""), [link, setLink] = createSignal("");
  const available = () => {
    const a = good(p.session.view()?.account);
    return a?.asset === b.asset ? BigInt(a.tokens) : 0n;
  };
  const read = () => {
    const n = units(amount(), b.decimals);
    if (!n) throw new Error("Enter a positive token amount.");
    return n;
  };
  const deposit = doing(() => p.session.act(l => l.depositTokens(b, read())));
  const withdraw = doing(() => p.session.act(l => l.withdrawTokens(b, read(), to())));
  const send = doing(async () => {
    setLink("");
    const entry = await p.session.actEntry(l => l.give(PAYMENT_FEE, [b.asset, String(read())]), true);
    if (entry.link) setLink(linkTo(p.chain, entry.link.seed));
  });
  return <Panel title="SPL tokens">
    <Facts of={[["Mint", <Copy text={base58(b.mint)} what="the mint" />], ["On Solana²", <strong>{decimal(available(), b.decimals)} SPL</strong>]]} />
    <Field name="Token amount" value={amount()} set={v => { setAmount(v); deposit.clear(); send.clear(); withdraw.clear(); }} numeric placeholder="0" />
    <Go of={deposit} name="Deposit tokens" busy="Depositing…" />
    <p class="fine">Deposit from the associated token account of your Solana address. You need SOL there for fees and rent.</p>
    <Go of={send} name="Make a token link" disabled={!available()} busy="Making the link…" quiet />
    <p class="fine">Anyone with the link can take the tokens and 0.000005 SOL for their withdrawal fee. Sending costs another 0.000005 SOL.</p>
    <Show when={link()}>{url => <CopyButton name="Copy token link" text={url()} />}</Show>
    <Field name="Solana recipient" value={to()} set={v => { setTo(v); withdraw.clear(); }} placeholder={p.session.me()?.address ?? ""} />
    <p class="fine">Enter the owner’s address, or leave it blank for your own. The recipient needs an associated token account for this mint.</p>
    <Go of={withdraw} name="Withdraw tokens" disabled={!available()} busy="Withdrawing…" quiet />
  </Panel>;
}

/** Where an account is, as each side says it. */
function Lookup(p: { session: Session }) {
  const [address, setAddress] = createSignal(""), [found, setFound] = createSignal<Where>();
  const look = doing(async () => {
    setFound(undefined);
    const query = address().trim();
    if (!query) throw new Error("Enter a Solana address to look up.");
    const result = await p.session.crossing(query);
    if (address().trim() === query) setFound(result);
  });
  const facts = (w: Where): Fact[] => [
    ["Solana", w.solana ? <>{sol(w.solana.lamports)}, {size(w.solana.bytes)}, program <Copy text={base58(w.solana.owner)} what="the program" /></> : "No account", w.solana ? undefined : "quiet"],
    ["Solana shell", w.shell ? <>{w.shell.phase}, departure {w.shell.number}, program <Copy text={base58(w.shell.owner)} what="the program" /></> : "No crossing recorded", w.shell ? undefined : "quiet"],
    ["Solana²", w.ledger ? <>{sol(w.ledger.lamports)}{w.ledger.held ? `, ${size(w.ledger.held.data.length / 2)} of data, departure ${w.ledger.held.number}` : w.ledger.nonce !== null ? " in a public account under a key" : ""}, by <a href={"#/network/batch/" + w.ledger.seq}>batch {w.ledger.seq}</a></> : "No account", w.ledger ? undefined : "quiet"]] as Fact[];
  return <Panel title="Look up an account" note="Compare balances for the same address on both networks. No wallet required.">
    <form class="form" onSubmit={e => { e.preventDefault(); void look.start(); }}>
      <Field name="Address" value={address()} set={v => { setAddress(v); setFound(undefined); look.clear(); }} placeholder="Solana address" />
      <Go of={look} name="Look up address" busy="Checking both networks…" quiet />
    </form>
    <Show when={found()}>{w => <div class="found" aria-live="polite">
      <p class="where">{w().where}</p>
      <Facts of={facts(w())} />
      <Show when={w().ledger}><a href={"#/network/account/" + address().trim()}>View account history</a></Show>
      <Show when={w().shell}><p class="fine">When a program account crosses to Solana², its shell on Solana records the move.</p></Show>
    </div>}</Show>
  </Panel>;
}
