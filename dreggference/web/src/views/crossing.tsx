// SPDX-License-Identifier: AGPL-3.0-or-later
// One account, one life that moves: SOL between Solana and the ledger, what is on its way home, and where an account is now.
import { Match, Show, Switch, createSignal } from "solid-js";
import type { Crossing as Where } from "../../wallet-ext/src/ledger";
import type { Chain } from "../chain";
import { base58, count, money, size, sol, units } from "../format";
import type { Session } from "../session";
import { Copy, Facts, Field, Go, Panel, Rows, bad, doing, good, type Fact } from "../ui";
import { Activity } from "./cash";

export function Crossing(p: { chain: Chain; session: Session; embedded?: boolean }) {
  const { session } = p, asset = () => p.chain.state()?.of?.asset ?? null, vault = () => p.chain.status()?.vault;
  const [amount, setAmount] = createSignal("1");
  const lamports = () => { const n = units(amount(), 9); if (!n) throw new Error("Enter an amount of SOL above zero."); return n; };
  const deposit = doing(async () => session.act(x => x.deposit(lamports()))), withdraw = doing(async () => session.act(x => x.withdraw(lamports())));
  const wallet = doing(() => session.start("new"));
  const open = doing(async () => session.act(x => x.open()));
  const account = () => good(session.view()?.account), none = () => session.view()?.account === null, solana = () => good(session.view()?.solana);
  return <>
    <Show when={p.embedded} fallback={<h1>Move SOL between Solana and here</h1>}><h2 class="part">Move SOL between Solana and here</h2></Show>
    <Show when={session.me() && !session.elsewhere()} fallback={<Panel title="Your account"><p class="empty">Open a wallet to move SOL. You can look up any account below without one.</p><Show when={!session.me() && !session.opening()}><Go of={wallet} name="Open a wallet" busy="Making your keys…" /></Show></Panel>}>
      <div class="bridge">
        <Panel title="On Solana">
          <p class="amount">{solana() ? sol(solana()!.balance) : "–"}</p>
          <Facts of={[["Address", <Copy text={session.me()!.address} what="your address" />], ["Vault", vault() ? `${count(vault()!.seq)} batches settled` : "–", "quiet"]]} />
          <Show when={bad(session.view()?.solana)}>{e => <p class="outcome" data-is="failed">{e()}</p>}</Show>
        </Panel>
        <div class="moves">
          <Field name="Amount" unit="SOL" value={amount()} set={setAmount} numeric />
          <Go of={deposit} name="Bring here" disabled={none() && p.chain.network()?.solana === null} />
          <Go of={withdraw} name="Take to Solana" quiet disabled={!account()} />
        </div>
        <Panel title="On Solana²">
          <Switch>
            <Match when={bad(session.view()?.account)}>{e => <p class="outcome" data-is="failed">{e()}</p>}</Match>
            <Match when={account()}>{a => <>
              <p class="amount">{sol(a().lamports)}</p>
              <Facts of={[
                ...(a().tokens === "0" ? [] : [["Tokens", money(a().asset, a().tokens, asset())] as Fact]),
                ["Kind", a().plain ? "Solana account, used by messages" : a().held ? "Solana account of a program" : a().mine ? "public account under your key" : "under somebody else's key: pay nothing into it", a().plain || a().held || a().mine ? "quiet" : "bad"],
                ["Shown by", <a href={"#/ledger/" + a().seq}>batch {a().seq}</a>, "quiet"]]} />
            </>}</Match>
            <Match when={none()}>
              <p class="amount">Nothing yet</p>
              <Go of={open} name="Open a public account" quiet />
              <p class="fine">A public account places orders. <Show when={p.chain.network()?.solana}>If you bring SOL without opening one, it becomes a Solana account here, which calls the network's programs. Your address has room for one of the two.</Show></p>
            </Match>
          </Switch>
        </Panel>
      </div>
      <Show when={session.view()?.exits.length}><Panel title="On the way to Solana">
        <ul class="exits"><Rows each={session.view()!.exits} by={x => x.id}>{x => { const claim = doing(async () => { await session.act(l => l.claim(x.id)); }); return <li>
          <strong>{sol(x.lamports)}</strong>
          <span class="quiet">{x.claimed ? "Paid out on Solana" : x.settled ? "Settled, and ready to be paid out" : <>Solana has not settled <a href={"#/ledger/" + x.seq}>batch {x.seq}</a> yet</>}</span>
          <Show when={x.settled && !x.claimed}><Show when={x.ofNote}><small>A private note paid this. If you have it paid out, your wallet signs for that on Solana, and everybody there sees your address beside the one that is paid. Anybody else can ask instead, and whoever is paid can too.</small></Show><Go of={claim} name={x.ofNote ? "Pay it out, and be seen beside it" : "Pay it out"} quiet={x.ofNote} /></Show></li>; }}</Rows></ul>
      </Panel></Show>
    </Show>
    <div class="columns"><Lookup chain={p.chain} session={session} /><Activity session={session} /></div>
  </>;
}

/** Where an account is, as each side says it. */
function Lookup(p: { chain: Chain; session: Session }) {
  const [address, setAddress] = createSignal(""), [found, setFound] = createSignal<Where>();
  const look = doing(async () => { setFound(undefined); setFound(await p.session.crossing(address().trim())); });
  const facts = (w: Where): Fact[] => [
    ["Solana", w.solana ? <>{sol(w.solana.lamports)}, {size(w.solana.bytes)}, program <Copy text={base58(w.solana.owner)} what="the program" /></> : "nothing at the address", w.solana ? undefined : "quiet"],
    ["Its shell", w.shell ? <>{w.shell.phase}, departure {w.shell.number}, program <Copy text={base58(w.shell.owner)} what="the program" /></> : "it has never left", w.shell ? undefined : "quiet"],
    ["Solana²", w.ledger ? <>{sol(w.ledger.lamports)}{w.ledger.held ? `, ${size(w.ledger.held.data.length / 2)} of data, departure ${w.ledger.held.number}` : w.ledger.nonce !== null ? " in a public account under a key" : ""}, by <a href={"#/ledger/" + w.ledger.seq}>batch {w.ledger.seq}</a></> : "nothing at the address", w.ledger ? undefined : "quiet"]] as Fact[];
  return <Panel title="Where is an account?" note="An account that crossed is on one side at a time, and its shell on Solana marks the place it left. Any address can also have SOL of its own on both sides: those are two balances.">
    <div class="form"><Field name="Address" value={address()} set={setAddress} placeholder="Any Solana address" /><Go of={look} name="Look" quiet /></div>
    <Show when={found()}>{w => <div class="found"><p class="where">{w().where}</p><Facts of={facts(w())} /></div>}</Show>
  </Panel>;
}
