// SPDX-License-Identifier: AGPL-3.0-or-later
// A wallet of three devices (`wallet-ext/src/port.ts`), of which the wallet in this browser is one: an account under the key of a program that lets one device pay a
// little, two pay more and all three pay anything, to one address on Solana. Here somebody opens one, signs its turns and hands them on. The one-key account is the wallet's
// own and stays what the other pages work with.
import { For, type JSX, Match, Show, Switch, createResource, createSignal } from "solid-js";
import { FEE, type Kept, NEEDS, type Outcome, type Standing, TURNS, type Tier, allowance, readTurnText, termsOf, walletText } from "../../wallet-ext/src/port";
import type { Chain } from "../chain";
import { base58, count, said, short, sol, some, units } from "../format";
import { appEnabled } from "../lib/action_outcome";
import { objectHref } from "../objects";
import type { Session } from "../session";
import { Choice, Copy, CopyButton, type Fact, Facts, Field, Go, Panel, doing } from "../ui";

type Here = { chain: Chain; session: Session };
const batches = (n: bigint | string) => some(Number(n), "batch", "batches");
const href = (k: Kept) => objectHref({ kind: "devices", address: k.address, of: k });
const amount = (text: string, what: string): bigint => { const n = units(text, 9); if (n === undefined || n <= 0n) throw new Error(`Enter ${what} in SOL.`); return n; };
const whole = (text: string, what: string): bigint => { if (!/^[1-9][0-9]{0,8}$/.test(text.trim())) throw new Error(`Enter ${what} as a number of batches.`); return BigInt(text.trim()); };

/** What came of signing a turn here: a batch has it, or it goes on to the next device as text. */
function Came(p: { of: Outcome | undefined; payee: string }) {
  const waits = () => p.of && !p.of.done ? p.of : undefined, done = () => p.of?.done ? p.of : undefined;
  return <>
    <Show when={done()}>{d => <p class="outcome" data-is="done" role="status">
      Batch {count(d().seq)} has the turn. {d().paid === "0" ? "Nothing left the wallet." : <>{sol(d().paid)} is on its way to <span class="mono">{short(p.payee, 6, 6)}</span>, which Solana pays when it has settled that batch.</>}
    </p>}</Show>
    <Show when={waits()}>{w => <div class="form" role="status">
      <p>{some(w().have, "device has", "devices have")} signed, of the {w().need} that this takes, for the batch of slot {w().slot}. Give this text to {w().need - w().have === 1 ? "one more device" : "the other two devices, one after the other"}. It is the turn with its {w().have === 1 ? "signature" : "signatures"}.</p>
      <textarea readonly rows={4} class="mono" aria-label="The turn, for the next device" value={w().text} onFocus={e => e.currentTarget.select()} />
      <div class="actions"><CopyButton text={w().text} name="Copy the turn" primary /><small>{count(w().text.length)} characters</small></div>
      <p class="fine">Whoever reads it sees the wallet’s terms and what this turn pays. A turn that is changed in it is signed by nobody.</p>
    </div>}</Show>
  </>;
}

/** A turn that another device began, as text: this one signs it, or sends it when all have. */
function Round(p: Here & { then?: () => void }) {
  const { session } = p, [text, setText] = createSignal(""), [came, setCame] = createSignal<Outcome>(), [payee, setPayee] = createSignal("");
  const run = (send: boolean) => doing(async () => {
    setCame(undefined);
    setPayee(base58(readTurnText(text()).wallet.terms.payee));
    const o = send ? await session.devices().send(text()) : await session.devices().cosign(text());
    await session.keptWallets();
    setCame(o); if (o.done) setText("");
    p.then?.();
  });
  const sign = run(false), send = run(true);
  return <Panel title="A turn from another device" note="Paste the text that the device before you copied. Your wallet shows what the turn does before it signs.">
    <form class="form" onInput={() => { sign.clear(); send.clear(); }} onSubmit={e => e.preventDefault()}>
      <Field name="The turn" value={text()} set={setText} area placeholder="solana2-turn-of-three:…" />
      <p class="fine">If your signature is the last that the turn needs, the node makes its proof and the turn is sent. The proof has nothing in it that the devices did not sign, and the node that makes it reads the wallet’s terms and what it has paid.</p>
      <Go of={sign} name="Read and sign" busy="Waiting for your wallet…" disabled={!text().trim()} />
      <Go of={send} name="Send a turn that all have signed" busy="Waiting for its batch…" quiet disabled={!text().trim()} />
    </form>
    <Came of={came()} payee={payee()} />
  </Panel>;
}

/** What a wallet of this kind does and does not do, in the words of its program. */
function Limits(p: { of?: Kept | undefined; spent?: string | undefined }) {
  const left = () => p.of && p.spent !== undefined ? sol(BigInt(p.of.terms.drawdown) - BigInt(p.spent)) : undefined;
  return <ul class="fine">
    <li>It pays one address on Solana, which is fixed when it is opened, and nobody else.</li>
    <li>Its terms never change. No device is replaced and nobody recovers one. Whoever replaces a device has all three pay everything to the address, and opens another wallet with the new key.</li>
    <li>If one device is lost, the other two still pay, {left() ? <>at most {left()} more in all</> : "up to the last of the caps"}. What the wallet holds beyond that stays in it for good.</li>
    <li>If the network stops for good and its vault on Solana is closed, all three devices together take out what is here, to the address that it pays, by <a href="#/you/escape">Frozen exit</a>. A network whose program on Solana is older than that has no such way out: there, and with a device lost, keep here only what you would pay out in time.</li>
    <li>A window and a freeze are counted in batches of the ledger, one slot a batch, and not in time.</li>
    <li>A turn is signed for one batch. If that batch is made without it, the devices sign it again. Each device has {count(TURNS)} one-time keys for a wallet and uses one for each turn that it signs, also for one that missed its batch. When they are used up nothing more leaves the wallet.</li>
    <li>A device is this browser’s wallet together with its list of what it signed. A recovery code brings the wallet back and not the list, and without the list the device signs nothing.</li>
  </ul>;
}

/** One wallet, on its account’s page: how it stands, and its turns. */
export function DeviceWallet(p: Here & { address: string }) {
  const { chain, session } = p;
  const [got, { refetch }] = createResource(() => session.me() && chain.network() ? [p.address, chain.state()?.batches, session.wallets().length].join(" ") : undefined,
    async (): Promise<Standing | { error: string }> => { try { return await session.devices().standing(p.address); } catch (e) { return { error: said(e) }; } });
  const s = () => { const v = got.latest; return v && !("error" in v) ? v : undefined; };
  const trouble = () => { const v = got.latest; return v && "error" in v ? v.error : undefined; };
  const again = () => { void session.keptWallets(); void refetch(); };
  const [tier, setTier] = createSignal<Tier>("hot"), [sum, setSum] = createSignal(""), [ahead, setAhead] = createSignal("0"), [came, setCame] = createSignal<Outcome>(), [froze, setFroze] = createSignal<Outcome>();
  const [state, setState] = createSignal(""), [inSum, setInSum] = createSignal("");
  const begin = (of: () => Tier, lamports: () => bigint, set: (o: Outcome | undefined) => void) => doing(async () => {
    set(undefined);
    const later = ahead().trim() === "0" || ahead().trim() === "" ? 0n : whole(ahead(), "how many batches later");
    const o = await session.devices().begin(p.address, of(), lamports(), later);
    set(o); if (o.done) setSum("");
    again();
  });
  const pay = begin(tier, () => amount(sum(), "an amount"), setCame), freeze = begin(() => "freeze", () => 0n, setFroze), thaw = begin(() => "thaw", () => 0n, setFroze);
  const read = doing(async () => { await session.devices().add(state()); setState(""); again(); return "This browser has the wallet’s state again."; });
  const payIn = doing(async () => { await session.payIn(p.address, amount(inSum(), "an amount")); setInSum(""); return "Solana has the payment. It is in the wallet when a batch has taken it in."; });
  const make = doing(async () => { await session.devices().make(p.address); again(); return "The opening is sent. The account is there with its batch."; });
  const forget = doing(async () => { await session.devices().forget(p.address); await session.keptWallets(); location.hash = "#/you/devices"; });
  return <Show when={session.me()} fallback={<p class="empty"><a href="#/you">Open your wallet</a> to act as a device of this wallet.</p>}>
    <Show when={trouble()}>{why => <><p class="banner" role="alert">{why()} <button type="button" class="text" onClick={again}>Try again</button></p>
      <Show when={/^No account is at this wallet/.test(why())}><Go of={make} name="Send its opening again" busy="Sending…" quiet /></Show></>}</Show>
    <Show when={s()} fallback={<Show when={!trouble()}><p class="empty" role="status">Reading the wallet…</p></Show>}>{st => {
      const k = () => st().kept, t = () => k().terms, o = () => k().opening, slot = () => BigInt(st().slot), may = () => allowance(t(), o(), slot());
      const frozen = () => may().frozen, mine = () => st().place !== null, payee = () => base58(t().payee);
      const most = (): bigint => { const m = tier() === "hot" ? may().hot : tier() === "standard" ? may().standard : BigInt(st().lamports); const cap = m < BigInt(st().lamports) ? m : BigInt(st().lamports); return cap > FEE ? cap - FEE : 0n; };
      return <>
        <Panel title="How it stands" side={<button type="button" onClick={again}>Read again</button>}>
          <Facts of={[
            ["Holds", sol(st().lamports)],
            ["This browser", mine() ? `Device ${st().place! + 1} of 3` : "Keeps the terms, and is none of the devices", mine() ? undefined : "quiet"],
            ["Pays", <Copy text={payee()} what="the address on Solana that the wallet pays" />],
            ["One device pays now", frozen() ? "Nothing: it is frozen" : sol(may().hot) + " with the fee"],
            ["Two devices pay now", frozen() ? "Nothing: it is frozen" : sol(may().standard) + " with the fee"],
            ["One or two have paid", `${sol(o().spent)} of the ${sol(t().drawdown)} that they ever pay`],
            ["Freeze", frozen() ? `Frozen up to slot ${o().frozenUntil}, ${batches(BigInt(o().frozenUntil) - slot())} from now` : "Not frozen", frozen() ? "bad" : undefined],
            ["Turns", `Count ${st().nonce}. ${mine() ? `This device has ${count(BigInt(st().left))} of its ${count(TURNS)} one-time keys left` : `Each device has ${count(TURNS)} one-time keys`}`],
            ["The ledger", `makes the batch of slot ${st().slot} now`],
            ...(k().next ? [["Signed here", `A turn for slot ${k().next!.slot}, as count ${k().next!.nonce}, which the account does not show. ${BigInt(k().next!.slot) >= slot() ? "Its batch is still being made, or the other devices have it." : st().behind ? "The last batch is not certified yet." : "It missed its batch. Begun again, it takes each device’s next one-time key."}`, "quiet"]] as Fact[] : []),
          ] as Fact[]} />
        </Panel>
        <Show when={!st().current}>
          <Panel title="Another device has moved the wallet">
            <p>The account commits to a state that this browser does not have: a turn was made without it. It signs nothing from a state that is not the account’s. A device that took part has the state. Copy the wallet’s text there and paste it here.</p>
            <form class="form" onInput={read.clear} onSubmit={e => e.preventDefault()}>
              <Field name="The wallet’s text" value={state()} set={setState} area placeholder="solana2-wallet-of-three:…" />
              <Go of={read} name="Read it" busy="Checking it against the account…" disabled={!state().trim()} />
            </form>
          </Panel>
        </Show>
        <Show when={mine() && st().current}>
          <Panel title="Pay the wallet’s address" note={<>Everything that leaves goes to <span class="mono">{short(payee(), 6, 6)}</span> on Solana.</>}>
            <form class="form" onInput={pay.clear} onSubmit={e => e.preventDefault()}>
              <Choice name="Who signs" of={[["hot", "One device"], ["standard", "Two devices"], ["cold", "All three"]] as const} value={tier() === "freeze" || tier() === "thaw" ? "hot" : tier() as "hot" | "standard" | "cold"} set={setTier} />
              <Field name="It pays" numeric unit="SOL" value={sum()} set={setSum} help={<>
                {tier() === "cold" ? "All three pay any amount, also while the wallet is frozen." : frozen() ? "The wallet is frozen. Until it ends only all three pay." : `At most ${sol(most())} now, beside the fee of ${sol(FEE)}.`}{" "}
                <button type="button" class="text" onClick={() => setSum(sol(most()).replace(" SOL", ""))}>Use the most</button></>} />
              <Field name="Batches after the one that is made now" numeric value={ahead()} set={setAhead}
                help="A turn is good in one batch. 0 is the batch that the ledger makes now. Where other devices have to sign and the network makes batches all the time, name a later one. A network that makes a batch only when somebody sends something does not come to a later one by itself." />
              <p class="fine">{NEEDS[tier()] === 1 ? "Your signature is all that this takes" : `This takes ${NEEDS[tier()]} devices. Yours signs first, and you hand the turn on as text`}. When the last has signed, the node of {chain.network()?.name} makes the turn’s proof. The proof has nothing in it that the devices did not sign, and that node reads the wallet’s terms and what it has paid.</p>
              <Go of={pay} name="Sign the payment" busy="Waiting for your wallet…" disabled={!sum().trim()} />
            </form>
            <Came of={came()} payee={payee()} />
          </Panel>
          <Panel title={frozen() ? "End the freeze" : "Freeze"}>
            <Show when={frozen()} fallback={<>
              <p>One device stops the payments of one and of two devices for {batches(t().freezeFor)}. Nobody freezes again while that lasts. All three still pay, and all three end it.</p>
              <Go of={freeze} name={`Freeze for ${batches(t().freezeFor)}`} busy="Waiting for your wallet…" quiet />
            </>}>
              <p>It ends by itself at slot {o().frozenUntil}. Before that all three devices end it: yours signs first, and the turn goes round.</p>
              <Go of={thaw} name="End the freeze" busy="Waiting for your wallet…" quiet />
            </Show>
            <Came of={froze()} payee={payee()} />
          </Panel>
        </Show>
        <Show when={mine()}><Round chain={chain} session={session} then={again} /></Show>
        <Panel title="Money comes in from Solana" note="No turn of this wallet takes anything in, so no account of the ledger pays into it. A deposit from Solana does.">
          <form class="form" onInput={payIn.clear} onSubmit={e => e.preventDefault()}>
            <Field name="Pay in" numeric unit="SOL" value={inSum()} set={setInSum} />
            <Go of={payIn} name="Pay in from the connected Solana wallet" busy="Waiting for Solana…" quiet disabled={!inSum().trim()} />
            <p class="fine">Or pay in from <a href="#/you/crossing">Move SOL</a> to this account’s address.</p>
          </form>
        </Panel>
        <Panel title="For the other devices" note="The terms, and the state as this browser has it. A device that has it keeps the wallet, and one that fell behind catches up.">
          <div class="actions"><CopyButton text={walletText(k())} name="Copy the wallet’s text" /></div>
          <p class="fine">Nothing in it is secret, and nothing in it signs. Whoever has it sees what the wallet is, what it holds and what it has paid.</p>
        </Panel>
        <Panel title="What it does and does not do">
          <Limits of={k()} spent={o().spent} />
          <details class="chapter"><summary>The three devices</summary>
            <Facts of={t().devices.map((d, i) => [`Device ${i + 1}${st().place === i ? ", this browser" : ""}`, <Copy text={d} what={"the key of device " + (i + 1)} head={10} tail={8} />] as Fact)} />
            <Facts of={[["Account key", <Copy text={k().key} what="the account's key" head={10} tail={8} />], ["Terms end with", <Copy text={t().charter} what="the number that makes this wallet's address its own" head={10} tail={8} />]]} />
          </details>
          <Go of={forget} name="Take it off this browser’s list" quiet />
        </Panel>
      </>;
    }}</Show>
  </Show>;
}

/** The wallets of three devices that this browser keeps, and the way to a new one. */
export function DeviceWallets(p: Here) {
  const { chain, session } = p;
  const [key, setKey] = createSignal(""), [name, setName] = createSignal(""), [keys, setKeys] = createSignal<[string, string, string]>(["", "", ""]);
  const [payee, setPayee] = createSignal(""), [perTx, setPerTx] = createSignal(""), [hot, setHot] = createSignal(""), [standard, setStandard] = createSignal(""), [drawdown, setDrawdown] = createSignal("");
  const [window_, setWindow] = createSignal("100"), [freezeFor, setFreezeFor] = createSignal("1000"), [text, setText] = createSignal("");
  const make = doing(async () => { const made = await session.devices().device(); setKey(made); if (!keys()[0]) setKeys([made, keys()[1], keys()[2]]); });
  const setOne = (i: number, v: string) => setKeys(keys().map((k, at) => at === i ? v : k) as [string, string, string]);
  const open = doing(async () => {
    const terms = termsOf(keys(), payee(), { window: whole(window_(), "the window"), freezeFor: whole(freezeFor(), "the freeze"), perTx: amount(perTx(), "what one device pays at once"),
      hot: amount(hot(), "what one device pays in a window"), standard: amount(standard(), "what two devices pay in a window"), drawdown: amount(drawdown(), "what one or two devices ever pay") });
    const kept = await session.devices().open(terms, name());
    await session.keptWallets();
    location.hash = href(kept);
  });
  const add = doing(async () => { const s = await session.devices().add(text()); await session.keptWallets(); setText(""); location.hash = href(s.kept); });
  const lead: JSX.Element = <p class="lead">An account that three devices hold together: one of them pays a little, two pay more, all three pay anything, and one freezes it. It pays one address on Solana. Your account with its one key stays as it is.</p>;
  return <div class="narrow">
    <h1>Wallets of three devices</h1>
    {lead}
    <Switch>
      <Match when={!chain.network()}><p class="empty" role="status">Connecting…</p></Match>
      <Match when={!appEnabled(chain, "programCalls")}><p class="banner">{chain.network()?.name} takes no such wallets: its vault on Solana does not check the proofs of programs.</p></Match>
      <Match when={!session.me()}><p class="empty"><a href="#/you">Open your wallet</a> first. It is one of the three devices.</p></Match>
      <Match when={session.me()}>
        <Panel title="Kept in this browser">
          <Show when={session.wallets().length} fallback={<p class="empty">None yet.</p>}>
            <ul class="relations"><For each={session.wallets()}>{k =>
              <li><a href={href(k)}>{k.name || "Wallet of three devices"}</a><small class="mono">{short(base58(k.address), 6, 6)}, pays {short(base58(k.terms.payee), 5, 5)}</small></li>}</For></ul>
          </Show>
        </Panel>
        <Panel title="1. This browser as a device" note="Each device makes a key and gives it to whoever opens the wallet. A key is for one wallet.">
          <Go of={make} name="Make a device key" busy="Making a thousand one-time keys…" quiet />
          <Show when={key()}><p><Copy text={key()} what="this device's key" head={16} tail={12} /></p>
            <p class="fine">The key is public. What signs with it stays in your wallet, with a list of what it signed. Keep this browser’s wallet: a recovery code does not bring the list back.</p></Show>
        </Panel>
        <Panel title="2. Open a wallet" note="One device opens it with the keys of all three. The terms are for good.">
          <form class="form" onInput={open.clear} onSubmit={e => e.preventDefault()}>
            <Field name="Name, for this browser" value={name()} set={setName} />
            <For each={[0, 1, 2]}>{i => <Field name={`Key of device ${i + 1}`} value={keys()[i]!} set={v => setOne(i, v)} placeholder="64 letters and digits" />}</For>
            <Field name="It pays this address on Solana" value={payee()} set={setPayee} placeholder="A Solana address" help="Every payment of the wallet goes here, and it cannot be changed. Use an address whose key you hold apart from the three devices." />
            <Field name="One device, at once" numeric unit="SOL" value={perTx()} set={setPerTx} />
            <Field name="One device, in a window" numeric unit="SOL" value={hot()} set={setHot} />
            <Field name="Two devices, in a window" numeric unit="SOL" value={standard()} set={setStandard} />
            <Field name="One or two devices, ever" numeric unit="SOL" value={drawdown()} set={setDrawdown} help="Deposits do not bring this back. Past it only all three pay." />
            <Field name="A window, in batches" numeric value={window_()} set={setWindow} help="The ledger counts batches and not time. Four payments of one or two devices fit a window." />
            <Field name="A freeze, in batches" numeric value={freezeFor()} set={setFreezeFor} />
            <Limits />
            <Go of={open} name="Open the wallet" busy="Opening it…" />
          </form>
        </Panel>
        <Panel title="3. Keep a wallet that another device opened" note="Whoever opened it copies the wallet’s text on its page. Paste it here.">
          <form class="form" onInput={add.clear} onSubmit={e => e.preventDefault()}>
            <Field name="The wallet’s text" value={text()} set={setText} area placeholder="solana2-wallet-of-three:…" />
            <Go of={add} name="Keep it" busy="Checking its account…" disabled={!text().trim()} />
          </form>
        </Panel>
        <Round chain={chain} session={session} />
      </Match>
    </Switch>
  </div>;
}
