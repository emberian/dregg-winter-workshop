// SPDX-License-Identifier: AGPL-3.0-or-later
// What goes on between ledgers, on accounts that the network's own demonstration holds (`solana-squared layers`): a program's account that goes into a ledger settled on this one and comes
// home, with and without that ledger's operator, one swap in two networks, and an order from an Ethereum chain. Every value here is what the network, the ledger below or Solana answers.
import { For, type JSX, Match, Show, Switch, createResource, createSignal } from "solid-js";
import type { Chain } from "../chain";
import { base58, count, decimal, ms, size, sol, some, units } from "../format";
import { Choice, Copy, type Fact, Facts, Field, Go, Panel, doing } from "../ui";
import "./layers.css";

type Note = { what: string; ms: string; seq?: string; by?: number; count?: string; refused?: string; lost?: number; messages?: number; proved_ms?: string; proof_bytes?: string; units?: string };
type Held = { count: string; number: string; lamports?: string; told?: string | null };
type Trip = {
  id: string; address: string; alone: boolean; waiting: number; log: Note[];
  solana: { bridge: boolean } | null; here: Held | null; below: Held | null;
  shell: { number: string; child: string; program: string; left_as: string } | null;
};
type Overview = { child: { address: string; batches: string; lamports: string; waiting: number }; holder: string };
type Order = {
  id: string; intent: string; lamports: string; wei: string; to: string; payee: string; maker: string; expiry: string; now: string; record_at: string; arrived: string | null;
  record: { kind: "filled" | "expired"; at: string; payer: string; payee: string; bytes: string } | null; fund_call: string; settle_call: string | null; log: Note[];
};

/** Ask the demonstration, by way of the node that this page reads. */
async function ask<T>(chain: Chain, path: string, body?: unknown): Promise<T> {
  const r = await fetch(chain.url() + "/layers" + path, { cache: "no-store", credentials: "omit", signal: AbortSignal.timeout(180_000),
    ...(body === undefined ? {} : { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify(body) }) }).catch(() => { throw new Error("The network does not answer."); });
  const v = await r.json().catch(() => ({})) as { ok?: T; error?: string };
  if (v.ok === undefined) throw new Error(v.error ?? `The network answered ${r.status}.`);
  return v.ok;
}

export function Layers(p: { chain: Chain }) {
  // A network without the demonstration answers that there is none.
  const [there] = createResource(() => p.chain.network() && p.chain.url(), () => ask<Overview>(p.chain, "").catch(() => null));
  return <Show when={!there.loading}><Show when={there()} fallback={<Missing />}>
    {o => <><Below chain={p.chain} of={o()} /><Swaps chain={p.chain} /><Orders chain={p.chain} /></>}
  </Show></Show>;
}

const Missing = () => <Panel title="Accounts that go further down" note="A network can settle on Solana² the way Solana² settles on Solana, and an account can go down into it and come home. This network does not run that demonstration.">
  <p class="fine">Run a network that does on your own machine, then enter http://127.0.0.1:18902 on the <a href="#/node">Node</a> page:</p>
  <pre>solana-squared localnet up --dir my-network --program solana_squared_sbf.so --layers crossing_counter.so</pre>
</Panel>;

const Log = <N extends { ms: string }>(p: { of: readonly N[]; say: (n: N) => [JSX.Element, JSX.Element?] }) => <Show when={p.of.length}><ol class="log"><For each={[...p.of].reverse()}>{n => {
  const [text, more] = p.say(n);
  return <li><span>{text}</span><time>{ms(Number(n.ms))}</time><Show when={more}><small>{more}</small></Show></li>;
}}</For></ol></Show>;

// --- An account in a ledger below ---

const batch = (n: Note) => <>{n.seq && <a href={"#/ledger/" + n.seq}>Batch {n.seq}</a>}{n.proof_bytes && <>, with a proof of {size(Number(n.proof_bytes))} made in {ms(Number(n.proved_ms))}</>}</>;
const told = (n: Note): [JSX.Element, JSX.Element?] => {
  switch (n.what) {
    case "arrive": return ["Made on Solana, counted to 3 there, and sent to Solana²"];
    case "down": return ["Went down into the child network", batch(n)];
    case "count": return [`Counted by ${n.by} in the child network, to ${n.count}`, "Run at once by the child's operator. It settles with the next batch."];
    case "touch": return n.refused ? ["Solana² refused to count it", "The program does not own what is at the address there."] : ["Counted by 1 on Solana²", batch(n)];
    case "vanish": return ["You stopped using the child's operator", n.lost ? `${n.lost === 1 ? "One message that it" : `${n.lost} messages that it`} had run and not settled did not happen.` : "Everything it had run was settled."];
    case "home": return ["Came home to Solana²", batch(n)];
    case "escape": return ["Came home without the child's operator", batch(n)];
    default: return [n.what];
  }
};

function Below(p: { chain: Chain; of: Overview }) {
  const [trip, setTrip] = createSignal<Trip>();
  const step = (what: string, body: unknown = {}) => doing(async () => { setTrip(await ask<Trip>(p.chain, `/trips/${trip()!.id}/${what}`, body)); });
  const begin = doing(async () => { setTrip(await ask<Trip>(p.chain, "/trips", {})); });
  const down = step("down"), act = step("count", { by: 5 }), touch = step("touch"), home = step("home"), vanish = step("vanish");
  // One thing at a time: each depends on where the last one left the account.
  const busy = () => [begin, down, act, touch, home, vanish].some(d => d.state().is === "busy");
  return <>
    <h2 class="section">Into a network below</h2>
    <p class="lead">A network can settle on Solana² the way Solana² settles on Solana. An account goes down into it with one signature, keeps its address, and leaves a shell behind. While the shell is there, nobody can use the address or put another account at it.</p>
    <Panel title="A counter that travels" note="The account belongs to a small Solana program that counts, and the same program runs on all three layers. This demonstration's server holds the counter's key, so your wallet is not used.">
      <Show when={trip()} fallback={<Go of={begin} name="Send a counter from Solana" busy="Sending it to Solana²…" />}>{t => <>
        <ul class="layers" aria-label="Where the counter is">
          <li data-is={t().solana?.bridge ? "shell" : ""}><h3>Solana</h3><p>{t().solana?.bridge ? "Held by the vault. The counter is further down." : "Nothing at the address."}</p></li>
          <li data-is={t().here ? "account" : t().shell ? "shell" : ""}><h3>Solana²</h3>
            <Show when={t().here} fallback={<p>A shell, departure {t().shell?.number}. The counter is in the child network.</p>}>{h => <><strong>{h().count}</strong><p>The counter, departure {h().number}</p></>}</Show></li>
          <li data-is={t().below ? "account" : ""}><h3>Child network</h3>
            <Show when={t().below} fallback={<p>The counter is not here.</p>}>{b => <><strong>{b().told ?? b().count}</strong><p>{b().told && b().told !== b().count ? `The operator's word. The last settled batch has ${b().count}.` : `The counter, departure ${b().number}, settled`}</p></>}</Show></li>
        </ul>
        <div class="steps">
          <Switch>
            <Match when={t().below}>
              <Show when={!t().alone}><Go of={act} name="Count by 5 down there" disabled={busy()} /></Show>
              <Go of={home} name={t().alone ? "Bring it home without the operator" : "Bring it home"} quiet={!t().alone} busy={t().alone ? "Making the batch from Solana²'s own record…" : "Settling and coming home…"} disabled={busy()} />
              <Go of={touch} name="Try to count it on Solana²" quiet disabled={busy()} />
              <Show when={!t().alone}><Go of={vanish} name="Pretend the operator is gone" quiet disabled={busy()} /></Show>
            </Match>
            <Match when={t().here}>
              <Go of={down} name="Send it down" busy="Proving the child's batch…" disabled={busy()} />
              <Go of={touch} name="Count by 1 here" quiet disabled={busy()} />
              <Go of={begin} name="Start again" quiet disabled={busy()} />
            </Match>
          </Switch>
        </div>
        <Show when={t().alone && t().below}><p class="note">From here on nothing is asked of the child's operator. What it had run and not settled has not happened. Every node of Solana² keeps the child network's whole state, because each settlement carries the child's messages. So the holder signs the way home, and anybody can make the batch that does it.</p></Show>
        <Facts of={[["Address, the same on every layer", <Copy text={base58(t().address)} what="the counter's address" />],
          ...(t().shell ? [["The shell remembers", <>program <Copy text={base58(t().shell!.program)} what="the program" />, contents <Copy text={t().shell!.left_as} what="the digest that it left with" /></>] as Fact] : [])]} />
        <Log of={t().log} say={told} />
      </>}</Show>
    </Panel>
    <p class="fine">The child network has settled {count(BigInt(p.of.child.batches))} batches here so far and holds {sol(p.of.child.lamports)}. It can never pay out more than that, whatever it proves. If Solana²'s own operator were gone, the vault on Solana has an instruction by which anybody brings an account out of the last settled state, and it follows accounts further down. That an account is always in exactly one place is <a href="https://github.com/emberian/dregg-winter-workshop/blob/main/panzk/lean/PanZk/Zkvm/AccountHomes.lean" target="_blank" rel="noopener">proved in Lean</a>.</p>
  </>;
}

// --- One swap in two networks ---

type Statement = { number: string; digest: string; signers: number; stake: number; of: number };
type SwapNote = { what: "lock" | "confirm" | "early" | "late" | "record" | "accept" | "two" | "convicted" | "split" | "take"; network: 0 | 1; ms: string; who?: string; outcome?: "commit" | "fail"; refused?: string; statement?: Statement; case?: string; stake?: number; of?: number; culprits?: string[] };
type Swap = { id: string; next: "lock" | "confirm" | "decide" | "endorse" | "take" | "done"; step: string; deadline: string; log: SwapNote[]; networks: { vault: string; batches: number; stakers: [string, number][]; holds: [string, string]; locked: string | null }[] };
type How = "both" | "walks_away" | "lies";

const NETWORK = ["Ticket network", "Coin network"], THING = ["ticket", "coin"];
const NEXT: Record<Swap["next"], string> = { lock: "Lock what each side gives", confirm: "Show each network that the other is locked", decide: "Have each network say what it is for", endorse: "Have each accept what both are for", take: "Pay out", done: "" };
const said_ = (n: SwapNote): [JSX.Element, JSX.Element?] => {
  const by = NETWORK[n.network]!, receipt = n.statement && <>Statement {n.statement.number} of the {by.toLowerCase()}, <Copy text={n.statement.digest} what="the statement's digest" />, signed by {n.statement.signers} stakers with all of its stake</>;
  switch (n.what) {
    case "lock": return [`${n.who} locked ${n.network ? "600 coins" : "the ticket"} under the swap's own key`, receipt];
    case "confirm": return [`${by}: confirmed, having seen both locked`, receipt];
    case "early": return ["Calling it off early was refused", "Before the deadline Bo may still lock his coins."];
    case "late": return [`${by}: the deadline has passed and nothing was accepted`, receipt];
    case "record": return [n.outcome === "commit" ? `${by} is for the swap` : `${by} is for calling it off`, receipt];
    case "accept": return [n.outcome === "commit" ? `${by} accepted that the swap goes through` : `${by} accepted that the swap is off`, receipt];
    case "two": return ["All stakers of the ticket network lied", n.refused];
    case "convicted": return [`The two signatures convict ${n.culprits?.length} stakers with ${n.stake} of ${n.of} of the stake`, <>Anybody who has both statements can show it: {n.culprits?.map(k => <><Copy text={base58(k)} what="the staker" /> </>)}</>];
    case "split": return ["Showing that the swap went through pays nobody", "The coin network accepted that it is off, and an account pays only when both accepted the same."];
    case "take": return [n.outcome === "commit" ? `${n.who} took ${n.network ? "the 600 coins" : "the ticket"}` : `${n.who} has ${n.network ? "the 600 coins" : "the ticket"} back`, receipt];
  }
};

function Swaps(p: { chain: Chain }) {
  const [swap, setSwap] = createSignal<Swap>(), [how, setHow] = createSignal<How>("both");
  const begin = doing(async () => { setSwap(await ask<Swap>(p.chain, "/swaps", { how: how() })); });
  const next = doing(async () => { setSwap(await ask<Swap>(p.chain, `/swaps/${swap()!.id}/next`, {})); });
  return <>
    <h2 class="section">One swap in two networks</h2>
    <p class="lead">Alice has a ticket in one network, and Bo has coins in another. The two networks have no parent in common, no bridge between them and no shared operator. Either both sides of the swap happen or neither does.</p>
    <Panel title="Alice's ticket for Bo's coins" note="Each visitor gets two small networks of their own, with four stakers each. They run inside this demonstration's server and settle nowhere, but every batch, signature and check in them is the one that a real network makes. A swap between two real networks needs networks whose stakers certify what they settle, and none runs yet.">
      <Show when={swap()} fallback={<div class="form">
        <Choice<How> name="What happens" value={how()} set={setHow} of={[["both", "Both keep their word"], ["walks_away", "Bo walks away"], ["lies", "One network lies"]]} />
        <p class="fine">{how() === "both" ? "Both lock, and both are paid." : how() === "walks_away" ? "Alice locks her ticket and Bo never locks his coins. After the deadline anybody can have the swap called off, and Alice has her ticket back." : "All stakers of the ticket network sign that they are for the swap, and also that they let its deadline pass."}</p>
        <Go of={begin} name="Start" busy="Making two networks…" /></div>}>{s => <>
        <ul class="layers two" aria-label="Who has what"><For each={s().networks}>{(n, i) => <li data-is={n.locked && n.locked !== "0" ? "account" : "shell"}><h3>{NETWORK[i()]}</h3>
          <p>Alice: {some(Number(n.holds[0]), THING[i()]!)}</p><p>Bo: {some(Number(n.holds[1]), THING[i()]!)}</p>
          <p>{n.locked && n.locked !== "0" ? `Locked in the swap: ${some(Number(n.locked), THING[i()]!)}` : "Nothing locked"}</p></li>}</For></ul>
        <div class="steps">
          <Show when={s().next !== "done"}><Go of={next} name={NEXT[s().next]} /></Show>
          <Go of={doing(async () => { setSwap(undefined); })} name="Start another" quiet />
        </div>
        <Log of={s().log} say={said_} />
      </>}</Show>
    </Panel>
    <p class="fine">Each network writes what it is for, and then that it accepts what both are for. An account pays only when both accepted the same. So it is enough that one of them is honest: no two accounts can be paid by different outcomes. A network that says two things has signed the proof against itself, and more than a third of its stake can be punished. The price is that both networks have to answer, unless one was caught. With four networks of which three decide, one may be gone, and then three have to be honest. This is <a href="https://github.com/emberian/dregg-winter-workshop/blob/main/panzk/lean/PanZk/Zkvm/CrossInstanceAtomicCommit.lean" target="_blank" rel="noopener">proved in Lean</a>.</p>
  </>;
}

// --- Orders from Ethereum ---

const time = (s: string) => new Date(Number(s) * 1000).toLocaleTimeString();
const did = (n: Note): [JSX.Element, JSX.Element?] => {
  const asked = n.what === "fill" ? "Fill" : "Expire";
  return n.refused ? [`${asked}: refused by the vault program`, <>Solana says <code>{n.refused.replace(/^sendTransaction: | \(-?\d+\)$/g, "")}</code></>] : [`${asked}: recorded on Solana`, `${count(Number(n.units))} compute units`];
};

function Orders(p: { chain: Chain }) {
  const [order, setOrder] = createSignal<Order>(), [amount, setAmount] = createSignal("0.05"), [seconds, setSeconds] = createSignal("600");
  const make = doing(async () => {
    const n = units(amount(), 9), s = Number(seconds());
    if (!n || n < 1_000_000n || n > 100_000_000n) throw new Error("Enter an amount from 0.001 to 0.1 SOL.");
    if (!Number.isInteger(s) || s < 3 || s > 86_400) throw new Error("Enter a time from 3 seconds to a day.");
    setOrder(await ask<Order>(p.chain, "/orders", { lamports: Number(n), seconds: s }));
  });
  /** The deposit is in one of the next batches. */
  const arrives = async () => {
    for (let i = 0; i < 20; i++) {
      const o = order();
      if (o?.record?.kind !== "filled" || o.arrived) return;
      await new Promise(r => setTimeout(r, 1500));
      const now = await ask<Order>(p.chain, "/orders/" + o.id).catch(() => undefined);
      if (now && order()?.id === now.id) setOrder(now);
    }
  };
  const close = (what: string) => doing(async () => { setOrder(await ask<Order>(p.chain, `/orders/${order()!.id}/${what}`, {})); void arrives(); });
  const fill = close("fill"), expire = close("expire"), look = doing(async () => { setOrder(await ask<Order>(p.chain, "/orders/" + order()!.id)); });
  const facts = (o: Order): Fact[] => [
    ["Asks for", <>{sol(o.lamports)} in <Copy text={base58(o.to)} what="the account" /> on Solana²</>],
    ["Pays", <>{decimal(BigInt(o.wei), 18)} ETH to whoever fills it, here 0x<Copy text={o.payee} what="the payee" /></>],
    ["Paid back to", <>0x<Copy text={o.maker} what="the maker" />, the maker's made-up address, if nobody fills it</>],
    ["Can be filled until", <>{time(o.expiry)} by Solana's clock, which said {time(o.now)}</>],
    ["Record", o.record ? <>{o.record.kind} at {time(o.record.at)}, by <Copy text={base58(o.record.payer)} what="who wrote it" /></> : "none yet", o.record ? "good" : "quiet"],
    ["The record's address", <Copy text={base58(o.record_at)} what="the record's address" />, "quiet"],
    ["Arrived on Solana²", o.arrived ? sol(o.arrived) : "nothing yet", o.arrived ? "good" : "quiet"]];
  return <>
    <h2 class="section">Orders from Ethereum</h2>
    <p class="lead">Somebody locks ETH in an escrow on Ethereum and asks for SOL on Solana². Whoever makes that deposit fills the order, and the vault program writes one permanent record of it. The escrow pays by the record alone: to the filler if it says filled, back to the maker if it says expired.</p>
    <Panel title="An order" note="The deposit and the record are real on this network's Solana. No Ethereum chain is attached, so nothing is locked or paid there. You see the exact calls that the escrow contract would get. The demonstration pays for the deposit and takes it back about half a minute later.">
      <Show when={order()} fallback={<div class="form">
        <div class="pair"><Field name="Amount asked for" unit="SOL" value={amount()} set={setAmount} numeric /><Field name="Time to fill it" unit="seconds" value={seconds()} set={setSeconds} numeric help="Take a few seconds to see one expire." /></div>
        <Go of={make} name="Make an order" /></div>}>{o => <>
        <Facts of={facts(o())} />
        <div class="steps">
          <Go of={fill} name={o().record ? "Try to fill it again" : "Fill it"} quiet={o().record !== null} />
          <Go of={expire} name={o().record ? "Try to expire it" : "Record that it expired"} quiet />
          <Go of={look} name="Look again" quiet />
          <Go of={doing(async () => { setOrder(undefined); })} name="Make another" quiet />
        </div>
        <Log of={o().log} say={did} />
        <details><summary>The calls to the escrow on Ethereum</summary>
          <h3>fund(), by the maker with {decimal(BigInt(o().wei), 18)} ETH</h3><pre>0x{o().fund_call}</pre>
          <h3>settle(), by anybody</h3>
          <Show when={o().settle_call} fallback={<p class="empty">There is no such call before Solana has the record.</p>}><pre>0x{o().settle_call}</pre></Show>
        </details>
      </>}</Show>
    </Panel>
    <p class="fine">The escrow never refunds by Ethereum's clock, so a refund and a fill cannot race. The price of that: the ETH stays locked until the record is known on Ethereum. No escrow is deployed. As it is written, whoever deploys one lists signers who vouch for records, and if enough of them lie or disappear, the ETH goes astray or stays locked. <a href="https://github.com/emberian/dregg-winter-workshop/blob/main/dreggference/lean/Dreggference/Evm/OrderEscrow.lean" target="_blank" rel="noopener">The escrow's bytecode</a> is proved in Lean to pay once, and only by such a record. <a href="https://github.com/emberian/dregg-winter-workshop/blob/main/panzk/lean/PanZk/Zkvm/SolanaSquaredBook/OrderFill.lean" target="_blank" rel="noopener">The rules of the record</a> are proved there too, and the vault program is tested against them.</p>
  </>;
}
