// SPDX-License-Identifier: AGPL-3.0-or-later
// What goes on between ledgers, on accounts that the network's own demonstration holds (`solana-squared layers`): a program's account that goes into a ledger settled on this one and comes
// home, with and without that ledger's operator, one swap in two networks, and an order from an Ethereum chain. Every value here is what the network, the ledger below or Solana answers.
import { For, type JSX, Match, Show, Switch, createSignal, onCleanup } from "solid-js";
import type { Chain } from "../chain";
import { base58, count, decimal, ms, short, size, sol, some, units } from "../format";
import { Choice, Copy, type Fact, Facts, Field, Go, Panel, TheoremChip, doing } from "../ui";
import { directory } from "../objects";
import "./layers.css";

type Note = { what: string; ms: string; seq?: string; by?: number; count?: string; refused?: string; lost?: number; messages?: number; proved_ms?: string; proof_bytes?: string; units?: string };
type Held = { count: string; number: string; lamports?: string; told?: string | null };
type Trip = {
  id: string; address: string; alone: boolean; waiting: number; log: Note[];
  solana: { bridge: boolean } | null; here: Held | null; below: Held | null;
  shell: { number: string; child: string; program: string; left_as: string } | null;
};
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
  const objects = directory(p.chain);
  const child = () => objects.all().find(t => t.kind === "child");
  return <Show when={child()} fallback={<p class="empty" role="status">
    {objects.loading() ? "Reading the child ledger…" : "Child ledger unavailable."} <a href="#/network/node">Check node</a>
  </p>}>{t => <>
    <Facts of={[["State commitment", <Copy text={t().of.commitment} what="the child state commitment" />],
      ["Chain digest", <Copy text={t().of.chain} what="the chain digest" />]]} />
    <Below chain={p.chain} />
    <Swaps chain={p.chain} />
    <p class="fine"><a href="#/markets/interchain/bridge">Bridge ETH or USDC through private notes</a> or <a href="#/markets/interchain">simulate an atomic trade</a>.</p>
    <details class="settings">
      <summary>Account placement proof</summary>
      <p>A program account can move between ledgers while keeping its address. Only one ledger holds it at a time. <a href="#/docs/solana-programs">How program accounts move</a></p>
      <TheoremChip name="AccountHomes.one_place" path="panzk/lean/PanZk/Zkvm/AccountHomes.lean" />
    </details>
    <details class="settings">
      <summary>Child ledger API</summary>
      <pre>{`GET /child/${t().of.number}
GET /layers
POST /layers/trips
GET /layers/trips/<id>
POST /layers/trips/<id>/<down|count|touch|vanish|home>
POST /layers/swaps
GET /layers/swaps/<id>
POST /layers/swaps/<id>/next`}</pre>
      <a href="#/docs/http-api">HTTP reference</a>
    </details>
  </>}</Show>;
}

// Demo IDs identify a mutable run. Keep them out of shared URLs and public navigation.
function Resume<T extends { id: string }>(p: { chain: Chain; kind: "trip" | "swap" | "order"; restore: (value: T) => void }) {
  const [id, setId] = createSignal("");
  const read = doing(async () => {
    const key = id().trim().toLowerCase();
    if (!/^[a-f0-9]{16}$/.test(key)) throw new Error("Enter the 16 hexadecimal digits from your demonstration.");
    const value = await ask<T>(p.chain, `/${p.kind}s/${key}`);
    if (value.id !== key) throw new Error("The node returned a different demonstration.");
    p.restore(value);
  });
  return <details class="settings">
    <summary>Resume {p.kind === "order" ? "an order" : "a " + p.kind}</summary>
    <div class="form">
      <Field name="Demonstration ID" value={id()} set={setId} />
      <Go of={read} name={`Open ${p.kind}`} busy="Looking up…" quiet />
    </div>
  </details>;
}

const Receipt = (p: { id: string }) => <p class="fine">
  Resume this demonstration with ID <Copy text={p.id} what="the demonstration ID" head={16} tail={0} />. Anyone with it can advance the demonstration.
</p>;

const Account = (p: { of: string }) => <a class="mono" href={"#/network/account/" + base58(p.of)} title={base58(p.of)}>{short(base58(p.of))}</a>;

const Log = <N extends { ms: string }>(p: { of: readonly N[]; say: (n: N) => [JSX.Element, JSX.Element?] }) => <Show when={p.of.length}><ol class="log"><For each={[...p.of].reverse()}>{n => {
  const [text, more] = p.say(n);
  return <li><span>{text}</span><time>{ms(Number(n.ms))}</time><Show when={more}><small>{more}</small></Show></li>;
}}</For></ol></Show>;

// --- An account in a ledger below ---

const batch = (n: Note) => <>{n.seq && <a href={"#/network/batch/" + n.seq}>Batch {n.seq}</a>}{n.proof_bytes && <>, with a proof of {size(Number(n.proof_bytes))} made in {ms(Number(n.proved_ms))}</>}</>;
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

function Below(p: { chain: Chain }) {
  const [trip, setTrip] = createSignal<Trip>();
  const step = (what: string, body: unknown = {}) => doing(async () => { setTrip(await ask<Trip>(p.chain, `/trips/${trip()!.id}/${what}`, body)); });
  const begin = doing(async () => { setTrip(await ask<Trip>(p.chain, "/trips", {})); });
  const down = step("down"), act = step("count", { by: 5 }), touch = step("touch"), home = step("home"), vanish = step("vanish");
  // One thing at a time: each depends on where the last one left the account.
  const busy = () => [begin, down, act, touch, home, vanish].some(d => d.state().is === "busy");
  return <>
    <Panel title="A counter that travels" note="Move a program account from Solana to Solana², then to this child ledger and back. The demonstration server holds its key. You do not need a wallet.">
      <Show when={trip()} fallback={<>
        <Go of={begin} name="Send a counter from Solana" busy="Sending it to Solana²…" />
        <Resume<Trip> chain={p.chain} kind="trip" restore={setTrip} />
      </>}>{t => <>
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
        <Facts of={[["Counter address", <Account of={t().address} />],
          ...(t().shell ? [["The shell remembers", <>program <Copy text={base58(t().shell!.program)} what="the program" />, contents <Copy text={t().shell!.left_as} what="the digest that it left with" /></>] as Fact] : [])]} />
        <Receipt id={t().id} />
        <Log of={t().log} say={told} />
      </>}</Show>
    </Panel>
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
    <Panel title="Alice's ticket for Bo's coins" note="Run a swap across two separate test networks on the demonstration server. Neither network settles real assets.">
      <Show when={swap()} fallback={<div class="form">
        <Choice<How> name="What happens" value={how()} set={setHow} of={[["both", "Both keep their word"], ["walks_away", "Bo walks away"], ["lies", "One network lies"]]} />
        <p class="fine">{how() === "both" ? "Both lock, and both are paid." : how() === "walks_away" ? "Alice locks her ticket and Bo never locks his coins. After the deadline anybody can have the swap called off, and Alice has her ticket back." : "All stakers of the ticket network sign that they are for the swap, and also that they let its deadline pass."}</p>
        <Go of={begin} name="Start" busy="Making two networks…" />
        <Resume<Swap> chain={p.chain} kind="swap" restore={setSwap} />
      </div>}>{s => <>
        <ul class="layers two" aria-label="Who has what"><For each={s().networks}>{(n, i) => <li data-is={n.locked && n.locked !== "0" ? "account" : "shell"}><h3>{NETWORK[i()]}</h3>
          <p>Alice: {some(Number(n.holds[0]), THING[i()]!)}</p><p>Bo: {some(Number(n.holds[1]), THING[i()]!)}</p>
          <p>{n.locked && n.locked !== "0" ? `Locked in the swap: ${some(Number(n.locked), THING[i()]!)}` : "Nothing locked"}</p></li>}</For></ul>
        <div class="steps">
          <Show when={s().next !== "done"}><Go of={next} name={NEXT[s().next]} /></Show>
          <Go of={doing(async () => { setSwap(undefined); })} name="Start another" disabled={next.state().is === "busy"} quiet />
        </div>
        <Receipt id={s().id} />
        <Log of={s().log} say={said_} />
      </>}</Show>
    </Panel>
  </>;
}

// --- Orders from Ethereum ---

const time = (s: string) => new Date(Number(s) * 1000).toLocaleTimeString();
const did = (n: Note): [JSX.Element, JSX.Element?] => {
  const asked = n.what === "fill" ? "Fill" : "Expire";
  return n.refused ? [`${asked}: refused by the vault program`, <>Solana says <code>{n.refused.replace(/^sendTransaction: | \(-?\d+\)$/g, "")}</code></>] : [`${asked}: recorded on Solana`, `${count(Number(n.units))} compute units`];
};

export function Orders(p: { chain: Chain }) {
  const [order, setOrder] = createSignal<Order>(), [amount, setAmount] = createSignal(""), [seconds, setSeconds] = createSignal("600");
  const make = doing(async () => {
    const n = units(amount(), 9), s = Number(seconds());
    if (!n || n < 1_000_000n || n > 100_000_000n) throw new Error("Enter an amount from 0.001 to 0.1 SOL.");
    if (!Number.isInteger(s) || s < 3 || s > 86_400) throw new Error("Enter a time from 3 seconds to a day.");
    setOrder(await ask<Order>(p.chain, "/orders", { lamports: Number(n), seconds: s }));
  });
  let active = true;
  onCleanup(() => { active = false; });
  /** The deposit is in one of the next batches. */
  const arrives = async () => {
    for (let i = 0; active && i < 20; i++) {
      const o = order();
      if (o?.record?.kind !== "filled" || o.arrived) return;
      await new Promise(r => setTimeout(r, 1500));
      if (!active || order()?.id !== o.id) return;
      const now = await ask<Order>(p.chain, "/orders/" + o.id).catch(() => undefined);
      if (now && order()?.id === now.id) setOrder(now);
    }
  };
  const close = (what: string) => doing(async () => { setOrder(await ask<Order>(p.chain, `/orders/${order()!.id}/${what}`, {})); void arrives(); });
  const fill = close("fill"), expire = close("expire"), look = doing(async () => { setOrder(await ask<Order>(p.chain, "/orders/" + order()!.id)); });
  const busy = () => [fill, expire, look].some(d => d.state().is === "busy");
  const facts = (o: Order): Fact[] => [
    ["Destination", <>{sol(o.lamports)} in <Account of={o.to} /></>],
    ["Simulated payment", <>{decimal(BigInt(o.wei), 18)} ETH to <Copy text={"0x" + o.payee} what="the payee" /></>],
    ["Simulated refund", <Copy text={"0x" + o.maker} what="the maker" />],
    ["Can be filled until", <>{time(o.expiry)} by Solana's clock, which said {time(o.now)}</>],
    ["Record", o.record ? <>{o.record.kind} at {time(o.record.at)}, by <Copy text={base58(o.record.payer)} what="who wrote it" /></> : "none yet", o.record ? "good" : "quiet"],
    ["The record's address", <Copy text={base58(o.record_at)} what="the record's address" />, "quiet"],
    ["Arrived on Solana²", o.arrived ? sol(o.arrived) : "nothing yet", o.arrived ? "good" : "quiet"]];
  return <>
    <Panel title="Order from Ethereum" side={<small>Connected node demo</small>} note="Try a fill or record an expiry on the demo vault. The server supplies and reclaims the SOL. No ETH moves.">
      <Show when={order()} fallback={<div class="form">
        <div class="pair"><Field name="Deposit" help="0.001 to 0.1 SOL" unit="SOL" value={amount()} set={setAmount} numeric /><Field name="Time to fill it" unit="seconds" value={seconds()} set={setSeconds} numeric help="Take a few seconds to see one expire." /></div>
        <Go of={make} name="Make an order" />
        <Resume<Order> chain={p.chain} kind="order" restore={value => { setOrder(value); void arrives(); }} />
      </div>}>{o => <>
        <p role="status">{o().record?.kind === "expired" ? "Expiry recorded. A real refund also needs the gate to accept this record."
          : o().arrived ? "Deposit credited on the demonstration ledger." : o().record ? "Filled on Solana. Waiting for a ledger batch." : "Waiting for a fill or expiry record."}</p>
        <Facts of={facts(o())} />
        <div class="steps">
          <Go of={fill} disabled={busy()} name={o().record ? "Try to fill it again" : "Fill it"} quiet={o().record !== null} />
          <Go of={expire} disabled={busy()} name={o().record ? "Try to expire it" : "Record that it expired"} quiet />
          <Go of={look} disabled={busy()} name="Look again" quiet />
          <Go of={doing(async () => { setOrder(undefined); })} name="Make another" disabled={busy()} quiet />
        </div>
        <Receipt id={o().id} />
        <Log of={o().log} say={did} />
        <details><summary>The calls to the escrow on Ethereum</summary>
          <h3>fund(), by the maker with {decimal(BigInt(o().wei), 18)} ETH</h3><pre>0x{o().fund_call}</pre>
          <h3>settle(), by anybody</h3>
          <Show when={o().settle_call} fallback={<p class="empty">There is no such call before Solana has the record.</p>}><pre>0x{o().settle_call}</pre></Show>
        </details>
      </>}</Show>
    </Panel>
    <details class="settings"><summary>Order proof and API</summary>
      <p>The vault records a fill or an expiry. An escrow would pay against that record. <a href="#/docs/ethereum-orders">Order rules and deployment status</a></p>
      <TheoremChip name="OrderFill.records_agree" path="panzk/lean/PanZk/Zkvm/SolanaSquaredBook/OrderFill.lean" />
      <pre>{`POST /layers/orders
GET /layers/orders/<id>
POST /layers/orders/<id>/<fill|expire>`}</pre>
    </details>
  </>;
}
