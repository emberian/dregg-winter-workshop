// SPDX-License-Identifier: AGPL-3.0-or-later
// What an account of the ledger is, where it is more than an account that pays (`objects.ts`): its state as its kind has it, the accounts that it names, and
// for any account what it has in the pools, books, halls and contracts of the network. And the list of all of them.
import { For, type JSX, Match, Show, Switch } from "solid-js";
import type { Chain } from "../../chain";
import { TOKEN, base58, count, decimal, short, sol, some, token } from "../../format";
import { KINDS, type Kind, type Thing, directory, label, nameOf, refs, standing } from "../../objects";
import { type Fact, Facts, Panel } from "../../ui";
import { priceOf } from "../ranges";
import { Key, Who } from "./parts";

const at = (address: string) => "#/ledger/account/" + base58(address);
/** A thing by its name, at its account. */
export const Named = (p: { of: Thing }) => <a href={at(p.of.address)} title={base58(p.of.address)}>{nameOf(p.of)}</a>;
const both = (h: { lamports: string; tokens: string }) => `${sol(h.lamports)} and ${token(h.tokens)}`;
const Batch = (p: { seq: string }) => <a href={"#/ledger/" + p.seq}>{count(BigInt(p.seq))}</a>;
const Table = (p: { head: readonly (string | readonly [string, "n"])[]; children: JSX.Element }) => <div class="scroll"><table class="stacks">
  <thead><tr><For each={p.head}>{h => <th scope="col" class={typeof h === "string" ? undefined : "n"}>{typeof h === "string" ? h : h[0]}</th>}</For></tr></thead><tbody>{p.children}</tbody></table></div>;

const SHAPES: Record<string, string> = { ranges: "The range that the number falls in", tranches: "Tranches, the first paid first", loan: "A loan: lenders first, the borrower the rest", forecast: "How near a forecast came", curve: "A curve over the number" };
const ASKS: Record<string, string> = { last: "the last price", mean: "the mean price", least: "the least price", most: "the highest price", touches: "whether the price touches a level", within: "whether the price stays within two levels" };
const WAYS: Record<string, string> = { here: "to an account here", above: "to Solana", letter: "by a letter", call: "for a call outside" };

/** A thing's state as its kind has it. */
function State(p: { chain: Chain; of: Thing }) {
  const t = p.of;
  switch (t.kind) {
    case "notes": {
      const c = t.cleared;
      return <Facts of={[["Notes", count((t.of as { leaves?: unknown[] }).leaves?.length ?? 0)], ["Spent", count(t.of.spent.length)], ["Payments recorded", count(t.of.records.length)], ["Offers that wait", count(t.waiting)],
        ...(c ? [["Last clearing", <>Batch <Batch seq={c.seq} />: {some(c.filled, "order")} met, {count(c.passed.length + c.leftOut.length)} not</>]] as Fact[] : [])]} />;
    }
    case "pool": return <Show when={t.holds} fallback={<p class="empty">It holds nothing.</p>}>{h => <Facts of={[["Holds", both(h())],
      ...(BigInt(h().lamports) > 0n ? [["Price", `${decimal(BigInt(h().tokens) * 1_000_000_000n / BigInt(h().lamports), 6)} ${TOKEN} for 1 SOL`]] as Fact[] : [])]} />}</Show>;
    case "clmm": return <>
      <Facts of={[["Holds", both(t.of.reserves)], ["Price", `${decimal(priceOf(t.of.sqrtPrice), 9)} SOL for 1 ${TOKEN}`], ["Ranges", count(t.of.ranges.length)]]} />
      <Show when={t.of.ranges.length}><Table head={["Range", "Owner", ["From", "n"], ["To", "n"], ["Worth now", "n"], ["Fees due", "n"]]}>
        <For each={t.of.ranges}>{r => <tr><td class="n">{r.id}</td><td><Who of={r.owner} /></td><td class="n">{decimal(priceOf(r.lower), 9)}</td><td class="n">{decimal(priceOf(r.upper), 9)}</td>
          <td class="n">{both(r.is)}</td><td class="n">{both(r.due)}</td></tr>}</For></Table></Show></>;
    case "book": {
      const offers = () => t.of.slots.filter(s => s.maker !== 0 && s.qty !== "0").sort((a, b) => Number(b.ask) - Number(a.ask) || Number(BigInt(a.price) - BigInt(b.price)));
      return <>
        <Facts of={[["Makers", <For each={t.of.makers}>{m => <><Who of={m} /> </>}</For>], ["Offers", count(offers().length)]]} />
        <Show when={offers().length} fallback={<p class="empty">No offer rests in it.</p>}><Table head={["Side", ["Price of 1 " + TOKEN, "n"], ["Amount", "n"], "Maker"]}>
          <For each={offers()}>{s => <tr><td>{s.ask ? "Sells" : "Buys"}</td><td class="n">{sol(s.price)}</td><td class="n">{token(s.qty)}</td><td><Show when={t.of.makers[s.maker - 1]} fallback="–">{m => <Who of={m()} />}</Show></td></tr>}</For></Table></Show></>;
    }
    case "hall": {
      const goods = t.of.market.goods, things = directory(p.chain);
      return <>
        <Facts of={[["Goods", <For each={goods}>{(g, i) => <>{i() > 0 && ", "}<Show when={things.all().find(x => x.kind === "store" && x.good.asset === g.asset)} fallback={g.name}>{s => <a href={at(s().address)}>{g.name}</a>}</Show></>}</For>],
          ["Batch of the hall", count(BigInt(t.of.batch))], ["It closes at slot", count(BigInt(t.of.closes))], ["Orders that wait", count(t.of.waiting.length)], ["Orders to take out", count(t.of.ended.length)]]} />
        <Show when={t.of.resolved.length}><Table head={[["Batch of the hall", "n"], ["In batch", "n"], ...goods.map(g => [g.name, "n"] as const), ["Orders", "n"]]}>
          <For each={[...t.of.resolved].reverse()}>{r => <tr><td class="n">{count(BigInt(r.batch))}</td><td class="n"><Batch seq={r.seq} /></td><For each={goods}>{(_, i) => <td class="n">{r.prices[i()] === undefined ? "–" : sol(r.prices[i()]!)}</td>}</For>
            <td class="n">{count(r.orders.length)}</td></tr>}</For></Table></Show></>;
    }
    case "store": return <Facts of={[["Good", `${t.good.name} (asset ${t.good.asset})`], ["Its hall", <Who of={t.hall} />]]} />;
    case "claims": {
      const m = t.of, w = m.watch, out = m.outcome;
      return <>
        <Facts of={[["Paid by", SHAPES[Object.keys(m.of.shape)[0]!] ?? Object.keys(m.of.shape)[0]!], ["The number is", `${ASKS[w.asks.of] ?? w.asks.of}, at ${some(w.count, "slot")} from ${count(BigInt(w.from))} to ${count(BigInt(w.until))}`],
          ["Slots read so far", `${count(w.taken)} of ${count(w.count)}`], ["Sets of claims out", count(BigInt(m.sets))],
          ...(out ? [["Outcome", out.number === null ? "Its batches were not made in time: each claim is paid an even part" : "The number came to " + count(BigInt(out.number))]] as Fact[] : [["Deadline", "slot " + count(BigInt(m.of.deadline))]] as Fact[]),
          ...(m.hall ? [["Orders that wait", count(m.hall.waiting.length)], ["Orders to take out", count(m.hall.ended.length)]] as Fact[] : [])]} />
        <Table head={["Claim", ...(out ? [["Paid", "n"] as const] : []), ...(m.hall?.last ? [["Last price", "n"] as const] : [])]}>
          <For each={m.of.legs}>{(leg, i) => <tr><td>{leg}</td><Show when={out}>{o => <td class="n">{sol(o().pays[i()] ?? "0")}</td>}</Show><Show when={m.hall?.last}>{l => <td class="n">{l().prices[i()] === undefined ? "–" : sol(l().prices[i()]!)}</td>}</Show></tr>}</For></Table>
        <Show when={m.hall?.last}>{l => <p class="fine">Its claims last traded in batch <Batch seq={l().seq} />, {some(l().orders, "order")}.</p>}</Show></>;
    }
    case "contract": return <Facts of={[["Owner", <Who of={t.of.owner} />], ["Bounty left", sol(t.of.bounty)], ["Paid for each row saved", sol(t.of.reward)], ["Principal, which no improvement touches", sol(t.of.principal)],
      ["Its circuit now", `${some(Number(t.of.cost), "row")}, ${some(Number(t.of.steps), "step")}`], ["Paid out so far", sol(t.of.released)]]} />;
    case "identity": return <Facts of={[["Verified by", t.of.by.name ? `the ${t.of.by.name} verifier` : <Key of={t.of.by.digest} what="the verifier's digest" />], ["The verifier takes", `${some(Number(t.of.by.steps), "step")}, ${some(t.of.by.size, "byte")}`],
      ["Its state", t.of.store === "opened" ? "Public" : "Committed: its stewards sign for each new root"], ["Bounty left", sol(t.of.bounty)], ["Paid for each step saved", sol(t.of.reward)], ["Stewards", count(t.of.stewards.length)], ["Payments in that wait", count(t.of.inbox.length)]]} />;
    case "agent": {
      const a = t.of;
      return <>
        <Facts of={[["Holds", sol(a.held)], ["Reserve, which it never spends", sol(a.reserve)], ["May spend in an epoch", sol(a.epoch_cap)], ["Spent in this epoch", sol(a.spent_epoch)], ["Episodes", count(BigInt(a.episodes))],
          ["Mind", a.mind.is === "reflex" ? `${some(a.mind.rules.length, "rule")} that every receiver runs` : "A brain whose answers are proved"], ["Letters that wait", count(a.inbox.length)],
          ["What anybody can do now", a.next === "cut" ? "Cut off the letters that wait" : a.next === "crank" ? "Have its next episode made" : a.next === "pass" ? "Pass this turn" : "Nothing: it waits for a letter"]]} />
        <Show when={a.dues.length}><Table head={["It owes", ["Amount", "n"], "How"]}><For each={a.dues}>{d => <tr><td><Who of={d.to} /></td><td class="n">{sol(d.lamports)}</td><td>{WAYS[d.way] ?? d.way}</td></tr>}</For></Table></Show></>;
    }
    case "directory": return <Facts of={[...(t.names ? [["Names taken", count(t.names.names)], ["Sealed payment links", count(BigInt(t.names.letters))]] as Fact[] : []),
      ...(t.studio ? [["Pieces minted", t.studio.room === undefined ? count(t.studio.pieces) : `${count(t.studio.pieces)} of ${count(t.studio.room)}`]] as Fact[] : [])]} />;
    case "child": return <Facts of={[["Batches", count(BigInt(t.of.batches))], ["Accounts", count(t.of.accounts)], ["Holds", sol(t.of.lamports)], ["Accounts on their way down", count(t.of.waiting)], ["Holder of its accounts here", <Who of={t.holder} />]]} />;
  }
}

/** What the account at an address is, where it is more than an account that pays. */
export function What(p: { chain: Chain; address: string }) {
  const thing = () => directory(p.chain).at(p.address);
  return <Show when={thing()} keyed>{t => <Panel title={KINDS[t.kind].one} note={KINDS[t.kind].is} side={<a href={"#/" + KINDS[t.kind].at}>{KINDS[t.kind].act}</a>}>
    <State chain={p.chain} of={t} />
    <p class="fine">The node says this of it.</p></Panel>}</Show>;
}

/** What an account has in the things of the network. */
export function Held(p: { chain: Chain; address: string }) {
  /** One line for each thing and each way that it names the account, with how often and which. */
  const held = () => {
    const lines = new Map<string, { thing: Thing; as: string; which: string[]; times: number }>();
    for (const { thing, ref } of directory(p.chain).held(p.address)) {
      const key = thing.address + " " + ref.as, line = lines.get(key) ?? { thing, as: ref.as, which: [], times: 0 };
      line.times++; if (ref.more && !line.which.includes(ref.more)) line.which.push(ref.more);
      lines.set(key, line);
    }
    return [...lines.values()];
  };
  const which = (l: string[]) => l.length <= 6 ? l.join(", ") : `${l.slice(0, 5).join(", ")} and ${count(l.length - 5)} more`;
  return <Show when={held().length}><Panel title="Across the network" note="Where a pool, a book, a hall, a market or a contract names this account.">
    <Table head={["Where", "As", ["Times", "n"], "Which"]}><For each={held()}>{h => <tr><td><Named of={h.thing} /></td><td>{h.as}</td><td class="n">{count(h.times)}</td><td>{which(h.which) || "–"}</td></tr>}</For></Table></Panel></Show>;
}

/** Every thing of the network, kind by kind. */
export function Things(p: { chain: Chain }) {
  const things = directory(p.chain), kinds = () => (Object.keys(KINDS) as Kind[]).filter(k => things.all().some(t => t.kind === k));
  return <Switch>
    <Match when={!things.read()}><p class="empty" role="status">Reading what this ledger keeps…</p></Match>
    <Match when={true}>
      <Show when={things.silent().length}><p class="banner" role="alert">The node did not answer for {things.silent().join(", ")}. What is theirs is not in this list, and may well exist.</p></Show>
      <Show when={kinds().length} fallback={<p class="empty">{p.chain.network()?.name} keeps accounts that pay, and nothing else.</p>}>
        <Panel title="What this ledger keeps" note="Each of these lives in an account of the ledger. Open one for its state, and for the accounts that it names.">
          <Table head={["Kind", "Which", "Address", "Where it stands", ["Accounts it names", "n"]]}>
            <For each={kinds()}>{k => <For each={things.all().filter(t => t.kind === k)}>{(t, i) => <tr><td>{i() === 0 ? KINDS[k].many : ""}</td><td><a href={at(t.address)}>{label(t)}</a></td><td><span class="who" title={base58(t.address)}>{short(base58(t.address), 5, 4)}</span></td><td>{standing(t)}</td>
              <td class="n">{count(new Set(refs(t).map(r => r.address)).size)}</td></tr>}</For>}</For></Table></Panel></Show>
    </Match>
  </Switch>;
}
