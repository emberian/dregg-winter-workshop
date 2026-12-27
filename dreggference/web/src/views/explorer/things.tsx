// SPDX-License-Identifier: AGPL-3.0-or-later
// What an account of the ledger is, where it is more than an account that pays (`objects.ts`): its state as its kind has it, the accounts that it names, and
// for any account what it has in the pools, books, halls and contracts of the network. And the list of all of them.
import { For, type JSX, Show, createMemo } from "solid-js";
import { settlementLabel } from "../../lib/settlement";
import type { Chain } from "../../chain";
import { TOKEN, base58, count, decimal, sol, some, token } from "../../format";
import { objectHref, venueSettlement, KINDS, type Kind, type Thing, directory, label, nameOf, refs, standing, usableReserves } from "../../objects";
import { LAWS } from "../../lib/kernel_evm";
import { Badge, Copy, DepthBar, type Fact, Panel } from "../../ui";
import { priceOf } from "../ranges";
import { Key, Who } from "./parts";

/** A thing by its name, at its account. */
export const Named = (p: { of: Thing }) => <a href={objectHref(p.of)} title={base58(p.of.address)}>{nameOf(p.of)}</a>;
const both = (h: { lamports: string; tokens: string }) => `${sol(h.lamports)} and ${token(h.tokens)}`;
const Batch = (p: { seq: string }) => <a href={"#/network/batch/" + p.seq}>{count(BigInt(p.seq))}</a>;
/** A table that a narrow screen shows row by row, each cell with its column's name. A column with `"n"` is of numbers. */
function Table(p: { head: readonly (string | readonly [string, "n"])[]; rows: readonly (readonly JSX.Element[])[] }) {
  const name = (i: number) => { const h = p.head[i]!; return typeof h === "string" ? h : h[0]; }, n = (i: number) => typeof p.head[i] === "string" ? undefined : "n";
  return <div class="scroll"><table class="stacks"><thead><tr><For each={p.head}>{(_, i) => <th scope="col" class={n(i())}>{name(i())}</th>}</For></tr></thead>
    <tbody><For each={p.rows}>{cells => <tr><For each={cells}>{(c, i) => <td class={n(i())} data-name={name(i())}>{c}</td>}</For></tr>}</For></tbody></table></div>;
}

/** Only compare like assets. A reserve share is relative to listed pools, never a SOL/token ratio. */
function ReserveShare(p: { chain: Chain; of: Thing; holds: { lamports: string; tokens: string } }) {
  const total = createMemo(() => {
    const pools = new Map<string, bigint>();
    for (const t of directory(p.chain).all()) {
      const h = t.kind === "clmm" ? t.of.reserves : t.kind === "proved" || t.kind === "pool" ? t.holds : undefined;
      if (h && /^\d+$/.test(h.lamports)) pools.set(t.address, BigInt(h.lamports));
    }
    return pools.size > 1 && pools.has(p.of.address) ? [...pools.values()].reduce((a,b) => a + b) : 0n;
  });
  return <Show when={total() > 0n}><DepthBar label="Share of SOL in listed pools" value={BigInt(p.holds.lamports)}
    limit={total()} reading={sol(p.holds.lamports) + " of " + sol(total())} /></Show>;
}

function Readings(p: { of: readonly Fact[] }) {
  return <dl class="state-readings"><For each={p.of}>{([name, value, tone]) =>
    <div><dt>{name}</dt><dd data-tone={tone}>{value}</dd></div>
  }</For></dl>;
}

const SHAPES: Record<string, string> = { ranges: "Outcome range", tranches: "Tranches paid in order", loan: "Lenders first, then the borrower", forecast: "Forecast accuracy", curve: "Payout curve" };
const ASKS: Record<string, string> = { last: "the last price", mean: "the mean price", least: "the least price", most: "the highest price", touches: "whether the price touches a level", within: "whether the price stays within two levels" };
const WAYS: Record<string, string> = { here: "to an account here", above: "to Solana", letter: "by a letter", call: "for a call outside" };

/** A thing's state as its kind has it. */
function State(p: { chain: Chain; of: Thing }) {
  const t = p.of;
  switch (t.kind) {
    case "notes": {
      const c = t.cleared;
      return <Readings of={[["Notes", Array.isArray(t.of.leaves) ? count(t.of.leaves.length) : "Unavailable"], ["Spent", count(t.of.spent.length)], ["Payments recorded", count(t.of.records.length)], ["Pending offers", count(t.waiting)],
        ...(c ? [["Last clearing", <>Batch <Batch seq={c.seq} />, {some(c.filled, "order")} filled, {count(c.passed.length + c.leftOut.length)} unfilled</>],
          [c.flow ? "Flow clearing" : "Swap clearing", settlementLabel(c.proofMode)]] as Fact[] : [])]} />;
    }
    case "proved":
    case "pool": return <Show when={usableReserves(t.holds)} fallback={<p class="empty">No active reserves.</p>}>{h => <>
      <Readings of={[["SOL reserve", sol(h().lamports)], ["Token reserve", token(h().tokens)],
      ...(t.kind === "proved" ? [["Fee rate", decimal(BigInt(t.holds.feeParts), 2) + "%"]] as Fact[] : []),
      ...(p.chain.link().is === "up" ? [["Price", `${decimal(h().tokens * 1_000_000_000n / h().lamports, 6)} ${TOKEN} for 1 SOL`]] as Fact[] : [])]} />
      <ReserveShare chain={p.chain} of={t} holds={t.holds!} />
    </>}</Show>;
    case "clmm": return <>
      <Readings of={[["Reserves", both(t.of.reserves)], ["Price", `${decimal(priceOf(t.of.sqrtPrice), 9)} SOL for 1 ${TOKEN}`], ["Ranges", count(t.of.ranges.length)]]} />
      <ReserveShare chain={p.chain} of={t} holds={t.of.reserves} />
      <Show when={t.of.ranges.length}><Table head={["Range", "Owner", ["From", "n"], ["To", "n"], ["Worth now", "n"], ["Fees due", "n"]]}
        rows={t.of.ranges.map(r => [<a href={objectHref(t) + "/range/" + r.id}>{r.id}</a>, <Who of={r.owner} />, decimal(priceOf(r.lower), 9), decimal(priceOf(r.upper), 9), both(r.is), both(r.due)])} /></Show></>;
    case "book": {
      const offers = () => t.of.slots.filter(s => s.maker !== 0 && s.qty !== "0").sort((a, b) => Number(b.ask) - Number(a.ask) || Number(BigInt(a.price) - BigInt(b.price)));
      return <>
        <Readings of={[["Makers", <For each={t.of.makers}>{m => <><Who of={m} /> </>}</For>], ["Offers", count(offers().length)]]} />
        <Show when={offers().length} fallback={<p class="empty">No open offers.</p>}><Table head={["Side", ["Price of 1 " + TOKEN, "n"], ["Amount", "n"], "Maker"]}
          rows={offers().map(s => [s.ask ? "Sells" : "Buys", <a href={objectHref(t) + "/offer/" + t.of.slots.indexOf(s) + "/" + s.seq}>{sol(s.price)}</a>, token(s.qty), t.of.makers[s.maker - 1] ? <Who of={t.of.makers[s.maker - 1]!} /> : "–"])} /></Show></>;
    }
    case "hall": {
      const goods = t.of.market.goods, things = directory(p.chain);
      return <>
        <Readings of={[["Goods", <For each={goods}>{(g, i) => <>{i() > 0 && ", "}<Show when={things.all().find(x => x.kind === "store" && x.good.asset === g.asset)} fallback={g.name}>{s => <a href={objectHref(s())}>{g.name}</a>}</Show></>}</For>],
          ["Hall batch", count(BigInt(t.of.batch))], ["Closing slot", count(BigInt(t.of.closes))], ["Pending orders", count(t.of.waiting.length)], ["Ready to collect", count(t.of.ended.length)]]} />
        <Show when={t.of.resolved.length}><Table head={["Hall batch", ["Ledger batch", "n"], ...goods.map(g => [g.name, "n"] as const), ["Orders", "n"]]}
          rows={t.of.resolved.map(r => [<a href={objectHref(t) + "/batch/" + r.batch}>Batch {count(BigInt(r.batch))}</a>, <Batch seq={r.seq} />, ...goods.map((_, i) => r.prices[i] === undefined ? "–" : sol(r.prices[i]!)), count(r.orders.length)])} /></Show></>;
    }
    case "store": return <Readings of={[["Good", `${t.good.name} (asset ${t.good.asset})`], ["Its hall", <Who of={t.hall} />]]} />;
    case "claims": {
      const m = t.of, w = m.watch, out = m.outcome;
      return <>
        <Readings of={[["Payout rule", SHAPES[Object.keys(m.of.shape)[0]!] ?? Object.keys(m.of.shape)[0]!], ["Observation", `${ASKS[w.asks.of] ?? w.asks.of}, at ${some(w.count, "slot")} from ${count(BigInt(w.from))} to ${count(BigInt(w.until))}`],
          ["Outstanding sets", count(BigInt(m.sets))],
          ...(out ? [["Outcome", out.number === null ? "Deadline missed. Each claim pays an equal share." : count(BigInt(out.number))]] as Fact[] : [["Deadline", "slot " + count(BigInt(m.of.deadline))]] as Fact[]),
          ...(m.hall ? [["Pending orders", count(m.hall.waiting.length)], ["Ready to collect", count(m.hall.ended.length)]] as Fact[] : [])]} />
        <DepthBar label="Observation progress" value={BigInt(w.taken)} limit={BigInt(w.count)} reading={count(w.taken) + " of " + count(w.count) + " slots"} />
        <Table head={["Claim", ...(out ? [["Paid", "n"] as const] : []), ...(m.hall?.last ? [["Last price", "n"] as const] : [])]}
          rows={m.of.legs.map((leg, i) => [<a href={objectHref(t) + "/leg/" + i}>{leg}</a>, ...(out ? [out.pays[i] === undefined ? "–" : sol(out.pays[i]!)] : []), ...(m.hall?.last ? [m.hall.last.prices[i] === undefined ? "–" : sol(m.hall.last.prices[i]!)] : [])])} />
        <Show when={m.hall?.last}>{l => <p class="fine">Its claims last traded in batch <Batch seq={l().seq} />, {some(l().orders, "order")}.</p>}</Show></>;
    }
    case "dark-ladder": return <>
      <Readings of={[["Asset", t.of.asset], ["Units per lot", t.of.lotSize], ["Quote in vault", sol(t.of.quoteLamports)],
      ["Cursor", count(t.of.cursor)], ["Backed", t.of.backed ? "Yes" : "No"]]} />
      <Show when={t.of.backed}><DepthBar label="Open lots" value={BigInt(t.of.baseLots)} limit={BigInt(t.of.totalLots)}
        reading={t.of.baseLots + " of " + count(t.of.totalLots)} /></Show>
    </>;
    case "autopoietic-venue": return <Readings of={[
      ["Base / quote assets", `${t.of.base} / ${t.of.quote}`],
      ["Units per lot", count(BigInt(t.of.lotSize))],
      ["Total LP shares", count(BigInt(t.of.totalShares))],
      ["Locked $DREGG", decimal(BigInt(t.of.lockedDregg), 6) + " $DREGG"],
      ["Locked reward asset", count(BigInt(t.of.lockedReward))],
      ["Last gauge slot", count(BigInt(t.of.lastSlot))],
    ]} />;
    case "scoring-dealer": return <Readings of={[["Market", <Who of={t.market} />], ["Cash", sol(t.of.cash)], ["Subsidy", sol(t.of.subsidy)],
      ["Liquidity parameter", t.of.b], ["Trades", t.of.trades], ["Fees collected", sol(t.of.feesCollected)]]} />;
    case "polytope-margin": return <>
      <Readings of={[["Owner", <Who of={t.of.owner} />], ["Position", t.of.positionHex ? <Key of={t.of.positionHex} /> : "Unavailable"],
      ["Cover certificate", <Key of={t.of.certDigest} />], ["Bands proof", t.of.bands4Proven ? "Present" : "Absent"]]} />
      <Show when={!t.of.settled} fallback={<Badge kind="ok">Settled</Badge>}>
        <DepthBar label="Posted vs separate collateral" value={BigInt(t.of.posted)} limit={BigInt(t.of.separableCollateral)}
          reading={sol(t.of.posted) + " of " + sol(t.of.separableCollateral)} />
      </Show>
    </>;
    case "evm": return <Readings of={[["Chain ID", t.of.chain], ["Token contract", <Key of={t.of.token} />], ["Reserve", <Key of={t.of.reserve} />],
      ["Asset", t.of.asset], ["Token units per asset unit", t.of.unit], ["Verifier", <Key of={t.of.vk} />],
      ["Local vault", t.of.hasLocalVault ? "Yes" : "No"], ["Token code", LAWS[t.of.law]]]} />;
    case "kernel": return <Readings of={[["Owner", <Who of={t.of.owner} />], ["Sponsor", <Who of={t.of.sponsor} />],
      ["Bounty left", sol(t.of.bounty)], ["Reward per unit", sol(t.of.reward)], ["Principal", sol(t.of.principal)],
      ["Current weight", t.of.weight ?? "Unavailable"], ["Step limit", t.of.maxSteps], ["Node limit", t.of.maxNodes]]} />;
    case "contract": return <Readings of={[["Owner", <Who of={t.of.owner} />], ["Bounty left", sol(t.of.bounty)], ["Reward per row saved", sol(t.of.reward)], ["Principal", sol(t.of.principal)],
      ["Current circuit", `${some(Number(t.of.cost), "row")}, ${some(Number(t.of.steps), "step")}`], ["Paid out so far", sol(t.of.released)]]} />;
    case "identity": return <Readings of={[["Verified by", t.of.by.name ? `the ${t.of.by.name} verifier` : <Key of={t.of.by.digest} what="the verifier's digest" />], ["Verifier cost", `${some(Number(t.of.by.steps), "step")}, ${some(t.of.by.size, "byte")}`],
      ["State", t.of.store === "opened" ? "Public" : "Committed: its stewards sign for each new root"], ["Bounty left", sol(t.of.bounty)], ["Paid for each step saved", sol(t.of.reward)], ["Stewards", count(t.of.stewards.length)], ["Pending payments", count(t.of.inbox.length)]]} />;
    case "agent": {
      const a = t.of;
      return <>
        <Readings of={[["Holds", sol(a.held)], ["Treasury", sol(a.treasury)], ["Reserve", sol(a.reserve)], ["Epoch", a.epoch], ["Episodes", count(BigInt(a.episodes))],
          ["Mind", a.mind.is === "reflex" ? `${some(a.mind.rules.length, "rule")} that every receiver runs` : "A brain whose answers are proved"], ["Pending letters", count(a.inbox.length)],
          ["Mind digest", <Key of={a.mind.digest} what="mind digest" />],
          ["Evidence", <a href={p.chain.url() + "/light/agent/" + a.address} target="_blank" rel="noopener">Agent and account proof</a>],
          ["Next action", a.next === "cut" ? "Cut off the letters that wait" : a.next === "crank" ? "Have its next episode made" : a.next === "pass" ? "Pass this turn" : "Nothing: it waits for a letter"]]} />
        <DepthBar label="Epoch allowance spent" value={BigInt(a.spent_epoch === a.epoch ? a.spent : "0")} limit={BigInt(a.epoch_cap)}
          reading={sol(a.spent_epoch === a.epoch ? a.spent : "0") + " of " + sol(a.epoch_cap)} />
        <Show when={a.mind.is === "brain" && a.mind.key}>{key =>
          <a href={p.chain.url() + "/agents/brain/" + key()} target="_blank" rel="noopener">Brain program and circuit</a>
        }</Show>
        <Show when={a.dues.length}><Table head={["Recipient", ["Amount", "n"], "How"]} rows={a.dues.map(d => [<Who of={d.to} />, sol(d.lamports), WAYS[d.way] ?? d.way])} /></Show></>;
    }
    case "directory": return <Readings of={[...(t.names ? [["Names taken", count(t.names.names)], ["Sealed payment links", count(BigInt(t.names.letters))]] as Fact[] : []),
      ...(t.studio ? [["Pieces minted", t.studio.room === undefined ? count(t.studio.pieces) : `${count(t.studio.pieces)} of ${count(t.studio.room)}`]] as Fact[] : [])]} />;
    case "devices": {
      const p = t.of.terms;
      return <Readings of={[["Pays on Solana", <Copy text={base58(p.payee)} what="the address that the wallet pays" />],
        ["One device", `${sol(p.perTx)} at once, ${sol(p.hot)} in ${some(Number(p.window), "batch", "batches")}`], ["Two devices", `${sol(p.standard)} in ${some(Number(p.window), "batch", "batches")}`],
        ["One or two, ever", sol(p.drawdown)], ["All three", "Any amount"], ["A freeze lasts", some(Number(p.freezeFor), "batch", "batches")]]} />;
    }
    case "treasury": return <Readings of={[
      ["Owner and signer", <Who of={t.of.owner} />], ["Signatures required", "1 of 1 (Ed25519)"],
      ["Minimum policy", <Copy text={t.of.floor} what="floor digest" />], ["Admitted circuit", <Copy text={t.of.circuit} what="circuit digest" />],
      ["Vault descriptor", <Copy text={t.of.descriptor} what="vault descriptor" />],
    ]} />;
    case "child": return <Readings of={[["Batches", count(BigInt(t.of.batches))], ["Accounts", count(t.of.accounts)], ["Holds", sol(t.of.lamports)], ["Incoming accounts", count(t.of.waiting)], ["Parent account", <Who of={t.holder} />]]} />;
  }
}

/** Readings from the node, separate from the verified balance. Rebuild only these rows on refresh. */
export function What(p: { chain: Chain; of: Thing }) {
  // Before a private swap come its form and not a page of counters. The line that stays has the three that matter.
  return <details class="chapter state-detail" open={p.of.kind !== "notes"}>
    <summary><span>{standing(p.of)}</span> <span>Account state</span></summary>
    <p class="note">{KINDS[p.of.kind].is} {p.of.kind === "devices" ? "The wallet in this browser keeps these terms. The account’s address is made of them, so the node has no say in them." : "The node reports these readings."}</p>
    <Show when={p.of} keyed>{t => <State chain={p.chain} of={t} />}</Show>
  </details>;
}

export function References(p: { of: Thing }) {
  const links = createMemo(() => {
    const links = new Map<string, Set<string>>();
    for (const ref of refs(p.of)) {
      if (!links.has(ref.address)) links.set(ref.address, new Set());
      links.get(ref.address)!.add(ref.as);
    }
    return [...links];
  });
  return <Show when={links().length}><Panel title="Referenced accounts">
    <ul class="relations"><For each={links()}>{([address, roles]) =>
      <li><Who of={address} /><small>{[...roles].join(", ")}</small></li>
    }</For></ul>
  </Panel></Show>;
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
  return <Show when={held().length}><Panel title="Objects linked to this account">
    <Table head={["Object", "Role", ["References", "n"], "Details"]} rows={held().map(h => [<span class="relation"><Named of={h.thing} /></span>, h.as, count(h.times), which(h.which) || "–"])} /></Panel></Show>;
}

/** Partial responses must never look like an empty ledger. */
export function Incomplete(p: { chain: Chain }) {
  const things = directory(p.chain);
  return <Show when={things.silent().length}>
    <p class="banner" role="alert">Missing object data from {things.silent().join(", ")}.{" "}
      <button class="text" type="button" disabled={things.loading()} onClick={things.retry}>{things.loading() ? "Retrying…" : "Retry"}</button>
    </p>
  </Show>;
}

function price(t: Thing) {
  if (t.kind === "pool" || t.kind === "proved") {
    const reserves = usableReserves(t.holds);
    return reserves ? token(reserves.tokens * 1_000_000_000n / reserves.lamports) + " / SOL" : "No active pool";
  }
  if (t.kind === "clmm") return sol(priceOf(t.of.sqrtPrice)) + " / " + TOKEN;
  if (t.kind === "dark-ladder" && t.of.backed && t.of.totalLots) return sol(t.of.boundaryPrice) + " / lot at boundary";
  if (t.kind === "autopoietic-venue") return count(BigInt(t.of.totalShares)) + " shares";
  if (t.kind === "claims") return sol(t.of.of.q) + " / set";
  if (t.kind === "book") {
    const asks = t.of.slots.filter(s => s.ask && s.maker && BigInt(s.qty)).map(s => BigInt(s.price));
    if (asks.length) return "Ask " + sol(asks.reduce((a,b) => a < b ? a : b)) + " / " + TOKEN;
  }
  return <span class="wide-only">–</span>;
}

/** A kind is a route so Back returns to the same list after opening an account. */
export function Things(p: { chain: Chain; kind: string; place?: "markets" | "apps" }) {
  const things = directory(p.chain);
  const items = () => things.all().filter(t => !p.place || KINDS[t.kind].place === p.place);
  const totals = createMemo(() => {
    const counts = new Map<Kind, number>();
    for (const t of items()) counts.set(t.kind, (counts.get(t.kind) ?? 0) + 1);
    return counts;
  });
  const kinds = () => [...totals().keys()];
  const target = (kind: Kind) => totals().get(kind) === 1 && p.chain.link().is === "up"
    ? objectHref(items().find(t => t.kind === kind)!) : all + "/" + kind;
  const shown = () => p.kind ? items().filter(t => t.kind === p.kind) : items();
  const all = "#/" + (p.place ?? "network/accounts");
  return <Show when={things.read()} fallback={<p class="empty" role="status">Loading objects…</p>}>
    <Incomplete chain={p.chain} />
    <Show when={items().length} fallback={<Show when={!things.silent().length}>
      <p class="empty">No matching accounts on {p.chain.network()?.name}. Search for an account by address or <a href="#/network/batches">browse batches</a>.</p>
    </Show>}>
      <div class="object-directory">
        <nav aria-label="Object types">
          <a href={all} aria-current={!p.kind ? "page" : undefined}>{p.place === "markets" ? "All venues" : p.place === "apps" ? "App accounts" : "All types"} <span>{count(items().length)}</span></a>
          <For each={kinds()}>{k =>
            <a href={target(k)} aria-current={p.kind === k ? "page" : undefined}>{KINDS[k].many} <span>{count(totals().get(k)!)}</span></a>
          }</For>
        </nav>
        <label class="object-picker">Type
          <select onChange={e => { location.hash = e.currentTarget.value; }}>
            <option value={all} selected={!p.kind}>{p.place === "markets" ? "All venues" : p.place === "apps" ? "App accounts" : "All types"} ({count(items().length)})</option>
            <For each={kinds()}>{k => <option value={target(k)} selected={p.kind === k}>{KINDS[k].many} ({count(totals().get(k)!)})</option>}</For>
          </select>
        </label>
        <Show when={shown().length} fallback={<p class="empty">No objects of this type. <a href={all}>Show all objects</a></p>}>
          <table class="object-list" aria-label="Objects reported by the node">
            <thead><tr><th scope="col">{p.place === "markets" ? "Venue" : "Object"}</th><th scope="col">Address</th><th scope="col">State</th><th scope="col" class="n">{p.place === "markets" ? "Price" : "Linked accounts"}</th></tr></thead>
            <tbody><For each={shown()}>{t => {
              const linked = new Set(refs(t).map(r => r.address)).size;
              return <tr data-kind={KINDS[t.kind].many}>
                <td><a href={objectHref(t)}>{label(t)}</a><Show when={t.kind === "claims"}><small class="under">{KINDS[t.kind].one}</small></Show></td>
                <td><Copy text={base58(t.address)} what="the account address" head={5} tail={4} /></td>
                <td>{standing(t)}<Show when={venueSettlement(t)}>{mode => <small class="under">{mode()}</small>}</Show></td>
                <td class="n"><Show when={p.place === "markets"} fallback={<span class="object-link-count">{count(linked)}<span>{linked === 1 ? " linked account" : " linked accounts"}</span></span>}>{p.chain.link().is === "up" ? price(t) : "Offline"}</Show></td>
              </tr>;
            }}</For></tbody>
          </table>
        </Show>
      </div>
    </Show>
  </Show>;
}
