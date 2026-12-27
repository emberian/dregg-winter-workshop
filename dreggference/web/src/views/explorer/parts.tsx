// SPDX-License-Identifier: AGPL-3.0-or-later
// What the explorer's pages are written with: accounts, times, transactions on Solana, and what a transaction did in words.
import { For, type JSX, Show, createMemo } from "solid-js";
import { type Item, type Step, objectActs } from "../../batch";
import type { Chain } from "../../chain";
import { type Act, clock } from "../../explorer";
import { ago, base58, count, decimal, money, short, sol } from "../../format";
import { type PublicRecord, accountHref, called, directory, nameOf, objectHref, recordLink } from "../../objects";
import { Copy, CopyButton } from "../../ui";
import { Seen } from "../links";

/** An account of the ledger, by its 32 bytes in hex: by what it is called, where it is a pool, a book, a market or another thing of the network. */
export const Who = (p: { of: string; whole?: boolean }) => <a classList={{ who: !called(p.of) }} href={accountHref(p.of)} title={base58(p.of)}>{called(p.of) ?? (p.whole ? base58(p.of) : short(base58(p.of), 5, 4))}</a>;
/** An address on Solana, as Solana writes it. */
export const Above = (p: { chain: Chain; of: string }) => <Seen chain={p.chain} of={p.of} is="address"><span class="who" title={p.of}>{short(p.of, 5, 4)}</span></Seen>;
/** A transaction on Solana, by what it is called here. */
export const Sent = (p: { chain: Chain; of: string; children?: JSX.Element }) => <Seen chain={p.chain} of={p.of} is="tx"><span classList={{ who: !p.children }} title={p.of}>{p.children ?? short(p.of, 6, 4)}</span></Seen>;
/** A digest of 50 bytes, of which a narrow one leaves the last 18 empty. */
export const Key = (p: { of: string; what?: string }) => <Copy text={p.of.replace(/^(.{64})0{36}$/, "$1")} what={p.what ?? "the key's digest"} head={8} tail={6} />;

const exact = new Intl.DateTimeFormat(undefined, { dateStyle: "medium", timeStyle: "medium" });
export const day = (ms: number) => new Intl.DateTimeFormat(undefined, { dateStyle: "long" }).format(ms);
/** A local validator's clock can have a different epoch from this browser.
 * made_at is milliseconds, settled.at seconds. Compare slots on the same L1
 * if the two clocks disagree, without treating the newest batch as "now". */
export function When(p: { at: number | null | undefined; chain?: Chain; slot?: number | null | undefined; slotMs?: number | null | undefined }) {
  const elapsed = () => {
    const tip = p.chain?.status()?.l1_slot, slot = p.slot;
    if (tip == null || slot == null || tip < slot || p.chain?.link().is !== "up") return;
    const n = tip - slot;
    return { n, ms: p.slotMs && p.slotMs > 0 ? n * p.slotMs : undefined };
  };
  const text = () => {
    const d = elapsed(), now = clock(), at = p.at;
    if (d && d.ms !== undefined && (!at || Math.abs(now - at - d.ms) > 3_600_000)) return "≈ " + ago(now - d.ms, now);
    if (d && (!at || at > now + 60_000 || d.ms === undefined && now - at > 86_400_000)) return d.n === 0 ? "Current slot" : count(d.n) + (d.n === 1 ? " slot ago" : " slots ago");
    if (!at) return "–";
    return at > now + 60_000 || !d && now - at > 48 * 3_600_000 ? day(at) : ago(at, now);
  };
  return <Show when={p.at} fallback={text()}>{at => <time dateTime={new Date(at()).toISOString()} title={exact.format(at())}>{text()}</time>}</Show>;
}
export const seconds = (at: number | null | undefined) => at ? at * 1000 : undefined;

const all = <K extends Item["is"]>(s: Step, is: K) => s.items.filter((i): i is Extract<Item, { is: K }> => i.is === is);
const abs = (n: bigint) => n < 0n ? -n : n;

/** Directory names and inferred acts are separate from the amounts checked in the tape. */
export function Told(p: { chain: Chain; step: Step; pool: string | null }) {
  const acts = createMemo(() => objectActs(p.step, directory(p.chain).at));
  return <Show when={acts().length} fallback={<Summary step={p.step} />}>
    <For each={acts()}>{({ thing, act, detail }, i) => <>
      {i() > 0 && ", "}{act} <a href={objectHref(thing)}>{thing.kind === "notes" ? "Shielded pool" : nameOf(thing)}</a>
      {detail && <small> ({detail})</small>}
    </>}</For>
    <For each={all(p.step, "exit")}>{exit => <> · Withdrew {sol(exit.lamports)} to <Above chain={p.chain} of={base58(exit.to)} /> on Solana</>}</For>
    <Show when={p.step.items.some(i => i.is === "upgrade" || i.is === "call")}> · <Summary step={p.step} /></Show>
  </Show>;
}

function Summary(p: { step: Step }) {
  const legs = all(p.step, "leg"), from = legs.filter(l => l.lamports < 0n), to = legs.filter(l => l.lamports > 0n), exits = all(p.step, "exit"), up = all(p.step, "upgrade")[0], tokens = legs.some(l => l.amount !== 0n);
  const first = p.step.items[0];
  if (up) return <><Who of={up.account} /> replaced its key</>;
  if (all(p.step, "call").length) return <>A message from Solana ran, paid for by <Who of={all(p.step, "call")[0]!.from} /></>;
  if (exits.length === 1 && from[0]) return <><Who of={from[0].account} /> withdrew {sol(exits[0]!.lamports)} to Solana</>;
  if (exits.length > 1) return <>{exits.length} withdrawals to Solana</>;
  if (!tokens && from.length === 1 && to.length === 1) return <><Who of={from[0]!.account} /> sent {sol(to[0]!.lamports)} to <Who of={to[0]!.account} /></>;
  if (legs.length) return <>{legs.length === 1 ? <><Who of={legs[0]!.account} /> updated its state</> : <>{legs.length} accounts traded or updated</>}</>;
  if (first?.is === "deposit") return <><Who of={first.to} /> received {sol(first.lamports)} from Solana</>;
  if (first?.is === "created") return <>{first.account ? <Who of={first.account} /> : "An account"} was opened</>;
  if (first?.is === "returned") return <>{sol(first.lamports)} went back to Solana</>;
  if (first?.is === "drawn") return <>{sol(first.lamports)} of fees went to whoever settled the batch</>;
  if (first?.is === "arrival") return <><Who of={first.account} /> arrived from Solana</>;
  if (first?.is === "tokens") return <>{decimal(first.amount, first.decimals)} of a Solana token went back to Solana</>;
  if (first?.is === "brought") return <><Who of={first.to} /> received {decimal(first.amount, first.decimals)} of a Solana token from Solana</>;
  return <>{count(p.step.items.length)} changes</>;
}

/** What a step did to one account, and by how many lamports it changed. */
export function seenBy(s: Step, key: string): { what: JSX.Element; lamports: bigint | null } {
  const mine = all(s, "leg").filter(l => l.account === key), lamports = mine.reduce((n, l) => n + l.lamports, 0n);
  const others = all(s, "leg").filter(l => l.account !== key && l.lamports !== 0n && l.lamports > 0n !== lamports > 0n), exit = all(s, "exit"), deposit = all(s, "deposit").find(d => d.to === key);
  if (deposit) return { what: "Deposit from Solana", lamports: deposit.lamports };
  if (all(s, "upgrade").some(u => u.account === key)) return { what: "Key replaced", lamports: mine.length ? lamports : null };
  if (all(s, "created").some(c => c.account === key)) return { what: "Account opened", lamports: null };
  const arrival = all(s, "arrival").find(a => a.account === key);
  if (arrival) return { what: "Arrived from Solana", lamports: arrival.lamports };
  if (mine.length && lamports < 0n && exit.length) return { what: exit.length === 1 ? <>Withdrawal to <Who of={exit[0]!.to} /> on Solana</> : count(exit.length) + " withdrawals to Solana", lamports };
  if (mine.length && lamports !== 0n) return { what: others.length === 1 ? <>{lamports < 0n ? "Sent to" : "Received from"} <Who of={others[0]!.account} /></> : lamports < 0n ? "Sent" : "Received", lamports };
  if (mine.length) return { what: "Updated", lamports: 0n };
  const held = all(s, "account").find(a => a.account === key), call = all(s, "call").find(c => c.from === key);
  if (held) return { what: "Changed by a message", lamports: (held.now?.lamports ?? 0n) - (held.was?.lamports ?? 0n) };
  return { what: call ? "Sent a message from Solana" : "In this transaction", lamports: null };
}
export const Change = (p: { of: bigint | null }) => <Show when={p.of !== null} fallback="–"><span data-tone={p.of! > 0n ? "good" : undefined}>{p.of! > 0n ? "+" : ""}{sol(p.of!)}</span></Show>;

/** All that a step has, line by line. */
export function Lines(p: { chain: Chain; step: Step; pool: string | null; from?: (i: Item) => JSX.Element; paid?: (i: Item) => JSX.Element }) {
  return <ul class="items"><For each={p.step.items}>{i => <Line {...p} of={i} />}</For></ul>;
}
function Line(p: { of: Item; pool: string | null; chain: Chain; from?: (i: Item) => JSX.Element; paid?: (i: Item) => JSX.Element }) {
  const i = p.of, has = (h: { lamports: bigint; asset: string; tokens: bigint } | null) => h ? sol(h.lamports) + (h.asset !== "0" ? ", " + money(h.asset, h.tokens, p.pool) : "") : "nothing";
  switch (i.is) {
    case "deposit": return <li><b>In</b><span><Who of={i.to} /> +{sol(i.lamports)} from Solana{i.made && ", as a new account"}{p.from?.(i)}</span></li>;
    case "arrival": return <li><b>In</b><span>Solana account <Who of={i.account} /> arrives with {sol(i.lamports)}{p.from?.(i)}</span></li>;
    case "call": return <li><b>In</b><span>Message from Solana, paid for by <Who of={i.from} /> with {sol(i.lamports)}{p.from?.(i)}</span></li>;
    case "returned": return <li><b>Back</b><span>{sol(i.lamports)} that could not be taken in returns to Solana{p.paid?.(i)}</span></li>;
    case "tokens": return <li><b>Back</b><span>{decimal(i.amount, i.decimals)} of token <Above chain={p.chain} of={base58(i.mint)} /> returns to <Above chain={p.chain} of={base58(i.back)} /> on Solana: its mint is not registered here, or the account has no room for it{p.paid?.(i)}</span></li>;
    case "brought": return <li><b>In</b><span><Who of={i.to} /> +{decimal(i.amount, i.decimals)} of token <Above chain={p.chain} of={base58(i.mint)} /> from Solana{p.from?.(i)}</span></li>;
    case "sent": return <li><b>Out</b><span>{decimal(i.amount, i.decimals)} of token <Above chain={p.chain} of={base58(i.mint)} /> to <Above chain={p.chain} of={base58(i.to)} /> on Solana{p.paid?.(i)}</span></li>;
    case "account": return <li><b>Account</b><span><Who of={i.account} /> {has(i.was)} → {has(i.now)}</span></li>;
    case "leg": return <li><b>Update</b><span><Who of={i.account} /> {i.lamports !== 0n && <span data-tone={i.lamports > 0n ? "good" : undefined}>{i.lamports > 0n ? "+" : ""}{sol(i.lamports)}</span>}{i.amount !== 0n && <> {i.amount > 0n ? "+" : "−"}{money(i.asset, abs(i.amount), p.pool)}</>}{i.lamports === 0n && i.amount === 0n && "new state"}
      <small class="under">For number {count(i.nonce)} of this account, authorized by {i.signed ? p.chain.status()?.settled_by === "proof" ? "a one-time signature that the proof checks" : "a one-time signature that the network's members checked" : "a signature or proof that the network's members checked"}{i.floor && ", under its fixed minimum rule"}</small></span></li>;
    case "exit": return <li><b>Out</b><span>{sol(i.lamports)} to <Above chain={p.chain} of={base58(i.to)} /> on Solana{p.paid?.(i)}</span></li>;
    case "drawn": return <li><b>Out</b><span>{sol(i.lamports)} of the ledger's fees to whoever settles this batch on Solana{p.paid?.(i)}</span></li>;
    case "fee": return <Show when={i.lamports}><li><b>Fee</b><span>{sol(i.lamports)}</span></li></Show>;
    case "created": return <li><b>Opened</b><span>{i.account ? <Who of={i.account} /> : "An account"} under key <Key of={i.key} />{i.floor && <> and minimum rule <Key of={i.floor} /></>}</span></li>;
    case "upgrade": return <li data-is="upgrade"><b>New key</b><span><Who of={i.account} /> replaces key <Key of={i.from} /> with <Key of={i.to} />{i.floor ? <>, which a proof shows to keep its minimum rule <Key of={i.floor} /></> : ", with its owner's signature"}</span></li>;
  }
}

/** What a transaction on Solana did to the vault, where it is neither a deposit nor a payment. */
export function acted(a: Act): string | undefined {
  switch (a.is) {
    case "opened": return "Vault opened";
    case "handed_over": return `Committee handed over to epoch ${a.epoch}: ${(a.members as string[]).length || "the same"} members, ${a.quorum} signatures needed`;
    case "staked": return `Staked ${decimal(BigInt(a.amount as string), 6)} DREGG`;
    case "unstaked": return `Took ${decimal(BigInt(a.amount as string), 6)} DREGG out of stake`;
    case "released": return "Stake paid back";
    case "slashed": return "Stake taken for a fault";
    case "certified": return "Stakers certified a batch";
    case "frozen": return "Vault frozen for good";
    case "settled": return `Settled batch ${a.seq}`;
    case "paid": return `Paid out ${sol(a.lamports as string)} of batch ${a.seq}`;
    case "deposit": return `Deposit of ${sol(a.lamports as string)}`;
    case "entry": return `Brought in a ${a.what}`;
    case "reclaimed": return "Deposit returned by the frozen vault";
    case "escaped": return "Account paid out by the frozen vault";
  }
}

/** Requests listed in docs/guide/http-api.md. A copied URL goes to the current node. */
export function Reference(p: { chain: Chain; paths: string[]; children?: JSX.Element }) {
  return <>
    <Show when={p.children}>{content => <details class="settings">
      <summary>What is proved</summary>
      {content()}
    </details>}</Show>
    <details class="settings">
      <summary>Read via API</summary>
      <For each={p.paths}>{path => <p class="actions">
        <code>GET {path}</code>
        <CopyButton text={p.chain.url() + path} name="Copy URL" />
      </p>}</For>
      <a href="#/docs/http-api">Node API reference</a>
    </details>
  </>;
}

export function RecordLink(p: { item: PublicRecord }) {
  const link = () => recordLink(p.item);
  return <a href={link().href}>{link().text}</a>;
}

/** A model result, separate from the status of an individual record. */
export function BookScope() {
  return <p>Under the book’s signature, claim and hash assumptions, an accepted batch follows the ledger rules between its two state roots.{" "}
    <a href="https://github.com/emberian/dregg-winter-workshop/blob/main/panzk/lean/PanZk/Zkvm/SolanaSquaredBook/Sound.lean"><code>settles_with_claims</code></a>{" "}
    <a href="#/docs/architecture/what-is-proved">Assumptions and scope</a></p>;
}
