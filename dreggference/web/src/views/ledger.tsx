// SPDX-License-Identifier: AGPL-3.0-or-later
// The ledger as this browser has checked it: the vault, the batches with what each did, and one account under the last header.
import { For, Match, Show, Switch, createResource, createSignal } from "solid-js";
import { address32, unhex } from "../../wallet-ext/src/wire";
import { type Holds, type Item, type Step, rule } from "../batch";
import { type Chain, type Checked, checker } from "../chain";
import { about, base58, count, money, ms, said, short, size, sol } from "../format";
import { Copy, type Fact, Facts, Field, Panel, bad } from "../ui";
import { MadeBy, OrdersOf, SealedOrders, orders, producer } from "./producers";

export function Ledger(p: { chain: Chain; at: string }) {
  return <Switch fallback={<Overview chain={p.chain} />}>
    <Match when={/^\d+$/.test(p.at) && p.at}>{at => <Batch chain={p.chain} seq={Number(at())} />}</Match>
    <Match when={p.at.startsWith("account/") && p.at.slice(8)}>{at => <Account chain={p.chain} address={at()} />}</Match>
  </Switch>;
}

/** What a batch did, in a line. */
function summary(all: readonly Step[]): string {
  const n = (f: (i: Item) => boolean) => all.flatMap(s => s.items).filter(f).length;
  const out = n(i => i.is === "exit"), paid = all.filter(t => t.digest && t.items[0]?.is !== "call" && !t.items.some(i => i.is === "exit" || i.is === "upgrade")).length;
  return [[n(i => i.is === "deposit" || i.is === "arrival" || i.is === "call"), "deposit from Solana", "deposits from Solana"], [paid, "payment", "payments"],
    [n(i => i.is === "created"), "account opened", "accounts opened"], [n(i => i.is === "upgrade"), "key changed", "keys changed"], [out, "withdrawal to Solana", "withdrawals to Solana"], [n(i => i.is === "returned"), "deposit returned", "deposits returned"]]
    .filter(x => x[0]).map(x => `${x[0]} ${x[0] === 1 ? x[1] : x[2]}`).join(", ") || "Nothing but the clock";
}

function Overview(p: { chain: Chain }) {
  const { chain } = p, vault = () => chain.status()?.vault, [query, setQuery] = createSignal(""), [wrong, setWrong] = createSignal("");
  const go = (e: Event) => {
    e.preventDefault();
    const q = query().trim();
    try { location.hash = /^\d{1,15}$/.test(q) ? "#/ledger/" + q : "#/ledger/account/" + (address32(q), q); setWrong(""); } catch { setWrong(q ? "That is neither a batch number nor an address." : "Enter a batch number or an address."); }
  };
  /** Of what the node says of the last batches the newest, and of the others what it said when this page read them. */
  const sealed = (c: Checked) => chain.status()?.sealed?.batches.find(b => b.seq === c.seq) ?? c.raw.sealed;
  const final = (seq: number) => { const f = chain.producers()?.final; return !!f && seq <= f.seq; };
  const total = () => Number(chain.state()?.batches ?? 0), left = () => total() - (vault()?.seq ?? 0);
  return <>
    <h1>Explorer</h1>
    <form class="search" onSubmit={go}><Field name="Batch or account" value={query()} set={setQuery} placeholder="A number or an address" /><button type="submit">Look up</button><p class="outcome" data-is="failed" role="status">{wrong()}</p></form>
    <Show when={vault()?.solvent === false}><p class="banner" role="alert">The vault on Solana holds {sol(vault()!.held_lamports)} and owes {sol(vault()!.owed_lamports ?? "0")}.</p></Show>
    <Show when={bad(chain.light())}>{e => <p class="banner" role="alert">This page does not accept the node's last state: {e()}</p>}</Show>
    <Panel title="Batches" note={<><Show when={vault()} fallback="Solana has not been read yet. ">{left() > 0 ? `Solana has ${left() === 1 ? "one batch" : count(left()) + " batches"} left to settle, ${about(chain.settles(total() - 1).seconds)}. ` : total() ? "Solana has settled all of them. " : ""}</Show>Your browser checked the {chain.producers() ? "producers'" : "committee's"} signatures and every byte of data in each row.{chain.producers() && " The node found out who made it, whether it is final and what became of sealed orders."}</>}>
      <Show when={chain.batches().length} fallback={<p class="empty">There are no batches yet. {chain.producers() ? "The first producer to win a slot makes one." : "The first payment makes one."}</p>}>
        <table class="batches"><thead><tr><th scope="col">Batch</th><th scope="col">What happened</th><Show when={chain.producers()}><th scope="col">Made by</th></Show><Show when={chain.status()?.sealed}><th scope="col" class="wide-only">Sealed orders</th></Show><th scope="col" class="wide-only">Data</th><th scope="col">On Solana</th></tr></thead>
          <tbody><For each={chain.batches()}>{b => <Show when={!("error" in b) && b as Checked} fallback={<tr data-bad=""><td><a href={"#/ledger/" + b.seq}>{b.seq}</a></td><td colspan="5">{bad(b)}</td></tr>}>{c => <tr>
            <td><a href={"#/ledger/" + c().seq}>{count(c().seq)}</a></td><td>{summary(c().steps)}</td>
            <Show when={chain.producers()}><td>{c().raw.block ? <>{producer(c().raw.block!.producer)}, slot {count(c().raw.block!.slot)}</> : "The node does not know"}</td></Show>
            <Show when={chain.status()?.sealed}><td class="wide-only">{orders(sealed(c()))}</td></Show><td class="n wide-only">{size(c().raw.data_hex.length / 2)}</td>
            <td>{chain.settles(c().seq).done ? "Settled" : <span class="waits">{!chain.producers() ? "Waiting" : final(c().seq) ? "Final, waiting" : "Not final yet"}</span>}</td></tr>}</Show>}</For></tbody></table>
        <Show when={total() > chain.batches().length}><p class="fine">These are the newest {chain.batches().length} of {count(total())}. Look up an older one by its number.</p></Show>
      </Show>
    </Panel>
    <Show when={chain.status()?.sealed}>{s => <SealedOrders of={s()} now={chain.round()} many={!!chain.producers()} />}</Show>
  </>;
}

const Who = (p: { of: string }) => <a class="who" href={"#/ledger/account/" + base58(p.of)} title={base58(p.of)}>{short(base58(p.of), 5, 4)}</a>;
/** A digest of 50 bytes, of which a narrow one leaves the last 18 empty. */
const Key = (p: { of: string }) => <Copy text={p.of.replace(/^(.{64})0{36}$/, "$1")} what="the key's digest" head={8} tail={6} />;

function Line(p: { of: Item; pool: string | null }) {
  const i = p.of, has = (h: Holds) => h ? sol(h.lamports) + (h.asset !== "0" ? ", " + money(h.asset, h.tokens, p.pool) : "") : "nothing";
  const moved = (n: bigint) => (n > 0n ? "+" : "") + sol(n);
  switch (i.is) {
    case "deposit": return <li><b>In</b><span><Who of={i.to} /> gets {sol(i.lamports)} from Solana{i.made && ", as a new account"}</span></li>;
    case "arrival": return <li><b>In</b><span>the Solana account <Who of={i.account} /> arrives with {sol(i.lamports)}</span></li>;
    case "call": return <li><b>In</b><span>a message from Solana, paid for by <Who of={i.from} /> with {sol(i.lamports)}</span></li>;
    case "returned": return <li><b>Back</b><span>{sol(i.lamports)} that could not be taken in returns to Solana</span></li>;
    case "account": return <li><b>Account</b><span><Who of={i.account} /> {has(i.was)} → {has(i.now)}</span></li>;
    case "leg": return <li><b>Update</b><span><Who of={i.account} /> {i.lamports !== 0n && moved(i.lamports)}{i.amount !== 0n && <> {i.amount > 0n ? "+" : "−"}{money(i.asset, i.amount < 0n ? -i.amount : i.amount, p.pool)}</>}{i.lamports === 0n && i.amount === 0n && "new state"}, update {i.nonce.toString()}, by {i.signed ? "a one-time signature" : "a proof or signature the network's members checked"}{i.floor && ", under a floor"}</span></li>;
    case "exit": return <li><b>Out</b><span>{sol(i.lamports)} to <Who of={i.to} /> on Solana</span></li>;
    case "fee": return <li><b>Fee</b><span>{sol(i.lamports)}</span></li>;
    case "created": return <li><b>Opened</b><span>{i.account ? <Who of={i.account} /> : "an account"} under key <Key of={i.key} />{i.floor && <> and floor <Key of={i.floor} /></>}</span></li>;
    case "upgrade": return <li data-is="upgrade"><b>New key</b><span><Who of={i.account} /> replaces key <Key of={i.from} /> with <Key of={i.to} />{i.floor ? <>, which a proof shows to keep its floor <Key of={i.floor} /></> : ", by its owner's consent"}</span></li>;
  }
}

function Batch(p: { chain: Chain; seq: number }) {
  // Until there is a network there is nothing to check a batch against.
  const [got] = createResource(() => p.chain.network() && { seq: p.seq }, ({ seq }) => p.chain.batches().find((b): b is Checked => b.seq === seq && !("error" in b)) ?? p.chain.batch(seq));
  const settled = () => (p.chain.status()?.vault?.seq ?? 0) > p.seq, pool = () => p.chain.state()?.of?.asset ?? null;
  return <>
    <p class="crumbs"><a href="#/ledger">Explorer</a><Show when={p.seq > 0}><a href={"#/ledger/" + (p.seq - 1)}>Batch {p.seq - 1}</a></Show><Show when={p.seq + 1 < Number(p.chain.state()?.batches ?? 0)}><a href={"#/ledger/" + (p.seq + 1)}>Batch {p.seq + 1}</a></Show></p>
    <h1>Batch {count(p.seq)}</h1>
    <Show when={!got.error} fallback={<p class="banner" role="alert">{said(got.error)}</p>}><Show when={got()} fallback={<p class="empty">Reading and checking it…</p>}>{b => <>
      <p class="lead">{settled() ? "Settled on Solana." : <>Not settled on Solana yet: {about(p.chain.settles(p.seq).seconds)} left.</>} {b().signers} {p.chain.producers() ? "producers" : "committee members"} signed it. This browser checked all {size(b().raw.data_hex.length / 2)} of its data in {ms(b().ms)}.</p>
      <div class="columns">
        <Panel title="What happened" class="wide"><For each={b().steps.filter(s => s.items.length)} fallback={<p class="empty">No payments. The batch only moved the network's clock.</p>}>{s => <div class="step">
          <Show when={s.digest}>{d => <p class="step-of">Transaction <Copy text={d()} what="the transaction's digest" head={10} tail={6} /></p>}</Show><ul class="items"><For each={s.items}>{i => <Line of={i} pool={pool()} />}</For></ul></div>}</For></Panel>
        <div class="stack"><MadeBy of={b().raw} chain={p.chain} /><OrdersOf of={b().raw} chain={p.chain} />
        <Panel title="Header"><Facts of={[["State before", <Key of={b().header.prevState} />], ["State after", <Key of={b().header.postState} />], ["Data commitment", <Copy text={b().header.zoda} what="the 144-byte commitment" head={8} tail={6} />],
          ["Deposits taken so far", count(b().header.inbox)], ["Pays out on Solana", sol(b().header.exitsTotal)], ["Withdrawals root", <Key of={b().header.exitsRoot} />], ["Epoch", b().header.epoch.toString()]] as Fact[]} /></Panel></div>
      </div></>}</Show></Show>
  </>;
}

type Shown = { seq: string; lamports: string; asset: string; tokens: string; nonce: string | null; commitment: string | null; held: { owner: string; data: string; number: string } | null };

function Account(p: { chain: Chain; address: string }) {
  const [got] = createResource(() => p.chain.network() && { address: p.address, batches: p.chain.state()?.batches, anchor: p.chain.network()!.anchor }, async ({ address, anchor }) => {
    const key = address32(address), a = await p.chain.node().account(key);
    if (a === null) return null;
    const e = a.escape, opening = e.self ?? e.signer ?? e.one_time ?? e.owner ?? e.runs ?? e.treasury;
    if (!opening) throw new Error("The node does not open the account.");
    const shown = (await checker()).call<Shown>({ verifyAccount: { anchor, account: { address: key, opening, held: a.owner_hex === null ? null : { owner: a.owner_hex, data: a.data_hex, number: a.number } } } }, unhex(a.package_hex));
    return { key, shown, rule: rule(opening) };
  });
  const pool = () => p.chain.state()?.of?.asset ?? null;
  // What this page has read. An older upgrade is in an older batch.
  const upgrades = () => p.chain.batches().flatMap(b => "error" in b ? [] : b.steps.flatMap(s => s.items).filter((i): i is Extract<Item, { is: "upgrade" }> => i.is === "upgrade" && base58(i.account) === p.address).map(i => ({ seq: b.seq, i })));
  const own = (key: string) => key === p.chain.state()?.of?.account ? "The shielded account: every private note is in it" : key === p.chain.state()?.of?.pool.slice(0, 64) ? "The public pool" : undefined;
  return <>
    <p class="crumbs"><a href="#/ledger">Explorer</a></p>
    <h1 class="mono">{short(p.address, 12, 8)}</h1>
    <Show when={!got.error} fallback={<p class="banner" role="alert">{said(got.error)}</p>}>
      <Show when={got.latest !== undefined} fallback={<p class="empty">Reading and checking it…</p>}>
        <Show when={got.latest} fallback={<p class="empty">The node has no account at this address. A node could hide one, and this page has no way to prove that it did not.</p>}>{a => <div class="columns">
          <Panel title={own(a().key) ?? "Balance"} class="wide" side={<small>as of batch <a href={"#/ledger/" + a().shown.seq}>{a().shown.seq}</a></small>}>
            <p class="amount">{sol(a().shown.lamports)}<Show when={a().shown.tokens !== "0"}> <span>and {money(a().shown.asset, a().shown.tokens, pool())}</span></Show></p>
            <Facts of={[["Address", <Copy text={p.address} what="the address" head={16} tail={12} />],
              ...(a().shown.held ? [["Program", <Copy text={base58(a().shown.held!.owner)} what="the program" />], ["Data", size(a().shown.held!.data.length / 2)], ["Left Solana as", "departure " + a().shown.held!.number]] as Fact[] : []),
              ...(a().rule ? [["Key", <Key of={a().rule!.key} />], ["Updates signed", a().shown.nonce ?? "–"]] as Fact[] : [])]} />
            <Show when={a().shown.held?.data}>{d => <pre class="data">{d().slice(0, 2048).match(/.{1,64}/g)!.join("\n")}{d().length > 2048 ? "\n…" : ""}</pre>}</Show>
          </Panel>
          <Show when={a().rule}>{r => <Panel title="Key" note={r().floor ? "This account can replace its own key. A new key is accepted when a proof shows that it still meets the account's fixed minimum rule and the owner agrees." : "Its owner can replace the key at any time."}>
            <Facts of={[...(r().floor ? [["Minimum rule", <Key of={r().floor!} />]] as Fact[] : []), ["Current key", <Key of={r().key} />]] as Fact[]} />
            <ul class="items"><For each={upgrades()} fallback={<li><span>The key has not changed in the batches this page has read.</span></li>}>{u => <li data-is="upgrade"><b><a href={"#/ledger/" + u.seq}>Batch {u.seq}</a></b><span><Key of={u.i.from} /> → <Key of={u.i.to} /></span></li>}</For></ul>
          </Panel>}</Show>
        </div>}</Show>
      </Show>
    </Show>
  </>;
}
