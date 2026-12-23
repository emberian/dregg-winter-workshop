// SPDX-License-Identifier: AGPL-3.0-or-later
// The ledger as this browser has checked it: the vault, the batches with what each did, and one account under the last header.
import { For, Match, Show, Switch, createResource, createSignal } from "solid-js";
import { address32, unhex } from "../../wallet-ext/src/wire";
import { type Holds, type Item, type Step, rule } from "../batch";
import { type Chain, type Checked, checker } from "../chain";
import { ago, base58, count, decimal, money, ms, said, short, size, sol, some } from "../format";
import { Copy, type Fact, Facts, Field, Panel, Plate, bad } from "../ui";

export function Ledger(p: { chain: Chain; at: string }) {
  return <Switch fallback={<Overview chain={p.chain} />}>
    <Match when={/^\d+$/.test(p.at) && p.at}>{at => <Batch chain={p.chain} seq={Number(at())} />}</Match>
    <Match when={p.at.startsWith("account/") && p.at.slice(8)}>{at => <Account chain={p.chain} address={at()} />}</Match>
  </Switch>;
}

/** Solana's slots as time, at 0.4 s each. */
const days = (slots: number) => { const h = slots * 0.4 / 3600; return h >= 48 ? some(Math.floor(h / 24), "day") : some(Math.floor(h), "hour"); };

/** What a batch did, in a line. */
function summary(all: readonly Step[]): string {
  const n = (f: (i: Item) => boolean) => all.flatMap(s => s.items).filter(f).length;
  return [[n(i => i.is === "deposit" || i.is === "arrival" || i.is === "call"), "in from Solana", "in from Solana"], [all.filter(s => s.digest && s.items[0]?.is !== "call").length, "transaction", "transactions"],
    [n(i => i.is === "created"), "account opened", "accounts opened"], [n(i => i.is === "upgrade"), "key upgrade", "key upgrades"], [n(i => i.is === "exit" || i.is === "returned"), "out to Solana", "out to Solana"]]
    .filter(x => x[0]).map(x => `${x[0]} ${x[0] === 1 ? x[1] : x[2]}`).join(", ") || "time passed";
}

function Overview(p: { chain: Chain }) {
  const { chain } = p, vault = () => chain.status()?.vault, [query, setQuery] = createSignal(""), [wrong, setWrong] = createSignal("");
  const go = (e: Event) => {
    e.preventDefault();
    const q = query().trim();
    try { location.hash = /^\d{1,15}$/.test(q) ? "#/ledger/" + q : "#/ledger/account/" + (address32(q), q); setWrong(""); } catch { setWrong("Neither a batch's number nor an address."); }
  };
  return <>
    <h1>Every batch, checked in this browser</h1>
    <dl class="plates">
      <Plate name="Certified" value={chain.state() && count(BigInt(chain.state()!.batches))} note={`batches, to slot ${chain.state()?.slot ?? "–"}`} />
      <Plate name="Settled on Solana" value={vault() ? count(vault()!.seq) : undefined} note={vault() ? some(vault()!.deposits_waiting, "deposit") + " waiting" : "Solana not seen yet"} />
      <Plate name="In the vault" value={vault() ? decimal(BigInt(vault()!.held_lamports), 9) : undefined} tone={vault()?.solvent === false ? "bad" : undefined}
        note={vault()?.owed_lamports ? `SOL; it owes ${decimal(BigInt(vault()!.owed_lamports!), 9)}` : "SOL"} />
      <Plate name="Without its committee" value={vault() ? vault()!.frozen ? "Frozen" : vault()!.wind_slots_left == null ? "Stays" : days(vault()!.wind_slots_left!) : undefined} tone={vault()?.frozen ? "bad" : undefined}
        note={vault()?.frozen ? "accounts leave by the last settled state" : vault()?.wind_slots_left == null ? "nobody can freeze this vault" : "with no batch settled, and anybody may freeze it"} />
    </dl>
    <form class="search" onSubmit={go}><Field name="Batch or account" value={query()} set={setQuery} placeholder="A number, or a Solana address" /><button type="submit">Open</button><p class="outcome" data-is="failed" role="status">{wrong()}</p></form>
    <Show when={bad(chain.light())}>{e => <p class="banner" role="alert">This page does not accept the node's last state: {e()}</p>}</Show>
    <div class="columns">
      <Panel title="Batches" class="wide" note="Each row was checked here: a quorum of the committee signed the header, and the published bytes are the ones it commits to.">
        <Show when={chain.batches().length} fallback={<p class="empty">No batch is certified yet.</p>}>
          <div class="scroll"><table><thead><tr><th scope="col">Batch</th><th scope="col">What it did</th><th scope="col">Data</th><th scope="col">Signed</th><th scope="col">Solana</th></tr></thead>
            <tbody><For each={chain.batches()}>{b => <Show when={!("error" in b) && b as Checked} fallback={<tr data-bad=""><td><a href={"#/ledger/" + b.seq}>{b.seq}</a></td><td colspan="4">{bad(b)}</td></tr>}>{c => <tr>
              <td><a href={"#/ledger/" + c().seq}>{count(c().seq)}</a></td><td>{summary(c().steps)}</td><td class="n">{size(c().raw.data_hex.length / 2)}</td><td class="n">{c().signers}</td>
              <td>{(vault()?.seq ?? 0) > c().seq ? "settled" : <span class="waits">waiting</span>}</td></tr>}</Show>}</For></tbody></table></div>
        </Show>
      </Panel>
      <div class="stack">
        <Panel title="Now"><Show when={chain.seen().length} fallback={<p class="empty">Certificates and settlements appear here as they happen.</p>}>
          <ul class="log"><For each={chain.seen().slice(0, 12)}>{e => <li><strong>{e.text}</strong><span>{ago(e.at)}</span></li>}</For></ul></Show></Panel>
        <Network chain={chain} />
      </div>
    </div>
  </>;
}

function Network(p: { chain: Chain }) {
  const n = () => p.chain.network()!;
  const [anchor] = createResource(() => p.chain.network()?.anchor, async a => (await checker()).call<{ epoch: string; committeeSize: number; faultBound: number; quorum: number }>({ anchor: { anchor: a } }));
  return <Panel title="Network"><Facts of={[["Name", n().name], ["Vault", <Copy text={base58(n().vault)} what="the vault's address" />], ["Program", <Copy text={base58(n().bridge)} what="the program's address" />],
    ["Committee", anchor() ? `${anchor()!.quorum} of ${anchor()!.committeeSize} sign, epoch ${anchor()!.epoch}` : "–"], ["Solana programs", n().solana === null ? "none run here" : n().programs.length ? <For each={n().programs}>{a => <Copy text={base58(a)} what="a program's address" />}</For> : "none yet"]]} /></Panel>;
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
    case "leg": return <li><b>Update</b><span><Who of={i.account} /> {i.lamports !== 0n && moved(i.lamports)}{i.amount !== 0n && <> {i.amount > 0n ? "+" : "−"}{money(i.asset, i.amount < 0n ? -i.amount : i.amount, p.pool)}</>}{i.lamports === 0n && i.amount === 0n && "new state"}, update {i.nonce.toString()}, by {i.signed ? "a one-time signature" : "a proof or signature the committee checked"}{i.floor && ", under a floor"}</span></li>;
    case "exit": return <li><b>Out</b><span>{sol(i.lamports)} to <Who of={i.to} /> on Solana</span></li>;
    case "fee": return <li><b>Fee</b><span>{sol(i.lamports)}</span></li>;
    case "created": return <li><b>Opened</b><span><Who of={i.account} /> under key <Key of={i.key} />{i.floor && <> and floor <Key of={i.floor} /></>}</span></li>;
    case "upgrade": return <li data-is="upgrade"><b>New key</b><span><Who of={i.account} /> replaces key <Key of={i.from} /> with <Key of={i.to} />{i.floor ? <>, which a proof shows to keep its floor <Key of={i.floor} /></> : ", by its owner's consent"}</span></li>;
  }
}

function Batch(p: { chain: Chain; seq: number }) {
  // Until there is a network there is nothing to check a batch against.
  const [got] = createResource(() => p.chain.network() && { seq: p.seq }, ({ seq }) => p.chain.batches().find((b): b is Checked => b.seq === seq && !("error" in b)) ?? p.chain.batch(seq));
  const settled = () => (p.chain.status()?.vault?.seq ?? 0) > p.seq, pool = () => p.chain.state()?.of?.asset ?? null;
  return <>
    <p class="crumbs"><a href="#/ledger">Ledger</a><Show when={p.seq > 0}><a href={"#/ledger/" + (p.seq - 1)}>← {p.seq - 1}</a></Show><Show when={p.seq + 1 < Number(p.chain.state()?.batches ?? 0)}><a href={"#/ledger/" + (p.seq + 1)}>{p.seq + 1} →</a></Show></p>
    <h1>Batch {count(p.seq)}</h1>
    <Show when={!got.error} fallback={<p class="banner" role="alert">{said(got.error)}</p>}><Show when={got()} fallback={<p class="empty">Reading and checking it…</p>}>{b => <>
      <ol class="track big"><li data-done="">certified by {b().signers} members</li><li data-done="">all {size(b().raw.data_hex.length / 2)} of data checked in {ms(b().ms)}</li><li data-done={settled() ? "" : undefined}>{settled() ? "settled on Solana" : "not settled on Solana yet"}</li></ol>
      <div class="columns">
        <Panel title="What it did" class="wide"><For each={b().steps.filter(s => s.items.length)} fallback={<p class="empty">The ledger's clock moved by a slot, and nothing else.</p>}>{s => <div class="step">
          <Show when={s.digest}>{d => <p class="step-of">Transaction <Copy text={d()} what="the transaction's digest" head={10} tail={6} /></p>}</Show><ul class="items"><For each={s.items}>{i => <Line of={i} pool={pool()} />}</For></ul></div>}</For></Panel>
        <Panel title="Header"><Facts of={[["State before", <Key of={b().header.prevState} />], ["State after", <Key of={b().header.postState} />], ["Data roots", <Copy text={b().header.zoda} what="the 144-byte commitment" head={8} tail={6} />],
          ["Taken in", some(Number(b().header.inbox), "entry", "entries") + " of Solana's queue so far"], ["Pays out", sol(b().header.exitsTotal)], ["Exits root", <Key of={b().header.exitsRoot} />], ["Epoch", b().header.epoch.toString()]] as Fact[]} /></Panel>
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
    <p class="crumbs"><a href="#/ledger">Ledger</a></p>
    <h1 class="mono">{short(p.address, 12, 8)}</h1>
    <Show when={!got.error} fallback={<p class="banner" role="alert">{said(got.error)}</p>}>
      <Show when={got.latest !== undefined} fallback={<p class="empty">Reading and checking it…</p>}>
        <Show when={got.latest} fallback={<p class="empty">The node says that nothing is at this address. It may still be <a href="#/crossing">on Solana</a>. Nothing proves an absence.</p>}>{a => <div class="columns">
          <Panel title={own(a().key) ?? "Account"} class="wide" side={<small>opened under batch <a href={"#/ledger/" + a().shown.seq}>{a().shown.seq}</a></small>}>
            <p class="amount">{sol(a().shown.lamports)}<Show when={a().shown.tokens !== "0"}> <span>and {money(a().shown.asset, a().shown.tokens, pool())}</span></Show></p>
            <Facts of={[["Address", <Copy text={p.address} what="the address" head={16} tail={12} />],
              ...(a().shown.held ? [["Program", <Copy text={base58(a().shown.held!.owner)} what="the program" />], ["Data", size(a().shown.held!.data.length / 2)], ["Left Solana as", "departure " + a().shown.held!.number]] as Fact[] : []),
              ...(a().rule ? [["Key", <Key of={a().rule!.key} />], ["Updates", a().shown.nonce ?? "–"], ["State", a().shown.commitment ? <Key of={a().shown.commitment!} /> : "–"]] as Fact[] : [])]} />
            <Show when={a().shown.held?.data}>{d => <pre class="data">{d().slice(0, 2048).match(/.{1,64}/g)!.join("\n")}{d().length > 2048 ? "\n…" : ""}</pre>}</Show>
          </Panel>
          <Show when={a().rule}>{r => <Panel title="Its rule" note={r().floor ? "This account can replace its own key. A new key is taken when a .zolean proof shows that it keeps the floor and the owner consents. The floor itself never changes." : "The account has no floor, so its owner alone decides about a new key."}>
            <Facts of={[["Floor", r().floor ? <Key of={r().floor!} /> : "none", r().floor ? "good" : "quiet"], ["Key now", <Key of={r().key} />]]} />
            <ul class="items"><For each={upgrades()} fallback={<li><span>No key was replaced in the batches this page has read.</span></li>}>{u => <li data-is="upgrade"><b><a href={"#/ledger/" + u.seq}>Batch {u.seq}</a></b><span><Key of={u.i.from} /> → <Key of={u.i.to} /></span></li>}</For></ul>
          </Panel>}</Show>
        </div>}</Show>
      </Show>
    </Show>
  </>;
}
