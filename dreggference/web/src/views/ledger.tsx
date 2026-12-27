// SPDX-License-Identifier: AGPL-3.0-or-later
// Network inventory and navigation. Search spans all six sections and only indexes public data.
import { For, Match, Show, Switch, createEffect, createSignal, on, onCleanup } from "solid-js";
import { address32 } from "../../wallet-ext/src/wire";
import type { Chain } from "../chain";
import { type Act, type Found, type Home, explore, live } from "../explorer";
import { count, said, sol, some } from "../format";
import { KINDS, PLACES, RECORDS, chainHeads, directory, doors, label, nameOf, objectHref, proofJobs, recordLink, ticketSlabs } from "../objects";
import type { Session } from "../session";
import { Go, doing } from "../ui";
import { Batch, Transaction } from "./explorer/batch";
import { Batches } from "./explorer/batches";
import { Moves } from "./explorer/moves";
import { Sent, acted } from "./explorer/parts";
import { Participants, Vault } from "./explorer/vault";
import { Chains, Envelopes } from "./explorer/records";
import { NodePage, Offline } from "./node";
import { TransportBadge } from "./transport";
import { Provers } from "./producers";

const PAGES = [
  ["batches", "Batches", "Transactions and settlement times"],
  ["accounts", "Accounts", "Known accounts, balances and history"],
  ["moves", "Transfers", "Deposits and withdrawals on Solana"],
  ["vault", "Vault", "Reserves, liabilities and recovery"],
  ["participants", "Participants", "Producers, committee and stake"],
  ["provers", "Provers", "Batch proofs and proving jobs"],
  ["sealed", "Sealed orders", "Rounds, keys and order outcomes"],
  ["chains", "Chains", "External chains followed by markets"],
  ["node", "Node", "Connection, checks and versions"],
] as const;
type Page = typeof PAGES[number][0];
const network = (page: string) => "#/network" + (page && "/" + page);

export function NetworkTabs(p: { at: string }) {
  return <>
    <label class="network-picker">Network
      <select onChange={e => { location.hash = network(e.currentTarget.value); }}>
        <option value="">All sections</option>
        <For each={PAGES}>{([id, name]) => <option value={id} selected={id === p.at}>{name}</option>}</For>
      </select>
    </label>
    <nav class="tabs network-tabs" aria-label="Network">
    <a href={network("")}>Network</a>
    <For each={PAGES}>{([id, name]) => <a href={network(id)} aria-current={id === p.at ? "page" : undefined}>{name}</a>}</For>
    </nav>
  </>;
}

function NetworkList(p: { chain: Chain }) {
  const { chain } = p, home = live<Home>(chain, () => "");
  const reading = (id: Page) => {
    const s = chain.status();
    if (!s) return "Loading…";
    const h = home.value(), v = s.vault;
    switch (id) {
      case "batches": return s.certified_seq == null ? "None certified" :
        <><a href={network("batch/" + s.certified_seq)}>Batch {count(s.certified_seq)}</a>{" "}{!v ? "Certified, settlement unknown" : chain.settles(s.certified_seq).done ? "Settled" : "Certified · awaiting settlement"}{h && <small class="under">{some(h.totals.transactions, "transaction")} indexed</small>}</>;
      case "accounts": return h ? some(h.totals.accounts, "account") + " indexed" : home.error() ? "Index unavailable" : "Loading…";
      case "moves": return v ? some(v.deposits_waiting, "pending deposit") : "Queue unavailable";
      case "vault": return v ? <>{v.frozen ? "Frozen" : sol(v.held_lamports)}<small class="under">{v.seq ? <>Settled through <a href={network("batch/" + (v.seq - 1))}>batch {count(v.seq - 1)}</a></> : "None settled"}</small></> : "Unavailable";
      case "participants": return s.producers ? some(s.producers.list.length, "producer") : "One sequencer";
      case "provers": return s.settled_by === "proof" ? "Proof settlement" : s.settled_by === "committee" ? "Committee settlement" : "Method unknown";
      case "sealed": return s.ticket_slabs ? some(ticketSlabs(s, false).length, "ticket slab") :
        s.sealed ? <>{s.sealed.threshold} of {s.sealed.seats} keys required</> : chain.state()?.window?.length ? some(chain.state()!.window.length, "private order") : "Unavailable";
      case "chains": return chain.runs().markets ? "Markets enabled" : "No markets";
      case "node": return chain.link().is === "up" ? <>{s.role} <TransportBadge chain={chain} /></> : chain.link().is === "down" ? "Disconnected" : "Connecting…";
    }
  };
  return <>
    <h1>Network</h1>
    <Show when={home.error()}>{e => <p class="banner" role="status">Index unavailable. {e()}</p>}</Show>
    <table class="stacks network-list">
      <thead><tr><th scope="col">Section</th><th scope="col">Records</th><th scope="col">Current state</th></tr></thead>
      <tbody><For each={PAGES}>{([id, name, description]) => <tr>
        <td><a href={network(id)}>{name}</a></td><td>{description}</td>
        <td data-name="State">{reading(id)}</td>
      </tr>}</For></tbody>
    </table>
  </>;
}

export function Ledger(p: { chain: Chain; session: Session; at: string }) {
  const { chain } = p;
  const batch = () => /^batch\/\d+$/.test(p.at) && Number.isSafeInteger(Number(p.at.slice(6))) && p.at.slice(6);
  const tx = () => /^tx\/[0-9a-fA-F]{1,100}$/.test(p.at) && p.at.slice(3);
  const page = () => batch() || tx() ? "batches" : /^(provers|sealed|chains)\//.test(p.at) ? p.at.split("/")[0]! : p.at;
  const child = () => p.at.slice(page().length + 1);
  const title = () => p.at !== "accounts" && PAGES.find(([id]) => page() === id)?.[1];
  directory(chain);
  return <div class="explorer">
    <Show when={p.at}><NetworkTabs at={page()} /></Show>
    <Switch fallback={<p class="empty">Unknown network page. <a href="#/network">View network</a></p>}>
      <Match when={p.at === "node"}><NodePage chain={chain} /></Match>
      <Match when={!chain.state()}><Offline chain={chain} /></Match>
      <Match when={!p.at}><NetworkList chain={chain} /></Match>
      {/* Another batch or transaction is another page: nothing read or refused for the last one stays on it. */}
      <Match when={batch()} keyed>{n => <Batch chain={chain} seq={Number(n)} />}</Match>
      <Match when={tx()} keyed>{digest => <Transaction chain={chain} digest={digest.toLowerCase()} />}</Match>
      <Match when={title()}>{name => <>
        <h1>{name()}</h1>
        <Switch>
          <Match when={p.at === "batches"}><Batches chain={chain} /></Match>
          <Match when={p.at === "moves"}><Moves chain={chain} /></Match>
          <Match when={p.at === "vault"}><Vault chain={chain} /></Match>
          <Match when={p.at === "participants"}><Participants chain={chain} /></Match>
          <Match when={page() === "provers"}><Provers chain={chain} at={child()} /></Match>
          <Match when={page() === "chains"}><Chains chain={chain} at={child()} /></Match>
          <Match when={page() === "sealed"}><Envelopes chain={chain} at={child()} /></Match>
        </Switch>
      </>}</Match>
    </Switch>
  </div>;
}

type Result = { text: string; href: string; keywords?: string };
const places: Result[] = [
  ...Object.entries(PLACES).map(([path, text]) => ({ text, href: "#/" + path })),
  ...Object.values(RECORDS).map(([text, path]) => ({ text, href: "#/" + path })),
  { text: "Keys and recovery", href: "#/you/keys" }, { text: "Payments", href: "#/you/pay" },
  { text: "Move SOL", href: "#/you/crossing" }, { text: "How it works", href: "#/docs/about" },
  { text: "Build", href: "#/docs/build" },
  { text: "Private swaps", href: "#/markets/notes", keywords: "shielded payments limit orders" },
  { text: "Public swaps", href: "#/markets/pool" },
  { text: "Open a claim market", href: "#/markets/new", keywords: "loan forecast" },
  ...PAGES.map(([id, name, keywords]) => ({ text: name, href: network(id), keywords })),
];

/** Names are resolved in the directory app. Never send a partial query to the node. */
export function Search(p: { chain: Chain; at: string }) {
  const [query, setQuery] = createSignal(""), [above, setAbove] = createSignal<Found & { is: "solana" }>(), [called, setCalled] = createSignal<Result[]>([]);
  const dir = directory(p.chain);
  // A slow reply must not take someone away from a different page or a newer search.
  let revision = 0, wake: (() => void) | undefined, drop: (() => void) | undefined;
  /** An answer of the node, or nothing as soon as the search is another one: the next does not wait for a node that is slow with the last. */
  const unless = <T,>(answer: Promise<T>) => Promise.race([answer, new Promise<undefined>(resolve => { drop = () => resolve(undefined); })]);
  // A submitted object name can arrive before the first snapshot. Reuse the in-flight read.
  const stopWaiting = () => { wake?.(); wake = undefined; };
  createEffect(() => {
    if (dir.read() || p.chain.link().is === "down" || (!dir.loading() && p.chain.state())) stopWaiting();
  });
  const clear = (text: string) => { revision++; stopWaiting(); drop?.(); setQuery(text); setAbove(undefined); setCalled([]); find.clear(); };
  onCleanup(() => { revision++; stopWaiting(); drop?.(); });
  createEffect(on([() => p.at, p.chain.url], () => clear(""), { defer: true }));
  const go = (to: string) => { clear(""); location.hash = to; };
  const find = doing(async () => {
    const q = query().trim().replace(/,(?=\d{3})/g, ""), start = revision;
    setAbove(undefined); setCalled([]);
    if (!q) return;
    const orders = p.chain.state()?.window ?? [];
    const order = orders.find(o => o.intent === q.toLowerCase());
    if (order) return go(recordLink({ kind: "order", of: order }).href);
    const sequence = /^(?:batch\s*#?|#)(\d+)$/i.exec(q);
    if (sequence && Number.isSafeInteger(Number(sequence[1]))) return go(network("batch/" + Number(sequence[1])));
    if (q.startsWith("@")) {
      if (!/^@[a-z0-9][a-z0-9-]{1,61}[a-z0-9]$/i.test(q)) throw new Error("Use @ followed by a name with 3 to 63 letters, digits or hyphens.");
      return go("#/apps/names/" + q.slice(1).toLowerCase());
    }
    if (!/^\d+$/.test(q) && !/^[0-9A-Za-z]{32,}$/.test(q)) {
      const contains = (n: string) => n.toLowerCase().includes(q.toLowerCase());
      const destinations = places.filter(x => (contains(x.text) || (x.keywords && contains(x.keywords))) && !(x.href === "#/markets/new" && p.chain.runs().proved));
      if (!destinations.length && !dir.read() && p.chain.link().is !== "down" && (dir.loading() || !p.chain.state())) {
        await new Promise<void>(resolve => { wake = resolve; });
        if (revision !== start) return;
      }
      const objects = dir.all().filter(t => [label(t), KINDS[t.kind].one, KINDS[t.kind].many].some(contains));
      const jobs = proofJobs(p.chain.status());
      const chains = [];
      if (p.chain.runs().markets && /^(ethereum|eth|base|robinhood( chain)?|solana|evm( chain)?( \d+)?|chains?)$/i.test(q)) {
        const found = await unless(chainHeads(p.chain).catch(() => undefined));
        if (revision !== start || found && found.network !== p.chain.network()) return;
        if (!found && !destinations.length && !objects.length) throw new Error("Chain records unavailable. Check the node connection.");
        for (const of of found?.rows ?? []) chains.push(recordLink({ kind: "chain", of }));
      }
      const publicLinks = [
        ...chains,
        ...orders.map(of => recordLink({ kind: "order", of })),
        ...jobs.map(of => ({ ...recordLink({ kind: "job", of }), text: recordLink({ kind: "job", of }).text + " " + of.first + "–" + of.last })),
        ...jobs.flatMap(j => (j.work?.provers ?? []).map(id => recordLink({ kind: "prover", id }))),
        ...ticketSlabs(p.chain.status(), !!p.chain.network()?.tickets).map(of => recordLink({ kind: "slab", of })),
        ...(dir.issuer() ? [recordLink({ kind: "issuer", of: dir.issuer()! }), ...doors.filter(id => dir.issuer()!.venues[id]).map(id => recordLink({ kind: "door", id }))] : []),
      ].filter(x => contains(x.text));
      const links = [...objects.map(t => ({ text: nameOf(t), href: objectHref(t) })), ...publicLinks, ...destinations];
      const matches = [...new Map(links.map(x => [x.href, x])).values()];
      if (matches.length === 1) return go(matches[0]!.href);
      if (matches.length) { setCalled(matches); return; }
      if (!dir.read()) throw new Error("Object names unavailable. Check the node connection and try again.");
      if (dir.silent().length) throw new Error("No match in the available objects. Some object data is missing.");
      throw new Error("No matching object. Enter a batch number, an address, or a transaction. Use @ for names.");
    }
    if (!/^[0-9A-Za-z]{1,100}$/.test(q)) throw new Error("Check the length of the address or transaction.");
    if (q.length <= 44 && q.length >= 32) {
      let key: string | undefined;
      try { key = address32(q); } catch { /* Fall through to the public index. */ }
      if (key) {
        const object = dir.at(key);
        return go(object ? objectHref(object) : network("account/" + q));
      }
    }
    const response = await unless(explore<{ found: Found | null }>(p.chain, "/find/" + q).catch(e => { throw new Error("Search failed. " + said(e)); }));
    if (start !== revision || !response) return;
    const f = response.found;
    if (f?.is === "batch") go(network("batch/" + f.seq)); else if (f?.is === "transaction") go(network("tx/" + f.digest)); else if (f?.is === "account") go(network("account/" + f.address));
    else if (f?.is === "solana") setAbove(f);
    else throw new Error(/^\d+$/.test(q) ? `There is no batch ${q} yet.` : "No match. Check the address or transaction. Recent transactions may take a few seconds to appear.");
  });
  return <form class="search" role="search" onSubmit={e => { e.preventDefault(); void find.start(); }}>
    <label class="field"><span class="unseen">Object, address, transaction, batch or @name</span>
      <span class="box"><input type="text" value={query()} placeholder="Account, market, batch or @name" autocomplete="off" autocapitalize="off" spellcheck={false} onInput={e => clear(e.currentTarget.value)} onKeyDown={e => { if (e.key === "Escape") clear(""); }} /></span>
    </label>
    <Go of={find} name="Search" busy="Searching…" disabled={!query().trim()} />
    <Show when={called().length}><div class="search-results">
      <p role="status">{count(called().length)} matches</p>
      <ul><For each={called()}>{t => <li><a href={t.href}>{t.text}</a></li>}</For></ul>
    </div></Show>
    <Show when={above()}>{f => <p class="outcome" role="status">That is a transaction on Solana. <For each={f().acts as Act[]}>{a => <Show when={acted(a)}>{t => <>{t()}. </>}</Show>}</For><Show when={f().seq !== null}><a href={network("batch/" + f().seq)}>Batch {f().seq}</a>, </Show><Sent chain={p.chain} of={f().signature}>see it on Solana</Sent></p>}</Show>
  </form>;
}
