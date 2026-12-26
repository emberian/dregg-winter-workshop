// SPDX-License-Identifier: AGPL-3.0-or-later
import { For, Match, Show, Suspense, Switch, createEffect, createSignal, lazy, on } from "solid-js";
import { render } from "solid-js/web";
import { address32 } from "../wallet-ext/src/wire";
import { type Chain, PLACE, createChain } from "./chain";
import { base58, count, short, sol } from "./format";
import { THEMES, type ThemePref, proverPhase, setTheme, theme } from "./lens";
import { type Session, createSession } from "./session";
import { type Home, live } from "./explorer";
import { KINDS, PLACES, type Thing, directory, doors, families, kinds, label, objectHref, recordLink } from "./objects";
import { Outcome, bad, doing } from "./ui";
import { Names } from "./views/names";
import { Tagged } from "./views/links";
import { Offline } from "./views/node";
import { Ledger, Search, NetworkTabs } from "./views/ledger";
import { Incomplete, Things } from "./views/explorer/things";
import { ObjectPage } from "./views/explorer/account";
import { Toasts } from "./views/toasts";
import { Ask, Take } from "./views/take";

/** The commit of this page's WebAssembly modules, which check what a node says (`scripts/commit.mjs`). */
const MODULES = (import.meta.env.VITE_MODULES_COMMIT as string | undefined) ?? "";
/** Whether the server did not give a part of the site. */
const [missing, setMissing] = createSignal(false);
/** A part of the site, fetched by who opens it. A browser may never ask again for a module that did not come, so the page itself begins again once the server answers: it is where it was, since the address
 *  says which part it is and the browser keeps the wallet. When that did not help three times in a minute it is left to the visitor. */
const part = <T extends Parameters<typeof lazy>[0]>(load: T) => lazy((async () => {
  try { return await load(); } catch {
    setMissing(true);
    const AT = "solana2/begun", now = Date.now(), begun = (JSON.parse(sessionStorage.getItem(AT) ?? "[]") as number[]).filter(t => now - t < 60_000);
    while (begun.length < 3) {
      await new Promise(r => setTimeout(r, 1_000));
      if (await fetch(location.pathname, { cache: "no-store", signal: AbortSignal.timeout(10_000) }).then(r => r.ok, () => false)) { sessionStorage.setItem(AT, JSON.stringify([...begun, now])); location.reload(); break; }
    }
    return new Promise(() => {});
  }
}) as T);

const Docs = part(() => import("./views/docs").then(m => ({ default: m.DocsHome })));
const Agents = part(() => import("./views/agents").then(m => ({ default: m.Agents })));
const Credentials = part(() => import("./views/credentials").then(m => ({ default: m.Credentials })));
const Gate = part(() => import("./views/gate").then(m => ({ default: m.Gate })));
const Layers = part(() => import("./views/layers").then(m => ({ default: m.Layers })));
const Optimize = part(() => import("./views/optimize").then(m => ({ default: m.Optimize })));
const Studio = part(() => import("./views/studio").then(m => ({ default: m.Studio })));
const You = part(() => import("./views/wallet").then(m => ({ default: m.You })));
const TradeCash = part(() => import("./views/trade_cash").then(m => ({ default: m.TradeCash })));
const Clearing = part(() => import("./views/clearing").then(m => ({ default: m.Clearing })));
const KernelEvm = part(() => import("./views/kernel_evm").then(m => ({ default: m.KernelEvm })));
const NewApp = part(() => import("./views/protocol_actions").then(m => ({ default: m.NewApp })));
const ObjectActions = part(() => import("./views/protocol_actions").then(m => ({ default: m.ObjectActions })));
const LedgerState = part(() => import("./views/ledger_state").then(m => ({ default: m.LedgerState })));
const OpenTreasury = part(() => import("./views/ledger_state").then(m => ({ default: m.OpenTreasury })));
const Interchain = part(() => import("./views/interchain_atomic").then(m => ({ default: m.InterchainAtomic })));

// The server can provide a direct URL for a minted piece.
const made = document.querySelector('meta[name="solana2-route"]')?.getAttribute("content");
if (made && !location.hash && /^[\w/-]+$/.test(made)) history.replaceState(null, "", PLACE + "#/" + (made.startsWith("studio/") ? "apps/" : "") + made);
function read() {
  const [place = "", kind = "", address = "", ...rest] = location.hash.replace(/^#\/?/, "").split("/");
  return { place, kind, address, at: [kind, address, ...rest].join("/").replace(/\/+$/, ""), child: rest.join("/") };
}

function Theme() {
  return <label class="theme"><span>Theme</span>
    <select aria-label="Theme" onChange={e => setTheme(e.currentTarget.value as ThemePref)}>
      <For each={THEMES}>{([id, name]) => <option value={id} selected={theme() === id}>{name}</option>}</For>
    </select>
  </label>;
}

type Context = { chain: Chain; session: Session };

function Overview(p: Context) {
  const { chain } = p, dir = directory(chain);
  const home = live<Home>(chain, () => "");
  const status = () => chain.status();
  const settled = () => status()?.vault?.seq;
  const link = (seq: number) => <a href={"#/network/batch/" + seq}>Batch {count(seq)}</a>;
  return <>
    <div class="overview-intro">
      <div>
        <h1>{chain.network()?.name ?? "Network overview"}</h1>
        <p>Solana² groups transactions into batches and settles them in a vault on Solana.{" "}
          <Switch fallback={<a href="#/docs/about">How settlement works</a>}>
            <Match when={status()?.settled_by === "proof"}>This vault checks a proof of each batch.</Match>
            <Match when={status()?.settled_by === "committee"}>This vault accepts batches certified by a committee.</Match>
          </Switch>{" "}<a href="#/docs/about">What you can verify</a></p>
      </div>
      <div class="start-here">
        <Show when={p.session.me()} fallback={<><a class="button primary" href="#/you">Open an account</a><a href="#/docs/user-manual">Using Solana²</a></>}>
          <a href="#/you">Your holdings</a><a class="button primary" href="#/you/pay">Send SOL</a>
        </Show>
      </div>
    </div>
    <div class="overview-state">
      <div><span>Certified</span><Show when={status()?.certified_seq != null} fallback={status() ? "None yet" : "Loading…"}>{link(status()!.certified_seq!)}</Show></div>
      <div><span>Settled</span><Show when={settled()} fallback={settled() === 0 ? "None yet" : "Unavailable"}>{n => link(n() - 1)}</Show></div>
      <div><span>In the vault</span><Show when={status()?.vault} fallback="Unavailable">{v => <a href="#/network/vault">{sol(v().held_lamports)}</a>}</Show></div>
    </div>
    <Incomplete chain={chain} />
    <div class="overview-lists">
      <For each={["markets", "apps"] as const}>{place => {
        const rows = () => kinds.map(kind => ({ kind, entries: dir.all().filter(t => t.kind === kind) }))
          .filter(r => KINDS[r.kind].place === place && r.entries.length);
        return <section>
          <h2><a href={"#/" + place}>{PLACES[place]}</a></h2>
          <Show when={dir.read()} fallback={<p class="empty">Loading…</p>}>
            <ul class="index-list">
              <For each={rows()}>{r => <li>
                <a href={r.entries.length === 1 ? objectHref(r.entries[0]!) : "#/" + place + "/" + r.kind}>{KINDS[r.kind].many}</a>
                <span>{count(r.entries.length)}</span>
              </li>}</For>
              <Show when={place === "apps"}><AppLinks chain={chain} /></Show>
              <Show when={place === "markets" && !rows().length && !dir.silent().length}><li>No market accounts listed.</li></Show>
            </ul>
          </Show>
        </section>;
      }}</For>
      <section>
        <h2><a href="#/network">Network</a></h2>
        <ul class="index-list">
          <li><a href="#/network/batches">Batches</a><span>{chain.state() ? count(BigInt(chain.state()!.batches)) : "Loading…"}</span></li>
          <li><a href="#/network/accounts">Indexed accounts</a><span>{home.value() ? count(home.value()!.totals.accounts) : "–"}</span></li>
          <li><a href="#/network/moves">Pending deposits</a><span>{status()?.vault ? count(status()!.vault!.deposits_waiting) : "–"}</span></li>
          <li><a href="#/network/participants">Producers</a><span>{status()?.producers ? count(status()!.producers!.list.length) : status() ? "One sequencer" : "–"}</span></li>
          <li><a href="#/network/node">Node</a><span>{status()?.role ?? "–"}</span></li>
        </ul>
        <Show when={home.error()}><p class="fine">Account index unavailable. <a href="#/network/node">Check node</a></p></Show>
      </section>
    </div>
  </>;
}

function AppLinks(p: { chain: Chain }) {
  const issuer = directory(p.chain).issuer;
  const records = () => directory(p.chain).all().find(t => t.kind === "directory");
  return <>
    <Show when={p.chain.runs().names}><li><a href="#/apps/names">Names</a><span>{records()?.names?.names ?? "–"}</span></li></Show>
    <Show when={p.chain.runs().studio}><li><a href="#/apps/studio">Studio</a><span>{records()?.studio?.pieces ?? "–"} pieces</span></li></Show>
    <li><a href="#/apps/credentials">Credentials</a><span>{p.chain.runs().credentials ? "Issuer and venues" : "Device only"}</span></li>
    <Show when={issuer()}>{d => <For each={doors.filter(id => d().venues[id])}>{id => {
      const link = recordLink({ kind: "door", id });
      return <li><a href={link.href}>{link.text}</a><span>{id === "pool" ? "Credential required" :
        id === "poll" ? count(d().poll.acted) + " votes" : count(d().faucet.acted) + " claims"}</span></li>;
    }}</For>}</Show>
    <li><a href="#/apps/gate">Withdrawal policy</a><span>Demo</span></li>
  </>;
}

function Actions(p: Context & { item: Thing; at: string; floor?: string | null | undefined; available?: (() => string | undefined) | undefined }) {
  const { chain, session, item } = p;
  switch (item.kind) {
    case "kernel": case "evm": return <KernelEvm chain={chain} floor={p.floor} kind={item.kind} address={item.address} />;
    case "dark-ladder": case "scoring-dealer": case "polytope-margin":
      return <Clearing chain={chain} kind={item.kind} address={item.address} />;
    case "treasury": return <ObjectActions chain={chain} kind={item.kind} target={{ address: item.address, descriptor: item.of.descriptor, get available() { return p.available?.(); } }} />;
    case "agent": case "contract": case "identity": {
      const current = () => directory(chain).at(item.address);
      const principal = () => { const now = current(); return now?.kind === "contract" ? now.of.principal : "0"; };
      return <>
        <nav class="actions"><a href={"#/apps/" + item.kind + "/new"}>{item.kind === "agent" ? "Create an agent" : item.kind === "identity" ? "Create a replaceable verifier" : "Create a circuit bounty"}</a></nav>
        <Show when={item.kind === "contract"}><ObjectActions chain={chain} kind="contract" target={{ address: item.address, available: principal() }} /></Show>
        {item.kind === "agent" ? <Agents chain={chain} session={session} at={item.address} embedded /> : <Optimize chain={chain} floor={p.floor} session={session} at={item.address} embedded />}
      </>;
    }
    case "directory": return <nav class="actions"><Show when={chain.runs().names}><a href="#/apps/names">Look up or take a name</a></Show><Show when={chain.runs().studio}><a href="#/apps/studio">Browse or mint pieces</a></Show></nav>;
    case "store": return <a href={"#/markets/hall/" + base58(item.hall)}>View orders in the bundle hall</a>;
    case "child": return <><LedgerState chain={chain} child={item.of} /><Layers chain={chain} /></>;
    default: return <TradeCash chain={chain} session={session} kind={item.kind} address={item.address} at={p.at} />;
  }
}

function App() {
  const chain = createChain(), session = createSession(chain), [route, setRoute] = createSignal(read());
  const dir = directory(chain);
  const [search, setSearch] = createSignal(false);
  const place = () => route().place, section = () => ["take", "ask"].includes(place()) ? "you" : place();
  const kind = () => route().kind, address = () => route().address, at = () => route().at;
  const catalog = () => place() === "apps" || place() === "markets";
  const account = () => place() === "network" && kind() === "account";
  const registered = () => kinds.find(k => k === kind() && KINDS[k].place === place());
  const object = () => (account() || registered()) && address().length <= 44 && address();
  const lookup = () => {
    if (!object()) return;
    try { return dir.at(address32(address())); } catch { return; }
  };
  // Resolve generic account references to the same URL as the venue list.
  createEffect(() => {
    const t = lookup();
    if (t && account() && KINDS[t.kind].place !== "network") {
      history.replaceState(null, "", objectHref(t));
      setRoute(read());
    }
  });
  // Replace the transient filter URL. Back should return to the list the reader came from.
  createEffect(() => {
    const filter = catalog() && !address() ? registered() : place() === "network" && kind() === "accounts" ? address() : undefined;
    if (!filter || !dir.read() || chain.link().is !== "up") return;
    const entries = dir.all().filter(t => t.kind === filter);
    if (entries.length === 1) {
      history.replaceState(null, "", objectHref(entries[0]!));
      setRoute(read());
    }
  });
  const studioAt = () => at().slice("studio/".length);
  const open = doing(() => session.start("new"));
  addEventListener("hashchange", () => { setSearch(false); setRoute(read()); scrollTo(0, 0); });
  addEventListener("keydown", e => {
    if (e.key === "/" && !e.altKey && !e.metaKey && !e.ctrlKey && !document.querySelector("dialog[open]") &&
      !(e.target as HTMLElement)?.closest?.("input, textarea, select, [contenteditable]")) {
      e.preventDefault();
      setSearch(true);
      document.querySelector<HTMLInputElement>(".lookup input")?.focus();
    }
  });
  createEffect(on(() => [chain.state(), chain.status()], () => session.moved()));
  createEffect(on(() => chain.network()?.vault, v => { if (v) void session.resume(); }));
  createEffect(() => {
    if (place() === "docs") return;
    const family = families.find(f => f === section());
    document.title = (lookup() ? label(lookup()!) : family === undefined ? "Page not found" : PLACES[family]) + " - Solana²";
  });
  /** The page's checking code and the node, where they are of different commits. It is said only beside a check that failed: most commits change no format. */
  const builds = () => {
    const node = chain.status()?.build ?? "";
    return /^[0-9a-f]{40}/.test(MODULES) && /^[0-9a-f]{40}$/.test(node) && !MODULES.startsWith(node) ? { page: MODULES.slice(0, 9), node: node.slice(0, 9) } : undefined;
  };
  const unavailable = () => <><h1>Page not found</h1><a href="#/">Return to overview</a></>;
  return <>
    <a class="skip" href="#main" onClick={e => { e.preventDefault(); document.getElementById("main")!.focus(); }}>Skip to content</a>
    <header class="top">
      <div class="top-inner">
        <a class="brand" href="#/"><img src="solana2.svg" width="28" height="28" alt="" /><span>Solana²</span></a>
        <nav aria-label="Main"><For each={families}>{id =>
          <a href={"#/" + id} aria-current={section() === id ? "page" : undefined}>{PLACES[id]}</a>
        }</For></nav>
        <a class="network" title={chain.network()?.name} href="#/network/node" data-link={chain.link().is}>
          {chain.link().is === "down" ? "Offline" : chain.network()?.name ?? "Connecting…"}
        </a>
        <Show when={place()}>
          <button type="button" class="search-trigger" aria-expanded={search()} aria-label="Search the network" title="Search (/)" onClick={() => {
            setSearch(!search());
            document.querySelector<HTMLInputElement>(".lookup input")?.focus();
          }}><svg width="18" height="18" viewBox="0 0 20 20" fill="none" stroke="currentColor" stroke-width="1.8" aria-hidden="true">
            <circle cx="8.5" cy="8.5" r="6" /><path d="M13 13l5 5" /></svg></button>
        </Show>
        <Show when={session.me()} fallback={<Show when={chain.network()?.oneTime === false} fallback={<a class="button primary" href="#/you">Open wallet</a>}>
          <button type="button" class="primary" disabled={open.state().is === "busy" || session.opening()} onClick={() => void open.start()}>Open wallet</button></Show>}>
          {me => <a class="button account-link" href="#/you" title={me().address} aria-label="Your wallet">{short(me().address, 4, 4)}</a>}</Show>
      </div>
    </header>
    <main id="main" tabindex="-1">
      <Show when={!place() || search()}>
        <div class="lookup" onKeyDown={e => { if (e.key === "Escape") { setSearch(false); document.querySelector<HTMLButtonElement>(".search-trigger")?.focus(); } }}>
          <Search chain={chain} at={place() + "/" + at()} />
        </div>
      </Show>
      <Show when={proverPhase() === "proving"}><p role="status" class="banner news">Creating a proof on this device…</p></Show>
      <Outcome of={open} />
      <Show when={missing()}><p class="banner" role="alert">A part of this page did not load, because the server did not answer. It is asked for again. If nothing happens, reload the page.</p></Show>
      <Show when={bad(chain.light()) ? builds() : undefined}>{b => <p class="banner" role="alert">This page cannot check what {chain.network()?.name ?? "the network"} signed last, so parts of it will fail or stay empty. Its checking code is of build <span class="mono">{b().page}</span> and the node runs <span class="mono">{b().node}</span>: one may not read the other’s formats. Reload the page. If this stays, the site is of another release than the network. <a href="#/network/node">Builds and header check</a></p>}</Show>
      <Show when={chain.link().is === "down" && chain.state()}><p class="banner" role="status">The network does not answer at the moment. This page keeps trying, and shows what it read last.</p></Show>
      <Show when={session.elsewhere()}>{name => <p class="banner" role="alert">Your wallet is set to {name()}, and this page reads {chain.network()?.name}. Open the wallet, choose “Another node”, and enter {chain.url()}.</p>}</Show>
      <Show when={chain.restarted()}><div class="banner news" role="status">{chain.network()?.name} has a new vault since you were here. What you had under the old one, balances, names and pieces, is not on it. Your wallet is still in this browser. <button type="button" class="text" onClick={() => chain.arrived()}>All right</button></div></Show>
      <Show when={chain.status()?.vault?.frozen}><p class="banner" role="alert">This vault is closed for good, because no batch settled for too long. Nothing more can be sent here. {chain.network()?.oneTime ? <>Your account still has what the last settled batch says, but this wallet cannot take it out to Solana yet. Keep your wallet or its recovery code.</> : <>An account under a Solana or Ed25519 key can leave for Solana as the last settled batch has it, with the command <code>solana-squared escape</code>.</>} <a href="#/docs/architecture">What leaves, and how</a></p></Show>
      <Switch fallback={unavailable()}>
        <Match when={place() === "docs"}><Suspense fallback={<div role="status"><h1>Documentation</h1><p>Loading the guide…</p></div>}>
          <Docs at={at()} chain={chain} session={session} />
        </Suspense></Match>
        <Match when={place() === "apps" && kind() === "gate"}><Gate /></Match>
        <Match when={place() === "markets" && kind() === "interchain"}><Interchain at={address()} chain={chain} session={session} /></Match>
        <Match when={place() === "apps" && kind() === "credentials"}><Credentials chain={chain} session={session} at={at().slice("credentials/".length)} /></Match>
        <Match when={place() === "network" && !account() && kind() !== "accounts"}><Ledger chain={chain} session={session} at={at()} /></Match>
        <Match when={!families.some(f => f === section())}>{unavailable()}</Match>
        <Match when={place() === "markets" && ["pool", "proved", "notes"].includes(kind()) && chain.link().is === "down"}>
          <h1>Pool offline</h1><p role="status">Connect to a node to see current reserves and prices. <a href="#/network/node">Check connection</a></p>
        </Match>
        <Match when={place() === "apps" && (at() === "new" || ["agent", "identity", "contract", "treasury", "across"].includes(kind()) && address() === "new")}>
          <NewApp chain={chain} kind={kind()} />
        </Match>
        <Match when={!chain.state()}><Offline chain={chain} /></Match>
        <Match when={place() === ""}><Overview chain={chain} session={session} /></Match>
        <Match when={place() === "you"}><You chain={chain} session={session} at={at()} /></Match>
        <Match when={place() === "take" && at()}>{path => <Tagged chain={chain} tag={path().split("/")[1]}><Take chain={chain} session={session} seed={path().split("/")[0]!} /></Tagged>}</Match>
        <Match when={place() === "ask" && at()}>{path => <Tagged chain={chain} tag={path().split("/")[2]}><Ask chain={chain} session={session} at={path()} /></Tagged>}</Match>
        <Match when={place() === "apps" && kind() === "studio"}>
          <Tagged chain={chain} tag={/^\d+\//.test(studioAt()) ? studioAt().split("/")[1] : undefined}>
            <Studio chain={chain} session={session} at={studioAt()} />
          </Tagged>
        </Match>
        <Match when={place() === "apps" && kind() === "names"}><Names chain={chain} session={session} at={address()} /></Match>
        <Match when={place() === "markets" && at() === "new"}><h1>Open a claim market</h1><TradeCash chain={chain} session={session} kind="new" address="" /></Match>
        <Match when={place() === "markets" && ["pool", "proved", "notes"].includes(kind()) && dir.read() && !dir.all().some(t => t.kind === kind())}>
          <h1>No active pool on this network</h1><a href="#/markets">View markets</a>
        </Match>
        <Match when={place() === "markets" && !address() && (["root-book", "blind-combinatorial"].includes(kind()) ||
          ["dark-ladder", "scoring-dealer", "polytope-margin"].includes(kind()) && dir.read() && !dir.all().some(t => t.kind === kind()))}>
          <Clearing chain={chain} kind={kind()} />
        </Match>
        <Match when={place() === "apps" && ["evm", "kernel"].includes(kind()) && (address() === "new" ||
          !address() && dir.read() && !dir.all().some(t => t.kind === kind()))}>
          <KernelEvm chain={chain} kind={kind()} />
        </Match>
        <Match when={place() === "apps" && (at() === "ledgers" || at() === "child" && dir.read() && !dir.all().some(t => t.kind === "child"))}>
          <h1>Child ledgers</h1><LedgerState chain={chain} />
        </Match>
        <Match when={place() === "apps" && kind() === "treasury" && (address() === "open" || address() && !lookup() || !address() && dir.read() && !dir.all().some(t => t.kind === "treasury"))}>
          <h1>Treasuries</h1><OpenTreasury chain={chain} at={address() && address() !== "open" ? address() : undefined} />
        </Match>
        {/* Another address is another page, with its own answers and its own errors. */}
        <Match when={object()} keyed>{id =>
          <Show when={account() || lookup()?.kind === registered()} fallback={
            <><h1>Object lookup</h1><Incomplete chain={chain} />
              <Show when={dir.read()} fallback={<p role="status">Looking up the account…</p>}>
                <p>This address is not listed under that type on this network.</p>
                <a href={"#/network/account/" + id}>Look up the account</a>
              </Show></>
          }>
            <ObjectPage chain={chain} session={session} address={id} actions={(t, available, floor) => <Actions floor={floor?.()} available={available} chain={chain} session={session} item={t} at={route().child} />} />
          </Show>
        }</Match>
        <Match when={catalog() && (!at() || registered() && !address())}>
          <div class="section-head"><h1>{place() === "apps" ? "Apps" : "Markets"}</h1>
            <Show when={place() === "markets"}><nav class="actions">
              <Show when={chain.runs().markets}><a href="#/markets/new">Open a claim market</a></Show>
              <a href="#/network/chains">Followed chains</a>
              <a href="#/network/sealed">Sealed orders</a>
              <a href="#/markets/root-book">RootBook</a>
              <a href="#/markets/interchain">Interchain</a>
            </nav></Show>
          </div>
          <Show when={place() === "markets" && !kind() && dir.read() && !dir.silent().includes("the markets")}>
            <ul class="app-links">
              <For each={(["dark-ladder", "scoring-dealer", "polytope-margin"] as const).filter(k => !dir.all().some(t => t.kind === k))}>
                {k => <li><a href={"#/markets/" + k}>{KINDS[k].many}</a><span>Inactive on this network</span></li>}
              </For>
            </ul>
          </Show>
          <Show when={place() === "apps"}><nav class="actions">
            <a href="#/apps/new">Create an app account</a><a href="#/apps/treasury/open">Open treasury</a>
            <a href="#/apps/ledgers">Child ledgers</a><a href="#/apps/across/new">Transfer across instances</a>
            <a href="#/apps/kernel/new">Create kernel bounty</a><a href="#/apps/evm/new">Create EVM account</a>
          </nav></Show>
          <Show when={place() === "apps"}><ul class="app-links"><AppLinks chain={chain} /></ul></Show>
          <Show when={place()} keyed>{family => <Things chain={chain} kind={kind()} place={family as "apps" | "markets"} />}</Show>
        </Match>
        <Match when={place() === "network" && kind() === "accounts"}>
          <NetworkTabs at="accounts" /><h1>Accounts</h1>
          <p class="lead">Browse known objects or search any account by address.</p>
          <Things chain={chain} kind={address()} />
        </Match>
      </Switch>
    </main>
    <Toasts chain={chain} session={session} />
    <footer><nav><a href="#/docs/about">How it works</a><a href="#/docs/build">Build</a>
      <a href="https://github.com/emberian/dregg-winter-workshop" target="_blank" rel="noopener">Source code</a></nav>
      <Theme />
    </footer>
  </>;
}
render(() => <App />, document.getElementById("app")!);
