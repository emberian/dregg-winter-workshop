// SPDX-License-Identifier: AGPL-3.0-or-later
// Open an account, send or request SOL, and follow the batch that settles each payment.
import { For, type JSX, Match, Show, Suspense, Switch, createEffect, createMemo, createResource, createSignal, lazy, onCleanup } from "solid-js";
import { type Entry, SHOWN_LINKS } from "../../wallet-ext/src/ledger";
import { Solana } from "../../wallet-ext/src/node";
import { address32 } from "../../wallet-ext/src/wire";
import { type Chain, asked } from "../chain";
import { orderProgress, pendingProof } from "../lib/settlement_progress";
import { type Home, live } from "../explorer";
import { offerReturns } from "../../wallet-ext/src/book-receipt";
import { TOKEN, ago, base58, count, decimal, lasts, money, plainly, said, short, sol, some, token, units } from "../format";
import type { Me, Session } from "../session";
import { Code2D, Copy, CopyButton, type Fact, Facts, Field, Go, Lines, Outcome, Panel, Rows, Sheet, Sum, Tabs, bad, doing, good } from "../ui";
import { took } from "./explorer/batches";
import { Keys, Unsaved } from "./keys";
import { DeviceWallets } from "./devices";
import { Seen, askFor, linkTo, onDevnet } from "./links";
import { People, To, Who, addressed } from "./names";
import { kept } from "./name-tree";
import { type Directory, RECORDS, type Thing, directory, nameOf, objectHref } from "../objects";
import { CheckOrder, Discovery } from "./cash";
import { TransportBadge, TransportNote } from "./transport";
import { TradeCash } from "./trade_cash";
import { Crossing } from "./crossing";
import { ByPasskey, Locked } from "./passkey";
import { Connected, DevnetFirst, FEE, PickWallet, depositFloor, payable, rentAt, solanaBalance, solanaRent, toPayIn } from "./outside";
import { WayOut } from "./way_out";

const EscapeDoor = lazy(() => import("./escape").then(m => ({ default: m.EscapeDoor })));

type Personal = { chain: Chain; session: Session };
const SECTIONS = [["", "Accounts"], ["pay", "Payments"], ["notes", "Notes"], ["crossing", "Move SOL"], ["devices", "Three devices"], ["escape", "Frozen exit"], ["keys", "Keys"]] as const;

export function You(p: Personal & { at: string }) {
  const { chain, session } = p;
  let tabs!: HTMLElement;
  createEffect(() => {
    const page = p.at;
    queueMicrotask(() => {
      if (!tabs.isConnected || page !== p.at) return;
      const selected = tabs.querySelector<HTMLElement>("[aria-current]");
      if (selected) tabs.scrollLeft = selected.offsetLeft - tabs.offsetLeft - 80;
    });
  });
  return <>
    <nav ref={tabs} class="tabs" aria-label="You">
      <For each={SECTIONS}>{([path, label]) =>
        <a href={path ? "#/you/" + path : "#/you"} aria-current={path === (p.at === "move" ? "crossing" : p.at) ? "page" : undefined}>{label}</a>}
      </For>
    </nav>
    <Switch fallback={<><h1>Page unavailable</h1><a href="#/you">View your accounts</a></>}>
      <Match when={p.at === ""}><Accounts chain={chain} session={session} /></Match>
      <Match when={p.at === "pay"}><Wallet chain={chain} session={session} /></Match>
      <Match when={p.at === "notes"}><TradeCash chain={chain} session={session} kind="balance" address="" /></Match>
      <Match when={p.at === "crossing" || p.at === "move"}><Crossing chain={chain} session={session} /></Match>
      <Match when={p.at === "devices"}><DeviceWallets chain={chain} session={session} /></Match>
      <Match when={p.at === "escape"}><Suspense fallback={<p class="empty" role="status">Loading frozen-vault exit module…</p>}><EscapeDoor chain={chain} session={session} /></Suspense></Match>
      <Match when={p.at === "keys"}><Keys chain={chain} session={session} /></Match>
    </Switch>
  </>;
}

/** The local key is usable for recovery before the network has an account.
 * Keep its Solana address distinct from the pending Solana² account. */
function NewWallet(p: { me: Me }) {
  return <Panel title="On Solana" side={<a href="#/you/keys">Keys and recovery</a>}>
    <Facts of={[["Address", <Copy text={p.me.address} what="your Solana address" />]]} />
    <p class="fine">Your wallet is connected. You can review its recovery options while balances load.</p>
  </Panel>;
}

function OpeningProgress(p: { chain: Chain }) {
  return <Show when={pendingProof(p.chain.status(), p.chain.link().is === "up")}>{work =>
    <p class="fine">The network has been proving <a href={"#/network/batch/" + work().seq}>batch {work().seq}</a> for {work().minutes} min.
      Opening an account can take longer while a proof is running.</p>
  }</Show>;
}

function Accounts(p: Personal) {
  const { chain, session } = p;
  const opens = doing(session.openAccount);
  return <>
    <h1>Your accounts</h1>
    <Show when={session.registering()}>{step => <><p class="empty" role="status">{step()}</p><OpeningProgress chain={chain} /></>}</Show>
    <Outcome of={opens} />
    <Switch fallback={<p class="empty" role="status">Reading your wallet…</p>}>
      <Match when={session.elsewhere()}><p class="banner">Your wallet is on {session.elsewhere()}. <a href="#/network/node">Check the network</a>.</p></Match>
      <Match when={session.me() && session.waits()}><Locked session={session} /></Match>
      <Match when={!session.me() && chain.network() && !session.opening()}>
        <div class="narrow">
          <Panel title={session.waits() ? "Reopen your account" : "Open an account"}>
            <div class="form"><Begin chain={chain} session={session} then={() => opens.start()} /></div>
          </Panel>
          <p class="fine">Test SOL has no monetary value. <a href="#/docs/user-manual">Using Solana²</a></p>
        </div>
      </Match>
      <Match when={session.me() && chain.network()}>
        <Show when={session.trouble()}>{reason => <p class="banner" role="alert">
          Wallet data may be out of date. {reason()} <button class="text" type="button" onClick={() => void session.refresh()}>Retry</button>
        </p>}</Show>
        <Show when={session.me()} keyed>{me =>
          <Show when={session.view()} fallback={<NewWallet me={me} />}>
            <Holdings chain={chain} session={session} me={me} />
          </Show>}
        </Show>
      </Match>
    </Switch>
  </>;
}

function Holdings(p: Personal & { me: Me }) {
  const { chain, session, me } = p, objects = directory(chain);
  const [key, { refetch }] = createResource(() => session.accountKey());
  const account = () => good(session.view()?.account);
  const here = () => account()?.plain ? me.publicKey : key.error ? undefined : key();
  const show = doing(() => session.show());
  const notes = createMemo(() => {
    const totals = new Map<string, bigint>();
    if (session.showing()) for (const note of session.view()?.notes ?? [])
      if (!note.spent) totals.set(note.asset, (totals.get(note.asset) ?? 0n) + BigInt(note.amount));
    return [...totals].map(([asset, amount]) => money(asset, amount, session.asset()));
  });
  return <div class="columns">
    <div class="stack wide">
      <Panel title={chain.network()?.name ?? "Balances"} side={<span class="actions"><TransportBadge chain={chain} /><a href="#/you/pay">Send or request SOL</a></span>}>
        <TransportNote chain={chain} />
        <h3>Public account</h3>
        <Switch fallback={<Show when={!session.registering()}><p class="empty">No public account yet. <a href="#/you/pay">Open an account</a></p></Show>}>
          <Match when={bad(session.view()?.account)}>{e => <p class="outcome" role="alert" data-is="failed">
            Couldn’t read your public balance. {e()} <button type="button" class="text" onClick={() => void session.refresh()}>Retry</button>
          </p>}</Match>
          <Match when={account()}>{a => <Show when={a().mine || a().plain} fallback={<p class="banner" role="alert">This wallet cannot spend from the account at this address. Do not deposit to it.</p>}>
            <p class="balance">{sol(a().lamports)}</p>
            <Facts of={[
              ...(a().tokens !== "0" ? [["Tokens", money(a().asset, a().tokens, session.asset())] as Fact] : []),
              [a().plain ? "Program account" : "Public account", <Show when={!key.error || a().plain} fallback={<button type="button" class="text" onClick={() => void refetch()}>Retry address</button>}>
                <Show when={session.addressReady().done && here()} fallback={key.loading ? "Reading address…" : <NotYet session={session} />}>
                  {k => <span class="actions"><Copy text={base58(k())} what="your Solana² address" /><a href={"#/network/account/" + base58(k())}>History</a></span>}
                </Show>
              </Show>],
              ["As of", <a href={"#/network/batch/" + a().seq}>Batch {a().seq}</a>],
            ]} />
            <Show when={!a().plain} fallback={<p class="fine">Use <a href="#/you/crossing">Move SOL</a> for this account.</p>}>
              <p class="fine">Use a payment request to receive SOL. A normal Solana transfer to your Solana² account can lose your funds.</p>
            </Show>
          </Show>}</Match>
        </Switch>
        <Show when={chain.runs().notes && chain.state()?.of}>
          <h3>Shielded pool notes</h3>
          <Show when={!bad(session.view()?.batch)} fallback={<p role="alert" class="outcome" data-is="failed">Couldn’t verify notes. {bad(session.view()?.batch)}</p>}>
          <Show when={session.showing() && show.state().is !== "busy"} fallback={
            <Go of={show} name="Show private balance" busy="Reading notes…" quiet />
          }>
            <Show when={chain.state()?.of?.recordsWhole === false && notes().length}><p class="notice">This node has a partial payment history. Some notes may be missing.</p></Show>
            <Show when={notes().length} fallback={
              chain.state()?.of?.recordsWhole === false
                ? <p class="empty" role="status">Waiting for this node to finish loading payment history. Try again in a moment.</p>
                : <p class="empty">No unspent notes found.</p>
            }>
              <p class="balance">{notes().join(" + ")}</p>
            </Show>
            <a href="#/you/notes">Manage notes</a>
          </Show></Show>
          <Discovery chain={chain} session={session} />
        </Show>
        <h3>On Solana</h3>
        <Facts of={[
          ["Address", <Copy text={me.address} what="your Solana address" />],
          ["Solana balance", <Show when={good(session.view()?.solana)} fallback={bad(session.view()?.solana) ?? "Reading…"}>{/* An element: Show runs a child that is a bare value once, and it never changes after. */ s => <>{sol(s().balance)}</>}</Show>],
        ]} />
      </Panel>
      <Positions chain={chain} session={session} objects={objects} here={here()} />
    </div>
    <div class="stack">
      <Unsaved session={session} holds={(!!account()?.mine && (account()?.lamports !== "0" || account()?.tokens !== "0")) || notes().length > 0} />
      <Waiting chain={chain} session={session} />
      <Show when={session.view()?.activity.length} fallback={<Panel title="Activity"><p class="empty">No activity in this browser yet.</p></Panel>}>
        <Activity chain={chain} session={session} />
      </Show>
      <Panel title="Access" side={<a href="#/you/keys">Keys and recovery</a>}>
        <p class="fine">Check how to reopen this wallet before changing devices.</p>
      </Panel>
      <Show when={chain.runs().names}>
        <Panel title="Names" side={<a href="#/apps/names">Manage names</a>}>
          <Show when={session.view()?.names.length} fallback={<p class="empty">No names registered in this browser.</p>}>
            <ul class="rows"><For each={session.view()?.names}>{name => <li>
              <strong>@{name}</strong><a href="#/apps/names">Registered name</a>
            </li>}</For></ul>
          </Show>
          <Contacts session={session} />
        </Panel>
      </Show>
    </div>
  </div>;
}

function Contacts(p: { session: Session }) {
  const [contacts] = createResource(() => p.session.me()?.address, () => p.session.people());
  const list = () => contacts.error ? undefined : contacts();
  return <Show when={!contacts.error} fallback={<p class="empty">Contacts unavailable.</p>}>
    <Show when={list()?.length}><h3>Saved contacts</h3>
      <ul class="rows"><For each={list()}>{c => <li><strong>{c.name ? "@" + c.name : "No handle"}</strong></li>}</For></ul>
    </Show>
  </Show>;
}


type Position = { href: string; name: string; holding: string; status: string };

// The maker of a book is a ledger address, but ranges and basket orders use the signing key.
function openPositions(things: readonly Thing[], key: string, here: string | undefined) {
  const rows: Position[] = [];
  for (const t of things) {
    const href = objectHref(t), name = nameOf(t);
    const add = (holding: string, status: string) => rows.push({ href, name, holding, status });
    switch (t.kind) {
      case "book":
        for (const s of t.of.slots) if (here && s.maker && t.of.makers[s.maker - 1] === here) {
          if (t.of.shared && s.orderId && /^[1-9][0-9]*$/.test(s.orderId)) {
            const { cash, tokens } = offerReturns(s);
            rows.push({ href: href + "/collect/" + s.orderId, name: "Shared offer #" + s.orderId,
              holding: [cash && sol(cash), tokens && token(tokens)].filter(Boolean).join(" + ") || "Empty",
              status: s.qty === "0" ? "Collect proceeds" : s.owed === "0" ? "Open · review cancellation" : "Partly filled · review collection" });
            continue;
          }
          if (s.qty !== "0") add((s.ask ? "Sell " : "Buy ") + token(s.qty), sol(s.price) + " per " + TOKEN);
          if (s.owed !== "0") add(s.ask ? sol(s.owed) : token(s.owed), "To collect");
        }
        break;
      case "hall":
      case "claims": {
        const hall = t.kind === "hall" ? t.of : t.of.hall;
        if (!hall) break;
        const names = t.kind === "hall" ? t.of.market.goods.map(g => g.name) : t.of.of.legs;
        for (const order of hall.waiting) if (order.owner === key) {
          const [first, last] = order.basket;
          add((order.sell ? "Sell " : "Buy ") + order.lots + " × " + names.slice(first, last + 1).join(" + "), "Batch " + order.batch + " pending");
        }
        for (const order of hall.ended) if (order.owner === key) {
          const parts = "takes" in order
            ? order.takes.map(x => x.asset === "0" ? sol(x.amount) : x.amount + " " + (t.kind === "hall" ? t.of.market.goods.find(g => g.asset === x.asset)?.name ?? x.asset : x.asset))
            : [sol(order.lamports), ...order.legs.map(x => x.amount + " " + names[x.leg])];
          add(parts.join(", ") || "Batch " + order.batch, "Collect");
        }
        break;
      }
      case "agent":
        for (const d of t.of.dues) {
          if (d.way === "here" && d.to === here) add(sol(d.lamports), "Collect");
          if (d.way === "above" && d.to === key) add(sol(d.lamports), "To Solana");
        }
        for (const d of t.of.asset_dues ?? []) if (d.to === here)
          add(d.deltas.map(x => money(x.asset, x.amount)).join(", "), "Owed");
        for (const [letters, status] of [[t.of.inbox, "In inbox"], [t.of.cut?.letters, "In current episode"], [t.of.last?.letters, "Last episode"]] as const) {
          const n = letters?.filter(l => l.from === here).length;
          if (n) add(some(n, "letter"), status);
        }
        break;
      case "contract":
        if (t.of.owner === here) add(sol(t.of.bounty) + " bounty", "Owner");
        break;
      case "identity":
        if (t.of.stewards.includes(key)) add("Verifier", "Steward");
        break;
      case "child":
        if (t.holder === here) add("Child accounts", "Holder");
        break;
    }
  }
  return rows;
}

function Positions(p: Personal & { objects: Directory; here: string | undefined }) {
  const { chain, session, objects } = p, me = session.me()!;
  const [found, setFound] = createSignal<Position[]>([]);
  const [errors, setErrors] = createSignal<string[]>([]);
  const [checked, setChecked] = createSignal<string>();
  const rows = createMemo(() => {
    const result = openPositions(objects.all(), me.publicKey, p.here);
    const notes = objects.all().find(t => t.kind === "notes");
    for (const w of session.view()?.waiting ?? []) {
      const give = w.sell ? token(w.amount) : sol(w.amount), get = w.sell ? sol(w.least) : token(w.least);
      result.push({ href: notes ? objectHref(notes) : "#/you/notes", name: "Private offer", holding: give + " for at least " + get, status:
        w.cleared ? "Collect payout" : w.over ? "Window closed" : w.unknown ? "Checking the order" : "Until slot " + w.until });
    }
    return result.concat(found());
  });

  // A deliberate check, scoped to the current wallet. Some requests can prompt the
  // extension or tell the node which asset accounts to look up. Don't poll them.
  let active = true;
  onCleanup(() => { active = false; });
  const scan = doing(async () => {
    const ledger = session.ledger(), things = objects.all(), batches = chain.state()?.batches;
    setFound([]); setErrors([]); setChecked(undefined);
    async function read(section: string, run: () => Promise<Position[]>) {
      if (!active) return;
      try {
        const entries = await run();
        if (active) setFound(old => old.concat(entries));
      } catch (error) {
        if (active) setErrors(old => [...old, section + " unavailable. " + said(error)]);
      }
    }
    const hall = things.find(t => t.kind === "hall");
    if (hall) await read("Bundle assets", async () =>
      (await ledger.goods()).filter(g => g.amount !== "0").map(g => ({
        name: g.name, href: objectHref(things.find(t => t.kind === "store" && t.good.asset === g.asset) ?? hall),
        holding: count(BigInt(g.amount)), status: "Available",
      })));
    const markets = things.filter(t => t.kind === "claims").filter(t => t.of.notes);
    if (markets.length && (!session.hasExtension() || session.showing())) await read("Claims", async () => {
      const results = await ledger.claimsInMany(markets.map(t => t.of.of));
      return markets.flatMap((t, index) => {
        const result = results[index]!;
        if (result.status === "rejected") {
          if (active) setErrors(old => [...old, t.of.name + " unavailable. " + said(result.reason)]);
          return [];
        }
        return t.of.of.legs.flatMap((name, i) => {
          const n = result.value.reduce((total, c) => c.leg === i ? total + BigInt(c.amount) : total, 0n);
          return n ? [{ name: t.of.name, href: objectHref(t), holding: count(n) + " " + name, status: t.of.outcome ? "Ended" : "Open" }] : [];
        });
      });
    });
    if (chain.runs().studio) await read("Studio", async () => {
      const { studio } = await import("../studio");
      if (!active) return [];
      return (await session.pieces(studio)).filter(x => x.mine).map(x => ({
        name: "Piece " + x.number, href: "#/" + RECORDS.piece[1] + "/" + x.number, holding: "Studio", status: x.shown ? "Public picture" : "Private picture",
      }));
    });
    if (chain.runs().credentials) await read("Credentials", async () =>
      (await session.credentials.list()).map(c => ({
        name: RECORDS.credential[0], href: "#/" + RECORDS.credential[1], holding: "Issuer " + short(c.issuer),
        status: c.standing ? "Listed in era " + c.standing.era : "Not currently listed",
      })));
    if (active) setChecked(batches);
  });
  return <Panel title="Positions and holdings" side={<a href="#/markets">Markets</a>}>
    <Show when={objects.read()} fallback={<p class="empty" role="status">Reading positions…</p>}>
      <Show when={objects.silent().length}><p class="outcome" data-is="failed" role="alert">
        Couldn’t load {objects.silent().join(", ")}. <button type="button" class="text" onClick={objects.retry}>Retry</button>
      </p></Show>
      <Show when={rows().length} fallback={<p class="empty">{objects.silent().length ? "No positions in the available data." : "No positions found in the public listings."}</p>}>
        <table class="stacks">
          <thead><tr><th scope="col">Object</th><th scope="col">Position</th><th scope="col">Status</th></tr></thead>
          <tbody><For each={rows()}>{row => <tr>
            <td data-name="Object"><a href={row.href}>{row.name}</a></td>
            <td data-name="Position">{row.holding}</td><td data-name="Status">{row.status}</td>
          </tr>}</For></tbody>
        </table>
      </Show>
      <Show when={chain.runs().markets || chain.runs().studio || chain.runs().credentials}>
        <p class="fine">Check this wallet for bundle assets, claims, pieces and credentials. The node sees which asset accounts you check.</p>
        <Show when={session.hasExtension() && !session.showing() && chain.runs().markets}>
          <p class="fine">To include claims, show your private balance first.</p>
        </Show>
        <Go of={scan} name={checked() ? "Check again" : "Check wallet holdings"} busy="Checking your wallet…" quiet />
        <Show when={checked()}><p class="fine" role="status">
          {checked() !== chain.state()?.batches ? "New batches since your last wallet check." : errors().length ? "Some holdings couldn’t be checked." : found().length ? "Wallet holdings updated." : "Nothing more found."}
        </p></Show>
        <For each={errors()}>{error => <p class="outcome" data-is="failed" role="alert">{error}</p>}</For>
      </Show>
    </Show>
  </Panel>;
}

type Way = "send" | "add" | "withdraw" | "request";
const WAYS: readonly (readonly [Way, string])[] = [["send", "Send"], ["add", "Add SOL"], ["withdraw", "Withdraw"], ["request", "Request"]];

export function Wallet(p: { chain: Chain; session: Session }) {
  const { chain, session } = p, [way, setWay] = createSignal<Way>("send"), [asks, setAsks] = createSignal(false);
  const account = () => good(session.view()?.account), none = () => session.view()?.account === null, other = () => account() && !account()!.mine;
  /** The account request can outlive the sheet that launched it. */
  const opens = doing(session.openAccount);
  createEffect(() => { if (session.me()) setAsks(false); });
  const home = live<Home>(chain, () => "");
  /** Use the median observed settlement time. Do not advertise a default when the index has no measurements. */
  const settles = () => {
    const h = home.value();
    if (!h) return;
    const ms = h.newest.slice(0, 9).map(r => took(r, h.slot_ms)).filter(x => x !== undefined).sort((a, b) => a - b);
    if (!ms.length) return;
    return lasts((ms[(ms.length - 1) >> 1]! + ms[ms.length >> 1]!) / 2);
  };
  const gate: Gate = {
    settles,
    empty: () => account()?.mine === true && spendable(session) === 0n && !session.registering(),
    add: () => setWay("add"),
    ready: () => account()?.mine === true,
    busy: () => !chain.network() ? "Connecting…" : session.registering() ?? (bad(session.view()?.account) ? "Account unavailable"
      : session.opening() || (session.me() && !session.view()) ? "Reading your account…" : undefined),
    name: () => none() ? "Open it and get test SOL" : session.waits() ? "Open your account" : "Open an account", go: () => { if (session.me()) void opens.start(); else setAsks(true); } };
  const task = () => {
    switch (way()) {
      case "send": return chain.runs().names ? "Send SOL" : "Send SOL with a link";
      case "add": return "Add SOL";
      case "withdraw": return "Withdraw to Solana";
      case "request": return "Request SOL";
    }
  };
  return <div class="stage">
    <div class="stage-head">
      <Switch fallback={<><h1 class="balance-of">Public balance</h1><p class="balance"><span class="skeleton" aria-label="Reading your account" /></p></>}>
        <Match when={session.elsewhere()}><h1>Your account</h1><p class="lead">Your wallet is on another network, so its account here is not shown.</p></Match>
        <Match when={!session.me() && !session.opening()}><h1>{session.waits() ? "Welcome back" : task()}</h1>
          <Show when={session.trouble()}>{e => <p class="banner" role="alert">{e()}</p>}</Show>
          <p class="lead">{session.waits() ? "Use your passkey to reopen your account." : chain.network() ? `Open an account to continue on ${chain.network()!.name}.` : "Connecting to the network…"}</p></Match>
        <Match when={!account() && session.registering()}>{step => <><h1>Opening your account</h1><p class="lead" role="status">{step()}</p><OpeningProgress chain={chain} /></>}</Match>
        <Match when={none()}><h1>{chain.restarted() ? "Open your account again" : "Your account is not open yet"}</h1><p class="lead">Open a public account on {chain.network()?.name}. The wallet will request test SOL from the faucet.</p></Match>
        <Match when={other()}><h1>Your account</h1><p class="banner" role="alert">This account is under a key that is not this wallet's, so it cannot pay from here. Do not send SOL to it.</p></Match>
        <Match when={account()}>{a => <><h1 class="balance-of">Public balance</h1><p class="balance">{decimal(BigInt(a().lamports), 9)} <span>SOL</span></p><Locked session={session} /></>}</Match>
        <Match when={session.trouble() ?? bad(session.view()?.account)}>{e => <><h1>Your account</h1><p class="banner" role="alert">{e()}</p><p><button type="button" onClick={() => void session.refresh()}>Try again</button></p></>}</Match>
      </Switch>
      <Show when={account() && session.trouble()}><p class="outcome" data-is="failed" role="alert">Not up to date: {session.trouble()}</p></Show>
      <Outcome of={opens} />
    </div>
    <Show when={!session.elsewhere() && !other()}><section class="card" aria-label="Pay and be paid">
      <Tabs name="What to do" of={WAYS} value={way()} set={setWay} />
      <Switch>
        <Match when={way() === "send"}><Send chain={chain} session={session} gate={gate} /></Match>
        <Match when={way() === "add"}><Add chain={chain} session={session} gate={gate} /></Match>
        <Match when={way() === "withdraw"}><Withdraw chain={chain} session={session} gate={gate} /></Match>
        <Match when={way() === "request"}><Request chain={chain} session={session} gate={gate} /></Match>
      </Switch>
    </section></Show>
    <div class="stage-side">
      <Show when={!session.elsewhere() && !account() && session.me()}>{me => <NewWallet me={me()} />}</Show>
      <Unsaved session={session} holds={BigInt(account()?.lamports ?? 0) > 0n} />
      <Waiting chain={chain} session={session} />
      <Activity chain={chain} session={session} />
      <Show when={session.me() && !session.elsewhere()}>
        <p class="actions"><a href="#/you">View accounts</a><Show when={chain.runs().names}><a href="#/apps/names">Manage names</a></Show><Show when={account()}><a href="#/you/keys">Keys and recovery</a></Show></p>
      </Show>
      <p class="notice">Test SOL has no monetary value. Solana checks a proof of each batch. <a href="#/docs/about">How settlement works</a></p>
    </div>
    <Sheet title={session.waits() ? "Open your account" : "Open an account"} open={asks()} close={() => setAsks(false)}><Begin chain={chain} session={session} then={() => opens.start()} /></Sheet>
  </div>;
}

/** What stands between a visitor and an action: until there is an account, the action's button opens one. What was typed stays. */
type Gate = { settles: () => string | undefined; empty: () => boolean; add: () => void; ready: () => boolean; busy: () => string | undefined; name: () => string; go: () => void };
const Do = (p: { gate: Gate; pays?: boolean; children: JSX.Element }) => <Show when={!p.pays || !p.gate.empty()} fallback={<div class="go"><button type="button" class="primary" onClick={() => p.gate.add()}>Add SOL first</button></div>}><Show when={p.gate.ready()} fallback={<div class="go"><button type="button" class="primary" disabled={p.gate.busy() !== undefined} onClick={() => p.gate.go()}>{p.gate.busy() ?? p.gate.name()}</button></div>}>{p.children}</Show></Show>;

function Begin(p: { chain: Chain; session: Session; then: () => Promise<void> }) {
  const { session } = p, [code, setCode] = createSignal(""), [restoring, setRestoring] = createSignal(false);
  // The account is opened by the page under this sheet, which goes as soon as there is a key.
  const run = (from: Parameters<Session["start"]>[0]) => async () => { await session.start(from); void p.then(); };
  const fresh = doing(run("new")), again = doing(async () => run({ code: code() })()), has = () => session.solana.found().length > 0;
  const byPasskey = async (from: "passkey" | "my passkey") => { await session.start(from); void p.then(); };
  // First is what works for this visitor at once: the passkey that opened their account here, the Solana wallet in this browser, the passkeys of this device, or a key in this browser.
  const passkeys = () => session.passkeys() !== "no", first = () => session.waits() ? "passkey" : has() ? "solana" : session.passkeys() === "yes" ? "passkey" : "here";
  const pick = () => <PickWallet session={session} quiet={first() !== "solana"} name={w => "Continue with " + w} then={async () => { await session.start("solana"); void p.then(); }} />;
  const bySolana = () => <div class="option">
    <Show when={has()} fallback={<details><summary>Use a Solana wallet</summary>{pick()}</details>}>
      {pick()}<p class="fine">Sign a message once. Use the same wallet to reopen this account elsewhere.</p>
    </Show>
  </div>;
  const here = () => <div class="option"><Go of={fresh} name="Open an account here" busy="Making your keys…" quiet={first() !== "here"} />
    <p class="fine">This browser stores your key. Save your recovery code to use the wallet elsewhere.</p></div>;
  const key = () => <Show when={passkeys()}><div class="option"><ByPasskey session={session} name={session.waits() ? "Open my account" : "Open an account with a passkey"} busy="Waiting for your passkey…" quiet={first() !== "passkey"} then={byPasskey} />
    <Show when={session.waits()}><p class="fine">Use the passkey that you opened this account with.</p></Show></div></Show>;
  /** Whether the passkey that this browser waits for makes the keys, or only signs for a wallet that is stored here. */
  const [makes] = createResource(session.waits, () => session.ofPasskey());
  const byCode = () => <div class="option"><Show when={restoring()} fallback={<button type="button" class="text" onClick={() => setRestoring(true)}>I have a recovery code</button>}>
    <form class="form" onInput={again.clear} onSubmit={e => { e.preventDefault(); void again.start(); }}><Field name="Recovery code" value={code()} set={setCode} area /><Go of={again} name="Open it" busy="Making your keys…" quiet /></form></Show></div>;
  return <>
    <Show when={!session.waits()} fallback={<p class="fine">Your account and its balance are where you left them. Your passkey opens them again.</p>}>
      <p class="fine">A new account on {p.chain.network()?.name} requests test SOL from the faucet. Availability depends on its limits.</p>
    </Show>
    <Show when={session.trouble()}><p class="banner" role="alert">{session.trouble()}</p></Show>
    <Show when={!session.hasExtension()} fallback={<><p class="fine">The Solana² Cipherclerk is installed in this browser. It shows you each request before it signs.</p><Go of={fresh} name="Connect the extension" busy="Waiting for the extension…" /></>}>
      <Show when={!session.waits()} fallback={<>{key()}
        <details class="option"><summary>Open a different account</summary>
          <p class="fine">{makes() === false ? "This browser then removes the wallet that this passkey opens. Only its recovery code brings it back." : "This browser then forgets which passkey opens the account above. The passkey itself still opens it, with “Use another passkey”."}</p>
          {here()}{bySolana()}{byCode()}</details></>}>
        <Switch fallback={<>{here()}{key()}{bySolana()}</>}><Match when={first() === "passkey"}>{key()}{here()}{bySolana()}</Match><Match when={first() === "solana"}>{bySolana()}{key()}{here()}</Match></Switch>
        {byCode()}
      </Show>
    </Show>
  </>;
}

/** SOL in the wallet's private notes. */
const privateSol = (session: Session) => (session.view()?.notes ?? []).filter(h => !h.spent && h.asset === "0").reduce((n, h) => n + BigInt(h.amount), 0n);
/** An amount that the account has with its fee, and what is `beside` it. */
function amountOf(session: Session, text: string, beside = 0n): bigint {
  const n = units(text, 9), has = BigInt(good(session.view()?.account)?.lamports ?? 0) + beside;
  if (!n) throw new Error("Enter an amount of SOL above zero.");
  if (n + FEE > has) throw new Error(has > FEE ? `You can send up to ${sol(has - FEE)}. The fee is ${sol(FEE)}.` : "Your balance is too small. Add SOL first.");
  return n;
}
const Amount = (p: { name: string; value: string; set: (v: string) => void; most?: bigint | undefined }) =>
  <Sum name={p.name} label="Amount" of="SOL" value={p.value} set={p.set} most={p.most} has={p.most !== undefined && p.most > 0n ? `Up to ${sol(p.most)}` : undefined} />;
const spendable = (session: Session) => { const n = BigInt(good(session.view()?.account)?.lamports ?? 0) - FEE; return n > 0n ? n : 0n; };

function Send(p: { chain: Chain; session: Session; gate: Gate }) {
  const [amount, setAmount] = createSignal(""), [made, setMade] = createSignal<string>();
  const [to, setTo] = createSignal(""), [found, setFound] = createSignal<Awaited<ReturnType<Session["find"]>>>();
  const write = (v: string) => { setTo(v); setFound(undefined); find.clear(); };
  const look = async () => {
    const query = to(), f = await p.session.find(query);
    if (to() !== query) return;
    if (!f) throw new Error(f === null ? `Nobody has the name ${to().trim()}.` : "Nobody has taken a name on this network yet.");
    setFound(f);
  };
  const find = doing(look);
  const pay = doing(async () => {
    const who = found(), n = amountOf(p.session, amount(), privateSol(p.session));
    if (!who) return;
    await p.session.act(x => x.pay(who, n));
    setAmount(""); write("");
    return `Paid @${who.name} privately.`;
  });
  const go = doing(async () => {
    const n = amountOf(p.session, amount()), before = new Set(p.session.view()?.links.map(l => l.id));
    await p.session.act(x => x.give(n));
    setMade(p.session.view()?.links.find(l => !before.has(l.id))?.seed);
    setAmount("");
  });
  const step = () => !to().trim() ? go : found() ? pay : find;
  const names = () => p.chain.runs().names;
  return <Show when={made()} fallback={<><form class="form" onInput={() => { go.clear(); pay.clear(); }} onSubmit={e => { e.preventDefault(); if (p.gate.ready()) void step().start(); else if (!p.gate.busy()) p.gate.go(); }}>
      <Amount name="You send" value={amount()} set={setAmount} most={spendable(p.session)} />
      <Show when={names()}><Field name="To" value={to()} set={write} placeholder="@name" help="Leave blank to create a payment link." /></Show>
      <Show when={found()}>{f => <Who session={p.session} of={f()} changed={() => void find.start()} />}</Show>
      <Show when={!to().trim()}><p class="fine">Anyone with the link can claim the SOL. Share it privately. You can reclaim the payment until someone takes it.</p></Show>
      <WayOut session={p.session} into="link" />
      <Show when={found() && !found()?.payment}><p class="outcome" role="alert" data-is="failed">This name has no payment address.</p></Show>
      <Lines of={[["Payment fee", sol(FEE)], p.gate.settles() !== undefined && ["Recent settlement median", p.gate.settles()]]} />
      <Do gate={p.gate} pays><Switch>
        <Match when={!to().trim()}><Go of={go} name="Make the link" busy="Creating link…" /></Match>
        <Match when={!found()}><Go of={find} name="Look it up" busy="Checking it against the ledger…" /></Match>
        <Match when={found()?.payment && !found()?.warning}><Go of={pay} name={`Send to @${found()!.name}`} busy="Sending…" /></Match>
      </Switch></Do></form>
      <Show when={pay.state().is === "done" && !to()}><p class="outcome" data-is="done" role="status">{(pay.state() as { text: string }).text}</p></Show>
      <Show when={names() && p.gate.ready()}><People session={p.session} pick={n => { write("@" + n); void find.start(); }} /></Show></>}>
      {seed => <div class="form shares"><h2>Your link is ready</h2><Share chain={p.chain} seed={seed()} /><p class="fine">Send this link privately. Anyone who has it can claim the payment.</p><p class="fine"><button type="button" class="text" onClick={() => setMade(undefined)}>Make another</button></p></div>}</Show>;
}
function Share(p: { chain: Chain; seed: string }) {
  const link = () => linkTo(p.chain, p.seed);
  return <><Code2D text={link()} what="The link as a QR code" /><div class="actions"><CopyButton text={link()} name="Copy the link" primary />
    <Show when={typeof navigator.share === "function"}><button type="button" onClick={() => void navigator.share({ url: link() }).catch(() => {})}>Share…</button></Show></div></>;
}

interface Offer { lamports: string; left_today: number }
function Add(p: { chain: Chain; session: Session; gate: Gate }) {
  return <Show when={p.gate.ready()} fallback={<div class="form"><p class="fine">Deposit test SOL from a wallet on {onDevnet(p.chain) ? "Solana Devnet" : "the Solana network used by " + p.chain.network()?.name}.</p><Do gate={p.gate}><></></Do></div>}><AddTo chain={p.chain} session={p.session} /></Show>;
}
function AddTo(p: { chain: Chain; session: Session }) {
  const { session, chain } = p, { solana } = session, [amount, setAmount] = createSignal(""), [here, setHere] = createSignal("");
  const { balance, now, refetch } = solanaBalance(chain, session), own = () => {
    const value = good(session.view()?.solana)?.balance;
    return value === undefined ? undefined : BigInt(value);
  };
  const [offer, { refetch: askAgain }] = createResource(() => chain.network() && chain.url(), () => asked<Offer>(chain.node(), "/faucet").catch(e => ({ error: said(e) })));
  const had = () => session.view()?.activity.some(e => e.title.startsWith("Test SOL") && e.status === "done");
  const rent = solanaRent(chain), most = (n: bigint | undefined) => { const r = rent(); return n === undefined || !r ? undefined : payable(n, r); };
  const need = async (text: string, has: Promise<bigint>) => toPayIn(units(text, 9), await has, await rentAt(chain.network()!), onDevnet(chain));
  const from = doing(async () => {
    const n = await need(amount(), now()), detail = await session.act(x => x.deposit(n, solana.outside()));
    setAmount(""); void refetch();
    return detail || "Deposit received.";
  });
  const move = doing(async () => {
    const n = await need(here(), new Solana(chain.network()!.rpc, chain.network()!.sequencer).balance(session.me()!.address));
    const detail = await session.act(x => x.deposit(n));
    setHere("");
    return detail || "Deposit received.";
  });
  const free = doing(async () => (await session.act(x => x.faucet())) || "Test SOL received.");
  return <>
    <WayOut session={session} into="account" />
    <Show when={solana.outside()} fallback={<div class="form"><p class="fine">Pay in from a Solana wallet in this browser.</p><PickWallet session={session} quiet name={w => "Connect " + w} /></div>}>
      <form class="form" onInput={from.clear} onSubmit={e => { e.preventDefault(); void from.start(); }}>
        <Amount name="You add" value={amount()} set={setAmount} most={most(balance())} /><Connected session={session} />
        <Show when={balance() === 0n || (balance() !== undefined && rent() && most(balance()) === 0n)}><p class="fine">{balance() === 0n ? "This wallet has no SOL on this network." : `This wallet has ${sol(balance()!)} on Solana, which is too little for a deposit (needs more than ${sol(depositFloor(rent()!))} for fee, deposit record, and account minimum).`} <Show when={onDevnet(chain)}>Get Devnet SOL from <a href="https://faucet.solana.com" target="_blank" rel="noopener">faucet.solana.com</a> (or with <code>solana airdrop</code>).</Show></p></Show>
        <Lines of={[["Fee on Solana", sol(FEE)], rent() && ["Lent until it settles", sol(rent()!.record)]]} />
        <DevnetFirst session={session} chain={chain} /><Go of={from} name="Add it" busy="Waiting for your wallet and Solana…" /></form></Show>
    <Show when={!had()}><h3>Test SOL from the faucet</h3>
      <Switch fallback={<p class="empty">Asking the faucet…</p>}>
        <Match when={bad(offer())}>{e => <p class="empty">Couldn’t reach the faucet. {e()} <button type="button" class="text" onClick={() => void askAgain()}>Try again</button></p>}</Match>
        <Match when={good(offer())?.left_today === 0}><p class="empty">The faucet has reached its daily limit. Try tomorrow or deposit from Solana.</p></Match>
        <Match when={good(offer()) && !/^\d+$/.test(good(offer())!.lamports)}><p class="empty">No faucet amount available.</p></Match>
        <Match when={good(offer())}>{o => <Go of={free} name={`Get ${sol(o().lamports)}`} busy="Waiting for Solana…" quiet />}</Match>
      </Switch></Show>
    <h3>This wallet on Solana</h3>
    <p class="fine"><Copy text={session.me()!.address} what="this wallet's Solana address" head={8} tail={8} /> on {onDevnet(chain) ? "Devnet" : chain.network()?.name}</p>
    <Show when={own() !== undefined} fallback={<p class="empty">{bad(session.view()?.solana) ?? "Reading balance…"}</p>}>
      <Show when={most(own()) === 0n && rent()} fallback={<p class="fine">Balance {sol(own()!)}. You can also send test SOL to this address before depositing.</p>}>
        <p class="fine">Balance {sol(own()!)} — too little for a deposit (Solana needs more than {sol(depositFloor(rent()!))} for its fee, deposit record, and account minimum). <Show when={onDevnet(chain)} fallback={<>Send more test SOL to this address before depositing.</>}>Get Devnet SOL from <a href="https://faucet.solana.com" target="_blank" rel="noopener">faucet.solana.com</a> (or with <code>solana airdrop</code>) and send it to this address first.</Show></p>
      </Show>
    </Show>
    <Show when={(most(own()) ?? 0n) > 0n}><form class="form" onInput={move.clear} onSubmit={e => { e.preventDefault(); void move.start(); }}><Amount name="You move in" value={here()} set={setHere} most={most(own())} /><Go of={move} name="Move it in" busy="Waiting for Solana…" quiet /></form></Show>
  </>;
}

/** What the entries of a withdrawal through Solana's queue lend: rent for some 14,000 bytes, by the rate of a local chain, which is the highest. */
const FORCED_LENDS = 100_000_000n;

function Withdraw(p: { chain: Chain; session: Session; gate: Gate }) {
  const { session, chain } = p, rent = solanaRent(chain), [amount, setAmount] = createSignal(""), [typed, setTyped] = createSignal(false);
  const who = addressed(session, "solana"), own = () => session.solana.outside()?.address ?? "";
  const to = () => who.named() ? (who.at() ? base58(who.at()!) : "") : typed() ? who.text() : own();
  const go = doing(async () => {
    const n = amountOf(session, amount());
    if (!to().trim()) throw new Error(who.named() ? "Look the name up first." : "Enter the Solana address to pay.");
    const least = rent()?.least;
    if (least !== undefined && n < least) throw new Error(`Withdraw ${sol(least)} or more. Solana does not open an address with less.`);
    const target = typed() ? await who.solanaAddress() : own();
    if (address32(target) === await session.accountKey()) throw new Error("That is your Solana² account. Enter the recipient’s Solana address.");
    const by = typed() ? who.receipt() : undefined, entry = await session.actEntry(x => x.withdraw(n, target), true);
    if (by) await kept(chain, by.name, by, "Withdrew " + sol(n), entry.seq);
    setAmount("");
    return "Withdrawal submitted. Follow it under In progress.";
  });
  // The same withdrawal without the operators: sealed, through the vault's queue on Solana.
  const [forces] = createResource(() => session.me() && chain.network()?.vault, () => session.forces().catch(() => false));
  const [step, setStep] = createSignal(""), onSolana = () => { const s = good(session.view()?.solana); return s && BigInt(s.balance); };
  const force = doing(async () => {
    const n = amountOf(session, amount()), target = to().trim() ? typed() ? await who.solanaAddress() : own() : "";
    if (!target) throw new Error(who.named() ? "Look the name up first." : "Enter the Solana address to pay.");
    const least = rent()?.least;
    if (least !== undefined && n < least) throw new Error(`Withdraw ${sol(least)} or more. Solana does not open an address with less.`);
    if (address32(target) === await session.accountKey()) throw new Error("That is your Solana² account. Enter the recipient’s Solana address.");
    try { await session.act(x => x.withdraw(n, target, { told: setStep })); } finally { setStep(""); }
    setAmount("");
    return "The network ran your withdrawal. Follow it under In progress.";
  });
  return <form class="form" onInput={() => { go.clear(); force.clear(); }} onSubmit={e => { e.preventDefault(); if (p.gate.ready()) void go.start(); else if (!p.gate.busy()) p.gate.go(); }}>
      <Amount name="You withdraw" value={amount()} set={setAmount} most={spendable(session)} />
      <To session={session} of={{ ...who, text: () => typed() ? who.text() : own(), write: v => { setTyped(true); who.write(v); } }} name="Solana address" placeholder={(onDevnet(chain) ? "Devnet address" : "Solana address") + (chain.runs().names ? " or @name" : "")} />
      <Show when={session.me() && !session.solana.outside() && session.solana.found().length}><PickWallet session={session} quiet name={w => `Use my ${w} address`} /></Show>
      <Lines of={[["Withdrawal fee", sol(FEE)], p.gate.settles() !== undefined && ["Recent settlement median", p.gate.settles()]]} />
      <p class="fine">The recipient can claim the SOL once the batch settles. Solana shows the address and amount.</p>
      <Do gate={p.gate} pays><Go of={go} name="Withdraw" busy="Sending…" />
        <Show when={forces()}><details class="chapter" id="force"><summary>The operators ignore you?</summary>
          <p class="fine">Send this withdrawal through the vault’s queue on Solana. It is sealed: nobody reads it before its place in the queue is fixed, and the network has to take it in. It takes some minutes.</p>
          <p class="fine">This wallet’s own address on Solana posts it, in about four entries. It lends some {sol(FORCED_LENDS)} for them, which comes back, and has {onSolana() === undefined ? "an unknown balance" : sol(onSolana()!)}.</p>
          <Go of={force} name="Send it through Solana" busy={step() || "Signing the withdrawal…"} quiet disabled={(onSolana() ?? 0n) < FORCED_LENDS} />
          <Show when={force.state().is === "busy" && !step()}><p class="fine" role="status">The members open it when its window on Solana is over, and the network runs it.</p></Show>
        </details></Show></Do>
    </form>;
}

/** Until the account's address may be given out. */
const NotYet = (p: { session: Session }) => <>{p.session.addressReady().progress ?? "Waiting for this account’s first batch"}. You can ask for SOL once the account settles.</>;

function Request(p: { chain: Chain; session: Session; gate: Gate }) {
  const [amount, setAmount] = createSignal(""), [key] = createResource(() => p.session.me()?.address, () => p.session.accountKey());
  const link = () => { const n = units(amount(), 9); return key() && (amount() === "" || n) ? askFor(p.chain, key()!, n ? decimal(n, 9).replaceAll(",", "") : undefined) : undefined; };
  return <div class="form">
    <Sum name="You ask for" label="Amount, if you want to set one" of="SOL" value={amount()} set={setAmount} has="Empty for any amount" />
    <p class="fine">Share a link or QR code. The payer needs a Solana wallet on {onDevnet(p.chain) ? "Devnet" : "the network used by " + p.chain.network()?.name}.</p>
    <Do gate={p.gate}><Show when={p.session.addressReady().done} fallback={<p class="empty" role="status"><NotYet session={p.session} /></p>}>
      <Show when={link()} fallback={<p class="outcome" data-is="failed">{key() ? "Enter an amount of SOL, or none." : ""}</p>}>{l => <div class="shares"><Code2D text={l()} what="The request as a QR code" /><div class="actions"><CopyButton text={l()} name="Copy the link" primary /></div></div>}</Show></Show></Do>
  </div>;
}

/** What has not arrived yet: SOL on its way to Solana, and links that nobody has opened. */
function Waiting(p: { chain: Chain; session: Session }) {
  const [all, setAll] = createSignal(false);
  onCleanup(p.session.watchLinks(() => all() ? "all" : SHOWN_LINKS));
  if (p.session.view()?.links.some(l => !l.taken)) void p.session.refreshLinks();
  const exits = () => p.session.view()?.exits.filter(x => !x.claimed) ?? [], links = () => p.session.view()?.links.filter(l => !l.taken) ?? [];
  const shown = () => all() ? links() : links().slice(0, SHOWN_LINKS);
  return <Show when={exits().length + links().length}><Panel title="In progress"><ul class="rows">
    <Rows each={exits()} by={x => x.id}>{x => {
      const at = () => p.chain.settles(Number(x.seq)), claim = doing(async () => { await p.session.act(l => l.claim(x.id, p.session.solana.outside())); });
      return <li><strong>{x.token ? decimal(BigInt(x.token.amount), x.token.decimals) + " SPL · " + short(base58(x.token.mint)) : sol(x.lamports)}</strong><div><span>To {short(base58(x.to), 4, 4)} on Solana</span>
        <Show when={x.settled || at().done} fallback={<small><a href={"#/network/batch/" + x.seq}>Batch {x.seq}</a> · {at().progress}</small>}>
          <small>Batch settled. Awaiting payout.</small></Show></div>
        <Show when={x.settled && p.session.overdue(x.id)}><Go of={claim} name="Pay it out" busy="Waiting for Solana…" quiet /></Show></li>;
    }}</Rows>
    <Rows each={shown()} by={x => x.id}>{x => {
      const back = doing(async () => { await p.session.act(l => l.take(x.seed)); });
      return <li><strong>{sol(x.lamports)}{x.tokens && " + " + money(x.tokens[0], x.tokens[1])}</strong><div><span>Unclaimed link</span><small>Anyone with the link can claim it</small></div>
        <div class="actions"><CopyButton text={linkTo(p.chain, x.seed)} name="Copy the link" /><Go of={back} name="Take it back" busy="Taking it back…" quiet /></div></li>;
    }}</Rows>
  </ul><Show when={links().length > SHOWN_LINKS && !all()}><p class="fine"><button type="button" class="text" onClick={() => { setAll(true); void p.session.refreshLinks(); }}>Show all {some(links().length, "open link", "open links")}</button></p></Show></Panel></Show>;
}

function Activity(p: { chain: Chain; session: Session }) {
  const [all, setAll] = createSignal(false), list = () => p.session.view()?.activity ?? [];
  const state = (e: Entry) => {
    if (e.flowOutcome?.state === "credited") return "Credits verified";
    if (e.flowOutcome?.state === "entitled") return "Waiting for collection";
    if (e.status === "unconfirmed") return "Unconfirmed";
    if (e.offer && !e.offer.gone) {
      const order = p.session.view()?.waiting.find(w => w.id === e.id);
      if (order) return order.cleared ? "Collect payout" : order.over ? "Window closed" : order.unknown ? "Checking the order" : "Waiting for a trade";
    }
    if (e.status !== "done") return e.status === "working" ? "In progress" : "Did not go through";
    if (e.exit?.claimed) return "Arrived on Solana";
    if (e.seq === undefined || e.title.startsWith("Paid out")) return "Done";
    const at = orderProgress(p.chain.settles(Number(e.seq)), e.venuePayment);
    return at.done ? "Settled on Solana" : at.progress;
  };
  return <Show when={list().length}><Panel title="Activity"><ul class="rows activity">
    <For each={all() ? list() : list().slice(0, 8)}>{e => <li data-is={e.status}><div><span>{e.title}</span>
      <small>{state(e)}, <Show when={e.seq !== undefined}><a href={"#/network/batch/" + e.seq}>batch {e.seq}</a>, </Show>{ago(e.at)}<Show when={e.signature}>{s => <>, <Seen chain={p.chain} of={s()} is="tx">Solana transaction</Seen></>}</Show></small>
      <Show when={e.detail}><small>{plainly(e.detail, p.session.asset())}</small></Show>
      <CheckOrder session={p.session} entry={e} /></div>
      <Show when={e.moved}>{n => <strong>{n().startsWith("-") ? "" : "+"}{sol(n())}</strong>}</Show></li>}</For>
  </ul><Show when={list().length > 8 && !all()}><p class="fine"><button type="button" class="text" onClick={() => setAll(true)}>Show all {some(list().length, "entry", "entries")}</button></p></Show></Panel></Show>;
}
