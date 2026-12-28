// SPDX-License-Identifier: AGPL-3.0-or-later
// The user's wallet, through its Wallet Standard features: the extension where it is installed, and otherwise the same wallet in this page, which
// `keeper` makes, restores and removes. `Ledger` is the wallet's own way of working the network. Here it asks the wallet for signatures and proofs, and the
// module without keys (`chain.ts`) for everything that needs none, so this page never holds a key.
import { batch, createComputed, createSignal, on } from "solid-js";
import walletStyle from "../wallet-ext/style.css?raw";
import type { Core, Review } from "../wallet-ext/src/core";
import { type Act, type Credential, type CredentialSummary, Doors, type Policy, type Presented, type Standing } from "../wallet-ext/src/credentials";
import { type CredentialProver, type Keeper, extension, prepareEmbedded } from "../wallet-ext/src/embedded";
import { type Crossing, type Entry, Ledger, type LinkCheck, type Overview, type Party, stillIn } from "../wallet-ext/src/ledger";
import type { InvoiceNote } from "./lib/invoice_note";
import { addressGate } from "./lib/own_account";
import { NamingClient } from "./lib/naming_client";
import type { LookupTarget, Person } from "./lib/naming_book";
import { forgetContacts } from "./lib/naming_storage";
import type { Held, Pieces, Proved, Secret } from "../wallet-ext/src/pieces";
import { type Kept, Ports } from "../wallet-ext/src/port";
import { Node } from "../wallet-ext/src/node";
import { type Support, support } from "../wallet-ext/src/passkey";
import { type SolanaSquaredWallet, approved } from "../wallet-ext/src/provider";
import { browserKey, sealedIn } from "../wallet-ext/src/vault";
import type { PageRecord, PageStore } from "../wallet-ext/src/page-records";
import type { Network, Store } from "../wallet-ext/src/wallet";
import { hex, unhex } from "../wallet-ext/src/wire";
import { heard } from "./lens";
import { type Chain, HOME, checker, walletBytes } from "./chain";
import { plainly, said } from "./format";
import { solanaWallets } from "./solana";
import { bad, good } from "./ui";
import { ahead } from "./provers";

/** Whether an account's address is given out only once Solana has settled a batch that has the account. Until then, SOL sent to the address is out of reach if the
 *  vault is frozen for good first (`docs/notes/solana-squared-closed-world.md`). `false` gives it out at once. */
const ADDRESS_AFTER_SETTLEMENT = true;
/** The node, and the vault behind it, for which a Solana wallet's signature made the key in this browser. For another vault there it makes another. */
const SIGNED_FOR = "solana2/signed-for";
function signedFor(): { at: string; vault: string } | undefined {
  const s = localStorage.getItem(SIGNED_FOR);
  if (s === null) return undefined;
  return s.startsWith("{") ? JSON.parse(s) as { at: string; vault: string } : { at: HOME, vault: s };
}

/** The address of the wallet whose recovery code its holder has. It goes when they sign out. */
const SAVED = "solana2/code-saved";
const KEPT = "This browser has a wallet that did not open. Its key is still here: try again, or reload the page. A recovery code opens another wallet in its place. What went wrong: ";

export type Me = { address: string; publicKey: string };

/** What the wallet's account is under where the ledger takes one-time keys. The wallet takes a moment to make them. */
async function oneTimeKeyOf(wallet: SolanaSquaredWallet): Promise<string> {
  const account = wallet.accounts[0];
  if (!account) throw new Error("The wallet is locked.");
  return hex(await wallet.features["solanasquared:oneTime"].key(account));
}

const pinsOf = ({ bridge, vault, chain, instance, solana, programs, sealers }: Network) => ({ bridge, vault, chain, instance, solana, programs, sealers });

/** The ledger as anybody reads it. */
function reader(core: Core, network: Network): Ledger {
  const nobody = async () => { throw new Error("Connect the wallet first."); };
  return new Ledger({ core, account: undefined, lists: () => ({ get: nobody, set: nobody }), network: async () => network, pins: async () => pinsOf(network), approve: nobody, holdings: nobody, claims: nobody, oneTimeKey: nobody, holdsKey: nobody, madeOneTime: nobody, receive: nobody, pieces: nobody }, new NamingClient(network));
}

/** Where this page keeps what a wallet did on a network: the network's vault, and the wallet's address. The seeds of its links are in it. */
const LISTS = /^solana2\/([0-9a-f]{16})\/([^/]+)\//;
const placeOf = (vault: string, address: string) => `solana2/${vault.slice(0, 16)}/${address}/`;
/** Take the lists of `address` out of this browser, on every network; or of everybody. */
function forget(address?: string): void { for (const k of Object.keys(localStorage)) { const m = LISTS.exec(k); if (m && (address === undefined || m[2] === address)) localStorage.removeItem(k); } }
/** The same with the saved contacts of `address`, for whoever signs out. Nothing else removes them: a browser that lost its lists alone still knows who was saved. */
async function forgetAll(address: string): Promise<void> {
  forget(address);
  // A contact turn of another tab may be under way. It writes the witness of a book that goes here, so both go once it has ended.
  const contacts = async () => { forget(address); await forgetContacts(address); };
  await (navigator.locks ? navigator.locks.request("solana2/naming", contacts) : contacts());
}

/** The lists that the page keeps at `at`, sealed under `key`. Nothing is written once the wallet is gone (`still`). */
function listsAt(at: string, key: CryptoKey, still: () => boolean): Store {
  return sealedIn({ get: async k => JSON.parse(localStorage.getItem(at + k) ?? "null") ?? undefined, set: async (k, v) => { if (still()) localStorage.setItem(at + k, JSON.stringify(v)); } }, Promise.resolve(key));
}

function party(wallet: SolanaSquaredWallet, core: Core, network: Network, me: Me, shows: () => boolean, keeper: Keeper | undefined, handed: (admission: string) => void, lists: PageStore, still: () => boolean): Party {
  let key: Promise<string> | undefined;
  const ours = keeper !== undefined;
  return {
    core, account: me, lists: () => lists,
    ...(keeper ? {
      directoryQuote: () => keeper.directoryQuote(),
      async approveEvaluatedName(request: Record<string, unknown>, exchange: Parameters<Keeper["approveEvaluatedName"]>[1]) {
        if (!still()) throw new Error("Open this wallet and network before evaluating the name.");
        const signed = await keeper.approveEvaluatedName(request, exchange);
        if (!still()) throw new Error("Wallet or network changed while signing the name.");
        return signed;
      },
    } : {}),
    network: async () => network,
    pins: async () => pinsOf(network),
    approve: async request => {
      if (!still()) throw new Error("Wallet or network changed. Review the order again.");
      const answer = await approved(wallet, request);
      if (still() && typeof answer.admission === "string") handed(answer.admission);
      return answer;
    },
    // A site sees no notes until the user says so in the wallet.
    holdings: async of => shows() ? [...await wallet.features["solanasquared:shielded"].syncedNotes(of)] : [],
    claims: async of => { if (!ours && !shows()) throw new Error("Show your notes on the page Swap first. Your claims are among them."); return [...await wallet.features["solanasquared:shielded"].claims(of)]; },
    oneTimeKey: () => key ??= oneTimeKeyOf(wallet).catch(e => { key = undefined; throw e; }),
    holdsKey: async (key, nonce) => {
      const account = wallet.accounts[0];
      if (!account) throw new Error("The wallet is locked.");
      return wallet.features["solanasquared:oneTime"].holds(account, unhex(key), nonce);
    },
    madeOneTime: async () => { const account = wallet.accounts[0]; if (account) await wallet.features["solanasquared:oneTime"].made(account); },
    pieces: async pieces => wallet.features["solanasquared:pieces"].held(pieces),
    receive: async nonce => hex((await wallet.features["solanasquared:receive"].address(nonce)).address),
  };
}

export function createSession(chain: Chain) {
  const [me, setMe] = createSignal<Me>(), [elsewhere, setElsewhere] = createSignal<string>();
  const [view, setView] = createSignal<Overview>(), [trouble, setTrouble] = createSignal<string>();
  // The sealed journal can answer while overview is waiting for the network.
  // Replace the same entry in Activity, keeping other actions in their original order.
  const withOrder = (activity: Entry[], order: Entry) => activity.some(e => e.id === order.id)
    ? activity.map(e => e.id === order.id ? order : e) : [order, ...activity];
  const [saved, setSaved] = createSignal(localStorage.getItem(SAVED));
  const [invoiceNote, selectInvoiceNote] = createSignal<InvoiceNote>();
  const [showing, setShowing] = createSignal(false), [opening, setOpening] = createSignal(true);
  /** The last admission that left the wallet, for a door or beside a spend. */
  const [handed, setHanded] = createSignal<string>();
  /** Whether a wallet can be made of a passkey here, and whether one opens the wallet that this browser knows and has not yet. */
  const [passkeys, setPasskeys] = createSignal<Support>("no"), [waits, setWaits] = createSignal(false), [passkeyed, setPasskeyed] = createSignal(false);
  void support(true).then(setPasskeys);
  const solana = solanaWallets();
  /** The lists of whoever is here, on the network of a vault. */
  let listsOf: ((vault: string) => PageStore) | undefined;
  let names: NamingClient | undefined;
  let credentialProver: CredentialProver | undefined;
  let keeper: Keeper | undefined, paying = false, looks: ReturnType<typeof setTimeout> | undefined;
  /** Since when each exit could be paid out. */
  const payable = new Map<string, number>();
  const linkWatchers = new Set<() => LinkCheck>();
  function wantedLinks(): LinkCheck {
    let cap = 0;
    const ids = new Set<string>();
    for (const w of linkWatchers) {
      const m = w();
      if (m === "all") return "all";
      if (typeof m === "number") cap = Math.max(cap, m);
      else for (const id of m) ids.add(id);
    }
    if (ids.size && !cap) return [...ids];
    return cap;
  }
  /** The wallets of three devices that the wallet here is a device of, or keeps the terms of (`port.ts`). */
  const [wallets, setWallets] = createSignal<readonly Kept[]>([]);
  let ports: Ports | undefined;
  let wallet: SolanaSquaredWallet | undefined, ledger: Ledger | undefined, touched = Date.now(), reading: Promise<void> | undefined, seen = "";
  /** The batch at which this page load first read the account. */
  const [since, setSince] = createSignal<number>();
  for (const e of ["pointerdown", "keydown"]) addEventListener(e, () => { touched = Date.now(); }, { passive: true });

  function mine(): Ledger {
    if (!ledger) throw new Error(elsewhere() ? "The wallet is pinned to another network." : "Connect the wallet first.");
    return ledger;
  }

  const install = prepareEmbedded({ wasm: walletBytes, style: walletStyle, network: chain.network,
    worker: () => heard(new Worker(new URL("./cipherclerk.worker.ts", import.meta.url), { type: "module" })) });
  function installed(): SolanaSquaredWallet {
    if (!wallet) {
      ({ wallet, keeper, credentials: credentialProver } = install());
      wallet.features["standard:events"].on("change", ({ accounts }) => { if (!accounts?.length) left(); });
    }
    return wallet;
  }
  const [registering, setRegistering] = createSignal<string>();
  let generation = 0, linksGeneration = 0, retry: ReturnType<typeof setTimeout> | undefined, waitTimer: ReturnType<typeof setTimeout> | undefined;
  function left() {
    ++generation; ++linksGeneration;
    clearTimeout(retry); clearTimeout(looks); clearTimeout(waitTimer);
    retry = looks = waitTimer = undefined;
    names?.close(); names = undefined;
    reading = ledger = listsOf = ports = undefined;
    seen = ""; paying = false; payable.clear();
    batch(() => {
      selectInvoiceNote(undefined); setRegistering(undefined); setMe(undefined); setView(undefined); setSince(undefined); setShowing(false); setTrouble(undefined);
      setElsewhere(undefined); setHanded(undefined); setWaits(false); setPasskeyed(false); setOpening(false); setWallets([]);
    });
  }
  // follow() clears the network before the next pin, even for another URL of the same vault.
  // main resumes silently once that pin is available. Keep the wallet and its saved keys.
  createComputed(on(chain.network, network => {
    if (!network) { left(); setOpening(true); }
  }, { defer: true }));

  /** Use the wallet that there is: the extension, which asks the user, or this browser's. Whether there was one. */
  async function connect(silent = false): Promise<boolean> {
    const network = chain.network();
    if (!network) throw new Error("There is no network to connect to yet.");
    const current = generation, w = installed(), account = (await w.features["standard:connect"].connect({ silent })).accounts[0];
    if (current !== generation) return false;
    const passkey = await keeper?.ofPasskey();
    if (current !== generation) return false;
    setWaits(passkey?.open === false); setPasskeyed(passkey?.makes === true);
    if (!account) return false;
    setTrouble(undefined);
    const pinned = w.features["solanasquared:verifyZodaLight"].network(), of = { address: account.address, publicKey: hex(new Uint8Array(account.publicKey)) };
    const other = pinned?.vault === network.vault ? undefined : pinned?.name ?? "no network";
    // The wallet in this page has a key for them. An extension keeps its own list of what it did, and this page's are apart from it, under a key of this browser.
    const local = keeper, key = local ? undefined : await browserKey(), core = other ? undefined : await checker();
    if (current !== generation) return false;
    const still = () => current === generation && me()?.address === of.address;
    const lists = listsOf = (vault: string) => local ? local.pageLists(placeOf(vault, of.address), still) : listsAt(placeOf(vault, of.address) + "beside/", key!, still);
    names?.close();
    names = core ? new NamingClient(network, { keeper: local, still, address: of.address,
      prefix: placeOf(network.vault, of.address) + (local ? "" : "beside/") }) : undefined;
    const who = core ? party(w, core, network, of, showing, local, setHanded, lists(network.vault), still) : undefined;
    const connected = ledger = who && names ? new Ledger(who, names, {
      onPublicOrder(order) {
        if (still() && ledger === connected) setView(v => v && { ...v, activity: withOrder(v.activity, order) });
      },
    }) : undefined;
    const trees = w.features["solanasquared:oneTime"];
    const devices = ports = who ? new Ports({ core: who.core, lists: who.lists, network: who.network, pins: who.pins, approve: who.approve,
      portDevice: async () => hex(await trees.device(account)), portDevices: () => trees.devices(account) }) : undefined;
    void devices?.kept().then(l => { if (still() && devices === ports) setWallets(l); }, () => {});
    batch(() => { setElsewhere(other); setMe(of); });
    // Whoever is here on a network with private notes may soon wait for a proof about one.
    if (keeper && network.notes) ahead(keeper.warmSpend);
    // Reading them seals what an older page left in the clear, on every network of this site.
    const clear: readonly PageRecord[] = ["activity", "link", "names", "way-out"];
    if (local) for (const k of Object.keys(localStorage)) {
      if (!still()) return false;
      const m = LISTS.exec(k);
      if (m?.[2] !== of.address) continue;
      const name = clear.find(r => k === m[0] + r);
      if (name) await local.pageLists(m[0], still).get(name);
    }
    // Every lookup opens the current sealed book. Migrate old storage even if nobody searches.
    if (!still()) return false;
    await names?.migrate().catch(e => { if (still()) setTrouble(said(e)); });
    await refresh();
    return still();
  }
  /** On a visit: whoever has been here is let in without a question. */
  async function resume(): Promise<void> {
    // The Solana wallet signs again for a new network. Going on with the old keys would open an account here that it finds in no other browser.
    // On another network of this site the same key is good as it is.
    const current = generation, made = signedFor();
    if (made && made.at === chain.url() && made.vault !== chain.network()?.vault) { setOpening(false); return; }
    // Lists without their wallet are of somebody who signed out, or whose key the browser dropped: nobody here can go on with them, and the next one is not to read them.
    try {
      if (me() || await connect(true) || current !== generation) return;
      if (keeper && !await keeper.exists() && current === generation && !me()) forget();
    } catch (e) {
      if (current !== generation) return;
      const kept = await keeper?.exists().catch(() => true);
      if (current === generation) setTrouble(kept ? KEPT + said(e) : said(e));
    } finally { if (current === generation) setOpening(false); }
  }
  /** Open a wallet in this page: a new one, that of a recovery code, the one that goes with the connected Solana wallet, or that of a passkey: the one that opened
   *  this browser's wallet last and otherwise a new one, or one that the user has. */
  async function start(from: "new" | "solana" | "passkey" | "my passkey" | { code: string }): Promise<void> {
    const current = generation, network = chain.network();
    if (!network) throw new Error("There is no network to connect to yet.");
    let hasCode = typeof from === "object";
    const check = () => { if (current !== generation) throw new Error("Wallet or network changed. Open the wallet again."); };
    installed();
    if (!keeper) { if (!await connect()) throw new Error("The wallet gave no account."); return; }
    // A key that is here is never replaced by a new one: whatever kept it from opening, it may hold something, and is tried again.
    // One that waits for its passkey is made again by that passkey.
    if (typeof from === "string" && !waits() && await keeper.exists() && (from === "new" || trouble())) {
      check();
      try { if (await connect()) return; } catch (e) { throw new Error(KEPT + said(e)); }
    }
    check();
    if (from === "solana") {
      const signature = await solana.openingSignature(network.vault);
      check(); await keeper.fromSolana(signature);
    } else if (from === "passkey") {
      const mode = await keeper.ofPasskey() ? "here" : "new";
      check(); hasCode = await keeper.passkey(mode);
    } else if (from === "my passkey") await keeper.passkey("mine");
    else if (from === "new") await keeper.keep();
    else await keeper.restore(from.code);
    check();
    // A browser that is short of room, or Safari after a week without a visit, drops what a site stored, and the key with it. Some browsers grant this unasked.
    void navigator.storage?.persist?.().catch(() => false);
    if (from === "solana") localStorage.setItem(SIGNED_FOR, JSON.stringify({ at: chain.url(), vault: network.vault })); else localStorage.removeItem(SIGNED_FOR);
    await connect();
    check();
    const mine = me()?.address;
    if (hasCode && mine) { localStorage.setItem(SAVED, mine); setSaved(mine); }
  }

  /** Read once more what is there now. A reading that is under way may have begun before what was just done was noted, and would leave it "under way" until the next batch. */
  async function again(): Promise<void> { const l = ledger; await reading; if (l && l === ledger) await refresh(); }
  function refresh(): Promise<void> {
    if (reading) return reading;
    const l = ledger, w = wallet, current = generation;
    if (!l || !w) return Promise.resolve();
    const active = () => current === generation && l === ledger;
    clearTimeout(retry); retry = undefined;
    clearTimeout(waitTimer); waitTimer = undefined;
    const pending: Promise<void> = (async () => {
      try {
        const locked = (await keeper?.ofPasskey())?.open === false;
        if (!active()) return;
        setWaits(locked);
        if (locked) return;
        // A locked wallet would ask for its passphrase; one that is asked for ever would never lock.
        if (showing() && !keeper && !(await w.features["standard:connect"].connect({ silent: true })).accounts.length) return;
        if (!active()) return;
        const linksBefore = linksGeneration, activityBefore = view()?.activity;
        const now = await l.overview({ checkLinks: wantedLinks() });
        if (!active()) return;
        // Keep the last good reading only within this session.
        const had = view(), kept = <K extends "account" | "solana">(k: K) => bad(now[k]) !== undefined && had && bad(had[k]) === undefined ? had[k] : now[k];
        let links = now.links;
        if (had && linksGeneration !== linksBefore) {
          const taken = new Set(had.links.filter(x => x.taken).map(x => x.id));
          links = now.links.map(x => taken.has(x.id) ? { ...x, taken: true } : x);
        }
        const there = good(now.account);
        if (there && since() === undefined) setSince(Number(there.seq));
        // More than one order can finish during a slow read. withOrder
        // replaces only the entry that changed. Replay those writes oldest
        // first so an earlier pending snapshot cannot undo either answer.
        const changed = had && activityBefore !== had.activity
          ? had.activity.filter(e => e.publicOrder && !activityBefore?.includes(e)) : [];
        const activity = changed.reduceRight(withOrder, now.activity);
        setView({ ...now, account: kept("account"), solana: kept("solana"), links, activity }); setTrouble(had && bad(now.account));
        if (linksGeneration !== linksBefore) void refreshLinks();
        if (bad(now.solana)) retry = setTimeout(() => { if (active()) void refresh(); }, 5_000);
        const nextWait = now.waiting.reduce<number | undefined>((soon, w) =>
          w.waitUntilMs !== undefined ? (soon === undefined ? w.waitUntilMs : Math.min(soon, w.waitUntilMs)) : soon, undefined);
        if (nextWait !== undefined) {
          waitTimer = setTimeout(() => { if (active()) void refresh(); }, Math.max(250, nextWait - Date.now() + 100));
        }
        void collect(); void settled(now.waiting.some(w => w.cleared));
      } catch (e) { if (active()) setTrouble(said(e)); }
    })().finally(() => { if (reading === pending) reading = undefined; });
    return reading = pending;
  }

  /** Check open payment links against the ledger without waiting for Solana's RPC or an in-flight overview. */
  async function refreshLinks(): Promise<void> {
    const l = ledger, current = generation;
    if (!l) return;
    const active = () => current === generation && l === ledger;
    const mode = wantedLinks();
    if (mode === 0 || (Array.isArray(mode) && mode.length === 0)) return;
    const seq = ++linksGeneration;
    try {
      const links = await l.checkLinks(mode);
      if (!active() || seq !== linksGeneration) return;
      const had = view();
      if (!had) { await refresh(); return; }
      setView({ ...had, links });
    } catch (e) { if (active()) setTrouble(said(e)); }
  }

  /** Have Solana pay what is due, where nobody else has. A network's faucet pays out what settles (`Faucet::pays_out`); when that has not for a while, the wallet
   *  of this page does, unasked, for the user said yes when they sent it, and it costs this wallet the fee alone. What a private note pays it never
   *  asks for: whoever asks is seen on Solana beside it. */
  async function collect(): Promise<void> {
    const due = view()?.exits.find(x => x.settled && !x.claimed && !x.ofNote), there = view()?.solana;
    if (paying || !due || !keeper || !ledger || !there || "error" in there) return;
    if (payable.get(due.id) === undefined) payable.set(due.id, Date.now());
    if (Date.now() - payable.get(due.id)! < 12_000 || BigInt(there.balance) < 10_000n) { clearTimeout(looks); looks = setTimeout(() => void refresh(), 3_000); return; }
    paying = true;
    const l = ledger;
    try { await l.claim(due.id); if (ledger === l) await again(); }
    catch { /* It has a button too, which says why not. */ }
    finally { if (ledger === l) paying = false; }
  }

  /** Collect the embedded wallet's owner orders on return and on new batches.
   * A proof can only pay the approved recipients. Delegated orders still have a manual retry. */
  async function settled(some: boolean): Promise<void> {
    if (!some || !keeper || !ledger) return;
    const l = ledger;
    if (await l.collectOrders().catch(() => 0) && ledger === l) await again();
  }

  /** Read again what changed: called whenever the node's state or the vault moved. */
  function moved(): void {
    const state = chain.state();
    const now = state?.batches + "/" + chain.status()?.vault?.seq + "/" +
      (state?.window.filter(o => o.shut).map(o => o.intent).join(",") ?? "");
    if (!ledger || now === seen || document.visibilityState !== "visible") return;
    // A V3 settlement can outlast the idle window. Keep following the
    // visible wallet until its deposit or payout has been observed.
    if (Date.now() - touched > 5 * 60_000) {
      const v = view();
      if (chain.network()?.l1Proofs?.room !== "custody" || !(registering() || v?.exits.some(e => !e.claimed) ||
          v?.activity.some(a => a.status === "working" || (a.signature && !a.seq && (a.inboxSeq || a.moved))))) return;
    }
    seen = now;
    void again();
  }

  const asset = () => chain.state()?.of?.asset ?? null;
  /** The journal entry is available before the next balance refresh. */
  async function actEntry(run: (l: Ledger) => Promise<Entry>, waitForView = false): Promise<Entry> {
    // The list says what is under way as soon as it is.
    const l = mine(), early = setTimeout(() => { if (l === ledger) void refresh(); }, 150);
    try { return await run(l); }
    finally {
      clearTimeout(early);
      if (l === ledger) {
        const next = again();
        if (waitForView) await next;
      }
    }
  }
  async function act(run: (l: Ledger) => Promise<Entry>): Promise<string> {
    const of = asset();
    return plainly((await actEntry(run, true)).detail, of);
  }

  /** A visit to Payments while Accounts is waiting must not start a second faucet request. */
  async function openAccount(): Promise<void> {
    if (registering()) return;
    if (view()?.account !== null) { if (good(view()?.account)) chain.arrived(); return; }
    const l = mine();
    setRegistering("Opening your account…");
    try {
      await actEntry(x => x.openAndFund(() => {
        if (l !== ledger) throw new Error("Wallet or network changed.");
        chain.arrived();
        setRegistering("Getting test SOL…");
      }), true);
    } finally { if (l === ledger) setRegistering(undefined); }
  }

  /** Whether an action can go through Solana's queue here. */
  const forces = () => mine().forces();

  /** Where a Solana account is. It takes no wallet. */
  async function crossing(address: string): Promise<Crossing> {
    const network = chain.network();
    if (!network) throw new Error("There is no network yet.");
    return reader(await checker(), network).crossing(address);
  }

  /** What is in the account that a link opens: `null` where no batch has made it. It takes no wallet. */
  async function payment(seed: string) {
    const network = chain.network();
    if (!network) throw new Error("There is no network yet.");
    return reader(await checker(), network).paymentAccount(seed);
  }

  /** What anybody's account holds. It takes no wallet. */
  async function holds(address: string): Promise<string | null> {
    const network = chain.network();
    if (!network) throw new Error("There is no network yet.");
    return reader(await checker(), network).holds(address);
  }

  /** Pay SOL on Solana into an account here, by the connected Solana wallet. It takes no account. */
  async function payIn(address: string, lamports: bigint): Promise<string> {
    const network = chain.network(), by = solana.outside();
    if (!network || !by) throw new Error("Connect a Solana wallet first.");
    return reader(await checker(), network).payIn(address, lamports, by);
  }

  /** The wallet's ledger where one is open, and otherwise anybody's. */
  async function any(): Promise<Ledger> {
    const network = chain.network();
    if (!network) throw new Error("There is no network yet.");
    return ledger ?? reader(await checker(), network);
  }

  /** Never start an unpinned guest lookup while a wallet is opening. */
  function directory(): NamingClient {
    const network = chain.network();
    if (!network || (opening() && !me())) throw new Error("Wait for the network and wallet to open.");
    if (waits() || elsewhere()) throw new Error("Open the wallet on this network to check saved contacts.");
    return names ??= new NamingClient(network);
  }

  /** The studio's pieces, with what this wallet has of its own. */
  const pieces = async (studio: Pieces): Promise<Held[]> => (await any()).pieces(studio, ledger !== undefined);
  const mint = (studio: Pieces, secret: Secret, shown: boolean, told: (p: Proved<{ process: string; proofBytes: number }>) => void) => act(l => l.mint(studio, secret, shown, undefined, told));
  const handOn = (studio: Pieces, p: Held, to: string, whom: string) => act(l => l.handOn(studio, p, to, whom));

  // --- Credentials ---

  const feature = () => { const w = wallet, account = w?.accounts[0]; if (!w || !account || !ledger) throw new Error("Open a wallet first."); return { account, f: w.features["solanasquared:credentials"] }; };
  const localKeeper = (): Keeper => {
    if (!keeper) throw new Error("Open the embedded wallet to use its custody worker.");
    return keeper;
  };
  const credentials = {
    presentScoped: (...args: Parameters<Keeper["presentScoped"]>) => { installed(); return credentialProver!.presentScoped(...args); },
    presentTrade: (...args: Parameters<Keeper["presentTrade"]>) => { installed(); return credentialProver!.presentTrade(...args); },
    dcapiBegin: (...args: Parameters<Keeper["dcapiBegin"]>) => { installed(); return credentialProver!.dcapiBegin(...args); },
    dcapiPresent: (...args: Parameters<Keeper["dcapiPresent"]>) => { installed(); return credentialProver!.dcapiPresent(...args); },
    dcapiCancel: (...args: Parameters<Keeper["dcapiCancel"]>) => { installed(); return credentialProver!.dcapiCancel(...args); },
    dcapiInspect: (...args: Parameters<Keeper["dcapiInspect"]>) => { installed(); return credentialProver!.dcapiInspect(...args); },
    enrollAuthority: () => localKeeper().enrollAuthority(),
    approveTurn: (...args: Parameters<Keeper["approveTurn"]>) => localKeeper().approveTurn(...args),
    delegate: (...args: Parameters<Keeper["delegate"]>) => localKeeper().delegate(...args),
    /** Those that the wallet has, without what is in them. */
    list: async (): Promise<readonly CredentialSummary[]> => { const { account, f } = feature(); return f.list(account); },
    /** What is in them, where this page is the wallet. The extension shows it in its own window alone. */
    whole: async (): Promise<Credential[] | undefined> => { feature(); return keeper?.credentials(); },
    enroll: async (attrs: readonly string[]): Promise<Standing> => { const { account, f } = feature(); return f.enroll({ account, attrs }); },
    preview: async (request: { policy: Policy; act: Act }): Promise<Review | undefined> => { feature(); return keeper?.preview(request); },
    handed,
    doors: () => new Doors(chain.node(), { present: async ({ policy, act, boundAccount }): Promise<Presented> => {
      const current = generation, { account, f } = feature(), { admission, ...rest } = await f.present({ account, policy, act, ...(boundAccount ? { boundAccount } : {}) }), made = { ...rest, admission: hex(admission) };
      if (current !== generation) throw new Error("Wallet changed. Check the credential again.");
      setHanded(made.admission);
      return made;
    } }),
    /** An address of the ledger that nobody has used: that of a payment link made now. */
    elsewhere: async () => (await checker()).call<{ address: string }>({ link: { vault: hex(crypto.getRandomValues(new Uint8Array(32))), seed: hex(crypto.getRandomValues(new Uint8Array(32))) } }).address,
  };

  return {
    pieces, mint, handOn,
    find: (text: string) => directory().person(text),
    /** Somebody writes a name. Nothing of it goes anywhere. */
    writesName: () => { try { directory().prepare(); } catch { /* no wallet or network yet: the look-up says so */ } },
    resolve: (text: LookupTarget) => directory().resolve(text),
    checkReceipt: (header: string, receipt: Uint8Array) => directory().check(header, receipt),
    nameExchange: (input: Parameters<NamingClient["exchange"]>[0]) => directory().exchange(input),
    people: async () => directory().contacts({ kind: "contacts" }),
    save: (label: string, { name, owner, changes }: Person) => directory().contacts({ kind: "save", label, reviewed: { name, owner, changes } }),
    forget: (owner: string) => directory().contacts({ kind: "remove", owner }),
    passkeys, waits,
    /** Whether a passkey makes the wallet's keys, so that there is no recovery code. */
    ofPasskey: async () => (await keeper?.ofPasskey())?.makes === true,
    registering, openAccount, credentials, asset, crossing, forces, payment, payIn, me, view, trouble, elsewhere, showing, opening, connect, resume, start, solana,
    refresh: (force?: boolean) => force === true ? again() : refresh(),
    refreshLinks,
    watchLinks(read: () => LinkCheck): () => void {
      linkWatchers.add(read);
      return () => { linkWatchers.delete(read); };
    },
    moved, act, actEntry, ledger: mine, invoiceNote, selectInvoiceNote,
    /** The same where a wallet is open, and otherwise a reader that signs nothing. */
    anyLedger: any,
    /** The wallets of three devices that this browser keeps, and the way to work them. What is kept is read again after each act. */
    wallets,
    devices: (): Ports => { if (!ports) throw new Error(elsewhere() ? "The wallet is pinned to another network." : "Connect the wallet first."); return ports; },
    keptWallets: async (): Promise<void> => { const p = ports; if (p) { const l = await p.kept(); if (p === ports) setWallets(l); } },
    /** Whether an exit that Solana can pay has waited longer than the network takes to pay it out. */
    overdue: (id: string) => { view(); return Date.now() - (payable.get(id) ?? Infinity) > 10_000; },
    /** Whether the account's address may be given out, and about how many seconds are left if not. */
    addressReady: (): { done: boolean; progress?: string } => !ADDRESS_AFTER_SETTLEMENT ? { done: true } : addressGate(localStorage, chain.network(), me()?.address, since(), chain.settles),
    /** The address of the wallet's account here, in hex. */
    accountKey: () => mine().here(),
    /** Whether this browser has the only key of the wallet, and its holder has not said that they have its recovery code. */
    unsaved: () => { const m = me(); return m !== undefined && keeper !== undefined && !passkeyed() && signedFor() === undefined && saved() !== m.address; },
    codeSaved: () => { const m = me()?.address; if (m) { localStorage.setItem(SAVED, m); setSaved(m); } },
    /** Whether a Solana wallet makes this browser's key again. */
    ofSolana: () => { me(); return signedFor() !== undefined; },
    /** Whether the wallet is the extension, which has a window of its own. */
    hasExtension: () => extension() !== undefined && !keeper,
    holds,
    backup: () => { if (!keeper) throw new Error("The extension keeps the recovery code."); return keeper.backup(); },
    async show() {
      const l = mine(), state = chain.state();
      if (!state?.of) throw new Error("There is no shielded account here.");
      // Ask for permission and the verified bucket sync together. Do not send the full
      // history through an extra trial scan before the wallet resumes its checkpoint.
      const notes = await wallet!.features["solanasquared:shielded"].syncedNotes(state.of);
      if (l !== ledger) return;
      const current = view(), checked = good(current?.batch);
      if (current && checked && checked.postState === state.commitment && BigInt(checked.seq) + 1n === BigInt(state.batches) && !reading) {
        batch(() => { setView({ ...current, notes: [...notes] }); setShowing(true); });
      } else {
        setShowing(true);
        await again();
      }
    },
    /** Links that nobody has taken, on the other networks of this site: signing out takes the only way to get them back. The node there says what is in each. */
    async openElsewhere(): Promise<{ name: string; count: number; lamports: bigint }[]> {
      const lists = listsOf, here = chain.network()?.vault;
      return !lists ? [] : (await Promise.all(chain.networks().filter(n => n.vault !== here).map(async n => {
        const links = ((await lists(n.vault).get("activity") ?? []) as Entry[]).flatMap(e => e.link && !e.link.taken ? [e.link] : []);
        if (!links.length) return [];
        const core = await checker(), node = new Node(n.url), payment = async (seed: string) => (await node.account(core.call<{ address: string }>({ link: { vault: n.vault, seed } }).address))?.lamports ?? null;
        // Nobody waits here for a node that is down.
        const soon = (seed: string) => Promise.race([payment(seed), new Promise<never>((_, no) => setTimeout(() => no(new Error("The node does not answer.")), 8_000))]);
        const open = (await Promise.all(links.map(l => stillIn(l, soon)))).filter(x => x);
        return open.length ? [{ name: n.name, count: open.length, lamports: open.reduce<bigint>((s, x) => s + x!, 0n) }] : [];
      }))).flat();
    },
    /** Take the wallet out of this browser, with all that this page wrote for it. How often each one-time key has signed stays, for the wallet may come back. */
    async disconnect() {
      const mine = me()?.address;
      if (keeper) { await keeper.remove(); localStorage.removeItem(SIGNED_FOR); localStorage.removeItem(SAVED); setSaved(null); } else await wallet?.features["standard:disconnect"].disconnect();
      setWaits(false); left(); solana.leave();
      if (mine) await forgetAll(mine);
    },
    async tabRequest() {
      mine();
      const nonce = crypto.getRandomValues(new BigUint64Array(1))[0]!;
      const { ownerRoot } = await wallet!.features["solanasquared:receive"].address(nonce);
      return `DRGPAYW/v1/request/${hex(ownerRoot)}/${nonce}`;
    },
    tabs: () => mine().tabs(),
    /** An address for one payment to this wallet. */
    address: () => { mine(); return wallet!.features["solanasquared:receive"].address(crypto.getRandomValues(new BigUint64Array(1))[0]!).then(a => hex(a.address)); },
    /** Authorize frozen-vault withdrawal (accounts, un-opened payment links, private notes) inside wallet.wasm + escape.wasm. */
    frozenExit: (req: Record<string, unknown>) => mine().wallet.approve({ frozenExit: req }),
    /** Sign a Solana L1 transaction using the embedded wallet's own Solana key (for fee-paying without an outside wallet). */
    signL1Transaction: async (wireHex: string, chainId: "solana:devnet" | "solana:localnet"): Promise<string> => {
      mine();
      const account = wallet!.accounts[0];
      if (!account) throw new Error("The wallet is locked.");
      const [done] = await wallet!.features["solana:signTransaction"].signTransaction({ account, transaction: unhex(wireHex), chain: chainId });
      return hex(done!.signedTransaction);
    },
    /** Compute the private-note nullifier scope for `notesAccountHex` on the pinned network via lazy `escape.wasm`. */
    noteScope: async (notesAccountHex: string): Promise<string> => {
      const n = chain.network();
      if (!n) throw new Error("No pinned network.");
      const { escapeCall } = await import("./escape");
      const info = await escapeCall<{ scopeHex: string | null }>({ info: { instanceHex: n.instance, notesAccountHex } });
      if (!info.scopeHex) throw new Error("Could not derive note scope.");
      return info.scopeHex;
    },
    /** Scan raw note records inside wallet.wasm (zero keys exported). */
    scanNotes: (records: readonly Record<string, unknown>[], scope: string) => {
      mine();
      return wallet!.features["solanasquared:shielded"].scan(records, scope);
    },
  };
}
export type Session = ReturnType<typeof createSession>;
