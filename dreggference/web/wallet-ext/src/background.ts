// SPDX-License-Identifier: AGPL-3.0-or-later
// The extension's background: a service worker in Chrome, an event page in Firefox. When the browser stops it, its memory goes and
// the wallet is locked.
import { Core } from "./core.ts";
import { Decisions, type FromWindow, METHODS, Rate, type Sender, type Windows, isOwnPage } from "./gate.ts";
import { Ledger, type LinkCheck } from "./ledger.ts";
import { Desk } from "./module.ts";
import { Names } from "./names.ts";
import { offscreenProver } from "./offscreen-client.ts";
import { fetched, prover } from "./prover.ts";
import { LOCK_MINUTES, type PageRequest, type Store, Wallet } from "./wallet.ts";
import { CHANNEL, type Reply, encode, unhex } from "./wire.ts";

const windows: Windows = {
  extensionId: chrome.runtime.id,
  url: path => chrome.runtime.getURL(path),
  async open(url) {
    const w = await chrome.windows.create({ url, type: "popup", width: 460, height: 680 });
    const tab = w?.tabs?.[0]?.id ?? (w?.id === undefined ? undefined : (await chrome.tabs.query({ windowId: w.id }))[0]?.id);
    if (w?.id === undefined || tab === undefined) throw new Error("The wallet could not open its window.");
    return { window: w.id, tab };
  },
  close: id => { chrome.windows.remove(id).catch(() => {}); },
};
const decisions = new Decisions(windows);
chrome.windows.onRemoved.addListener(id => decisions.closed(id));

// Firefox has no access levels: content scripts could read the store there. It holds ciphertext, permissions,
// the network, and how often each one-time key has signed.
const guarded = chrome.storage.local.setAccessLevel?.({ accessLevel: "TRUSTED_CONTEXTS" });
const store: Store = {
  async get(key) { await guarded; return (await chrome.storage.local.get(key))[key]; },
  async set(key, value) { await guarded; await chrome.storage.local.set({ [key]: value }); },
};
const LOCK = "lock";
const openReader = async () => Desk.load(await fetched(chrome.runtime.getURL("names.wasm")));
const prove = typeof document === "undefined"
  ? offscreenProver()
  : prover(
      () => fetched(chrome.runtime.getURL("prover.wasm")),
      () => fetched(chrome.runtime.getURL("names.wasm")),
      () => fetched(chrome.runtime.getURL("art.wasm")),
      true,
      () => fetched(chrome.runtime.getURL("prover.credentials.wasm")),
    );
const wallet = (async () => new Wallet(await Core.load(await fetched(chrome.runtime.getURL("wallet.wasm"))), store,
  (kind, details, attempt, work) => decisions.ask(kind, details, attempt, work), prove, () => { void chrome.alarms.create(LOCK, { delayInMinutes: LOCK_MINUTES }); }, false, undefined, openReader))();
const ledger = wallet.then(w => new Ledger(w, new Names(openReader)));
async function lock() {
  const closed = (await wallet).lock();
  decisions.dismiss();
  await chrome.alarms.clear(LOCK);
  await closed;
}
chrome.alarms.onAlarm.addListener(a => { if (a.name === LOCK) void lock(); });

const pages = new Rate(30, 60_000);
chrome.tabs.onRemoved.addListener(tab => pages.forget(tab));

/** Tell the pages of `site` that the wallet is gone for them. */
async function told(site: string): Promise<void> {
  for (const tab of await chrome.tabs.query({})) if (tab.id !== undefined) chrome.tabs.sendMessage(tab.id, { channel: CHANNEL, event: "disconnect", site }).catch(() => {});
}

/** What the toolbar's page may do. */
async function own(m: Record<string, unknown>): Promise<unknown> {
  const w = await wallet, l = await ledger, amount = (k: string) => {
    if (typeof m[k] !== "string" || !/^[0-9]{1,19}$/.test(m[k])) throw new Error("Not an amount.");
    return BigInt(m[k]);
  };
  switch (m.do) {
    case "state": return { exists: await w.exists(), account: w.account ?? null, permissions: await w.permissions(), network: await w.network() ?? null, ...await w.passkey(), methods: METHODS };
    case "create": {
      const k = m.passkey as { id: number[]; salt: number[]; prf: number[] } | undefined;
      return w.create(String(m.backup), String(m.passphrase), k && { id: Uint8Array.from(k.id), salt: Uint8Array.from(k.salt), prf: Uint8Array.from(k.prf) });
    }
    case "prfSalt": return w.prfSalt(String(m.rp));
    case "createOfPasskey": return w.keepPasskey({ auth: unhex(String(m.auth)), id: unhex(String(m.id)), salt: unhex(String(m.salt)), prf: unhex(String(m.prf)) });
    case "unlock": return w.unlock(String(m.passphrase ?? ""), m.prf as string | undefined, m.auth as string | undefined);
    case "lock": return lock();
    case "remove": {
      const sites = Object.keys(await w.permissions());
      await lock();
      // How often each one-time key has signed stays: the wallet may come back.
      await chrome.storage.local.remove(Object.keys(await chrome.storage.local.get(null)).filter(k => k !== "signed"));
      for (const site of sites) await told(site);
      return;
    }
    case "network": return w.setNetwork(m.network);
    case "connect": return w.connect(String(m.url));
    case "overview": return l.overview(m.checkLinks === undefined ? undefined : { checkLinks: m.checkLinks as LinkCheck });
    case "quote": return l.quote(m.sell === true, amount("amount"), m.privateFlow !== false);
    case "faucet": return l.faucet();
    case "swap": return l.swap(m.sell === true, amount("amount"), amount("least"), undefined, m.useKeeper === true);
    case "checkOrder": return l.checkOrder(String(m.id));
    case "settleFlow": return l.settleFlow(String(m.id));
    case "waitOnFlow": return l.waitOnFlow(String(m.id));
    case "tradeNowFlow": return l.tradeNowFlow(String(m.id));
    case "decideWaitingFlow": return l.decideWaitingFlow(String(m.id));
    case "renew": return l.renew(String(m.id));
    case "mergeNotes": return l.mergeNotes(String(m.asset));
    case "shield": return l.shield(amount("amount"));
    case "exit": return l.exit(String(m.address), amount("amount"));
    case "open": return l.open();
    case "deposit": return l.deposit(amount("amount"));
    case "withdraw": return l.withdraw(amount("amount"), m.address === undefined ? undefined : String(m.address));
    case "give": return l.give(amount("amount"));
    case "take": return l.take(String(m.seed));
    case "claim": return l.claim(String(m.id));
    case "credentials": return w.credentials();
    case "dropCredential": return w.drop(String(m.slot));
    case "crossing": return l.crossing(String(m.address));
    case "recovery": return w.core.call({ recovery: m.recovery });
    case "forget": {
      await w.forget(String(m.site));
      return told(String(m.site));
    }
    default: throw new Error("Not something the wallet does.");
  }
}

chrome.runtime.onMessage.addListener((m, sender: Sender, send: (r: Reply) => void) => {
  if (m?.channel !== CHANNEL || sender.id !== chrome.runtime.id) return;
  const answer = (work: () => Promise<unknown>) => {
    work().then<Reply, Reply>(ok => ({ ok: encode(ok) ?? null }), e => ({ error: e instanceof Error ? e.message : String(e) })).then(send);
    return true;
  };
  switch (m.to) {
    case "decisions": return answer(async () => {
      const w = m as FromWindow & { claim?: boolean };
      if (w.claim) return decisions.claim(w.request, sender);
      if (w.attempt !== undefined) return decisions.attempt(w, sender);
      if (!decisions.decide(w, sender)) throw new Error("This request is no longer waiting.");
      return;
    });
    case "wallet": return answer(async () => {
      if (!isOwnPage(sender, windows, "popup.html")) throw new Error("Only the wallet's own page asks this.");
      return own(m);
    });
    case "pages": return answer(async () => {
      const { origin, tab, frameId } = sender;
      if (tab?.id === undefined || frameId !== 0 || !origin || !/^https?:/.test(origin)) throw new Error("This page has no origin to connect.");
      if (!pages.take(tab.id, origin, Date.now())) throw new Error("Too many requests. Wait a minute.");
      return (await wallet).serve(origin, m.request as PageRequest);
    });
    default: return;
  }
});
