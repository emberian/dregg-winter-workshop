// SPDX-License-Identifier: AGPL-3.0-or-later
// The wallet inside a page of ours, with nothing to install. It is the extension's wallet with its sealed seed in the page's `localStorage`.
//
// The page's own code shares its memory and could read the open keys, so it is for test networks and for pages whose every script is ours. For the
// same reason it asks the user nothing that the page has just asked: what they pressed there is their answer. It still reads each request and signs
// none that it cannot open. When the extension is there it is used instead, and that one asks.
import { getWallets } from "@wallet-standard/core";
import { Core } from "./core.ts";
import type { Act, Credential, Policy } from "./credentials.ts";
import type { Attempt, Kind } from "./gate.ts";
import { type Prove, fetched, prover } from "./prover.ts";
import { findPasskey, makePasskey } from "./passkey.ts";
import { type SolanaSquaredWallet, WALLET_NAME, createWallet, register } from "./provider.ts";
import type { Review } from "./core.ts";
import { draw, prfOf } from "./ui.ts";
import { seedOf } from "./vault.ts";
import { LOCK_MINUTES, type Network, type PageRequest, Wallet } from "./wallet.ts";
import { encode } from "./wire.ts";

const PREFIX = "solana2-cipherclerk/2/";

/** What a page does with the wallet it holds. */
export type Keeper = {
  exists(): Promise<boolean>;
  /** Keep the wallet of this seed, or of a new one. */
  keep(seed?: Uint8Array): Promise<void>;
  restore(code: string): Promise<void>;
  /** Open the wallet of a passkey: of the one that this browser's wallet is of, of one made now, or of one of this site's that the user picks. The last two take the
   *  place of the wallet that is here. This browser keeps no key of it. */
  passkey(which: "here" | "new" | "mine"): Promise<void>;
  /** Whether a passkey opens the wallet that is here, and whether it is open now. */
  ofPasskey(): Promise<"open" | "locked" | undefined>;
  /** The recovery code. */
  backup(): Promise<string>;
  /** The credentials it keeps, whole: they are for this page to show their holder, and for nobody else. */
  credentials(): Promise<Credential[]>;
  /** What the newest of them would show a venue. Nothing is proved. */
  preview(request: { policy: Policy; act: Act }): Promise<Review>;
  /** The key of what the page notes of the wallet, while it is open. */
  storeKey(): Promise<CryptoKey>;
  /** Take the wallet and all it stored out of this browser. What the page noted is the page's to remove. */
  remove(): Promise<void>;
};

export const extension = (): SolanaSquaredWallet | undefined => getWallets().get().find(w => w.name === WALLET_NAME) as SolanaSquaredWallet | undefined;

/** `wasm` is the bytes of `wallet.wasm`, or where they are; `prover` is where `prover.wasm` is, or a prover, as of `inWorker`; `names` and `pieces`, beside the first, are where `names.wasm` and `art.wasm` are, for a page whose users take names or move pieces; `style` the text of `style.css`. */
export function installEmbedded(options: { wasm: BufferSource | string | URL | (() => Promise<BufferSource>); prover: string | URL | Prove; names?: string | URL; pieces?: string | URL; style: string; network?: () => Network | undefined }): { wallet: SolanaSquaredWallet; keeper?: Keeper } {
  const other = extension();
  if (other) return { wallet: other };

  // Made here, so that a page whose policy allows no inline style can have the wallet.
  const style = new CSSStyleSheet();
  style.replaceSync(options.style);
  let last: Promise<unknown> = Promise.resolve();
  /** One dialog at a time, which only the user closes. */
  function dialog<T>(fill: (root: HTMLElement, done: (v: T | undefined) => void) => void): Promise<T | undefined> {
    const next = last.then(() => new Promise<T | undefined>(resolve => {
      const host = document.createElement("div"), shadow = host.attachShadow({ mode: "closed" });
      const box = document.createElement("dialog"), root = document.createElement("main");
      box.append(root); shadow.append(box);
      shadow.adoptedStyleSheets = [style];
      const done = (v: T | undefined) => { host.remove(); resolve(v); };
      box.addEventListener("cancel", e => { e.preventDefault(); done(undefined); });
      document.documentElement.append(host);
      box.showModal();
      fill(root, done);
    }));
    last = next.catch(() => {});
    return next;
  }
  /** What the page asked already is answered by it. The rest is asked. */
  async function ask<T>(kind: Kind, details: unknown, attempt?: Attempt): Promise<T | undefined> {
    if (kind === "permission" || kind === "network") return true as T;
    if (kind === "intent") { const { review } = details as { review: Review }; return (review.refused === null ? review.shown : undefined) as T | undefined; }
    return dialog<T>((root, done) => draw(root, kind, details, { attempt: async x => attempt?.(x), decide: async answer => done(answer === null ? undefined : answer as T) }));
  }

  const needed = (at: string | URL | undefined) => async () => { if (!at) throw new Error("This page has no prover of that."); return fetched(at); };
  let timer: ReturnType<typeof setTimeout> | undefined;
  let made: Promise<Wallet> | undefined;
  /** The wallet, once its module is here. A module that did not come is asked for again by whoever needs it next. */
  const started = () => made ??= (async () => {
    const at = options.wasm, prove = options.prover;
    const core = await Core.load(typeof at === "function" ? await at() : typeof at === "string" || at instanceof URL ? await fetched(at) : at);
    const wallet: Wallet = new Wallet(core, {
      get: async key => JSON.parse(localStorage.getItem(PREFIX + key) ?? "null") ?? undefined,
      set: async (key, value) => localStorage.setItem(PREFIX + key, JSON.stringify(value)),
    }, ask, typeof prove === "function" ? prove : prover(() => fetched(prove), needed(options.names), needed(options.pieces)), () => { clearTimeout(timer); timer = setTimeout(() => wallet.lock(), LOCK_MINUTES * 60_000); }, true);
    return wallet;
  })().catch(e => { made = undefined; throw e; });

  const keep = async (seed: Uint8Array) => { try { await (await started()).keep(seed); } finally { seed.fill(0); } };
  const keeper: Keeper = {
    // It takes no module to see whether a wallet is here.
    exists: async () => localStorage.getItem(PREFIX + "vault") !== null,
    keep: seed => keep(seed ?? crypto.getRandomValues(new Uint8Array(32))),
    restore: async code => keep(await seedOf(code)),
    async passkey(which) {
      const wallet = await started(), salt = wallet.prfSalt(location.hostname);
      if (which === "here") return wallet.unlock("", await prfOf((await wallet.passkey()).passkey));
      await wallet.keepPasskey(which === "new" ? await makePasskey(salt, "Solana² account, " + new Date().toLocaleDateString("en-GB", { day: "numeric", month: "short", year: "numeric" })) : await findPasskey(salt), true);
    },
    ofPasskey: async () => { const wallet = await started(); return await wallet.ofPasskey() ? wallet.account ? "open" : "locked" : undefined; },
    backup: async () => (await started()).backup(),
    credentials: async () => (await started()).whole(),
    preview: async request => (await started()).preview(request),
    storeKey: async () => (await started()).storeKey(),
    async remove() {
      (await started()).lock();
      // What the one-time keys have signed stays: the wallet may come back. So does what the pages of networks from before `signed` keep of it, under `oneTime`.
      for (const k of Object.keys(localStorage)) if (k.startsWith(PREFIX) && k !== PREFIX + "signed" && k !== PREFIX + "oneTime") localStorage.removeItem(k);
    },
  };
  return { keeper, wallet: register(createWallet({
    request: async (r: PageRequest) => {
      const wallet = await started();
      if (!await wallet.exists()) {
        if (r.method === "connect") return { accounts: [] };
        throw new Error("There is no wallet in this browser yet.");
      }
      // The page keeps its own pin of a network, and asks the user when another is at the same address.
      const n = options.network?.();
      if (n) await wallet.setNetwork(n);
      // A wallet that this browser keeps opens without a question, so there is nothing to be silent about.
      return wallet.serve(location.origin, encode(r.method === "connect" && await wallet.kept() ? { method: "connect" } : r) as PageRequest);
    },
  })) };
}
