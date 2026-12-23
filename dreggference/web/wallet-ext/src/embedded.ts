// SPDX-License-Identifier: AGPL-3.0-or-later
// The wallet inside a page of ours, with nothing to install. It is the extension's wallet with its questions in a dialog of the page
// and its sealed vault in the page's `localStorage`. The page's own code shares its memory and could read the open keys, so it is for
// test networks and for pages whose every script is ours. When the extension is there it is used instead.
import { getWallets } from "@wallet-standard/core";
import { Core } from "./core.ts";
import type { Attempt, Kind } from "./gate.ts";
import { type Prove, fetched, prover } from "./prover.ts";
import { type SolanaSquaredWallet, WALLET_NAME, createWallet, register } from "./provider.ts";
import { draw, setup } from "./ui.ts";
import { LOCK_MINUTES, type Network, type PageRequest, Wallet } from "./wallet.ts";
import { encode } from "./wire.ts";

const PREFIX = "solana2-cipherclerk/2/";

/** `wasm` is the bytes of `wallet.wasm`, or where they are; `prover` is where `prover.wasm` is, or a prover, as of `inWorker`; `style` the text of `style.css`. */
export function installEmbedded(options: { wasm: BufferSource | string | URL; prover: string | URL | Prove; style: string; network?: Network }): SolanaSquaredWallet {
  const extension = getWallets().get().find(w => w.name === WALLET_NAME);
  if (extension) return extension as SolanaSquaredWallet;

  // Made here, so that a page whose policy allows no inline style can have the wallet.
  const style = new CSSStyleSheet();
  style.replaceSync(options.style);
  let last: Promise<unknown> = Promise.resolve();
  /** One dialog at a time, which only the user closes; after a yes it stays until `work` ends. */
  function dialog<T>(fill: (root: HTMLElement, done: (v: T | undefined) => void) => void, work?: Promise<unknown>): Promise<T | undefined> {
    const next = last.then(() => new Promise<T | undefined>(resolve => {
      const host = document.createElement("div"), shadow = host.attachShadow({ mode: "closed" });
      const box = document.createElement("dialog"), root = document.createElement("main");
      box.append(root); shadow.append(box);
      shadow.adoptedStyleSheets = [style];
      const done = (v: T | undefined) => {
        const close = () => host.remove();
        if (work && v !== undefined) work.then(close, close); else close();
        resolve(v);
      };
      box.addEventListener("cancel", e => { e.preventDefault(); done(undefined); });
      document.documentElement.append(host);
      box.showModal();
      fill(root, done);
    }));
    last = next.catch(() => {});
    return next;
  }

  let timer: ReturnType<typeof setTimeout> | undefined;
  const started = (async () => {
    const at = options.wasm, prove = options.prover;
    const core = await Core.load(typeof at === "string" || at instanceof URL ? await fetched(at) : at);
    const wallet: Wallet = new Wallet(core, {
      get: async key => JSON.parse(localStorage.getItem(PREFIX + key) ?? "null") ?? undefined,
      set: async (key, value) => localStorage.setItem(PREFIX + key, JSON.stringify(value)),
    }, <T>(kind: Kind, details: unknown, attempt?: Attempt, work?: Promise<unknown>) => dialog<T>((root, done) => draw(root, kind, details, {
      attempt: async x => attempt?.(x), decide: async answer => done(answer === null ? undefined : answer as T) }), work),
    typeof prove === "function" ? prove : prover(() => fetched(prove)), () => { clearTimeout(timer); timer = setTimeout(() => wallet.lock(), LOCK_MINUTES * 60_000); });
    return wallet;
  })();

  return register(createWallet({
    request: async (r: PageRequest) => {
      const wallet = await started;
      if (!await wallet.exists()) {
        if (r.method === "connect" && r.silent) return { accounts: [] };
        await dialog<true>((root, done) => setup(root, async v => {
          await wallet.create(v.backup, v.passphrase, v.passkey && { id: Uint8Array.from(v.passkey.id), salt: Uint8Array.from(v.passkey.salt), prf: Uint8Array.from(v.passkey.prf) });
          done(true);
        }));
      }
      // The page's own network is still the user's to accept.
      if (options.network && !await wallet.network()) await wallet.setNetwork(options.network);
      return wallet.serve(location.origin, encode(r) as PageRequest);
    },
  }));
}
