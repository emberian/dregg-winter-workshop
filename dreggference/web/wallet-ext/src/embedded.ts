// SPDX-License-Identifier: AGPL-3.0-or-later
// The embedded wallet keeps its open keys in a dedicated worker. This page hosts its dialogs and ciphertext store.
import { getWallets } from "@wallet-standard/core";
import { ClerkRpc, type ClerkStop } from "./clerk-rpc.ts";
import type { StartClerk } from "./clerk-host.ts";
import type { Answer, DcApiPresentRequest, PublicSession, Wanted } from "./dcapi-core.ts";
import type { Act, Credential, Policy } from "./credentials.ts";
import type { Attempt, Kind } from "./gate.ts";
import { fetched } from "./prover.ts";
import { type AuthorityRegistration, NoPrf, askPasskey, findPasskey, forgetPasskey, makePasskey, registerAuthority, signAssertion } from "./passkey.ts";
import { type SolanaSquaredWallet, WALLET_NAME, createWallet, register } from "./provider.ts";
import type { Delegation } from "./passkey-proofs.ts";
import type { Review } from "./core.ts";
import { button, draw, el } from "./ui.ts";

import type { PageStore } from "./page-records.ts";
import { type BlindEvaluation, type Network, type PageRequest } from "./wallet.ts";
import { encode } from "./wire.ts";
import { dropOrders, isOrder, keepOrder, readOrder } from "./order-store.ts";

const PREFIX = "solana2-cipherclerk/2/";

/** What a page does with the wallet it holds. */
export type Keeper = {
  exists(): Promise<boolean>;
  enrollAuthority(): Promise<Uint8Array>;
  approveTurn(commitment: Uint8Array, turnDigest: Uint8Array): Promise<Uint8Array>;
  delegate(commitment: Uint8Array, delegation: Delegation): Promise<Uint8Array>;
  /** Transfer a vc_job credential body. The holder returns its encoded HolderMessage followed by a 64-byte ES256 signature. */
  presentTrade(body: Uint8Array<ArrayBuffer>, sign: (challenge: Uint8Array) => Promise<Uint8Array>): Promise<Uint8Array>;
  /** A scoped ML-DSA-65 showing carries a signature field that can identify the same credential across scopes. */
  presentScoped(body: Uint8Array<ArrayBuffer>, sign: (challenge: Uint8Array) => Promise<Uint8Array>): Promise<Uint8Array>;
  /** Start a worker-isolated Digital Credentials session: only the public reader key returns to Window. */
  dcapiBegin(nonce: Uint8Array, origin: string): Promise<{ id: string; session: PublicSession }>;
  /** Decrypt an encrypted Digital Credentials response inside the worker, prove it, and zeroize all raw credential buffers. */
  dcapiPresent(request: DcApiPresentRequest): Promise<Uint8Array>;
  /** Cancel and zeroize an unused worker-isolated Digital Credentials session. */
  dcapiCancel(id: string): Promise<void>;
  /** Decrypt and verify a Digital Credentials response inside the worker without proving, returning only claim names. */
  dcapiInspect(request: { id: string; answer: Answer; wanted: Wanted }): Promise<string[]>;
  /** Keep the wallet of this seed, or of a new one. */
  keep(seed?: Uint8Array): Promise<void>;
  warmSpend(): Promise<void>;
  fromSolana(signature: Uint8Array<ArrayBuffer>): Promise<void>;
  restore(code: string): Promise<void>;
  /** Open the wallet of a passkey: of the one that this browser's wallet is of, of one made now, or of one of this site's that the user picks. The last two take the
   *  place of the wallet that is here. This browser keeps no key of it, unless the new passkey can only sign: then the user is asked whether this browser may store the wallet,
   *  and is shown its recovery code. The answer is whether they said that they have saved one. */
  passkey(which: "here" | "new" | "mine"): Promise<boolean>;
  /** Whether a passkey is asked before the wallet that is here opens, whether it is open now, and whether the passkey makes its keys: if not, there is a recovery code. */
  ofPasskey(): Promise<{ open: boolean; makes: boolean } | undefined>;
  /** The recovery code. */
  backup(): Promise<string>;
  /** The credentials it keeps, whole: they are for this page to show their holder, and for nobody else. */
  credentials(): Promise<Credential[]>;
  /** What the newest of them would show a venue. Nothing is proved. */
  preview(request: { policy: Policy; act: Act }): Promise<Review>;
  /** A request for the wallet's isolated directory. No raw WASM calls or key export. */
  naming(request: unknown): Promise<unknown>;
  directoryQuote(): Promise<import("./name-registration.ts").DirectoryQuote>;
  approveEvaluatedName(request: Record<string, unknown>, exchange: BlindEvaluation): Promise<Record<string, unknown>>;
  closeNaming(scope: string): void;
  /** Encrypted history of this account, held under a worker-owned key. */
  pageLists(prefix: string, still: () => boolean): PageStore;
  /** Take the wallet and all it stored out of this browser. What the page noted is the page's to remove. */
  remove(): Promise<void>;
};

export type CredentialProver = Pick<Keeper, "presentTrade" | "presentScoped" | "dcapiBegin" | "dcapiPresent" | "dcapiCancel" | "dcapiInspect">;

export const extension = (): SolanaSquaredWallet | undefined => getWallets().get().find(w => w.name === WALLET_NAME) as SolanaSquaredWallet | undefined;

/** `wasm` is the bytes of `wallet.wasm`, or where they are; `prover` is where `prover.wasm` is, for the standalone worker; `credentials` is where `prover.credentials.wasm` is; `worker` may start a worker with its own prover; `names` and `pieces`, beside the first, are where `names.wasm` and `art.wasm` are, for a page whose users take names or move pieces; `style` the text of `style.css`. */
type Options = { wasm: BufferSource | string | URL | (() => Promise<BufferSource>); prover?: string | URL; credentials?: string | URL; worker?: () => Worker; names?: string | URL; pieces?: string | URL; escape?: string | URL; style: string; network?: () => Network | undefined };
type Installed = { wallet: SolanaSquaredWallet; keeper?: Keeper; credentials: CredentialProver };

export function installEmbedded(options: Options): Installed {
  return prepareEmbedded(options)();
}

/** Start the keyless worker while the page discovers its network. Select the provider only
 * when the network is ready, so an extension registering during discovery still wins. */
export function prepareEmbedded(options: Options): () => Installed {

  // Made here, so that a page whose policy allows no inline style can have the wallet.
  let style: CSSStyleSheet | undefined;
  const evaluations = new Map<string, Extract<BlindEvaluation, { ticket: string }>["evaluate"]>();
  const holders = new Map<string, (challenge: Uint8Array) => Promise<Uint8Array>>();
  let generation = 0, dismiss: (() => void) | undefined;
  let last: Promise<unknown> = Promise.resolve();
  /** One dialog at a time, which only the user closes. */
  function dialog<T>(fill: (root: HTMLElement, done: (v: T | undefined) => void) => void): Promise<T | undefined> {
    const current = generation;
    const next = last.then(() => new Promise<T | undefined>(resolve => {
      if (generation !== current) { resolve(undefined); return; }
      const host = document.createElement("div"), shadow = host.attachShadow({ mode: "closed" });
      const box = document.createElement("dialog"), root = document.createElement("main");
      box.append(root); shadow.append(box);
      if (!style) { style = new CSSStyleSheet(); style.replaceSync(options.style); }
      shadow.adoptedStyleSheets = [style];
      const done = (v: T | undefined) => { host.remove(); dismiss = undefined; resolve(v); };
      dismiss = () => done(undefined);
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
    if (kind === "intent") {
      // Only the wallet knows which notes will be spent and how much change comes back.
      const { review, submitsFlow, paysNotes } = details as { review: Review; submitsFlow?: boolean; paysNotes?: boolean };
      if (!submitsFlow && !paysNotes) return (review.refused === null ? review.shown : undefined) as T | undefined;
    }
    return dialog<T>((root, done) => draw(root, kind, details, { binary: true, attempt: async x => attempt?.(x), decide: async answer => done(answer === null ? undefined : answer as T) }));
  }

  let made: Promise<ClerkRpc> | undefined;
  let stop: (() => void) | undefined;
  const absolute = (url: string | URL) => new URL(url, location.href).href;
  const started = (): Promise<ClerkRpc> => {
    if (made) return made;
    const current = generation;
    const pending = (async () => {
      const at = options.wasm;
      const bytes = typeof at === "function" ? await at() : typeof at === "string" || at instanceof URL ? await fetched(at) : at;
      const wasm = (ArrayBuffer.isView(bytes) ? new Uint8Array(bytes.buffer, bytes.byteOffset, bytes.byteLength) : new Uint8Array(bytes)).slice().buffer;
      if (current !== generation) throw new Error("The wallet worker has closed.");
      const worker = options.worker?.() ?? new Worker(new URL("cipherclerk.js", typeof at === "string" || at instanceof URL ? absolute(at) : location.href));
      const channel = new MessageChannel(), stopped = new BroadcastChannel(crypto.randomUUID());
      const rpc: ClerkRpc = new ClerkRpc(channel.port1, async (method, [arg, details, id]) => {
        switch (method) {
          case "historyGet": return JSON.parse(localStorage.getItem(String(arg)) ?? "null") ?? undefined;
          case "historySet": return localStorage.setItem(String(arg), JSON.stringify(details));
          case "get": if (isOrder(String(arg))) return readOrder(PREFIX + String(arg)); return JSON.parse(localStorage.getItem(PREFIX + String(arg)) ?? "null") ?? undefined;
          case "set": if (isOrder(String(arg))) return keepOrder(PREFIX + String(arg), details); return localStorage.setItem(PREFIX + String(arg), JSON.stringify(details));
          case "assert": return signAssertion(arg as Uint8Array<ArrayBuffer>, details as Uint8Array<ArrayBuffer>);
          case "blindRequest": {
            const evaluate = evaluations.get(String(arg));
            if (!evaluate || !(details instanceof Uint8Array)) throw new Error("No blind request is pending.");
            evaluations.delete(String(arg));
            return (await evaluate(details)).slice();
          }
          case "signHolder": {
            const sign = holders.get(String(arg));
            if (!sign) throw new Error("No credential holder is waiting.");
            return sign(details as Uint8Array);
          }
          case "ask": return ask(arg as Kind, details, id === undefined ? undefined : async x => {
            const secret = (x as { prf?: Uint8Array } | null)?.prf;
            try { return await rpc.call("attempt", [id, x], secret instanceof Uint8Array ? [secret.buffer as ArrayBuffer] : []); }
            finally { if (secret instanceof Uint8Array && secret.byteLength) secret.fill(0); }
          });
          case "expired": close("idle"); return;
          default: throw new Error("Unknown wallet callback.");
        }
      }, () => close("port"));
      function close(cause: ClerkStop = "closed") {
        worker.terminate(); rpc.close(cause); stopped.close();
        if (stop === close) { generation++; dismiss?.(); made = undefined; stop = undefined; }
      }
      stop = close;
      worker.onerror = () => close("worker");
      worker.onmessageerror = () => close("port");
      stopped.onmessage = () => close("proof");
      try {
        worker.postMessage({ port: channel.port2, wasm, stopped: stopped.name,
          ...(options.prover ? { spends: absolute(options.prover) } : {}),
          ...(options.credentials ? { credentials: absolute(options.credentials) } : {}),
          ...(options.names ? { names: absolute(options.names) } : {}),
          ...(options.pieces ? { pieces: absolute(options.pieces) } : {}),
          ...(options.escape ? { escape: absolute(options.escape) } : {}),
        } satisfies StartClerk, [channel.port2, wasm]);
        await rpc.call("ready"); return rpc;
      } catch (e) { close(); throw e; }
    })();
    made = pending;
    void pending.catch(() => { if (made === pending) made = undefined; });
    return pending;
  };
  const call = async <T>(method: string, args?: unknown[], transfer?: Transferable[]): Promise<T> => (await started()).call(method, args, transfer);
  const present = async (method: "presentTrade" | "presentScoped", body: Uint8Array<ArrayBuffer>, sign: (challenge: Uint8Array) => Promise<Uint8Array>): Promise<Uint8Array> => {
    const id = crypto.randomUUID(); holders.set(id, sign);
    try { return await call(method, [body, id], [body.buffer]); }
    finally { holders.delete(id); if (body.byteLength) body.fill(0); }
  };
  /** A wallet that this browser stores, for a passkey that can only sign: what that is worth is said before anything is stored, and its recovery code is shown before it is used. */
  const storeBehind = async (p: AuthorityRegistration): Promise<boolean> => {
    try {
      const yes = await dialog<boolean>((root, done) => root.replaceChildren(el("h1", "", "Store the wallet in this browser?"),
        el("p", "", "This passkey can sign but cannot make a wallet’s keys. This browser can store the wallet instead, and Cipherclerk will ask for the passkey before it opens it."),
        el("p", "danger", "The passkey does not encrypt the wallet. Whoever controls this browser profile can open the wallet without it."),
        el("p", "", "Next you see a recovery code. You need it if the browser loses its data or you lose the passkey."),
        el("div", "row", button("Cancel", "", () => done(undefined)), button("Store it here", "primary", () => done(true)))));
      if (!yes) throw new Error("No wallet was made.");
      await call("keepGated", [p]);
    } catch (e) { await forgetPasskey(p.id); throw e; }
    const code = await call<string>("backup");
    return await dialog<boolean>((root, done) => root.replaceChildren(el("h1", "", "Save your recovery code"),
      el("p", "", "Store this code with your passwords. Anyone with it can open your wallet and spend your balance."), el("code", "backup", code),
      el("div", "row", button("Copy", "", () => navigator.clipboard.writeText(code)), button("Later", "", () => done(undefined)), button("I have saved it", "primary", () => done(true))))) ?? false;
  };
  const keeper: Keeper = {
    enrollAuthority: async () => call("enrollAuthority", [await registerAuthority()]),
    approveTurn: (commitment, digest) => call("approveAuthority", [commitment, digest]),
    delegate: (commitment, delegation) => call("approveAuthority", [commitment, delegation]),
    presentTrade: (body, sign) => present("presentTrade", body, sign),
    presentScoped: (body, sign) => present("presentScoped", body, sign),
    dcapiBegin: (nonce, origin) => call("dcapiBegin", [nonce, origin]),
    dcapiPresent: request => call("dcapiPresent", [request]),
    dcapiCancel: id => call("dcapiCancel", [id]),
    dcapiInspect: request => call("dcapiInspect", [request]),
    exists: async () => localStorage.getItem(PREFIX + "vault") !== null,
    async keep(seed) {
      const bytes = seed?.slice();
      seed?.fill(0);
      try { await call("keep", [bytes], bytes ? [bytes.buffer] : []); }
      finally { if (bytes?.byteLength) bytes.fill(0); }
    },
    warmSpend: () => call("warmSpend"),
    async fromSolana(signature) {
      try { await call("fromSolana", [signature], [signature.buffer]); }
      finally { if (signature.byteLength) signature.fill(0); }
    },
    restore: code => call("restore", [code]),
    async passkey(which) {
      if (which === "here") {
        const { passkey, stored } = await call<{ passkey: Parameters<typeof askPasskey>[0] | null; stored?: boolean }>("passkey");
        if (stored) { await call("unlockGated"); return false; }
        if (!passkey) throw new Error("No passkey opens this wallet.");
        const { prf, auth } = await askPasskey(passkey);
        try { await call("unlock", [prf, auth], [prf.buffer as ArrayBuffer, auth.buffer as ArrayBuffer]); }
        finally { if (prf.byteLength) prf.fill(0); }
        return false;
      }
      const salt = await call<Uint8Array>("prfSalt", [location.hostname]);
      const p = which === "new" ? await makePasskey(salt, "Solana² account, " + new Date().toLocaleDateString("en-GB", { day: "numeric", month: "short", year: "numeric" }), true)
        : await findPasskey(salt).catch(e => { throw e instanceof NoPrf ? new Error("This passkey can only sign, so it brings no wallet with it. Use the wallet's recovery code.") : e; });
      if (!("prf" in p)) return storeBehind(p);
      try { await call("keepPasskey", [p], [p.prf.buffer as ArrayBuffer]); }
      finally { if (p.prf.byteLength) p.prf.fill(0); }
      return false;
    },
    ofPasskey: () => call("ofPasskey"),
    backup: () => call("backup"),
    credentials: () => call("credentials"),
    preview: request => call("preview", [request]),
    naming: request => call("naming", [request]),
    directoryQuote: () => call("directoryQuote"),
    async approveEvaluatedName(request, exchange) {
      if ("automatic" in exchange) return call("approveEvaluatedName", [request, { parameters: exchange }]);
      const id = crypto.randomUUID(), { evaluate, ...parameters } = exchange;
      evaluations.set(id, evaluate.bind(exchange));
      try {
        return await call<Record<string, unknown>>("approveEvaluatedName", [request, { id, parameters }]);
      } finally { evaluations.delete(id); }
    },
    closeNaming: scope => { void made?.then(r => r.call("naming", [{ scope, request: null }])).catch(() => {}); },
    pageLists: (prefix, still) => ({
      get: name => call("historyRead", [prefix, { name }]),
      set: (name, value) => still() ? call("historyWrite", [prefix, { name, value }]) : Promise.resolve(),
    }),
    async remove() {
      if (stop) stop(); else { generation++; dismiss?.(); }
      made = undefined;
      for (const k of Object.keys(localStorage)) if (k.startsWith(PREFIX) && k !== PREFIX + "signed" && k !== PREFIX + "oneTime") localStorage.removeItem(k);
      await dropOrders();
    },
  };
  const credentials: CredentialProver = {
    presentTrade: keeper.presentTrade,
    presentScoped: keeper.presentScoped,
    dcapiBegin: keeper.dcapiBegin,
    dcapiPresent: keeper.dcapiPresent,
    dcapiCancel: keeper.dcapiCancel,
    dcapiInspect: keeper.dcapiInspect,
  };
  // A failed speculative load is retried by started() on the next call.
  if (!extension()) void started().catch(() => {});
  return () => {
    const other = extension();
    if (other) {
      if (stop) stop(); else { generation++; made = undefined; }
      return { wallet: other, credentials };
    }
    return { keeper, credentials, wallet: register(createWallet({
      request: (r: PageRequest) => call("serve", [encode(r), options.network?.()]),
    })) };
  };
}
