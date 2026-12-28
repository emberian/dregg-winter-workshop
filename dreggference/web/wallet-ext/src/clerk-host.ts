// SPDX-License-Identifier: AGPL-3.0-or-later
import { ClerkRpc } from "./clerk-rpc.ts";
import { PasskeyProofs, type Delegation } from "./passkey-proofs.ts";
import type { AuthorityRegistration, SignedAssertion, CheckedPasskey } from "./passkey.ts";
import { concat } from "./wire.ts";
import { Desk } from "./module.ts";
import { Core } from "./core.ts";
import { type DcApiPresentRequest, DcApiSessions } from "./dcapi-core.ts";
import type { Attempt } from "./gate.ts";
import { fetched, prover, type Prove } from "./prover.ts";
import { sealedIn, seedOf } from "./vault.ts";
import { LOCK_MINUTES, type BlindEvaluation, type Network, type PageRequest, Wallet } from "./wallet.ts";
import type { Act, Policy } from "./credentials.ts";

export type StartClerk = { port: MessagePort; wasm: ArrayBuffer; spends?: string; credentials?: string; names?: string; pieces?: string; escape?: string; stopped: string };

/** Serve a private port in a dedicated worker. Only the page can show WebAuthn and approval dialogs. */
export function serveClerk(start: StartClerk, warm?: Prove, passkeyUrl = "panzk_passkey.wasm", prepare?: () => Promise<unknown>,
    naming?: (wallet: Wallet, request: unknown) => Promise<unknown>, noteReader?: (proves?: boolean) => Promise<Desk>): void {
  const attempts = new Map<number, Attempt>();
  let serial = 0;
  const load = (url?: string) => async () => {
    if (!url) throw new Error("This wallet has no prover for that job.");
    return fetched(url);
  };
  let timer: ReturnType<typeof setTimeout>;
  const store = {
    get: (key: string) => rpc.call("get", [key]),
    set: (key: string, value: unknown) => rpc.call<void>("set", [key, value]),
  };
  const sign = (id: Uint8Array, challenge: Uint8Array) => rpc.call<SignedAssertion>("assert", [id, challenge]);
  const authority = new PasskeyProofs(passkeyUrl, store, sign);
  const prove = warm ?? prover(load(start.spends), load(start.names), load(start.pieces), true, start.credentials ? load(start.credentials) : undefined, start.escape ? load(start.escape) : undefined);
  const dcapi = new DcApiSessions(prove);
  const made = Core.load(start.wasm).then(core => new Wallet(core, store, async (kind, details, attempt) => {
    const id = ++serial;
    if (attempt) attempts.set(id, attempt);
    try { return await rpc.call("ask", [kind, details, attempt ? id : undefined]); }
    finally { attempts.delete(id); }
  }, prove, () => {
    clearTimeout(timer);
    timer = setTimeout(() => { void rpc.call("expired"); }, LOCK_MINUTES * 60_000);
  }, true, sign, noteReader ?? (start.names ? async () => Desk.load(await load(start.names)()) : undefined)));
  let queue: Promise<unknown> = Promise.resolve();
  const dispatch = async (method: string, [arg, second]: unknown[]): Promise<unknown> => {
    const w = await made;
    switch (method) {
      case "ready": return;
      case "warmSpend":
        if (prepare) { await prepare(); return; }
        if (prove.prewarm) { await prove.prewarm("spends"); return; }
        throw new Error("This prover has no warm session.");
      case "enrollAuthority": return authority.enroll(arg as AuthorityRegistration);
      case "approveAuthority": return authority.approve(arg as Uint8Array, second as Uint8Array | Delegation);
      case "dcapiBegin": {
        const origin = String(second);
        if (typeof location !== "undefined" && location.origin && location.origin !== "null" && origin !== location.origin) {
          throw new Error("The credential session origin does not match this wallet worker.");
        }
        return dcapi.begin(arg as Uint8Array, origin);
      }
      case "dcapiCancel": return dcapi.cancel(String(arg));
      case "dcapiInspect": return dcapi.inspect(arg as Parameters<DcApiSessions["inspect"]>[0]);
      case "dcapiPresent": return dcapi.present(arg as DcApiPresentRequest);
      case "presentScoped":
      case "presentTrade": {
        const body = arg as Uint8Array, seed = crypto.getRandomValues(new Uint8Array(32));
        const tag = new TextEncoder().encode(method === "presentTrade" ? "SSQVCJ01" : "SSQVCJ02");
        let cached = false;
        try {
          const challenge = await prove(concat([tag, Uint8Array.of(0), seed, body]));
          cached = true;
          const signed = await rpc.call<Uint8Array>("signHolder", [second, challenge]);
          try {
            cached = false;
            return await prove(concat([tag, Uint8Array.of(1), seed, body, signed]));
          } finally { signed.fill(0); }
        } finally {
          if (cached) await prove(concat([tag, Uint8Array.of(2)])).catch(() => {});
          seed.fill(0);
          body.fill(0);
        }
      }
      case "attempt": {
        const f = attempts.get(Number(arg));
        if (!f) throw new Error("This wallet request expired.");
        return f(second);
      }
      case "fromSolana": {
        const signature = arg as Uint8Array;
        if (signature.length !== 64) throw new Error("Invalid Solana wallet signature.");
        const input = concat([new TextEncoder().encode("solana2-wallet.seed-of-signature/v1"), signature]);
        signature.fill(0);
        try {
          const seed = new Uint8Array(await crypto.subtle.digest("SHA-256", input));
          try { await w.keep(seed); } finally { seed.fill(0); }
        } finally { input.fill(0); }
        return;
      }
      case "keep":
      case "restore": {
        const seed = method === "restore" ? await seedOf(String(arg)) : arg as Uint8Array | undefined ?? crypto.getRandomValues(new Uint8Array(32));
        try { await w.keep(seed); } finally { seed.fill(0); }
        return;
      }
      case "prfSalt": return w.prfSalt(String(arg));
      case "passkey": return w.passkey();
      case "keepGated": return w.keepGated(arg as AuthorityRegistration);
      case "unlockGated": return w.unlock("");
      case "unlock": {
        const secret = arg as Uint8Array;
        try { await w.unlock("", secret, second as Uint8Array); } finally { secret.fill(0); }
        return;
      }
      case "keepPasskey": return w.keepPasskey(arg as CheckedPasskey, true);
      case "ofPasskey": { const asks = await w.asks(); return asks && { ...asks, open: w.account !== undefined }; }
      case "backup": return w.backup();
      case "credentials": await w.reopenKept(); return w.whole();
      case "preview": await w.reopenKept(); return w.preview(arg as { policy: Policy; act: Act });
      case "directoryQuote": await w.reopenKept(); return w.directoryQuote();
      case "approveEvaluatedName": {
        await w.reopenKept();
        const { id, parameters } = second as { id: string; parameters: Extract<BlindEvaluation, { automatic: true }> | Omit<Extract<BlindEvaluation, { ticket: string }>, "evaluate"> };
        if ("automatic" in parameters) return w.approveEvaluatedName(arg as Record<string, unknown>, parameters);
        return w.approveEvaluatedName(arg as Record<string, unknown>, {
          ...parameters,
          evaluate: request => rpc.call<Uint8Array>("blindRequest", [id, request]),
        });
      }
      case "naming":
        if (!naming) throw new Error("This wallet has no naming worker.");
        await w.reopenKept();
        return naming(w, arg);
      case "historyRead":
      case "historyWrite": {
        const prefix = String(arg), { name, value } = second as { name: string; value?: unknown };
        const account = await w.reopenKept();
        if (!account) throw new Error("The wallet is locked.");
        if (!/^solana2\/[0-9a-f]{16}\/[1-9A-HJ-NP-Za-km-z]+\/$/.test(prefix)
            || !prefix.endsWith("/" + account.address + "/")
            || !["activity", "link", "names", "name-registrations", "note-box-receipts-v1", "way-out"].includes(name)) throw new Error("Unknown wallet history record.");
        const history = sealedIn({
          get: k => rpc.call("historyGet", [prefix + k]),
          set: (k, v) => rpc.call("historySet", [prefix + k, v]),
        }, w.storeKey());
        return method === "historyRead" ? history.get(name) : history.set(name, value);
      }
      case "serve": {
        const r = arg as PageRequest;
        if (!await w.exists()) {
          if (r.method === "connect") return { accounts: [] };
          throw new Error("There is no wallet in this browser yet.");
        }
        if (second) await w.setNetwork(second as Network);
        return w.serve(location.origin, r.method === "connect" && await w.kept() ? { method: "connect" } : r);
      }
      default: throw new Error("Unknown wallet request.");
    }
  };
  const rpc: ClerkRpc = new ClerkRpc(start.port, (method, args) => {
    if (method === "attempt") return dispatch(method, args);
    const next = queue.then(() => dispatch(method, args));
    queue = next.catch(() => {});
    return next;
  }, () => clearTimeout(timer));
}
