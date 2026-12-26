// SPDX-License-Identifier: AGPL-3.0-or-later
import { ClerkRpc } from "./clerk-rpc.ts";
import { PasskeyProofs, type Delegation } from "./passkey-proofs.ts";
import type { AuthorityRegistration, SignedAssertion, CheckedPasskey } from "./passkey.ts";
import { concat } from "./wire.ts";
import { Core } from "./core.ts";
import {
  type Answer,
  type DcApiPresentRequest,
  type Session as DcApiSession,
  type Wanted,
  open as openDcApi,
  publicSession,
  scopedJob,
  session as newDcApiSession,
  sessionChallenge,
  tradeJob,
  wipe as wipeDcApiSession,
  wipePresented,
} from "./dcapi-core.ts";
import type { Attempt } from "./gate.ts";
import { fetched, prover, type Prove } from "./prover.ts";
import { sealedIn, seedOf } from "./vault.ts";
import { LOCK_MINUTES, type Network, type PageRequest, Wallet } from "./wallet.ts";
import type { Act, Policy } from "./credentials.ts";

export type StartClerk = { port: MessagePort; wasm: ArrayBuffer; spends?: string; credentials?: string; names?: string; pieces?: string; stopped: string };

const DCAPI_SESSION_TTL_MS = 5 * 60_000;
const DCAPI_MAX_SESSIONS = 16;

/** Serve a private port in a dedicated worker. Only the page can show WebAuthn and approval dialogs. */
export function serveClerk(start: StartClerk, warm?: Prove, passkeyUrl = "panzk_passkey.wasm", prepare?: () => Promise<unknown>,
    naming?: (wallet: Wallet, request: unknown) => Promise<unknown>): void {
  const attempts = new Map<number, Attempt>();
  const dcapiSessions = new Map<string, { session: DcApiSession; created: number }>();
  const pruneDcapi = () => {
    const now = Date.now();
    for (const [id, entry] of dcapiSessions) {
      if (now - entry.created > DCAPI_SESSION_TTL_MS || dcapiSessions.size > DCAPI_MAX_SESSIONS) {
        wipeDcApiSession(entry.session);
        dcapiSessions.delete(id);
      }
    }
  };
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
  const authority = new PasskeyProofs(passkeyUrl, store, (id, challenge) => rpc.call<SignedAssertion>("assert", [id, challenge]));
  const prove = warm ?? prover(load(start.spends), load(start.names), load(start.pieces), true, start.credentials ? load(start.credentials) : undefined);
  const made = Core.load(start.wasm).then(core => new Wallet(core, store, async (kind, details, attempt) => {
    const id = ++serial;
    if (attempt) attempts.set(id, attempt);
    try { return await rpc.call("ask", [kind, details, attempt ? id : undefined]); }
    finally { attempts.delete(id); }
  }, prove, () => {
    clearTimeout(timer);
    timer = setTimeout(() => { void rpc.call("expired"); }, LOCK_MINUTES * 60_000);
  }, true));
  let queue: Promise<unknown> = Promise.resolve();
  const dispatch = async (method: string, [arg, second]: unknown[]): Promise<unknown> => {
    const w = await made;
    switch (method) {
      case "ready": return;
      case "warmSpend":
        if (!prepare) throw new Error("This prover has no warm session.");
        await prepare(); return;
      case "enrollAuthority": return authority.enroll(arg as AuthorityRegistration);
      case "approveAuthority": return authority.approve(arg as Uint8Array, second as Uint8Array | Delegation);
      case "dcapiBegin": {
        pruneDcapi();
        const nonce = arg as Uint8Array, origin = String(second);
        const s = newDcApiSession(nonce.slice(), origin);
        const id = crypto.randomUUID();
        dcapiSessions.set(id, { session: s, created: Date.now() });
        return { id, session: publicSession(s) };
      }
      case "dcapiCancel": {
        const id = String(arg), entry = dcapiSessions.get(id);
        if (entry) { wipeDcApiSession(entry.session); dcapiSessions.delete(id); }
        return;
      }
      case "dcapiInspect": {
        const req = arg as { id: string; answer: Answer; wanted: Wanted };
        const entry = dcapiSessions.get(req.id);
        dcapiSessions.delete(req.id);
        if (!entry) throw new Error("This credential session expired.");
        try {
          const presented = await openDcApi(req.answer, entry.session, req.wanted);
          try { return [...presented.disclosures.keys()]; }
          finally { wipePresented(presented); }
        } finally { wipeDcApiSession(entry.session); }
      }
      case "dcapiPresent": {
        const req = arg as DcApiPresentRequest;
        const entry = dcapiSessions.get(req.id);
        dcapiSessions.delete(req.id);
        if (!entry) throw new Error("This credential session expired.");
        try {
          if (req.kind === "trade" && (!req.wanted.mdoc || req.wanted.sdJwt)) {
            throw new Error("A private trade asks for an mdoc.");
          }
          const expected = sessionChallenge(req.asked.profile, req.asked.request);
          if (expected.length !== entry.session.nonce.length || !expected.every((b, i) => b === entry.session.nonce[i])) {
            throw new Error("This credential session is for another request.");
          }
          const presented = await openDcApi(req.answer, entry.session, req.wanted);
          try {
            const job = req.kind === "trade" ? tradeJob(presented, req.asked) : scopedJob(presented, req.asked);
            const signed = await job.signHolder(entry.session.nonce);
            const seed = crypto.getRandomValues(new Uint8Array(32));
            const tag = new TextEncoder().encode(req.kind === "trade" ? "SSQVCJ01" : "SSQVCJ02");
            try { return await prove(concat([tag, Uint8Array.of(1), seed, job.body, signed])); }
            finally { seed.fill(0); job.body.fill(0); signed.fill(0); }
          } finally { wipePresented(presented); }
        } finally { wipeDcApiSession(entry.session); }
      }
      case "presentScoped":
      case "presentTrade": {
        const body = arg as Uint8Array, seed = crypto.getRandomValues(new Uint8Array(32));
        const tag = new TextEncoder().encode(method === "presentTrade" ? "SSQVCJ01" : "SSQVCJ02");
        try {
          const challenge = await prove(concat([tag, Uint8Array.of(0), seed, body]));
          const signed = await rpc.call<Uint8Array>("signHolder", [second, challenge]);
          try { return await prove(concat([tag, Uint8Array.of(1), seed, body, signed])); }
          finally { signed.fill(0); }
        } finally { seed.fill(0); body.fill(0); }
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
      case "passkey": return (await w.passkey()).passkey;
      case "unlock": {
        const secret = arg as Uint8Array;
        try { await w.unlock("", secret, second as Uint8Array); } finally { secret.fill(0); }
        return;
      }
      case "keepPasskey": return w.keepPasskey(arg as CheckedPasskey, true);
      case "ofPasskey": return await w.ofPasskey() ? w.account ? "open" : "locked" : undefined;
      case "backup": return w.backup();
      case "credentials": return w.whole();
      case "preview": return w.preview(arg as { policy: Policy; act: Act });
      case "naming":
        if (!naming) throw new Error("This wallet has no naming worker.");
        return naming(w, arg);
      case "historyRead":
      case "historyWrite": {
        const prefix = String(arg), { name, value } = second as { name: string; value?: unknown };
        if (!w.account || !/^solana2\/[0-9a-f]{16}\/[1-9A-HJ-NP-Za-km-z]+\/$/.test(prefix)
            || !prefix.endsWith("/" + w.account.address + "/")
            || !["activity", "letters", "link", "names", "way-out"].includes(name)) throw new Error("Unknown wallet history record.");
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
  });
}
