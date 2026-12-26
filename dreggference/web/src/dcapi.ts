// SPDX-License-Identifier: AGPL-3.0-or-later
// A credential from the wallet of this device's system, by the browser's Digital Credentials API: an ISO/IEC 18013-5 mdoc or an SD-JWT, shown to nobody.
//
// The ephemeral P-256 HPKE reader key is generated and held strictly inside the dedicated wallet worker (`clerk-host.ts` via `dcapiBegin`).
// Only the public reader key and session nonce cross into `Window` for `navigator.credentials.get` (`ask`). The raw encrypted `DigitalCredential`
// response is passed directly into the worker (`dcapiPresent`), where `hpkeOpen`, CBOR/JWT parsing, witness proving, and buffer zeroization run
// without ever exposing decrypted mDL PII to the main page's V8 heap.
import {
  type Answer,
  type Asked,
  type DcApiPresentRequest,
  type Protocol,
  type PublicSession,
  type Wanted,
  requests,
  sessionChallenge,
} from "../wallet-ext/src/dcapi-core.ts";

export * from "../wallet-ext/src/dcapi-core.ts";

function need(ok: unknown, why: string): asserts ok { if (!ok) throw new Error(why); }

// --- What the browser offers ---

type Api = { userAgentAllowsProtocol?: (protocol: string) => boolean };
/** What this browser takes, before anybody is asked. A browser that has the interface may still find no wallet: that is known only by asking. */
export function support(of: { DigitalCredential?: Api; isSecureContext?: boolean } = globalThis as never): { offered: boolean; why?: string; protocols: Protocol[] } {
  const all: Protocol[] = ["org-iso-mdoc", "openid4vp-v1-unsigned"], api = of.DigitalCredential;
  if (of.isSecureContext === false) return { offered: false, why: "A page has to come by HTTPS to ask for a credential.", protocols: [] };
  if (!api) return { offered: false, why: "This browser has no Digital Credentials API. A phone's browser may.", protocols: [] };
  const protocols = api.userAgentAllowsProtocol ? all.filter(p => api.userAgentAllowsProtocol!(p)) : all;
  return protocols.length ? { offered: true, protocols } : { offered: false, why: "This browser takes none of the protocols that this page asks by.", protocols };
}

/** Ask the system. It shows its own window, and its holder chooses there what this page gets. Accepts `PublicSession` (no HPKE secret in Window). */
export async function ask(s: PublicSession, w: Wanted, signal?: AbortSignal): Promise<Answer> {
  const has = support();
  need(has.offered, has.why ?? "This browser cannot ask for a credential.");
  need(location.origin === s.origin, "The question is another page's.");
  const got = await navigator.credentials.get({ mediation: "required", digital: { requests: requests(s, w, has.protocols) }, ...(signal ? { signal } : {}) } as CredentialRequestOptions) as unknown as Answer | null;
  need(got, "The wallet gave nothing.");
  return { protocol: got.protocol, data: typeof got.data === "string" ? JSON.parse(got.data) : got.data };
}

/** The provers on this device (`session.credentials`). */
export type Provers = {
  presentTrade: (body: Uint8Array<ArrayBuffer>, signHolder: (challenge: Uint8Array) => Promise<Uint8Array>) => Promise<Uint8Array>;
  presentScoped: (body: Uint8Array<ArrayBuffer>, signHolder: (challenge: Uint8Array) => Promise<Uint8Array>) => Promise<Uint8Array>;
  dcapiBegin: (nonce: Uint8Array, origin: string) => Promise<{ id: string; session: PublicSession }>;
  dcapiPresent: (request: DcApiPresentRequest) => Promise<Uint8Array>;
  dcapiCancel: (id: string) => Promise<void>;
  dcapiInspect?: (request: { id: string; answer: Answer; wanted: Wanted }) => Promise<string[]>;
};

/** The whole way: generate the HPKE reader secret in the dedicated worker, ask the device's wallet via `Window` using only the public handover,
 *  and send the encrypted response straight into the worker for HPKE decryption, witness proving, and immediate zeroization. */
export async function present(kind: "trade" | "door", a: Asked, w: Wanted, provers: Provers, signal?: AbortSignal): Promise<Uint8Array> {
  need(kind === "door" || (w.mdoc && !w.sdJwt), "A private trade asks for an mdoc.");
  const { id, session: pub } = await provers.dcapiBegin(sessionChallenge(a.profile, a.request), location.origin);
  let consumed = false;
  try {
    const answer = await ask(pub, w, signal);
    consumed = true;
    return await provers.dcapiPresent({ id, kind, answer, asked: a, wanted: w });
  } finally {
    if (!consumed) await provers.dcapiCancel(id).catch(() => {});
  }
}
