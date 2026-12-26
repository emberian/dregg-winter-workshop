// SPDX-License-Identifier: AGPL-3.0-or-later
// A credential from the wallet of this device's system, by the browser's Digital Credentials API (`../dcapi.ts`):
// byte-by-byte request inspection, local signature verification, and prover-wired presentation (`session.credentials.presentTrade` / `presentScoped`)
// whenever a venue or door `standard_vc` policy (`profile` + `request`) is loaded.
import { For, Show, createMemo, createSignal } from "solid-js";
import { hex, unhex } from "../../wallet-ext/src/wire";
import {
  type Asked,
  type Handover,
  type Protocol,
  type Wanted,
  ask,
  deviceSigned,
  inspect,
  open,
  present,
  requests,
  session,
  sessionChallenge,
  sessionTranscript,
  support,
  unbase64url,
  wipe,
  wipePresented,
} from "../dcapi";
import { size } from "../format";
import type { Session } from "../session";
import { Choice, Copy, Facts, Field, Go, Panel, doing } from "../ui";

const DOC = "org.iso.18013.5.1.mDL";
const NS = "org.iso.18013.5.1";
const DEFAULT_WANTED: Wanted = { mdoc: { docType: DOC, namespace: NS, elements: ["age_over_18"] } };
type Part = "asks" | "session" | "signs";

export type VenueCredentialRequest = {
  kind: "trade" | "door";
  label?: string;
  asked: Asked;
  wanted?: Wanted;
};

function parseHexField(text: string): Uint8Array | null {
  const clean = text.trim().replace(/^0x/i, "").toLowerCase();
  if (!clean || clean.length % 2 !== 0 || !/^[0-9a-f]+$/.test(clean)) return null;
  return unhex(clean);
}

export function DeviceCredential(p: { session?: Session | undefined; venueRequest?: VenueCredentialRequest | undefined }) {
  const has = support();
  const previewNonce = crypto.getRandomValues(new Uint8Array(32));

  const [by, setBy] = createSignal<Protocol>("org-iso-mdoc");
  const [part, setPart] = createSignal<Part>("signs");
  const [got, setGot] = createSignal<string[]>();
  const [proved, setProved] = createSignal<{ kind: "trade" | "door"; bytes: Uint8Array }>();

  // Optional venue/door `standard_vc` policy fields so any published Profile + Request wire bytes can be proved on this device.
  const [mode, setMode] = createSignal<"trade" | "door">("trade");
  const [profileHex, setProfileHex] = createSignal("");
  const [requestHex, setRequestHex] = createSignal("");
  const [tierText, setTierText] = createSignal("1");
  const [claimFirst, setClaimFirst] = createSignal("age_over_18");
  const [claimSecond, setClaimSecond] = createSignal("issuing_country");

  const activePolicy = createMemo<VenueCredentialRequest | { error: string } | null>(() => {
    if (p.venueRequest) return p.venueRequest;
    const profRaw = profileHex().trim(), reqRaw = requestHex().trim();
    if (!profRaw && !reqRaw) return null;
    const profile = parseHexField(profRaw), request = parseHexField(reqRaw);
    if (!profile || !request) return { error: "Profile and request must be non-empty even-length hex strings." };
    const tier = Number(tierText().trim());
    if (!Number.isInteger(tier) || tier < 0 || tier > 255) return { error: "Tier must be an integer from 0 to 255." };
    const c1 = claimFirst().trim(), c2 = claimSecond().trim();
    if (!c1 || !c2) return { error: "Name both disclosed claim identifiers asked by the venue request." };
    const elements = c1 === c2 ? [c1] : [c1, c2];
    const wanted: Wanted = mode() === "trade"
      ? { mdoc: { docType: DOC, namespace: NS, elements } }
      : { mdoc: { docType: DOC, namespace: NS, elements }, sdJwt: { vct: "urn:eudi:pid:1", claims: elements } };
    return { kind: mode(), asked: { profile, request, tier, claims: [c1, c2] }, wanted };
  });

  const validPolicy = () => {
    const a = activePolicy();
    return a && !("error" in a) ? a : null;
  };
  const policyError = () => {
    const a = activePolicy();
    return a && "error" in a ? a.error : undefined;
  };

  const wantedNow = (): Wanted => validPolicy()?.wanted ?? DEFAULT_WANTED;

  // The key of this preview session is wiped immediately and used only to display the CBOR structure of the question.
  const shown = createMemo(() => {
    const pol = validPolicy();
    const nonce = pol ? sessionChallenge(pol.asked.profile, pol.asked.request) : previewNonce;
    const s = session(nonce, location.origin);
    wipe(s);
    return s;
  });

  const handover = (): Handover => (by() === "org-iso-mdoc" ? { by: "iso" } : { by: "openid4vp", thumbprint: null });
  const request = () => requests(shown(), wantedNow(), [by()])[0]!.data;
  const lines = () => {
    const transcript = sessionTranscript(shown(), handover());
    if (part() === "session") return inspect(transcript);
    if (part() === "signs") return inspect(deviceSigned(transcript, DOC));
    const { deviceRequest } = request();
    return typeof deviceRequest === "string" ? inspect(unbase64url(deviceRequest)) : undefined;
  };

  const go = doing(async () => {
    setGot(undefined);
    setProved(undefined);
    const pol = validPolicy();
    if (pol && p.session) {
      const admission = await present(pol.kind, pol.asked, wantedNow(), p.session.credentials);
      setProved({ kind: pol.kind, bytes: admission });
      return "Proof ready. The credential stayed on this device.";
    }
    if (p.session) {
      const { id, session: pub } = await p.session.credentials.dcapiBegin(crypto.getRandomValues(new Uint8Array(32)), location.origin);
      let consumed = false;
      try {
        const answer = await ask(pub, DEFAULT_WANTED);
        consumed = true;
        setGot(await p.session.credentials.dcapiInspect({ id, answer, wanted: DEFAULT_WANTED }));
        return "Device signature verified locally. The wallet discarded the credential.";
      } finally {
        if (!consumed) await p.session.credentials.dcapiCancel(id).catch(() => {});
      }
    }
    const s = session(crypto.getRandomValues(new Uint8Array(32)), location.origin);
    try {
      const answered = await open(await ask(s, DEFAULT_WANTED), s, DEFAULT_WANTED);
      try { setGot([...answered.disclosures.keys()]); }
      finally { wipePresented(answered); }
      return "Device signature verified locally. This page discarded the credential.";
    } finally {
      wipe(s);
    }
  });

  const actionLabel = () => {
    const pol = validPolicy();
    if (!pol || !p.session) return "Check my licence";
    return pol.kind === "trade" ? "Create trade proof" : "Create access proof";
  };

  return (
    <Panel
      title="A licence from this device's wallet"
      note={validPolicy() && p.session ? "Create a proof for the loaded policy. The credential stays on this device." : "Check a mobile driving licence locally. Your wallet decides what to share with this page."}
    >
      <div class="form">
        <Facts of={[
          ["Requested fields", validPolicy()
            ? [...new Set(validPolicy()!.asked.claims)].join(", ")
            : "Whether you are over 18"],
          ["Browser support", has.offered ? "Can ask a compatible wallet" : has.why ?? "Unavailable", has.offered ? "good" : "quiet"],
          ["Result", validPolicy() && p.session
            ? "A proof you can copy and share with the venue"
            : "This page checks the device signature and discards the credential."],
        ]} />
        <Show when={policyError()}>{err => <p class="outcome" data-is="failed" role="alert">{err()}</p>}</Show>
        <Go of={go} name={actionLabel()} busy={validPolicy() && p.session ? "Creating proof…" : "Waiting for your wallet…"}
          disabled={!has.offered || policyError() !== undefined} />
      </div>
      <Show when={got()}>{names => <p class="fine">The wallet shared {names().join(", ")}.</p>}</Show>
      <Show when={proved()}>
        {res => (
          <p class="fine">
            {res().kind === "trade" ? "Trade" : "Access"} proof ({size(res().bytes.length)}){" "}
            <Copy text={hex(res().bytes)} head={24} tail={12} what="the admission proof" />
          </p>
        )}
      </Show>

      <Show when={!p.venueRequest}>
        <details class="more">
          <summary>Load a venue policy</summary>
          <div class="form">
            <Choice
              name="Presentation scope"
              of={[
                ["trade", "Trade with a mobile licence"],
                ["door", "Access with a licence or SD-JWT"],
              ]}
              value={mode()}
              set={setMode}
            />
            <div class="pair">
              <Field name="Profile (hex)" value={profileHex()} set={setProfileHex} placeholder="Profile::put_wire hex" />
              <Field name="Request (hex)" value={requestHex()} set={setRequestHex} placeholder="Request::put_wire hex" />
            </div>
            <div class="pair">
              <Field name="First claim ID" value={claimFirst()} set={setClaimFirst} />
              <Field name="Second claim ID" value={claimSecond()} set={setClaimSecond} />
            </div>
            <Field name="Proof tier" value={tierText()} set={setTierText} numeric />
            <p class="fine">
              Use the venue’s profile and request bytes. The signature binds them to this session. <a href="#/docs/credentials">Credential formats</a>
            </p>
          </div>
        </details>
      </Show>

      <details class="more">
        <summary>Inspect the request bytes</summary>
        <div class="form">
          <p class="fine">Preview a request for this site. Your wallet opens a separate session when you run the check.</p>
          <Choice name="Protocol" of={[["org-iso-mdoc", "ISO 18013-7"], ["openid4vp-v1-unsigned", "OpenID4VP"]] as const} value={by()} set={setBy} />
          <Choice name="Part" of={[["signs", "Signed data"], ["session", "The session"], ["asks", "Request"]] as const} value={part()} set={setPart} />
          <Show when={lines()} fallback={<pre>{JSON.stringify(request(), null, 2)}</pre>}>
            {all => (
              <pre>
                <For each={all()}>
                  {l => (
                    <>
                      {String(l.at).padStart(4)} {"  ".repeat(l.depth)}
                      {l.says} <span class="quiet">{l.bytes.length > 48 ? `${l.bytes.slice(0, 48)}…` : l.bytes}</span>
                      {"\n"}
                    </>
                  )}
                </For>
              </pre>
            )}
          </Show>
        </div>
      </details>
    </Panel>
  );
}
