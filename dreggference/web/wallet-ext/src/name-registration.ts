// SPDX-License-Identifier: AGPL-3.0-or-later
// Runs in the signing worker. The only public route to a seat is a
// number on the pinned node. A relay connection is never bypassed.
import type { Core } from "./core.ts";
import type { Desk } from "./module.ts";
import { Node, behindRelays, privateNodeUrl } from "./node.ts";
import { concat, hex, unhex } from "./wire.ts";
import type { Network } from "./wallet.ts";

export type DirectoryQuote = {
  committee: string; total: number; threshold: number; nextSlot: string; slot: string;
  web: boolean; treasury: string; lamports: string; slots: string; graceSlots?: string; bound?: boolean;
};

const endpoint = "/names/v2/blind-eval";
/** What comes before the proof in a seat's answer to a request (`ToprfSeatShare::to_bytes`): tag, seat, share, commitment, the proof's length. */
const SHARE_HEAD = 8 + 2 + 8 * 256 + 32 + 4;
/** The longest proof of a share that a reader takes (`oblivious_naming::toprf::MAX_SHARE_PROOF_BYTES`). */
const MOST_SHARE_PROOF = 400_000;
/** Whether `r` is framed as the share of seat `id`: the seat in it is `id`, and it is as long as its head and the proof's own length say.
 * The proof itself is checked by the desk; this says which seat to leave out when an answer is not even a share. */
export function framedShare(r: Uint8Array, id: number): boolean {
  if (r.length < SHARE_HEAD || r[8] !== id || r[9] !== 0) return false;
  const proof = new DataView(r.buffer, r.byteOffset, r.byteLength).getUint32(SHARE_HEAD - 4, true);
  return proof <= MOST_SHARE_PROOF && r.length === SHARE_HEAD + proof;
}
const fresh = () => hex(crypto.getRandomValues(new Uint8Array(32)));

export async function directoryTerms(core: Core, desk: Desk, net: Network) {
  const url = await privateNodeUrl(net);
  await behindRelays(url);
  const node = new Node(url), view = await node.nameParams(), account = view.account;
  if (!account || !view.v2) throw new Error("This network has no certified directory.");
  const opening = account.escape.self ?? account.escape.signer ?? account.escape.one_time ?? account.escape.owner;
  if (!opening) throw new Error("Missing directory opening.");
  const shown = core.call<{ commitment: string | null }>({ verifyAccount: {
    anchor: net.anchor, account: { address: view.key_hex, opening, held: null },
  } }, unhex(account.package_hex));
  const lettersChain = view.letters_chain_hex, instance = net.instance, state = shown.commitment?.slice(0,64) ?? "";
  desk.call({ root: { account: view.key_hex, instance, lettersChain, letters: String(view.letters),
    root: view.root_hex, studio: view.studio_hex, doors: view.doors_hex, state,
    ...(view.boundFrame ? { boundFrame: view.boundFrame } : {}) } });
  if (typeof view.params !== "string" || view.params.length > 16 << 20) throw new Error("Invalid committee parameters.");
  const params = unhex(view.params);
  const { ok: quote } = desk.call<DirectoryQuote>({ v2: { terms: { instance, lettersChain, v2: view.v2,
    ...(view.boundFrame ? { boundFrame: view.boundFrame, state } : {}) } } }, params);
  if (view.seats.length !== quote.total || view.seats.some((s,i) => s.id !== i || s.path !== endpoint))
    throw new Error("Invalid directory seat routes.");
  return { node, params, quote: { ...quote, web: quote.web && view.profileProver === true } };
}

/** All responses in a round must use the exact mask on the ticket.
 * Replacing any seat requires a fresh ticket, blind and proof. */
export async function evaluateName(desk: Desk, net: Network, directory: Awaited<ReturnType<typeof directoryTerms>>,
    locator: { kind: string; handle: string; origin?: string }) {
  const { node, params, quote: { committee, total, threshold } } = directory;
  const pin = unhex(committee), excluded = new Set<number>();
  const available = Array.from({ length: total }, (_, i) => i);
  for (let attempt = 0; attempt <= total - threshold; ++attempt) {
    const seats = available.filter(i => !excluded.has(i)).slice(0, threshold);
    if (seats.length < threshold) break;
    const mask = seats.reduce((m, i) => m | 1 << i, 0);
    const owner = desk.call({ v2: { ticket: { random: fresh(), seats } } }).blob;
    const grant = await node.octets("/names/v2/ticket", concat([pin, Uint8Array.of(mask,mask >> 8), owner]));
    const request = desk.call({ v2: { begin: { instance: net.instance, locator, random: fresh(), committee, grant: hex(grant) } } }, params);
    const fan = async (body: Uint8Array, good: (r: Uint8Array, id: number) => boolean) => {
      const responses = await Promise.all(seats.map(async id => {
        try {
          const r = await node.octets(endpoint, concat([pin, Uint8Array.of(id,0), body]));
          if (!good(r, id)) throw new Error();
          return r;
        } catch { excluded.add(id); return new Uint8Array(); }
      }));
      return responses.some(x => !x.length) ? null : concat(responses);
    };
    const shares = await fan(request.blob, framedShare);
    if (shares) {
      if (locator.kind === "GlobalHandle") {
        type Step = { step: "retry"; seat: number } | { step: "ready" | "certify" };
        const proof = desk.call<Step>({ v2: { issue: { random: fresh() } } },shares);
        if (proof.ok.step === "retry") excluded.add(proof.ok.seat);
        else {
          const receipts = await fan(proof.blob, r => r.length === 2420);
          if (receipts) {
            const result = desk.call<Step>({ v2: "certified" },receipts).ok;
            if (result.step === "ready") return;
            if (result.step === "retry") excluded.add(result.seat);
          }
        }
      } else if (desk.call<{step:string}>({ v2: "unblind" },shares).ok.step === "ready") return;
    }
    desk.call({ v2: "cancel" });
  }
  throw new Error("Directory seats were busy or unavailable. Try again with a fresh blind and grant; no lease payment was requested.");
}
