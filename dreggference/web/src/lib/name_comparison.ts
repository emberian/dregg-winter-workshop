// SPDX-License-Identifier: AGPL-3.0-or-later
// Only answers produced by the receipt checker enter a comparison. Labels in
// IndexedDB, filenames, and the directory reader's preview are never evidence.
import { type Asked, type CheckedReceipt, type Slot, isLabel, isSlotName } from "../../wallet-ext/src/name-tree.ts";
import { settlementMethod } from "../../wallet-ext/src/readiness.ts";
import type { Chain } from "../chain.ts";
import type { Session } from "../session.ts";
import { openDirectory } from "./naming_client.ts";

/** Keep an owner's full registered path separate from the mounts below it.
 * Neither a key nor a site attestation can select a reader or a URL. */
export function publicQuestion({ name, path, slot }: CheckedReceipt): Asked | undefined {
  if ("key" in name || "origin" in name || (slot && !isSlotName(slot)) ||
      path.length > 16 || !path.every(s => isLabel(s) && !isSlotName(s))) return;
  if ("handle" in name) {
    if (!isLabel(name.handle) || name.handle.length < 3) return;
    return { root: { handle: name.handle }, path, slot };
  }
  if (!/^[0-9a-f]{64}$/.test(name.owner) || name.path.length > 255 || !name.path.split("/").every(isLabel)) return;
  return { root: { owner: name.owner, path: name.path }, path, slot };
}

export function receiptBatch(bytes: Uint8Array): number {
  if (bytes.length < 48 || bytes.length > 24 << 20) throw new Error("This is not a receipt of a look-up.");
  const seq = Number(new DataView(bytes.buffer, bytes.byteOffset).getBigUint64(40, true));
  if (!Number.isSafeInteger(seq)) throw new Error("The receipt batch is out of range.");
  return seq;
}

type Reader = Pick<Session, "checkReceipt">;
type Ledger = Pick<Chain, "network" | "url" | "batch" | "light" | "link" | "status">;

/** The signed header names the vault. The receipt names the step ledger.
 * Capture this visit before any await, including a slow receipt check. */
export async function checkNameReceipt(chain: Ledger, reader: Reader, bytes: Uint8Array, active: () => boolean) {
  const network = chain.network(), url = chain.url(), seq = receiptBatch(bytes);
  if (!network) throw new Error("Wait for the network before checking a receipt.");
  const { vault, instance, anchor, sequencer } = network;
  const valid = () => active() && chain.network() === network && chain.url() === url &&
    network.vault === vault && network.instance === instance && network.anchor === anchor && network.sequencer === sequencer;
  if (!valid()) throw new Error("Open this receipt on its original network.");
  const batch = await chain.batch(seq);
  if (!valid() || batch.header.instance !== network.vault || batch.seq !== seq || batch.header.seq !== BigInt(seq))
    throw new Error("The batch is from another network or visit.");
  const of = await reader.checkReceipt(batch.raw.header_hex, bytes);
  if (!valid() || of.instance !== network.instance || of.batch !== String(seq) || of.header !== batch.digest ||
      of.state !== batch.header.postState.slice(0, 64)) throw new Error("The receipt does not match this batch and network.");
  return { network, url, seq, of, valid, header: batch.raw.header_hex, state: batch.header.postState };
}
export type Reading = Awaited<ReturnType<typeof checkNameReceipt>>;

function tip(chain: Ledger, then: Reading) {
  const head = chain.light(), status = chain.status();
  if (!then.valid() || chain.link().is !== "up" || !head || "error" in head ||
      settlementMethod(then.network, status) !== "proof")
    throw new Error("Wait for a checked batch on this proof network and try again.");
  return { head, floor: Math.max(then.seq, Number(head.seq), status?.certified_seq ?? 0) };
}

/** Check again after every asynchronous stage, including the settlement read.
 * A certified result can be ahead of the page's last poll, never behind it. */
export function current(chain: Ledger, then: Reading, now: Reading) {
  const { head, floor } = tip(chain, then);
  if (!now.valid() || !Number.isSafeInteger(floor) || now.seq < floor ||
      (now.seq === Number(head.seq) && now.state !== head.postState) ||
      (then.seq === now.seq && then.of.header !== now.of.header))
    throw new Error("The directory and the checked ledger have moved apart. Look up the name again.");
}

export async function lookAgain(chain: Ledger, reader: Reader, then: Reading, signal: AbortSignal): Promise<Reading> {
  const what = publicQuestion(then.of);
  if (!what || signal.aborted) throw new Error("A current lookup needs a public name.");
  const start = tip(chain, then);
  // No custody, saved book, alias, contact updates or reuse of an earlier lookup.
  const guest = openDirectory({ network: then.network });
  signal.addEventListener("abort", guest.close, { once: true });
  try {
    const { result } = await guest.call({ op: { kind: "walk", what } });
    const shown = result.kind === "Ended" ? result.receipt : result.kind === "Lookup" ? result.of?.receipt : undefined;
    if (!shown || !then.valid() || signal.aborted) throw new Error("No current receipt could be checked.");
    const seq = receiptBatch(shown.bytes);
    if (shown.batch !== String(seq) || seq < Math.max(start.floor, tip(chain, then).floor)) throw new Error("The directory is behind the checked ledger. Try again.");
    const now = await checkNameReceipt(chain, reader, shown.bytes, () => !signal.aborted && then.valid());
    current(chain, then, now);
    if ((seq === Number(start.head.seq) && now.state !== start.head.postState) ||
        JSON.stringify(what) !== JSON.stringify(publicQuestion(now.of)))
      throw new Error("The directory answered for another name, path, slot or batch.");
    return now;
  } finally {
    signal.removeEventListener("abort", guest.close);
    if (!guest.closed()) guest.close();
  }
}

// Slots and mount descriptions are flat records. Compare their complete fields,
// independent of JSON property order, including verifier, pool and operation masks.
const fields = (value: object) => JSON.stringify(Object.entries(value).sort(([a], [b]) => a < b ? -1 : a > b ? 1 : 0));
const slots = (list: Slot[]) => JSON.stringify(list.map(fields).sort());
// "allowed" is computed by the walk and can change even if this record did not.
const written = (list: Slot[]) => JSON.stringify(list.map(({ allowed: _, ...s }) => fields(s)).sort());

/** A named slot resolves only through end. A record lookup shows every
 * permitted destination. Never substitute a blocked slot from place.slots. */
export function destinations(r: CheckedReceipt) {
  if (!r.place) return [];
  if (!r.slot) return r.place.slots.filter(s => s.allowed !== "0");
  return r.end && r.end.allowed !== "0" ? [r.end] : [];
}

/** Return to the original account without following a name that may have
 * changed. Only a checked, successful public /agent lookup selects it.
 * This is an address to inspect, never authority to send another letter. */
export function receiptAgent(r: CheckedReceipt): string | undefined {
  if (!publicQuestion(r) || r.slot !== "agent" || r.ended || r.end?.slot !== "agent") return;
  const end = r.end;
  if (!/^[0-9a-f]{64}$/.test(end.agent) || !/^[1-9][0-9]*$/.test(end.allowed)) return;
  if (r.place?.slots.some(s => s.slot === "agent" && fields(s) === fields(end))) return end.agent;
}

export function compareNames(before: CheckedReceipt, after: CheckedReceipt) {
  const a = before.place, b = after.place, changes: string[] = [];
  const prior = destinations(before), next = destinations(after);
  const had = prior.length > 0, has = next.length > 0;
  const mounts = before.path.length > 0 && a && b
    ? before.mounts?.length === before.path.length && after.mounts?.length === after.path.length ? "checked" : "unavailable"
    : "none";
  if (a && b) {
    if (a.owner !== b.owner) changes.push("The owner changed.");
    if (a.key !== b.key || a.mode !== b.mode || a.sequence !== b.sequence || a.expiry !== b.expiry || written(a.slots) !== written(b.slots))
      changes.push("The record changed.");
    if (a.authority !== b.authority) changes.push("The rights granted through this path changed.");
    if (mounts === "checked") before.mounts!.forEach((old, i) => {
      const now = after.mounts![i]!;
      if (fields(old) !== fields(now)) changes.push("The delegation at /" + old.segment + " changed.");
    });
    const agent = (list: Slot[]) => list.find(s => s.slot === "agent");
    const old = agent(prior), now = agent(next);
    if (old && now) {
      if (old.agent !== now.agent) changes.push("The agent address changed.");
      if (old.verifier !== now.verifier) changes.push("The agent verifier changed.");
      if (old.operations !== now.operations || old.allowed !== now.allowed) changes.push("The agent permissions changed.");
    } else if (old || now) changes.push(old ? "The agent is no longer available." : "An agent is now available.");
    if (had && has && slots(prior) !== slots(next)) changes.push("The destination or its permissions changed.");
  }
  const kind = !has ? had ? "lost" : "absent" : !had ? "found" : changes.length ? "changed" : "same";
  return { kind, changes, mounts } as const;
}
