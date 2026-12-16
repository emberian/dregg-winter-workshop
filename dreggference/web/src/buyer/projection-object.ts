import { sha256 } from "@noble/hashes/sha2.js";
import { bytesToHex as hex } from "../encoding";
import type { Inspectable } from "../image";
import { inspectProjection } from "./session";

// Offsets span the DPW execution receipt followed by the stream receipt.
// Keep the object independent of the unlocked console and its local journal.
export function projectionObject(
  receipt: ReturnType<typeof inspectProjection>, keys: Parameters<typeof inspectProjection>[3],
  position: number, groupId: string,
): Inspectable {
  const { channel, sequence, bytes } = receipt;
  const id = "projection/" + receipt.digest;
  const saved = hex(sha256(bytes));

  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.length);
  const root = (start: number) => hex(bytes.subarray(start, start + 32));
  const check = (): Inspectable => {
    const hash = hex(sha256(bytes));
    let signed = false;
    try {
      inspectProjection(bytes, channel, sequence, keys);
      signed = true;
    } catch { /* Surface the failed verification as an inspectable result. */ }
    const accepted = signed && hash === saved;
    return {
      id: "check/" + crypto.randomUUID(), kind: "Decision",
      title: "Projection " + position + (accepted ? " · accepted" : " · rejected"),
      source: "Checked on this device", state: accepted ? "accepted" : "rejected",
      refs: { subject: id }, fields: {
        "Ed448 signatures and worker pins": signed, "Exact saved bytes": hash === saved,
        "Saved SHA-256": saved, "Current SHA-256": hash,
        "ML-DSA signature": "Checked during purchase. Replay checks its pinned key and the saved bytes.",
      },
    };
  };
  return {
    id, kind: "Projection", title: "Signed projection " + position,
    source: "Worker signatures checked on this device",
    state: "accepted", bytes,
    refs: { authorization: groupId },
    fields: {
      channel: root(315), sequence: view.getBigUint64(420, true), slot: view.getBigUint64(428, true),
      matrix: view.getUint32(412, true), queryRoot: root(436), kskRoot: root(468),
      yRoot: root(500), bStarRoot: root(532), "SHA-256": saved, digest: receipt.digest,
    },
    layout: () => [
      { start: 0, end: 144, label: "Execution", detail: "Signed projection statement" },
      { start: 144, end: 201, label: "Worker key", detail: "Ed448" },
      { start: 201, end: 315, label: "Execution signature", detail: "Ed448" },
      { start: 315, end: 436, label: "Stream", detail: "Channel, worker, sequence, matrix and slot" },
      { start: 436, end: 468, label: "Query root", detail: root(436) },
      { start: 468, end: 500, label: "Key switching root", detail: root(468) },
      { start: 500, end: 532, label: "Y root", detail: root(500) },
      { start: 532, end: 564, label: "B* root", detail: root(532) },
      { start: 564, end: 604, label: "Stream suffix", detail: "Reserved word and ML-DSA key hash" },
      { start: 604, end: 718, label: "Stream signature", detail: "Ed448" },
      { start: 718, end: 2030, label: "Worker key", detail: "ML-DSA-44" },
      { start: 2030, end: 4450, label: "Stream signature", detail: "ML-DSA-44" },
    ],
    actions: [{ name: "Check signatures and saved hash", run: check }],
  };
}
