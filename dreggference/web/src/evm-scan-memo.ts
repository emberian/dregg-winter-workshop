// Ethereum-only opt-in delivery. Keep the existing uniform outer memo so
// the S03 circuit and router bind the exact transmitted bytes unchanged.
import { turboshake256 } from "@noble/hashes/sha3-addons.js";
import { concatBytes, textBytes } from "./encoding";
import type { WalletDescriptor } from "./vault";

export const SCAN_ADDRESS = "dreggfi5-scan:";
const outer = textBytes("DRGUMEM1");
const standard = textBytes("DRGDISC2");
const trial = textBytes("DRGSCAN1");
const domain = textBytes("DRGPOOL5/DISCOVER-HINT/v2");
const slots = [8, 8 + 2126, 8 + 2*2126];
const starts = (data: Uint8Array, pos: number, tag: Uint8Array) =>
  tag.every((b, i) => data[pos + i] === b);

function hint(memo: Uint8Array, at: number, id: Uint8Array) {
  if (id.length !== 32) throw new Error("Invalid wallet directory ID");
  const kem = memo.subarray(at + 10, at + 10 + 1568);
  return turboshake256(concatBytes(domain, id, kem), { dkLen: 2, D: 0x1f });
}

export function isScanMemo(memo: Uint8Array) {
  return memo.length === 6386 && starts(memo, 0, outer) && starts(memo, 8, trial);
}

/** At send time, verify that all three locally derived hints exactly match
 * the custody implementation, including the shuffled recipient order. */
export function encodeScanMemo(sealed: Uint8Array, keys: [WalletDescriptor, WalletDescriptor, WalletDescriptor]) {
  if (sealed.length !== 6386 || !starts(sealed, 0, outer)) throw new Error("Invalid sealed memo");
  const wire = new Uint8Array(sealed);
  for (const [i, at] of slots.entries()) {
    if (!starts(sealed, at, standard) || !starts(sealed, at + 8, hint(sealed, at, keys[i]!.dirId)))
      throw new Error("Sealed memo does not match the delivery keys");
    wire.set(trial, at);
    wire.fill(0, at + 8, at + 10);
  }
  return wire;
}

/** Reconstruct a private candidate for the existing custody decoder. Only
 * the correct recipient can authenticate and open the encrypted payload.
 * Never hash this candidate as the public proof memo. */
export function scanCandidate(wire: Uint8Array, directory: Uint8Array) {
  if (!isScanMemo(wire)) throw new Error("Invalid EVM memo");
  const local = new Uint8Array(wire);
  for (const at of slots) {
    if (!starts(wire, at, trial) || wire[at + 8] !== 0 || wire[at + 9] !== 0)
      throw new Error("Invalid EVM memo");
    local.set(standard, at);
    local.set(hint(wire, at, directory), at + 8);
  }
  return local;
}
