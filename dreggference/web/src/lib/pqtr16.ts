// SPDX-License-Identifier: AGPL-3.0-or-later
// The fifteen public words of an anonymous guardian recovery: the guardian policy root and the charter digest, each
// fifty bytes padded with zeros to seven words, and the recovery lane. The proof (SLP1) is all that goes on the wire.
import { hex } from "../../wallet-ext/src/wire.ts";

export function pqtr16(b: Uint8Array) {
  if (b.length !== 120) throw new Error("PQTR16 public word width != 15");
  for (const at of [50, 106]) if (b.subarray(at, at + 6).some(Boolean))
    throw new Error("Nonzero digest50 padding at word " + (at < 56 ? 6 : 13));
  const lane = new DataView(b.buffer, b.byteOffset, b.length).getBigUint64(112, true);
  return { guardianPolicyRoot: hex(b.subarray(0, 50)), charterDigest: hex(b.subarray(56, 106)), lane };
}
