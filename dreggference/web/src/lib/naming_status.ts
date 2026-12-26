// SPDX-License-Identifier: AGPL-3.0-or-later
// book::names_of and names::published_in. Use only the data covered by
// chain.batch(), never the node's separate JSON list of accounts.
// Extract outcomes only. The ledger validates directory entries and doors.
import { LENGTH } from "../../wallet-ext/src/tape.ts";
import { Reader, hex, unhex } from "../../wallet-ext/src/wire.ts";

const EMPTY = "9fa6220aaa4d0d8dcea93ff9a95d22d25a51df1043a463297fe1c0f7c4b32561";
const ENTRY = 8 + 50 + 32 + 32 + 8 + 8 + 24 + 32 + 2048;
const LETTER = 1568 + 16 + 64;
const outcomes = ["Registered or updated", "Incomplete at expiry", "Malformed upload", "Proof refused",
  "Already taken", "Owner mismatch or missing name", "Stale record", "Fee spent", "Refused"];

export function registrations(data: string) {
  data = data.toLowerCase();
  const bytes = unhex(data), v = new DataView(bytes.buffer);
  const word = (i: number) => v.getBigUint64(i * 8, true);
  const root = (i: number) => hex(bytes.subarray(i * 8, i * 8 + 32));
  const changed = new Set<string>();
  let gone = false, end = bytes.length / 8, t = 20;
  for (;;) {
    const tag = Number(word(t)), i = t + 4;
    if (tag === 3) { t = i; break; }
    const length = LENGTH[tag];
    if (length === undefined) throw new Error("Unknown batch item");
    if (tag === 7) {
      const now = root(i + 12);
      if (now === EMPTY) changed.delete(root(i));
      else if (now !== root(i + 4)) changed.add(root(i));
    }
    if (tag === 18) changed.add(root(i));
    if (tag === 9 && word(i + 13) === 2n) gone = true;
    t = i + length;
  }
  if (gone || changed.size) end -= Number(word(end - 1)) + 1;
  const results: { id: string; status: string }[] = [];
  if (end < t) throw new Error("Invalid batch account size");
  if (end < t + 2 || word(end - 2) !== 0x327269642d717373n) return results; // ssq-dir2
  const from = end - 2 - Number(word(end - 1));
  if (from < t) throw new Error("Invalid directory size");
  const r = new Reader(data.slice(from * 16, (end - 2) * 16));
  r.take(r.u32() * ENTRY);
  r.take(r.u32() * LETTER);
  const skipList = (limit: number) => {
    for (let n = r.u32(); n; n--) {
      const length = r.u32();
      if (length > limit) throw new Error("Oversized directory item");
      r.take(length);
    }
  };
  skipList(1 << 13); // pieces
  skipList(1 << 17); // door changes
  for (let n = r.u32(); n; n--) {
    const id = r.hex(32), status = outcomes[r.u8()];
    if (!status) throw new Error("Unknown forced registration outcome");
    results.push({ id, status });
  }
  if (r.left >= 8 && data.slice(from * 16 + r.at * 2, from * 16 + r.at * 2 + 16) === "4452474e414d3032") {
    r.take(8); // DRGNAM02
    skipList(1 << 20); // v2 transactions
  }
  if (r.left >= 32 || r.take(r.left).some(Boolean)) throw new Error("Unexpected bytes after directory outcomes");
  return results;
}
