// SPDX-License-Identifier: AGPL-3.0-or-later
// Solana transactions as the wallet reads them before it signs: legacy and version 0.
import { base58 } from "./base58.ts";

export type Instruction = { program: string | undefined; accounts: number[]; data: Uint8Array };
export type Message = { version: "legacy" | 0; signers: string[]; keys: string[]; instructions: Instruction[] };

class Reader {
  at = 0;
  constructor(readonly b: Uint8Array) {}
  u8(): number {
    const v = this.b[this.at++];
    if (v === undefined) throw new Error("Truncated transaction.");
    return v;
  }
  take(n: number): Uint8Array {
    if (this.at + n > this.b.length) throw new Error("Truncated transaction.");
    return this.b.slice(this.at, this.at += n);
  }
  /** Solana's compact u16, in its one shortest form. */
  len(): number {
    let v = 0;
    for (let i = 0; i < 3; i++) {
      const byte = this.u8();
      v |= (byte & 0x7f) << (7 * i);
      if (!(byte & 0x80)) {
        if ((i && !byte) || v > 0xffff) break;
        return v;
      }
    }
    throw new Error("Malformed length.");
  }
  end() { if (this.at !== this.b.length) throw new Error("Trailing bytes."); }
}

/** The message `b` is, whole; throws when it is not one. */
export function parseMessage(b: Uint8Array): Message {
  const r = new Reader(b);
  const prefix = b[0] ?? 0;
  if (prefix & 0x80 && r.u8() !== 0x80) throw new Error("Unsupported transaction version.");
  const [signatures, readonlySigned, readonlyUnsigned] = [r.u8(), r.u8(), r.u8()];
  const keys = Array.from({ length: r.len() }, () => base58(r.take(32)));
  if (!signatures || readonlySigned >= signatures || signatures + readonlyUnsigned > keys.length) throw new Error("Malformed header.");
  r.take(32);
  const instructions = Array.from({ length: r.len() }, () => ({ program: keys[r.u8()], accounts: [...r.take(r.len())], data: r.take(r.len()) }));
  if (prefix & 0x80) for (let n = r.len(); n; n--) { r.take(32); r.take(r.len()); r.take(r.len()); }
  r.end();
  return { version: prefix & 0x80 ? 0 : "legacy", signers: keys.slice(0, signatures), keys, instructions };
}

export function isTransactionMessage(b: Uint8Array): boolean {
  try { parseMessage(b); return true; } catch { return false; }
}

/** A serialized transaction, taken apart: its message and where each signature goes. */
export function parseTransaction(b: Uint8Array): { message: Message; signed: Uint8Array; signaturesAt: number } {
  const r = new Reader(b), n = r.len(), signaturesAt = r.at;
  r.take(64 * n);
  const signed = b.slice(r.at), message = parseMessage(signed);
  if (message.signers.length !== n) throw new Error("Wrong number of signatures.");
  return { message, signed, signaturesAt };
}

const SYSTEM = "1".repeat(32);
/** Lines for the approval window. Whatever is not decoded is shown as undecoded. */
export function describe(m: Message): string[] {
  return ["Fee payer " + m.signers[0], ...m.instructions.map(ix => {
    const view = new DataView(ix.data.buffer, ix.data.byteOffset, ix.data.length);
    if (ix.program === SYSTEM && ix.data.length === 12 && view.getUint32(0, true) === 2) {
      const lamports = view.getBigUint64(4, true), name = (i: number) => m.keys[ix.accounts[i] ?? -1] ?? "an account from a lookup table";
      return `Transfer ${lamports} lamports from ${name(0)} to ${name(1)}`;
    }
    return `Call ${ix.program ?? "a program from a lookup table"} with ${ix.data.length} bytes (not decoded)`;
  })];
}
