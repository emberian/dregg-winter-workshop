// SPDX-License-Identifier: AGPL-3.0-or-later
// Solana programs on the ledger: what one costs, and the message by which somebody calls one (`panzk_zkvm::solana_squared::{deployed, evidence::message}`).
import { address32, concat, unhex } from "./wire.ts";
import type { Network } from "./wallet.ts";

/** A direct deposit moves a whole Solana account. Without a program
 * chain the ledger returns it, even when the manifest names its mint.
 * Custody token balances use a separate instruction. */
export function acceptsTokenAccounts(n: Network): boolean {
  return n.escape?.direct === true && !!n.solana && n.programs.length > 0;
}

/** Lamports that a file of `bytes` costs (`dsig_solana_wire::deployed::price`). */
export const programPrice = (bytes: number): bigint => (128n + BigInt(bytes)) * 6_960n;
/** The longest file that a ledger takes. */
export const MOST_PROGRAM = 1 << 20;

/** An account of an instruction, by its address in hex. */
export type CallAccount = { address: string; signer: boolean; writable: boolean };

const SYSTEM = "00".repeat(32);

/** An address in base58 or hex, in hex. */
export function addressOf(text: string): string {
  const s = text.trim();
  return /^[0-9a-fA-F]{64}$/.test(s) ? s.toLowerCase() : address32(s);
}

/** One account a line, in the instruction's order: an address, `payer` or `system`, and after it `:w` where the program may write to it, `:s` where it signs, `:ws` for both. */
export function readAccounts(text: string, payer: string): CallAccount[] {
  return text.split(/[\n,]/).map(l => l.trim()).filter(Boolean).map(line => {
    const [name = "", flags = "", ...rest] = line.split(":");
    if (rest.length || !["", "w", "s", "ws", "sw"].includes(flags)) throw new Error(`${line}: after the address goes :w, :s or :ws.`);
    const address = name === "payer" ? payer : name === "system" ? SYSTEM : addressOf(name);
    if (flags.includes("s") && address !== payer) throw new Error("Only your own address signs here. A call that others sign too is made with the command line.");
    return { address, signer: flags.includes("s"), writable: flags.includes("w") };
  });
}

/** Bytes as hex, or as text between double quotes. */
export function readData(text: string): Uint8Array {
  const s = text.trim();
  if (/^".*"$/s.test(s)) return new TextEncoder().encode(s.slice(1, -1));
  const h = s.replace(/^0x/, "").replace(/\s+/g, "");
  if (h.length % 2 || /[^0-9a-fA-F]/.test(h)) throw new Error("The data is whole bytes in hex, or text between double quotes.");
  return unhex(h.toLowerCase());
}

function count(n: number): Uint8Array {
  if (n >= 1 << 14) throw new Error("A list that is too long for a message.");
  return new Uint8Array(n < 0x80 ? [n] : [n & 0x7f | 0x80, n >> 7]);
}

/** The legacy message of one instruction, which `payer` signs first. Its lifetime is of the ledger's chain and `nonce`, so no other ledger and no Solana takes it. */
export function callMessage(chain: string, nonce: Uint8Array, payer: string, program: string, accounts: readonly CallAccount[], data: Uint8Array): Uint8Array<ArrayBuffer> {
  if (nonce.length !== 8) throw new Error("A nonce is eight bytes.");
  const keys = [{ address: payer, signer: true, writable: true }];
  for (const a of [...accounts, { address: program, signer: false, writable: false }]) {
    const k = keys.find(k => k.address === a.address);
    if (k) { k.signer ||= a.signer; k.writable ||= a.writable; } else keys.push({ ...a });
  }
  // Signers first, and the writable ones first among each. The payer is both, and stays at the head.
  const rank = (k: CallAccount) => (k.signer ? 0 : 2) + (k.writable ? 0 : 1);
  keys.sort((a, b) => rank(a) - rank(b));
  const at = (address: string) => keys.findIndex(k => k.address === address), many = (f: (k: CallAccount) => boolean) => keys.filter(f).length;
  if (keys.length > 127) throw new Error("A message names 127 accounts at most.");
  return concat([
    new Uint8Array([many(k => k.signer), many(k => k.signer && !k.writable), many(k => !k.signer && !k.writable)]),
    count(keys.length), ...keys.map(k => unhex(k.address)), unhex(chain).slice(0, 24), nonce,
    count(1), new Uint8Array([at(program)]), count(accounts.length), new Uint8Array(accounts.map(a => at(a.address))), count(data.length), data,
  ]);
}
