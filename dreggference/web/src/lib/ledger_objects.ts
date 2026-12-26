// SPDX-License-Identifier: AGPL-3.0-or-later
import { turboshake256 } from "@noble/hashes/sha3-addons.js";
import { concat, hex, unhex } from "../../wallet-ext/src/wire.ts";
import { address, bytes, type Draft } from "./protocol_actions.ts";

// digest50_framed, book::circuit_of and VkDesc::Vault. An escape tagged
// TREASURY is available for every key and does not identify a treasury.
function digest(label: string, ...parts: Uint8Array[]) {
  const framed = [new TextEncoder().encode(label), ...parts].flatMap(b => {
    const length = new Uint8Array(8);
    new DataView(length.buffer).setBigUint64(0, BigInt(b.length), true);
    return [length, b];
  });
  return hex(turboshake256(concat(framed), { D: 0x1f, dkLen: 50 }));
}
export function vaultDescriptor(d: Draft) {
  const code = bytes(d.next_circuit_code_hex ?? d.circuit_code_hex, "Circuit");
  const circuit = digest("panzk.vk-refine.circuit", unhex(code));
  return "02" + bytes(d.next_floor_hex ?? d.floor_hex, "Floor", 50) + circuit + bytes(d.owner_pubkey_hex, "Owner key", 32);
}
export type Treasury = { address: string; descriptor: string; key: string; owner: string; floor: string; circuit: string };
export function recognizeTreasury(at: string, desc: string, rule: { key: string; floor: string | null } | null): Treasury {
  const descriptor = bytes(desc, "Vault descriptor", 133);
  const floor = descriptor.slice(2, 102), circuit = descriptor.slice(102, 202), owner = descriptor.slice(202);
  const key = digest("solana-squared.vk.vault/v1", unhex(floor), unhex(circuit), unhex(owner)).slice(0, 64);
  if (!descriptor.startsWith("02") || key !== rule?.key || floor.slice(0, 64) !== rule.floor)
    throw new Error("The descriptor does not match this account’s active key and floor.");
  return { address: address(at), descriptor, key, owner, floor, circuit };
}

export function ledgerPath(input: string) {
  const parts = input.trim().split("/");
  if (parts.length > 3) throw new Error("Use at most three ledger addresses, starting from the parent.");
  return "/ledger/" + parts.map(x => address(x, "Ledger")).join("/");
}
export function childPath(n: string) {
  if (!/^[0-3]$/.test(n)) throw new Error("Enter a child number from 0 to 3.");
  return "/child/" + n;
}

// child::Kept::told and below::Told::json. The numbered children run
// messages. The ledgers identified by path have their own nested accounts.
export type LedgerRow = { address: string; lamports: string; number: string | null } & (
  { ledger: boolean; key: string | null } | { owner_hex: string | null; data_hex: string | null });
export type Ledger = { address: string; lamports: string; batches: string; commitment: string; accounts: LedgerRow[]; state_hex: string; instance?: string; code?: string };
export function readLedger(path: string, v: Ledger, expected?: string) {
  const nested = path.startsWith("/ledger/");
  const key = (s: string) => typeof s === "string" && /^[0-9a-f]{64}$/.test(s);
  const amount = (s: string) => typeof s === "string" && /^\d{1,20}$/.test(s) && BigInt(s) < 1n << 64n;
  const blob = (s: string) => typeof s === "string" && s.length % 2 === 0 && !/[^0-9a-f]/.test(s);
  if (!v || !key(v.address) || expected && v.address !== expected || nested && (path.split("/").at(-1) !== v.address || !key(v.instance!) || !key(v.code!)))
    throw new Error("The node returned a different ledger.");
  if (!amount(v.lamports) || !amount(v.batches) || !blob(v.commitment) || v.commitment.length !== 100 || !v.state_hex || !blob(v.state_hex) ||
    !Array.isArray(v.accounts) || !v.accounts.every(a => a && key(a.address) && amount(a.lamports) && (a.number === null || amount(a.number)) &&
      (nested ? "ledger" in a && typeof a.ledger === "boolean" && (a.key === null || key(a.key)) :
        "owner_hex" in a && (a.owner_hex === null || key(a.owner_hex)) && (a.data_hex === null || blob(a.data_hex)))))
    throw new Error("The node returned incomplete ledger data.");
  return v;
}
