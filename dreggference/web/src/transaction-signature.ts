import { ed25519 } from "@noble/curves/ed25519.js";
import { base58ToBytes, u32le, u64le } from "./encoding";
import type { Tx } from "./coreceipt";

function check(ok: unknown, message: string): asserts ok {
  if (!ok) throw Error(message);
}
const natural = (n: number) => Number.isSafeInteger(n) && n >= 0;

// Check the signed message, including v0 lookup indices. Address resolution,
// execution, fees and finality are still observations supplied by RPC.
// Return decoded instruction data so proof recovery need not decode it twice.
export function checkSignatures(tx: Tx): Uint8Array[] {
  const { version } = tx as Tx & {version: unknown};
  check(version === "legacy" || version === 0 || version === 1, "Unsupported transaction message version.");
  const { signatures, message: m } = tx.transaction;
  const h = m.header as typeof m.header & {numReadonlySignedAccounts: number; numReadonlyUnsignedAccounts: number};
  const { recentBlockhash, addressTableLookups: lookups, transactionConfig: cfg } = m as typeof m & {
    recentBlockhash: string;
    addressTableLookups?: {accountKey: string; writableIndexes: number[]; readonlyIndexes: number[]}[];
    transactionConfig?: {
      priorityFee: number | null; computeUnitLimit: number | null;
      loadedAccountsDataSizeLimit: number | null; heapSize: number | null;
    };
  };
  const v1 = version === 1;
  const limit = v1 ? 4096 : 1232;
  const message: number[] = [];
  function byte(n: number) {
    check(natural(n) && n < 256, "Invalid transaction byte.");
    message.push(n);
  }
  function short(n: number) {
    check(natural(n) && n < limit, "Oversized transaction field.");
    if (n >= 128) { byte(n & 127 | 128); byte(n >> 7); }
    else byte(n);
  }
  function decode(s: string, length?: number) {
    check(typeof s === "string" && s.length <= (length ? length * 2 : v1 ? 5600 : 1800), "Oversized base58 field.");
    const b = s ? base58ToBytes(s) : new Uint8Array();
    check(length === undefined || b.length === length, "Invalid base58 field length.");
    return b;
  }
  function key(s: string) { message.push(...decode(s, 32)); }
  check(signatures.length > 0 && signatures.length === h.numRequiredSignatures &&
    signatures.length <= (v1 ? 12 : 19), "Signature count mismatch.");
  check(m.accountKeys.length <= (v1 ? 64 : 256) && m.instructions.length <= (v1 ? 64 : 400) &&
    (lookups?.length ?? 0) <= (version === 0 ? 35 : 0), "Invalid message counts.");
  const loaded = tx.meta.loadedAddresses;
  for (const k of ["writable", "readonly"] as const) {
    const count = lookups?.reduce((n, l) => n + l[`${k}Indexes`].length, 0) ?? 0;
    check(count === (loaded?.[k].length ?? 0), "Invalid lookup address count.");
  }
  if (version !== "legacy") byte(128 | version);
  byte(h.numRequiredSignatures); byte(h.numReadonlySignedAccounts); byte(h.numReadonlyUnsignedAccounts);
  if (v1) {
    // solana-message::versions::v1. All headers precede all payloads.
    check(cfg, "Missing V1 transaction config.");
    const values = [cfg.priorityFee, cfg.computeUnitLimit, cfg.loadedAccountsDataSizeLimit, cfg.heapSize];
    const mask = values.reduce<number>((n, x, i) => x == null ? n : n | (i ? 2 << i : 3), 0);
    message.push(...u32le(mask));
    key(recentBlockhash);
    byte(m.instructions.length); byte(m.accountKeys.length);
    m.accountKeys.forEach(key);
    values.forEach((x, i) => {
      if (x == null) return;
      check(natural(x), "Invalid V1 transaction config.");
      message.push(...(i ? u32le(x) : u64le(x)));
    });
  } else {
    short(m.accountKeys.length);
    m.accountKeys.forEach(key);
    key(recentBlockhash);
    short(m.instructions.length);
  }
  let remaining = limit - message.length;
  const data = m.instructions.map(ix => {
    const b = decode(ix.data);
    remaining -= b.length + ix.accounts.length;
    check(remaining >= 0, "Oversized transaction.");
    if (v1) {
      byte(ix.programIdIndex); byte(ix.accounts.length); byte(b.length & 255); byte(b.length >> 8);
    }
    return b;
  });
  m.instructions.forEach((ix, i) => {
    if (!v1) { byte(ix.programIdIndex); short(ix.accounts.length); }
    ix.accounts.forEach(byte);
    if (!v1) short(data[i]!.length);
    message.push(...data[i]!);
  });
  if (version === 0) {
    short(lookups?.length ?? 0);
    for (const row of lookups ?? []) {
      key(row.accountKey);
      short(row.writableIndexes.length); row.writableIndexes.forEach(byte);
      short(row.readonlyIndexes.length); row.readonlyIndexes.forEach(byte);
    }
  }
  const bytes = Uint8Array.from(message);
  check(bytes.length + signatures.length * 64 + (v1 ? 0 : 1) <= limit &&
    signatures.every((s, i) => ed25519.verify(decode(s, 64), bytes, decode(m.accountKeys[i]!, 32), { zip215:false })),
    "Invalid Solana transaction signature.");
  return data;
}
