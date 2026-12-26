// SPDX-License-Identifier: AGPL-3.0-or-later
// Wire readers for Followed::write, AutopoieticLeg::to_bytes and the public
// prefix of WalletAuthority's anonymous recovery statement. No proof is verified here.
import { Reader } from "../../wallet-ext/src/wire.ts";

function check(valid: boolean) {
  if (!valid) throw new Error("Inconsistent snapshot or unsupported wire version.");
}
function flag(r: Reader) {
  const b = r.u8();
  check(b <= 1);
  return b === 1;
}
function list<T>(r: Reader, max: number, read: () => T) {
  const n = r.u32();
  check(n <= max && n <= r.left);
  return Array.from({ length: n }, read);
}
const blob = (r: Reader) => new Reader(r.hex(r.u32()));
const wide = (r: Reader) => r.u64() + (r.u64() << 64n);

export type ChainHead = { kind: "EVM" | "Solana"; chain: string; height: bigint | null; count: number };
export function followedHeads(view: { followed_hex: string }): ChainHead[] {
  const r = new Reader(view.followed_hex);
  const evm = list<ChainHead>(r, r.left, () => {
    const chain = String(r.u64()), blocks = blob(r), count = blocks.u32();
    check(blocks.left === count * 72);
    let height: bigint | null = null;
    for (let i = 0; i < count; i++) {
      const h = blocks.u64();
      check(height === null || h > height);
      height = h;
      blocks.take(64); // block hash and state root
    }
    r.take(40 * r.u32()); // older anchors
    if (flag(r)) {
      r.take(8 + 48 * 513);
      if (flag(r)) r.take(48 * 513);
    }
    return { kind: "EVM", chain, count, height };
  });
  const solana = list<ChainHead>(r, r.left, () => {
    const chain = r.hex(32), slots = blob(r), count = slots.u32();
    let height: bigint | null = null;
    for (let i = 0; i < count; i++) {
      const slot = blob(slots);
      check(slot.hex(8) === "534f4c414e434832"); // SOLANCH2
      const h = slot.u64();
      check(height === null || h === height + 1n);
      height = h;
      slot.take(32); // bank hash, followed by the proof material
    }
    check(!slots.left);
    return { kind: "Solana", chain, count, height };
  });
  check(!r.left);
  return [...evm, ...solana];
}

function feed(r: Reader) {
  switch (r.u8()) {
    case 0: {
      const chain = r.hex(32), account = r.hex(32);
      r.u8();
      r.take(r.u8());
      return { kind: "Ledger", chain, account };
    }
    case 1: return { kind: "Solana", chain: r.hex(32), account: r.hex(32), offset: r.u32() };
    case 2: return { kind: "EVM", chain: String(r.u64()), account: r.hex(20), slot: r.hex(32) };
    default: throw new Error("Unknown feed.");
  }
}
function venueKey(k: Reader) {
  const base = k.u64(), lotSize = k.u64(), quote = k.u64(), reward = k.u64();
  const prices = list(k, 512, () => k.u64());
  check(base !== quote && lotSize > 0n && prices.length > 0 && prices.every((v, i) => v > 0n && (!i || prices[i - 1]! <= v)));
  k.take(16); // dispersion rates
  if (flag(k)) {
    const claims = list(k, 32, () => k.u64());
    list(k, 512, () => { check(k.u32() === claims.length); k.take(8 * claims.length); });
    k.u64();
  }
  const compileBps = k.u64(), keeperBps = k.u64(), lpBps = 10_000n - compileBps - keeperBps;
  const reserveFloor = k.u64(), epochCap = k.u64(), epochSlots = k.u64(), target = k.u64(), perSlot = k.u64();
  check(lpBps >= 0n && epochSlots > 0n);
  const feeds = list(k, 8, () => ({
    ...feed(k), grace: k.u64(), perSlot: k.u64(), cap: k.u64(), slotsPerBlock: k.u64(), fromBlock: k.u64(),
  }));
  // Keeper curve, two addresses, nine kernel words, kernel digest and three founding words.
  k.take(24 + 64 + 72 + 50 + 24);
  check(!k.left && feeds.every(f => f.slotsPerBlock > 0n));
  return { base, lotSize, quote, reward, prices, compileBps, keeperBps, lpBps, reserveFloor, epochCap, epochSlots, target, perSlot, feeds };
}

/** Read only the terms and pre-move books in an exported venue leg. /chains alone
 * does not say which venues pay to follow those chains, or how much they pay. */
export function venueSnapshot(legHex: string) {
  const r = new Reader(legHex), key = venueKey(blob(r));
  const cursor = r.u64(), sold = r.u64(), baseLots = r.u64(), quote = r.u64();
  check(cursor <= key.prices.length);
  if (flag(r)) { r.take(16); list(r, 32, () => r.u64()); }
  const cohorts = list(r, 1024, () => ({ epoch: r.u64(), feeStart: wide(r), incStart: wide(r), shares: r.u64() }));
  const depth = cohorts.reduce((s, c) => s + c.shares, 0n);
  const vault = { cursor, sold, baseLots, quote, depth, cohorts, cumFee: wide(r), cumInc: wide(r), feePot: r.u64(), incPot: r.u64() };
  const gauge = { endowment: r.u64(), principal: r.u64(), bounty: r.u64(), keeperPot: r.u64(),
    epoch: r.u64(), spent: r.u64(), lastSlot: r.u64(), lastBatch: r.u64() };
  const heads = list(r, 8, () => ({ block: r.u64(), clock: r.u64(), value: r.hex(32) }));
  check(heads.length === key.feeds.length);
  r.take(r.u32()); r.take(r.u32()); // kernel and run
  check(r.u8() <= 7);
  return { key, vault, gauge, heads };
}
export type AutopoieticVenue = ReturnType<typeof venueSnapshot>;
const min = (a: bigint, b: bigint) => a < b ? a : b;
const sub = (a: bigint, b: bigint) => a > b ? a - b : 0n;
/** AutopoieticVenue::quote, before any move. This caps the quote for a full refresh. */
export function gaugeAt({ key, gauge, heads, vault }: AutopoieticVenue, slot: bigint) {
  if (slot < gauge.lastSlot) throw new Error("The venue snapshot is ahead of this node.");
  const room = min(sub(key.epochCap, gauge.spent), sub(gauge.endowment, key.reserveFloor));
  const liquidity = key.target ? min(room, key.perSlot * sub(key.target, vault.depth) / key.target) : 0n;
  const feeds = key.feeds.map((f, i) => {
    const h = heads[i]!, stale = sub(slot, h.clock);
    return { ...f, ...h, stale, bounty: min(room, min(f.cap, f.perSlot * sub(stale, f.grace))) };
  });
  return { room, liquidity, feeds };
}

/** Only the public fields of AnonymousRecoveryStatement, in Wire::list order.
 * Reject trailing data so a recovery witness can never be included by accident. */
export function recoveryStatement(input: string) {
  const r = new Reader(input), charterDigest = r.hex(50), guardianPolicyRoot = r.hex(50), attempt = r.u64(), n = r.u64();
  check(n > 0n && n <= 16n && BigInt(r.left) === 32n * n);
  const nullifiers = Array.from({ length: Number(n) }, () => r.hex(32));
  if (new Set(nullifiers).size !== nullifiers.length) throw new Error("Duplicate guardian nullifier.");
  return { charterDigest, guardianPolicyRoot, attempt, nullifiers };
}
