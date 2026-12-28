// SPDX-License-Identifier: AGPL-3.0-or-later
/** What `agent_create` takes of an agent with a brain, in the bytes of Rust `agent::{Terms, Mind}::to_bytes`. */

import { type Draft, bytes, prepare } from "./protocol_actions.ts";
import { settlementMethod } from "../../wallet-ext/src/readiness.ts";

export type AssetCapInput = { asset: bigint; reserve: bigint; epochCap: bigint };

/** Encode `u64` little-endian hex (16 hex chars). */
export function u64LeHex(n: bigint): string {
  if (n < 0n || n > 0xffff_ffff_ffff_ffffn) throw new Error("Value out of u64 range.");
  let out = "", v = n;
  for (let i = 0; i < 8; i++) {
    out += Number(v & 0xffn).toString(16).padStart(2, "0");
    v >>= 8n;
  }
  return out;
}

/** Encode `Mind::Vk(wide(&pin32))` with zero high 144 bits (`hi = 0`). */
export function encodeMindVkHex(pin32Hex: string): string {
  const clean = pin32Hex.trim().toLowerCase().replace(/^0x/, "");
  if (!/^(?!0{64}$)[0-9a-f]{64}$/.test(clean)) {
    throw new Error("Descriptor pin must be 32 bytes (64 hex characters).");
  }
  return u64LeHex(1n) + clean + "00".repeat(18);
}

/** `Terms` with no promises and no price for a brain. */
export function encodeBrainTermsHex(p: {
  least: bigint;
  reserve: bigint;
  epochCap: bigint;
  epochSlots: bigint;
  bounty: bigint;
  room: bigint;
  words: bigint;
  lapse: bigint;
  delay: bigint;
  assetCaps: readonly AssetCapInput[];
  beacon: { depth: number | string; roots: readonly string[] };
}): string {
  if (!p.beacon.roots.length || !p.beacon.roots.every(r => /^[0-9a-f]{64}$/.test(r))) throw new Error("The network's beacon has no roots.");
  const limit = 1n << 62n;
  if ([p.least, p.reserve, p.epochCap, p.bounty].some(n => n < 0n || n >= limit)
      || !p.epochSlots || p.room > 8n || p.words > 16n || p.lapse < 16n || p.lapse > 1n << 32n || p.delay > 1n << 32n
      || p.assetCaps.length > 8 || p.assetCaps.some(c => c.asset === 0n || c.reserve >= limit || c.epochCap >= limit)
      || p.beacon.roots.length > 8 || BigInt(p.beacon.depth) < 1n || BigInt(p.beacon.depth) > 24n) {
    throw new Error("The terms exceed the rebalancer’s proof limits.");
  }
  const caps = u64LeHex(BigInt(p.assetCaps.length))
    + p.assetCaps.map(c => u64LeHex(c.asset) + u64LeHex(c.reserve) + u64LeHex(c.epochCap)).join("");
  return u64LeHex(p.least) + u64LeHex(p.reserve) + u64LeHex(p.epochCap) + u64LeHex(p.epochSlots)
    + u64LeHex(p.bounty) + u64LeHex(p.room) + u64LeHex(p.words) + u64LeHex(p.lapse) + u64LeHex(p.delay)
    + caps + u64LeHex(0n) + u64LeHex(0n) + u64LeHex(BigInt(p.beacon.depth)) + u64LeHex(BigInt(p.beacon.roots.length)) + p.beacon.roots.join("");
}

/** Parse comma- or newline-separated `asset:reserve:epoch_cap` non-native asset caps. */
export function parseAssetCaps(raw: string): AssetCapInput[] {
  const entries = raw.split(/[\n,]+/).map(s => s.trim()).filter(Boolean);
  return entries.map(entry => {
    const parts = entry.split(":").map(s => s.trim());
    if (parts.length !== 3 || !parts.every(x => /^\d+$/.test(x))) {
      throw new Error(`Invalid asset cap "${entry}". Expected asset:reserve:epoch_cap.`);
    }
    const [asset, reserve, epochCap] = parts.map(BigInt) as [bigint, bigint, bigint];
    if (asset === 0n) throw new Error("Asset 0 is native SOL; use the SOL reserve and cap fields.");
    return { asset, reserve, epochCap };
  });
}

/** An installed rebalancer needs both proof shapes and its own descriptor pin.
 * The caller also checks the beacon, the live connection and the per-account policy. */
export function rebalancerPin(raw: Record<string, unknown>): string | undefined {
  const { agentShape, agentBrainShape, agentBrainPin } = raw;
  const key = (v: unknown): v is string => typeof v === "string" && /^(?!0{64}$)[0-9a-f]{64}$/.test(v);
  if (settlementMethod(raw) !== "proof" || raw.settledBy !== "proof" || raw.l1Proved !== true || raw.programCalls !== true || raw.agents !== true ||
      !key(agentShape) || !key(agentBrainShape) || !key(agentBrainPin) || new Set([agentShape, agentBrainShape, agentBrainPin]).size !== 3) return;
  return agentBrainPin;
}

/** The observation is a public integer supplied by the sender. */
export function observationWords(price: string, request: bigint): bigint[] {
  if (!/^\d{1,20}$/.test(price) || BigInt(price) >= 1n << 64n) throw new Error("Enter a whole observation between 0 and 18446744073709551615.");
  if (request < 0n || request >= 1n << 62n) throw new Error("The requested amount exceeds the agent limit.");
  return [1n, BigInt(price), request];
}

/** Both creation forms review exactly the bytes that will be forwarded.
 * Keep the pin with the request so submit can check it again. */
export function prepareAgent(draft: Draft, pin: string | undefined) {
  const request = prepare("agent_create", draft);
  const mind = bytes(draft.mind_hex, "Mind");
  if (!mind.startsWith(u64LeHex(1n))) return request;
  if (!pin || mind !== encodeMindVkHex(pin) || draft.slbc_hex || draft.slrn_hex)
    throw new Error("Use the installed rebalancer key on a proof network without uploading a verifier.");
  return { ...request, requestedPin: pin };
}
