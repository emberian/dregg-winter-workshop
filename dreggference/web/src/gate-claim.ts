// SPDX-License-Identifier: AGPL-3.0-or-later
// ERC-8551 claims as the gate contract builds them, from its own storage and never from the evidence.
// The verifier in `action-gate-wasm` rebuilds the same digest from what the proof shows.
import { keccak_256 } from "@noble/hashes/sha3.js";
import { bytesToHex, concatBytes, hexToBytes, utf8ToBytes } from "@noble/hashes/utils.js";

export type Withdrawal = {
  chainId: bigint; gate: string; id: string; recipient: string;
  amount: bigint; free: bigint; newRecipient: boolean;
};
export type Claim = { model: string; input: string; output: string; policy: string; context: string };
export type Verdict = "CLEAN" | "SUSPICIOUS";

const text = (s: string) => keccak_256(utf8ToBytes(s));
const CLAIM = text("InferenceClaim(bytes32 modelCommitment,bytes32 inputCommitment,bytes32 outputCommitment,bytes32 policyCommitment,bytes32 context)");
const CONTEXT = text("InferenceActionContext(uint256 chainId,address consumer,bytes32 actionId)");
/** `InvalidInferenceVerification(bytes32)`, what the gate reverts with when its verifier says no. */
export const REFUSAL = "0x" + bytesToHex(text("InvalidInferenceVerification(bytes32)").subarray(0, 4));

/** Exactly `size` bytes of hex, or an error that names the field. */
export function fixed(value: string, size: number, name: string): Uint8Array {
  const digits = value.trim().replace(/^0x/, "");
  if (!new RegExp(`^[0-9a-fA-F]{${2 * size}}$`).test(digits)) throw Error(`${name} must be ${size} bytes of hex.`);
  return hexToBytes(digits);
}
function uint(value: bigint, size: number, name: string): Uint8Array {
  if (value < 0n || value >= 1n << BigInt(8 * size)) throw Error(`${name} is out of range.`);
  return hexToBytes(value.toString(16).padStart(2 * size, "0"));
}
const word = (b: Uint8Array) => concatBytes(new Uint8Array(32 - b.length), b);
const hash = (...parts: Uint8Array[]) => "0x" + bytesToHex(keccak_256(concatBytes(...parts)));

export const outputByte = (v: Verdict) => v === "CLEAN" ? 1 : 2;

/** The claim the gate stores and rebuilds for a withdrawal, given the model and policy of its epoch. */
export function gateClaim(w: Withdrawal, model: string, policy: string, verdict: Verdict): Claim {
  const amount = uint(w.amount, 12, "Amount"), free = uint(w.free, 16, "Free balance");
  return {
    model, policy,
    input: hash(word(fixed(w.recipient, 20, "Recipient")), word(amount), word(free), word(Uint8Array.of(w.newRecipient ? 1 : 0))),
    output: hash(Uint8Array.of(outputByte(verdict))),
    context: hash(CONTEXT, word(uint(w.chainId, 8, "Chain ID")), word(fixed(w.gate, 20, "Gate")), fixed(w.id, 32, "Action ID")),
  };
}
export const claimDigest = (c: Claim) => hash(CLAIM, fixed(c.model, 32, "Model commitment"), fixed(c.input, 32, "Input commitment"),
  fixed(c.output, 32, "Output commitment"), fixed(c.policy, 32, "Policy commitment"), fixed(c.context, 32, "Context"));

/** The withdrawal as `action-gate-wasm` reads it. */
export const withdrawalBytes = (w: Withdrawal) => concatBytes(
  uint(w.chainId, 8, "Chain ID"), fixed(w.gate, 20, "Gate"), fixed(w.id, 32, "Action ID"), fixed(w.recipient, 20, "Recipient"),
  uint(w.amount, 16, "Amount"), uint(w.free, 16, "Free balance"), Uint8Array.of(w.newRecipient ? 1 : 0));

/** Decimal ether to wei, without a float. */
export function wei(value: string, name: string): bigint {
  const m = /^(\d+)(?:\.(\d{1,18}))?$/.exec(value.trim());
  if (!m) throw Error(`${name} must be a number of ETH.`);
  return BigInt(m[1]!) * 10n ** 18n + BigInt((m[2] ?? "").padEnd(18, "0"));
}
