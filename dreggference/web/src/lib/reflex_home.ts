// SPDX-License-Identifier: AGPL-3.0-or-later
// panzk-ledger/solana_squared/agent/{digest,book}.rs and step/closing.rs
import { stepBoundKey, stepChain as chain, stepHomeOf, stepWord as block } from "../../wallet-ext/src/polytope.ts";
import { Reader, hex, unhex } from "../../wallet-ext/src/wire.ts";

const ZERO = new Uint8Array(32);
const AGENT = 0x2f5447412f515353n; // "SSQ/AGT/" as a little-endian u64

// A wire vector has a u64 length. Check before allocating or converting to Number.
function list(r: Reader, limit: number, read: () => Uint8Array): Uint8Array[] {
  const count = r.u64();
  if (count > BigInt(limit)) throw new Error("Reflex list exceeds its limit.");
  return Array.from({ length: Number(count) }, read);
}

function flag(r: Reader): bigint {
  const tag = r.u64();
  if (tag > 1n) throw new Error("Invalid reflex variant.");
  return tag;
}

function termsRoot(r: Reader): Uint8Array {
  // The first eight integers already form the first two digest blocks.
  const amounts = r.take(32), limits = r.take(32), delay = r.u64();
  if (r.u64() !== 0n || r.u64() !== 0n || r.u64() !== 0n) {
    throw new Error("A proved reflex takes no asset caps, promise keys or brain offer.");
  }
  const depth = r.u64();
  const roots = list(r, 8, () => r.take(32));
  if (!roots.length || r.left) throw new Error("Invalid reflex terms.");
  return chain(block(AGENT, 4n), amounts, limits, block(delay, depth), chain(...roots), ZERO, ZERO, ZERO);
}

function actRoot(r: Reader): Uint8Array {
  const kind = r.u64();
  // Does::Wake is wire case 3, but digest case 4 with a literal zero key.
  if (kind === 3n) return chain(block(4n, 1n, 0n, r.u64()), ZERO, ZERO, ZERO);
  if (kind > 2n) throw new Error("Unsupported reflex action.");
  const fixed = flag(r);
  const low = fixed ? r.take(32) : ZERO;
  const high = new Uint8Array(32);
  if (fixed) high.set(r.take(18));
  // Pay and Send carry only an amount. Write puts its words before its fee.
  const words = kind === 2n ? chain(...list(r, Math.floor(r.left / 8), () => block(r.u64()))) : ZERO;
  return chain(block(kind, fixed, flag(r), r.u64()), low, high, words);
}

function readMind(r: Reader) {
  if (r.u64() !== 0n) throw new Error("Expected a reflex mind.");
  const rules = list(r, 8, () => {
    const tagged = flag(r);
    const head = block(tagged, tagged ? r.u64() : 0n, r.u64(), r.u64());
    return chain(head, chain(...list(r, 3, () => actRoot(r))));
  });
  if (r.left) throw new Error("Trailing bytes in reflex mind.");
  const mind = chain(block(AGENT, 1n), ...rules);
  return { mind, ruleCount: rules.length };
}

/** Immutable inputs shared by address prediction and subsequent account openings. */
export function reflexProgram(termsHex: string, mindHex: string, shapeHex: string) {
  if (!/^[0-9a-f]{64}$/i.test(shapeHex)) throw new Error("Expected a 32-byte agent proof shape.");
  if (termsHex.length > 2 * 1024 || mindHex.length > 2 * 4096) throw new Error("Oversized reflex encoding.");
  const terms = termsRoot(new Reader(termsHex.toLowerCase()));
  const vk = stepBoundKey(unhex(shapeHex.toLowerCase()), terms, 0n);
  return { terms, vk, ...readMind(new Reader(mindHex.toLowerCase())) };
}

/** Initial address for agent_create, matching runtime agent::home with Some(shape).
 * Pass the submitted Terms and Mind bytes and the installed network.agentShape.
 * The caller checks network pins, beacon freshness and admission before submission. */
export function reflexHome(termsHex: string, mindHex: string, number: bigint, shapeHex: string): string {
  if (typeof number !== "bigint") throw new Error("Expected a bigint agent number.");
  const { vk, mind, ruleCount } = reflexProgram(termsHex, mindHex, shapeHex);
  return initialHome(vk, mind, ruleCount, number);
}

// A Mind::Vk uses tag 2 in the digest and starts with empty memory.
// These terms have the same layout as the SOL-only reflex, but the
// network installs a different proof shape for this kind of program.
export function brainProgram(termsHex: string, pin: string, shape: string) {
  const valid = /^(?!0{64}$)[0-9a-f]{64}$/;
  if (!valid.test(pin) || !valid.test(shape) || pin === shape || termsHex.length > 2048)
    throw new Error("Expected an installed agent program and proof shape.");
  const terms = termsRoot(new Reader(termsHex.toLowerCase()));
  const vk = stepBoundKey(unhex(shape), terms, 0n);
  const mind = chain(block(AGENT, 2n), unhex(pin), ZERO);
  return { terms, vk, mind };
}

export function brainHome(termsHex: string, pin: string, number: bigint, shape: string) {
  if (typeof number !== "bigint" || number < 0n || number >= 1n << 64n) throw new Error("Invalid agent number.");
  const { vk, mind } = brainProgram(termsHex, pin, shape);
  return initialHome(vk, mind, 0, number);
}

function initialHome(vk: Uint8Array, mind: Uint8Array, ruleCount: number, number: bigint) {
  // Agent::new starts with one zero firing count per rule. All other fields are empty.
  const memory = chain(...Array.from({ length: ruleCount }, () => ZERO));
  const commitment = chain(block(AGENT, 3n), ZERO, ZERO, ZERO, mind, memory, ZERO, ZERO, ZERO, ZERO, ZERO);
  return hex(stepHomeOf(vk, commitment, number));
}
