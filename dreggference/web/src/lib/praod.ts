// SPDX-License-Identifier: AGPL-3.0-or-later
// Browser preflight for solana_squared::{bounty, bounty_hunter}. The node
// replays the passes. Only the single-use ticket path hides an unpublished offer.
import { blake3 } from "@noble/hashes/blake3.js";
import { turboshake256 } from "@noble/hashes/sha3-addons.js";
import { concat, hex, unhex } from "../../wallet-ext/src/wire.ts";
import type { KernelContract } from "../objects";
import { U64_MAX, uint } from "./q3_protocols.ts";

const ascii = (s: string) => new TextEncoder().encode(s);
function check(ok: unknown, why: string): asserts ok {
  if (!ok) throw new Error(why);
}
function le(n: bigint, bytes = 8) {
  check(n >= 0n && n < 1n << BigInt(8 * bytes), "Integer outside wire range");
  return unhex(n.toString(16).padStart(bytes * 2, "0")).reverse();
}
function key(s: string) {
  check(/^[0-9a-f]{64}$/i.test(s), "Expected a 32-byte public key in hex");
  return unhex(s.toLowerCase());
}
const frame = (parts: Uint8Array[], width = 8) => concat(parts.flatMap(p => [le(BigInt(p.length), width), p]));
const weights = (t: KernelContract) => [t.weights.mul, t.weights.and, t.weights.shifted, t.weights.shout].map(v => uint(v));

/** KernelTerms::floor_digest commits all nine integers, in ledger order. */
export function floorDigest(t: KernelContract) {
  const ns = [uint(t.reward), uint(t.given), ...weights(t), uint(t.maxSteps), uint(t.maxNodes), uint(t.number)];
  const input = frame([ascii("solana-squared.kernel-bounty-floor/v1"), key(t.owner), key(t.sponsor), concat(ns.map(n => le(n)))]);
  return hex(turboshake256(input, { D: 0x1f, dkLen: 50 }));
}

export function rewardPool(reward: bigint, bounty: bigint, before: bigint, after: bigint) {
  check([reward, bounty, before, after].every(n => n >= 0n), "Costs and amounts must be natural numbers");
  check(after < before, "Weighted cost must strictly decrease");
  const delta = before - after, value = reward * delta, prize = value < bounty ? value : bounty;
  return { delta, prize, remaining: bounty - prize };
}

// Read from a view, without allocating arrays from unchecked wire counts.
class Cursor {
  v: DataView;
  at = 0;
  constructor(b: Uint8Array) {
    this.v = new DataView(b.buffer, b.byteOffset, b.byteLength);
  }
  take(n: number) {
    check(this.at + n <= this.v.byteLength, "Truncated kernel at byte " + this.at);
    const pos = this.at;
    this.at += n;
    return pos;
  }
  byte() { return this.v.getUint8(this.take(1)); }
  u32() { return this.v.getUint32(this.take(4), true); }
  u64() { return this.v.getBigUint64(this.take(8), true); }
  header(tag: string) {
    check(ascii(tag).every(c => this.byte() === c) && this.u32() === 1, "Expected " + tag + " v1");
  }
  end() { check(this.at === this.v.byteLength, "Trailing kernel bytes at " + this.at); }
}

type Term = { w: number; tag: number; arg: number };
type Form = { k: bigint; terms: Term[] };
function word(r: Cursor, words: number) {
  const w = r.u32();
  check(w < words, "Word " + w + " outside circuit");
  return w;
}
function form(r: Cursor, words: number): Form {
  const k = r.u64(), n = r.u32(), terms: Term[] = [];
  for (let i = 0; i < n; i++) {
    const w = word(r, words), tag = r.byte(), arg = r.byte();
    if (tag === 128) {
      check(arg < 64 && r.byte() < 64 && r.byte() < 7 && r.byte() < 64 && r.byte() < 64, "Masked shift out of range");
    } else check(tag < 8 && (tag !== 0 || arg === 0), "Invalid SLBC shift");
    terms.push({ w, tag, arg });
  }
  return { k, terms };
}
function bare(f: Form) {
  return f.k === 0n && f.terms.length === 1 && f.terms[0]!.tag === 0 ? f.terms[0]!.w : undefined;
}

function circuit(bytes: Uint8Array) {
  const r = new Cursor(bytes);
  r.header("SLBC");
  const words = r.u32(), pub = r.u32(), andRows = r.u32(), mulRows = r.u32(), tables = r.u32(), lookups = r.u32();
  const io: number[] = [], rows: Form[][] = [], muls: Form[][] = [];
  let nodes = 0, shiftedTerms = 0;
  const read = (weighted: boolean) => {
    const f = form(r, words);
    nodes += 1 + f.terms.length;
    if (weighted) for (const t of f.terms) if (t.tag !== 0) shiftedTerms++;
    return f;
  };
  for (let i = 0; i < pub; i++) io.push(word(r, words));
  for (let i = 0; i < andRows; i++) rows.push([read(true), read(true), read(true)]);
  for (let i = 0; i < mulRows; i++) muls.push([read(true), read(true), read(true), read(true)]);
  const sources: { tuple: number; fixed: boolean }[] = [];
  for (let i = 0; i < tables; i++) {
    const bits = r.u32(), tuple = r.u32(), kind = r.byte();
    check(bits > 0 && bits <= 32 && tuple && kind <= 1, "Invalid lookup table");
    const cells = 2 ** bits * tuple;
    if (kind === 0) r.take(cells * 8);
    else check(r.u32() + cells <= words, "Lookup table past circuit words");
    sources.push({ tuple, fixed: kind === 0 });
  }
  const reads: { addr: Form; out: number | undefined }[] = [];
  for (let i = 0; i < lookups; i++) {
    const source = sources[r.u32()], n = r.u32();
    check(source && n === source.tuple, "Lookup tuple mismatch");
    const addr = read(false), first = read(false);
    for (let j = 1; j < n; j++) read(false);
    reads.push({ addr, out: source.fixed ? bare(first) : undefined });
  }
  r.end();
  return { words, io, rows, muls, reads, nodes: nodes + lookups, cost: { mulRows, andRows, shiftedTerms, lookups } };
}

function defines(kind: number, x: number, row: Form[]) {
  const [a, b, c] = row as [Form, Form, Form];
  const uses = (f: Form) => f.terms.filter(t => t.w === x).map(t => t.tag + "/" + t.arg).join(",");
  if (kind === 0) return !uses(a) && !uses(b) && uses(c) === "0/0";
  if (kind === 12) return uses(a) === "1/1" && uses(b) === "1/1" && ["1/1,0/0", "0/0,1/1"].includes(uses(c));
  // Carry: each operand ends in (x << 1) XOR cin, and c = x XOR that suffix.
  const [id, shift, ...cin] = c.terms;
  if (id?.w !== x || id.tag !== 0 || shift?.w !== x || shift.tag !== 1 || shift.arg !== 1) return false;
  if (!(cin.length === 0 && c.k <= 1n || cin.length === 1 && c.k === 0n &&
      cin[0]!.tag === 2 && cin[0]!.arg === 63 && cin[0]!.w !== x)) return false;
  return [a, b].every(f => {
    const suffix = f.terms.slice(-1 - cin.length);
    return uses(f) === "1/1" && suffix[0]?.w === x && (!cin.length ||
      suffix[1]?.w === cin[0]!.w && suffix[1]?.tag === 2 && suffix[1]?.arg === 63);
  });
}

// bounty_hunter::division. A division instruction requires the entire
// nine-row gadget and its product. Index these only if a division occurs.
// None of its terms use masked shifts, so tag 128 cannot match the pattern.
const signature = (row: Form[]) => row.map(f =>
  f.k + ":" + f.terms.map(t => [t.w, t.tag, t.arg].join("/")).join(",")).join("|");
function division(q: number, n: number, d: number) {
  const base = q - 2;
  const w = (w: number, tag = 0, arg = 0): Form => ({ k: 0n, terms: [{ w, tag, arg }] });
  const xor = (...xs: Form[]) => ({ k: xs.reduce((v, f) => v ^ f.k, 0n), terms: xs.flatMap(f => f.terms) });
  const zero = xor(), one = { k: 1n, terms: [] };
  const inv = (f: Form) => ({ ...f, k: f.k ^ U64_MAX });
  const carry = (x: Form, y: Form, cin: Form, i: number) => {
    const suffix = xor(w(base + i, 1, 1), cin);
    return [xor(x, suffix), xor(y, suffix), xor(w(base + i), suffix)];
  };
  const top = w(base, 3, 63), rem = w(q + 1), low = w(base + 4), high = w(base + 5);
  const rows = [
    [w(base + 7, 2, 63), inv(top), zero], carry(rem, inv(w(d)), one, 7),
    [zero, zero, w(base + 6, 2, 63)], [zero, zero, xor(low, rem, w(base + 6, 1, 1), w(base + 1))],
    carry(low, rem, zero, 6), [zero, zero, high], [w(q), top, zero],
    [w(n), inv(top), w(base + 1)], carry(inv(w(d)), zero, one, 0),
  ];
  return [...rows, [w(q), w(d), low, high]];
}

/** SlabRun.runOkFast for SLBC v1. Fail closed on unsupported instructions.
 * A schedule alone does not prove equivalence or FloorLive. */
export function measure(slbc: Uint8Array, slrn: Uint8Array, given: bigint) {
  const c = circuit(slbc), r = new Cursor(slrn), known = new Set<number>(), inputs = new Set<number>();
  r.header("SLRN");
  const n = r.u32();
  for (let i = 0; i < n; i++) {
    const w = word(r, c.words), at = r.u32();
    check(BigInt(at) < given && c.io[at] === w, "Witness input outside given public words");
    inputs.add(at);
    known.add(w);
  }
  const steps = r.u32();
  let gadgets: Set<string> | undefined;
  for (let i = 0; i < steps; i++) {
    const kind = r.u32();
    const need = (w: number) => check(known.has(w), "Witness schedule cyclic/unassigned word " + w + " at step " + (i + 1));
    if (kind === 5) {
      r.take(8); // Order::decode ignores the two output hints. The product row defines both words.
      const mul = c.muls[r.u32()];
      check(mul, "Missing product row");
      const lo = bare(mul[2]!), hi = bare(mul[3]!);
      check(lo !== undefined && hi !== undefined && lo !== hi, "Invalid product outputs");
      for (const f of mul.slice(0, 2)) {
        const w = bare(f);
        check(w !== undefined && w !== lo && w !== hi, "Invalid product operand");
        need(w);
      }
      known.add(lo).add(hi);
    } else if (kind === 6) {
      const q = word(r, c.words), rem = word(r, c.words), num = word(r, c.words), den = word(r, c.words);
      gadgets ??= new Set([...c.rows, ...c.muls].map(signature));
      check(q >= 2 && rem === q + 1 && division(q, num, den).every(row => gadgets!.has(signature(row))),
        "Missing division constraints for word " + q);
      need(num);
      need(den);
      known.add(q).add(rem);
    } else if (kind === 11) {
      const x = word(r, c.words), lookup = c.reads[r.u32()];
      check(lookup?.out === x, "Lookup does not define word " + x);
      for (const t of lookup.addr.terms) need(t.w);
      known.add(x);
    } else {
      check([0, 2, 12].includes(kind), "Unsupported SLRN instruction " + kind);
      const x = word(r, c.words), row = c.rows[r.u32()];
      check(row && defines(kind, x, row), "Witness row does not define word " + x);
      for (const f of row) for (const t of f.terms) if (t.w !== x) need(t.w);
      known.add(x);
    }
  }
  r.end();
  if (known.size !== c.words) {
    let w = 0;
    while (known.has(w)) w++;
    throw new Error("Witness schedule cyclic/unassigned word " + w);
  }
  return { cost: c.cost, words: c.words, publicWidth: c.io.length, inputs, steps, nodes: c.nodes + steps + n };
}

function review(t: KernelContract, code: Uint8Array, order: Uint8Array) {
  const m = measure(code, order, uint(t.given)), w = weights(t);
  check(w.some(Boolean) && uint(t.maxSteps) && uint(t.maxNodes), "Invalid weights or budgets");
  check(BigInt(m.steps) <= uint(t.maxSteps) && BigInt(m.nodes) <= uint(t.maxNodes), "Kernel exceeds step or node budget");
  const { mulRows, andRows, shiftedTerms, lookups } = m.cost;
  const weight = [mulRows, andRows, shiftedTerms, lookups].reduce((s, n, i) => s + BigInt(n) * w[i]!, 0n);
  return { ...m, weight };
}

export function activeKernel(t: KernelContract) {
  const m = review(t, unhex(t.slbc), unhex(t.slrn));
  check(t.weight === String(m.weight), "Computed cost differs from node weight");
  return { ...m, floorDigest: floorDigest(t) };
}

// decode_passes: validate the complete stream before attaching a finder.
// This only reads pass arguments. It cannot establish replay_same.
function passCount(bytes: Uint8Array) {
  const r = new Cursor(bytes), n = r.u32();
  const kind = () => check(r.u32() < 3, "Invalid row kind");
  const flag = () => check(r.u32() < 2, "Invalid pass flag");
  const forms = (count: number) => { for (let i = 0; i < count; i++) form(r, 0xffff_ffff); };
  check(n, "No optimization passes");
  for (let i = 0; i < n; i++) {
    switch (r.u32()) {
      case 0:
        for (let j = r.u32(); j; j--) {
          r.u32();
          switch (r.u32()) {
            case 0: r.take(4); break;
            case 1: case 2: r.take(8); break;
            case 5: r.take(12); break;
            case 6: kind(); r.take(16); break;
            default: throw new Error("Unknown substitution source");
          }
        }
        break;
      case 1: r.u32(); kind(); forms(3); break;
      case 2: r.take(8); forms(4); break;
      case 3: r.take(8); flag(); forms(11); break;
      case 4: r.take(20); forms(17); break;
      case 5: forms(4); flag(); break;
      default: throw new Error("Unknown optimization pass");
    }
  }
  r.end();
  return n;
}

const brain = (code: Uint8Array, order: Uint8Array) =>
  blake3(frame([code, order]), { context: ascii("solana-squared.brain-upgrade/v1") });

/** bounty_hunter::Upgrade::certificate and SealedPayload::to_bytes, variant 2.
 * This is the private INPUT to the sealer. Never POST or log it. */
export function buildSubmission(t: KernelContract, finder: string, code: Uint8Array, order: Uint8Array, passes: Uint8Array) {
  const owner = key(finder);
  check(owner.some(Boolean), "Choose a nonzero finder key");
  const before = activeKernel(t), after = review(t, code, order);
  check(after.words <= before.words && after.steps <= before.steps, "More words or definitions than the active kernel");
  check(after.publicWidth === before.publicWidth && [...after.inputs].every(i => before.inputs.has(i)), "The public interface changed");
  const pool = rewardPool(uint(t.reward), uint(t.bounty), before.weight, after.weight);
  const count = passCount(passes);
  const certificate = concat([ascii("SLPASS01"), owner, brain(unhex(t.slbc), unhex(t.slrn)), brain(code, order), passes]);
  const payload = concat([ascii("SSQPLD01"), Uint8Array.of(2), key(t.address), owner,
    le(after.weight < U64_MAX ? after.weight : U64_MAX), frame([code, order, certificate], 4)]);
  return { before, after, ...pool, count, certificate, payload };
}

/** The concrete gf192Aos → gf192Soa example from SkewRatchetBounty.
 * All three limbs are computed from six public inputs. */
export function limbExample(compact: boolean) {
  const ints = (...xs: number[]) => concat(xs.map(n => le(BigInt(n), 4)));
  const rows = compact ? [[6, 0, 3], [7, 1, 4], [8, 2, 5]] : [[9, 0, 3], [6, 9], [10, 1, 4], [7, 10], [11, 2, 5], [8, 11]];
  const pub = [0, 1, 2, 3, 4, 5, 6, 7, 8];
  const slbc = concat([ascii("SLBC"), ints(1, compact ? 9 : 12, 9, rows.length, 0, 0, 0, ...pub),
    ...rows.map(row => concat([new Uint8Array(32), ints(row.length), ...row.map(w => concat([ints(w), Uint8Array.of(0, 0)]))]))]);
  const slrn = concat([ascii("SLRN"), ints(1, 6, ...pub.slice(0, 6).flatMap(w => [w, w]), rows.length),
    ...rows.map(([w], i) => ints(0, w!, i))]);
  return { slbc, slrn };
}
