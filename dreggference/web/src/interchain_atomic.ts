// SPDX-License-Identifier: AGPL-3.0-or-later
// A rollup's state read from Ethereum's, and one transaction over four kinds of account that is taken whole or not at all.
//
// The first half follows a storage word of Base or of Robinhood Chain up to a beacon block root, with nobody's word but the root's: Keccak-256, canonical RLP and
// Merkle-Patricia paths as `Solana.MarketAccount` has them (`rlpTake`, `mptLookup`, `evmStorageWord`, `EvmAncestry`), SSZ for the beacon block, and what each rollup keeps on Ethereum:
//   * Base: `AnchorStateRegistry` names the game that set its anchor, the game's own code has the root it claims, and that root is the hash of 128 bytes.
//   * Robinhood Chain: `RollupCore` keeps each assertion under a hash of the state that it claims, which begins with a block hash and a send root.
// The second half is `SolanaSquaredL2.clear` for one transaction: a write of a Solana account, a leg of an account whose commitment is an EVM state root, a leg of the shielded pool, and a leg
// of a market. What each leg says is computed again here. A node takes the legs by their proofs, and this page has none of those.
import { secp256k1 } from "@noble/curves/secp256k1.js";
import { sha256 } from "@noble/hashes/sha2.js";
import { keccak_256 } from "@noble/hashes/sha3.js";
import { turboshake256 } from "@noble/hashes/sha3-addons.js";
import { concat, hex, unhex } from "../wallet-ext/src/wire.ts";
import { TERMS, type Plan, terms } from "./evm_onboarding.ts";
import { type DarkLadderBin, buildClampedKnots, quoteDarkLadderLocal, quoteScoringDealerSpline } from "./quoting.ts";

export type Bytes = Uint8Array;

// --- What is refused ---

export type RefusalCode =
  | "BeaconRootMismatch" | "ExecutionPayloadMismatch" | "MptNodeHashMismatch" | "MptPathInvalid" | "RlpNonCanonical" | "EvmCodeHashMismatch" | "EvmBlockHashMismatch" | "EvmStorageAbsent"
  | "EvmOutputRootMismatch" | "OrbitConfirmDataMismatch" | "OrbitAssertionUnconfirmed"
  | "SvmWriteMismatch" | "EvmStateRootMismatch" | "EvmBatchMismatch" | "EvmStorageUnderflow" | "VkMismatch" | "NonceMismatch" | "PoolCommitmentMismatch" | "NullifierSpent" | "VenueQuoteMismatch"
  | "VcCompliancePortMissing" | "PortInsolvent" | "AtomicFlowUnbalanced" | "IntentTermsMismatch" | "IntentSignatureMismatch" | "AlreadyDone" | "RecordPathMismatch" | "Malformed";

/** A check that did not hold: which, of which part, and what it saw. */
export class Refusal extends Error {
  readonly code: RefusalCode; readonly part: string; readonly expected: string; readonly got: string;
  constructor(code: RefusalCode, part: string, what: string, expected = "", got = "") { super(what); this.code = code; this.part = part; this.expected = expected; this.got = got; }
}
const refuse = (code: RefusalCode, part: string, what: string, expected?: Bytes | bigint | string, got?: Bytes | bigint | string): never => {
  const said = (v: Bytes | bigint | string | undefined) => v === undefined ? "" : v instanceof Uint8Array ? "0x" + hex(v) : String(v);
  throw new Refusal(code, part, what, said(expected), said(got));
};

// --- Bytes ---

const text = (s: string) => new TextEncoder().encode(s);
export const keccak = (...parts: Bytes[]): Bytes => keccak_256(concat(parts));
export const same = (a: Bytes, b: Bytes) => a.length === b.length && a.every((x, i) => x === b[i]);
export const big = (b: Bytes): bigint => b.length ? BigInt("0x" + hex(b)) : 0n;
export const be = (n: bigint, bytes: number): Bytes => unhex(BigInt.asUintN(8 * bytes, n).toString(16).padStart(2 * bytes, "0"));
const le = (n: bigint, bytes: number): Bytes => be(n, bytes).reverse();
const bigLe = (b: Bytes) => big(b.slice().reverse());
const signed = (b: Bytes) => BigInt.asIntN(8 * b.length, bigLe(b));
const zero = (b: Bytes) => b.every(x => x === 0);
const turbo = (tag: string, ...parts: Bytes[]) => turboshake256(concat([text(tag), ...parts]), { D: 0x1f, dkLen: 32 });

// --- Canonical RLP (`rlpTake`, `rlpItems`, `rlpBlob`) ---

type Item = { list: boolean; body: Bytes; raw: Bytes; rest: Bytes };
const rlpBad = (part: string, why: string): never => refuse("RlpNonCanonical", part, why);

/** One item, by its only encoding: a byte below 0x80 is itself, a length is written in the least bytes, and the long form is for 56 bytes or more. */
export function rlpTake(b: Bytes, part = "rlp"): Item {
  const tag = b[0] ?? rlpBad(part, "An item is missing.");
  const cut = (list: boolean, head: number, n: number): Item => {
    const body = b.subarray(head, head + n);
    if (body.length !== n) rlpBad(part, `An item of ${n} bytes has ${body.length}.`);
    if (!list && n === 1 && body[0]! < 0x80) rlpBad(part, "A single byte below 0x80 is written with a length.");
    return { list, body, raw: b.subarray(0, head + n), rest: b.subarray(head + n) };
  };
  if (tag < 0x80) return { list: false, body: b.subarray(0, 1), raw: b.subarray(0, 1), rest: b.subarray(1) };
  const list = tag >= 0xc0, n = tag - (list ? 0xc0 : 0x80);
  if (n < 56) return cut(list, 1, n);
  const width = n - 55, size = b.subarray(1, 1 + width);
  if (width > 2 || size.length !== width) rlpBad(part, "A length of more than two bytes, or cut short.");
  if (size[0] === 0) rlpBad(part, "A length begins with a zero byte.");
  const long = Number(big(size));
  if (long < 56) rlpBad(part, `A length of ${long} is written in the long form.`);
  return cut(list, 1 + width, long);
}
export function rlpItems(b: Bytes, limit: number, part = "rlp"): Item[] {
  const all = rlpTake(b, part), out: Item[] = [];
  if (!all.list || all.rest.length) rlpBad(part, "This is not one list.");
  for (let at = all.body; at.length;) {
    if (out.length === limit) rlpBad(part, `A list of more than ${limit} items.`);
    const x = rlpTake(at, part); out.push(x); at = x.rest;
  }
  return out;
}
const blob = (x: Item | undefined, part: string): Bytes => !x || x.list || x.rest.length && !x.raw.length ? rlpBad(part, "Bytes are asked for here.") : x.body;
const integer = (x: Item | undefined, part: string, most = 8): bigint => {
  const b = blob(x, part);
  return b.length > most || b[0] === 0 ? rlpBad(part, "A number begins with a zero byte, or is too long.") : big(b);
};
const rlpHead = (n: number, short: number): Bytes => { if (n < 56) return Uint8Array.of(short + n); const w = n < 256 ? 1 : 2; return concat([Uint8Array.of(short + 55 + w), be(BigInt(n), w)]); };
export const rlpBytes = (b: Bytes): Bytes => b.length === 1 && b[0]! < 0x80 ? b : concat([rlpHead(b.length, 0x80), b]);
export const rlpList = (encoded: readonly Bytes[]): Bytes => { const b = concat(encoded); return concat([rlpHead(b.length, 0xc0), b]); };
const least = (n: bigint): Bytes => { const h = n.toString(16); return n === 0n ? new Uint8Array() : unhex(h.length % 2 ? "0" + h : h); };

export type Header = { parent: Bytes; stateRoot: Bytes; number: bigint; timestamp: bigint; extra: Bytes; withdrawalsRoot: Bytes | undefined; hash: Bytes };
const HASHES = [0, 1, 3, 4, 5, 13], NUMBERS = [7, 8, 9, 10, 11];
/** An execution header: every field in its one encoding. */
export function decodeHeader(raw: Bytes, part: string): Header {
  if (raw.length > 4096) rlpBad(part, "A header of more than 4096 bytes.");
  const f = rlpItems(raw, 32, part);
  if (f.length < 15) rlpBad(part, "A header has at least 15 fields.");
  for (const i of HASHES) if (blob(f[i], part).length !== 32) rlpBad(part, `Field ${i} of a header is a hash.`);
  for (const i of NUMBERS) integer(f[i], part);
  if (blob(f[2], part).length !== 20 || blob(f[6], part).length !== 256 || blob(f[14], part).length !== 8) rlpBad(part, "The coinbase, bloom or nonce has another length.");
  return { parent: f[0]!.body, stateRoot: f[3]!.body, number: integer(f[8], part), timestamp: integer(f[11], part), extra: blob(f[12], part), withdrawalsRoot: f[16] && blob(f[16], part), hash: keccak(raw) };
}

// --- Merkle-Patricia paths (`mptLookup`) ---

export const EMPTY_TRIE = keccak(Uint8Array.of(0x80));
const nibbles = (b: Bytes) => Uint8Array.from([...b].flatMap(x => [x >> 4, x & 15]));
type Ref = { root: Bytes } | { child: Bytes } | { embedded: Bytes };
const reference = (x: Item, part: string): Ref => {
  if (x.list) return x.raw.length < 32 ? { embedded: x.raw } : refuse("MptPathInvalid", part, "A node of 32 bytes or more stands inside another.");
  return x.body.length === 32 ? { child: x.body } : refuse("MptPathInvalid", part, "What a node points at is no hash.");
};
/** The nibbles of a leaf or an extension, and which it is. */
function segment(x: Item, part: string): { leaf: boolean; path: Bytes } {
  const n = nibbles(blob(x, part)), flag = n[0] ?? 9;
  if (flag > 3 || flag % 2 === 0 && n[1] !== 0) refuse("MptPathInvalid", part, "A path begins with a flag that there is not.");
  const path = n.subarray(flag % 2 ? 1 : 2);
  if (flag < 2 && !path.length) refuse("MptPathInvalid", part, "An extension by nothing.");
  return { leaf: flag >= 2, path };
}

/** What a trie with the root `root` has at `key`, by the nodes from the root down: a value, or `null` where the nodes show that there is none. All the nodes given are used. */
export function mptLookup(root: Bytes, key: Bytes, proof: readonly Bytes[], part: string): Bytes | null {
  if (key.length > 32 || proof.length > 65) refuse("MptPathInvalid", part, "A path of more than 65 nodes.");
  let ref: Ref = { root }, at = 0, rest = nibbles(key);
  const stop = (v: Bytes | null) => at === proof.length ? v : refuse("MptPathInvalid", part, `The path ends at node ${at - 1}, and ${proof.length - at} more are given.`);
  for (let fuel = 2 * key.length + 1; fuel > 0; fuel--) {
    let raw: Bytes, here = `${part}[${Math.max(0, at - 1)}]`;
    if ("embedded" in ref) raw = ref.embedded;
    else {
      const want: Bytes = "root" in ref ? ref.root : ref.child;
      here = `${part}[${at}]`;
      raw = proof[at++] ?? refuse("MptPathInvalid", here, "The path is cut short.");
      const got = keccak(raw);
      if (!same(got, want) || "child" in ref && raw.length < 32) refuse("MptNodeHashMismatch", here, at === 1 ? "The first node is not the root's." : `Node ${at - 1} is not the one that node ${at - 2} names.`, want, got);
    }
    if (raw.length === 1 && raw[0] === 0x80) return stop(null);
    const xs = rlpItems(raw, 17, here);
    if (xs.length === 2) {
      const { leaf, path } = segment(xs[0]!, here);
      if (!same(rest.subarray(0, path.length), path)) return stop(null);
      rest = rest.slice(path.length);
      if (leaf) return stop(rest.length ? null : blob(xs[1], here));
      ref = reference(xs[1]!, here);
    } else {
      if (xs.length !== 17) refuse("MptPathInvalid", here, `A node of ${xs.length} items.`);
      if (!rest.length) { const v = blob(xs[16], here); return stop(v.length ? v : null); }
      const child = xs[rest[0]!]!;
      if (!child.list && !child.body.length) return stop(null);
      ref = reference(child, here); rest = rest.slice(1);
    }
  }
  return refuse("MptPathInvalid", part, "The path does not end.");
}

export type EvmAccount = { nonce: bigint; balance: bigint; storageRoot: Bytes; codeHash: Bytes };
export function decodeAccount(leaf: Bytes, part: string): EvmAccount {
  const f = rlpItems(leaf, 4, part), storageRoot = blob(f[2], part), codeHash = blob(f[3], part);
  if (f.length !== 4 || storageRoot.length !== 32 || codeHash.length !== 32) rlpBad(part, "This is no account.");
  return { nonce: integer(f[0], part), balance: integer(f[1], part, 32), storageRoot, codeHash };
}
const encodeAccount = (a: EvmAccount) => rlpList([rlpBytes(least(a.nonce)), rlpBytes(least(a.balance)), rlpBytes(a.storageRoot), rlpBytes(a.codeHash)]);
export const accountKey = (address: Bytes) => keccak(address);
export const slotKey = (slot: bigint) => keccak(be(slot, 32));
/** The slot of `key` in the mapping at `slot`. */
export const mappingSlot = (key: bigint, slot: bigint) => big(keccak(be(key, 32), be(slot, 32)));

const openAccount = (stateRoot: Bytes, address: Bytes, proof: readonly Bytes[], part: string): EvmAccount =>
  decodeAccount(mptLookup(stateRoot, accountKey(address), proof, part) ?? refuse("EvmStorageAbsent", part, "There is no such account."), part);
/** A word of an account's storage. Zero is not kept, so where nothing is the word is zero. */
export function openSlot(a: EvmAccount, slot: bigint, proof: readonly Bytes[], part: string): bigint {
  if (same(a.storageRoot, EMPTY_TRIE)) return proof.length === 0 || proof.length === 1 && same(proof[0]!, Uint8Array.of(0x80)) ? 0n : refuse("MptPathInvalid", part, "This account has no storage.");
  const leaf = mptLookup(a.storageRoot, slotKey(slot), proof, part);
  if (leaf === null) return 0n;
  const x = rlpTake(leaf, part), v = integer(x, part, 32);
  return x.rest.length || v === 0n ? rlpBad(part, "A word of storage is one number, and not zero.") : v;
}

/** The nodes that openings showed, by their hashes: enough of a trie to write what was opened. */
class Opened {
  readonly #nodes = new Map<string, Bytes>();
  constructor(...proofs: (readonly Bytes[])[]) { for (const p of proofs) for (const n of p) this.#nodes.set(hex(keccak(n)), n); }
  /** The root once `key`, which has a value, has `value`. */
  write(root: Bytes, key: Bytes, value: Bytes, part: string): Bytes {
    const node = (raw: Bytes, rest: Bytes): Bytes => {
      const xs = rlpItems(raw, 17, part), items = xs.map(x => x.raw);
      const below = (x: Item, r: Bytes): Bytes => {
        const ref = reference(x, part), old = "embedded" in ref ? ref.embedded : this.#nodes.get(hex("child" in ref ? ref.child : ref.root)) ?? refuse("MptPathInvalid", part, "A node on the way was not opened.");
        return this.#keep(node(old, r));
      };
      if (xs.length === 2) {
        const { leaf, path } = segment(xs[0]!, part), on = same(rest.subarray(0, path.length), path), after = rest.slice(path.length);
        if (!on || leaf && after.length) refuse("MptPathInvalid", part, "Only a word that is there is written here.");
        items[1] = leaf ? rlpBytes(value) : below(xs[1]!, after);
      } else items[rest[0]!] = below(xs[rest[0]!]!, rest.slice(1));
      return rlpList(items);
    };
    const top = this.#nodes.get(hex(root)) ?? refuse("MptPathInvalid", part, "The root was not opened."), raw = node(top, nibbles(key)), h = keccak(raw);
    this.#nodes.set(hex(h), raw);
    return h;
  }
  #keep(raw: Bytes): Bytes { if (raw.length < 32) return raw; const h = keccak(raw); this.#nodes.set(hex(h), raw); return rlpBytes(h); }
}

// --- SSZ: a beacon block's header, and the header of the execution payload in its body ---

const pair = (a: Bytes, b: Bytes) => sha256(concat([a, b]));
const chunk = (b: Bytes) => { const c = new Uint8Array(32); c.set(b); return c; };
function merkle(leaves: readonly Bytes[], width: number): Bytes {
  let row = [...leaves, ...Array.from({ length: width - leaves.length }, () => new Uint8Array(32))];
  while (row.length > 1) row = Array.from({ length: row.length / 2 }, (_, i) => pair(row[2 * i]!, row[2 * i + 1]!));
  return row[0]!;
}
/** `slot ‖ proposer ‖ parent ‖ state ‖ body`, 112 bytes. */
export const beaconRoot = (b: Bytes) => merkle([chunk(b.subarray(0, 8)), chunk(b.subarray(8, 16)), b.subarray(16, 48), b.subarray(48, 80), b.subarray(80, 112)], 8);
/** The fixed part of an `ExecutionPayloadHeader`; `extra_data` is after it. */
const PAYLOAD = 584, PAYLOAD_FIELDS = [32, 20, 32, 32, 256, 32, 8, 8, 8, 8, 4, 32, 32, 32, 32, 8, 8];
/** The root of an `ExecutionPayloadHeader` in its SSZ encoding. */
export function payloadRoot(b: Bytes, part: string): Bytes {
  const extra = b.subarray(PAYLOAD);
  if (b.length < PAYLOAD || extra.length > 32 || bigLe(b.subarray(436, 440)) !== BigInt(PAYLOAD)) refuse("ExecutionPayloadMismatch", part, "This is no header of an execution payload.");
  let at = 0;
  return merkle(PAYLOAD_FIELDS.map((n, i) => {
    const f = b.subarray(at, at += n);
    if (i === 4) return merkle(Array.from({ length: 8 }, (_, j) => f.subarray(32 * j, 32 * j + 32)), 8);
    return i === 10 ? pair(chunk(extra), chunk(Uint8Array.of(extra.length))) : chunk(f);
  }), 32);
}

// --- What is followed ---

export type ChainName = "base" | "robinhood";
/** The bytes that are shown for a claim, each by its name. A list is `name[0]`, `name[1]`, ... */
export type Parts = Readonly<Record<string, Bytes>>;
export type Holding = { address: Bytes; slot: bigint };
/** What the one who checks knows beforehand: the beacon block that they take for final, and which contracts of which chain they mean. Nothing of it comes with the proof. */
export type Trust = {
  chain: ChainName; chainId: bigint; name: string;
  beacon: Bytes;
  /** `AnchorStateRegistry` or `RollupCore`, on Ethereum. */
  anchor: Bytes;
  token: { address: Bytes; symbol: string; codeHash: Bytes };
  from: Holding; to: Holding;
  /** A Uniswap V3 pool, or a Chainlink aggregator. */
  oracle: Bytes;
  /** Refuse an assertion that can still be challenged. */
  confirmedOnly: boolean;
};
export type Step = { title: string; rule: string; hash: Bytes; says: string; parts: readonly string[] };
export type Followed = { steps: readonly Step[]; stateRoot: Bytes; blockNumber: bigint; blockHash: Bytes; timestamp: bigint; token: EvmAccount; from: bigint; to: bigint; price: Price; confirmed: boolean };
/** Dollars for one token, times 10^8. */
export type Price = { usdE8: bigint; feed: string; slot: bigint; word: bigint };

const list = (p: Parts, name: string): Bytes[] => { const out: Bytes[] = []; for (let b; (b = p[`${name}[${out.length}]`]) !== undefined;) out.push(b); return out; };
const one = (p: Parts, name: string, size?: number): Bytes => {
  const b = p[name] ?? refuse("Malformed", name, "A part is missing.");
  return size !== undefined && b.length !== size ? refuse("Malformed", name, `This part has ${b.length} bytes and not ${size}.`) : b;
};

/** Where `RollupCore._assertions` and `AnchorStateRegistry.anchorGame` are kept. */
const ASSERTIONS_SLOT = 117n, ANCHOR_GAME_SLOT = 2n;
/** Where a game's own data begins in its code: its creator, the root that it claims, the head of Ethereum it was made at, and the number of the block. */
const GAME_ARGS = 98;
const LATEST_ROUND_SLOT = 13n, ROUNDS_SLOT = 17n;

/** Follow a rollup's state from the beacon root. It returns what was shown, or throws the `Refusal` of the first check that does not hold. */
export function follow(p: Parts, t: Trust): Followed {
  const steps: Step[] = [], step = (title: string, rule: string, hash: Bytes, says: string, ...parts: string[]) => { steps.push({ title, rule, hash, says, parts }); };

  const beacon = one(p, "beacon", 112), root = beaconRoot(beacon);
  if (!same(root, t.beacon)) refuse("BeaconRootMismatch", "beacon", "This is not the beacon block that is taken for final.", t.beacon, root);
  step("Beacon block", "SSZ, SHA-256", root, `slot ${bigLe(beacon.subarray(0, 8))}`, "beacon");
  const payload = one(p, "payload"), branch = one(p, "branch", 128);
  // The payload is field 9 of a body of 16.
  let up = payloadRoot(payload, "payload");
  for (let i = 0; i < 4; i++) { const s = branch.subarray(32 * i, 32 * i + 32); up = 9 >> i & 1 ? pair(s, up) : pair(up, s); }
  if (!same(up, beacon.subarray(80, 112))) refuse("ExecutionPayloadMismatch", "payload", "The beacon block's body has another execution payload.", beacon.subarray(80, 112), up);
  const l1Root = payload.subarray(52, 84);
  step("Ethereum state root", "execution payload in the beacon body", l1Root, `block ${bigLe(payload.subarray(404, 412))}`, "payload", "branch");

  const l2 = t.chain === "base" ? followBase(p, t, l1Root, step) : followOrbit(p, t, l1Root, step);
  const { head } = l2;

  const token = openAccount(head.stateRoot, t.token.address, list(p, "l2.token"), "l2.token");
  if (!same(token.codeHash, t.token.codeHash)) refuse("EvmCodeHashMismatch", "l2.token", "The token has another code.", t.token.codeHash, token.codeHash);
  const from = openSlot(token, t.from.slot, list(p, "l2.from"), "l2.from"), to = openSlot(token, t.to.slot, list(p, "l2.to"), "l2.to");
  step(`${t.token.symbol} storage`, `state trie, then ${t.token.symbol}'s storage trie`, token.storageRoot, "two balances", "l2.token", "l2.from", "l2.to");
  const oracle = openAccount(head.stateRoot, t.oracle, list(p, "l2.oracle"), "l2.oracle");
  let price: Price;
  if (t.chain === "base") {
    const word = openSlot(oracle, 0n, list(p, "l2.price"), "l2.price"), root96 = word & (1n << 160n) - 1n;
    // USDC has 6 places and WETH 18.
    price = { usdE8: root96 * root96 * 10n ** 20n >> 192n, feed: "Uniswap V3 slot0", slot: 0n, word };
  } else {
    const round = openSlot(oracle, LATEST_ROUND_SLOT, list(p, "l2.round"), "l2.round") >> 48n & 0xffff_ffffn, slot = mappingSlot(round, ROUNDS_SLOT);
    const word = openSlot(oracle, slot, list(p, "l2.price"), "l2.price");
    price = { usdE8: word & (1n << 192n) - 1n, feed: `Chainlink round ${round}`, slot, word };
  }
  step("Price", price.feed, oracle.storageRoot, `$${(Number(price.usdE8) / 1e8).toFixed(2)}`, "l2.oracle", "l2.round", "l2.price");
  return { steps, stateRoot: head.stateRoot, blockNumber: head.number, blockHash: head.hash, timestamp: head.timestamp, token, from, to, price, confirmed: l2.confirmed };
}
type Say = (title: string, rule: string, hash: Bytes, says: string, ...parts: string[]) => void;

function followBase(p: Parts, t: Trust, l1Root: Bytes, step: Say): { head: Header; confirmed: boolean } {
  const registry = openAccount(l1Root, t.anchor, list(p, "l1.registry"), "l1.registry"), word = openSlot(registry, ANCHOR_GAME_SLOT, list(p, "l1.anchor"), "l1.anchor");
  if (word === 0n || word >> 160n) refuse("EvmStorageAbsent", "l1.anchor", "The registry names no game.");
  const address = be(word, 20);
  step("AnchorStateRegistry.anchorGame", "Ethereum's state trie, slot 2", registry.storageRoot, `game 0x${hex(address)}`, "l1.registry", "l1.anchor");
  const game = openAccount(l1Root, address, list(p, "l1.game"), "l1.game"), code = one(p, "code"), codeHash = keccak(code);
  if (!same(codeHash, game.codeHash)) refuse("EvmCodeHashMismatch", "code", "The anchor game has another code.", game.codeHash, codeHash);
  const claim = code.subarray(GAME_ARGS + 20, GAME_ARGS + 52), number = big(code.subarray(GAME_ARGS + 84, GAME_ARGS + 116));
  step("Root claim", "in the game's code, under its code hash", claim, `block ${number}`, "l1.game", "code");
  const output = one(p, "output", 128), got = keccak(output);
  if (!same(got, claim) || !zero(output.subarray(0, 32))) refuse("EvmOutputRootMismatch", "output", "These 128 bytes are not what the game claims.", claim, got);
  step("outputRoot", "keccak(version ‖ stateRoot ‖ messagePasserRoot ‖ blockHash)", got, "128 bytes", "output");
  const head = decodeHeader(one(p, "header[0]"), "header[0]");
  if (!same(head.hash, output.subarray(96, 128))) refuse("EvmBlockHashMismatch", "header[0]", "This is not the block of the output root.", output.subarray(96, 128), head.hash);
  if (!same(head.stateRoot, output.subarray(32, 64)) || !head.withdrawalsRoot || !same(head.withdrawalsRoot, output.subarray(64, 96)) || head.number !== number) refuse("EvmOutputRootMismatch", "header[0]", "The output root and its block say different things.", output.subarray(32, 64), head.stateRoot);
  step("Base header", "canonical RLP", head.hash, `block ${head.number}`, "header[0]");
  return { head, confirmed: true };
}

function followOrbit(p: Parts, t: Trust, l1Root: Bytes, step: Say): { head: Header; confirmed: boolean } {
  // `keccak(parent ‖ keccak(abi.encode(AssertionState)) ‖ inbox accumulator)`, and the state is six words: block hash, send root, two places in the inbox, the machine's status and the end of its history.
  const named = one(p, "assertion", 32), parent = one(p, "assertion.parent", 32), state = one(p, "assertion.state", 192), inbox = one(p, "assertion.inbox", 32), got = keccak(parent, keccak(state), inbox);
  if (!same(got, named)) refuse("OrbitConfirmDataMismatch", "assertion.state", "This state is not the one that was asserted.", named, got);
  if (big(state.subarray(128, 160)) !== 1n) refuse("OrbitConfirmDataMismatch", "assertion.state", "The machine did not finish.");
  const rollup = openAccount(l1Root, t.anchor, list(p, "l1.rollup"), "l1.rollup"), node = openSlot(rollup, mappingSlot(big(named), ASSERTIONS_SLOT), list(p, "l1.assertion"), "l1.assertion");
  const status = node >> 200n & 0xffn, made = node >> 128n & (1n << 64n) - 1n;
  if (status !== 1n && status !== 2n) refuse("OrbitConfirmDataMismatch", "l1.assertion", "The rollup has no such assertion.");
  if (t.confirmedOnly && status !== 2n) refuse("OrbitAssertionUnconfirmed", "l1.assertion", "The assertion can still be challenged, and only a confirmed one is taken.", "2", status);
  step("RollupCore._assertions", "Ethereum's state trie, slot 117", rollup.storageRoot, `${status === 2n ? "confirmed" : "pending"}, made in block ${made}`, "l1.rollup", "l1.assertion");
  step("Asserted state", "keccak(parent ‖ keccak(blockHash ‖ sendRoot ‖ …) ‖ inbox)", got, "its first 64 bytes: blockHash ‖ sendRoot", "assertion", "assertion.parent", "assertion.state", "assertion.inbox");
  const raws = list(p, "header");
  if (!raws.length) refuse("Malformed", "header[0]", "No header is given.");
  let want = state.subarray(0, 32), head: Header | undefined;
  raws.forEach((raw, i) => {
    const at = `header[${i}]`, h = decodeHeader(raw, at);
    if (!same(h.hash, want)) refuse(i ? "EvmBlockHashMismatch" : "OrbitConfirmDataMismatch", at, i ? "This is not the parent of the block before it." : "This is not the block that was asserted.", want, h.hash);
    if (!i && !same(h.extra, state.subarray(32, 64))) refuse("OrbitConfirmDataMismatch", at, "The block has another send root.", state.subarray(32, 64), h.extra);
    if (head && h.number !== head.number - 1n) refuse("EvmBlockHashMismatch", at, "A block has not the number before its child's.", head.number - 1n, h.number);
    head = h; want = h.parent;
  });
  step("Robinhood Chain headers", "canonical RLP, each the parent of the last", head!.hash, `${raws.length} header${raws.length > 1 ? "s" : ""} down to block ${head!.number}`, "header");
  return { head: head!, confirmed: status === 2n };
}

// --- Amounts of assets (`net`, `balanced`, `portSolvent`) ---

/** An asset by its 64-bit id. Lamports are 0. A unit of a token of 18 places is 10^9 of its own units here, so that 64 bits hold it. */
export type Balances = readonly (readonly [asset: bigint, amount: bigint])[];
export const SOL = 0n;
export const TOKEN_UNIT = 10n ** 9n;
export const net = (x: Balances, a: bigint) => x.reduce((s, [b, n]) => b === a ? s + n : s, 0n);
/** Every asset adds up to nothing. */
export const balanced = (x: Balances) => x.every(([a]) => net(x, a) === 0n);
const adjust = (port: Balances, by: Balances): Balances => [...new Set([...port, ...by].map(e => e[0]))].map(a => [a, net(port, a) + net(by, a)] as const);

/** `subAsset`: the id of what the account `home` issues itself, never lamports. */
export const subAsset = (home: Bytes, kind: bigint) => bigLe(turboshake256(concat([text("DRGRIGHT/v1"), home, new Uint8Array(50 - home.length), le(kind, 8)]), { D: 0x1f, dkLen: 50 }).subarray(0, 8)) | 1n << 63n;

// --- The parts of a transaction: fields of fixed width, numbers with the lowest byte first ---

type Field = readonly [name: string, bytes: number, kind?: "n" | "i"];
const deltas = (n: number): Field[] => Array.from({ length: n }, (_, i) => [[`asset${i}`, 8, "n"], [`delta${i}`, 8, "i"]] as Field[]).flat();
export const LAYOUT = {
  svm: [["account", 32], ["lamportsBefore", 8, "n"], ["lamportsAfter", 8, "n"], ["mint", 8, "n"], ["tokensBefore", 8, "n"], ["tokensAfter", 8, "n"], ["dataBefore", 32], ["dataAfter", 32]],
  evm: [["account", 32], ["vk", 50], ["nonce", 8, "n"], ["chainId", 8, "n"], ["words", 136], ...deltas(1)],
  pool: [["account", 32], ["nonce", 8, "n"], ["before", 32], ["after", 32], ["nullifier", 32], ["note", 32], ...deltas(3)],
  venue: [["account", 32], ["nonce", 8, "n"], ["before", 32], ["after", 32], ["lots", 8, "n"], ["floor", 8, "n"], ["cap", 8, "n"], ...deltas(3)],
  vc: [["scope", 32], ["scopeTag", 32], ["attributes", 32], ["holder", 32], ["schema", 8, "n"], ["budget", 8, "n"], ["ops", 8, "n"], ["salt", 32], ["port", 32]],
} as const satisfies Record<string, readonly Field[]>;
export type LegName = keyof typeof LAYOUT;
type Values = Record<string, Bytes | bigint>;
const size = (of: readonly Field[]) => of.reduce((n, f) => n + f[1], 0);
function pack(name: LegName, v: Values): Bytes {
  return concat((LAYOUT[name] as readonly Field[]).map(([f, n]) => { const x = v[f]; if (typeof x === "bigint") return le(x, n); if (x?.length !== n) throw new Error(`${name}.${f} has ${x?.length} bytes and not ${n}.`); return x; }));
}
/** Which field of a leg a byte is of. */
export function fieldAt(part: string, byte: number): string | undefined {
  if (!(part in LAYOUT)) return undefined;
  let at = 0;
  for (const [f, n] of LAYOUT[part as LegName] as readonly Field[]) if (byte < (at += n)) return f;
  return undefined;
}
export class Leg {
  readonly #v = new Map<string, Bytes>(); readonly name: LegName;
  constructor(name: LegName, b: Bytes) {
    this.name = name; let at = 0;
    if (b.length !== size(LAYOUT[name])) refuse("Malformed", name, `This part has ${b.length} bytes and not ${size(LAYOUT[name])}.`);
    for (const [f, n] of LAYOUT[name] as readonly Field[]) this.#v.set(f, b.subarray(at, at += n));
  }
  b(f: string): Bytes { return this.#v.get(f)!; }
  n(f: string): bigint { return bigLe(this.b(f)); }
  get deltas(): Balances { const out: (readonly [bigint, bigint])[] = []; for (let i = 0; this.#v.has(`asset${i}`); i++) if (!zero(this.b(`asset${i}`)) || !zero(this.b(`delta${i}`))) out.push([this.n(`asset${i}`), signed(this.b(`delta${i}`))]); return out; }
}

// --- The leg of an EVM state (`Weth9BlockCircuit`) ---

export const CHUNK_WORDS = 84;
/** The posted words of a batch of transfers: a header, three words for each holder, five for each transfer, and zeros up to a chunk. */
export function batchWords(holders: readonly Bytes[], transfers: readonly { from: number; to: number; amount: bigint }[]): Bytes {
  const w = [BigInt(holders.length) + (BigInt(transfers.length) << 32n), ...holders.flatMap(h => limbs(big(h), 3)), ...transfers.flatMap(t => [BigInt(t.from) + (BigInt(t.to) << 32n), ...limbs(t.amount, 4)])];
  while (w.length % CHUNK_WORDS) w.push(0n);
  return concat(w.map(x => le(x, 8)));
}
const limbs = (n: bigint, k: number) => Array.from({ length: k }, (_, i) => n >> BigInt(64 * i) & 0xffff_ffff_ffff_ffffn);
/** `digestOf`: Keccak-256 of the digests of the chunks of 672 bytes. */
export const batchDigest = (b: Bytes) => keccak(...Array.from({ length: b.length / (8 * CHUNK_WORDS) }, (_, i) => keccak(b.subarray(i * 8 * CHUNK_WORDS, (i + 1) * 8 * CHUNK_WORDS))));
/** The seventeen public words: the state roots before and after, the token, the batch's digest and the number of transfers. */
export const publicWords = (before: Bytes, after: Bytes, token: Bytes, digest: Bytes, count: bigint) => concat([before, after, le(big(token), 32), digest, le(count, 8)]);

/** `mosaicVkDigest`: TurboSHAKE256 of `"SSQMOSVK1"`, a description and a structure root, each after its length. */
export function mosaicVk(description: Bytes, structure: Bytes): Bytes {
  const framed = (b: Bytes) => concat([le(BigInt(b.length), 8), b]);
  return turboshake256(concat([framed(text("SSQMOSVK1")), framed(description), framed(structure)]), { D: 0x1f, dkLen: 50 });
}
/** The key that this page gives its EVM account. It names the shape of the statement (public words, words to a chunk, holders, transfers) and the token's code, and it is no compiled circuit's. */
export const shapeVk = (tokenCode: Bytes) => mosaicVk(concat([17n, 84n, 2n, 1n].map(n => le(n, 8))), tokenCode);

/** The state root once `amount` went from one holder to the other: the two words written in the token's storage, the storage root in its account, the account in the state. */
export function transferRoot(p: Parts, t: Trust, f: Followed, amount: bigint): Bytes {
  if (f.from < amount) refuse("EvmStorageUnderflow", "evm.batch", "The sender has less than the transfer takes: the token's own subtraction would fail.", `at most ${f.from}`, amount);
  if (f.to + amount >= 1n << 256n) refuse("EvmBatchMismatch", "evm.batch", "The recipient's balance would pass 2^256.");
  if (f.from === amount || f.to === 0n) refuse("MptPathInvalid", "evm.batch", "This page writes words that are there before and after, and takes no leaf out or in.");
  const storage = new Opened(list(p, "l2.from"), list(p, "l2.to")), word = (n: bigint) => rlpBytes(least(n));
  let root = storage.write(f.token.storageRoot, slotKey(t.from.slot), word(f.from - amount), "l2.from");
  root = storage.write(root, slotKey(t.to.slot), word(f.to + amount), "l2.to");
  return new Opened(list(p, "l2.token")).write(f.stateRoot, accountKey(t.token.address), encodeAccount({ ...f.token, storageRoot: root }), "l2.token");
}

// --- The market's leg ---

export type LadderTerms = { kind: "ladder"; bins: readonly DarkLadderBin[]; cursor: number; lotLamports: bigint; asset: bigint };
export type CollarTerms = { kind: "collar"; asset: bigint; usd: bigint; right: bigint; spotUsdE8: bigint };
export type VenueTerms = LadderTerms | CollarTerms;

const least0 = (n: bigint, a: bigint, b: bigint) => n < a ? a : n > b ? b : n;
/** What a collar over `units` of the token pays its holder at a price, in millionths of a dollar, and what is left of its backing: the tokens, and `floor` dollars for each. Prices are in cents. */
export function settleCollar(units: bigint, floor: bigint, cap: bigint, cents: bigint): { holder: bigint; dealer: bigint; backing: bigint } {
  const worth = (c: bigint) => units * c * 10n ** 4n / TOKEN_UNIT, holder = worth(least0(cents, floor, cap)), backing = worth(cents) + worth(floor);
  return { holder, dealer: backing - holder, backing };
}
export const COLLAR_LIQUIDITY = 400_000_000n;
/** The dealer's price of the collar beside the token: the holder buys what lies under the floor and sells what lies over the cap, as hat functions on five prices, so the payoff is met at every price between. */
export function quoteCollar(units: bigint, floor: bigint, cap: bigint, spotUsdE8: bigint) {
  const spot = spotUsdE8 / 10n ** 6n, lo = spot / 2n, hi = spot * 3n / 2n;
  if (!(lo < floor && floor < spot && spot < cap && cap < hi) || units <= 0n) refuse("VenueQuoteMismatch", "venue", "A collar has its floor under the price and its cap over it, both within half the price.", `${lo} < floor < ${spot} < cap < ${hi}`, `${floor}, ${cap}`);
  // The dealer sums over the integers of a domain, so prices are in dollars there and the strikes are whole dollars.
  const D = 100n, at = [lo / D, floor / D, spot / D, cap / D, hi / D];
  if (floor % D || cap % D || at.some((x, i) => i > 0 && x <= at[i - 1]!)) refuse("VenueQuoteMismatch", "venue", "The strikes are whole dollars, apart from each other and from the price.");
  const delta = at.map(x => units * (least0(x, at[1]!, at[3]!) - x) * 10n ** 6n / TOKEN_UNIT);
  const q = quoteScoringDealerSpline({ knots: buildClampedKnots(at[0]!, at[4]!, at.slice(1, 4), 1), degree: 1, dealerInventoryAtoms: [900_000_000n, 300_000_000n, 0n, 300_000_000n, 900_000_000n], bAtoms: COLLAR_LIQUIDITY, deltaLegsAtoms: delta, setUnitAtoms: 1_000_000n });
  return { ...q, strikes: at, deltaAtoms: delta };
}

type VenueSays = { deltas: Balances; reserve: Balances };
function venueSays(v: VenueTerms, lots: bigint, floor: bigint, cap: bigint): VenueSays {
  if (v.kind === "ladder") {
    if (floor || cap) refuse("VenueQuoteMismatch", "venue", "A ladder has no floor and no cap.");
    const total = BigInt(v.bins.reduce((n, b) => n + b.lots, 0));
    if (lots === 0n || lots > total - BigInt(v.cursor)) refuse("VenueQuoteMismatch", "venue", "The ladder has not so many lots.", `1 to ${total - BigInt(v.cursor)}`, lots);
    return { deltas: [[v.asset, quoteDarkLadderLocal(v.bins, v.cursor, Number(lots)).tradePaymentLamports], [SOL, -lots * v.lotLamports]], reserve: [] };
  }
  const q = quoteCollar(lots, floor, cap, v.spotUsdE8);
  if (!q.certAfter.valid) refuse("VenueQuoteMismatch", "venue", "The dealer's price is not in the hull of the payoffs.");
  return { deltas: [[v.asset, lots], [v.usd, q.totalOutlayAtoms], [v.right, -lots]], reserve: [[v.usd, settleCollar(lots, floor, cap, floor).holder]] };
}

// --- The port of a credential (`vc_bus_port_commit`) ---

const vcPort = (l: { n(f: string): bigint; b(f: string): Bytes }) => turbo("DRGLINK/BUS/v1", le(l.n("schema"), 8), l.b("attributes"), l.b("holder"), le(l.n("budget"), 8), le(l.n("ops"), 8), l.b("salt"));

// --- The state, and one transaction ---

type VkState = { nonce: bigint; port: Balances };
export type State = {
  svm: { account: Bytes; lamports: bigint; mint: bigint; tokens: bigint; data: Bytes };
  evm: VkState & { account: Bytes; vk: Bytes; commitment: Bytes; asset: bigint };
  pool: VkState & { account: Bytes; commitment: Bytes; spent: readonly string[] };
  venue: VkState & { account: Bytes; commitment: Bytes; terms: VenueTerms };
  fees: bigint; done: readonly string[];
  /** Whoever the transaction is of: the address that signs it. */
  maker: Bytes;
  /** Whether the token is one that only a holder of a credential may take. */
  gated: boolean;
};
/** One digest of all of a state, to see whether anything changed. */
export const stateDigest = (s: State): Bytes => keccak(text(JSON.stringify(s, (_, v) => typeof v === "bigint" ? String(v) + "n" : v instanceof Uint8Array ? hex(v) : v)));

export const poolCommitment = (before: Bytes, l: Pick<Leg, "b" | "deltas">) => turbo("SSQPAGE/POOL/v1", before, l.b("nullifier"), l.b("note"), ...l.deltas.flatMap(([a, n]) => [le(a, 8), le(n, 8)]));
const venueCommitment = (before: Bytes, l: Pick<Leg, "b" | "deltas">) => turbo("SSQPAGE/VENUE/v1", before, l.b("lots"), l.b("floor"), l.b("cap"), ...l.deltas.flatMap(([a, n]) => [le(a, 8), le(n, 8)]));

export const TX_PARTS = ["svm", "evm", "evm.batch", "pool", "venue", "vc", "terms", "fee"] as const;
/** The digest of a transaction: all its parts, each after its name and length. */
export const txDigest = (p: Parts) => keccak(...TX_PARTS.flatMap(n => p[n] ? [text(n), Uint8Array.of(0), le(BigInt(p[n]!.length), 4), p[n]!] : []));
const EXEC_TYPE = "AtomicExec(bytes32 order,bytes32 transaction,bytes32 anchorState)", DOMAIN_TYPE = "EIP712Domain(string name,string version,uint256 chainId)";
/** What the maker's Ethereum wallet is asked to sign, for `eth_signTypedData_v4`. */
export const typedExec = (chainId: bigint, order: Bytes, tx: Bytes, anchor: Bytes) => ({
  types: { EIP712Domain: [{ name: "name", type: "string" }, { name: "version", type: "string" }, { name: "chainId", type: "uint256" }], AtomicExec: [{ name: "order", type: "bytes32" }, { name: "transaction", type: "bytes32" }, { name: "anchorState", type: "bytes32" }] },
  primaryType: "AtomicExec" as const, domain: { name: "Solana2 atomic transaction", version: "1", chainId: String(chainId) },
  message: { order: "0x" + hex(order), transaction: "0x" + hex(tx), anchorState: "0x" + hex(anchor) },
});
export const execDigest = (chainId: bigint, order: Bytes, tx: Bytes, anchor: Bytes) => keccak(Uint8Array.of(0x19, 1),
  keccak(keccak(text(DOMAIN_TYPE)), keccak(text("Solana2 atomic transaction")), keccak(text("1")), be(chainId, 32)), keccak(keccak(text(EXEC_TYPE)), order, tx, anchor));
export const addressOf = (secret: Bytes) => keccak(secp256k1.getPublicKey(secret, false).subarray(1)).slice(12);
/** `r ‖ s ‖ v`, with `v` 27 or 28. */
export const signExec = (secret: Bytes, digest: Bytes) => { const s = secp256k1.sign(digest, secret, { prehash: false, format: "recovered" }); return concat([s.subarray(1), Uint8Array.of(27 + s[0]!)]); };
function signer(digest: Bytes, sig: Bytes): Bytes | null {
  const v = sig[64]! - 27;
  if (v !== 0 && v !== 1) return null;
  try {
    // One signature has one form: `s` is in the lower half (EIP-2).
    if (big(sig.subarray(32, 64)) > secp256k1.Point.Fn.ORDER / 2n) return null;
    return keccak(secp256k1.Point.fromBytes(secp256k1.recoverPublicKey(concat([Uint8Array.of(v), sig.subarray(0, 64)]), digest, { prehash: false })).toBytes(false).subarray(1)).slice(12);
  } catch { return null; }
}
/** What the order is called: an escrow's id for its terms, or the hash of a collar's. */
const orderOf = (p: Parts) => p.terms ? keccak(text("DRGXC/TERMS/v1"), p.terms) : keccak(text("SSQPAGE/COLLAR/v1"), p.venue!);

export type FlowRow = { name: string; part: LegName | "fee"; deltas: Balances };
export type Executed = { state: State; tx: Bytes; order: Bytes; digest: Bytes; rows: readonly FlowRow[]; publicWords: Bytes; stateAfter: Bytes };

/** What each part of a transaction moves, as its bytes say it, whether or not they are any good. */
export function flowRows(s: State, p: Parts, t: Trust): readonly FlowRow[] {
  const [svm, evm, pool, venue] = (["svm", "evm", "pool", "venue"] as const).map(n => new Leg(n, one(p, n))) as [Leg, Leg, Leg, Leg];
  const written: Balances = [[SOL, svm.n("lamportsAfter") - s.svm.lamports], ...(s.svm.mint ? [[s.svm.mint, svm.n("tokensAfter") - s.svm.tokens] as const] : [])];
  return [{ name: "Solana account", part: "svm", deltas: written }, { name: `${t.name} state`, part: "evm", deltas: evm.deltas }, { name: "Shielded pool", part: "pool", deltas: pool.deltas },
    { name: s.venue.terms.kind === "ladder" ? "Ladder" : "Collar dealer", part: "venue", deltas: venue.deltas }, { name: "Fee", part: "fee", deltas: [[SOL, bigLe(one(p, "fee", 8))]] }];
}

/** One transaction on `s`: the state after it, or the `Refusal` of the first check that does not hold. `s` is never changed, so what is refused leaves everything as it was. */
export function exec(s: State, p: Parts, t: Trust, f: Followed): Executed {
  const svm = new Leg("svm", one(p, "svm")), evm = new Leg("evm", one(p, "evm")), pool = new Leg("pool", one(p, "pool")), venue = new Leg("venue", one(p, "venue")), batch = one(p, "evm.batch", 8 * CHUNK_WORDS), fee = bigLe(one(p, "fee", 8));

  // The write of a Solana account: it is the account as it was, and nothing but its balances changes.
  if (!same(svm.b("account"), s.svm.account) || svm.n("lamportsBefore") !== s.svm.lamports || svm.n("mint") !== s.svm.mint || svm.n("tokensBefore") !== s.svm.tokens || !same(svm.b("dataBefore"), s.svm.data)) refuse("SvmWriteMismatch", "svm", "The account was not so before.");
  if (!same(svm.b("dataAfter"), s.svm.data)) refuse("SvmWriteMismatch", "svm", "A transfer changes no data and no owner.", s.svm.data, svm.b("dataAfter"));
  if (!s.svm.mint && svm.n("tokensAfter")) refuse("SvmWriteMismatch", "svm", "This account has no tokens.");

  const leg = (l: Leg, v: VkState & { account: Bytes }) => {
    if (!same(l.b("account"), v.account)) refuse("Malformed", l.name, "The leg is of another account.", v.account, l.b("account"));
    if (l.n("nonce") !== v.nonce) refuse("NonceMismatch", l.name, "A leg is for the account's next count.", v.nonce, l.n("nonce"));
  };

  // The leg of the EVM state.
  leg(evm, s.evm);
  if (!same(evm.b("vk"), s.evm.vk)) refuse("VkMismatch", "evm", "The leg is under another key than the account's.", s.evm.vk, evm.b("vk"));
  if (evm.n("chainId") !== t.chainId) refuse("EvmBatchMismatch", "evm", "The leg is of another chain.", t.chainId, evm.n("chainId"));
  if (!same(s.evm.commitment, f.stateRoot)) refuse("EvmStateRootMismatch", "evm", "The account's state is not the one that was followed.", s.evm.commitment, f.stateRoot);
  const amount = big(batch.slice(64, 96).reverse());
  if (!same(batch, batchWords([t.from.address, t.to.address], [{ from: 0, to: 1, amount }]))) refuse("EvmBatchMismatch", "evm.batch", "The posted words are not one transfer between the two holders.");
  const after = transferRoot(p, t, f, amount), words = publicWords(f.stateRoot, after, t.token.address, batchDigest(batch), 1n);
  if (!same(evm.b("words"), words)) {
    const at = evm.b("words").findIndex((x, i) => x !== words[i]);
    refuse(at < 64 ? "EvmStateRootMismatch" : "EvmBatchMismatch", "evm", at < 32 ? "The leg begins at another state root." : at < 64 ? "The state root after the transfer is another." : "The leg is of another token, batch or number of transfers.", words.subarray(at & ~31, (at & ~31) + 32), evm.b("words").subarray(at & ~31, (at & ~31) + 32));
  }
  if (amount % TOKEN_UNIT) refuse("EvmBatchMismatch", "evm.batch", "The amount is no whole number of the ledger's units.");
  const out = evm.deltas;
  if (out.length !== 1 || out[0]![0] !== s.evm.asset || out[0]![1] !== -amount / TOKEN_UNIT) refuse("EvmBatchMismatch", "evm", "What the account gives is not what the transfer moved.", -amount / TOKEN_UNIT, out[0]?.[1]);

  // The port of the credential, where the token asks for one.
  if (s.gated) {
    const missing = (why: string, a?: Bytes, b?: Bytes) => refuse("VcCompliancePortMissing", "vc", why, a, b);
    const vc = new Leg("vc", p.vc ?? missing("This token goes to nobody without a credential's port, and there is none."));
    if (!zero(vc.b("scope")) || !zero(vc.b("scopeTag"))) missing("The presentation has a scope or a tag, by which two of them could be joined.", new Uint8Array(32), zero(vc.b("scope")) ? vc.b("scopeTag") : vc.b("scope"));
    if (!same(vc.b("holder"), pool.b("note"))) missing("The credential was shown for another note.", pool.b("note"), vc.b("holder"));
    const port = vcPort(vc);
    if (!same(port, vc.b("port"))) missing("The port is not the commitment of what it opens to.", port, vc.b("port"));
    if (vc.n("ops") === 0n || vc.n("budget") < amount / TOKEN_UNIT) missing("The credential's grant does not go so far.");
  } else if (p.vc) refuse("Malformed", "vc", "This token asks for no credential.");

  // The leg of the pool.
  leg(pool, s.pool);
  if (!same(pool.b("before"), s.pool.commitment)) refuse("PoolCommitmentMismatch", "pool", "The pool has moved on.", s.pool.commitment, pool.b("before"));
  if (s.pool.spent.includes(hex(pool.b("nullifier")))) refuse("NullifierSpent", "pool", "The note was spent before.", undefined, pool.b("nullifier"));
  const poolAfter = poolCommitment(s.pool.commitment, pool);
  if (!same(pool.b("after"), poolAfter)) refuse("PoolCommitmentMismatch", "pool", "The pool after the leg is another.", poolAfter, pool.b("after"));

  // The leg of the market.
  leg(venue, s.venue);
  const says = venueSays(s.venue.terms, venue.n("lots"), venue.n("floor"), venue.n("cap")), asks = says.deltas, said = venue.deltas;
  if (asks.length !== said.length || asks.some(([a, n], i) => said[i]![0] !== a || said[i]![1] !== n)) {
    const i = Math.max(0, asks.findIndex(([a, n], j) => said[j]?.[0] !== a || said[j]?.[1] !== n));
    refuse("VenueQuoteMismatch", "venue", "The market's own price is another.", asks[i]?.join(": "), said[i]?.join(": "));
  }
  if (!same(venue.b("before"), s.venue.commitment)) refuse("VenueQuoteMismatch", "venue", "The market has moved on.", s.venue.commitment, venue.b("before"));
  const venueAfter = venueCommitment(s.venue.commitment, venue);
  if (!same(venue.b("after"), venueAfter)) refuse("VenueQuoteMismatch", "venue", "The market after the leg is another.", venueAfter, venue.b("after"));

  // No account gives what it has not. The market alone may owe, and only what it issues itself.
  const ports = { evm: adjust(s.evm.port, evm.deltas), pool: adjust(s.pool.port, pool.deltas), venue: adjust(s.venue.port, venue.deltas) }, own = s.venue.terms.kind === "collar" ? s.venue.terms.right : undefined;
  for (const n of ["evm", "pool", "venue"] as const) for (const [a, x] of ports[n]) if (x < (n === "venue" ? net(says.reserve, a) : 0n) && !(n === "venue" && a === own)) refuse("PortInsolvent", n, "The account would not have what it gives, or what it has to keep.", net(says.reserve, a), x);

  // What it moves in all.
  const rows = flowRows(s, p, t);
  const flow = rows.flatMap(r => r.deltas);
  if (!balanced(flow)) { const a = flow.find(([x]) => net(flow, x) !== 0n)![0]; refuse("AtomicFlowUnbalanced", "flow", `Asset ${a} does not add up to nothing.`, 0n, net(flow, a)); }

  // And it is what the maker signed.
  if (s.venue.terms.kind === "ladder") {
    const o = one(p, "terms", TERMS);
    if (big(o.subarray(128, 144)) !== amount || big(o.subarray(176, 192)) !== net(pool.deltas, SOL) || !same(o.subarray(296, 328), pool.b("note")) || !same(o.subarray(236, 256), s.maker)) refuse("IntentTermsMismatch", "terms", "The order asks for something else than the transaction does.");
  }
  const tx = txDigest(p), order = orderOf(p), digest = execDigest(t.chainId, order, tx, f.stateRoot), by = signer(digest, one(p, "signature", 65));
  if (!by || !same(by, s.maker)) refuse("IntentSignatureMismatch", "signature", "The maker did not sign this transaction.", s.maker, by ?? "no address");
  if (s.done.includes(hex(tx))) refuse("AlreadyDone", "signature", "This transaction was done before.", undefined, tx);

  const next = <T extends VkState>(v: T, port: Balances): T => ({ ...v, nonce: v.nonce + 1n, port });
  return { tx, order, digest, rows, publicWords: words, stateAfter: after, state: {
    ...s, svm: { ...s.svm, lamports: svm.n("lamportsAfter"), tokens: svm.n("tokensAfter") }, evm: { ...next(s.evm, ports.evm), commitment: after },
    pool: { ...next(s.pool, ports.pool), commitment: poolAfter, spent: [...s.pool.spent, hex(pool.b("nullifier"))] }, venue: { ...next(s.venue, ports.venue), commitment: venueAfter }, fees: s.fees + fee, done: [...s.done, hex(tx)] } };
}

export type Verdict = { ok: true; followed: Followed; executed: Executed; ms: number } | { ok: false; refusal: Refusal; ms: number; followed?: Followed };
/** All of it: the state followed from the beacon root, and the transaction on it. */
export function verify(s: State, p: Parts, t: Trust): Verdict {
  const t0 = performance.now(); let followed: Followed | undefined;
  try { followed = follow(p, t); const executed = exec(s, p, t, followed); return { ok: true, followed, executed, ms: performance.now() - t0 }; }
  catch (e) { if (!(e instanceof Refusal)) throw e; return { ok: false, refusal: e, ms: performance.now() - t0, ...(followed && { followed }) }; }
}

// --- What this page puts together ---

/** What `scripts/interchain-capture.mjs` took from the public nodes of the two chains and of Ethereum. */
export type Capture = {
  taken: string; beaconRoot: string;
  chains: Record<ChainName, { chainId: number; name: string; anchor: string; token: { address: string; symbol: string; codeHash: string }; from: { address: string; slot: string }; to: { address: string; slot: string }; oracle: string; parts: Record<string, string> }>;
  shared: Record<string, string>;
};
export function trustOf(c: Capture, chain: ChainName, confirmedOnly = false): Trust {
  const x = c.chains[chain], h = (a: { address: string; slot: string }): Holding => ({ address: unhex(a.address), slot: BigInt(a.slot) });
  return { chain, chainId: BigInt(x.chainId), name: x.name, beacon: unhex(c.beaconRoot), anchor: unhex(x.anchor), token: { address: unhex(x.token.address), symbol: x.token.symbol, codeHash: unhex(x.token.codeHash) }, from: h(x.from), to: h(x.to), oracle: unhex(x.oracle), confirmedOnly };
}
export const partsOf = (c: Capture, chain: ChainName): Parts => Object.fromEntries(Object.entries({ ...c.shared, ...c.chains[chain].parts }).map(([n, h]) => [n, unhex(h)]));

const named = (s: string) => turbo("SSQPAGE/NAME/v1", text(s));
/** Lots of a hundredth of a SOL, each at a price in units of 10^9 wei. The ladder is this page's, and so are its prices. */
export const LADDER: readonly DarkLadderBin[] = [[0, 580_000n, 40], [1, 584_000n, 60], [0, 588_000n, 80], [2, 593_000n, 100], [1, 599_000n, 90], [0, 606_000n, 70], [2, 614_000n, 60]]
  .map(([owner, price, lots], binIndex) => ({ binIndex, owner: Number(owner), ownerLabel: ["LP Alpha", "LP Beta", "LP Gamma"][Number(owner)]!, priceLamports: BigInt(price!), lots: Number(lots) }));
export const LOT_LAMPORTS = 10_000_000n, LADDER_CURSOR = 60, FEE = 5_000n, TIP_LAMPORTS = 500_000n, TIP_USD = 20_000n;
/** The ids that this page's ledger gives to what it holds. */
export const ASSET = { WETH: 8453_0001n, NVDA: 4663_0001n, USD: 4663_0002n } as const;
const VENUE_HOME = named("venue"), COLLAR_RIGHT = subAsset(VENUE_HOME, 1n);
export const assetName = (a: bigint) => a === SOL ? "SOL" : a === ASSET.WETH ? "WETH" : a === ASSET.NVDA ? "NVDA" : a === ASSET.USD ? "USD" : a === COLLAR_RIGHT ? "Collar right" : String(a);
export const assetPlaces = (a: bigint) => a === ASSET.USD ? 6 : 9;

/** The page's ledger before the transaction. Its EVM account stands at the state root that was followed. */
export function startState(chain: ChainName, t: Trust, f: Followed, maker: Bytes): State {
  const ladder = chain === "base", bought = quoteDarkLadderLocal(LADDER, 0, LADDER_CURSOR).tradePaymentLamports, lots = BigInt(LADDER.reduce((n, b) => n + b.lots, 0) - LADDER_CURSOR), asset = ladder ? ASSET.WETH : ASSET.NVDA;
  return {
    svm: { account: named("relayer"), lamports: 2_000_000_000n, mint: ladder ? 0n : ASSET.USD, tokens: ladder ? 0n : 50_000_000n, data: named("token account") },
    evm: { account: named("evm " + chain), vk: shapeVk(t.token.codeHash), commitment: f.stateRoot, asset, nonce: 7n, port: [[asset, 200_000_000_000n]] },
    pool: { account: named("pool"), commitment: named("pool root"), spent: [], nonce: 41n, port: [[SOL, 900_000_000_000n], [ASSET.USD, 5_000_000_000n]] },
    venue: ladder ? { account: VENUE_HOME, commitment: named("ladder"), nonce: 12n, port: [[asset, bought], [SOL, lots * LOT_LAMPORTS]], terms: { kind: "ladder", bins: LADDER, cursor: LADDER_CURSOR, lotLamports: LOT_LAMPORTS, asset } }
      : { account: VENUE_HOME, commitment: named("collar"), nonce: 12n, port: [[ASSET.USD, 20_000_000_000n]], terms: { kind: "collar", asset, usd: ASSET.USD, right: COLLAR_RIGHT, spotUsdE8: f.price.usdE8 } },
    fees: 0n, done: [], maker, gated: !ladder,
  };
}

export type Wish = { kind: "swap"; lots: bigint } | { kind: "collar"; units: bigint; floor: bigint; cap: bigint };
/** What is wrong on purpose. Whoever makes it signs it too, so it is not the signature that refuses it. */
export type Fault = "svm.credit" | "evm.overdraw" | "evm.root" | "pool.inflate" | "venue.underpay" | "vc.absent" | "vc.scope";
export const EXPIRY = 1_900_000_000n;
/** The page's own name for an escrow. None is deployed on Base. */
export const ESCROW_ORIGIN = named("escrow on Base"), PROGRAM = named("vault program"), GENESIS = named("genesis");

/** A transaction for a wish, all parts of it, signed. */
export function compose(s: State, proof: Parts, t: Trust, f: Followed, w: Wish, secret: Bytes, fault?: Fault): Parts {
  const put = (name: LegName, v: Values) => { p[name] = pack(name, v); }, p: Record<string, Bytes> = { ...proof };
  const lots = w.kind === "swap" ? w.lots : w.units, floor = w.kind === "collar" ? w.floor : 0n, cap = w.kind === "collar" ? w.cap : 0n;
  const market = venueSays(s.venue.terms, lots, floor, cap).deltas, asset = s.evm.asset;
  let units = net(market, asset);
  if (fault === "evm.overdraw") units = f.from / TOKEN_UNIT + 1n;
  const amount = units * TOKEN_UNIT, batch = batchWords([t.from.address, t.to.address], [{ from: 0, to: 1, amount }]);
  const root = fault === "evm.overdraw" ? f.stateRoot : transferRoot(proof, t, f, fault === "evm.root" ? amount + TOKEN_UNIT : amount);
  const flat = (x: Balances, n: number): Values => Object.fromEntries(Array.from({ length: n }, (_, i) => [[`asset${i}`, x[i]?.[0] ?? 0n], [`delta${i}`, x[i]?.[1] ?? 0n]]).flat());

  const usd = s.svm.mint !== 0n;
  put("svm", { account: s.svm.account, lamportsBefore: s.svm.lamports, lamportsAfter: s.svm.lamports + (usd ? -FEE : TIP_LAMPORTS) + (fault === "svm.credit" ? 1n : 0n), mint: s.svm.mint, tokensBefore: s.svm.tokens, tokensAfter: s.svm.tokens + (usd ? TIP_USD : 0n), dataBefore: s.svm.data, dataAfter: s.svm.data });
  p["evm.batch"] = batch;
  put("evm", { account: s.evm.account, vk: s.evm.vk, nonce: s.evm.nonce, chainId: t.chainId, words: publicWords(f.stateRoot, root, t.token.address, batchDigest(batch), 1n), ...flat([[asset, -units]], 1) });
  p.fee = le(FEE, 8);

  let got: Balances = w.kind === "swap" ? [[SOL, -net(market, SOL) - TIP_LAMPORTS - FEE]] : [[ASSET.USD, -net(market, ASSET.USD) - TIP_USD], [COLLAR_RIGHT, lots]];
  if (fault === "pool.inflate") got = got.map(([a, n], i) => [a, i === got.length - 1 ? n + 1n : n] as const);
  const seed = turbo("SSQPAGE/NOTE/v1", secret, le(lots, 8), le(floor, 8), le(cap, 8)), nullifier = turbo("SSQPAGE/NULLIFIER/v1", seed), note = turbo("SSQPAGE/COMMIT/v1", seed, ...got.flatMap(([a, n]) => [le(a, 8), le(n, 8)]));
  const pool: Values = { account: s.pool.account, nonce: s.pool.nonce, before: s.pool.commitment, after: new Uint8Array(32), nullifier, note, ...flat(got, 3) };
  put("pool", { ...pool, after: poolCommitment(s.pool.commitment, new Leg("pool", pack("pool", pool))) });

  const paid = fault === "venue.underpay" ? market.map(([a, n], i) => [a, i === 1 ? n - 1n : n] as const) : market;
  const venue: Values = { account: s.venue.account, nonce: s.venue.nonce, before: s.venue.commitment, after: new Uint8Array(32), lots, floor, cap, ...flat(paid, 3) };
  put("venue", { ...venue, after: venueCommitment(s.venue.commitment, new Leg("venue", pack("venue", venue))) });

  if (s.gated && fault !== "vc.absent") {
    const vc: Values = { scope: fault === "vc.scope" ? named("a venue that wants to know you again") : new Uint8Array(32), scopeTag: new Uint8Array(32), attributes: named("attributes, salted by the issuer"), holder: note, schema: 1n, budget: units, ops: 1n, salt: turbo("SSQPAGE/SALT/v1", seed), port: new Uint8Array(32) };
    put("vc", { ...vc, port: vcPort(new Leg("vc", pack("vc", vc))) });
  }
  if (w.kind === "swap") p.terms = terms(planOf(s, amount, got[0]![1], nullifier, note));
  p.signature = signExec(secret, execDigest(t.chainId, orderOf(p), txDigest(p), f.stateRoot));
  return p;
}
const planOf = (s: State, wei: bigint, lamports: bigint, nullifier: Bytes, note: Bytes): Plan => ({ origin: ESCROW_ORIGIN, maker: s.maker, wei, scope: named("vault"), lamports, account: named("account"), back: named("back"), expiry: EXPIRY, nullifier, note, memo: named("memo") });


/** One bit of one part turned. */
export function flip(p: Parts, part: string, byte: number, bit: number): Parts {
  const b = p[part]!.slice(); b[byte] = b[byte]! ^ 1 << bit;
  return { ...p, [part]: b };
}

// --- The way back to Base (`WhirOrderGate`, `OrderEscrow`) ---

export const RECORD_LEVELS = 16;
const RECORDS_TAG = concat([text("DRGXC/RECORDS/v1"), new Uint8Array(16)]);
/** The record of a fill: 101 bytes, and the hash by which the gate knows it. */
export const fillRecord = (order: Bytes, at: bigint, payer: Bytes, payee: Bytes) => concat([text("JSP2REV1"), order, Uint8Array.of(1), be(at, 8), payer, payee]);
const recordAddress = (order: Bytes) => named("record " + hex(order));
export const recordLeaf = (order: Bytes, record: Bytes) => keccak(text("JSP2REV1/ACCOUNT/v1"), PROGRAM, GENESIS, recordAddress(order), record);
/** The root over records at the first places of a tree of 65,536, and the path of the one at `index`. */
export function recordTree(leaves: readonly Bytes[], index: number): { root: Bytes; path: Bytes } {
  let row = [...leaves], empty: Bytes = new Uint8Array(32), at = index; const path: Bytes[] = [];
  for (let i = 0; i < RECORD_LEVELS; i++) {
    path.push(row[at ^ 1] ?? empty);
    row = Array.from({ length: Math.ceil(row.length / 2) }, (_, j) => keccak(row[2 * j]!, row[2 * j + 1] ?? empty));
    empty = keccak(empty, empty); at >>= 1;
  }
  return { root: row[0]!, path: concat(path) };
}
/** The statement that the gate's verifier would be asked to take a proof of. */
export const batchStatement = (seq: bigint, root: Bytes) => keccak(RECORDS_TAG, PROGRAM, GENESIS, be(seq, 32), root);
/** What `settle` pays, given a root that the gate has: the order's ether to the payee of a fill that was in time. */
export function settle(order: Bytes, termsBytes: Bytes, record: Bytes, index: number, path: Bytes, root: Bytes): { to: Bytes; wei: bigint } {
  const bad = (part: string, why: string, a?: Bytes, b?: Bytes) => refuse("RecordPathMismatch", part, why, a, b);
  if (record.length !== 101 || path.length !== 32 * RECORD_LEVELS || index < 0 || index >= 1 << RECORD_LEVELS) bad("record", "A record has 101 bytes, and its path 16 hashes.");
  let h = recordLeaf(order, record), at = index;
  for (let i = 0; i < RECORD_LEVELS; i++) { const s = path.subarray(32 * i, 32 * i + 32); h = at & 1 ? keccak(s, h) : keccak(h, s); at >>= 1; }
  if (!same(h, root)) bad("record", "The path does not end at the root that the gate has.", root, h);
  if (!same(keccak(text("DRGXC/TERMS/v1"), termsBytes), order) || !same(record.subarray(8, 40), order)) bad("record", "The record is of another order.");
  if (record[40] !== 1 || big(record.subarray(41, 49)) > big(termsBytes.subarray(288, 296)) || zero(record.subarray(81))) bad("record", "This is no fill in time.");
  return { to: record.slice(81), wei: big(termsBytes.subarray(128, 144)) };
}
