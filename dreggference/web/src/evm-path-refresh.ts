// Ethereum Pool5, depth 16. Authenticate both published endpoints and their
// canonical ancestry separately. This module handles membership only.
import { keccak_256 } from "@noble/hashes/sha3.js";
import { bytesToHex, concatBytes, textBytes } from "./encoding";
import type { readEvmHeader } from "./evm-snapshot";

export type EvmPathPin = Pick<Awaited<ReturnType<typeof readEvmHeader>>["status"],
  "chainId" | "to" | "scope" | "count" | "current">;
export type EvmOpening = { index: number; commitment: Uint8Array; path: Uint8Array };

const depth = 16, hashBytes = 32, step = 1 + 3 * hashBytes;
const tag = textBytes("DRGQN5K");
const node = (row: Uint8Array) => keccak_256(concatBytes(tag, row));
const empty: Uint8Array[] = [new Uint8Array(hashBytes)];
for (let i = 1; i < depth; i++) {
  const z = empty[i - 1]!;
  empty.push(node(concatBytes(z, z, z, z)));
}

// Use arithmetic throughout: the last valid count is 2^32.
const childAt = (index: number, level: number) => Math.floor(index / 4**level) % 4;
function checkPin(pin: EvmPathPin) {
  if (!/^0x[\da-f]+$/i.test(pin.chainId) || !/^0x[\da-f]{40}$/i.test(pin.to) ||
      !/^0x[\da-f]{64}$/i.test(pin.scope) || !BigInt(pin.to) || !BigInt(pin.scope) ||
      typeof pin.count !== "bigint" || pin.count <= 0n || pin.count > 2n**32n)
    throw new Error("Invalid Ethereum path checkpoint");
}

function plan(old: EvmPathPin, next: EvmPathPin) {
  checkPin(old);
  checkPin(next);
  if (old.chainId !== next.chainId || old.to !== next.to || old.scope !== next.scope)
    throw new Error("Different Ethereum pool");
  if (next.count <= old.count) throw new Error("Expected an increasing published interval");
  const n = Number(old.count), m = Number(next.count);
  const rows: number[][] = [];
  let bytes = 0;
  for (let level = 0; level < depth; level++) {
    // Only the parent containing n-1 can have both old and new descendants.
    // Child zero is unchanged or contains all old descendants of this parent.
    const width = 4**level;
    const start = Math.floor((n-1) / (4*width)) * (4*width);
    const changed = [1,2,3].filter(c => start + c*width < m && start + (c+1)*width > n);
    rows.push(changed);
    bytes += changed.length * hashBytes;
  }
  return {rows,bytes};
}

/** Exact number of public hash bytes, excluding the two trusted endpoints. */
export function evmPathUpdateBytes(old: EvmPathPin, next: EvmPathPin) {
  return plan(old,next).bytes;
}

function check(pin: EvmPathPin, opening: EvmOpening,
  visit?: (level: number, row: Uint8Array, pos: number) => void) {
  const {index, commitment, path} = opening;
  if (!Number.isInteger(index) || index < 0 || index >= pin.count ||
      commitment.length !== hashBytes || !commitment.some(Boolean) || path.length !== depth*step)
    throw new Error("Invalid Ethereum opening");
  let current = commitment;
  const row = new Uint8Array(4*hashBytes);
  for (let level = 0; level < depth; level++) {
    const off = level*step;
    const pos = childAt(index,level);
    if (path[off] !== pos) throw new Error("Wrong Ethereum path position");
    const at = pos*hashBytes;
    row.set(path.subarray(off+1,off+1+at));
    row.set(current,at);
    row.set(path.subarray(off+1+at,off+step),at+hashBytes);
    current = node(row);
    visit?.(level,row,pos);
  }
  if ("0x"+bytesToHex(current) !== pin.current) throw new Error("Ethereum path root mismatch");
}

/** Recheck a saved membership path at an independently pinned current root.
 * Membership alone says nothing about whether a later spend burned the note. */
export function checkEvmOpening(pin: EvmPathPin, opening: EvmOpening): void {
  checkPin(pin);
  check(pin,opening);
}

/** A mirror needs just the opening of index old.count - 1 at the later root.
 * No recipient indices or keys enter this publication. */
export function publishEvmPathUpdate(old: EvmPathPin, next: EvmPathPin, boundaryAtNext: EvmOpening) {
  const {rows,bytes} = plan(old,next);
  if (boundaryAtNext.index !== Number(old.count)-1) throw new Error("Wrong Ethereum boundary");
  const update = new Uint8Array(bytes);
  let offset = 0, prior = boundaryAtNext.commitment;
  check(next,boundaryAtNext,(level,row,pos) => {
    for (const c of rows[level]!) {
      update.set(row.subarray(c*hashBytes,(c+1)*hashBytes),offset);
      offset += hashBytes;
    }
    // Recover the padded old prefix using unchanged left siblings.
    row.set(prior,pos*hashBytes);
    for (let c = pos+1; c < 4; c++) row.set(empty[level]!,c*hashBytes);
    prior = node(row);
  });
  if ("0x"+bytesToHex(prior) !== old.current) throw new Error("Ethereum prefix root mismatch");
  return update;
}

/** Check every retained opening at both roots. Commit the returned paths and
 * the new pin together, only after the entire call succeeds. */
export function refreshEvmPaths(old: EvmPathPin, next: EvmPathPin,
  openings: readonly EvmOpening[], update: Uint8Array): EvmOpening[] {
  const {rows,bytes} = plan(old,next);
  if (update.length !== bytes) throw new Error("Wrong Ethereum update length");
  if (!openings.length) throw new Error("No retained Ethereum opening");
  return openings.map(opening => {
    check(old,opening);
    const {index} = opening;
    const path = new Uint8Array(opening.path);
    let offset = 0;
    for (let level = 0; level < depth; level++) {
      const width = 4**(level+1);
      const shared = Math.floor(index/width) === Math.floor((Number(old.count)-1)/width);
      const pos = path[level*step]!;
      for (const c of rows[level]!) {
        if (shared && c !== pos) {
          const sibling = c < pos ? c : c-1;
          path.set(update.subarray(offset,offset+hashBytes),level*step+1+sibling*hashBytes);
        }
        offset += hashBytes;
      }
    }
    const advanced = {index,commitment:new Uint8Array(opening.commitment),path};
    check(next,advanced);
    return advanced;
  });
}

/** For a wallet already scanning all new public commitments. Fold only the
 * suffix, using the old final opening as a frontier. Produce the same public
 * update plus initial paths for new indices selected entirely on device.
 * Save boundary for the next interval, even if this wallet owns no new notes. */
export function appendEvmPaths(old: EvmPathPin, next: EvmPathPin, last: EvmOpening,
  suffix: Uint8Array, indices: readonly number[] = []) {
  plan(old,next);
  const n = Number(old.count), m = Number(next.count);
  if (last.index !== n-1 || suffix.length !== (m-n)*hashBytes)
    throw new Error("Wrong Ethereum boundary or suffix length");
  check(old,last);
  if (indices.some(i => !Number.isInteger(i) || i < n || i >= m))
    throw new Error("Outside appended Ethereum interval");
  const wanted = new Map<number,EvmOpening>();
  for (const index of [n-1,m-1,...indices]) {
    const at = (index-n)*hashBytes;
    const commitment = index === n-1 ? last.commitment : suffix.subarray(at,at+hashBytes);
    wanted.set(index,{index,commitment:new Uint8Array(commitment),path:new Uint8Array(depth*step)});
  }
  // One working row. Allow three old left siblings and three right pads.
  // At each height the active row spans the boundary through the final leaf.
  const row = new Uint8Array((m-n+7)*hashBytes);
  const first = childAt(n-1,0)*hashBytes;
  row.set(last.commitment,first);
  row.set(suffix,first+hashBytes);
  for (let level = 0; level < depth; level++) {
    const pos = childAt(n-1,level);
    const off = level*step;
    const start = Math.floor((n-1)/4**level)-pos;
    const occupied = Math.ceil(m/4**level)-start;
    const parents = Math.ceil(occupied/4);
    row.set(last.path.subarray(off+1,off+1+pos*hashBytes));
    for (let i = occupied; i < parents*4; i++) row.set(empty[level]!,i*hashBytes);
    for (const {index,path} of wanted.values()) {
      const col = Math.floor(index/4**level)-start;
      const at = col*hashBytes, c = col%4;
      path[off] = c;
      path.set(row.subarray(at-c*hashBytes,at),off+1);
      path.set(row.subarray(at+hashBytes,at+(4-c)*hashBytes),off+1+c*hashBytes);
    }
    // Parent i writes to slot nextPos+i <= 4*i+3 after its children
    // have been read. The next iteration only needs slots >= 4*i+4.
    const nextPos = childAt(n-1,level+1);
    for (let i = 0; i < parents; i++)
      row.set(node(row.subarray(4*i*hashBytes,4*(i+1)*hashBytes)),(nextPos+i)*hashBytes);
  }
  if ("0x"+bytesToHex(row.subarray(0,hashBytes)) !== next.current) throw new Error("Ethereum suffix root mismatch");
  const update = publishEvmPathUpdate(old,next,wanted.get(n-1)!);
  return {update, boundary:wanted.get(m-1)!, openings:indices.map(index => {
    const {commitment,path} = wanted.get(index)!;
    return {index,commitment:commitment.slice(),path:path.slice()};
  })};
}
