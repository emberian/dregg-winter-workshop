// SPDX-License-Identifier: AGPL-3.0-or-later
// The six-step walk uses the direct vault and the initial handoff. Read the
// layout sent by solana-squared-runtime/src/l1_settle.rs (settlement, tells).
// Other senders, a new roster, a separate approval transaction and custody
// v3 need their own evidence. Never fall back to counting opcodes.
import { createHash } from "node:crypto";
import { ed25519 } from "@noble/curves/ed25519.js";
import { keccak_256 } from "@noble/hashes/sha3.js";
import { base58, unbase58 } from "./l1-fault.mjs";
import { pda } from "./queue-junk.mjs";

const SETTLE = 34, CHECK_SETTLE = 50, HEADER_BYTES = 442, MOST_AT_ONCE = 64;
const V3_SETTLE = 3;
const SYSTEM = "1".repeat(32), INSTRUCTIONS = "Sysvar1nstructions1111111111111111111111111";
const ED25519 = "Ed25519SigVerify111111111111111111111111111";
const digest = /^(?!0{64}$)[0-9a-f]{64}$/;
const hash = (tag, ...parts) => Buffer.from(keccak_256(Buffer.concat([Buffer.from(tag), ...parts])));
function need(ok, reason) {
  if (!ok) throw new Error(reason);
}

function callsOf(message) {
  const { accountKeys: keys, instructions, header, addressTableLookups } = message;
  need(addressTableLookups === undefined || Array.isArray(addressTableLookups) && !addressTableLookups.length, "address table");
  need(Array.isArray(keys) && keys.length <= 256 && new Set(keys).size === keys.length, "account keys");
  for (const k of keys) need(typeof k === "string" && k.length <= 44 && unbase58(k).length === 32, "public key");
  const { numRequiredSignatures: signed, numReadonlySignedAccounts: ro, numReadonlyUnsignedAccounts: other } = header;
  need([signed, ro, other].every(n => Number.isInteger(n) && n >= 0) && ro < signed && signed + other <= keys.length, "message header");
  const writableSigner = i => i < signed - ro;
  const writableAccount = i => i >= signed && i < keys.length - other;
  const readonlyAccount = i => i >= keys.length - other;
  const valid = i => Number.isInteger(i) && i >= 0 && i < keys.length;
  need(Array.isArray(instructions) && instructions.length > 0, "instructions");
  const calls = instructions.map(({ programIdIndex: id, accounts, data }, index) => {
    need(valid(id) && readonlyAccount(id) && Array.isArray(accounts) && accounts.every(valid), "compiled account index");
    need(typeof data === "string" && data.length <= 5600, "instruction data");
    return { index, program: keys[id], indices: accounts, keys: accounts.map(i => keys[i]), data: unbase58(data) };
  });
  return { calls, writableSigner, writableAccount, readonlyAccount };
}

// Handoff::to_bytes and L1ExecutionKind::keys. The tree pin isn't a
// third key. The entire ordered list travels even for a singleton.
function pins(manifest, vault, program) {
  const { execution, handoff_hex: anchor } = manifest;
  need(!manifest.custody && !manifest.producers && execution?.mode === "l1-zk-proof", "unsupported settlement mode");
  const v = unbase58(vault), p = unbase58(program);
  need(v.length === 32 && p.length === 32 && v.toString("hex") === manifest.vault_address_hex &&
    p.toString("hex") === manifest.program_id_hex, "vault or program pin");
  need(typeof anchor === "string" && /^[0-9a-f]{312}$/.test(anchor), "handoff");
  const h = Buffer.from(anchor, "hex");
  need(h.subarray(0, 8).equals(Buffer.from("SSQHAND1")) && h.subarray(8, 40).equals(v), "handoff vault");
  const n = h.readUInt32LE(144), f = h.readUInt32LE(148), quorum = h.readUInt32LE(152);
  need(n <= 64 && quorum <= n && n + f < 2 * quorum, "handoff quorum");
  const room = execution.room;
  need(typeof room === "string" && room.startsWith("venues:") && digest.test(room.slice(7)), "venues key");
  const keys = [room.slice(7)];
  if (execution.root != null || execution.tree != null) {
    need(typeof execution.root === "string" && digest.test(execution.root), "root key");
    need(typeof execution.tree === "string" && digest.test(execution.tree), "tree pin");
    keys.push(execution.root);
  }
  return { v, p, n, quorum, epoch: h.readBigUInt64LE(40), root: h.subarray(112, 144), keys: Buffer.from(keys.join(""), "hex") };
}

// The sender's ed25519_ix shares one cert_message across the signatures.
// Read the offsets in the referenced instruction. A matching byte string
// elsewhere in the transaction says nothing about this header.
function certificate(ix, roster, head, pin) {
  need(hash("SSQMEMB1", roster).equals(pin.root), "roster");
  need(ix?.program === ED25519 && !ix.keys.length, "certificate instruction");
  const d = ix.data, start = 2 + 14 * pin.quorum;
  const msg = Buffer.concat([Buffer.from("SSQCERT1"), head]);
  need(d[0] === pin.quorum && d[1] === 0 && d.length === start + 96 * pin.quorum + msg.length, "certificate length");
  need(d.subarray(start + 96, start + 96 + msg.length).equals(msg), "certificate header");
  const members = new Set();
  for (let i = 0; i < roster.length; i += 32) members.add(roster.toString("hex", i, i + 32));
  for (let i = 0; i < pin.quorum; ++i) {
    const at = start + 96 * i + (i ? msg.length : 0);
    const offsets = [at, 65535, at + 64, 65535, start + 96, msg.length, 65535];
    need(offsets.every((x, j) => d.readUInt16LE(2 + 14 * i + 2 * j) === x), "certificate offsets");
    const key = d.subarray(at + 64, at + 96);
    need(members.delete(key.toString("hex")), "certificate signer");
    need(ed25519.verify(d.subarray(at, at + 64), msg, key), "certificate signature");
  }
}

function link(tx, call, pin, vault, program) {
  const { index: settleIndex, data, keys, indices } = call;
  const approval = tx.calls[settleIndex - 1];
  need(approval?.program === program && approval.data[0] === CHECK_SETTLE, "missing adjacent proof approval");
  need(keys.length === 8 && keys[1] === vault && keys[5] === INSTRUCTIONS && keys[6] === SYSTEM, "settlement accounts");
  const [payer, , batch, last, next, , , check] = keys;
  need(tx.writableSigner(indices[0]) && [1, 2, 7].every(i => tx.writableAccount(indices[i])) &&
    [3, 4, 5, 6].every(i => tx.readonlyAccount(indices[i])), "account permissions");
  need([3, 4].includes(approval.keys.length) && approval.keys[0] === payer && approval.keys[1] === vault &&
    approval.keys[2] === check, "approval accounts");
  need(approval.data.subarray(1).equals(pin.keys), "ordered proof keys");
  // check_address and claims_address use create_with_seed. This also
  // excludes substituting the same unrelated check in both instructions.
  const seeded = seed => base58(createHash("sha256").update(unbase58(payer)).update(seed).update(pin.p).digest());
  const seed = pin.v.toString("hex").slice(0, 32);
  need(check === seeded(seed), "check address");
  if (approval.keys.length === 4) need(approval.keys[3] === seeded(seed.slice(0, 30) + "-c"), "claims address");

  // SETTLE | Header | certificate index | roster | preceding batch digests.
  // The roster length comes from the handoff, never from a guessed span.
  const cert = 1 + HEADER_BYTES, from = cert + 1 + 32 * pin.n;
  const preceding = (data.length - from) / 32;
  need(Number.isInteger(preceding) && preceding >= 0 && preceding < MOST_AT_ONCE, "settlement length or span");
  const header = data.subarray(1, cert);
  need(header.subarray(0, 32).equals(pin.v) && header.readBigUInt64LE(32) === pin.epoch, "header vault or epoch");
  const seq = header.readBigUInt64LE(40), first = seq - BigInt(preceding), inbox = header.readBigUInt64LE(292);
  need(first >= 0n && seq < 0xffffffffffffffffn, "batch sequence");
  const record = (tag, n) => {
    const word = Buffer.alloc(8);
    word.writeBigUInt64LE(n);
    return base58(pda(pin.p, Buffer.from(tag), pin.v, word));
  };
  need(batch === record("SSQBATCH", first), "batch record");
  need(last === (inbox ? record("SSQDEPST", inbox - 1n) : SYSTEM) && next === record("SSQDEPST", inbox), "deposit records");
  const head = hash("SSQHEAD3", header);
  need(data[cert] < approval.index, "certificate order");
  certificate(tx.calls[data[cert]], data.subarray(cert + 1, from), head, pin);
  const digests = [];
  for (let i = from; i < data.length; i += 32) digests.push(data.toString("hex", i, i + 32));
  digests.push(head.toString("hex"));
  return { first, seq, digests, trail: header.toString("hex", 410), check, checkIndex: approval.index, settleIndex };
}

/** Only for a successful, signature- and slot-matched getTransaction JSON
 * message from the pinned program. This reads top-level instructions.
 * Adjacency, a shared payer and the derived accounts are sender conventions.
 * SETTLE itself allows another signer to submit an already approved check.
 * In program/semvm.rs CHECK_SETTLE requires a DONE check for this vault,
 * reconciles flows and claims, tests the actual key against the supplied
 * list and SSQKEYS1 against V_EXECUTION, then marks the check SETTLED.
 * program/bridge.rs::proved reads that account, matching the vault cursor
 * and pre-state, header post-state and inbox/chain. Only singletons compare
 * header exits too. A span pays the aggregate recorded in the check.
 * The actual key and statement live in that account, outside the message. */
export function settlementLinks(message, vault, program, manifest) {
  try {
    const tx = callsOf(message);
    const ours = tx.calls.filter(c => c.program === program);
    need(!ours.some(c => c.data[0] === V3_SETTLE && c.keys[1] === vault), "custody v3 settlement");
    const settlements = ours.filter(c => c.data[0] === SETTLE);
    need(ours.filter(c => c.data[0] === CHECK_SETTLE).length === settlements.length, "unpaired proof approval");
    if (!settlements.length) return { kind: "none" };
    const pin = pins(manifest, vault, program);
    const links = settlements.map(c => link(tx, c, pin, vault, program));
    for (let i = 1; i < links.length; ++i) need(links[i].first === links[i - 1].seq + 1n, "settlement order");
    return { kind: "linked", links };
  } catch (e) {
    return { kind: "unsupported", reason: e.message };
  }
}

/** Compare all successful links with independently verified settledBatches
 * heads, including batch zero. RPC pages can arrive newest first. */
export function checkCoverage(links, heads) {
  need(Array.isArray(heads) && heads.length > 0 && Array.isArray(links), "missing settlement history");
  const expected = new Map();
  for (const { seq, digest: d } of heads) {
    need(typeof seq === "bigint" || Number.isSafeInteger(seq) || typeof seq === "string" && /^(0|[1-9][0-9]*)$/.test(seq), "head sequence");
    const n = BigInt(seq);
    need(!expected.has(n) && typeof d === "string" && digest.test(d), "duplicate or invalid head");
    expected.set(n, d);
  }
  let next = 0n, trail = Buffer.alloc(32);
  for (const span of [...links].sort((a, b) => a.first < b.first ? -1 : a.first > b.first ? 1 : 0)) {
    need(span.first === next && span.digests.length > 0 && span.digests.length <= MOST_AT_ONCE, "gap or overlap in settlements");
    for (const d of span.digests) {
      need(typeof d === "string" && expected.get(next) === d, "wrong settlement digest at batch " + next);
      if (next === span.seq) need(trail.toString("hex") === span.trail, "wrong trail at batch " + next);
      trail = hash("SSQTRAIL", trail, Buffer.from(d, "hex"));
      next++;
    }
    need(span.seq === next - 1n, "inconsistent settlement span");
  }
  need(next === BigInt(expected.size), "incomplete settlement history");
}
