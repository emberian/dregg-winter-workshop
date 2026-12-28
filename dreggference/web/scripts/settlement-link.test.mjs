// SPDX-License-Identifier: AGPL-3.0-or-later
import assert from "node:assert/strict";
import { createHash, generateKeyPairSync, sign } from "node:crypto";
import test from "node:test";
import { keccak_256 } from "@noble/hashes/sha3.js";
import { base58, unbase58 } from "./l1-fault.mjs";
import { pda } from "./queue-junk.mjs";
import { checkCoverage, settlementLinks } from "./settlement-link.mjs";

const word = n => Buffer.alloc(32, n);
const u64 = n => { const b = Buffer.alloc(8); b.writeBigUInt64LE(n); return b; };
const hash = (tag, ...bytes) => Buffer.from(keccak_256(Buffer.concat([Buffer.from(tag), ...bytes])));
const v = word(1), p = word(2), vault = base58(v), program = base58(p);
const room = word(3), root = word(4);
const members = Array.from({ length: 4 }, () => generateKeyPairSync("ed25519"));
const roster = Buffer.concat(members.map(m => Buffer.from(m.publicKey.export({ format: "jwk" }).x, "base64url")));
const handoff = Buffer.concat([Buffer.from("SSQHAND1"), v, Buffer.alloc(72), hash("SSQMEMB1", roster),
  Buffer.from([4, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0])]);
const manifest = {
  vault_address_hex: v.toString("hex"), program_id_hex: p.toString("hex"), handoff_hex: handoff.toString("hex"),
  execution: { mode: "l1-zk-proof", room: "venues:" + room.toString("hex"), root: root.toString("hex"), tree: word(5).toString("hex") },
};
const read = (m, pins = manifest) => settlementLinks(m, vault, program, pins);

// The Ed25519 instruction of three signatures on the same 40 bytes.
function signed(digest) {
  const message = Buffer.concat([Buffer.from("SSQCERT1"), digest]);
  const offsets = Buffer.alloc(44);
  offsets[0] = 3;
  const parts = [offsets];
  for (let i = 0; i < 3; i++) {
    const start = Buffer.concat(parts).length;
    [start, 65535, start + 64, 65535, 140, 40, 65535].forEach((x, j) => offsets.writeUInt16LE(x, 2 + i * 14 + j * 2));
    parts.push(sign(null, message, members[i].privateKey), roster.subarray(i * 32, i * 32 + 32));
    if (!i) parts.push(message);
  }
  return Buffer.concat(parts);
}

// Make exact instruction boundaries independently of the reader. Include
// a repeated System index at inbox zero and an optional claims account.
function history(widths, { inbox = 0n, start = 0n, claims = true, distinctPayers = false } = {}) {
  let seq = start, trail = word(0);
  const heads = [], messages = [];
  const record = (tag, n) => base58(pda(p, Buffer.from(tag), v, u64(n)));
  for (const width of widths) {
    const first = seq, between = [];
    const add = d => {
      heads.push({ seq: String(seq++), digest: d.toString("hex") });
      trail = hash("SSQTRAIL", trail, d);
    };
    for (let i = 1; i < width; i++) {
      const d = hash("SSQHEAD3", v, Buffer.alloc(8), u64(seq), Buffer.alloc(362), trail);
      between.push(d);
      add(d);
    }
    const header = Buffer.concat([v, u64(0n), u64(seq), Buffer.alloc(244), u64(inbox), Buffer.alloc(110), trail]);
    const d = hash("SSQHEAD3", header);
    add(d);
    const payer = word(6 + (distinctPayers ? messages.length : 0));
    const at = seed => base58(createHash("sha256").update(Buffer.concat([payer, Buffer.from(seed), p])).digest());
    const keys = [base58(payer), vault, record("SSQBATCH", first), at("01".repeat(16)), program,
      "Sysvar1nstructions1111111111111111111111111", "1".repeat(32), "Ed25519SigVerify111111111111111111111111111",
      record("SSQDEPST", inbox), at("01".repeat(15) + "-c")];
    if (inbox) keys.push(record("SSQDEPST", inbox - 1n));
    const ix = (id, accounts, op, ...rest) => ({ programIdIndex: id, accounts, data: base58(Buffer.concat([Buffer.from(op), ...rest])) });
    messages.push({
      accountKeys: keys,
      header: { numRequiredSignatures: 1, numReadonlySignedAccounts: 0, numReadonlyUnsignedAccounts: keys.length - 4 },
      instructions: [
        ix(7, [], signed(d)),
        ix(4, [0, 1, 3], [49, 1]),
        ix(4, claims ? [0, 1, 3, 9] : [0, 1, 3], [50], room, root),
        ix(4, [0, 1, 2, inbox ? 10 : 6, 8, 5, 6, 3], [34], header, Buffer.from([0]), roster, ...between),
      ],
    });
  }
  return { messages, heads };
}

function change(ix, modify) {
  const d = unbase58(ix.data);
  modify(d);
  ix.data = base58(d);
}

function linked(m) {
  const result = read(m);
  assert.equal(result.kind, "linked", result.reason);
  return result.links;
}

test("one approval covers a singleton or up to 64 headers, with the same check reused across transactions", () => {
  const { messages, heads } = history([1, 3, 64]);
  const links = messages.flatMap(linked);
  assert.deepEqual(links.map(l => [l.first, l.seq, l.checkIndex, l.settleIndex]), [[0n, 0n, 2, 3], [1n, 3n, 2, 3], [4n, 67n, 2, 3]]);
  assert.equal(new Set(links.map(l => l.check)).size, 1);
  checkCoverage(links.toReversed(), heads);
  checkCoverage(links, heads.toReversed());
  assert.equal(read(history([65]).messages[0]).kind, "unsupported");
  const n = 9007199254740993n;
  const [wide] = linked(history([2], { claims: false, inbox: n, start: n }).messages[0]);
  assert.deepEqual([wide.first, wide.seq], [n, n + 1n]);
});

test("each settlement in one message needs its own preceding approval, in batch order", () => {
  const { messages: [a, b], heads } = history([1, 2], { claims: false, distinctPayers: true });
  const [x, y] = [a.accountKeys, b.accountKeys];
  const accountKeys = [x[0], y[0], ...x.slice(1, 4), y[2], y[3], ...x.slice(4)];
  function combine(left, right) {
    const instructions = [left, right].flatMap((m, j) => {
      const index = i => accountKeys.indexOf(m.accountKeys[i]);
      const calls = m.instructions.map(i => ({ ...i, programIdIndex: index(i.programIdIndex), accounts: i.accounts.map(index) }));
      change(calls[3], d => d[443] = j * 4);
      return calls;
    });
    return { accountKeys, header: { ...a.header, numRequiredSignatures: 2 }, instructions };
  }
  const both = combine(a, b);
  const links = linked(both);
  assert.deepEqual(links.map(l => [l.checkIndex, l.settleIndex]), [[2, 3], [6, 7]]);
  checkCoverage(links, heads);
  assert.match(read(combine(b, a)).reason, /settlement order/);
  both.instructions[6] = both.instructions[2];
  assert.match(read(both).reason, /approval accounts/);
});

test("a missing, unpaired, intervening or unrelated instruction cannot approve a settlement", () => {
  const { messages: [m] } = history([1]);
  assert.equal(read({ ...m, instructions: m.instructions.slice(0, 2) }).kind, "none");
  for (const edit of [
    i => i.splice(2, 1), i => i.reverse(), i => i.splice(2, 0, i[2]), i => i.splice(3, 0, i[1]),
    i => i.push(i[3]), i => i.push(i[2], i[3]), i => i[2].programIdIndex = 7, i => i[3].programIdIndex = 7,
    i => i[2].accounts.splice(2), i => i[2].accounts[1] = 2, i => i[2].accounts[2] = 2,
    i => i[2].accounts[3] = 8, i => i[3].accounts.pop(), i => i[3].accounts[7] = 2,
    i => change(i[3], b => b[0] = 3), i => i[3].data = base58([34]),
  ]) {
    const wrong = structuredClone(m);
    edit(wrong.instructions);
    assert.equal(read(wrong).kind, "unsupported", String(edit));
  }
});

test("check every account role, even when the same key is changed on both sides", () => {
  const { messages: [m] } = history([2], { inbox: 1n });
  for (const i of [0, 1, 2, 3, 5, 6, 7, 8, 9, 10]) {
    const wrong = structuredClone(m);
    wrong.accountKeys[i] = base58(word(55));
    assert.equal(read(wrong).kind, "unsupported", "key " + i);
  }
  for (const edit of [
    m => m.header.numRequiredSignatures = 0, m => m.header.numReadonlyUnsignedAccounts++,
    m => m.accountKeys.push(m.accountKeys[3]), m => m.addressTableLookups = [{}],
    m => m.instructions[2].accounts[2] = "3", m => m.instructions[2].accounts[2] = 255,
    m => m.instructions[3].programIdIndex = -1, m => m.instructions[3].data = "0",
  ]) {
    const wrong = structuredClone(m);
    edit(wrong);
    assert.equal(read(wrong).kind, "unsupported", String(edit));
  }
});

test("require the exact key list in order, the pinned vault and the certificate for this header", () => {
  const { messages: [m] } = history([2]);
  for (const bytes of [[], [room], [root, room], [room, root, room], [room, word(5)]]) {
    const wrong = structuredClone(m);
    wrong.instructions[2].data = base58(Buffer.concat([Buffer.from([50]), ...bytes]));
    assert.equal(read(wrong).kind, "unsupported");
  }
  for (const [i, offset] of [[3, 1], [3, 33], [3, 41], [3, 99], [3, 411], [3, 443], [3, 444],
    [0, 0], [0, 4], [0, 44], [0, 108], [0, 148]]) {
    const wrong = structuredClone(m);
    change(wrong.instructions[i], d => d[offset] ^= 1);
    assert.equal(read(wrong).kind, "unsupported", i + " at " + offset);
  }
  for (const pin of [{ program_id_hex: "" }, { vault_address_hex: "" }, { handoff_hex: "" }, { custody: {} }])
    assert.equal(read(m, { ...manifest, ...pin }).kind, "unsupported");
});

test("a singleton room pin takes exactly one key, and a tree never stands in for a root", () => {
  const { messages: [m] } = history([1]);
  const { mode, room: name } = manifest.execution;
  const only = { ...manifest, execution: { mode, room: name } };
  assert.equal(read(m, only).kind, "unsupported");
  m.instructions[2].data = base58(Buffer.concat([Buffer.from([50]), room]));
  assert.equal(read(m, only).kind, "linked");
  assert.equal(read(m, { ...only, execution: { ...only.execution, tree: manifest.execution.tree } }).kind, "unsupported");
});

test("cover precisely the independently checked history, including ordered interior digests and the trail", () => {
  const { messages, heads } = history([1, 3]);
  const links = messages.flatMap(linked);
  assert.throws(() => checkCoverage([], []), /missing/);
  assert.throws(() => checkCoverage(links.slice(1), heads), /gap/);
  assert.throws(() => checkCoverage(links.slice(0, 1), heads), /incomplete/);
  assert.throws(() => checkCoverage([...links, links[0]], heads), /overlap/);
  assert.throws(() => checkCoverage(links, [...heads, heads[0]]), /duplicate/);
  assert.throws(() => checkCoverage(links, heads.slice(0, 3)), /digest/);
  const swapped = structuredClone(messages);
  change(swapped[1].instructions[3], d => {
    const a = d.subarray(-64, -32), b = d.subarray(-32), tmp = Buffer.from(a);
    b.copy(a);
    tmp.copy(b);
  });
  const wrong = swapped.flatMap(linked);
  assert.throws(() => checkCoverage(wrong, heads), /digest at batch 1/);
  const other = structuredClone(heads);
  [other[1].digest, other[2].digest] = [other[2].digest, other[1].digest];
  assert.throws(() => checkCoverage(wrong, other), /trail/);
});
