// SPDX-License-Identifier: AGPL-3.0-or-later
import assert from "node:assert/strict";
import test from "node:test";
import { checkNameReceipt, compareNames, current, destinations, lookAgain, publicQuestion, receiptAgent, receiptBatch } from "../src/lib/name_comparison.ts";
import { NamingBook } from "../src/lib/naming_book.ts";

const owner = "ab".repeat(32), agent = "cd".repeat(32), one = "11".repeat(32);
const end = { slot: "agent", agent, operations: "7", allowed: "3", verifier: "55".repeat(50) };
const pay = { slot: "pay", pool: one, detectionTag: owner, address: "99".repeat(1584), allowed: String(1n << 63n) };
const place = { key: "33".repeat(50), mode: 1, owner, sequence: "2", expiry: "8", authority: "10376293541461622787",
  slots: [end, pay], account: null, solana: null, payment: pay.address };
const mount = { key: "66".repeat(50), owner: one, sequence: "8", expiry: "95", authority: "18446744073709551615",
  segment: "team", child: owner, path: "team/hq", operations: place.authority };
const before = { instance: "instance", header: "digest", batch: "6", state: "00".repeat(32), directorySlot: "7",
  name: { handle: "org" }, path: ["team"], slot: "agent", place, end, mounts: [mount] };
const after = { ...before, batch: "9", header: "other" };
const bytes = n => {
  const b = new Uint8Array(52).subarray(4);
  new DataView(b.buffer, b.byteOffset).setBigUint64(40, BigInt(n), true);
  return b;
};

test("a checked public question preserves the distinction between an owner path and each delegation", () => {
  const root = { owner, path: "me/agent" };
  assert.deepEqual(publicQuestion({ ...before, name: root }), { root, path: ["team"], slot: "agent" });
  assert.deepEqual(publicQuestion(before), { root: { handle: "org" }, path: ["team"], slot: "agent" });
  for (const change of [{ name: { key: owner } }, { name: { handle: "org", origin: "https://site.invalid/" } },
    { name: { handle: "~org" } }, { name: { owner, path: "a/../b" } }, { path: ["secret:abc"] },
    { path: ["team/agent"] }, { slot: "https://site.invalid/" }, { slot: "sub:team" }])
    assert.equal(publicQuestion({ ...before, ...change }), undefined);
});

test("only the selected public agent in the checked record can be reopened", () => {
  assert.equal(receiptAgent(before), agent);
  assert.equal(receiptAgent({ ...before, path: [], mounts: [] }), agent);
  for (const change of [{ name: { key: owner } }, { name: { handle: "org", origin: "https://site.invalid" } },
    { slot: "" }, { slot: "pay" }, { end: pay }, { end: null }, { ended: { at: 0, why: "lapsed" } },
    { place: undefined }, { place: { ...place, slots: [pay] } }, { end: { ...end, agent: one } },
    { end: { ...end, verifier: "aa".repeat(50) } }])
    assert.equal(receiptAgent({ ...before, ...change }), undefined);
  for (const change of [{ allowed: "0" }, { allowed: "00" }, { agent: "broken" }]) {
    const bad = { ...end, ...change };
    assert.equal(receiptAgent({ ...before, end: bad, place: { ...place, slots: [bad] } }), undefined);
  }
});

test("the guest walk keeps a bare handle's certified absence, never opens the user's saved book", async () => {
  const receipt = { batch: "9", bytes: bytes(9) }, ended = { at: 0, why: "lapsed" };
  const what = { root: { handle: "org" }, path: [], slot: "" };
  const op = { kind: "walk", what };
  let opened = 0, walked = 0;
  const desk = { open: async saved => { assert.equal(saved, undefined); ++opened; } };
  const walk = async w => { ++walked; assert.deepEqual(w, what); return { receipt, ended }; };
  const never = () => assert.fail("touched contacts or the ordinary handle reader");
  const roots = { read: never, commit: never };
  const guest = new NamingBook(desk, never, undefined, undefined, roots, walk);
  const { result } = await guest.handle({ op });
  assert.equal(result.kind, "Ended");
  assert.deepEqual(result.receipt, receipt);
  assert.deepEqual(result.ended, ended);
  await assert.rejects(new NamingBook(desk, never, {}, undefined, roots, walk).handle({ op, storage: {} }), /separate directory/);
  assert.equal(opened, 1);
  assert.equal(walked, 1);
});

test("a later batch may have the same exact destination, a new owner, or changed agent operations", () => {
  assert.deepEqual(compareNames(before, after), { kind: "same", changes: [], mounts: "checked" });
  assert.equal(compareNames(before, { ...after, mounts: undefined }).mounts, "unavailable");
  for (const [key, value] of Object.entries({ owner: one, key: "cc".repeat(50), expiry: "77", sequence: "3", authority: "0" }))
    assert.equal(compareNames(before, { ...after, place: { ...place, [key]: value } }).kind, "changed", key);
  // The label, owner, record number and place stay fixed. Only the end differs.
  for (const [key, value] of Object.entries({ agent: one, operations: "11", verifier: "44".repeat(50), allowed: "2" })) {
    const diff = compareNames(before, { ...after, end: { ...end, [key]: value } });
    assert.equal(diff.kind, "changed", key);
    assert.match(diff.changes.join(), /agent/);
  }
  assert.equal(compareNames(before, { ...after, end: { ...end, allowed: "0" } }).kind, "lost");
  assert.equal(compareNames(before, { ...after, end: null }).kind, "lost");
  assert.deepEqual(destinations({ ...after, end: null }), []);
  const blocked = { ...end, allowed: "0" };
  const denied = compareNames(before, { ...after, end: null, place: { ...place, authority: "1", slots: [blocked, pay] } });
  assert.equal(denied.kind, "lost");
  assert.ok(!denied.changes.includes("The record changed."));
  const empty = { ...before, slot: "", place: { ...place, slots: [blocked] }, end: null };
  assert.equal(compareNames(empty, empty).kind, "absent");
});

test("an intermediate delegation can change even when a later grant keeps final rights identical", () => {
  const root = { ...mount, owner: agent, child: one, segment: "lab", path: "office", operations: "18446744073709551615" };
  const then = { ...before, path: ["lab", "team"], mounts: [root, mount] };
  for (const edit of [{ owner }, { child: agent }, { path: "branch" }, { operations: "18446744073709551614" }, { sequence: "9" }]) {
    const diff = compareNames(then, { ...then, mounts: [{ ...root, ...edit }, mount] });
    assert.equal(diff.kind, "changed");
    assert.match(diff.changes.join(), /delegation at \/lab/);
  }
  for (const why of ["noMount", "absent", "unreadable", "lapsed", "notAllowed"]) {
    const stopped = { ...then, place: undefined, end: undefined, mounts: undefined, ended: { at: 1, why } };
    assert.equal(compareNames(then, stopped).kind, "lost");
    assert.equal(compareNames(stopped, stopped).kind, "absent");
    assert.equal(compareNames(stopped, then).kind, "found");
  }
});

test("a whole record includes unlabelled payment routing and slot-specific evidence is exact", () => {
  const all = { ...before, slot: "", end: null };
  assert.equal(compareNames(all, { ...all, place: { ...place, slots: [pay, end] } }).kind, "same");
  for (const k of ["pool", "address", "detectionTag"]) {
    const updated = { ...pay, [k]: "00" };
    assert.equal(compareNames(all, { ...all, place: { ...place, slots: [end, updated] } }).kind, "changed");
    const selected = { ...before, slot: "pay", end: pay };
    assert.equal(compareNames(selected, { ...selected, end: updated }).kind, "changed");
  }
  for (const [slot, original, edit] of [
    ["sol", { slot: "chain", chain: "501", scheme: "1", address: one, verifier: owner }, { scheme: "2" }],
    ["account", { slot: "chain", chain: "501", scheme: "2", address: one, verifier: owner }, { verifier: one }],
    ["custody", { slot: "custody", charter: one, digest: owner }, { digest: one }],
    ["guard", { slot: "guard", commitment: one }, { commitment: owner }],
  ]) {
    const selected = { ...before, slot, end: { ...original, allowed: "1" } };
    assert.equal(compareNames(selected, { ...selected, end: { ...selected.end, ...edit } }).kind, "changed");
  }
});

test("both reads bind the vault, instance, batch, state, checked header and visit", async () => {
  assert.equal(receiptBatch(bytes(9)), 9);
  assert.throws(() => receiptBatch(bytes(2n ** 53n)));
  assert.throws(() => receiptBatch(bytes(2).slice(1)));
  let network = { instance: "instance", vault: "vault", proved: true }, seq = "9", status = "proof";
  const state = before.state.padEnd(100, "0");
  const chain = { network: () => network, url: () => "node", link: () => ({ is: "up" }), status: () => ({ settled_by: status }),
    light: () => ({ seq, postState: state }), batch: async n => ({ seq: n, digest: n === 6 ? before.header : after.header,
      header: { instance: "vault", seq: BigInt(n), postState: state }, raw: { header_hex: "header" + n } }) };
  const read = (value, active = () => true) => checkNameReceipt(chain, { checkReceipt: async () => value }, bytes(6), active);
  for (const edit of [{ instance: "elsewhere" }, { header: "other" }, { state: one }, { batch: "8" }])
    await assert.rejects(read({ ...before, ...edit }), /does not match/);
  await assert.rejects(read(before, () => false), /original network/);
  const then = await read(before);
  const now = await checkNameReceipt(chain, { checkReceipt: async () => after }, bytes(9), () => true);
  current(chain, then, now);
  assert.throws(() => current(chain, then, { ...now, state: "other" }));
  seq = "10";
  assert.throws(() => current(chain, then, now));
  seq = "9";
  status = "committee";
  await assert.rejects(lookAgain(chain, {}, then, new AbortController().signal), /proof network/);
  status = "proof";
  for (const name of [{ key: owner }, { origin: "site.invalid", handle: "org" }])
    await assert.rejects(lookAgain(chain, {}, { ...then, of: { ...before, name } }, new AbortController().signal), /public name/);
  network = { ...network, vault: "new" };
  assert.throws(() => current(chain, then, now));
  await assert.rejects(read(before), /another network/);
});
