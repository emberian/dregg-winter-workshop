// SPDX-License-Identifier: AGPL-3.0-or-later
// Wire shapes are separate from proof acceptance. These sample proof bodies
// exercise framing only, and never leave this process.
import assert from "node:assert/strict";
import { contractPair } from "../src/lib/contract_pair.ts";
import { prepare } from "../src/lib/protocol_actions.ts";
import { recognizeTreasury, vaultDescriptor, childPath, ledgerPath, readLedger } from "../src/lib/ledger_objects.ts";
import { turboshake256 } from "@noble/hashes/sha3-addons.js";

const zero = n => "00".repeat(n), addr = "ff".repeat(32), floor = "ab".repeat(50), sig = "77".repeat(64);
const max = "18446744073709551615";
const le = x => { const b = Buffer.alloc(8); b.writeBigUInt64LE(BigInt(x)); return b.toString("hex"); };
const agentTermsHead = [1, 0, 5000, 10, 0, 1, 1, 16, 0, 0, 0].map(le).join("");
export const agentTerms = agentTermsHead + [0, 14, 1].map(le).join("") + "11".repeat(32);
const agent = { terms_hex: agentTerms, mind_hex: zero(16), number: max };
const admission = { circuit_code_hex: "0001", statement_words: "1 " + max, zolean_cert_hex: "1234" };
const treasury = { ...admission, owner_pubkey_hex: addr, floor_hex: floor };
const descriptor = vaultDescriptor(treasury), target = { address: addr, descriptor, available: "22" };
const proof = "01000000ab";
const batch = zero(60) + proof;
const settle = { account: addr, number: max, entries: "[]", acts: "[]", with: "[]", at: "0", fee: "200000", proof_hex: zero(18) };
const child = { child: "3", message_hex: "1234", signatures_hex: JSON.stringify([sig]), arrivals: JSON.stringify([[addr, ""]]),
  calls: JSON.stringify([{ message_hex: "01", signatures_hex: [sig] }]), batch_hex: batch };
const leg = { account: addr, commitment: zero(32), lamports: "-9223372036854775808", asset: max, amount: "-1" };
const payment = { payouts: JSON.stringify([[addr, "7"], [addr, "5"]]), wires: "0 11", vault_proof_wire_hex: "01" + descriptor.slice(2) + le(1) + le(13) + proof + sig };
const upgrade = { owner_pubkey_hex: addr, next_floor_hex: floor, next_circuit_code_hex: "01", consent_signature_hex: sig };
const release = { signature_hex: sig, to_hex: addr, lamports: "20" };
const json = (k, d) => JSON.parse(prepare(k, d, target).body);

export function checkProtocolActions(check) {
  const test = (name, run) => { try { run(); check(name, true); } catch (e) { check(name, false, String(e)); } };
  test("create actions preserve public inputs and unsigned words", () => {
    assert.ok(prepare("agent_create", agent).body.includes('"number":' + max));
    assert.deepEqual(json("agent_create", { ...agent, mind_hex: le(1) + floor, slbc_hex: "ab", slrn_hex: "cd" }).brain, { slbc_hex: "ab", slrn_hex: "cd" });
    assert.throws(() => prepare("agent_create", { ...agent, slbc_hex: "01" }));
    assert.ok(prepare("agent_create", { ...agent, mind_hex: le(1) + floor, slbc_hex: "ab", slrn_hex: "cd" }).direct);
    assert.equal(prepare("agent_create", agent).direct, false);
    assert.equal(prepare("agent_create", { ...agent, terms_hex: agentTermsHead + [1, 100, 1, 0, 0, 0, 22, 2].map(le).join("") + "11".repeat(64) }).direct, false);
    assert.throws(() => prepare("agent_create", { ...agent, terms_hex: agentTermsHead }));
    assert.throws(() => prepare("agent_create", { ...agent, terms_hex: [1, 0, 5000, 10, 0, 1, 1, 15, 0, 0, 0, 0, 14, 1].map(le).join("") + "11".repeat(32) }));
    assert.throws(() => prepare("agent_create", { ...agent, terms_hex: agentTermsHead + [0, 0, 1].map(le).join("") + "11".repeat(32) }));
    assert.throws(() => prepare("agent_create", { ...agent, terms_hex: agentTermsHead + [0, 14, 0].map(le).join("") }));
    assert.throws(() => prepare("agent_create", { ...agent, terms_hex: agentTermsHead + [1, 100, 0, 0, 0, 0, 14, 1].map(le).join("") + "11".repeat(32) }));
    assert.throws(() => prepare("agile_create", { first_hex: "1234" }));
    assert.equal(prepare("agile_create", { first_hex: zero(256) }).path, "/improve");
    assert.ok(prepare("bounty_create", { ...admission, terms_hex: zero(214) }).direct);
    assert.throws(() => prepare("bounty_create", { ...admission, terms_hex: zero(213) }));
    assert.deepEqual(json("bounty_pay", release), { kind: "bounty_pay", address_hex: addr, ...release, lamports: 20, wires_hex: null });
    assert.throws(() => json("bounty_pay", { ...release, lamports: "23" }));
    assert.throws(() => json("bounty_pay", { ...release, signature_hex: "aa" }));
  });
  test("treasury descriptor must match the active key and floor", () => {
    const label = Buffer.from("solana-squared.vk.vault/v1");
    const framed = le(label.length) + label.toString("hex") + le(50) + floor + le(50) + descriptor.slice(102, 202) + le(32) + addr;
    const key = Buffer.from(turboshake256(Buffer.from(framed, "hex"), { D: 31, dkLen: 50 })).toString("hex").slice(0, 64);
    const rule = { key, floor: floor.slice(0, 64) };
    assert.equal(recognizeTreasury(addr, descriptor, rule).owner, addr);
    assert.throws(() => recognizeTreasury(addr, descriptor, { ...rule, floor: null }));
    assert.throws(() => recognizeTreasury(addr, descriptor.slice(0, -2) + "00", rule));
    assert.ok(prepare("treasury_create", treasury).body.includes('"statement_words":[1,' + max + "]"));
    assert.deepEqual(json("treasury_pay", payment).payouts, [[addr, 7], [addr, 5]]);
    assert.equal(json("treasury_upgrade", upgrade).current_desc_wire_hex, descriptor);
    assert.throws(() => json("treasury_pay", { ...payment, payouts: JSON.stringify([[addr, "8"]]) }));
    assert.throws(() => json("treasury_upgrade", { ...upgrade, next_floor_hex: zero(50) }));
    assert.throws(() => json("treasury_upgrade", { ...upgrade, statement_words: "1" }));
  });
  test("only a contract and a wallet signature can use the proof route across a key change", () => {
    const c = { ...leg, lamports: "-1", asset: "0", amount: "0", shown: { Contract: { opening_hex: "01", proof_hex: "02" } } };
    const paid = { ...c, account: zero(32), lamports: "1", shown: { OneTime: "03" } };
    const req = prepare("across_instances", { salt: addr, fee: "0", legs: JSON.stringify([c, paid]) });
    assert.equal(req.path, "/improve");
    assert.equal(req.direct, false);
    const tx = JSON.parse(req.body), rotate = then => ({ kind: "change_key", then });
    assert.ok(contractPair(tx) && contractPair(rotate(tx)));
    assert.ok(!contractPair(rotate(rotate(tx))) && !contractPair(rotate({ ...tx, kind: "market" })));
    assert.ok(!contractPair(rotate({ ...tx, legs: [paid, paid] })));
    assert.ok(!contractPair({ ...tx, legs: [paid, { ...c, shown: { Proven: "01" } }] }));
    assert.ok(!contractPair({ ...tx, legs: [paid, c, c] }));
  });
  test("cross-instance proof tags and signed values survive JSON", () => {
    const across = shown => prepare("across_instances", { salt: addr, fee: "0", legs: JSON.stringify([{ ...leg, shown }]) }).body;
    for (const tag of ["Panel", "Lane", "Book"]) {
      const body = across({ [tag]: "af" });
      assert.ok(body.includes('"salt":[' + Array(4).fill(max).join(",") + "]"));
      assert.ok(body.includes('"lamports":-9223372036854775808'));
      assert.equal(JSON.parse(body).legs[0].shown[tag], "af");
    }
    assert.ok(across({ Signed: { signer_pubkey_hex: addr, signature_hex: sig } }).includes('"Signed"'));
    assert.throws(() => across({ panel: "aa" }));
    assert.throws(() => across({ Lane: "00", Panel: "00" }));
    assert.throws(() => prepare("across_instances", { salt: addr, fee: max + "0", legs: JSON.stringify([{ ...leg, shown: { Book: "ab" } }]) }));
  });
  test("child messages flatten, nested actions recurse and private legs are framed", () => {
    const c = prepare("settle_child", child), parsed = JSON.parse(c.body);
    assert.equal(c.path, "/improve");
    assert.ok(!("above" in parsed) && parsed.signatures_hex[0] === sig && parsed.arrivals[0][1] === "" && parsed.calls[0].message_hex === "01");
    assert.throws(() => prepare("settle_child", { ...child, batch_hex: batch + "ff" }));
    assert.throws(() => prepare("settle_child", { ...child, signatures_hex: '["ab"]' }));
    assert.throws(() => prepare("settle_child", { ...child, arrivals: '[["aa"]]' }));
    const inner = { ...settle, act: "settle", with: [], entries: [], proof_hex: "", fee: 0, acts: [{ act: "open", vk: addr, commitment: addr }] };
    const below = prepare("settle_below", { ...settle, acts: JSON.stringify([inner]) });
    assert.equal(below.path, "/improve");
    assert.equal(JSON.parse(below.body).acts[0].acts[0].act, "open");
    assert.throws(() => prepare("settle_below", { ...settle, at: "1" }));
    assert.throws(() => prepare("settle_below", { ...settle, fee: "199999" }));
    assert.throws(() => prepare("settle_below", { ...settle, acts: JSON.stringify([{ ...inner, acts: [{ ...inner, acts: [inner] }] }]) }));
  });
  test("numbered and nested ledgers reject malformed or substituted state", () => {
    const v = { address: addr, commitment: floor, accounts: [], state_hex: "01", batches: max, lamports: "0" };
    assert.equal(readLedger(childPath("1"), v, addr).batches, max);
    assert.throws(() => readLedger(childPath("0"), v, zero(32)));
    const path = ledgerPath(zero(32) + "/" + addr);
    assert.equal(readLedger(path, { ...v, code: addr, instance: addr }).address, addr);
    assert.throws(() => readLedger(path, v));
    assert.throws(() => ledgerPath([addr, addr, addr, addr].join("/")));
    assert.throws(() => childPath("4"));
  });
}
