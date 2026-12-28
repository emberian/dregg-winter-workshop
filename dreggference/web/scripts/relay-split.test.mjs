// SPDX-License-Identifier: AGPL-3.0-or-later
// Negative controls for the walk's reader. No simulated node, proof or settlement.
import assert from "node:assert/strict";
import test from "node:test";
import { commitment, checkDeed, deedSalt } from "./relay-split-evidence.mjs";

const alice = "11".repeat(32), bob = "22".repeat(32), relay = "33".repeat(32), split = "44".repeat(32);
const fee = 5000n, number = 18446744073709551615n;
const due = { way: "letter", to: split, words: [1, 1000000], lamports: "5000", last_slot: "3650" };
const deliver = { address: relay, what: { move: "collect", place: 0n }, number, due };
const mail = { address: split, what: { move: "mail", words: [1n, 1000000n], fee }, number, owner: relay };

test("the relay Collect and receiving Mail identify the same deed, including words and fee", () => {
  const salt = deedSalt(deliver);
  assert.equal(salt, deedSalt(mail));
  for (const change of [{ to: alice }, { words: [2, 1000000] }, { words: [1, 1000001] }, { lamports: "5001" }])
    assert.notEqual(salt, deedSalt({ ...deliver, due: { ...due, ...change } }));
  for (const change of [{ address: bob }, { number: number - 1n }])
    assert.notEqual(salt, deedSalt({ ...deliver, ...change }));
  assert.notEqual(salt, deedSalt({ ...mail, what: { move: "fund", lamports: fee } }));
});

test("delivery needs a single two-agent transfer, with exact amounts, keys and nonces", () => {
  const rows = [[{ address: relay, nonce: "4", under: alice }, -fee], [{ address: split, nonce: "1", under: bob }, fee]];
  const legs = rows.map(([a, lamports]) => ({ is: "leg", account: a.address, nonce: BigInt(a.nonce), key: a.under,
    floor: null, signed: false, lamports, asset: "0", amount: 0n }));
  const tx = { salt: deedSalt(deliver), digest: "ab".repeat(32), items: [...legs, { is: "fee", lamports: 0n }] };
  const check = tape => checkDeed(tape, deliver, rows);
  assert.equal(check([tx]), tx.digest);
  assert.throws(() => check([tx, tx]));
  assert.throws(() => check(legs.map(l => ({ ...tx, items: [l, tx.items[2]] }))));
  for (const change of [{ key: bob }, { account: bob }, { lamports: -1n }, { nonce: 3n }, { signed: true }, { amount: 1n }])
    assert.throws(() => check([{ ...tx, items: [{ ...legs[0], ...change }, ...tx.items.slice(1)] }]));
});

test("a claim binds the actual beneficiary, position and deadline", () => {
  const claim = { ...deliver, address: split, owner: bob, what: { move: "collect", place: 1n },
    due: { way: "here", to: bob, lamports: "1000000", last_slot: "3660" } };
  const salt = deedSalt(claim);
  assert.throws(() => deedSalt({ ...claim, owner: alice }));
  assert.notEqual(salt, deedSalt({ ...claim, what: deliver.what }));
  assert.notEqual(salt, deedSalt({ ...claim, due: { ...claim.due, last_slot: "3661" } }));
});

test("equal account balances do not imply the same agent state", () => {
  const a = { mind: { is: "reflex", digest: alice + "00".repeat(18) }, wake_at: null, next_mind: null,
    asset_treasury: [], asset_dues: [], treasury: "0", spent_epoch: "0", spent: "5000", episodes: "1",
    inbox: [], cut: null, dues: [due], memory: ["1"], room: 8 };
  const held = commitment(a);
  for (const change of [{ dues: [{ ...due, words: [1, 1] }] }, { dues: [{ ...due, to: bob }] }, { memory: ["2"] },
    { dues: [], treasury: "5000" }, { dues: [], inbox: [{ from: alice, fee: "5000", words: ["1", "1000000"] }] }])
    assert.notEqual(held, commitment({ ...a, ...change }));
});
