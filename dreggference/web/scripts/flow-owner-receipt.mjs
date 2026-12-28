// SPDX-License-Identifier: AGPL-3.0-or-later
// Evidence for the isolated owner-collection network. The V3 vault counts
// proofs. Its last outbox is indexed by proof, not by the ledger's sequence.
import assert from "node:assert/strict";
import { keccak_256 } from "@noble/hashes/sha3.js";
import { base58, concat, hex, unhex } from "../wallet-ext/src/wire.ts";
import { evidence } from "../wallet-ext/src/tape.ts";
import { unbase58 } from "./l1-fault.mjs";

export function checkReview(review, sell, delegated) {
  assert.equal(review.refused, null);
  assert.equal(review.title, "Submit a shielded flow order", "collection must not prompt again");
  const effect = label => review.effects.find(e => e.label === label);
  const terms = effect("Who learns the terms");
  assert.equal(terms.level, delegated ? "warn" : "info");
  assert.match(terms.text, delegated ? /side, size and limit/ : /wallet keeps the opening/);
  assert.match(effect("Privacy batch").text, /at least 3 non-public orders/);
  assert.match(effect("Clearing fee").text, sell ? /^0 lamports\b/ : /^35000 lamports\b/);
}

// Match the actual RPC transaction to the signature looked up for this
// proof's outbox. The single-verifier V3 OP_SETTLE takes seven accounts.
export function settlementInstruction(row, tx, { vault, bridge, outbox }) {
  assert.equal(row.confirmationStatus, "finalized");
  assert.equal(row.err, null);
  assert.equal(tx.meta.err, null);
  assert.equal(tx.slot, row.slot);
  assert.equal(tx.transaction.signatures[0], row.signature);
  assert.equal(unbase58(row.signature).length, 64);
  const { accountKeys: keys, instructions } = tx.transaction.message;
  const found = [];
  for (const i of instructions) {
    if (keys[i.programIdIndex] !== bridge) continue;
    const data = unbase58(i.data);
    if (data[0] !== 3) continue;
    assert.ok(data.length === 1 || data.length === 65);
    const accounts = i.accounts.map(k => keys[k]);
    assert.equal(accounts.length, 7);
    assert.equal(accounts[0], keys[0]);
    assert.equal(accounts[1], vault);
    assert.equal(accounts[3], outbox);
    assert.equal(accounts[4], "1".repeat(32));
    assert.equal(unbase58(accounts[2]).length, 32);
    assert.ok(![vault, bridge, outbox, accounts[4]].includes(accounts[2]));
    found.push({ signature: row.signature, receipt: accounts[2], slot: row.slot });
  }
  assert.ok(found.length <= 1);
  return found[0];
}

export function checkCredit(credit, order, pair, state, head, vault) {
  assert.equal(credit.state, "credited");
  assert.equal(credit.intent, order.payout.commitment);
  assert.equal(credit.asset, state.of.asset);
  assert.equal(credit.fee, "35000");
  assert.equal(credit.change.commitment, order.change.commitment);
  assert.equal(credit.change.spent, false);
  assert.equal(BigInt(credit.debit), pair.budget + BigInt(credit.change.amount));
  for (const k of ["money", "goods"]) {
    assert.deepEqual(credit[k], pair[k]);
    assert.ok(BigInt(credit[k].amount) > 0n);
  }
  assert.notEqual(credit.money.commitment, credit.goods.commitment);
  assert.equal(credit.root, head.postState);
  assert.equal(credit.certifiedNext, state.batches);
  assert.equal(credit.consumed, head.inbox);
  assert.equal(credit.settlements, vault.batchSeq);
}

export async function custodyReceipt({ core, node, rpc, pins, manifest, state, seq, account }) {
  const { anchor, bridge, vault } = pins;
  assert.equal(manifest.vault_address_hex, vault);
  assert.equal(manifest.program_id_hex, bridge);
  assert.equal(state.of.account, account);
  const batch = await node.batch(BigInt(seq));
  assert.equal(batch.settled, true);
  const { package: light, data } = evidence(batch);
  const head = core.call({ verifyBatch: { anchor, light: light.length } }, concat([light, data]));
  assert.equal(head.instance, vault);
  assert.equal(head.seq, seq);
  assert.equal(BigInt(seq) + 1n, BigInt(state.batches));
  assert.equal(head.postState, state.commitment);
  assert.equal(core.call({ verifyLight: { anchor } }, unhex(state.light)).digest, head.digest);
  const b = await node.buckets("0");
  const pkg = unhex(b.account.package_hex);
  assert.equal(core.call({ verifyLight: { anchor } }, pkg).digest, head.digest);
  const shown = core.call({ verifyAccount: { anchor, account: { address: account, opening: b.account.escape.self, held: null } } }, pkg);
  assert.equal(shown.seq, seq);
  assert.ok(shown.commitment && shown.nonce !== null);

  const raw = await rpc.account(base58(vault), "finalized");
  assert.equal(raw?.owner, base58(bridge));
  const h = core.call({ vaultV3: { pins } }, raw.data);
  assert.ok(!h.frozen && BigInt(h.batchSeq) > 0n && BigInt(h.batchSeq) <= BigInt(state.batches));
  assert.equal(h.stateRoot + "00".repeat(18), head.postState);
  assert.equal(h.consumedSeq, head.inbox);
  assert.deepEqual(manifest.custody.decider, [...unhex(h.decider)]);
  // bridge_vault::{settle_vk_hash_v3, V3_VK_HASH}. This fixture pins
  // one verifier. A set of keys would require a membership path too.
  assert.deepEqual(manifest.custody.batch_verifiers ?? [], []);
  const pin = keccak_256(concat([new TextEncoder().encode("SSQVVK01"), unhex(h.decider),
    Uint8Array.from(manifest.custody.batch_circuit), unhex(vault)]));
  assert.equal(hex(raw.data.slice(136, 168)), hex(pin), "another custody circuit");
  const proof = BigInt(h.batchSeq) - 1n;
  const outbox = base58(core.call({ vaultV3: { pins, seq: proof } }, raw.data).outbox);
  const rows = await rpc.ask("getSignaturesForAddress", outbox, { commitment: "finalized", limit: 32 });
  const matches = [];
  for (const row of rows) {
    if (row.err) continue;
    const tx = await rpc.ask("getTransaction", row.signature, { encoding: "json", commitment: "finalized", maxSupportedTransactionVersion: 1 });
    const hit = settlementInstruction(row, tx, { vault: base58(vault), bridge: base58(bridge), outbox });
    if (hit) matches.push(hit);
  }
  assert.equal(matches.length, 1, "missing or ambiguous settlement for the last outbox");
  return { head, vault: h, shown, proof: String(proof), outbox, ...matches[0] };
}
