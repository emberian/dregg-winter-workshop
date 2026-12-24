// SPDX-License-Identifier: AGPL-3.0-or-later
// What a page gets of the wallet through its Wallet Standard features is what the wallet answered, all of it, for each kind of request that a ledger is worked with. `node --test wallet-ext/tests/`
import assert from "node:assert/strict";
import { test } from "node:test";
import { approved, createWallet } from "../src/provider.ts";

const h = n => "11".repeat(n), record = { commitment: h(32), ciphertext: h(64), body: h(48) }, leg = { scheme: "ed25519", signedDigest: h(50), signature: h(64), publicKey: h(32) };
const spend = { spend: h(9), offer: null, until: null, payout: null, change: { ...record, leafIndex: "0", sealed: null }, nullifier: h(32), root: h(32) };
const PROOFS = { records: [record, record], nonce: "7", signatures: [h(64)], change: null, proofs: [h(5), h(6)] };
/** The answers have the fields of `wallet-wasm`: `update::Signed`, `claims`, `market`, `sealed`, `spend::Public`. */
const ANSWERS = {
  leg, order: leg, quote: leg, basket: leg, gift: leg, transaction: { signedTransaction: h(80) },
  collect: { signatures: [h(64), h(64)] },
  claimsSplit: PROOFS, claimsMerge: PROOFS, claimsRedeem: PROOFS, claimsPay: PROOFS, claimsOrder: PROOFS, claimsTake: PROOFS,
  sealedBasket: { lane: h(50), order: h(200), deposit: h(32) },
  shieldedSwap: { ...spend, offer: { sell: true, amount: "1", least: "1", owner: h(32), saltIn: h(32), saltOut: h(32) } }, shieldedRenew: spend, shieldedExit: { ...spend, admission: h(4) }, shieldedBasket: spend,
  update: { auth: [h(70), h(71)], from: h(32), to: null, slot: "9", tx: h(32), paid: { amount: "1", owner: h(32), salt: h(32), record }, change: { root: h(32) } },
  name: { spend: h(3) }, piece: { spend: h(3) },
};
const BODIES = { transaction: { transaction: h(80) }, shieldedExit: { to: h(32) }, name: { name: "ana", account: h(32), replaces: null }, piece: { piece: { number: "1", record: h(1), envelope: h(1) }, to: h(1), level: "0" } };

test("a page gets the wallet's whole answer to every kind of request", async () => {
  for (const [kind, answer] of Object.entries(ANSWERS)) {
    const wallet = createWallet({ request: async r => {
      if (r.method === "connect") return { accounts: [{ address: "a", publicKey: h(32), pqPublicKey: h(8), pqDevice: h(8) }], network: { name: "Test", rpc: "http://127.0.0.1:1", sequencer: "http://127.0.0.1:2", vault: h(32) } };
      assert.equal(Object.keys(r.request)[0], kind);
      return structuredClone(answer);
    } });
    await wallet.features["standard:connect"].connect();
    assert.deepEqual(await approved(wallet, { [kind]: BODIES[kind] ?? {} }), answer, kind);
  }
});
