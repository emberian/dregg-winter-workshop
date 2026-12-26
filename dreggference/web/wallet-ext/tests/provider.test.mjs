// SPDX-License-Identifier: AGPL-3.0-or-later
// What a page gets of the wallet through its Wallet Standard features is what the wallet answered, all of it, for each kind of request that a ledger is worked with. `node --test wallet-ext/tests/`
import assert from "node:assert/strict";
import { test } from "node:test";
import { approved, createWallet } from "../src/provider.ts";
import { encode } from "../src/wire.ts";

const h = n => "11".repeat(n), record = { commitment: h(32), ciphertext: h(64), body: h(48) }, leg = { scheme: "ed25519", signedDigest: h(50), signature: h(64), publicKey: h(32) };
const spend = { spend: h(9), until: null, payout: null, change: { ...record, leafIndex: "0", sealed: null }, nullifier: h(32), root: h(32) };
const PROOFS = { records: [record, record], nonce: "7", signatures: [h(64)], change: null, proofs: [h(5), h(6)] };
/** The answers have the fields of `wallet-wasm`: `update::Signed`, `claims`, `market`, `sealed`, `spend::Public`. */
const ANSWERS = {
  leg, order: leg, quote: leg, basket: { signatures: [h(64), h(64)] }, gift: leg, rangeMint: leg, rangeBurn: leg, rangeCollect: { signatures: [h(64), h(64)] }, transaction: { signedTransaction: h(80) },
  collect: { signatures: [h(64), h(64)] },
  claimsSplit: PROOFS, claimsMerge: PROOFS, claimsRedeem: PROOFS, claimsPay: PROOFS, claimsOrder: PROOFS, claimsTake: PROOFS,
  sealedBasket: { lane: h(50), order: h(200), deposit: h(32) },
  submitSealedEnvelope: { envelope: h(90) },
  submitFlowOrder: { spend: h(9), nullifier: h(32), settled: { waits: true, until: "9", met: false } }, shieldedRenew: spend, shieldedExit: { ...spend, admission: h(4) }, shieldedBasket: spend,
  update: { auth: [h(70), h(71)], from: h(32), to: null, until: "9", tx: h(32), paid: { amount: "1", owner: h(32), salt: h(32), record }, change: { root: h(32) } },
  name: { spend: h(3) }, piece: { spend: h(3) },
};
/** What a ledger asks with: the numbers are as `encode` writes them, and what is not there is left out. */
const BODY = { of: h(32), amount: 7n, gate: undefined, list: [1n, h(2)] }, SENT = { of: h(32), amount: "7", list: ["1", h(2)] };

test("a page gets the wallet's whole answer to every kind of request", async () => {
  // The node says that it is no gateway of relays, as a plain one does. Without that word nothing is asked of Solana.
  globalThis.fetch = async url => new Response(JSON.stringify(String(url).endsWith("/relays") ? { error: "no such thing here" } : { jsonrpc: "2.0", id: 1, result: "a first block that nobody knows" }));
  for (const [kind, answer] of Object.entries(ANSWERS)) {
    const wallet = createWallet({ request: async r => {
      if (r.method === "connect") return { accounts: [{ address: "a", publicKey: h(32), pqPublicKey: h(8), pqDevice: h(8) }], network: { name: "Test", rpc: "http://127.0.0.1:1", sequencer: "http://127.0.0.1:2", vault: h(32) } };
      assert.deepEqual(encode(r.request), { [kind]: kind === "transaction" ? { transaction: h(80) } : SENT });
      return structuredClone(answer);
    } });
    await wallet.features["standard:connect"].connect();
    assert.deepEqual(await approved(wallet, { [kind]: kind === "transaction" ? { transaction: h(80) } : BODY }), answer, kind);
  }
});
