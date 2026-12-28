// SPDX-License-Identifier: AGPL-3.0-or-later
// Independent receipt for the local six-step walk. Only consume tapes from
// settledBatches and final balances from settledKey at the very same head.
import assert from "node:assert/strict";
import { address32, hex, unhex } from "../wallet-ext/src/wire.ts";
import { compressStep, stepChain, stepWord } from "../wallet-ext/src/polytope.ts";
import { quoteOrderbookLocal } from "../src/quoting.ts";
import { bookTransfer } from "./shared-book-check.mjs";

const fee = 5_000n, deposited = 300_000_000n, lot = 2_000_000n;
const key = words => hex(stepWord(...words));

// Rebuild What::Listing from the actual request and the observed one-time
// signature nonce. This binds the slot, price or limit, and both returns.
export function listingId(signed, cash, tokens) {
  const { owner, nonce, action: a } = signed;
  const [left, right] = a.act === "quote"
    ? [stepWord(a.ask ? 7 : 6, a.price, a.qty, a.slot), stepWord(1, cash, tokens, 0)]
    : [stepWord(a.sell ? 3 : 2, a.amount, a.least, a.sell ? cash : tokens), stepWord(BigInt(a.limit))];
  const salt = stepChain(left, right, stepWord(nonce));
  return hex(stepChain(compressStep(salt, stepWord()), stepWord(...(a.book ?? a.venue)), unhex(owner)));
}

export function checkPersonalBook(tape, { maker, taker, book, asset, post, fill, collect, price, bought, owed, feeParts }) {
  assert.equal(new Set([maker, taker, book]).size, 3);
  assert.deepEqual([post.owner, fill.owner, collect.owner], [maker, taker, maker]);
  const [p, f, c] = [post.action, fill.action, collect.action];
  assert.deepEqual([p.act, p.ask, p.qty, p.price], ["quote", true, lot, price]);
  assert.deepEqual([c.act, c.ask, c.slot, c.price, c.qty], ["quote", true, p.slot, 0n, 0n]);
  assert.deepEqual([f.act, f.sell, f.amount], ["order", false, 4_000_000n]);
  assert.ok(bought > 0n && bought < lot && bought >= f.least && owed > fee && owed <= f.amount);
  // In this fresh personal book only the posted ask can have filled.
  // Compute the venue toll and rounding from the pre-trade terms. An
  // internally consistent underpayment at collection must still fail.
  const quote = quoteOrderbookLocal({
    slots: [{ maker: 1, ask: true, price: String(p.price), qty: String(p.qty), seq: "0" }],
    feePartsBps: BigInt(feeParts), sellTokens: f.sell, giveAtoms: f.amount, limitPriceLamports: BigInt(f.limit),
  });
  assert.deepEqual([quote.crosses, quote.lastPrice, quote.paysAtoms, f.amount - quote.feeAtoms],
    [1, price, bought, owed], "personal fill differs from the quoted price or toll");
  const actions = [[post, 0n, -lot], [fill, -f.amount, bought], [collect, owed, lot - bought]];
  const ids = actions.map(([signed, cash, tokens], i) => {
    const actual = bookTransfer(tape, signed, { book, asset, position: BigInt(i), cash, tokens });
    assert.equal(actual, listingId(signed, cash, tokens), "the settled transaction differs from the reviewed personal book action");
    return actual;
  });
  assert.deepEqual(tape.filter(t => t.items.some(i => i.is === "leg" && i.account === book)).map(t => t.digest), ids);
  return ids;
}

export function checkPublicTrade(history, { tip, pool, poolOrder, makerAccount, takerAccount, grant, treasury, stages, ...order }) {
  assert.equal(BigInt(tip.seq) + 1n, BigInt(history.length));
  assert.match(tip.digest, /^(?!0{64})[0-9a-f]{64}$/);
  const tape = history.flat();
  const { maker, taker, asset, bought, owed } = order;
  const ids = checkPersonalBook(tape, order);
  const paid = BigInt(stages.find(s => s.name === "swap").paid);
  const lease = BigInt(stages.find(s => s.name === "name").lease);
  const exits = stages.filter(s => s.name === "withdraw" || s.name === "then a good proof pays");
  assert.equal(exits.length, 3);
  const controls = stages.filter(s => s.name === "no proof, no payment" || s.name === "damaged proof refused");
  assert.equal(controls.length, 2);
  assert.equal(BigInt(stages.find(s => s.name === "collect").lamports), owed - fee);
  const items = tape.flatMap(t => t.items);
  const deposits = items.filter(i => i.is === "deposit" && [maker, taker].includes(i.to));
  assert.deepEqual(deposits.map(i => [i.to, i.lamports]), [[maker, grant], [maker, deposited], [taker, grant]]);

  // This pool transaction contains claimed legs. Check the account effect,
  // not an exact signed minimum or deadline absent from the current tape.
  const a = poolOrder.action;
  assert.deepEqual([poolOrder.owner, a.act, a.sell, a.amount, a.fee, key(a.venue)],
    [maker, "order", false, 50_000_000n, fee, pool]);
  // Only listings carry a separate once field. The pool nonce comes
  // from the signature, and the claimed leg has its own expiry.
  assert.equal(a.once, undefined);
  assert.equal(a.limit, null);
  assert.ok(paid >= a.least && paid >= lot);
  const byWallet = tape.filter(t => t.items.some(i => i.is === "leg" && [maker, taker].includes(i.account)));
  const [registration, swap, ...later] = byWallet;
  assert.match(swap.digest, /^(?!0{64})[0-9a-f]{64}$/);
  assert.equal(new Set([swap.digest, ...ids]).size, 4);
  const makerLegs = byWallet.flatMap(tx => tx.items.filter(i => i.is === "leg" && i.account === maker));
  assert.deepEqual(makerLegs.map(leg => leg.nonce), [0n, 1n, 2n, 3n, 4n, 5n, 6n]);
  const one = (tx, kind) => {
    const rows = tx.items.filter(i => i.is === kind);
    assert.equal(rows.length, 1, kind);
    return rows[0];
  };
  const charge = (tx, amount = fee) => assert.equal(one(tx, "fee").lamports, amount);
  const payment = (tx, to, amount, cost) => {
    const debit = tx.items.filter(i => i.is === "leg" && i.account === maker);
    assert.equal(debit.length, 1);
    assert.deepEqual([debit[0].signed, debit[0].asset, debit[0].lamports, debit[0].amount], [true, "0", -amount - cost, 0n]);
    assert.deepEqual(one(tx, "exit"), { is: "exit", to: address32(to), lamports: amount });
    charge(tx, cost);
  };
  payment(registration, treasury, lease, 0n);
  assert.equal(swap.items.length, 3);
  const [buyer, venue] = swap.items;
  assert.deepEqual([buyer.is, buyer.account, buyer.signed, buyer.nonce, buyer.asset, buyer.lamports, buyer.amount],
    ["leg", maker, false, poolOrder.nonce, asset, -a.amount - fee, paid]);
  assert.deepEqual([venue.is, venue.account, venue.signed, venue.asset, venue.lamports, venue.amount],
    ["leg", pool, false, asset, a.amount, -paid]);
  charge(swap);
  assert.equal(later.length, 3 + exits.length);
  assert.deepEqual(later.slice(0, 3).map(t => t.digest), ids);
  let cash = grant + deposited - lease - a.amount + owed - 3n * fee;
  for (const [i, { to, lamports }] of exits.entries()) {
    const tx = later[i + 3];
    assert.equal(tx.items.length, 3);
    payment(tx, to, BigInt(lamports), fee);
    if (i) {
      const seq = history.findIndex(batch => batch.includes(tx));
      const c = controls[i - 1];
      assert.ok(c.previous < c.l1Seq && c.l1Seq <= seq && seq <= c.certified,
        "the unpaid withdrawal was not certified during the control");
    }
    cash -= BigInt(lamports) + fee;
  }
  const read = x => [x.seq, x.asset, BigInt(x.lamports), BigInt(x.tokens)];
  assert.deepEqual(read(makerAccount), [tip.seq, asset, cash, paid - bought]);
  assert.deepEqual(read(takerAccount), [tip.seq, asset, grant - 4_000_000n - fee, bought]);
  return { seq: tip.seq, digest: tip.digest, bookTransactions: ids, poolEffect: swap.digest,
    makerLamports: makerAccount.lamports, takerLamports: takerAccount.lamports };
}

// The index and transaction RPCs must identify the same result. Addresses
// supplied outside the static message are not supported by this walk.
export function rpcMessage({ signature, slot, err }, result) {
  assert.ok(typeof signature === "string" && signature.length > 0);
  assert.ok(Number.isSafeInteger(slot) && slot >= 0);
  assert.ok(err === null || (err && ["string", "object"].includes(typeof err)));
  assert.equal(result.transaction.signatures[0], signature);
  assert.equal(result.slot, slot);
  assert.deepEqual(result.meta.err, err);
  if (result.meta.loadedAddresses !== undefined)
    assert.deepEqual(result.meta.loadedAddresses, { readonly: [], writable: [] });
  return result.transaction.message;
}
