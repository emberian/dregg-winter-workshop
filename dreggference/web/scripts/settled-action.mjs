// SPDX-License-Identifier: AGPL-3.0-or-later
// Read an order out of the published batch, independently of the posting wallet.
// A count of settled batches alone cannot say that any one of them took the order.
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { steps } from "../src/batch.ts";
import { valueExitProof } from "../wallet-ext/src/custody.ts";
import { verifySharedBook } from "../wallet-ext/src/checked-book.ts";
import { Core } from "../wallet-ext/src/core.ts";
import { Solana } from "../wallet-ext/src/node.ts";
import { evidence } from "../wallet-ext/src/tape.ts";
import { base58, concat } from "../wallet-ext/src/wire.ts";

let reader;
async function core() {
  return reader ??= readFile(process.env.WALLET_WASM ?? new URL("../src/wasm/wallet.wasm", import.meta.url)).then(b => Core.load(b));
}

// Playwright's postDataJSON loses the low bits of an account's u64 words.
export function signedAction(response) {
  const body = JSON.parse(response.request().postData(), (_, v, ctx) => typeof v === "number" ? BigInt(ctx.source) : v);
  const action = body.then ?? body, words = action.from ?? action.owner_key ?? action.order?.owner_key;
  assert.equal(words.length, 4);
  const key = Buffer.alloc(32);
  words.forEach((word, i) => key.writeBigUInt64LE(word, 8 * i));
  const hex = action.auth_hex ?? action.signature_hex;
  assert.match(hex, /^(?:[0-9a-f]{2})+$/);
  // step::keys::Signature::to_bytes, with the expiry appended on a transfer.
  const sig = Buffer.from(hex, "hex");
  assert.equal(sig.readUInt32LE(16), 128);
  assert.equal(sig.readUInt32LE(20 + 128 * 32), 10);
  assert.equal(sig.length, 24 + (128 + 10) * 32 + (action.auth_hex ? 8 : 0));
  return { action, owner: key.toString("hex"), nonce: sig.readBigUInt64LE(0) };
}

async function published(checker, anchor, ask, seq) {
  const b = await ask("/light/batch/" + seq);
  assert.equal(b.settled, true, "the recorded batch has not settled");
  const { package: light, data } = evidence(b);
  const head = checker.call({ verifyBatch: { anchor, light: light.length } }, concat([light, data]));
  assert.equal(BigInt(head.seq), seq);
  const tape = steps(b.data_hex, key => checker.call({ accountAt: { key } }));
  return { head, light, tape, batch: b };
}

async function vault(net) {
  const { value } = await new Solana(net.rpc).ask("getAccountInfo", base58(net.vault), { encoding: "base64", commitment: "finalized" });
  assert.equal(value?.owner, base58(net.bridge), "the vault must belong to the pinned Solana program");
  return Buffer.from(value.data[0], "base64");
}

// Check the digest at the header's own position in the direct vault.
// A header outside the retained history has no receipt here.
export function checkDirectDigest(checker, raw, head) {
  const digest = checker.call({ settledDigest: { seq: head.seq } }, raw);
  assert.ok(digest, "no retained settlement for batch " + head.seq);
  assert.equal(digest, head.digest, "Solana settled another header at batch " + head.seq);
}

// An account under a key. Check its actual opening and the digest at its
// own sequence in the finalized vault, even if the chain has moved on.
export async function settledKey(net, address, account) {
  const checker = await core(), pkg = Buffer.from(account.package_hex, "hex");
  const head = checker.call({ verifyLight: { anchor: net.anchor } }, pkg);
  assert.equal(head.instance, net.vault);
  const shown = checker.call({ verifyAccount: { anchor: net.anchor,
    account: { address, opening: account.escape.self, held: null } } }, pkg);
  assert.ok(shown.under && shown.nonce !== null, "expected an account under a key");
  assert.deepEqual([account.key_hex, account.seq, account.lamports, account.nonce, account.commitment_hex],
    [address, head.seq, shown.lamports, shown.nonce, shown.commitment.slice(0, 64)]);
  checkDirectDigest(checker, await vault(net), head);
  return shown;
}

// Bind the public view and opening to the same finalized header yielded by
// settledBatches. The caller supplies either a direct read or the actual
// response received by a visitor before submitting an order.
export async function settledBook(net, head, markets, address, account) {
  const checker = await core(), anchor = net.anchor;
  const shown = checker.call({ verifyLight: { anchor } }, Buffer.from(account.package_hex, "hex"));
  assert.equal(shown.instance, net.vault);
  assert.deepEqual([shown.seq, shown.digest, shown.postState], [head.seq, head.digest, head.postState]);
  const state = { slot: markets.slot, commitment: head.postState, batches: String(BigInt(head.seq) + 1n) };
  return verifySharedBook(checker, anchor, { account: async () => account }, state, markets, address);
}

// Walk back from the latest settled header over verified state transitions.
export async function* settledBatches(ask, net, from) {
  const checker = await core(), raw = await vault(net);
  const end = BigInt(checker.call("vault", raw).settled);
  assert.ok(end > from, "no L1 settlement since the action");
  let next;
  for (let seq = end - 1n; seq >= from; seq--) {
    const { head, light, tape } = await published(checker, net.anchor, ask, seq);
    checkDirectDigest(checker, raw, head);
    if (next) assert.equal(head.postState, next.prevState);
    else checker.call({ settledVault: { anchor: net.anchor, light: light.length } }, concat([light, raw]));
    next = head;
    yield { head, tape, end };
  }
}

// A public payment floor moves in a pair with one signed wallet leg.
// Funding can put the wallet first. Both orders must bind the same amounts.
export function treasuryTransfers(tape, address) {
  const transfers = [];
  for (const t of tape) {
    const program = t.items.find(i => i.is === "leg" && i.account === address);
    if (!program) continue;
    const wallet = t.items.find(i => i.is === "leg" && i.account !== address);
    assert.ok(t.digest && wallet?.signed && !program.signed, "expected a contract and a signing account");
    assert.equal(t.items.length, 3, "extra item in treasury payment");
    assert.equal(t.items.find(i => i.is === "fee")?.lamports, 0n);
    for (const leg of [wallet, program]) assert.deepEqual([leg.asset, leg.amount], ["0", 0n]);
    assert.equal(wallet.lamports, -program.lamports);
    transfers.push({ nonce: program.nonce, account: wallet.account, lamports: wallet.lamports, tx: t.digest });
  }
  return transfers;
}

export async function marketReceipt(ask, from, payment, venue, cost, tx) {
  for await (const { head, tape, end } of settledBatches(ask, await ask("/network"), from)) {
    for (const t of tape) {
      if (!t.digest || (tx && tx !== t.digest)) continue;
      const leg = account => t.items.find(i => i.is === "leg" && i.account === account);
      const payer = leg(payment.owner), book = leg(venue);
      if (!book || !payer || payer.nonce !== payment.nonce) continue;
      assert.equal(book.lamports, cost);
      assert.equal(payer.lamports, -cost - 5000n);
      assert.equal(t.items.find(i => i.is === "fee")?.lamports, 5000n);
      return { seq: head.seq, digest: head.digest, tx: t.digest, nonce: String(payer.nonce), delta: String(payer.lamports), vaultNext: String(end) };
    }
  }
  assert.fail("no settled transaction has the venue, holder and signed nonce");
}

// A V3 proof can close several ledger headers. Sample the real Solana account
// on both sides of this isolated withdrawal. Never use its outbox index as a header number.
export async function custodyPoint(ask, net, next) {
  const checker = await core(), pins = { bridge: net.bridge, vault: net.vault };
  const { head } = await published(checker, net.anchor, ask, BigInt(next) - 1n);
  const v = checker.call({ vaultV3: { pins } }, await vault(net));
  assert.equal(head.instance, net.vault);
  assert.equal(head.postState.slice(0, 64), v.stateRoot, "vault and ledger roots differ at boundary");
  assert.equal(head.inbox, v.consumedSeq, "vault and ledger inbox prefixes differ");
  return { next: BigInt(next), proof: BigInt(v.batchSeq), root: head.postState, consumed: BigInt(head.inbox) };
}

export async function tokenReceipt(ask, net, receipt, payment, before, after) {
  assert.equal(after.proof, before.proof + 1n, "ambiguous custody proof range");
  assert.equal(BigInt(receipt.proofIndex), before.proof);
  const width = after.next - before.next;
  assert.ok(width > 0n && width <= 64n, "invalid custody span");
  const checker = await core(), pins = { bridge: net.bridge, vault: net.vault };
  const v = checker.call({ vaultV3: { pins, seq: before.proof } }, await vault(net));
  assert.equal(base58(v.outbox), receipt.outbox);
  const { action, nonce, owner } = payment;
  const exits = [];
  let root = before.root, inbox = before.consumed, matched, epoch;
  for (let seq = before.next; seq < after.next; seq++) {
    const { head, tape, batch } = await published(checker, net.anchor, ask, seq);
    assert.equal(head.instance, net.vault);
    assert.equal(head.prevState, root);
    epoch ??= head.epoch;
    assert.equal(head.epoch, epoch);
    root = head.postState;
    assert.ok(BigInt(head.inbox) >= inbox);
    inbox = BigInt(head.inbox);
    // Check the ordered exits against this header before using any of them
    // to reconstruct the Solana outbox path.
    const of = { header: batch.header_hex, exits: batch.exits.map(x => ({
      to: x.recipient_hex, lamports: x.tokens ?? x.lamports, kind: String(x.kind), data: x.what_hex,
    })) };
    checker.call({ exits: { pins, of, to: action.to_hex } });
    const position = receipt.index - exits.length;
    exits.push(...batch.exits);
    if (position < 0 || position >= batch.exits.length) continue;
    const exit = batch.exits[position];
    assert.deepEqual([exit.what_hex, exit.recipient_hex, exit.kind, exit.lamports, exit.tokens],
      [action.mint_hex, action.to_hex, 5 + 256 * Number(action.decimals), "0", String(action.amount)]);
    const sent = tape.filter(t => t.digest && t.items.some(i => i.is === "sent" && i.to === action.to_hex &&
      i.mint === action.mint_hex && i.amount === action.amount && BigInt(i.decimals) === action.decimals));
    assert.equal(sent.length, 1, "expected one matching withdrawal");
    const leg = sent[0].items.find(i => i.is === "leg" && i.account === owner);
    assert.ok(leg?.signed, "no signed leg for the withdrawing account");
    assert.equal(leg.nonce, nonce);
    assert.equal(leg.lamports, -5000n);
    assert.equal(leg.amount, -action.amount);
    matched = { batch: head.seq, digest: head.digest, tx: sent[0].digest, nonce: String(nonce) };
  }
  assert.ok(matched);
  assert.equal(root, after.root);
  assert.equal(inbox, after.consumed);
  const branch = valueExitProof(net.vault, before.proof, exits, receipt.index, action.mint_hex);
  assert.equal(branch.siblings.join(""), receipt.pathHex, "claim does not open the ordered exits of this span");
  return { ...matched, first: String(before.next), last: String(after.next - 1n), vaultNextProof: String(after.proof) };
}
