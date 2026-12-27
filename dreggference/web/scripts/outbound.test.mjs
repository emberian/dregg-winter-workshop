// SPDX-License-Identifier: AGPL-3.0-or-later
// An order that leaves the ledger for an EVM chain, from the page's side: what a block that the network follows shows of it, read by a played Ethereum wallet. `node --test scripts/outbound.test.mjs`
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import test from "node:test";
import { checkDeliveryCode, headerOf, overdue, receipt } from "../src/lib/outbound.ts";
import { followedHeads } from "../src/lib/venue.ts";
import { accountKey, decodeHeader, keccak, rlpBytes, rlpItems, rlpList, slotKey } from "../src/interchain_atomic.ts";
import { deliverRequest, refundRequest, unpaidMove } from "../wallet-ext/src/ledger.ts";
import { hex, unhex } from "../wallet-ext/src/wire.ts";

const NAMES = ["parentHash", "sha3Uncles", "miner", "stateRoot", "transactionsRoot", "receiptsRoot", "logsBloom", "difficulty", "number", "gasLimit", "gasUsed", "timestamp", "extraData", "mixHash", "nonce",
  "baseFeePerGas", "withdrawalsRoot", "blobGasUsed", "excessBlobGas", "parentBeaconBlockRoot", "requestsHash"];
const NUMBERS = new Set(["difficulty", "number", "gasLimit", "gasUsed", "timestamp", "baseFeePerGas", "blobGasUsed", "excessBlobGas"]);
/** A raw header as JSON-RPC tells of it. */
const told = raw => Object.fromEntries(rlpItems(raw, 32).map((x, i) => [NAMES[i], "0x" + (NUMBERS.has(NAMES[i]) ? BigInt("0x" + (hex(x.body) || "0")).toString(16) : hex(x.body))]));

test("a real block's header is made again from what an RPC tells of it, and no other passes for it", () => {
  const { chains } = JSON.parse(readFileSync(new URL("../src/interchain_capture.json", import.meta.url), "utf8"));
  let blocks = 0;
  for (const { parts } of Object.values(chains)) for (const h of Object.values(parts)) {
    let raw;
    try { raw = unhex(h); decodeHeader(raw, "a part"); } catch { continue; }
    blocks++;
    const b = told(raw), want = hex(keccak(raw));
    assert.equal(hex(headerOf(b, want)), h);
    assert.throws(() => headerOf({ ...b, timestamp: "0x1" }, want), /another block/);
    assert.throws(() => headerOf({ ...b, number: undefined }, want), /no number/);
    // A field of a fork to come changes the hash, and is not passed over.
    assert.throws(() => headerOf({ ...b, slotNumber: "0x5" }, want), /another block/);
  }
  assert.ok(blocks > 0, "the capture has headers");
  assert.throws(() => headerOf(null, "00"), /does not have the block/);
});

// --- A chain of one contract ---

const le = (n, k) => { let s = ""; for (let i = 0; i < k; i++) s += (n >> BigInt(8 * i) & 255n).toString(16).padStart(2, "0"); return s; };
const DELIVERY = "d1".repeat(20), SLOT = "5a".repeat(32), PAYER = "77".repeat(32), LAST = 1_800_000_000n;
const order = { asked: { chainId: "8453", delivery: DELIVERY, recipient: "22".repeat(20), asset: "00".repeat(20), amount: "1000000", expiry: String(LAST), lamports: "500000000" },
  terms: "ab".repeat(236), salt: "00".repeat(32), account: "01".repeat(32), funded: "02".repeat(50), order: "03".repeat(32), slot: SLOT, call: "", owner: "04".repeat(32), noteSalt: "05".repeat(24), back: "499995000",
  record: { commitment: "06".repeat(32), ciphertext: "07".repeat(8), body: "08".repeat(40) } };
/** The one leaf of a trie. */
const leaf = (key, value) => rlpList([rlpBytes(Uint8Array.of(0x20, ...key)), rlpBytes(value)]);

function chain({ paid, time, at = 100n }) {
  // Where nobody paid the contract still has another payment's receipt, so that the slot is shown to be absent.
  const storage = leaf(slotKey(BigInt("0x" + (paid ? SLOT : "5b".repeat(32)))), rlpBytes(unhex(paid ?? "66".repeat(32))));
  const code = keccak(Uint8Array.of(1, 2, 3)), account = leaf(accountKey(unhex(DELIVERY)), rlpList([rlpBytes(Uint8Array.of(1)), rlpBytes(new Uint8Array()), rlpBytes(keccak(storage)), rlpBytes(code)]));
  const h32 = b => rlpBytes(new Uint8Array(32).fill(b)), num = n => rlpBytes(n === 0n ? new Uint8Array() : unhex(n.toString(16).padStart(2 * Math.ceil(n.toString(16).length / 2), "0")));
  const raw = rlpList([h32(1), h32(2), rlpBytes(new Uint8Array(20)), rlpBytes(keccak(account)), h32(4), h32(5), rlpBytes(new Uint8Array(256)), num(0n), num(at), num(30n), num(20n), num(time), rlpBytes(new Uint8Array()), h32(6), rlpBytes(new Uint8Array(8))]);
  const hash = hex(keccak(raw));
  const followed_hex = le(1n, 4) + le(8453n, 8) + le(4n + 72n, 4) + le(1n, 4) + le(at, 8) + hash + hex(keccak(account)) + le(0n, 4) + "00" + le(0n, 4);
  const asked = [], x = l => l.map(b => "0x" + hex(b));
  const wallet = { chain: "0x2105", block: told(raw), proof: { accountProof: x([account]), storageProof: [{ proof: x([storage]) }] }, async request({ method, params }) {
    asked.push([method, params]);
    if (method === "eth_chainId") return this.chain;
    if (method === "eth_getBlockByHash") return params[0] === "0x" + hash ? this.block : null;
    if (method === "eth_getProof") return this.proof;
    if (method === "eth_getCode") return "0x010203";
    throw new Error(method);
  } };
  return { wallet, node: { chains: async () => ({ followed_hex }) }, raw, account, storage, hash, asked, followed_hex };
}

test("who paid is read under the block that the network follows, and nobody's word for it is taken", async () => {
  const c = chain({ paid: PAYER, time: LAST + 1n });
  assert.deepEqual(followedHeads({ followed_hex: c.followed_hex })[0], { kind: "EVM", chain: "8453", count: 1, height: 100n, hash: c.hash });
  const seen = await receipt(c.wallet, c.node, order);
  assert.deepEqual([seen.claimant, seen.block, seen.time], [PAYER, 100n, LAST + 1n]);
  assert.ok(!overdue(order, seen), "a payment that was made gives nothing back");
  assert.deepEqual(c.asked.find(a => a[0] === "eth_getProof")[1], ["0x" + DELIVERY, ["0x" + SLOT], "0x64"]);

  // The proof of a chain without the receipt does not pass under this block.
  const other = chain({ time: LAST + 1n });
  c.wallet.proof = other.wallet.proof;
  await assert.rejects(receipt(c.wallet, c.node, order));
  c.wallet.block = other.wallet.block;
  await assert.rejects(receipt(c.wallet, c.node, order), /another block/);
  c.wallet.chain = "0x1";
  await assert.rejects(receipt(c.wallet, c.node, order), /Switch the Ethereum wallet/);
});

test("the lamports come back only by a block after the last time", async () => {
  for (const [time, back] of [[LAST - 1n, false], [LAST, false], [LAST + 1n, true]]) {
    const c = chain({ time }), seen = await receipt(c.wallet, c.node, order);
    assert.equal(seen.claimant, null);
    assert.equal(overdue(order, seen), back, String(time));
    assert.deepEqual(seen.shown, { header: hex(c.raw), account: [hex(c.account)], storage: [hex(c.storage)] });
  }
  await assert.rejects(receipt(chain({ time: 1n }).wallet, { chains: async () => null }, order), /follows no block/);
  await assert.rejects(receipt(chain({ time: 1n }).wallet, chain({ time: 1n }).node, { ...order, asked: { ...order.asked, chainId: "1" } }), /Switch/);
});

test("nothing is locked for a contract with another code", async () => {
  const { wallet } = chain({ time: 1n }), good = hex(keccak(Uint8Array.of(1, 2, 3)));
  await checkDeliveryCode(wallet, 8453, DELIVERY, good);
  await assert.rejects(checkDeliveryCode(wallet, 8453, DELIVERY, "00".repeat(32)), /another code/);
  await assert.rejects(checkDeliveryCode(wallet, 1, DELIVERY, good), /Switch/);
  wallet.request = async ({ method }) => method === "eth_chainId" ? "0x2105" : "0x";
  await assert.rejects(checkDeliveryCode(wallet, 8453, DELIVERY, hex(keccak(new Uint8Array()))), /another code/);
});

test("the settling move and both requests are in the bytes that the node and the solver read", () => {
  // `reverse_order::tests::a_refund_is_in_the_bytes_that_a_page_writes` reads this one.
  assert.equal(unpaidMove({ header: "c0ffee", account: ["aa", "bbcc"], storage: [] }), "02" + "03000000c0ffee" + "02000000" + "01000000aa" + "02000000bbcc" + "00000000");
  assert.deepEqual(JSON.parse(deliverRequest(order)), { kind: "deliver", terms_hex: order.terms });
  assert.deepEqual(JSON.parse(refundRequest(order)), { kind: "refund", terms_hex: order.terms, note: { asset: 0, amount: 499995000, owner_hex: order.owner, salt_hex: order.noteSalt },
    record: { commitment_hex: order.record.commitment, leaf_index: 0, ciphertext_hex: order.record.ciphertext, body_hex: order.record.body } });
});
