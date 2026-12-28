// SPDX-License-Identifier: AGPL-3.0-or-later
// A fresh, fixed-supply SPL mint for one localnet. Only the fixture's
// issuance is signed here. The two wallets sign the rest in Chromium.
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { ed25519 } from "@noble/curves/ed25519.js";
import { address32, base58 } from "../wallet-ext/src/wire.ts";
import { solanaKey } from "./demo-checks.mjs";

const TOKEN = "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA";
const ATA = "ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL";
const key = s => Buffer.from(address32(s), "hex");
const u64 = n => { const b = Buffer.alloc(8); b.writeBigUInt64LE(n); return b; };
const ix = (program, accounts, data) => {
  assert.ok(data.length < 128);
  return Buffer.from([program, accounts.length, ...accounts, data.length, ...data]);
};
const b58 = b => base58(b.toString("hex"));

function associated(owner, mint) {
  for (let bump = 255; bump >= 0; bump--) {
    const candidate = createHash("sha256").update(owner).update(key(TOKEN)).update(mint)
      .update(Buffer.from([bump])).update(key(ATA)).update("ProgramDerivedAddress").digest();
    try { ed25519.Point.fromBytes(candidate, true); } catch { return candidate; }
  }
  throw new Error("No associated token address.");
}

// Solana spells the bytes of a compiled instruction in base58.
function data58(data) {
  const digits = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
  let n = 0n;
  for (const c of data) {
    const d = digits.indexOf(c);
    assert.ok(d >= 0);
    n = 58n * n + BigInt(d);
  }
  const h = n.toString(16);
  return Buffer.concat([Buffer.alloc(data.match(/^1*/)[0].length), Buffer.from(n === 0n ? "" : h.padStart(h.length + h.length % 2, "0"), "hex")]);
}

export async function issue(net, mint, address, supply) {
  const rpc = async (method, ...params) => {
    const response = await fetch(net.rpc, { method: "POST", headers: { "content-type": "application/json" },
      body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }) });
    const { result, error } = await response.json();
    assert.ok(!error, method + " " + JSON.stringify(error));
    return result;
  };
  const landed = async signature => {
    for (let i = 0; i < 120; i++) {
      const [s] = (await rpc("getSignatureStatuses", [signature])).value;
      if (s) {
        assert.equal(s.err, null);
        if (s.confirmationStatus === "finalized") return;
      }
      await new Promise(resolve => setTimeout(resolve, 250));
    }
    assert.fail("Unconfirmed SPL setup transaction " + signature);
  };
  const payer = solanaKey(), owner = key(address), ata = associated(owner, mint.publicKey);
  const mintRent = await rpc("getMinimumBalanceForRentExemption", 82);
  await landed(await rpc("requestAirdrop", payer.address, 100_000_000));
  const hash = (await rpc("getLatestBlockhash")).value.blockhash;
  const keys = [payer.publicKey, mint.publicKey, ata, owner, Buffer.alloc(32), key(TOKEN), key(ATA)];
  const instructions = [
    ix(4, [0, 1], [0, 0, 0, 0, ...u64(BigInt(mintRent)), ...u64(82n), ...keys[5]]), // System CreateAccount
    ix(5, [1], [20, 6, ...keys[0], 0]), // InitializeMint2
    ix(6, [0, 2, 3, 1, 4, 5], [1]), // CreateIdempotent
    ix(5, [1, 2, 0], [7, ...u64(supply)]), // MintTo
    ix(5, [1, 0], [6, 0, 0]), // revoke mint authority
  ];
  const message = Buffer.concat([Buffer.from([2, 0, 4, keys.length]), ...keys, key(hash), Buffer.from([instructions.length]), ...instructions]);
  const tx = Buffer.concat([Buffer.of(2), payer.sign(message), mint.sign(message), message]);
  const issuance = await rpc("sendTransaction", tx.toString("base64"), { encoding: "base64" });
  await landed(issuance);
  const balance = async (at = b58(ata)) => {
    const a = (await rpc("getAccountInfo", at, { encoding: "base64", commitment: "finalized" })).value;
    assert.equal(a?.owner, TOKEN);
    const data = Buffer.from(a.data[0], "base64");
    assert.equal(data.length, 165);
    assert.deepEqual(data.subarray(0, 32), mint.publicKey);
    if (at === b58(ata)) assert.deepEqual(data.subarray(32, 64), owner);
    return data.readBigUInt64LE(64);
  };
  assert.equal(await balance(), supply);
  const operations = async at => {
    const out = [];
    for (const { signature, err } of await rpc("getSignaturesForAddress", at, { commitment: "finalized", limit: 12 })) {
      if (err) continue;
      const { transaction, meta } = await rpc("getTransaction", signature, { encoding: "json", commitment: "finalized", maxSupportedTransactionVersion: 1 });
      assert.equal(meta.err, null);
      const { accountKeys, instructions } = transaction.message;
      for (const i of instructions) if (accountKeys[i.programIdIndex] === base58(net.bridge)) {
        out.push({ signature, keys: i.accounts.map(k => accountKeys[k]), data: data58(i.data) });
      }
    }
    return out;
  };
  // The new mint has one fixed supply. Only the tested deposit and claim ever touch this ATA.
  const vault = net.vault && base58(net.vault);
  let reserve;
  return { balance, ata: b58(ata), issuance, async deposited(amount) {
    const deposit = (await operations(b58(ata))).find(i => i.data[0] === 2 && i.keys[1] === vault &&
      i.keys[4] === b58(ata) && i.keys[5] === mint.address);
    assert.ok(deposit, "OP_ENQUEUE took tokens from the sender’s account");
    assert.deepEqual(deposit.data.subarray(1, 33), mint.publicKey);
    assert.equal(deposit.data.readBigUInt64LE(33), amount);
    reserve = deposit.keys[6];
    assert.equal(await balance(reserve), amount);
    return { reserve, deposit: deposit.signature };
  }, async receipt(amount) {
    const claim = (await operations(b58(ata))).find(i => i.data[0] === 4 && i.keys[0] === vault && i.keys[2] === b58(ata));
    assert.ok(claim, "OP_CLAIM_EXIT paid this ATA");
    const { data, keys } = claim;
    assert.equal(keys[4], reserve);
    assert.equal(keys[5], mint.address);
    assert.equal(await balance(reserve) + await balance(), supply);
    assert.deepEqual(data.subarray(17, 49), mint.publicKey);
    assert.equal(data.readBigUInt64LE(49), amount);
    assert.equal(data.readBigUInt64LE(57), 6n);
    assert.deepEqual(data.subarray(65, 97), owner);
    const settle = (await operations(keys[1])).find(i => i.data[0] === 3 && i.keys[1] === vault && i.keys[3] === keys[1]);
    assert.ok(settle, "OP_SETTLE opened the outbox that paid this SPL exit");
    assert.equal(data.length, 481);
    assert.equal(data.subarray(97, 129).some(x => x !== 0), false, "token payout has no call");
    const index = data.readBigUInt64LE(9);
    assert.ok(index < 2048n);
    return { proofIndex: String(data.readBigUInt64LE(1)), index: Number(index), pathHex: data.subarray(129).toString("hex"),
      outbox: keys[1], settle: settle.signature, claim: claim.signature };
  } };
}
