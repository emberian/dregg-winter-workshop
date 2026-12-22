// Synthetic Solana accounts and payer. The actual browser vault prepares
// and authenticates the deposit against an independent TurboSHAKE tree.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { randomBytes } from "node:crypto";
import { turboshake256 } from "@noble/hashes/sha3-addons.js";
import { PAYEE } from "./offer-fixture.mjs";

export const hash = (...parts) => Buffer.from(turboshake256(
  Buffer.concat(parts.map(p => Buffer.from(p))), { D: 31, dkLen: 32 }));

export async function simulatePayment(server, count, options = {}) {
  const { payment, paymentStatus } = await server.ssrLoadModule("/src/buyer/payment.ts");
  const { DepositNotSent } = await server.ssrLoadModule("/src/buyer/funding.ts");
  const { VaultWasm } = await server.ssrLoadModule("/src/vault.ts");
  const { programId, verifierId, genesisHash } = await server.ssrLoadModule("/src/pool5-deployment.ts");
  const { POOL, poolId, vaultAddress, base58, pda } = await server.ssrLoadModule("/src/buyer/funding-chain.ts");
  const { unpackFields } = await server.ssrLoadModule("/src/encoding.ts");
  const { fundingFixture } = await server.ssrLoadModule("/src/buyer/funding-fixture.ts");
  const accounts = fundingFixture();
  const { vk, account } = accounts;
  const pool = Buffer.from(accounts.pool), reserve = Buffer.from(accounts.vault);
  pool.writeUInt32LE(0, 236);
  let next = 0;
  function insert(leaf) {
    const index = next++;
    let node = leaf, empty = Buffer.alloc(32);
    for (let depth = 0; depth < 12; ++depth) {
      const pos = index >> (2 * depth) & 3;
      const start = 240 + 96 * depth;
      const children = Array.from({length: 4}, (_, i) => i < pos
        ? pool.subarray(start + i * 32, start + (i + 1) * 32) : i === pos ? node : empty);
      if (pos < 3) pool.set(node, start + pos * 32);
      node = hash("DRGPQN1", ...children);
      empty = hash("DRGPQN1", empty, empty, empty, empty);
    }
    pool.writeUInt32LE(next, 236);
    pool.set(node, 1392 + 32 * (next % 208));
  }
  for (let i = 0; i < (options.before ?? 3); ++i) insert(randomBytes(32));
  const signature = base58(randomBytes(64));
  const records = new Map();
  const storage = {
    async read(id) { return records.get(id)?.slice(); },
    async write(id, data, createOnly) {
      if (createOnly && records.has(id)) throw Error("Duplicate reservation");
      records.set(id, data.slice());
    },
  };
  let slot = 1_000_000, spent = false, deposits = 0, tx;
  const marker = Buffer.alloc(152);
  const signal = new AbortController().signal;
  // The payee is the Pool5 owner root the operator's verified offer names.
  const order = { orderId: "offline", offset: 0, count, payee: options.payee ?? PAYEE, signal };
  const wallet = {
    async deposit(note, signal, record) {
      deposits++;
      assert.ok(records.has("deposit.offline.0"));
      await record(signature);
      assert.ok(records.has("deposit.offline.0.signature"));
      if (options.stop === "before") throw new DepositNotSent();
      if (options.stop === "during") throw new DOMException("Stopped during broadcast", "AbortError");
      if (options.competitor) insert(randomBytes(32));
      insert(options.wrongLeaf ? randomBytes(32) : hash(note));
      const amount = BigInt(options.liability ?? count * 4);
      reserve.writeBigUInt64LE(amount, 72);
      reserve.writeBigUInt64LE(amount, 80);
      spent = !!options.spent;
      slot += options.advance ?? 1;
      return { slot, signature };
    },
  };
  function reply(method, params) {
    switch (method) {
      case "getGenesisHash": return genesisHash();
      case "getMinimumBalanceForRentExemption": return 100;
      case "getSignatureStatuses":
        assert.notEqual(options.stop, "before", "looked up a known unsent deposit");
        return { context: {slot}, value: [options.stop === "during" ? null : {slot, err:null, confirmationStatus:"confirmed"}] };
      case "getSignaturesForAddress": return tx ? [{slot, err:null, signature:tx.transaction.signatures[0]}] : [];
      case "getTransaction": return tx;
      case "getMultipleAccounts": {
        const [keys, config] = params;
        assert.deepEqual(keys.slice(0,4), [POOL, vaultAddress(), programId(), verifierId()]);
        assert.ok(config.minContextSlot <= slot);
        const value = [account(pool), account(reserve), {executable:true}, {executable:true},
          account(vk, verifierId(), 2_810_148)];
        if (keys.length === 6) {
          options.nullifiers?.push(keys[5]);
          value.push(spent ? account(marker) : null);
        }
        return { context:{slot}, value };
      }
      default: throw Error("Unexpected test RPC " + method);
    }
  }
  const previous = globalThis.fetch;
  const local = new URL("file:///dreggfi_vault.wasm");
  globalThis.fetch = async (url, init) => {
    if (url === local) return new Response(readFileSync(new URL("../public/dreggfi_vault.wasm", import.meta.url)),
      { headers: { "Content-Type": "application/wasm" } });
    assert.equal(url, "https://api.devnet.solana.com");
    const { method, params, id } = JSON.parse(init.body);
    return Response.json({ jsonrpc:"2.0", id, result:reply(method, params) });
  };
  let vault;
  try {
    vault = await VaultWasm.load({threads:1, singleThreadUrl:local});
    await vault.open(randomBytes(32));
    const fund = payment(vault, wallet, storage);
    if (options.stop) {
      await assert.rejects(fund(order), /Stopped/);
      await assert.rejects(fund(order), /Duplicate reservation/);
      assert.equal(deposits, 1);
      return await paymentStatus(vault, storage, order.orderId, order.offset, signal);
    }
    const result = await fund(order);
    await options.onBank?.({pool:pool.toString("base64"), reserve:reserve.toString("base64"), slot});
    if (options.checkRecovery) {
      await assert.rejects(fund(order), /Duplicate reservation/);
      assert.equal(deposits, 1);
      const status = () => paymentStatus(vault, storage, order.orderId, order.offset, signal);
      assert.equal((await status()).status, "funded");
      slot += 12_000;
      assert.equal((await status()).status, "expired");
      const nf = unpackFields(records.get("deposit.offline.0"))[10];
      const address = pda(Buffer.from("poolnull"), poolId(), nf);
      const at = 1392 + 32 * (next % 208);
      const root = pool.slice(at, at + 32).toString("hex");
      pool.fill(0, 1392); // The observed funding root has fallen out of the ring.
      spent = true;
      await assert.rejects(status(), /marker/);
      marker.write("DRGPNUL1");
      marker.set(poolId(), 8);
      marker.set(nf, 40);
      marker.writeBigUInt64LE(BigInt(slot), 136);
      marker[144] = address.bump;
      const known = await status();
      assert.equal(known.status, "spent");
      assert.equal(known.settlement, undefined);
      await options.closes?.({nf, root, slot, marker:address.address, grant:result.grant,
        read:async close => {tx = close; return (await status()).settlement;}});
    }
    return result;
  } finally {
    globalThis.fetch = previous;
    await vault?.clear();
    vault?.dispose();
  }
}
