// cd web && node scripts/buyer-payment-check.mjs
// Use --browser with Playwright and Chrome for real IndexedDB + WebAuthn tests.
import assert from "node:assert/strict";
import { createRequire } from "node:module";
import { createServer } from "vite";
import { hash, simulatePayment } from "./buyer-payment-fixture.mjs";

const server = await createServer({server:{host:"127.0.0.1", port:0, strictPort:false, hmr:false}, optimizeDeps:{noDiscovery:true}});
const bytes = hex => Buffer.from(hex, "hex");
const word = n => {const b = Buffer.alloc(8); b.writeBigUInt64LE(BigInt(n)); return b;};
const hex = data => Buffer.from(data).toString("hex");
try {
  const { POOL_ID, PAYWORD_VK, pda } = await server.ssrLoadModule("/src/buyer/funding-chain.ts");
  const pins = (await server.ssrLoadModule("/src/flows/service-pins.json")).default;
  for (const count of [1, 2, 3, 4]) {
    const nullifiers = [], competitor = count === 2;
    const {prefix, grant} = await simulatePayment(server, count, {
      before: 4 ** count - 1, competitor, nullifiers, checkRecovery: count === 1, closes,
    });
    const raw = new TextDecoder().decode(grant);
    const {request:r, opening, buyer} = JSON.parse(raw);
    const seed = prefix.subarray(0, 32);
    assert.equal(raw.includes(hex(seed)), false);
    const ticks = count * 4;
    assert.equal(r.amount, String(ticks));
    assert.equal(r.max_ticks, String(ticks));
    assert.equal(r.unit_price, "1");
    assert.equal(r.expiry_slot, "1012000");
    assert.equal(r.scope, "704a8d9fd26d31b68595ca13470485450f9576e586709dfe8016873750bd6034");
    assert.equal(r.payee_owner_root, pins.worker_owner);
    assert.equal(r.pool_id, hex(POOL_ID));
    assert.equal(r.payword_vk, hex(PAYWORD_VK));
    assert.equal(bytes(buyer.ek_1024).length, 1568);
    assert.equal(bytes(buyer.dir_id).length, 32);
    const refund = hash("DRGOWN/v1", bytes(buyer.pk_prf), Buffer.alloc(32));
    assert.equal(r.payer_refund_owner_root, hex(refund));
    const worker = bytes(pins.worker_owner);
    const domain = hash("DRGPWDOM/1", word(ticks), word(1), word(r.expiry_slot), worker, refund);
    let payRoot = seed;
    for (let i = 0; i < ticks; ++i) payRoot = hash("DRGPW12\x01", domain, payRoot);
    assert.equal(r.pay_root, hex(payRoot));
    const app = hash("DRGPAYW/v1", payRoot, domain);
    const key = hash("DRGPAYW/CKEY/1", app, bytes(r.channel_secret));
    const owner = hash("DRGPWOWN/1", key, refund);
    const note = Buffer.concat([Buffer.from("DRGPN5\x01"),Buffer.alloc(32),word(ticks),owner,app,bytes(r.channel_salt)]);
    assert.equal(r.note_preimage, hex(note));
    const leaf = hash(note);
    assert.equal(r.commitment, hex(leaf));
    assert.equal(opening.commitment, r.commitment);
    assert.equal(opening.index, 4 ** count - 1 + Number(competitor));
    assert.equal(opening.siblings.length, 12);
    assert.ok(opening.siblings.every(row => row.length === 3 && row.every(s => bytes(s).length === 32)));
    const nf = hash("DRGNF5\x01", key, leaf, word(opening.index), bytes(r.scope));
    assert.equal(nullifiers.at(-1), pda(Buffer.from("poolnull"), POOL_ID, nf).address);
    if (competitor) assert.equal(new Set(nullifiers).size, 2);
    assert.deepEqual(Buffer.from(prefix), Buffer.concat([seed,bytes(r.scope),leaf,worker,refund,payRoot,
      word(ticks),word(1),word(r.expiry_slot),word(1_000_001)]));
  }
  for (const [count, options, reason] of [
    [5, {}, /Unsupported/], [1, {spent:true}, /spent/], [1,{wrongLeaf:true}, /retained root/],
    [2, {liability:7}, /does not cover/], [1,{advance:4001}, /admission/],
  ]) await assert.rejects(simulatePayment(server,count,options), reason);
  for (const [stop, status] of [["before","unsent"], ["during","unconfirmed"]]) {
    const result = await simulatePayment(server, 1, {stop});
    assert.equal(result.status, status);
    assert.equal(!!result.signature, stop === "during");
  }
  console.log("D12 buyer wire, grant, four lease sizes, concurrent append, duplicate, interrupted broadcast, signed settlement, recovery and refusal controls passed.");
  if (process.argv.includes("--browser")) await browserStorage();
} finally {
  await server.close();
}

async function browserStorage() {
  await server.listen();
  const {chromium} = createRequire(import.meta.url)("playwright");
  const browser = await chromium.launch({channel:process.env.CHROME_CHANNEL || "chrome"});
  try {
    const page = await browser.newPage();
    const cdp = await page.context().newCDPSession(page);
    await cdp.send("WebAuthn.enable");
    await cdp.send("WebAuthn.addVirtualAuthenticator", {options:{
      protocol:"ctap2",transport:"internal",hasResidentKey:true,hasUserVerification:true,isUserVerified:true,hasPrf:true,
    }});
    const origin = new URL(server.resolvedUrls.local[0].replace("127.0.0.1", "localhost")).origin;
    await page.route("**/*", route => {
      const url = new URL(route.request().url());
      if (url.origin !== origin) return route.abort();
      if (url.pathname === "/test") return route.fulfill({contentType:"text/html",body:"<!doctype html>",headers:{
        "cross-origin-opener-policy":"same-origin", "cross-origin-embedder-policy":"require-corp",
      }});
      return route.continue();
    });
    for (const create of [true,false]) {
      await page.goto(origin + "/test");
      const ok = await page.evaluate(async create => {
        const {createHardwarePasskey,unlockHardwarePasskey} = await import("/src/webauthn_prf.ts");
        const {paymentStorage} = await import("/src/buyer/payment-storage.ts");
        const {VaultWasm} = await import("/src/vault.ts");
        const {fundingFixture} = await import("/src/buyer/funding-fixture.ts");
        const {base58ToBytes} = await import("/src/encoding.ts");
        const {PROGRAM} = await import("/src/pool5-deployment.ts");
        const key = await (create ? createHardwarePasskey() : unlockHardwarePasskey());
        const store = await paymentStorage(key.prf);
        const vault = await VaultWasm.load({threads:create ? 1 : 2});
        if (vault.prover.mode !== (create ? "st" : "mt")) return false;
        const {ownerRoot} = await vault.open(key.prf);
        key.prf.fill(0);
        const word = n => new Uint8Array(32).fill(n);
        const {note} = await vault.paywordLease(fundingFixture().pool, {
          program:base58ToBytes(PROGRAM), buyer:ownerRoot, worker:word(8), ticks:12, expiry:12001,
          seed:word(1), secret:word(2), salt:new Uint8Array(24).fill(3),
        });
        await vault.clear();
        vault.dispose();
        if (create) {
          const attempts = await Promise.allSettled([store.write("one", note, true), store.write("one", note, true)]);
          return attempts.filter(r => r.status === "fulfilled").length === 1;
        }
        const saved = await store.read("one");
        if (saved?.length !== 135 || !saved.every((x, i) => x === note[i])) return false;
        const other = await paymentStorage(crypto.getRandomValues(new Uint8Array(32)));
        if ((await other.keys("")).length || (await store.keys("o")).join() !== "one") return false;
        const db = indexedDB.open("DreggFi/Bonsai/Devnet/v1");
        const swapped = await new Promise(resolve => {
          db.onsuccess = () => {
            const tx = db.result.transaction("records","readwrite");
            const req = tx.objectStore("records").openCursor();
            req.onsuccess = () => {
              const row = req.result;
              if (row.value.length !== 135 + 28) return resolve(false);
              tx.objectStore("records").put(row.value, row.key.slice(0,-3) + "two");
            };
            tx.oncomplete = () => resolve(true);
          };
        });
        if (!swapped) return false;
        try { await store.read("two"); return false; } catch (e) { return e.message.includes("authenticate"); }
      },create);
      assert.equal(ok,true);
    }
    console.log("Chrome WebAuthn PRF cold unlock, ST/MT note parity, private IndexedDB, create-only race and substitution controls passed.");
  } finally { await browser.close(); }
}

// A synthetic signed Solana transaction and execution log, no actual proof or RPC.
// Check marker-only fallback separately from exact attribution after a lost ACK.
async function closes({nf, root, slot, marker, grant, read}) {
  const { ed25519 } = await import("@noble/curves/ed25519.js");
  const { keccak_256 } = await import("@noble/hashes/sha3.js");
  const { randomBytes } = await import("node:crypto");
  const { request:r } = JSON.parse(new TextDecoder().decode(grant));
  const { base58ToBytes } = await server.ssrLoadModule("/src/encoding.ts");
  const { statement } = await server.ssrLoadModule("/src/coreceipt.ts");
  const { POOL, base58 } = await server.ssrLoadModule("/src/buyer/funding-chain.ts");
  const { VERIFIER, PROGRAM } = await server.ssrLoadModule("/src/pool5-deployment.ts");
  const payer = randomBytes(32), recipient = bytes(r.payee_owner_root);
  const keys = [base58(ed25519.getPublicKey(payer)), base58(randomBytes(32)), POOL, marker, base58(recipient),
    VERIFIER,"11111111111111111111111111111111",PROGRAM];
  const recent = randomBytes(32);
  const zero = Buffer.alloc(32);
  for (const paid of [0, 1, Number(r.max_ticks), -1]) {
    const amount = Number(r.max_ticks) - paid;
    const refund = !amount ? zero : hash("DRGPN5\x01", zero, word(amount), bytes(r.payer_refund_owner_root),
      zero, bytes(r.channel_salt));
    const expiryMode = Buffer.concat([word(r.expiry_slot), word(paid ? 0 : 1)]);
    const body = Buffer.concat([nf, paid ? randomBytes(32) : zero, refund, expiryMode]);
    const data = Buffer.concat([Buffer.of(102), bytes(root), body, zero]);
    const sig = base58(ed25519.sign(Buffer.concat([
      Buffer.of(1,0,3,8), ...keys.map(base58ToBytes), recent,
      Buffer.of(1,7,7,0,1,2,3,4,5,6,177,1), data,
    ]),payer));
    const binding = keccak_256(Buffer.concat([Buffer.from("DRGPAYW/SETTLE/v1"),bytes(r.program),bytes(r.pool_id),
      bytes(r.scope),expiryMode,recipient,zero,zero]));
    const digest = statement(Buffer.concat([bytes(root),bytes(r.scope),body,binding]));
    const receipt = Buffer.concat([Buffer.from("PQVERF02"),bytes(r.payword_vk),bytes(digest),Buffer.of(1,0,1,0,1,0,0,0)]);
    const tx = {
      slot, version:"legacy",
      transaction:{signatures:[sig],message:{
        accountKeys:keys, recentBlockhash:base58(recent),
        header:{numRequiredSignatures:1,numReadonlySignedAccounts:0,numReadonlyUnsignedAccounts:3},
        instructions:[{programIdIndex:7,accounts:[0,1,2,3,4,5,6],data:base58(data)}],
      }},
      meta:{err:null,preBalances:[0,10,0,0],postBalances:[0,0,0,1],
        innerInstructions:[{index:0,instructions:[{programIdIndex:5,accounts:[0,1],data:"8"}]}],
        logMessages:["Program return: "+VERIFIER+" "+receipt.toString("base64")]},
    };
    assert.deepEqual(await read(tx), paid < 0 ? undefined :
      {signature:sig, paidTicks:paid, refundLamports:amount});
    tx.transaction.message.recentBlockhash = base58(randomBytes(32));
    assert.equal(await read(tx), undefined);
    tx.transaction.message.recentBlockhash = base58(recent);
    receipt[40] ^= 1;
    tx.meta.logMessages[0] = "Program return: "+VERIFIER+" "+receipt.toString("base64");
    assert.equal(await read(tx), undefined);
  }
}
