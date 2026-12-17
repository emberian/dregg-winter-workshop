// Reconstruct the featured CoReceipt swap from finalized Devnet records.
// node scripts/rebuild-coreceipt.mjs CACHE_DIR (from dreggference/web)
// The cache lives outside the site and holds one getTransaction reply per
// signature. Writes public/coreceipt-proof.bin and public/coreceipt-cost.json
// and prints the COST_CAPTURE digest that src/coreceipt.ts pins. Review a
// changed digest against the captured transactions before changing the pin.
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { existsSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { setTimeout as wait } from "node:timers/promises";

const cache = process.argv[2];
if (!cache) throw new Error("usage: rebuild-coreceipt.mjs CACHE_DIR");
mkdirSync(cache, { recursive: true });
const pub = new URL("../public/", import.meta.url);
const example = JSON.parse(readFileSync(new URL("coreceipt-devnet.json", pub), "utf8"));
const verifier = "2wdZXyWXYKQuZvhKeUNtx2V1Lxg2qcN6FNQsvU9nGK14";
const stage = "FogdmSGfPamTyatZ7xG4sFLiixWLPQr2BKz83J912zRn";
const vk = "8JSYp6iRPXMTeh1oPDFxZeSNCXXhevjDLgCF1LrHm47X";
const alphabet = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
const sha256 = bytes => createHash("sha256").update(bytes).digest("hex");
const le32 = (b, at) => b.readUInt32LE(at);
const leInt = b => b.reduce((n, x, i) => n + BigInt(x) * 256n ** BigInt(i), 0n);

function decode(s) {
  let n = 0n;
  for (const c of s) {
    const d = alphabet.indexOf(c);
    assert.ok(d >= 0, "not base58");
    n = n * 58n + BigInt(d);
  }
  const zeros = s.length - s.replace(/^1+/, "").length;
  const hex = n === 0n ? "" : n.toString(16).padStart(Math.ceil(n.toString(16).length / 2) * 2, "0");
  return Buffer.concat([Buffer.alloc(zeros), Buffer.from(hex, "hex")]);
}

async function fetchTx(signature) {
  const file = join(cache, signature + ".json");
  if (!existsSync(file)) {
    const body = JSON.stringify({ jsonrpc: "2.0", id: 1, method: "getTransaction", params: [signature,
      { encoding: "json", maxSupportedTransactionVersion: 0, commitment: "finalized" }] });
    const reply = await fetch("https://api.devnet.solana.com", { method: "POST", body,
      headers: { "Content-Type": "application/json" }, signal: AbortSignal.timeout(30_000) });
    const t = (await reply.json()).result;
    if (!t) throw new Error(signature);
    writeFileSync(file, JSON.stringify(t));
    await wait(2000);
  }
  return JSON.parse(readFileSync(file, "utf8"));
}

// JSON with the separators and key order of the recorded files.
const compact = value => JSON.stringify(value);

const receipt = Buffer.from(example.transaction.meta.logMessages
  .find(line => line.startsWith("Program return: " + verifier + " ")).split(" ").at(-1), "base64");
const proof = [];
let proofLength = 0;
const rows = [];
let phase = "start";
for (const e of example.history) {
  const t = await fetchTx(e.signature);
  const m = t.transaction.message, meta = t.meta;
  assert.ok(t.transaction.signatures[0] === e.signature && meta.err === null);
  assert.ok(t.slot === e.slot && t.blockTime === e.blockTime);
  const keys = [...m.accountKeys, ...meta.loadedAddresses.writable, ...meta.loadedAddresses.readonly];
  assert.ok(keys.includes(stage));
  if (e.signature === example.transaction.transaction.signatures[0]) {
    assert.equal(phase, "verify");
    assert.deepStrictEqual(t, example.transaction);
    phase = "settle";
  } else {
    const calls = m.instructions.filter(x => keys[x.programIdIndex] === verifier);
    if (calls.length > 1)
      assert.ok(calls.every(x => { const d = decode(x.data); return d.length === 5 && d[0] === 4 && keys[x.accounts[1]] === stage; }));
    const ix = calls[0];
    const accounts = ix.accounts.map(j => keys[j]);
    assert.ok(accounts.includes(stage));
    const data = decode(ix.data);
    const op = data[0];
    if (op === 3) {
      assert.ok(phase === "start" && accounts[1] === vk && accounts[2] === stage);
      assert.ok(data.subarray(33, 65).equals(receipt.subarray(40, 72)) && data.subarray(65, 68).equals(receipt.subarray(72, 75))
        && data.subarray(68).equals(receipt.subarray(76)));
      phase = "init";
    } else if (op === 4 && data.length === 5) {
      assert.ok(phase === "init" && accounts[1] === stage);
    } else if (op === 4) {
      assert.ok((phase === "init" || phase === "upload") && accounts[1] === stage);
      assert.ok(le32(data, 1) === proofLength && data.length > 5);
      proof.push(data.subarray(5));
      proofLength += data.length - 5;
      phase = "upload";
    } else if (op === 5) {
      assert.ok(phase === "upload" && BigInt(proofLength) === leInt(receipt.subarray(76)));
      phase = "freeze";
    } else if (op === 6) {
      assert.ok((phase === "freeze" || phase === "verify") && accounts[0] === vk && accounts[1] === stage);
      phase = "verify";
    } else {
      throw new Error("unexpected verifier instruction " + op);
    }
  }
  const index = keys.indexOf(stage);
  assert.equal(meta.preBalances[index], rows.length ? rows.at(-1).stage : 0);
  rows.push({ stage: meta.postBalances[index], phase, cu: meta.computeUnitsConsumed, fee: meta.fee, end: proofLength });
}
assert.equal(phase, "settle");
const bytes = Buffer.concat(proof);
writeFileSync(new URL("coreceipt-proof.bin", pub), bytes);
const archive = { rows, sha256: sha256(bytes) };
writeFileSync(new URL("coreceipt-cost.json", pub), compact(archive));
const evidence = [example.history.map(e => e.signature), archive];
console.log("COST_CAPTURE", sha256(compact(evidence)));
for (const k of [...new Set(rows.map(r => r.phase))]) {
  const group = rows.filter(r => r.phase === k);
  console.log(k, group.length, group.reduce((s, r) => s + r.cu, 0), group.reduce((s, r) => s + r.fee, 0));
}
console.log("Proof", bytes.length, sha256(bytes));
