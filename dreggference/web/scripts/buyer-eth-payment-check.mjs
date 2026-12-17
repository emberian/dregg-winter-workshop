// node scripts/buyer-eth-payment-check.mjs WORKER_PORT ANVIL_PORT
// Independent of model preparation. No time travel on a shared local chain.
import assert from "node:assert/strict";
import { createServer } from "vite";
import { anvilFixture } from "./buyer-eth-fixture.mjs";
import { hash } from "./buyer-payment-fixture.mjs";
import { ethService, servedOffer } from "./offer-fixture.mjs";

const [workerPort, anvilPort] = process.argv.slice(2).map(Number);
assert(Number.isInteger(workerPort) && workerPort > 1023 && workerPort < 65536);
// The worker's signed offer gives the escrow terms and the payee (its offer.json names the site's
// registry, scripts/offer-fixture.mjs).
const served = servedOffer(await (await fetch("http://127.0.0.1:" + workerPort + "/offer",
  { redirect: "error", signal: AbortSignal.timeout(15000) })).json());
const server = await createServer({ server: { host: "127.0.0.1", hmr: false }, optimizeDeps: { noDiscovery: true } });
const service = ethService(served.describe, (await server.ssrLoadModule("/src/flows/service-pins.json")).default);
// The payee the page takes from the offer the registry confirmed.
// The operator the page takes from the offer the registry confirmed: its escrow, worker and payee.
const { pool: escrow, worker } = served.describe;
const offer = { ...service, pool: escrow, worker, worker_owner: served.describe.worker_owner };
const fixture = await anvilFixture(anvilPort, service, escrow);
Object.assign((await server.ssrLoadModule("/src/flows/eth-service-pins.json")).default, fixture.deployment);
const { connectEth, ethPayment, ethStatus } = await server.ssrLoadModule("/src/buyer/eth-payment.ts");
const { selector } = await server.ssrLoadModule("/src/buyer/evm-lease.ts");
await server.close();

const db = new Map();
let fault = "";
const storage = {
  read: key => db.get(key)?.slice(),
  write(key, data, once) {
    if (fault === "storage") throw Error("Disk full");
    if (once) assert(!db.has(key));
    db.set(key, data.slice());
  },
};
const ctrl = new AbortController();
const { signal } = ctrl;
globalThis.window = { ethereum: { async request(req) {
  const { method, params } = req;
  if (fault === "chain" && method === "eth_chainId") return "0x1";
  if (fault === "payer" && method === "eth_accounts") return [service.p12];
  if (fault === "kernel" && method === "eth_getCode" && params[0] === service.p12) return "0x00";
  if (fault === "escrow" && method === "eth_getCode" && params[0] === escrow) return "0x01";
  if (fault === "price" && method === "eth_call" && params[0].data === selector("weiPerTick()"))
    return "0x" + "0".repeat(63) + "1";
  if (fault === "preview" && method === "eth_call" && params[0].value) return "0x" + "b".repeat(64);
  if (method === "eth_getTransactionReceipt" && fault === "partial") {
    const receipt = await fixture.request(req);
    const upper = v => "0x" + v.slice(2).toUpperCase();
    for (const log of receipt?.logs ?? []) {
      log.topics = log.topics.map(upper);
      log.data = upper(log.data);
    }
    return receipt;
  }
  if (method === "eth_sendTransaction") {
    assert(db.has("eth.deposit." + fault + ".0"));
    if (fault === "lost") {
      await fixture.request(req);
      throw Error("Dropped wallet reply");
    }
  }
  return fixture.request(req);
} } };
const payer = await connectEth();
const attempt = id => ethPayment(payer, storage, () => fault !== "stale", undefined, offer)({ orderId: id, offset: 0, count: 1, signal });
const status = id => ethStatus(storage, id, 0, signal);
for (const [id, error] of Object.entries({ chain: /Select Ethereum/, payer: /payer changed/, kernel: /code/,
  escrow: /code/, price: /disagree/, preview: /identifier/, storage: /Disk full/, stale: /expired/ })) {
  fault = id;
  await assert.rejects(attempt(id), error);
}
assert.equal(fixture.sends.length, 0);
fault = "lost";
await assert.rejects(attempt(fault), /Dropped wallet/);
const lost = await status(fault);
assert(!lost.tx && lost.lease.maxTicks === 4 && !lost.refund);
fault = "partial";
const { prefix, grant, signature } = await attempt(fault);
const journal = Buffer.from(db.get("eth.deposit.partial.0")).toString();
assert(!journal.includes(JSON.parse(Buffer.from(grant).toString()).admissionSecret));
assert(!journal.includes(Buffer.from(prefix.slice(0, 32)).toString("hex")));
const live = await status(fault);
assert.equal(live.tx, signature);
assert(!live.refund);
const domain = hash("DRGPWDOM/1", prefix.subarray(192, 216), prefix.subarray(96, 160));
const tag = hash("DRGPAYW/v1", prefix.subarray(160, 192), domain);
let value = prefix.subarray(0, 32);
for (let tick = 1; tick < 4; tick++) value = hash("DRGPW12\x01", domain, value);
const voucher = Buffer.concat([Buffer.from("DTIK0001"), tag, prefix.subarray(32, 64), Buffer.of(1, 0, 0, 0), value]);
const word = n => n.toString(16).padStart(64, "0");
const data = selector("collect(bytes32,bytes)") + live.channel.slice(2) +
  word(64) + word(voucher.length) + voucher.toString("hex").padEnd(256, "0");
const claim = await fixture.rpc("eth_sendTransaction", [{ from: worker, to: escrow, data, chainId: "0x7a69" }]);
let receipt;
for (let i = 0; i < 50 && !receipt; i++) {
  receipt = await fixture.rpc("eth_getTransactionReceipt", [claim]);
  if (!receipt) await new Promise(resolve => setTimeout(resolve, 100));
}
assert.equal(receipt?.status, "0x1");
// A cancelled or replaced refund can stay absent from the chain forever.
// A new explicit user request must still be able to recover the remainder.
const dropped = "0x" + "f".repeat(64);
db.set("eth.deposit.partial.0", Buffer.from(JSON.stringify({ ...JSON.parse(journal), refundTx: dropped })));
const partial = await status(fault);
assert.equal(partial.refundTx, dropped);
assert.equal(partial.lease.paidTicks, 1);
assert.equal(partial.remainder, 3n * BigInt(service.unit_price));
const refund = await partial.refund();
const final = await status(fault);
assert.equal(final.refundTx, refund);
assert(final.lease.refunded && !final.refund);
await assert.rejects(partial.refund(), /unavailable/);
assert.equal(fixture.sends.length, 3);
console.log("Ethereum preflight refusals, dropped wallet response, partial collection and refund passed", refund);
