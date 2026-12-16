// No wallet, GPU, network, or real clock delays. The real buyer constructs
// the private lease. The provider simulates the escrow's public ABI only.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { keccak_256 } from "@noble/hashes/sha3.js";
import { createServer } from "vite";

const hex = bytes => "0x" + Buffer.from(bytes).toString("hex");
const digest = bytes => hex(keccak_256(bytes));
const word = n => BigInt(n).toString(16).padStart(64, "0");
const qty = n => "0x" + n.toString(16);
const bytecode = Buffer.of(1, 2, 3, 4);
const p12 = readFileSync("../evm/artifacts/Zku1SemVmVerifier.bin");
const server = await createServer({ server: { host: "127.0.0.1", hmr: false }, optimizeDeps: { noDiscovery: true } });
const deployment = (await server.ssrLoadModule("/src/flows/eth-service-pins.json")).default;
deployment.code_hash = digest(bytecode);
const model = (await server.ssrLoadModule("/src/flows/service-pins.json")).default;
const s = deployment.service = { ...model, network: "ethereum-sepolia", chain_id: 11155111,
  pool: "0x" + "11".repeat(20), worker: "0x" + "22".repeat(20), p12: "0x" + "33".repeat(20),
  endpoint: "wss://fi-demo.dregg.pro/eth/bonsai", unit_price: "1000000000000" };
const { buy, listOrders } = await server.ssrLoadModule("/src/buyer/session.ts");
const { waitForOffer } = await server.ssrLoadModule("/src/buyer/session-transport.ts");
const { selector } = await server.ssrLoadModule("/src/buyer/evm-lease.ts");
await server.close();

const payer = "0x" + "12".repeat(20);
const tx = "0x" + "34".repeat(32);
const blockHash = "0x" + "56".repeat(32);
const event = digest(Buffer.from("Opened(bytes32,address,uint64,uint64)"));
const values = new Map(["p12", "worker", "workerOwner", "modelSha256", "weiPerTick"].map((name, i) =>
  [selector(name + "()"), "0x" + word([s.p12, s.worker, "0x" + s.worker_owner, "0x" + s.model_sha256, s.unit_price][i])]));

const epoch = 1_800_000_000;
const minute = 60_000;
let clock;
Date.now = () => epoch * 1000 + clock;
const realTimeout = globalThis.setTimeout;
globalThis.setTimeout = (run, ms, ...args) => {
  // Channel.open() and Channel.exchange() have real race timers. Only the
  // polling delays are simulated. Successful WSS calls clear their timers.
  if (ms === 15_000 || ms === 90_000) return realTimeout(run, ms, ...args);
  clock += ms;
  queueMicrotask(run);
  return 0;
};
globalThis.location = new URL("https://fi-demo.dregg.pro");
if (!navigator.locks) Object.defineProperty(navigator, "locks", {
  value: { request: (_, options, work) => work({}) },
});
const offer = () => {
  const now = Math.floor(Date.now() / 1000);
  return Response.json({ ...s, status: "ready", available: true, observed_unix_s: now, checked_unix_s: now });
};

function opening(data) {
  const nonce = data.slice(10, 74), root = data.slice(74, 138);
  const scope = digest(Buffer.from(
    Buffer.from("DRGFI/ETH/DTIK/v1").toString("hex").padEnd(64, "0") +
      word(s.chain_id) + word(s.pool) + word(payer) + word(s.worker) + s.worker_owner +
      s.model_sha256 + nonce + word(s.unit_price), "hex"));
  const channel = digest(Buffer.from(scope.slice(2) + root, "hex"));
  return { scope, channel, root, expiry: data.slice(-64) };
}

async function exercise(mode) {
  clock = 0;
  const controller = new AbortController();
  const db = new Map(), seen = [];
  const storage = {
    read: key => db.get(key)?.slice(),
    keys: prefix => [...db.keys()].filter(k => k.startsWith(prefix)),
    write(key, data, once) {
      if (once) assert(!db.has(key));
      db.set(key, data.slice());
    },
  };
  let lease, sends = 0, receiptReads = 0, lagged = false, stalled = false, admitted = 0, opened = 0;
  const maturity = mode === "late" ? 54 * minute : 17 * minute;
  const provider = { async request({ method, params }) {
    const [arg] = params;
    switch (method) {
      case "eth_chainId": return qty(s.chain_id);
      case "eth_accounts": return [payer];
      case "eth_getCode": return hex(arg === s.pool ? bytecode : p12);
      case "eth_getBlockByNumber": {
        if (arg === "safe" && mode === "finalized") throw Error("Safe unavailable");
        const lag = clock < maturity || mode === "timeout";
        const height = arg === "safe" || arg === "finalized" ? (lag ? 99 : 100)
          : arg === "latest" ? (sends ? 200 : 99) : Number(BigInt(arg));
        return { number: qty(height), hash: blockHash,
          timestamp: qty(epoch + (arg === "latest" ? Math.floor(clock / 1000) : 0)) };
      }
      case "eth_call":
        if (arg.value) return opening(arg.data).channel;
        if (values.has(arg.data)) return values.get(arg.data);
        assert.equal(arg.data, selector("leases(bytes32)") + lease.channel.slice(2));
        if (!stalled) { stalled = true; throw Error("Slow publication"); }
        return "0x" + word(payer) + word(4) + lease.expiry + lease.scope.slice(2) + lease.root + word(0).repeat(3);
      case "eth_sendTransaction":
        sends++;
        assert.equal(sends, 1);
        assert.equal(arg.to, s.pool);
        assert.equal(arg.value, qty(BigInt(s.unit_price) * 4n));
        lease = opening(arg.data);
        assert.equal(lease.expiry, word(epoch + 7200));
        if (mode === "lost") throw Error("Lost wallet response");
        return tx;
      case "eth_getTransactionReceipt":
        assert.equal(arg, tx);
        receiptReads++;
        if (clock < minute) return null;
        if (clock >= 10 * minute && !lagged) { lagged = true; throw Error("RPC rate limited"); }
        return { transactionHash: tx, to: s.pool, from: payer, status: mode === "failed" ? "0x0" : "0x1",
          blockNumber: qty(100), blockHash, logs: [{ address: s.pool,
            topics: [event, lease.channel, "0x" + word(payer)], data: "0x" + word(4) + lease.expiry }] };
      default: throw Error("Unexpected call " + method);
    }
  } };
  globalThis.fetch = async () => {
    if (sends && mode === "changed") return Response.json({ ...await offer().json(), pool: payer });
    if (sends && mode === "busy" && clock < maturity + minute)
      return Response.json({ version: 1, status: "busy", available: false, observed_unix_s: Math.floor(Date.now() / 1000) });
    return offer();
  };
  globalThis.WebSocket = class {
    static OPEN = 1;
    readyState = 1;
    constructor(url) {
      assert(clock >= maturity);
      if (url.endsWith("/compute")) opened++;
      queueMicrotask(() => this.onopen());
    }
    send(bytes) {
      assert.equal(JSON.parse(Buffer.from(bytes.slice(0, -32)).toString()).channel, lease.channel);
      admitted++;
      queueMicrotask(() => this.onmessage({ data: Uint8Array.of(0).buffer }));
    }
    close() { this.readyState = 3; }
  };
  const runtime = {
    dispose() {},
    async buy(_, count, keys, handlers) {
      const prefix = await handlers.lease();
      assert.equal(hex(prefix.slice(64, 96)), lease.channel);
      await handlers.open();
      throw Error("Test reached compute");
    },
  };
  const error = ({ changed: /differ/, failed: /failed or mismatched/, lost: /Lost wallet/, stop: /aborted/, timeout: /timed out/ })[mode];
  await assert.rejects(buy({
    runtime, prompt: "private prompt", tokens: 1, payer: { address: payer, provider },
    maxWei: BigInt(s.unit_price) * 4n, signal: controller.signal, storage,
    onProgress(order) {
      const progress = order.leases[0]?.confirmation;
      if (progress) seen.push(progress);
      if (mode === "stop" && progress?.included) controller.abort();
    },
  }), error ?? /Test reached compute/);
  assert.equal(sends, 1);
  assert.equal(admitted, error ? 0 : 1);
  assert.equal(opened, admitted);
  const [order] = await listOrders(storage, true);
  assert.equal(order.leases.length, 1);
  assert.equal(order.leases[0].signature, mode === "lost" ? "" : tx);
  assert.equal([...db.keys()].filter(key => key.startsWith("eth.deposit.")).length, 1);
  if (!error) {
    assert(lagged && stalled && receiptReads < 200);
    if (mode === "busy") assert(seen.some(p => p.waitingForWorker && p.elapsed >= 18 * 60));
    assert(seen.some(p => !p.included) && seen.some(p => p.retrying));
    assert(seen.some(p => p.included === "100" && p.head?.height === "99" &&
      p.head.kind === (mode === "finalized" ? "finalized" : "safe")));
    assert(clock >= maturity && clock <= maturity + minute * 2);
  }
  if (mode === "timeout") assert.equal(clock, 58 * minute);
  return [mode, clock / 1000, sends, receiptReads, opened];
}
for (const mode of ["safe", "finalized", "late", "busy", "changed", "timeout", "lost", "stop", "failed"])
  console.log("mode, elapsed seconds, deposits, receipt reads, compute sockets", await exercise(mode));

clock = 0;
let calls = 0;
globalThis.fetch = async () => {
  calls++;
  if (calls === 4) throw Error("Gateway unavailable");
  if (calls === 5) return new Response(null, { status: 503 });
  if (clock < 16 * minute) return Response.json({ version: 1, status: "settlement_pending",
    available: false, observed_unix_s: Math.floor(Date.now() / 1000) });
  return offer();
};
assert.equal((await waitForOffer(true, new AbortController().signal, s)).network, s.network);
assert(clock >= 16 * minute && calls < 60);
console.log("Continuation received fresh offer after", clock / 1000, "seconds");
