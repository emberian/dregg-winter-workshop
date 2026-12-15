// Run from web/ with Playwright, Chrome, Anvil and cast installed. No live RPC.
import assert from "node:assert/strict";
import { execFileSync, spawn } from "node:child_process";
import { readFileSync } from "node:fs";
import { createRequire } from "node:module";
import { createServer as listen } from "node:net";
import { setTimeout as wait } from "node:timers/promises";
import { createServer } from "vite";

const port = await new Promise((resolve, reject) => {
  const server = listen().once("error", reject);
  server.listen(0, "127.0.0.1", () => {
    const {port} = server.address();
    server.close(() => resolve(port));
  });
});
const local = spawn("anvil", ["--host", "127.0.0.1", "--port", String(port), "--hardfork", "osaka", "--silent"]);
const rpc = async (method, ...params) => {
  const r = await fetch(`http://127.0.0.1:${port}`, {
    method: "POST", headers: {"content-type": "application/json"},
    body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }),
  });
  const {result, error} = await r.json();
  if (error) throw new Error(error.message);
  return result;
};
const sig = s => execFileSync("cast", ["sig", s], {encoding: "utf8"}).trim();
const word = n => BigInt(n).toString(16).padStart(64, "0");
const to = "0x" + "32".repeat(20);
let vite, browser;
try {
  for (let i=0; i<100; i++) {
    if (local.exitCode !== null) throw new Error("Anvil did not start");
    try { if (await rpc("eth_chainId") === "0x7a69") break; } catch {}
    await wait(40);
  }
  assert.equal(local.exitCode, null);
  assert.match(await rpc("web3_clientVersion"), /anvil/i);
  const [from] = await rpc("eth_accounts");
  const send = async (data, value="0x0", target=to) => {
    const hash = await rpc("eth_sendTransaction", { from, to:target, data, value, gas: "0x500000" });
    for (let attempt = 0; attempt < 100; attempt++) {
      const receipt = await rpc("eth_getTransactionReceipt", hash);
      if (receipt) {
        assert.equal(receipt.status, "0x1");
        return Number(BigInt(receipt.gasUsed));
      }
      await wait(20);
    }
    throw new Error("Anvil receipt timed out");
  };
  // Compare two subclaims on the same local fork, with separate receipts.
  // Neither call enters the vault. Never count these as spend receipts.
  const evmHex = path => readFileSync(new URL("../../evm/" + path, import.meta.url)).toString("hex");
  const fixed = evmHex("test/fixtures/jsp2-statement.bin");
  const pub = fixed.slice(89 * 2, 441 * 2);
  const descriptor = fixed.slice(445 * 2, 477 * 2);
  const digest = fixed.slice(477 * 2);
  const whir = evmHex("test/fixtures/jsp2-whir.bin");
  const key = "15b30335ec55cfcd58434367167d4b065dbcd5f06f03d7eba571232202abe713";
  const label = Buffer.from("jsp2/u32/v1").toString("hex").padEnd(64, "0");
  const context = (await rpc("web3_sha3", "0x" + label + descriptor + digest + key)).slice(2);
  const tail = hex => word(hex.length / 2) + hex.padEnd(Math.ceil(hex.length / 64) * 64, "0");
  const checks = [
    ["WhirKeccakVerifier", sig("verifyWhirOpening(bytes32,bytes32,bytes)") + key + context + word(96) + tail(whir)],
    ["Jsp2WhirPublic", sig("jsp2WhirPublic(bytes32,bytes)") + digest + word(64) + tail(pub + whir)],
  ];
  let openingDigest;
  for (const [name, data] of checks) {
    const target = "0x" + "53".repeat(20);
    await rpc("anvil_setCode", target, "0x" + evmHex("artifacts/" + name + ".bin"));
    const got = await rpc("eth_call", {to:target, data}, "latest");
    assert.equal(got.length, 66);
    openingDigest ??= got;
    assert.equal(got, openingDigest);
    const gas = await send(data, "0x0", target);
    console.log(JSON.stringify({osakaSubcheck:name, bytes:(data.length-2)/2, gas}));
  }
  if (!process.argv.includes("--terminal-only")) await browserChecks(send, descriptor, tail);
} finally {
  local.kill();
  await browser?.close();
  await vite?.close();
}

async function browserChecks(send, descriptor, tail) {
  const { chromium } = createRequire(import.meta.url)("playwright");
  const runtime = readFileSync(new URL("../../evm/artifacts/DreggFiVault.bin", import.meta.url));
  await rpc("anvil_setCode", to, "0x" + runtime.toString("hex"));
  await send(sig("initialize(bytes32,address,address,bytes32,bytes32,uint64)") + [123,456,789,1,2,3600].map(word).join(""));
  vite = await createServer({server:{ port: 0, host: "127.0.0.1", strictPort: false }});
  await vite.listen();
  browser = await chromium.launch({ channel: process.env.CHROME_CHANNEL || "chrome" });
  const page = await browser.newPage();
  await page.exposeFunction("snapshotRpc", async ({method, params}) => {
    assert.ok(["eth_chainId", "eth_blockNumber", "eth_getBlockByNumber", "eth_call", "eth_getLogs"].includes(method));
    return rpc(method, ...params);
  });
  await page.goto(`http://127.0.0.1:${vite.httpServer.address().port}/#lab`);
  await page.getByRole("tab", {name:/Browser Prover/}).click();
  await page.locator("#prover-bench-workload").selectOption("evm-transfer-quarter");
  const owner = await page.evaluate(async () => {
    const { VaultWasm } = await import("/src/vault.ts");
    const { bytesToHex, randomBytes } = await import("/src/encoding.ts");
    const vault = await VaultWasm.load({threads:1});
    const { ownerRoot } = await vault.open(randomBytes(32));
    window.fixture = {vault, ownerRoot};
    return bytesToHex(ownerRoot);
  });
  const deposit = async (i, publish = false) =>
    send(sig(`depositEth${publish ? "AndCommit" : ""}(bytes32,bytes32,bytes24)`) + owner + word(0)
      + i.toString(16).padStart(2, "0").repeat(24) + "00".repeat(8), "0x64");
  await deposit(1);
  const state = () => page.evaluate(async address => {
    const { readEvmSnapshot } = await import("/src/evm-snapshot.ts");
    return (await readEvmSnapshot({request:window.snapshotRpc}, window.fixture.vault, address, 0n, [0,0])).state;
  }, to);
  assert.equal(await state(), "pending");
  await send(sig("commitRoot()"));
  assert.equal(await state(), "verified");
  await deposit(2, true);
  await deposit(3); // unpublished tail must not affect either path
  const result = await page.evaluate(async address => {
    const { readEvmSnapshot } = await import("/src/evm-snapshot.ts");
    const { bytesToHex, randomBytes } = await import("/src/encoding.ts");
    const { vault, ownerRoot } = window.fixture;
    try {
      const read = request => readEvmSnapshot({request}, vault, address, 0n, [0,1]);
      const s = await read(window.snapshotRpc);
      if (s.state !== "verified" || s.count !== 2n || s.total !== 3n) throw new Error("Wrong prefix");
      for (const change of ["duplicate", "missing", "changed"]) {
        let rejected = false;
        try {
          await read(async req => {
            const out = await window.snapshotRpc(req);
            if (req.method === "eth_getLogs") {
              if (change === "duplicate") out.push(out[0]);
              if (change === "missing") out.shift();
              if (change === "changed") out[0].topics[2] = "0x" + "ff".repeat(32);
            }
            return out;
          });
        } catch { rejected = true; }
        if (!rejected) throw new Error("Accepted " + change + " logs");
      }
      const note = (amount, salt) => ({amount, ownerRoot, salt:new Uint8Array(24).fill(salt)});
      const {statement, digest, proofBytes} = await vault.proveEvm({
        poolScope: s.poolScope, root: s.root, asset: new Uint8Array(32),
        inputs: s.paths.map((path, index) => ({ index, path, note:note(100n,index+1) })),
        outputs:[note(150n,4),note(45n,5),note(5n,6)],
        recipient:new Uint8Array(20), withdrawal:0n, memoHash: randomBytes(32),
      }, "quarter");
      return {statement:bytesToHex(statement), proof:bytesToHex(proofBytes), digest:"0x"+bytesToHex(digest), bytes:proofBytes.length};
    } finally { await vault.clear(); vault.dispose(); }
  }, to);
  const data = sig("spendStatementsRoot((bytes32,bytes32,bytes32,bytes32[3],bytes32,uint128,address,bytes32))") + result.statement.slice(64);
  assert.equal(await rpc("eth_call", {to,data}, "latest"), result.digest);
  assert.ok(result.bytes <= 96200);
  // Independently reconstruct the JSP2 transcript input inside the EVM.
  // The raw statement result cannot be used as a vault receipt.
  const front = "0x" + "41".repeat(20);
  await rpc("anvil_setCode", front, "0x" + readFileSync("../evm/artifacts/Jsp2Statement.bin").toString("hex"));
  const vk = descriptor;
  const envelope = result.statement + result.proof;
  const input = sig("jsp2Statement(bytes32,bytes32,bytes)") + vk + result.digest.slice(2)
    + word(96) + tail(envelope);
  const statement = await rpc("eth_call", {to:front, data:input}, "latest");
  assert.equal(statement.length, 2 + 509 * 2);
  assert.equal(statement.slice(2 + 2 * 89), result.statement + "40000000" + vk + result.digest.slice(2));
  console.log(JSON.stringify({chrome: browser.version(), verifiedDigest: result.digest, proofBytes: result.bytes}));
  for (const [action, schedule] of [["transfer","quarter"],["transfer","small"],["transfer","fast"],["single","quarter"],["fee","quarter"],["withdraw","quarter"]]) {
    const report = await page.evaluate(async ({action,schedule,threads}) => {
      const {runProverBench} = await import("/src/prover-bench.ts");
      return runProverBench({workload:{kind:"evm",action,schedule},threads,repetitions:action==="transfer"?3:1});
    }, {action,schedule,threads:Number(process.env.DSIG_THREADS ?? 3)});
    console.log(JSON.stringify(report));
  }
}
