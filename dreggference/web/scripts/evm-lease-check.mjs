// Run from web/ after building the wire example evm_lease_ticks and emitting
// Zku1SemVmVerifier. No public RPC or live lease. The Rust payer and verifier
// process actual DTIK frames. The number of accepted model groups is simulated.
import assert from "node:assert/strict";
import { execFileSync, spawn } from "node:child_process";
import { randomBytes } from "node:crypto";
import { readFileSync } from "node:fs";
import { createServer } from "node:net";
import { setTimeout as wait } from "node:timers/promises";
import { build } from "esbuild";
import { PAYEE } from "./offer-fixture.mjs";

const binary = process.argv[2] ?? "../../target/debug/examples/evm_lease_ticks";
const bundle = await build({ entryPoints: ["src/buyer/evm-lease.ts"], platform: "node", bundle: true,
  format: "esm", write: false });
const { evmLease, decodeLease, selector } = await import("data:text/javascript;base64," +
  Buffer.from(bundle.outputFiles[0].contents).toString("base64"));
const pins = JSON.parse(readFileSync("src/flows/service-pins.json"));
const code = execFileSync("python3", ["-c", `
from row_effects import compile_control, HERE
print(compile_control((HERE.parent/'evm/script/InferenceLease.sol').read_text(), 'InferenceLease').hex())
`], { cwd: "../scripts", encoding: "utf8" }).trim();
const port = await new Promise((resolve, reject) => {
  const server = createServer().once("error", reject);
  server.listen(0, "127.0.0.1", () => {
    const { port } = server.address();
    server.close(() => resolve(port));
  });
});
const node = spawn("anvil", ["--host", "127.0.0.1", "--port", String(port), "--hardfork", "osaka", "--silent"]);
async function rpc(method, ...params) {
  const response = await fetch("http://127.0.0.1:" + port, { method: "POST", redirect: "error",
    headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }) });
  const { result, error } = await response.json();
  if (error) throw Error(error.message);
  return result;
}
const word = x => BigInt(x).toString(16).padStart(64, "0");
const balance = async a => BigInt(await rpc("eth_getBalance", a, "latest"));
const gas = receipt => Number(BigInt(receipt.gasUsed));
async function send(from, to, data, value = 0n, ok = true) {
  const hash = await rpc("eth_sendTransaction", { from, to, data, gas: "0x1000000", value: "0x" + value.toString(16) });
  for (let i = 0; i < 100; ++i) {
    const receipt = await rpc("eth_getTransactionReceipt", hash);
    if (receipt) {
      assert.equal(receipt.status, ok ? "0x1" : "0x0", hash);
      return receipt;
    }
    await wait(15);
  }
  throw Error("Local Anvil receipt timed out.");
}

try {
  for (let i = 0; i < 100 && node.exitCode === null; ++i) {
    try { if (await rpc("eth_chainId") === "0x7a69") break; } catch {}
    await wait(30);
  }
  assert.equal(node.exitCode, null);
  assert.equal(await rpc("eth_chainId"), "0x7a69");
  assert.match(await rpc("web3_clientVersion"), /anvil/i);
  const [payer, worker, relay] = await rpc("eth_accounts");
  const weiPerTick = 1_000_000_000_000n;
  const kernel = await send(relay, undefined, "0x" + readFileSync("../evm/artifacts/Zku1SemVmVerifier.init.bin").toString("hex"));
  const deploy = await send(relay, undefined, "0x" + code + word(kernel.contractAddress) + word(worker) +
    PAYEE + pins.model_sha256 + word(weiPerTick));
  const escrow = deploy.contractAddress;
  console.log({ kernelGas: gas(kernel), escrowGas: gas(deploy) });
  const call = data => rpc("eth_call", { to: escrow, data }, "latest");
  const get = async lease => decodeLease(await call(lease.leaseData));

  async function fund(maxTicks, groups) {
    const now = Number(BigInt((await rpc("eth_getBlockByNumber", "latest", false)).timestamp));
    const request = { chainId: 31337n, escrow, payer, worker, workerOwner: PAYEE,
      modelSha256: pins.model_sha256, weiPerTick, maxTicks, now, expiry: now + 7200,
      admissionSecret: randomBytes(32), seed: randomBytes(32) };
    const lease = evmLease(request);
    const { openData, channel, value, scope, payRoot, prefix } = lease;
    const preview = from => rpc("eth_call", { from, to: escrow, data: openData,
      value: "0x" + value.toString(16) }, "latest");
    assert.equal(await preview(payer), channel);
    assert.notEqual(await preview(relay), channel);
    for (const changes of [{ chainId: 11155111n }, { escrow: relay }, { payer: relay }, { worker: relay },
      { workerOwner: "ab".repeat(32) }, { modelSha256: "ab".repeat(32) }, { weiPerTick: 1n },
      { admissionSecret: randomBytes(32) }, { expiry: request.expiry + 1 }]) {
      assert.notEqual(evmLease({ ...request, ...changes }).payRoot, payRoot);
    }
    await send(payer, escrow, openData, value - 1n, false);
    const receipt = await send(payer, escrow, openData, value);
    assert.equal(receipt.logs[0].topics[1], channel);
    assert.equal(receipt.logs[0].topics[2], "0x" + word(payer));
    assert.deepEqual(await get(lease), { payer, maxTicks, expiry: request.expiry, scope, payRoot,
      paidTicks: 0, closed: false, refunded: false });
    await send(payer, escrow, openData, value, false);
    await send(payer, escrow, lease.refundData, 0n, false);
    const frames = execFileSync(binary, [], { input: Buffer.concat([prefix, Buffer.of(groups)]) });
    assert.equal(frames.length, groups * 108);
    const frame = i => frames.subarray((i - 1) * 108, i * 108);
    const data = (method, v) => selector(method + "(bytes32,bytes)") + channel.slice(2) +
      word(64) + word(v.length) + v.toString("hex").padEnd(Math.ceil(v.length / 32) * 64, "0");
    const check = v => call(data("checkVoucher", v));
    for (let i = 1; i <= groups; ++i) assert.equal(await check(frame(i)), "0x" + word(i));
    const collect = v => data("collect", v);
    return { ...lease, groups, check, collect, last: frame(groups), first: frame(1), openGas: gas(receipt) };
  }

  async function settle(lease) {
    const { groups, collect, first, last, value, openGas, refundData } = lease;
    await send(payer, escrow, collect(first), 0n, false);
    for (const index of [0, 8, 40, 72, 75, 76, 107]) {
      const changed = Buffer.from(last);
      changed[index] ^= 1;
      await send(worker, escrow, collect(changed), 0n, false);
    }
    await send(worker, escrow, collect(last.subarray(1)), 0n, false);
    const before = await balance(worker);
    // Model a payer that has stopped accepting ETH after funding. Worker
    // collection still goes through and failure leaves the refund unspent.
    if (value > BigInt(groups) * weiPerTick) await rpc("anvil_setCode", payer, "0x5f5ffd");
    const close = await send(worker, escrow, collect(last));
    const paid = BigInt(groups) * weiPerTick;
    assert.equal(await balance(worker) - before + BigInt(close.gasUsed) * BigInt(close.effectiveGasPrice), paid);
    assert.equal((await get(lease)).paidTicks, groups);
    await send(worker, escrow, collect(last), 0n, false);
    if (value > paid) {
      await send(relay, escrow, refundData, 0n, false);
      assert.equal((await get(lease)).refunded, false);
      await rpc("anvil_setCode", payer, "0x");
    }
    const buyer = await balance(payer);
    const refund = await send(relay, escrow, refundData, 0n, paid !== value);
    assert.equal(await balance(payer) - buyer, value - paid);
    assert.equal((await get(lease)).refunded, paid !== value);
    await send(relay, escrow, refundData, 0n, false);
    await send(payer, escrow, lease.openData, value, false);
    console.log({ groups, openGas, collectGas: gas(close), refundGas: paid === value ? 0 : gas(refund),
      workerWei: String(paid), refundWei: String(value - paid) });
  }

  const partial = await fund(8, 3), full = await fund(4, 4);
  await send(worker, escrow, partial.collect(full.first), 0n, false);
  // A second payer can copy public calldata, but cannot acquire the
  // original lease. Even a changed DTIK header cannot transplant its chain.
  const copy = await send(relay, escrow, partial.openData, partial.value);
  const copiedChannel = copy.logs[0].topics[1];
  assert.notEqual(copiedChannel, partial.channel);
  const copied = decodeLease(await call(selector("leases(bytes32)") + copiedChannel.slice(2)));
  assert.equal(copied.payer, relay);
  assert.notEqual(copied.scope, partial.scope);
  const frame = Buffer.from(partial.first);
  frame.set(Buffer.from(copied.scope.slice(2), "hex"), 40);
  const transplant = partial.collect(frame).replace(partial.channel.slice(2), copiedChannel.slice(2));
  await send(worker, escrow, transplant, 0n, false);
  await settle(partial);
  await settle(full);
  await settle(await fund(16, 16));
  const abandoned = await fund(4, 1);
  const before = await balance(payer);
  const { expiry } = await get(abandoned);
  await rpc("evm_setNextBlockTimestamp", expiry - 1);
  await send(relay, escrow, abandoned.refundData, 0n, false);
  assert.equal(await abandoned.check(abandoned.first), "0x" + word(1));
  await rpc("evm_setNextBlockTimestamp", expiry);
  await send(worker, escrow, abandoned.collect(abandoned.first), 0n, false);
  const expired = await send(relay, escrow, abandoned.refundData);
  assert.equal(await balance(payer) - before, abandoned.value);
  assert.equal((await get(abandoned)).paidTicks, 0);
  await send(relay, escrow, abandoned.refundData, 0n, false);
  // A stranger recovers the copied deposit for its owner. The worker
  // and payer need not return, and the caller cannot choose the destination.
  const relayBefore = await balance(relay);
  await send(worker, escrow, selector("refund(bytes32)") + copiedChannel.slice(2));
  assert.equal(await balance(relay) - relayBefore, partial.value);
  assert.equal(await balance(escrow), 0n);
  console.log({ expiredRefundGas: gas(expired), refundedWei: String(abandoned.value), escrowWei: "0" });
} finally {
  node.kill();
}
