// From dreggference/web run node scripts/rebuild-sepolia.mjs [--check].
// Read-only historical RPC. All inputs are public. Exit amounts and recipients
// come from the calls and receipts. No per-output values or ownership inferred.
import assert from "node:assert/strict";
import { readFileSync, writeFileSync } from "node:fs";
import { keccak_256 } from "@noble/hashes/sha3.js";
import { createServer } from "vite";

const deployment = JSON.parse(readFileSync("public/ethereum-deployment.json", "utf8"));
const { chainId, profile, vault, verifier, scope, spendVkDigest } = deployment;
const deposit = "depositEthAndCommit(bytes32,bytes32,bytes24)";
const publish = "commitRoot()";
const spend = "spendDelivered(bytes,bytes,bytes)";
const run = [
  ["deposit", deposit, "0xcc26e2bc58417b5a5a82bd86ddf4f4f934d05c70ddbd7a8c5cb45ac7383f564e"],
  ["transfer", spend, "0x7abced4a62afcf5d09c57224a2012f467346c63b315cf27fd2b56dd6c6eb1636"],
  ["publish", publish, "0xe3d5d56bf0c52766c5463656319e914e4dbc47e5d2e06217360f4866f2b67a1b"],
  ["exit", spend, "0xc2fd2524c871226c31947b47277ce4a3fcaabffa31838d5fa3ba3e8466c264de"],
  ["exit", spend, "0xf1b8ddf8e15146a0bde81ff31c82ece42bfcc6c1f3a03d0a0a21162728fa10ef"],
];
const raw = value => Buffer.from(value.slice(2), "hex");
const hex = value => "0x" + Buffer.from(value).toString("hex");
const hash = (...parts) => hex(keccak_256(Buffer.concat(parts)));
const topic = name => hash(Buffer.from(name));
const word = n => "0x" + BigInt(n).toString(16).padStart(64, "0");
const quantity = n => "0x" + BigInt(n).toString(16);
const json = value => JSON.stringify(value, null, 2) + "\n";
// PublicNode alternates between clients that serialize identical fields in
// different orders. Keep the standard receipt and log fields in a stable order.
function receiptJson(receipt) {
  const fields = (row, names) => Object.fromEntries(names.map(name => [name, row[name]]));
  const record = fields(receipt, ["transactionHash", "transactionIndex", "blockHash", "blockNumber",
    "from", "to", "type", "contractAddress", "status", "gasUsed", "effectiveGasPrice",
    "cumulativeGasUsed", "logsBloom"]);
  record.logs = receipt.logs.map(log => fields(log, ["address", "topics", "data", "blockNumber",
    "blockHash", "transactionHash", "transactionIndex", "logIndex", "removed"]));
  return json(record);
}
const files = new Map();
function capture(name, contents) {
  const url = "/proofs/sepolia-" + name;
  files.set("public" + url, contents);
  return url;
}
async function rpc(method, ...params) {
  const response = await fetch(process.env.SEPOLIA_RPC || "https://ethereum-sepolia-rpc.publicnode.com", {
    method: "POST", redirect: "error", signal: AbortSignal.timeout(30_000),
    headers: {"Content-Type": "application/json"},
    body: JSON.stringify({jsonrpc: "2.0", id: 1, method, params}),
  });
  assert(response.ok, method + " HTTP " + response.status);
  const {result, error} = await response.json();
  assert(result != null, method + " " + JSON.stringify(error));
  return result;
}

// Re-hash the whole signed type-2 transaction, including calldata. These
// transactions have empty access lists and canonical unsigned integers.
function signedHash(t) {
  const uint = n => {
    const s = BigInt(n).toString(16);
    return s === "0" ? Buffer.alloc(0) : Buffer.from(s.padStart(s.length + s.length % 2, "0"), "hex");
  };
  function encode(item) {
    const list = Array.isArray(item);
    const bytes = list ? Buffer.concat(item.map(encode)) : item;
    if (!list && bytes.length === 1 && bytes[0] < 128) return bytes;
    const base = list ? 192 : 128;
    const size = bytes.length < 56 ? Buffer.alloc(0) : uint(bytes.length);
    const tag = base + (size.length ? 55 + size.length : bytes.length);
    return Buffer.concat([Buffer.from([tag]), size, bytes]);
  }
  assert.equal(t.type, "0x2");
  assert.deepEqual(t.accessList, []);
  return hash(Buffer.from([2]), encode([uint(t.chainId), uint(t.nonce), uint(t.maxPriorityFeePerGas),
    uint(t.maxFeePerGas), uint(t.gas), raw(t.to), uint(t.value), raw(t.input), [],
    uint(t.yParity ?? t.v), uint(t.r), uint(t.s)]));
}

// Both published prefixes fit in the leftmost group of four leaves.
function rootOf(commitments) {
  let children = commitments.map(raw), zero = Buffer.alloc(32);
  const node = (...group) => raw(hash(Buffer.from("DRGQN5K"), ...group));
  for (let i = 0; i < 16; i++) {
    while (children.length < 4) children.push(zero);
    children = [node(...children)];
    zero = node(zero, zero, zero, zero);
  }
  return hex(children[0]);
}

const server = await createServer({server: {middlewareMode: true, hmr: false, ws: false},
  optimizeDeps: {noDiscovery: true}});
const {encodeDeliveredSpend} = await server.ssrLoadModule("/src/evm-delivered-exit.ts");
const {evmSpendDigest} = await server.ssrLoadModule("/src/evm-discovery.ts");
const {readEvmSpendHistory} = await server.ssrLoadModule("/src/evm-spent.ts");
const {inserted} = await server.ssrLoadModule("/src/evm-snapshot.ts");
await server.close();

const vaultLogs = [], deliveries = [], leaves = [], steps = [];
assert.equal(Number(await rpc("eth_chainId")), chainId);
assert.equal(chainId, 11155111);
assert.equal(profile, "DWWP3S03");
const creation = await rpc("eth_getBlockByNumber", quantity(deployment.deploymentBlock), false);
assert.equal(creation.hash, deployment.deploymentHash);
assert(creation.transactions.includes(deployment.deploymentTx));
for (const contract of deployment.contracts) {
  const code = await rpc("eth_getCode", contract.address, creation.number);
  assert.equal(hash(raw(code)), contract.runtimeHash, contract.name);
}

for (const [i, [kind, method, tx]] of run.entries()) {
  const t = await rpc("eth_getTransactionByHash", tx);
  const receipt = await rpc("eth_getTransactionReceipt", tx);
  const header = await rpc("eth_getBlockByNumber", t.blockNumber, false);
  const block = Number(header.number), timestamp = Number(header.timestamp);
  const {blockHash, from, to, input, gas, value} = t;
  assert.equal(tx, t.hash);
  assert.equal(tx, signedHash(t));
  assert.equal(tx, receipt.transactionHash);
  assert.equal(tx, header.transactions[Number(t.transactionIndex)]);
  assert.equal(blockHash, header.hash);
  assert.equal(t.blockNumber, header.number);
  assert(block > (steps.at(-1)?.block ?? deployment.deploymentBlock));
  assert.equal(Number(t.chainId), chainId);
  assert.equal(from, deployment.deployer);
  assert.equal(to, method === spend ? verifier : vault);
  assert.equal(input.slice(0, 10), topic(method).slice(0, 10));
  assert.equal(BigInt(value), kind === "deposit" ? 200n : 0n);
  assert.equal(receipt.status, "0x1");
  for (const key of ["blockHash", "blockNumber", "transactionIndex", "from", "to"])
    assert.equal(receipt[key], t[key]);
  for (const log of receipt.logs) {
    assert(!log.removed && log.transactionHash === tx && log.blockHash === blockHash && log.blockNumber === t.blockNumber);
    if (log.address === vault) vaultLogs.push(log);
  }
  const events = (address, id) => receipt.logs.filter(log => log.address === address && log.topics[0] === id);
  function event(address, signature) {
    const logs = events(address, topic(signature));
    assert.equal(logs.length, 1, signature);
    return logs[0];
  }

  // Re-run the original inputs in the EVM against parent-block state. No
  // broadcast. Gas and fees below are taken solely from successful receipts.
  const replay = await rpc("eth_call", {from, to, gas, value, data: input}, quantity(block - 1));
  assert.match(replay, /^0x([0-9a-f]{2})*$/);
  const data = raw(input), name = (i + 1) + "-" + kind;
  const commitments = events(vault, inserted).map(l => l.topics[2]);
  leaves.push(...commitments);
  const step = {
    kind, tx, block, blockHash, timestamp, from, to, method, valueWei: String(BigInt(value)),
    gasUsed: Number(receipt.gasUsed), effectiveGasPriceWei: String(BigInt(receipt.effectiveGasPrice)),
    feeWei: String(BigInt(receipt.gasUsed) * BigInt(receipt.effectiveGasPrice)),
    receiptUrl: capture(name + "-receipt.json", receiptJson(receipt)),
    calldataUrl: capture(name + "-calldata.bin", data),
    calldataBytes: data.length, calldataKeccak256: hash(data),
    commitments, nullifiers: [], memos: [],
  };
  if (kind === "deposit" || kind === "publish") {
    if (kind === "deposit") {
      assert.equal(data.length, 100);
      assert.equal(hex(data.subarray(36, 68)), word(0));
      assert(!data.subarray(92).some(Boolean));
      const cm = hash(Buffer.from("DRGPN5K"), raw(word(0)), raw(word(value)).subarray(16), data.subarray(4, 92));
      assert.deepEqual(commitments, [cm]);
      const dep = event(vault, "ShieldedDeposit(bytes32,uint128,uint32,bytes32)");
      assert.deepEqual(dep.topics.slice(1), [word(0), word(0), cm]);
      assert.equal(dep.data, word(value));
    } else {
      assert.equal(data.length, 4);
      assert.equal(commitments.length, 0);
    }
    const root = event(vault, "RootCommitted(uint64,bytes32,uint64)");
    step.root = rootOf(leaves);
    assert.deepEqual(root.topics.slice(1), [word(leaves.length), step.root]);
    assert.equal(Number(root.data), timestamp);
  } else {
    const readWord = at => hex(data.subarray(at, at + 32));
    function extract(index, role) {
      const lengthAt = 4 + Number(readWord(4 + 32 * index));
      const bytes = Number(readWord(lengthAt)), offset = lengthAt + 32;
      assert(Number.isSafeInteger(bytes) && offset + bytes <= data.length);
      const payload = data.subarray(offset, offset + bytes);
      if (bytes) {
        const url = capture(name + "-" + role + ".bin", payload);
        const span = {offset, bytes, url, keccak256: hash(payload)};
        if (role === "memo") step.memos.push(span);
        else step[role] = span;
      }
      return payload;
    }
    const statement = extract(0, "statement"), memo = extract(1, "memo"), proof = extract(2, "proof");
    assert.equal(proof.subarray(0, 8).toString(), profile);
    assert.equal(encodeDeliveredSpend(statement, memo, proof), input);
    const field = i => hex(statement.subarray(32 * i, 32 * (i + 1)));
    assert.equal(field(0), scope);
    step.root = field(1);
    assert.equal(step.root, steps[kind === "transfer" ? 0 : 2].root);
    step.nullifiers = [field(2), field(3)];
    assert.equal(field(7), word(0));
    step.memoHash = field(10);
    const delivered = Buffer.from(statement);
    if (kind === "transfer") {
      assert.deepEqual(commitments, [field(4), field(5), field(6)]);
      assert.equal(field(8), word(0));
      assert.equal(field(9), word(0));
      assert.equal(memo.subarray(0, 8).toString(), "DRGUMEM1");
      for (const at of [8, 2134, 4260]) assert.equal(memo.subarray(at, at + 8).toString(), "DRGDISC2");
    } else {
      assert.equal(memo.length, 0);
      assert.equal(commitments.length, 0);
      step.exitWei = String(BigInt(field(8)));
      step.recipient = hex(statement.subarray(300, 320));
      assert.equal(step.recipient, from);
      // Cash-out verifies three empty notes, then logs three absent slots.
      delivered.fill(0, 128, 224);
    }
    const delivery = event(verifier, "Delivery(bytes32,bytes32,bytes)");
    step.deliveryDigest = hex(evmSpendDigest(delivered));
    assert.deepEqual(delivery.topics.slice(1), [step.deliveryDigest, step.memoHash]);
    const body = Buffer.concat([delivered, memo]);
    assert.equal(delivery.data, hex(Buffer.concat([raw(word(32)), raw(word(body.length)),
      body, Buffer.alloc((32 - body.length % 32) % 32)])));
    deliveries.push({statement: delivered, transactionHash: tx, blockNumber: BigInt(block), blockHash});
  }
  console.log(kind, block, step.calldataBytes, "calldata bytes,", step.proof?.bytes ?? 0, "proof bytes,", step.gasUsed, "gas");
  steps.push(step);
}
assert.deepEqual(steps.slice(3).map(step => step.exitWei), ["150", "50"]);
const lastBlock = quantity(steps.at(-1).block);
// Feed this run's receipts to the wallet's own leaf, nullifier and spend checks.
const history = await readEvmSpendHistory({request: async ({method, params: [filter]}) => {
  assert.equal(method, "eth_getLogs");
  assert.equal(filter.address, vault);
  return vaultLogs.filter(log => filter.topics[0].includes(log.topics[0]));
}}, {to: vault, block: lastBlock, total: 4n, count: 4n}, BigInt(deployment.deploymentBlock), deliveries, true);
assert.equal(hex(history.leaves), hex(Buffer.concat(leaves.map(raw))));
assert.equal(history.nullifiers.length, 6 * 32);
assert.equal((await rpc("eth_getBlockByNumber", lastBlock, false)).hash, steps.at(-1).blockHash);

files.set("public/proofs/sepolia.json", json({chainId, profile, vault, verifier, scope, spendVkDigest, steps}));
for (const [path, contents] of files) {
  if (process.argv.includes("--check")) assert(readFileSync(path).equals(Buffer.from(contents)), path);
  else writeFileSync(path, contents);
}
