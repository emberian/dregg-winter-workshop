// node scripts/evm-deposit-check.mjs [vault.wasm]. Ephemeral Anvil, no external RPC.
import assert from "node:assert/strict";
import { spawn } from "node:child_process";
import { readFileSync } from "node:fs";
import { createInterface } from "node:readline";
import { setTimeout as wait } from "node:timers/promises";
import { createServer } from "vite";

const server = await createServer({ optimizeDeps: { noDiscovery: true },
  server: { middlewareMode: true, hmr: false, ws: false } });
const local = spawn("anvil", ["--host", "127.0.0.1", "--port", "0", "--hardfork", "osaka"]);
let wallet;
try {
  const endpoint = await new Promise((resolve, reject) => {
    const timer = setTimeout(() => reject(new Error("Timed out starting Anvil")), 10_000);
    timer.unref();
    local.once("error", reject);
    local.once("exit", () => reject(new Error("Anvil failed to start")));
    createInterface({input: local.stdout}).on("line", line => {
      const match = /^Listening on (127\.0\.0\.1:\d+)/.exec(line);
      if (match) {
        clearTimeout(timer);
        resolve("http://" + match[1]);
      }
    });
  });
  const rpc = async (method, ...params) => {
    const r = await fetch(endpoint, { method: "POST", headers: { "Content-Type": "application/json" },
      body: JSON.stringify({jsonrpc:"2.0", id:1, method, params}) });
    const {result, error} = await r.json();
    assert.equal(error, undefined, error?.message);
    return result;
  };
  assert.equal(await rpc("eth_chainId"), "0x7a69");
  const [from, router] = await rpc("eth_accounts");
  const transact = async (to, data, amount = 0n) => {
    const hash = await rpc("eth_sendTransaction", {from, to, data, value:"0x"+amount.toString(16), gas:"0x700000"});
    for (let attempt=0; attempt<100; attempt++) {
      const receipt = await rpc("eth_getTransactionReceipt", hash);
      if (receipt) {
        assert.equal(receipt.status, "0x1");
        return receipt;
      }
      await wait(20);
    }
    throw new Error("Anvil receipt timed out");
  };
  const { createEvmWalletScanner, discoverWalletEvmPayments, discoverUnspentEvmPayments, evmMemoHash } =
    await server.ssrLoadModule("/src/evm-discovery.ts");
  const { VaultWasm } = await server.ssrLoadModule("/src/vault.ts");
  const { bytesToHex, textBytes } = await server.ssrLoadModule("/src/encoding.ts");
  const topic = s => "0x" + bytesToHex(evmMemoHash(textBytes(s)));
  const selector = s => topic(s).slice(0,10);
  const word = n => BigInt(n).toString(16).padStart(64, "0");
  const init = readFileSync("../evm/artifacts/DreggFiVault.init.bin");
  const { contractAddress:vault, blockNumber } = await transact(undefined, "0x"+init.toString("hex"));
  await transact(vault, selector("initialize(bytes32,address,address,bytes32,bytes32,uint64)") +
    [123, router, 789, 1, 2, 3600].map(word).join(""));

  const wasm = readFileSync(process.argv[2] ?? "public/dreggfi_vault.wasm");
  const singleThreadUrl = new URL("data:application/wasm;base64," + wasm.toString("base64"));
  wallet = await VaultWasm.load({ threads: 1, singleThreadUrl });
  const open = async seed => (await wallet.open(new Uint8Array(32).fill(seed))).ownerRoot;
  const alice = await open(17);
  await wallet.clear();
  const bob = await open(23);
  const deposit = (method, owner, tag = 0, suffix = "") => transact(vault,
    selector(method+"(bytes32,bytes32,bytes24)") + bytesToHex(owner) + word(tag) +
    "ab".repeat(24) + "00".repeat(8) + suffix, (1n << 65n) + 3n);
  const first = await deposit("depositEth", alice);
  const scan = async (modify = (_, result) => result, requests = [], discover = discoverWalletEvmPayments) =>
    discover({request:async q => {
      requests.push(q);
      return modify(q, await rpc(q.method, ...q.params));
    }}, wallet, vault, router, BigInt(blockNumber));
  await wallet.clear();
  await open(17);
  assert.deepEqual(await scan(), []); // Unpublished.
  await deposit("depositEth", bob);
  await deposit("depositEth", alice, 1); // Application notes cannot be spent here.
  await deposit("depositEthAndCommit", alice, 0, "abcdef"); // Identical commitment, distinct index.
  await deposit("depositEth", alice); // Pending again.
  await wallet.clear();
  await open(17);
  const requests = [];
  const notes = await scan(undefined, requests);
  const indices = notes => notes.map(p => p.snapshot.indices[0]);
  assert.deepEqual(indices(notes), [0,3]);
  for (const {note, snapshot} of notes) {
    assert.equal(note.slot, -1);
    assert.equal(note.amount, (1n << 65n) + 3n);
    assert.deepEqual(note.ownerRoot, alice);
    assert.deepEqual(note.salt, new Uint8Array(24).fill(0xab));
    assert.deepEqual(note.commitment, snapshot.commitments[0]);
    assert.deepEqual(snapshot.indices[1], 0);
  }
  assert.equal(requests.filter(q => q.method === "eth_getTransactionByHash").length, 5);
  assert.deepEqual(await scan(undefined, [], discoverUnspentEvmPayments), []);
  // A factory or smart account transaction doesn't expose the vault call's arguments.
  const viaFactory = (q, result) => q.method === "eth_getTransactionByHash" && q.params[0] === first.transactionHash
    ? {...result, to:router, input:"0x"} : result;
  assert.deepEqual(indices(await scan(viaFactory)), [3]);
  const {note, snapshot:s} = notes[0];
  const empty = {amount:0n, ownerRoot:new Uint8Array(32), salt:new Uint8Array(24)};
  const preview = await wallet.previewEvm({asset:note.asset, poolScope:s.poolScope, root:s.root,
    inputs:[{index:0, path:s.paths[0], note}, {index:0, path:s.paths[1], note:empty, dummy:true}],
    withdrawal:note.amount, recipient:new Uint8Array(20).fill(1), outputs:[empty,empty,empty],
    memoHash:evmMemoHash(new Uint8Array())});
  // Inject only the first copy's real nullifier into a synthetic escrow event.
  const spent = (q, result) => {
    if (q.method === "eth_getLogs" && q.params[0].address === vault) {
      result.push({...result.at(-1), data:"0x"+"00".repeat(96), topics:[
        topic("CrossChainIntentEscrowed(bytes32,bytes32,bytes32,bytes32,uint128,uint64)"),
        "0x"+word(1), "0x"+bytesToHex(preview.slice(64,96)), "0x"+word(2)]});
    }
    return result;
  };
  assert.deepEqual(indices(await scan(spent)), [3]);
  await wallet.clear();
  await open(23);
  const other = [];
  assert.deepEqual(indices(await scan(undefined, other)), [1]);
  assert.deepEqual(other, requests);
  await wallet.clear();
  await open(31);
  const stranger = [];
  assert.deepEqual(await scan(undefined, stranger), []);
  assert.deepEqual(stranger, requests);
  for (const change of [
    () => null,
    tx => ({...tx, hash:"0x"+word(1)}),
    tx => ({...tx, blockHash:"0x"+word(1)}),
    tx => ({...tx, blockNumber:"0x0"}),
    tx => ({...tx, value:"0x1"}),
    tx => ({...tx, input:tx.input.slice(0,-2)}),
    tx => ({...tx, input:tx.input.slice(0,-2)+"01"}),
    tx => ({...tx, input:"0x00000000"+tx.input.slice(10)}),
    tx => ({...tx, input:tx.input.slice(0,10)+bytesToHex(bob)+tx.input.slice(74)}),
  ]) {
    await assert.rejects(scan((q, result) => q.method === "eth_getTransactionByHash" &&
      q.params[0] === first.transactionHash ? change(result) : result), /deposit/i);
  }
  await assert.rejects(scan((q, result) => {
    if (q.method === "eth_getLogs" && q.params[0].address === vault) result[1].topics[2] = "0x"+word(1);
    return result;
  }), /Deposit differs from vault leaf/);
  await assert.rejects(scan((q, result) => {
    if (q.method === "eth_getLogs" && q.params[0].address === vault) result[0].blockHash = "0x"+word(1);
    return result;
  }), /Deposit differs from vault leaf/);
  console.log("Anvil ETH recovery passed for lazy and immediate publication, cold reopen, duplicate leaves, local spent filtering, owner-independent RPC and altered history.");
  await wallet.clear();
  await open(17);
  const sessionScan = createEvmWalletScanner();
  let displayed = [], rebuilds = 0;
  const incremental = async (...args) => {
    const realPaths = wallet.evmPaths;
    wallet.evmPaths = function(...input) { rebuilds++; return realPaths.apply(this,input); };
    try { return await sessionScan(...args,undefined,displayed); }
    finally { wallet.evmPaths = realPaths; }
  };
  const published = await transact(vault, selector("commitRoot()"));
  const compare = async (expected, modify) => {
    const trace = [];
    rebuilds = 0;
    const warm = await scan(modify, trace, incremental);
    displayed = structuredClone(warm);
    assert.deepEqual(warm, await scan());
    assert.deepEqual(indices(warm), expected);
    // No returned mutable array may alias the next scan's public history.
    warm[0]?.note.ownerRoot.fill(0);
    warm[0]?.snapshot.commitments[0].fill(0);
    warm[0]?.snapshot.paths[0].fill(0);
    warm.at(-1)?.snapshot.paths[0].fill(0);
    const ranges = trace.filter(q => q.method === "eth_getLogs").map(q => q.params[0].fromBlock);
    const txs = trace.filter(q => q.method === "eth_getTransactionByHash").length;
    return { ranges, txs };
  };
  const cold = { ranges:[blockNumber,blockNumber], txs:5 };
  assert.deepEqual(await compare([0,3,4]), cold);
  assert.equal(rebuilds,2,"three distinct paths need two cold traversals");
  displayed[1].snapshot.paths[0][10] ^= 1;
  await assert.rejects(scan(undefined,[],incremental), /root mismatch/);
  displayed[1].snapshot.paths[0][10] ^= 1;
  const unchanged = await compare([0,3,4]);
  assert.equal(rebuilds,0);
  assert.deepEqual(unchanged, {ranges:[],txs:0});
  await wallet.clear();
  await open(23);
  assert.deepEqual(await compare([1]), unchanged);
  await wallet.clear();
  await open(17);
  const fork = await rpc("evm_snapshot");
  const pending = await deposit("depositEth", alice);
  const delta = {ranges:[pending.blockNumber,pending.blockNumber],txs:1};
  assert.equal(BigInt(pending.blockNumber), BigInt(published.blockNumber)+1n);
  await assert.rejects(scan((q,r) => q.method==="eth_getTransactionByHash" ? null : r, [], incremental), /deposit/i);
  assert.deepEqual(await compare([0,3,4]), delta);
  await transact(vault, selector("commitRoot()"));
  let headers = 0;
  await assert.rejects(scan((q,r) => q.method==="eth_getBlockByNumber" && ++headers===3
    ? {...r,hash:"0x"+word(5)} : r, [], incremental), /changed/);
  assert.deepEqual(await compare([0,3,4,5]), delta);
  assert.equal(rebuilds,0,"one append must use the retained frontier");
  assert.deepEqual(await compare([0,3,4,5]), unchanged);
  assert.equal(rebuilds,0);
  // Replace the last two blocks at equal height with a different sixth leaf.
  assert.equal(await rpc("evm_revert",fork),true);
  await deposit("depositEth", bob);
  await transact(vault, selector("commitRoot()"));
  assert.deepEqual(await compare([0,3,4]), {...cold,txs:6});
  assert.ok(rebuilds>0,"replacement branch must rebuild");
  const same = [0,3,4];
  assert.deepEqual(await compare(same),unchanged);
  assert.equal(rebuilds,0,"reorg recovery must install a new usable checkpoint");
  // Cross the 16-leaf subtree boundary with several incoming receipts.
  // Preserve duplicate funded positions. One wallet owns none of the suffix.
  const emptyScan = createEvmWalletScanner();
  await wallet.clear();
  await open(31);
  assert.deepEqual(await scan(undefined,[],(...args)=>emptyScan(...args,undefined,[])),[]);
  await wallet.clear();
  await open(17);
  for (let i=6; i<=17; i++) {
    const ours = i%3===0;
    if (ours) same.push(i);
    await deposit(i===17 ? "depositEthAndCommit" : "depositEth",ours ? alice : bob);
  }
  assert.equal((await compare(same)).txs,12);
  assert.equal(rebuilds,0,"a multi-block published suffix should advance all old and new paths");
  await wallet.clear();
  await open(31);
  const paths = wallet.evmPaths;
  wallet.evmPaths = () => { throw new Error("unexpected empty wallet rebuild"); };
  try { assert.deepEqual(await scan(undefined,[],(...args)=>emptyScan(...args,undefined,[])),[]); }
  finally { wallet.evmPaths = paths; }
  console.log("Twelve appends crossed the 16-leaf boundary with zero whole-tree rebuilds for Alice and a stranger.");
  console.log("No whole-tree reconstructions on unchanged or one-leaf advance. Altered retained path refused.");
  console.log("Cold / unchanged / one-deposit extension / equal-height reorg history calls: 7 / 0 / 3 / 8. All snapshots matched fresh scans.");
} finally {
  local.kill();
  await wallet?.clear();
  wallet?.dispose();
  await server.close();
}
