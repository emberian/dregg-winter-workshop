// cd dreggference/web && node scripts/evm-discovery-check.mjs
// Real snapshot reader, synthetic RPC and wallet boundary; this checks scan
// orchestration, not encryption or the cryptographic Merkle construction.
import assert from "node:assert/strict";
import { createServer } from "vite";
const server = await createServer({ optimizeDeps: { noDiscovery: true },
  server: { middlewareMode: true, hmr: false, ws: false } });
try {
  const { discoverEvmPayments, evmMemoHash } = await server.ssrLoadModule("/src/evm-discovery.ts");
  const { EvmRootMismatch } = await server.ssrLoadModule("/src/evm-snapshot.ts");
  const { bytesToHex, concatBytes, hexToBytes, textBytes } = await server.ssrLoadModule("/src/encoding.ts");
  const hex = bytes => "0x" + bytesToHex(bytes);
  const word = n => "0x" + BigInt(n).toString(16).padStart(64, "0");
  const address = n => "0x" + n.toString(16).padStart(40, "0");
  const topic = hex(evmMemoHash(textBytes("Delivery(bytes32,bytes32,bytes)")));
  const spend = hex(evmMemoHash(textBytes("ShieldedSpend(bytes32,bytes32,bytes32,uint128,address)")));
  const memoTopic = hex(evmMemoHash(textBytes("SpendMemo(bytes32,bytes32)")));
  const inserted = "0x5ce0ba598187230f65a277f1004e92db75fd513d935ffd3e7810cbd7c656f1f7";
  const vaultAddress = address(1), router = address(2), scope = word(3), root = word(4), hash = word(5);
  const note = { slot: 0, commitment: hexToBytes(word(10)) };
  const ghost = { slot: 0, commitment: hexToBytes(word(11)) };
  function delivery(id) {
    const memo = new Uint8Array(6386);
    memo.set(textBytes("DRGUMEM1")); memo[8] = id;
    const statement = new Uint8Array(352);
    statement.set(hexToBytes(scope));
    statement.set(hexToBytes(word(id * 2 + 1)), 64);
    statement.set(hexToBytes(word(id * 2 + 2)), 96);
    statement.set((id === 2 || id === 4 ? ghost : note).commitment, 128);
    statement.set(evmMemoHash(memo), 320);
    const digest = evmMemoHash(concatBytes(textBytes("DRGPOOL5/EVM/SPEND/v1"),
      statement.subarray(0, 256), statement.subarray(272, 288), statement.subarray(300, 352)));
    const data = new Uint8Array(6816);
    data.set(hexToBytes(word(32))); data.set(hexToBytes(word(6738)), 32);
    data.set(statement, 64); data.set(memo, 416);
    return { address: router, blockNumber: "0xa", blockHash:hash, transactionHash:word(100+id),
      topics: [topic, hex(digest), hex(evmMemoHash(memo))], data: hex(data) };
  }
  function fixture(options = {}) {
    const requests = [];
    let heads = 0, headers = 0, chains = 0;
    const logs = options.logs ?? [delivery(1)];
    const history = [], leaves = [];
    for (const log of logs) {
      const event = {address:vaultAddress, blockNumber:"0xa", blockHash:hash, transactionHash:log.transactionHash};
      const raw = hexToBytes(log.data);
      const first = hex(raw.slice(128,160)), second = hex(raw.slice(160,192));
      // Delivery 2 authenticates the owner's ghost but the vault inserted another commitment.
      const output = first === word(5) ? note.commitment : raw.slice(192,224);
      if (!options.missingLeaves) {
        history.push({...event, topics:[inserted,word(leaves.length),hex(output)], data:"0x"});
        leaves.push(output);
      }
      history.push({...event, topics:[spend,first,second,word(0)], data:hex(new Uint8Array(64))},
        {...event, topics:[memoTopic,first], data:log.topics[2]});
    }
    const provider = { async request({ method, params }) {
      requests.push({ method, params });
      if (method === "eth_chainId") return ++chains > 1 && options.switchChain ? "0x2" : "0x7a69";
      // Head advances after the first read; every view must stay at block 10.
      if (method === "eth_blockNumber") return ++heads === 1 ? "0xa" : "0xb";
      if (method === "eth_getBlockByNumber") {
        assert.equal(params[0], "0xa");
        return { hash: ++headers > 1 && options.reorg ? word(6) : hash };
      }
      if (method === "eth_call") {
        assert.equal(params[0].to, vaultAddress); assert.equal(params[1], "0xa");
        return ({ "0xccd666bf": scope, "0xfdab463d": options.badRoot ? word(99) : root,
          "0x7861eda1": word(options.pending ? 0 : leaves.length), "0x0be4f422": word(leaves.length),
          ["0x4e73da7d" + (options.badRoot ? word(99) : root).slice(2)]: word(1) })[params[0].data];
      }
      if (method === "eth_getLogs") {
        assert.equal(params[0].toBlock, "0xa");
        if (params[0].address === router) return logs;
        assert.equal(params[0].address, vaultAddress);
        for (const t of [inserted, spend, memoTopic]) assert.ok(params[0].topics[0].includes(t));
        return history;
      }
      throw new Error("Unexpected RPC method: " + method);
    } };
    const wallet = {
      async discoverEvmNotes(gotScope, memo) {
        assert.equal(hex(gotScope), scope);
        if (options.walletFailure) throw new Error("Wallet unavailable");
        if (memo[8] === 0) throw new Error("Invalid EVM memo");
        if (memo[8] === 2) return [ghost];
        if (memo[8] === 3) return [];
        return [note];
      },
      async evmPaths(prefix, a, b) {
        assert.equal(hex(prefix), hex(concatBytes(...leaves))); assert.ok(a < leaves.length); assert.equal(b, 0);
        return { root: hexToBytes(root), paths: [] };
      },
    };
    return { requests, run: () => discoverEvmPayments(provider, wallet, vaultAddress, router) };
  }
  const advancing = fixture();
  const found = await advancing.run();
  assert.equal(found.length, 1); assert.equal(found[0].snapshot.block, "0xa");
  assert.equal(advancing.requests.filter(r => r.method === "eth_blockNumber").length, 1);
  // Invalid ciphertext and a mismatched plaintext cannot hide valid, independently funded copies.
  const noisy = fixture({ logs: [delivery(0), delivery(4), delivery(1), delivery(5)] });
  assert.deepEqual((await noisy.run()).map(p => p.snapshot.indices[0]), [2,3]);
  await assert.rejects(fixture({ logs:[delivery(1),delivery(1)] }).run, /Duplicate delivery/);
  await assert.rejects(fixture({ logs:[delivery(2),delivery(1)] }).run, /differs from vault leaf/);
  await assert.rejects(fixture({ pending:true, logs:[delivery(2)] }).run, /differs from vault leaf/);
  assert.equal((await fixture({ pending: true }).run()).length, 0);
  assert.equal((await fixture({ logs: [delivery(3)] }).run()).length, 0);
  // Opening a published owned note does not make it this spend's output.
  assert.equal((await fixture({ logs: [delivery(4)] }).run()).length, 0);
  await assert.rejects(fixture({ reorg: true }).run, /changed/i);
  await assert.rejects(fixture({ switchChain: true, logs: [delivery(3)] }).run, /changed/i);
  await assert.rejects(fixture({ switchChain: true }).run, /changed/i);
  await assert.rejects(fixture({ badRoot: true }).run, EvmRootMismatch);
  await assert.rejects(fixture({ missingLeaves: true }).run, /differs from vault leaf/);
  await assert.rejects(fixture({ walletFailure: true }).run, /Wallet unavailable/);
  const badDigest = delivery(1); badDigest.topics[2] = word(0);
  await assert.rejects(fixture({ logs: [badDigest] }).run, /digest mismatch/);
  const badStatement = delivery(1); badStatement.topics[1] = word(0);
  await assert.rejects(fixture({ logs: [badStatement] }).run, /statement digest mismatch/);
  const badScope = delivery(1);
  const scopeData = hexToBytes(badScope.data); scopeData[64] = 1; badScope.data = hex(scopeData);
  await assert.rejects(fixture({ logs: [badScope] }).run, /Invalid delivery statement/);
  const badPadding = delivery(1);
  const paddingData = hexToBytes(badPadding.data); paddingData[64 + 256] = 1; badPadding.data = hex(paddingData);
  await assert.rejects(fixture({ logs: [badPadding] }).run, /Invalid delivery statement/);
  const badFrame = delivery(1); badFrame.data = badFrame.data.slice(0, -2) + "01";
  await assert.rejects(fixture({ logs: [badFrame] }).run, /framing/);
  console.log("EVM delivery history passed for pending and missing leaves, distinct funded copies, malformed ciphertext, replay, reorg and digest corruption.");
} finally { await server.close(); }
