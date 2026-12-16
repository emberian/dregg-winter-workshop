// cd dreggference/web && node scripts/evm-discovery-check.mjs
// Real snapshot reader, synthetic RPC and wallet boundary; this checks scan
// orchestration, not encryption or the cryptographic Merkle construction.
import assert from "node:assert/strict";
import { createServer } from "vite";
const server = await createServer({ server: { middlewareMode: true, hmr: false } });
try {
  const { discoverEvmPayments, evmMemoHash } = await server.ssrLoadModule("/src/evm-discovery.ts");
  const { EvmRootMismatch } = await server.ssrLoadModule("/src/evm-snapshot.ts");
  const { bytesToHex, concatBytes, hexToBytes, textBytes } = await server.ssrLoadModule("/src/encoding.ts");
  const hex = bytes => "0x" + bytesToHex(bytes);
  const word = n => "0x" + BigInt(n).toString(16).padStart(64, "0");
  const address = n => "0x" + n.toString(16).padStart(40, "0");
  const topic = hex(evmMemoHash(textBytes("Delivery(bytes32,bytes32,bytes)")));
  const inserted = "0x5ce0ba598187230f65a277f1004e92db75fd513d935ffd3e7810cbd7c656f1f7";
  const vaultAddress = address(1), router = address(2), scope = word(3), root = word(4), hash = word(5);
  const note = { slot: 0, commitment: hexToBytes(word(10)) };
  const ghost = { slot: 0, commitment: hexToBytes(word(11)) };
  function delivery(id) {
    const memo = new Uint8Array(6386);
    memo.set(textBytes("DRGUMEM1")); memo[8] = id;
    const statement = new Uint8Array(352);
    statement.set(hexToBytes(scope));
    statement.set((id === 2 || id === 4 ? ghost : note).commitment, 128);
    statement.set(evmMemoHash(memo), 320);
    const digest = evmMemoHash(concatBytes(textBytes("DRGPOOL5/EVM/SPEND/v1"),
      statement.subarray(0, 256), statement.subarray(272, 288), statement.subarray(300, 352)));
    const data = new Uint8Array(6816);
    data.set(hexToBytes(word(32))); data.set(hexToBytes(word(6738)), 32);
    data.set(statement, 64); data.set(memo, 416);
    return { address: router, topics: [topic, hex(digest), hex(evmMemoHash(memo))], data: hex(data) };
  }
  function fixture(options = {}) {
    const requests = [];
    let heads = 0, headers = 0, chains = 0;
    const logs = options.logs ?? [delivery(1)];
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
          "0x7861eda1": word(options.pending ? 0 : 1), "0x0be4f422": word(1),
          ["0x4e73da7d" + (options.badRoot ? word(99) : root).slice(2)]: word(1) })[params[0].data];
      }
      if (method === "eth_getLogs") {
        assert.equal(params[0].toBlock, "0xa");
        if (params[0].address === router) return logs;
        assert.equal(params[0].address, vaultAddress); assert.deepEqual(params[0].topics, [inserted]);
        return options.missingLeaves ? [] : [{ address: vaultAddress, topics: [inserted, word(0), hex(note.commitment)], data: "0x" }];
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
      async evmPaths(leaves, a, b) {
        assert.equal(hex(leaves), hex(note.commitment)); assert.equal(a, 0); assert.equal(b, 0);
        return { root: hexToBytes(root), paths: [] };
      },
    };
    return { requests, run: () => discoverEvmPayments(provider, wallet, vaultAddress, router) };
  }
  const advancing = fixture();
  const found = await advancing.run();
  assert.equal(found.length, 1); assert.equal(found[0].snapshot.block, "0xa");
  assert.equal(advancing.requests.filter(r => r.method === "eth_blockNumber").length, 1);
  // Digest authentication does not establish plaintext/output binding.
  const noisy = fixture({ logs: [delivery(0), delivery(2), delivery(4), delivery(1), delivery(1)] });
  assert.equal((await noisy.run()).length, 1);
  assert.equal((await fixture({ pending: true }).run()).length, 0);
  assert.equal((await fixture({ logs: [delivery(3)] }).run()).length, 0);
  // Opening a published owned note does not make it this spend's output.
  assert.equal((await fixture({ logs: [delivery(4)] }).run()).length, 0);
  await assert.rejects(fixture({ reorg: true }).run, /changed/i);
  await assert.rejects(fixture({ switchChain: true, logs: [delivery(3)] }).run, /changed/i);
  await assert.rejects(fixture({ switchChain: true }).run, /changed/i);
  await assert.rejects(fixture({ badRoot: true, logs: [delivery(2)] }).run, EvmRootMismatch);
  await assert.rejects(fixture({ missingLeaves: true, logs: [delivery(2)] }).run, /Missing leaves/);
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
  console.log("EVM discovery passed: advancing head, noisy/absent candidates, deduplication, pending publication, chain/reorg, root/history corruption, wallet failure and memo framing/digest.");
} finally { await server.close(); }
