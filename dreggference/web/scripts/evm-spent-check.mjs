// Run with node scripts/evm-spent-check.mjs. Real scan and synthetic custody/RPC.
import assert from "node:assert/strict";
import { createServer } from "vite";
const server = await createServer({ optimizeDeps: { noDiscovery: true },
  server: { middlewareMode: true, hmr: false, ws: false } });
try {
  const { createEvmWalletScanner, discoverEvmPayments, discoverUnspentEvmPayments, discoverWalletEvmPayments, evmMemoHash } =
    await server.ssrLoadModule("/src/evm-discovery.ts");
  const { bytesToHex, concatBytes, hexToBytes, textBytes } = await server.ssrLoadModule("/src/encoding.ts");
  const hex = bytes => "0x" + bytesToHex(bytes);
  const word = n => "0x" + n.toString(16).padStart(64, "0");
  const topic = s => hex(evmMemoHash(textBytes(s)));
  const vault = "0x" + "01".repeat(20), router = "0x" + "02".repeat(20);
  const scope = word(3), root = word(4), cm = word(17);
  const inserted = topic("NoteInserted(uint32,bytes32)");
  const spend = topic("ShieldedSpend(bytes32,bytes32,bytes32,uint128,address)");
  const memo = topic("SpendMemo(bytes32,bytes32)");
  const flash = topic("FlashCoReceiptSettled(bytes32,bytes32,address,uint128,uint128,bytes32,bytes32)");
  const escrow = topic("CrossChainIntentEscrowed(bytes32,bytes32,bytes32,bytes32,uint128,uint64)");
  const deposit = topic("ShieldedDeposit(bytes32,uint128,uint32,bytes32)");

  function fixture(options = {}) {
    const requests = [], deliveries = [], logs = [], checks = [];
    const event = (tx, topics, data) => logs.push({ address: vault, blockNumber: "0x7d1", blockHash: word(6),
      transactionHash: word(tx), topics, data });
    let next = 0, chains = 0, headers = 0;
    const leaf = tx => event(tx, [inserted, word(next++), cm], "0x");
    function payment(tx, a, b, outputs) {
      const ciphertext = new Uint8Array(6386);
      ciphertext[8] = tx;
      const digest = hex(evmMemoHash(ciphertext));
      const statement = concatBytes(...[scope, root, word(a), word(b), ...outputs, word(0), word(0), word(0), digest]
        .map(w => hexToBytes(w)));
      const hash = evmMemoHash(concatBytes(textBytes("DRGPOOL5/EVM/SPEND/v1"),
        statement.subarray(0, 256), statement.subarray(272, 288), statement.subarray(300, 352)));
      const data = concatBytes(hexToBytes(word(32)), hexToBytes(word(6738)), statement, ciphertext, new Uint8Array(14));
      deliveries.push({ address: router, transactionHash: word(tx), blockNumber: "0x7d1", blockHash:word(6),
        topics: [topic("Delivery(bytes32,bytes32,bytes)"), hex(hash), digest], data: hex(data) });
      for (const output of outputs) if (output !== word(0)) leaf(tx);
      event(tx, [spend, word(a), word(b), word(0)], hex(new Uint8Array(64)));
      event(tx, [memo, word(a)], digest);
    }
    leaf(9); // A deposit with the same commitment is outside the payment.
    if (options.direct) event(9, [deposit, word(0), word(0), cm], word(200));
    payment(10, 20, 21, [cm, word(0), cm]);
    payment(11, 101, 102, [cm, cm, cm]); // Spends both copies, creates three more.
    payment(12, 22, 23, [word(0), word(0), word(0)]); // Unreadable but funded.
    event(13, [flash, word(55), word(103), word(77)], hex(new Uint8Array(128)));
    event(14, [escrow, word(88), word(104), word(99)], hex(new Uint8Array(96)));
    options.edit?.(logs, deliveries);
    const provider = { async request({ method, params }) {
      requests.push({ method, params });
      const head = options.advance ? "0x7d2" : "0x7d1";
      if (method === "eth_blockNumber") return head;
      if (method === "eth_chainId") return ++chains > 1 && options.switchChain ? "0x2" : "0x1";
      if (method === "eth_getBlockByNumber") {
        if (options.advance && params[0] === head) return { hash: word(7) };
        assert.equal(params[0], "0x7d1");
        return { hash: word(++headers > 1 && options.reorg ? 5 : 6) };
      }
      if (method === "eth_call") {
        assert.equal(params[0].to, vault);
        assert.equal(params[1], head);
        const views = { "0xccd666bf": scope, "0xfdab463d": root, "0x7861eda1": word(options.count ?? next),
          "0x0be4f422": word(next), ["0x4e73da7d" + root.slice(2)]: word(1) };
        assert.ok(Object.hasOwn(views, params[0].data));
        return views[params[0].data];
      }
      if (method === "eth_getTransactionByHash") {
        assert.deepEqual(params, [word(9)]);
        return { to: vault, hash: word(9), blockHash: word(6), blockNumber: "0x7d1", value:"0xc8",
          input: topic("depositEth(bytes32,bytes32,bytes24)").slice(0,10) + word(1).slice(2) + "00".repeat(64) };
      }
      assert.equal(method, "eth_getLogs");
      const filter = params[0];
      if (filter.address === router) {
        assert.deepEqual(filter.topics, [topic("Delivery(bytes32,bytes32,bytes)")]);
      } else {
        assert.equal(filter.address, vault);
        assert.deepEqual(filter.topics, [[inserted, spend, memo, flash, escrow, ...(options.direct ? [deposit] : [])]]);
      }
      if (filter.fromBlock === "0x1") {
        assert.equal(filter.toBlock, "0x7d0");
        return [];
      }
      assert.ok(filter.fromBlock === "0x7d1" || filter.fromBlock === head);
      assert.equal(filter.toBlock, head);
      return (filter.address === router ? deliveries : logs).filter(l => BigInt(l.blockNumber) >= BigInt(filter.fromBlock));
    } };
    const wallet = {
      async descriptor() { return {ownerRoot:hexToBytes(word(options.stranger ? 2 : 1))}; },
      async evmCommitment() { return hexToBytes(cm); },
      async discoverEvmNotes(_, bytes) {
        assert.equal(bytes.length,6386);
        if (bytes[8] === 12) throw new Error("Invalid EVM memo");
        return options.stranger ? [] : [0, 1, 2].map(slot => ({ slot, commitment: hexToBytes(cm) }));
      },
      async evmNoteSpent(pool, commitment, index, nfs) {
        assert.equal(hex(pool), scope);
        assert.equal(hex(commitment), cm);
        assert.equal(hex(nfs), hex(concatBytes(...[20, 21, 101, 102, 22, 23, 103, 104, ...(options.cash ? [105,106] : [])].map(n => hexToBytes(word(n))))));
        checks.push(index);
        if (options.walletFailure) throw new Error("Custody stopped");
        return hex(nfs).slice(2).match(/.{64}/g).includes(word(100 + index).slice(2));
      },
      async evmPaths(prefix) {
        assert.equal(prefix.length, 32 * (options.count ?? next));
        return { root: hexToBytes(options.badRoot ? word(0) : root), paths: [] };
      },
    };
    const discover = options.history ? discoverEvmPayments :
      options.direct ? discoverWalletEvmPayments : discoverUnspentEvmPayments;
    return { requests, checks, run: (read = discover, liability) => read(provider, wallet, vault, router, 1n, liability) };
  }
  const { encodeDeliveredSpend } = await server.ssrLoadModule("/src/evm-delivered-exit.ts");
  const empty = evmMemoHash(concatBytes(textBytes("DRGPN5K"), new Uint8Array(136)));
  const withdrawal = concatBytes(hexToBytes(scope),hexToBytes(root),hexToBytes(word(105)),hexToBytes(word(106)),
    empty, empty, empty, hexToBytes(word(0)), hexToBytes(word(150)), hexToBytes(word(9)), evmMemoHash(new Uint8Array()));
  const proof = textBytes("DWWP3S03");
  assert.ok(encodeDeliveredSpend(withdrawal, new Uint8Array(), proof));
  for (const offset of [128,160,192,224,256,287,288,319,320]) {
    const changed=withdrawal.slice();
    changed[offset] ^= offset===287 ? 150 : offset===319 ? 9 : 1;
    assert.throws(()=>encodeDeliveredSpend(changed,new Uint8Array(),proof));
  }
  const cashHistory = (logs, deliveries) => {
    const statement = withdrawal.slice();
    statement.fill(0,128,224);
    const digest = evmMemoHash(concatBytes(textBytes("DRGPOOL5/EVM/SPEND/v1"),
      statement.subarray(0,256),statement.subarray(272,288),statement.subarray(300)));
    const event = {transactionHash:word(15),blockNumber:"0x7d1",blockHash:word(6)};
    deliveries.push({...event,address:router,topics:[topic("Delivery(bytes32,bytes32,bytes)"),hex(digest),hex(statement.slice(320))],
      data:hex(concatBytes(hexToBytes(word(32)),hexToBytes(word(352)),statement))});
    logs.push({...event,address:vault,topics:[spend,word(105),word(106),word(0)],data:hex(statement.slice(256,320))},
      {...event,address:vault,topics:[memo,word(105)],data:hex(statement.slice(320))});
  };
  assert.deepEqual(await fixture({cash:true, edit:cashHistory}).run(), []);
  // The next block changes only the burn set. A root-only cursor would still
  // show the fifth delivery. A failed extension must leave the old data intact.
  const incremental = createEvmWalletScanner();
  const start = fixture({direct:true});
  assert.deepEqual((await start.run(incremental,200n)).map(p => p.snapshot.indices[0]), [0,5]);
  const next = (edit, stranger=false) => fixture({direct:true, cash:true, advance:true, stranger, edit(logs, deliveries) {
    cashHistory(logs,deliveries);
    for (const l of [logs.at(-2),logs.at(-1),deliveries.at(-1)]) {
      l.blockNumber = "0x7d2";
      l.blockHash = word(7);
    }
    edit?.(logs);
  }});
  await assert.rejects(next(logs => logs.pop()).run(incremental), /Incomplete/);
  await assert.rejects(next(logs => logs.push({...logs.at(-1), topics:[escrow,word(1),word(103),word(2)],
    data:hex(new Uint8Array(96))})).run(incremental), /repeated/);
  // A missing complete exit passes all tree and pair checks. The ETH-only
  // deployment also reconciles the remaining liability at the pinned block.
  const omitted = fixture({direct:true, advance:true});
  await assert.rejects(omitted.run(incremental,50n), /liability/);
  const exit = next();
  const after = await exit.run(incremental,50n);
  assert.deepEqual(after, await next().run());
  assert.deepEqual(after.map(p => p.snapshot.indices[0]), [0]);
  assert.deepEqual(exit.requests.filter(q => q.method==="eth_getLogs").map(q=>q.params[0].fromBlock), ["0x7d2","0x7d2"]);
  assert.ok(!exit.requests.some(q => q.method==="eth_getTransactionByHash"));
  const emptyScanner = createEvmWalletScanner();
  const initialEmpty = fixture({direct:true,stranger:true});
  assert.deepEqual(await initialEmpty.run(emptyScanner,200n), []);
  assert.deepEqual(initialEmpty.requests,start.requests);
  const afterEmpty = next(undefined,true);
  assert.deepEqual(await afterEmpty.run(emptyScanner,50n), []);
  assert.deepEqual(afterEmpty.requests,exit.requests);
  await assert.rejects(fixture({cash:true,edit(logs, deliveries) {
    cashHistory(logs,deliveries);
    logs.at(-2).data=hex(new Uint8Array(64));
  }}).run,/Spend differs/);
  const owner = fixture(), stranger = fixture({ stranger: true });
  const found = await owner.run();
  assert.deepEqual(owner.checks, [1, 2, 3, 4, 5]);
  assert.deepEqual(found.map(({ snapshot }) => snapshot.indices[0]), [5]);
  assert.deepEqual(await stranger.run(), []);
  assert.deepEqual(stranger.requests, owner.requests);
  const history = fixture({history:true});
  assert.deepEqual((await history.run()).map(p => p.snapshot.indices[0]), [1,2,3,4,5]);
  assert.deepEqual(history.checks, []); // Already consumed deliveries are still history.
  assert.deepEqual(history.requests, owner.requests);
  const mixed = fixture({direct:true}), other = fixture({direct:true, stranger:true});
  assert.deepEqual((await mixed.run()).map(({note,snapshot}) => [note.slot, snapshot.indices[0]]), [[-1,0],[2,5]]);
  assert.deepEqual(mixed.checks, [0,1,2,3,4,5]);
  assert.deepEqual(await other.run(), []);
  assert.deepEqual(other.requests, mixed.requests);
  assert.deepEqual(await fixture({ count: 5 }).run(), []); // Last output awaiting publication.
  assert.deepEqual(await fixture({ count: 0 }).run(), []);
  await assert.rejects(fixture({ walletFailure: true }).run, /Custody stopped/);
  await assert.rejects(fixture({ stranger: true, badRoot: true }).run, /Rebuilt root/);
  await assert.rejects(fixture({ reorg: true }).run, /changed/);
  await assert.rejects(fixture({ switchChain: true }).run, /changed/);
  for (const edit of [
    logs => logs.splice(0, 1),
    logs => logs.splice(3, 1),
    logs => logs.splice(4, 1),
    logs => { logs[1].transactionHash = word(9); },
    logs => { logs[1].blockHash = word(7); },
    logs => { logs[4].blockHash = word(7); },
    (_, deliveries) => { deliveries[0].blockHash = word(7); },
    logs => { logs[1].topics[2] = word(33); },
    logs => { logs[3].topics[2] = word(33); },
    logs => { logs[4].data = word(44); },
    logs => { logs.at(-1).removed = true; },
    logs => { logs.at(-1).topics[2] = word(103); },
    logs => { logs.at(-1).blockNumber = "0x7d2"; },
    logs => { logs.at(-2).data = "0x"; },
    (_, deliveries) => deliveries.pop(),
    (_, deliveries) => deliveries.push(deliveries[0]),
  ]) await assert.rejects(fixture({ edit }).run, /vault|spend|delivery/i);
  console.log("EVM spent scan passed for both spend inputs, flash, escrow, duplicate leaves, pending outputs, pinned history, corruption and identical owner/stranger RPC requests.");
} finally { await server.close(); }
