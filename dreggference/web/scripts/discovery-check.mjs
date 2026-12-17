// cd dreggference/web && node scripts/discovery-check.mjs
// Local Vite + the shipped Wasm vault. Foundry's cast computes the relay memo hash.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { turboshake256 } from "@noble/hashes/sha3-addons.js";
import { createServer } from "vite";

const server = await createServer({ optimizeDeps:{noDiscovery:true}, server: { middlewareMode:true, hmr:false, ws:false } });
try {
  const { recoveredSends } = await server.ssrLoadModule("/src/recovered-sends.ts");
  const { describeSend } = await server.ssrLoadModule("/src/settlement.ts");
  const { VaultWasm, WALLET_PROOF_TIER, makeStandardNote, spendProofToJson } = await server.ssrLoadModule("/src/vault.ts");
  const { checkSwapMemos, pool5JoinSplitMemoHash } = await server.ssrLoadModule("/src/pool5-discovery.ts");
  const { bytesToHex, concatBytes, packFields, textBytes, u32le } = await server.ssrLoadModule("/src/encoding.ts");
  const { readSync, readSyncPages, scanSyncPages, scanTree, sealTransfer } = await server.ssrLoadModule("/src/sync.ts");
  globalThis.document = { baseURI: "https://test.invalid/" };
  globalThis.fetch = async url => new Response(readFileSync(`public${url.pathname}`), { headers: { "Content-Type": "application/wasm" } });
  const vault = await VaultWasm.load({ threads: 1 });
  const word = n => new Uint8Array(32).fill(n);
  const owner = await vault.open(word(42));
  const scope = word(2);
  const notes = Array.from({ length: 4 }, (_, i) => {
    const note = makeStandardNote(word(1), BigInt(10 + i), owner.ownerRoot);
    note.fill(i + 1, 111); // deterministic 24-byte salt for this public fixture
    return note;
  });
  const seal = i => sealTransfer(vault, scope, [owner, owner], notes.slice(i, i + 2));

  // Seal both sends before either append, then append the second one first.
  const a = await seal(0);
  const b = await seal(2);
  for (const transfer of [a, b]) {
    assert.deepEqual(Object.keys(transfer.relayFields), ["drgdisc3_memos"]);
    assert.deepEqual(transfer.memos.map(m => m.length), [2136, 2136]);
  }
  const cm = [];
  for (const i of [2, 3, 0, 1]) cm.push(bytesToHex(await vault.noteCommitment(notes[i])));
  // Independent native quad_node_hash vectors. Upper siblings are empty nodes.
  const empty = "3f410f43bb33b782b0012147de486ff7947ccc2ee3e45ac1524f9f9b779f7415";
  const root = "5201058f5a06d1769ee0f61802e31d25a6a7abb513d12f73af18da8b455b10f2";
  const paths = cm.map((_, position) => [
    { position, siblings: cm.filter((_, i) => i !== position) },
    { position: 0, siblings: [empty, empty, empty] },
  ]);
  function memoHash(memos) {
    const body = concatBytes(textBytes("DRGJS5/MEMO/v1"), u32le(2), packFields(memos));
    return execFileSync("cast", ["keccak", "0x" + bytesToHex(body)], { encoding: "utf8" }).trim().slice(2);
  }
  function pair(send, index) {
    return {
      first_leaf_index: String(index), cm_out0: cm[index], cm_out1: cm[index + 1],
      memo_hash: memoHash(send.memos),
      memos: send.relayFields.drgdisc3_memos,
    };
  }

  // Opcode 98 appends [order, change, zero fee] before settlement adds
  // proceeds. Only the middle two leaves form the self-encrypted pair.
  const node = (...children) => turboshake256(concatBytes(textBytes("DRGPQN1"), ...children), { D: 31, dkLen: 32 });
  const pad = node(word(0), word(0), word(0), word(0));
  const fee = makeStandardNote(word(1), 0n, owner.ownerRoot);
  const swap = (amount, change, feeNote = fee) => vault.sealSwapChange(scope, word(1), amount, change, feeNote);
  const tagged = notes[0].slice();
  tagged[79] = 1;
  for (const change of [notes[1], tagged, makeStandardNote(word(1), 10n, word(99)),
      makeStandardNote(word(2), 10n, owner.ownerRoot)]) {
    await assert.rejects(swap(10n, change), /funding outputs/);
  }
  await assert.rejects(swap(10n, notes[0], notes[1]), /funding outputs/);
  assert.deepEqual(pool5JoinSplitMemoHash([]), word(0));
  for (const amount of [10n, 0n]) {
    const change = makeStandardNote(word(1), amount, owner.ownerRoot);
    const { memos, memoHash: digest, commitments } = await swap(amount, change);
    assert.equal(bytesToHex(digest), memoHash(memos));
    assert.notDeepEqual(digest, (await swap(amount, change)).memoHash);
    assert.throws(() => checkSwapMemos([...memos].reverse()));
    assert.throws(() => checkSwapMemos(memos.slice(1)));
    for (const frame of memos) {
      for (const secret of [owner.dirId, owner.ownerRoot, change.subarray(111), fee.subarray(111)]) {
        assert.equal(Buffer.from(frame).includes(secret), false);
      }
    }
    const malformed = structuredClone(memos);
    malformed[1][malformed[1].length - 516] ^= 1;
    assert.throws(() => checkSwapMemos(malformed));
    const leaves = [word(81), await vault.noteCommitment(change), await vault.noteCommitment(fee), word(82)];
    assert.deepEqual(commitments, leaves.slice(1, 3).map(bytesToHex));
    const append = { firstIndex: 1n, commitments: leaves.slice(1, 3), memoHash: digest, memos,
      paths: [1, 2].map(position => [{ position, siblings: leaves.filter((_, i) => i !== position) },
        { position: 0, siblings: [pad, pad, pad] }]) };
    const scan = (pair = append) => vault.scanJoinSplitMemos(scope, node(node(...leaves), pad, pad, pad), 2, pair);
    await vault.clear();
    await assert.rejects(swap(amount, change));
    await vault.open(word(43));
    assert.deepEqual(await scan(), []);
    await vault.clear();
    await vault.open(word(42));
    const recovered = await scan();
    assert.deepEqual(recovered.map(x => [x.leafIndex, x.preimage]), [[1n, change], [2n, fee]]);
    await assert.rejects(scan({ ...append, firstIndex: 0n }), /position/);
    const corrupt = structuredClone(memos);
    corrupt[0][99] ^= 1;
    await assert.rejects(scan({ ...append, memos: corrupt }), /memo hash/);
    const edited = await scan({ ...append, memos: corrupt, memoHash: pool5JoinSplitMemoHash(corrupt) });
    assert.deepEqual(edited.map(x => x.leafIndex), [2n]);
  }
  console.log("Recovered swap change and zero fee at their actual positions, including exact spends.");
  const tree = { pool_root: root, leaf_count: 4 };
  const page = {
    ...tree, pool_depth: 2, pool_scope: bytesToHex(scope),
    has_more: true, next_cursor: 2, paths: { 0: paths[0], 1: paths[1] }, drgdisc3_pairs: [pair(b, 0)],
  };
  const end = {
    ...page, has_more: false, page_after: 2, paths: { 2: paths[2], 3: paths[3] }, drgdisc3_pairs: [pair(a, 2)],
  };
  const state = await readSyncPages(i => i === 0 ? page : end);
  const found = await scanTree(vault, scope, 2, state);
  assert.deepEqual(found.map(x => x.leafIndex), [0n, 1n, 2n, 3n]);
  assert.deepEqual(found.map(x => bytesToHex(x.commitment)), cm);
  const defaults = { poolScope: scope, poolDepth: 2 };
  function trace(firstPage, lastPage, repeat = firstPage) {
    const requests = [];
    return {
      requests,
      load(cursor) {
        requests.push(cursor);
        if (requests.length > 3) throw new Error("Extra page read");
        return cursor !== 0 ? lastPage : requests.length === 1 ? firstPage : repeat;
      },
    };
  }
  // Paired outputs travel with their paths: no second pass.
  const owned = trace(page, end);
  const compact = await scanSyncPages(vault, owned.load, defaults);
  assert.deepEqual(owned.requests, [0, 2]);
  const emptyTrace = trace(page, end);
  let pairsScanned = 0;
  let envelopesScanned = 0;
  const unrelated = await scanSyncPages({
    async scan(_, memos) { envelopesScanned += memos.length; return []; },
    async scanJoinSplitMemos() { ++pairsScanned; return []; },
  }, emptyTrace.load, defaults);
  assert.deepEqual(emptyTrace.requests, owned.requests);
  assert.equal(pairsScanned, 2);
  assert.equal(envelopesScanned, 0);
  assert.equal(unrelated.sync.paths.size, 0);

  // A non-discovery tail (e.g. further spent records) needn't be replayed.
  const pages = new Map([
    [0, page], [2, { ...end, has_more: true, next_cursor: 4 }],
    [4, { ...tree, page_after: 4, pool_depth: 2, pool_scope: page.pool_scope,
      spent_nullifiers: [bytesToHex(found[1].nullifier)] }],
  ]);
  const cursors = [];
  const tail = await scanSyncPages(vault, cursor => {
    cursors.push(cursor);
    return pages.get(cursor);
  }, defaults);
  assert.deepEqual(cursors, [0, 2, 4]);
  assert.deepEqual([...tail.sync.spentNullifiers], [bytesToHex(found[1].nullifier)]);

  // Only an earlier spent list requires a second pass.
  const spent = bytesToHex(found[2].nullifier);
  const earlier = trace({ ...page, spent_nullifiers: [spent, bytesToHex(word(7))] }, end);
  const filtered = await scanSyncPages(vault, earlier.load, defaults);
  assert.deepEqual(earlier.requests, [0, 2, 0]);
  assert.deepEqual([...filtered.sync.spentNullifiers], [spent]);

  for (const update of [{ pool_root: bytesToHex(word(9)) }, { has_more: false }, { next_cursor: 3 }]) {
    const changed = trace({ ...page, spent_nullifiers: [spent] }, end, { ...page, ...update });
    await assert.rejects(() => scanSyncPages(vault, changed.load, defaults), /changed during sync/);
  }

  // An interrupted send leaves no browser journal. Reopen from the same
  // simulated passkey and reconcile the reference.
  await vault.clear();
  await vault.open(word(42));
  const reopened = await scanSyncPages(vault, trace(page, end).load, defaults);
  const { poolBalance } = await server.ssrLoadModule("/src/pool5-balances.ts");
  assert.deepEqual(poolBalance(reopened.found), { amount: 46n, count: 4 });
  const ref = end.drgdisc3_pairs[0].memo_hash;
  assert.equal(reopened.sendPlacements.size, 2);
  const choices = recoveredSends(reopened.sendPlacements, reopened.found, { usdc: { id: word(1), symbol: "USDC", decimals: 1 } });
  assert.deepEqual(choices.map(c => c.firstIndex), [2n, 0n]);
  assert.equal(choices[0].reference, ref);
  assert.match(choices[0].label, /change 1.1 USDC/);
  const conflicting = { ...reopened.found.find(n => n.leafIndex === 3n), amount: 99n };
  assert.doesNotMatch(recoveredSends(reopened.sendPlacements, [...reopened.found, conflicting], {})[0].label, /change/);
  assert.deepEqual(reopened.sendPlacements.get(ref), { firstIndex: 2n });
  assert.match(describeSend(ref.toUpperCase(), reopened.sendPlacements), /leaves 2 and 3.*Pool5/);
  assert.match(describeSend(bytesToHex(word(45)), reopened.sendPlacements), /may still settle/);
  assert.match(describeSend("abc", reopened.sendPlacements), /64-character/);
  assert.equal(unrelated.sendPlacements.size, 0);
  // An incoming note in slot 0 is not an outgoing change receipt.
  const incoming = await scanSyncPages({
    scan: (...args) => vault.scan(...args),
    openDeposit: (...args) => vault.openDeposit(...args),
    async scanJoinSplitMemos(...args) {
      return (await vault.scanJoinSplitMemos(...args)).filter(n => n.memoIndex === 0);
    },
  }, trace(page, end).load, defaults);
  assert.equal(incoming.sendPlacements.size, 0);
  assert.deepEqual(recoveredSends(incoming.sendPlacements, reopened.found, {}), []);
  assert.equal(compact.envelopeCount, 4);
  const ids = notes => notes.map(n => bytesToHex(n.nullifier)).sort();
  assert.deepEqual(ids(compact.found), ids(found));
  assert.deepEqual([...compact.sync.paths.keys()], ["0", "1", "2", "3"]);
  assert.equal(compact.sync.envelopes.length + compact.sync.placements.length, 0);
  assert.equal((await scanTree(vault, word(3), 2, state)).length, 0);
  await assert.rejects(() => readSyncPages(i => i === 0 ? page : { ...end, pool_root: bytesToHex(word(9)) }));
  assert.throws(() => readSync({ ...page, paths: { 0: paths[0] } }));
  for (const change of [{ memoHash: word(0) }, { firstIndex: 1n }, { commitments: [word(0), word(0)] }]) {
    const modified = { ...state, placements: [{ ...state.placements[0], ...change }] };
    await assert.rejects(() => scanTree(vault, scope, 2, modified));
  }
  if (process.argv.includes("--prove")) {
    // Spend the actual second append, using the nullifiers and inclusion paths
    // recovered above. 10 + 11 = 16 + 4 + a 1-unit relayer fee.
    const outNotes = [16n, 4n].map(value => makeStandardNote(word(1), value, owner.ownerRoot));
    const transfer = await sealTransfer(vault, scope, [owner, owner], outNotes);
    const tier = process.argv.includes("--standard128") ? 2 : WALLET_PROOF_TIER;
    const proof = await vault.proveJoinSplit({
      depth: 2, tier, poolRoot: compact.sync.poolRoot, poolScope: scope, assetId: word(1),
      inputs: compact.found.slice(2).map(x => ({
        note: x.preimage, isDummy: false, leafIndex: x.leafIndex, path: compact.sync.paths.get(String(x.leafIndex)),
      })),
      busSalts: [word(6), word(7)], outNotes, recipient: word(0), relayer: word(4),
      relayerFee: 1n, publicWithdrawAmount: 0n, targetChainScope: scope, memos: transfer.memos, entropy: word(12),
    });
    assert.equal(proof.tier, tier);
    assert.equal(proof.statement.nf0, bytesToHex(found[2].nullifier));
    assert.equal(proof.statement.nf1, bytesToHex(found[3].nullifier));
    assert.equal(bytesToHex(proof.memoHash), pair(transfer, 0).memo_hash);
    console.log(`Produced a local ${spendProofToJson(proof, 2).security_tier} JoinSplit for the recovered notes, ${proof.proofBytes.length} bytes.`);
  }
  await vault.clear();
  console.log("Discovery passed. Reverse append order, paired discovery, page and binding checks.");
} finally {
  await server.close();
}
