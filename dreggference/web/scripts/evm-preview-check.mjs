// Run from web/ with node scripts/evm-preview-check.mjs [single-threaded.wasm].
// Real custody, delivery, spend lookup and proof. No chain or network.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { createServer } from "vite";

const server = await createServer({ server: { middlewareMode: true, hmr: false }, optimizeDeps: { noDiscovery: true } });
try {
  const { VaultWasm } = await server.ssrLoadModule("/src/vault.ts");
  globalThis.document = { baseURI: "https://test.invalid/" };
  globalThis.fetch = async url => {
    assert.equal(url.pathname, "/dreggfi_vault.wasm");
    return new Response(readFileSync(process.argv[2] ?? "public/dreggfi_vault.wasm"), {
      headers: { "Content-Type": "application/wasm" },
    });
  };
  const vault = await VaultWasm.load({ threads: 1 });
  const bytes = (n, x = 0) => new Uint8Array(n).fill(x);
  try {
    const receiver = await vault.open(bytes(32, 18));
    await vault.clear();
    const sender = await vault.open(bytes(32, 17));
    const { ownerRoot } = sender;
    const { evmMemoHash } = await server.ssrLoadModule("/src/evm-discovery.ts");
    const note = (amount, salt) => ({ amount, ownerRoot, salt: bytes(24, salt) });
    for (const [token, schedule] of [[0, "quarter-everyday"], [1, "quarter"]]) {
      const asset = bytes(32).fill(token, 12);
      const funded = note(120n, 1);
      const leaf = await vault.evmCommitment(asset, funded);
      const { root, paths } = await vault.evmPaths(leaf, 0, 0);
      const payment = {
        asset, root, poolScope: bytes(32, 23), memoHash: bytes(32),
        inputs: [{ index: 0, note: funded, path: paths[0] },
          { index: 0, note: note(0n, 2), path: paths[1], dummy: true }],
        outputs: [{ ...note(100n, 3), ownerRoot: receiver.ownerRoot },
          note(token ? 15n : 20n, 4), note(token ? 5n : 0n, 5)],
        withdrawal: 0n, recipient: bytes(20),
      };
      const preview = await vault.previewEvm(payment);
      assert.equal(preview.length, 352);
      assert.deepEqual(preview.slice(0, 32), payment.poolScope);
      assert.deepEqual(preview.slice(32, 64), root);
      assert.notDeepEqual(preview.slice(64, 96), preview.slice(96, 128));
      for (const [i, output] of payment.outputs.entries()) {
        assert.deepEqual(preview.slice(128 + 32*i, 160 + 32*i), await vault.evmCommitment(asset, output));
      }
      assert.deepEqual(preview.slice(224), bytes(128));
      const { poolScope, outputs } = payment;
      const seal = recipients => vault.sealEvmMemo(poolScope, asset, outputs, recipients);
      const destinations = [receiver, sender, sender];
      const memo = await seal(destinations);
      assert.equal(memo.length, 6386);
      assert.notDeepEqual(memo, await seal(destinations));
      await assert.rejects(seal([sender, sender, sender]), /delivery address/);
      const memoHash = evmMemoHash(memo);
      const bound = { ...payment, memoHash };
      const expected = preview.slice();
      expected.set(memoHash, 320);
      assert.deepEqual(await vault.previewEvm(bound), expected);
      const proof = await vault.proveEvm(bound, schedule, true);
      assert.deepEqual(proof.statement, expected);
      const spent = proof.statement.slice(64, 128);
      assert.equal(await vault.evmNoteSpent(poolScope, leaf, 0, spent), true);
      assert.equal(await vault.evmNoteSpent(poolScope, leaf, 1, spent), false);
      assert.equal(await vault.evmNoteSpent(poolScope, leaf, 0, spent.slice(32)), false);
      assert.equal(await vault.evmNoteSpent(bytes(32), leaf, 0, spent), false);
      const checkOwned = async (...slots) => {
        const expected = slots.map(slot => ({ ...outputs[slot], asset, slot,
          commitment: proof.statement.slice(128 + 32 * slot, 160 + 32 * slot) }));
        assert.deepEqual(await vault.discoverEvmNotes(poolScope, memo), expected);
        assert.deepEqual(await vault.discoverEvmNotes(bytes(32), memo), []);
        await assert.rejects(vault.discoverEvmNotes(poolScope, memo.slice(1)), /Invalid EVM memo/);
        // Keep framing intact. Tampering with one envelope must invalidate
        // its note without suppressing a later authenticated output.
        const changed = memo.slice();
        changed[8 + (slots[0] + 1) * 2126 - 1] ^= 1;
        assert.deepEqual(await vault.discoverEvmNotes(poolScope, changed), expected.slice(1));
      };
      if (token) await checkOwned(1, 2);
      else await checkOwned(1); // Only positive change, no zero-value padding.
      await assert.rejects(vault.previewEvm({ ...payment, root: bytes(32) }), /MerklePathMismatch/);
      await assert.rejects(vault.previewEvm({ ...payment, withdrawal: 1n }), /ConservationViolation/);
      await assert.rejects(vault.previewEvm({ ...payment, memoHash: bytes(31) }), /memo hash/);
      console.log(schedule, token ? "ERC20" : "ETH", "preview matches proof", proof.proofBytes.length);
      await vault.clear();
      await assert.rejects(vault.previewEvm(bound), /locked/);
      await assert.rejects(vault.discoverEvmNotes(poolScope, memo), /locked/);
      await assert.rejects(vault.evmNoteSpent(poolScope, leaf, 0, spent), /locked/);
      await vault.open(bytes(32, 18));
      await checkOwned(0);
      assert.equal(await vault.evmNoteSpent(poolScope, leaf, 0, spent), false);
      await assert.rejects(vault.previewEvm(bound), /OwnerRootMismatch/);
      await vault.clear();
      await vault.open(bytes(32, 17));
    }
  } finally {
    await vault.clear();
    vault.dispose();
  }
} finally {
  await server.close();
}
