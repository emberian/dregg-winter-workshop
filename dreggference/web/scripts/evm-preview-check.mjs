// Run from web/ with node scripts/evm-preview-check.mjs. No chain or network.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { createServer } from "vite";

const server = await createServer({ server: { middlewareMode: true, hmr: false } });
try {
  const { VaultWasm } = await server.ssrLoadModule("/src/vault.ts");
  globalThis.document = { baseURI: "https://test.invalid/" };
  globalThis.fetch = async url => {
    assert.equal(url.pathname, "/dreggfi_vault.wasm");
    return new Response(readFileSync("public/dreggfi_vault.wasm"), {
      headers: { "Content-Type": "application/wasm" },
    });
  };
  const vault = await VaultWasm.load({ threads: 1 });
  const bytes = (n, x = 0) => new Uint8Array(n).fill(x);
  try {
    const { ownerRoot } = await vault.open(bytes(32, 17));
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
        outputs: [{ ...note(100n, 3), ownerRoot: bytes(32, 39) }, note(15n, 4), note(5n, 5)],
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
      const memoHash = bytes(32, 77);
      const bound = { ...payment, memoHash };
      const expected = preview.slice();
      expected.set(memoHash, 320);
      assert.deepEqual(await vault.previewEvm(bound), expected);
      const proof = await vault.proveEvm(bound, schedule, true);
      assert.deepEqual(proof.statement, expected);
      await assert.rejects(vault.previewEvm({ ...payment, root: bytes(32) }), /MerklePathMismatch/);
      await assert.rejects(vault.previewEvm({ ...payment, withdrawal: 1n }), /ConservationViolation/);
      await assert.rejects(vault.previewEvm({ ...payment, memoHash: bytes(31) }), /memo hash/);
      console.log(schedule, token ? "ERC20" : "ETH", "preview matches proof", proof.proofBytes.length);
      if (token) {
        await vault.clear();
        await assert.rejects(vault.previewEvm(bound), /locked/);
        await vault.open(bytes(32, 18));
        await assert.rejects(vault.previewEvm(bound), /OwnerRootMismatch/);
      }
    }
  } finally {
    await vault.clear();
    vault.dispose();
  }
} finally {
  await server.close();
}
