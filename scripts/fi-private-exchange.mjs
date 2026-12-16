// Two independent instances of the site's wallet. No server, external URLs or signing.
import assert from "node:assert/strict";
import { createHash, randomBytes } from "node:crypto";
import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { build } from "../dreggference/web/node_modules/esbuild/lib/main.js";
import { turboshake256 } from "../dreggference/web/node_modules/@noble/hashes/sha3-addons.js";
import { ed25519 } from "../dreggference/web/node_modules/@noble/curves/ed25519.js";

const web = new URL("../dreggference/web/", import.meta.url);
const { outputFiles } = await build({
  bundle: true, write: false, platform: "node", format: "esm",
  stdin: { resolveDir: fileURLToPath(new URL("src/", web)), contents: [
    'export { VaultWasm, makeStandardNote, spendProofToJson } from "./vault"',
    'export { sealTransfer } from "./sync"',
    'export { checkSwapMemos, pool5JoinSplitMemoHash } from "./pool5-discovery"',
    'export { statement, pathRoot } from "./coreceipt"',
  ].join("\n") },
});
const { VaultWasm, makeStandardNote, spendProofToJson, sealTransfer,
  checkSwapMemos, pool5JoinSplitMemoHash, statement, pathRoot } =
  await import("data:text/javascript;base64," + Buffer.from(outputFiles[0].contents).toString("base64"));

const hex = b => Buffer.from(b).toString("hex");
const digest = (tag, ...parts) => Buffer.from(turboshake256(
  Buffer.concat([Buffer.from(tag), ...parts]), { D: 31, dkLen: 32 }));
const node = (...children) => digest("DRGPQN1", ...children);
const zero = Buffer.alloc(32);
const scope = Buffer.from("704a8d9fd26d31b68595ca13470485450f9576e586709dfe8016873750bd6034", "hex");
const format = "fi-private-exchange/v1";

function bytes(s) {
  assert.equal(typeof s, "string");
  assert.match(s, /^[0-9a-f]{64}$/);
  return Buffer.from(s, "hex");
}

function tree(leaves, indexes) {
  let layer = [...leaves], empty = zero;
  const paths = indexes.map(() => []);
  const frontier = Buffer.alloc(12 * 96);
  for (let level = 0; level < 12; ++level) {
    const shift = 2 * level;
    const next = leaves.length >> shift;
    for (let i = 0; i < next % 4; i++)
      layer[(next & ~3) + i].copy(frontier, level * 96 + 32 * i);
    while (layer.length % 4) layer.push(empty);
    indexes.forEach((idx, i) => {
      const position = (idx >> shift) % 4;
      const first = (idx >> shift) & ~3;
      const siblings = layer.slice(first, first + 4);
      siblings.splice(position, 1);
      paths[i].push({ position, siblings });
    });
    layer = Array.from({ length: layer.length / 4 }, (_, i) => node(...layer.slice(4 * i, 4 * i + 4)));
    empty = node(empty, empty, empty, empty);
  }
  return { root: layer[0], frontier, paths };
}

function fields(record, names) {
  assert.deepEqual(Object.keys(record).sort(), names.split(" ").sort(), "Unexpected public fields");
}

function prepare(bundle) {
  fields(bundle, "format leaves legs");
  assert.equal(bundle.format, format);
  assert.ok(Array.isArray(bundle.leaves) && bundle.leaves.length >= 2 && bundle.leaves.length <= 4096);
  assert.equal(bundle.legs.length, 2);
  const leaves = bundle.leaves.map(bytes);
  assert.ok(leaves.every(cm => !cm.equals(zero)));
  const before = tree(leaves, []);
  const commitments = [];
  const markers = new Set();
  const legs = bundle.legs.map(leg => {
    fields(leg, "writer joinsplit memo_hash drgdisc3_memos");
    const actor = bytes(leg.writer);
    const writer = ed25519.Point.fromBytes(actor);
    assert.ok(writer.isTorsionFree() && !writer.equals(ed25519.Point.ZERO));
    const proof = leg.joinsplit;
    fields(proof, "depth security_tier vk_digest statements_root batch_count statement proof_bytes proof_encoding");
    assert.deepEqual([proof.depth, proof.security_tier, proof.batch_count, proof.proof_encoding],
      [12, "Everyday80", 1, "base64"]);
    const s = proof.statement;
    fields(s, "pool_root pool_scope nf0 nf1 cm_out0 cm_out1 pub_asset public_withdraw_amount relayer_fee relayer_recipient_binding poi_link_commit0 poi_link_commit1");
    assert.equal(s.pool_root, hex(before.root));
    assert.equal(s.pool_scope, hex(scope));
    assert.deepEqual([s.pub_asset, s.public_withdraw_amount, s.relayer_fee], [hex(zero), "0", "0"]);
    const frames = leg.drgdisc3_memos.map(b => Buffer.from(b, "base64"));
    checkSwapMemos(frames);
    const memo = pool5JoinSplitMemoHash(frames);
    assert.equal(hex(memo), leg.memo_hash);
    const binding = digest("DRGJS5/BIND/v1", digest("DRGJS5/ROUTE/v1", actor, actor, scope),
      Buffer.alloc(16), memo);
    assert.equal(hex(binding), s.relayer_recipient_binding);
    const payments = [s.cm_out0, s.cm_out1].map(bytes);
    commitments.push(...payments);
    markers.add(s.nf0).add(s.nf1);
    const effects = [bytes(s.nf0), bytes(s.nf1), ...payments, Buffer.alloc(48)];
    const links = [bytes(s.poi_link_commit0), bytes(s.poi_link_commit1)];
    const words = Buffer.concat([before.root, scope, ...effects, binding, ...links]);
    assert.equal(statement(words), proof.statements_root);
    const data = Buffer.concat([Buffer.of(103), before.root, ...effects, ...links, memo, Buffer.of(0)]);
    return { actor: leg.writer, key: proof.vk_digest, sr: proof.statements_root,
      proof: proof.proof_bytes, data: hex(data), wordsHex: hex(words) };
  });
  assert.equal(markers.size, 4);
  assert.ok(!markers.has(hex(zero)));
  assert.notEqual(legs[0].actor, legs[1].actor);
  assert.equal(new Set(commitments.map(hex)).size, 4);
  assert.ok(commitments.every(cm => !cm.equals(zero)));
  const indexes = commitments.map((_, i) => leaves.length + i);
  const after = tree([...leaves, ...commitments], indexes);
  const outputs = commitments.map((cm, i) => {
    const path = after.paths[i].map(({ position, siblings }) => ({ position, siblings: siblings.map(hex) }));
    assert.equal(pathRoot(hex(cm), indexes[i], path), hex(after.root));
    return { index: indexes[i], commitment: hex(cm), path };
  });
  return { count: leaves.length, before: hex(before.root), frontier: hex(before.frontier),
    after: hex(after.root), outputs, legs };
}

async function fixture(writers) {
  const wasm = readFileSync(new URL("public/dreggfi_vault.wasm", web));
  globalThis.fetch = async () => new Response(wasm, { headers: { "Content-Type": "application/wasm" } });
  const entries = [
    { asset: "A", input: 125, paid: 100, change: 25 },
    { asset: "B", input: 300, paid: 250, change: 50 },
  ];
  const wallets = await Promise.all(entries.map(async ({ input }, i) => {
    const vault = await VaultWasm.load({ threads: 1, singleThreadUrl: web });
    const prf = randomBytes(32);
    const descriptor = await vault.open(prf);
    const asset = Buffer.alloc(32, i + 1);
    const note = makeStandardNote(asset, BigInt(input), descriptor.ownerRoot);
    const commitment = await vault.noteCommitment(note);
    // The optional local bank owns disposable keys. Only public bytes enter Node.
    const writer = writers ? bytes(writers[i]) : ed25519.getPublicKey(randomBytes(32));
    return { vault, prf, descriptor, asset, note, commitment, writer };
  }));
  const leaves = wallets.map(w => Buffer.from(w.commitment));
  const { root, paths } = tree(leaves, [0, 1]);
  const legs = [], timings = [], deliveries = [];
  for (const [i, { vault, descriptor, writer, asset, note }] of wallets.entries()) {
    const peer = wallets[1 - i];
    const invoice = makeStandardNote(asset, BigInt(entries[i].paid), peer.descriptor.ownerRoot);
    const change = makeStandardNote(asset, BigInt(entries[i].change), descriptor.ownerRoot);
    const outNotes = [invoice, change];
    const { memos, relayFields } = await sealTransfer(vault, scope, [peer.descriptor, descriptor], outNotes, "pool5_l1");
    const request = {
      depth: 12, tier: 1, settlement: "direct_l1", poolScope: scope, poolRoot: root, assetId: asset,
      inputs: [
        { note, isDummy: false, leafIndex: BigInt(i), path: paths[i] },
        { note: makeStandardNote(asset, 0n, descriptor.ownerRoot), isDummy: true, leafIndex: 0n,
          path: Array.from({ length: 12 }, () => ({ position: 0, siblings: [zero, zero, zero] })) },
      ],
      busSalts: [randomBytes(32), randomBytes(32)], outNotes, memos, entropy: randomBytes(32),
      recipient: writer, relayer: writer, relayerFee: 0n, publicWithdrawAmount: 0n, targetChainScope: scope,
    };
    if (writers) {
      const inflated = makeStandardNote(asset, BigInt(entries[i].paid + 1), peer.descriptor.ownerRoot);
      await assert.rejects(vault.proveJoinSplit({ ...request, outNotes: [inflated, change],
        entropy: randomBytes(32) }), /ConservationViolation/);
    }
    const started = performance.now();
    const proof = await vault.proveJoinSplit(request);
    timings.push(Math.round(performance.now() - started));
    const opened = await vault.openDeposit(scope, root, 12, BigInt(i), note, paths[i]);
    assert.equal(hex(opened.nullifier), proof.statement.nf0);
    assert.equal(opened.amount, BigInt(entries[i].input));
    assert.equal(hex(opened.assetId), hex(asset));
    assert.equal(proof.statement.cm_out0, hex(await peer.vault.noteCommitment(invoice)));
    assert.equal(proof.statement.cm_out1, hex(await vault.noteCommitment(change)));
    legs.push({ writer: hex(writer), joinsplit: spendProofToJson(proof, 12),
      memo_hash: hex(proof.memoHash), drgdisc3_memos: relayFields.drgdisc3_memos });
    deliveries.push({ memos, memoHash: proof.memoHash, outNotes });
  }
  const bundle = { format, leaves: leaves.map(hex), legs };
  const projected = prepare(bundle);
  const balances = [[0, 0], [0, 0]];
  const stranger = await VaultWasm.load({ threads: 1, singleThreadUrl: web });
  await stranger.open(randomBytes(32));
  for (const [i, { vault, prf }] of wallets.entries()) {
    await vault.clear();
    await vault.open(prf);
    prf.fill(0);
    for (const [j, { memos, memoHash, outNotes }] of deliveries.entries()) {
      const pair = projected.outputs.slice(2 * j, 2 * j + 2);
      const scan = reader => reader.scanJoinSplitMemos(scope, "pool5_l1", bytes(projected.after), 12, {
        firstIndex: BigInt(pair[0].index), commitments: pair.map(p => bytes(p.commitment)),
        paths: pair.map(p => p.path.map(step => ({ position: step.position, siblings: step.siblings.map(bytes) }))),
        memoHash, memos,
      });
      const opened = await scan(vault);
      if (i === 0) assert.deepEqual(await scan(stranger), []);
      const slot = i === j ? 1 : 0;
      assert.equal(opened.length, 1);
      assert.deepEqual(opened[0].preimage, outNotes[slot]);
      assert.equal(opened[0].leafIndex, BigInt(pair[slot].index));
      assert.equal(hex(opened[0].assetId), hex(wallets[j].asset));
      assert.equal(hex(opened[0].ownerRoot), hex(wallets[i].descriptor.ownerRoot));
      balances[i][j] += Number(opened[0].amount);
    }
    await vault.clear();
    vault.dispose();
  }
  await stranger.clear();
  stranger.dispose();
  assert.deepEqual(balances, [[25, 250], [100, 50]]);
  for (const [i, { input }] of entries.entries()) assert.equal(balances[0][i] + balances[1][i], input);
  if (writers) projected.balances = balances;
  return { bundle, projected, timings, fixture: { entries, recovered: true,
    wasmSha256: createHash("sha256").update(wasm).digest("hex") } };
}

if (process.argv[2] === "--bundle") {
  console.log(JSON.stringify(prepare(JSON.parse(readFileSync(0, "utf8")))));
} else {
  const writers = process.argv[2] === "--writers" ? process.argv.slice(3) : undefined;
  const { bundle, projected, timings, fixture: info } = await fixture(writers);
  console.log(JSON.stringify(process.argv[2] === "--export" ? bundle : { ...projected, timings, fixture: info }));
}
