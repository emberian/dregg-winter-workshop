// Local Osaka only. Use the funded order and the signed Solana recovery
// output in a new browser context. No event, provider or precomputed spend.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { existsSync, mkdtempSync, readFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

export async function runExit({rpc, port, rows, reopen, tier, schedule, vault}) {
  const directory = mkdtempSync(join(tmpdir(), "solana-exit-"));
  const opening = join(directory, "opening.bin");
  const order = readFileSync(new URL("../../crates/dreggference-sdk/tests/fixtures/solana-fill.bin",
    import.meta.url)).subarray(0, 596);
  assert.equal("0x" + order.subarray(104, 124).toString("hex"), vault.toLowerCase());
  const terms = [...order.subarray(220)];
  const first = await reopen(17, terms);
  assert.equal(first.owner, order.subarray(412, 444).toString("hex"));
  await first.page.context().close();

  console.log(JSON.stringify({directory}));
  const generator = fileURLToPath(new URL("../../scripts/solana_fill_evidence.py", import.meta.url));
  execFileSync("python3", ["-B", generator, directory, "--position", "5", "--anvil-port", String(port)],
    {stdio:"inherit"});
  assert.ok(!existsSync(opening));
  const test = process.env.SOLANA_ORIGIN_TEST_BINARY;
  const args = ["--exact", "origin_adapter::signed_checkpoint_settlement", "--ignored", "--nocapture"];
  const cargo = ["test", "--offline", "--locked", "-j2", "-p", "dreggference-sdk", "--test", "solana_origin", "--"];
  execFileSync(test || "cargo", test ? args : [...cargo, ...args], {stdio:"inherit",
    env:{...process.env, DSIG_THREADS:"2", SOLANA_EVIDENCE_DIR:directory, SOLANA_OPENING_BIN:opening}});

  const cold = readFileSync(opening);
  assert.equal(cold.length, 1588);
  assert.equal(cold.readUInt32BE(48), 5);
  const {page, owner} = await reopen(17, terms);
  assert.equal(first.owner, owner);
  const result = await page.evaluate(async ({raw, schedule}) => {
    const {vault, order, terms, ownerRoot} = window.fixture;
    // Make the no-history condition executable even if a later helper
    // starts trying to use the shared browser harness's snapshot reader.
    window.snapshotRpc = () => { throw new Error("Cold recovery must not consult the RPC"); };
    const {bytesToHex, randomBytes} = await import("/src/encoding.ts");
    const {recoverSolanaOpening} = await import("/src/solana-opening.ts");
    const packet = new Uint8Array(raw);
    const recover = (b, owner = ownerRoot) => recoverSolanaOpening(vault, order, terms, owner, b);
    const {asset, poolScope, root, input:received} = await recover(packet);
    const refuse = async (bytes, owner) => {
      try { await recover(bytes, owner); } catch { return; }
      throw new Error("Accepted an invalid opening");
    };
    await refuse(packet.slice(1));
    await refuse(packet, new Uint8Array(32));
    for (const offset of [0, 47, 51, 52, packet.length - 1]) {
      const altered = packet.slice();
      altered[offset] ^= 1;
      await refuse(altered);
    }
    const empty = () => ({amount:0n, ownerRoot, salt:randomBytes(24)});
    const input = {
      asset, poolScope, root,
      inputs:[received, {index:0, path:new Uint8Array(received.path.length), note:empty(), dummy:true}],
      outputs:[empty(),empty(),empty()], withdrawal:received.note.amount,
      recipient:new Uint8Array(20).fill(0x56), memoHash:randomBytes(32),
    };
    const start = performance.now();
    const {statement, digest, proofBytes} = await vault.proveEvm(input, schedule, true);
    return {proofMs:performance.now()-start, statement:bytesToHex(statement),
      digest:"0x"+bytesToHex(digest), proof:bytesToHex(proofBytes)};
  }, {raw:[...cold], schedule});
  await page.context().close();

  assert.equal(result.statement.slice(64,128), cold.subarray(0,32).toString("hex"));
  const destination = "0x" + "56".repeat(20);
  const balance = async address => BigInt(await rpc("eth_getBalance", address, "latest"));
  const before = await balance(destination);
  const held = await balance(vault);
  assert.equal(held, 115n); // Five unrelated deposits of 1–5 wei and the target fill.
  const withdrawal = await rows.spend(vault, result);
  assert.equal(await balance(destination) - before, 100n);
  assert.equal(held - await balance(vault), 100n);
  console.log(JSON.stringify({tier, index:5, paidWei:100, openingBytes:cold.length,
    proofBytes:result.proof.length/2, withdrawal}));
}
