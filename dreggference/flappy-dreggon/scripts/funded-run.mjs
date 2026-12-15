// Use the actual browser engine and fog-limited autopilot. Save public terms
// before playing. The sponsor authorizes the payout address out of band.
import assert from "node:assert/strict";
import { mkdir, readFile, writeFile } from "node:fs/promises";
import { join } from "node:path";
import { computeAutopilotFlap, FlappyWasm, STATUS } from "../engine.mjs";

const [dir, recipient, profile = "Qrom128"] = process.argv.slice(2);
const profileId = ["Fast128", "Compact128", "Qrom128"].indexOf(profile);
assert.ok(dir && recipient && profileId >= 0,
  "Usage: node scripts/funded-run.mjs NEW_DIR RECIPIENT_PUBKEY [Qrom128|Fast128|Compact128]");

const bytes = await readFile(new URL("../public/flappy_dreggon.wasm", import.meta.url));
const { instance } = await WebAssembly.instantiate(bytes, {});
const game = new FlappyWasm(instance);
let hud = game.loadBuiltin(0, true, true, 250_000_000n);
const quote = {
  escrow_id_hex: hud.bountyAppTag,
  dungeon_root_hex: hud.dungeonRoot,
  prover_pk_commit_hex: hud.proverPkCommit,
  winner_owner_root_hex: hud.winnerOwnerRoot,
  bounty_note_commitment_hex: hud.bountyNoteCommit,
  bounty_micro_drg: Number(hud.bountyAmountStr),
  profile_id: profileId,
  recipient,
  reward_lamports: 2_500_000,
};
await mkdir(dir);
await writeFile(join(dir, "quote.json"), JSON.stringify(quote, null, 2));

// Explicitly disclose replay inputs only in this sponsor demo. The normal
// browser export keeps gameplay private.
const tape = Buffer.alloc(200);
while (hud.status === STATUS.RUNNING && hud.tick < 1600) {
  const flap = computeAutopilotFlap(hud, game.readVisibleTiles(), game.readAshTimers());
  if (flap) tape[hud.tick >> 3] |= 1 << (hud.tick & 7);
  assert.ok(game.stepFrame(flap));
  hud = game.getHud();
}
assert.equal(hud.status, STATUS.CLEARED);
assert.equal(hud.voleTicksVerified, hud.tick);
assert.equal(hud.voleFailures, 0);
const sealed = game.sealRunProof(profileId);
assert.equal(sealed.bountyClaimable, true);
const bundle = game.exportSealedProof();
bundle.flapsHex = tape.subarray(0, Math.ceil(hud.tick / 8)).toString("hex");
assert.equal(bundle.escrowId, quote.escrow_id_hex);
assert.equal(bundle.proverPkCommit, quote.prover_pk_commit_hex);
assert.equal(bundle.dungeonRoot, quote.dungeon_root_hex);
assert.equal(bundle.bountyAmountStr, String(quote.bounty_micro_drg));
await writeFile(join(dir, "bundle.json"), JSON.stringify(bundle));
console.log({ profile, ticks: hud.tick, score: hud.score, wireBytes: bundle.wireBytes, dir });
