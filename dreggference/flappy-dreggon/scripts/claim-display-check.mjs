import assert from "node:assert/strict";
import { matchesClaim } from "../claim-receipt.mjs";
const run = { escrowId: "aa".repeat(32), bountyNullifier: "bc".repeat(32), bountyAmountStr: "250000000" };
const record = {
  claimed: true, settlement: "local_acknowledgement_only",
  claim_tx_id: "flappy_bounty_" + run.bountyNullifier,
  escrow_id_hex: run.escrowId, bounty_nullifier_hex: run.bountyNullifier,
  bounty_amount_str: run.bountyAmountStr,
};
assert.ok(matchesClaim(run, record));
for (const change of [{settlement: "local_litesvm_lamports"}, {settlement: undefined},
  {claim_tx_id: "flappy_bounty_bcbcbcbcbcbcbcbc"}, {claimed: "true"}, {claim_tx_id: "unknown"}, {escrow_id_hex: run.bountyNullifier},
  {bounty_nullifier_hex: run.escrowId}, {bounty_amount_str: "1"}]) {
  assert.equal(matchesClaim(run, { ...record, ...change }), false);
}
assert.equal(matchesClaim(run, null), false);
console.log("Local Flappy run receipt matches amount, escrow, nullifier and reference.");
