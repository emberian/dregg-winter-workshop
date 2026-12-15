// A matching reply reports daemon acknowledgement only. The daemon records
// the run nullifier without a token transfer or proof of spendable proceeds.
export function matchesClaim(bundle, reply) {
  const hex32 = value => typeof value === "string" && /^[0-9a-f]{64}$/.test(value);
  return reply?.claimed === true && reply.settlement === "local_acknowledgement_only" &&
    hex32(bundle.escrowId) && hex32(bundle.bountyNullifier) &&
    reply.escrow_id_hex === bundle.escrowId && reply.bounty_nullifier_hex === bundle.bountyNullifier &&
    typeof bundle.bountyAmountStr === "string" && reply.bounty_amount_str === bundle.bountyAmountStr &&
    reply.claim_tx_id === `flappy_bounty_${bundle.bountyNullifier}`;
}
