// Share the exact comparison bytes between the signer and the cold wallet.
// Only the signer can write the active pointer. Both may persist matching
// release records while holding the same exclusive operator lock.
use dreggference_sdk::provider_market::ReservationRequest;

pub(super) type Record = [u8; 73];
pub(super) const MAGIC: &[u8; 8] = b"DRGSEAT1";

pub(super) fn encode(leaf: [u8; 32], digest: [u8; 32], compact: bool) -> Record {
    let mut bytes = [0; 73];
    bytes[..8].copy_from_slice(MAGIC);
    bytes[8..40].copy_from_slice(&leaf);
    bytes[40..72].copy_from_slice(&digest);
    bytes[72] = u8::from(compact);
    bytes
}

pub(super) fn vacant() -> Record {
    encode([0; 32], [0; 32], false)
}

pub(super) fn for_hold(
    hold: &ReservationRequest,
    compact: bool,
) -> Result<Record, Box<dyn std::error::Error>> {
    // Both consumers have checked this signed start against their R1
    // schedule. Reconstruct the original reservation, even on a later exit.
    let digest = hold.plan.reservation_digest(
        0,
        &hold.reservation(),
        hold.offer.offer.ready_at,
    )?;
    Ok(encode(hold.leaf, digest, compact))
}
