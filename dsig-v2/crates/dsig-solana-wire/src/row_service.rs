//! Pure arithmetic shared by SBF, SDK quotation and the Lean differential.
pub const WRITER_BOND: u64 = 25_000;
pub const SWEEP_REWARD: u64 = 15_000;
const _: () = assert!(SWEEP_REWARD <= WRITER_BOND);

/// Advance the missing rent or consume the line if the remainder
/// would be below the rent-exempt minimum for the idle reserve.
#[inline]
pub fn advance(idle: u64, rent: u64, prefund: u64, floor: u64) -> Option<u64> {
    let need = rent.saturating_sub(prefund);
    let left = idle.checked_sub(need)?;
    Some(if left < floor { idle } else { need })
}

/// Apply the two floor rates to the actual distributable balance.
pub fn fee_shares(total: u64, capital_bps: u16, upload_bps: u16) -> Option<[u64; 3]> {
    if total == 0 || u32::from(capital_bps) + u32::from(upload_bps) >= 10_000 {
        return None;
    }
    let part = |bps: u16| {
        let n = u64::from(bps);
        (total / 10_000) * n + (total % 10_000) * n / 10_000
    };
    let a = part(capital_bps);
    let b = part(upload_bps);
    Some([a, b, total - a - b])
}
