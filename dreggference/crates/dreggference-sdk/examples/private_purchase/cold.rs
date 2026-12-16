use super::{escrow, Terms, QUOTE};
// Cold collection for the fixed encrypted projection order.
use super::verify;
use std::{fs, path::Path};
#[path = "../funded_inference/claim.rs"]
pub(super) mod codec;
pub use codec::{parse, provision};
use codec::{read_opening, write_claim};
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

/// PRIVPAY1 omits capacity. Require exactly one registered schedule to
/// reproduce the stored root from the opening, including the app tag and
/// amount. The caller still checks the voucher and trusted ledger pin.
pub(super) fn opening(dir: &Path) -> Result<(escrow::Opening, Terms)> {
    match (read_opening(dir, 5, 2, 500), read_opening(dir, 2, 2, 500)) {
        (Ok(job), Err(_)) | (Err(_), Ok(job)) => Ok(job),
        (Ok(_), Ok(_)) => Err("ambiguous encrypted channel capacity".into()),
        (Err(e), Err(_)) => Err(e),
    }
}

pub fn prove(dir: &Path) -> Result<()> {
    let (o, terms) = opening(dir)?;
    if o.worker.owner_root != escrow::worker_root()? {
        return Err("wrong worker".into());
    }
    let scope = o.scope;
    let frame = fs::read(dir.join("earned"))?;
    let tick = verify(terms, scope, &frame)?;
    if !(1..=4).contains(&tick) || u64::from(tick) > terms.max_ticks {
        return Err("invalid earned tick".into());
    }
    let preimage = dreggference_wire::tab_voucher::TabTickFrame::from_wire_bytes(&frame)
        .map_err(|_| "bad frame")?
        .preimage;
    write_claim(
        o.prove(terms, tick.into(), preimage)?,
        &mut std::io::stdout().lock(),
    )
}
