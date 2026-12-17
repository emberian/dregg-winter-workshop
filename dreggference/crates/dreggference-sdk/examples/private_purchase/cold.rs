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
    let mut schedules = [5, 1, 2, 3]
        .into_iter()
        .filter_map(|ticks| read_opening(dir, ticks, 2, 500).ok());
    let job = schedules
        .next()
        .ok_or("unknown encrypted channel opening")?;
    if schedules.next().is_some() {
        return Err("ambiguous encrypted channel capacity".into());
    }
    Ok(job)
}

pub fn prove(dir: &Path) -> Result<()> {
    prove_to(dir, &mut std::io::stdout().lock())
}

pub(super) fn prove_to(dir: &Path, out: &mut impl std::io::Write) -> Result<()> {
    let (o, terms) = opening(dir)?;
    if o.worker.owner_root != escrow::worker_root()? {
        return Err("wrong worker".into());
    }
    let scope = o.scope;
    let frame = fs::read(dir.join("earned"))?;
    let tick = verify(terms, scope, &frame)?;
    dreggference_node::paid_service::r1_group::plan(&terms, tick)?;
    let preimage = dreggference_wire::tab_voucher::TabTickFrame::from_wire_bytes(&frame)
        .map_err(|_| "bad frame")?
        .preimage;
    write_claim(o.prove(terms, tick.into(), preimage)?, out)
}
