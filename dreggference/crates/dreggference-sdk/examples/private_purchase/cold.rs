use super::{escrow, QUOTE};
// Cold collection for the fixed encrypted projection order.
use super::verify;
use std::{fs, path::Path};
#[path = "../funded_inference/claim.rs"]
pub(super) mod codec;
pub use codec::{parse, provision};
use codec::{read_opening, write_claim};
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
pub fn prove(dir: &Path) -> Result<()> {
    let (o, terms) = read_opening(dir, 5, 2, 500)?;
    if o.worker.owner_root != escrow::worker_root()? {
        return Err("wrong worker".into());
    }
    let scope = o.scope;
    let frame = fs::read(dir.join("earned"))?;
    let tick = verify(terms, scope, &frame)?;
    let preimage = dreggference_wire::tab_voucher::TabTickFrame::from_wire_bytes(&frame)
        .map_err(|_| "bad frame")?
        .preimage;
    write_claim(
        o.prove(terms, tick.into(), preimage)?,
        &mut std::io::stdout().lock(),
    )
}
