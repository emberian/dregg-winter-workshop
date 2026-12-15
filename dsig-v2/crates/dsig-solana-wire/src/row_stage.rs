//! Experimental single-statement JSP2 row account. Separate seed, magic and
//! status from PQSLAB02. There is no path to a Pool5 receipt or MMR here.
use crate::{keccak::Keccak256Oracle, row_tree::suffix::Schedule};
pub const MAGIC: &[u8; 8] = b"DRGROW01";
pub const INIT: u8 = 21;
pub const WRITE: u8 = 22;
pub const CRANK: u8 = 23;
pub const CLOSE: u8 = 24;
pub const WRITER: usize = 8;
pub const EXPECTED: usize = 40;
pub const PROFILE: usize = 72;
pub const PHASE: usize = 73;
/// Scheduling hint only. Spend authorization requires COMPLETE.
pub const SCALAR_DONE: usize = 74;
pub const SCALAR_STEPS: u8 = 5;
/// A leased stage extends the ordinary header with the immutable
/// funding address and the first slot in which anyone can sweep it.
pub const LEASED: usize = 75;
/// The writer posts this separately from rent. A successful spend
/// refunds it. After expiry a sweeper earns 15k and the reserve keeps 10k.
pub const BONDED: u8 = 2;
pub const WRITER_BOND: u64 = 25_000;
pub const SWEEP_REWARD: u64 = 15_000;
const _: () = assert!(SWEEP_REWARD <= WRITER_BOND);
pub const LENGTH: usize = 76;
pub const WRITTEN: usize = 80;
pub const HEADER: usize = 88;
pub const RESERVE: &[u8;8] = b"ROWRENT1";
pub const FUNDER: usize = HEADER;
pub const DEADLINE: usize = FUNDER + 32;
pub const LEASE_HEADER: usize = DEADLINE + 8;
pub fn payload_start(data: &[u8]) -> Option<usize> {
    match *data.get(LEASED)? {
        0 if data.len() >= HEADER => Some(HEADER),
        BONDED if data.len() >= LEASE_HEADER => Some(LEASE_HEADER),
        _ => None,
    }
}
pub const STATEMENT: usize = 509;
pub const MAX_PROOF: usize = 96_200;
/// Peak live data is the bind preimage, the final 21 frames and metadata.
/// Stage account layout only. The signed statement and proof wire are unchanged.
pub const WORK: usize = 142_312 + 21 * 64 + 240;
#[cfg(feature = "row-verifier")]
const TEMP: usize = 142_312;
pub const BANK_OUTPUT: usize = 579 * 40;
pub const WRITING: u8 = 0;
pub const REPLAY: u8 = 1;
pub const REDUCE: u8 = 2;
pub const BIND: u8 = 3;
pub const OPEN: u8 = 4;
pub const SCALAR: u8 = 5;
pub const COMPLETE: u8 = 6;

pub fn profile(schedule: Schedule) -> u8 {
    match schedule {
        Schedule::Everyday80 => 1,
        Schedule::Standard128 => 2,
    }
}
pub fn schedule(tag: u8) -> Option<Schedule> {
    match tag {
        1 => Some(Schedule::Everyday80),
        2 => Some(Schedule::Standard128),
        _ => None,
    }
}
pub fn tag(schedule: Schedule) -> &'static [u8; 8] {
    match schedule {
        Schedule::Everyday80 => b"JSPER42\0",
        Schedule::Standard128 => b"JSPQR56\0",
    }
}
/// A consumer must compute this independently. A writer-supplied statement
/// alone cannot establish which chain, pool root or public effects to accept.
pub fn expected(
    h: &impl Keccak256Oracle,
    schedule: Schedule,
    statement: &[u8],
) -> Option<[u8; 32]> {
    if statement.len() != STATEMENT {
        return None;
    }
    Some(h.keccak256_slices(&[MAGIC, tag(schedule), statement]))
}
pub fn size(payload: usize) -> Option<usize> {
    (STATEMENT + 8..=STATEMENT + MAX_PROOF)
        .contains(&payload)
        .then_some(HEADER + WORK + payload)
}

/// Build a full, unscaled equality table. Parent weights XOR to one,
/// so the high children XOR to x. Recover the last child by addition
/// on each level, including the very first level with no products.
#[cfg(feature = "row-verifier")]
#[inline(never)]
pub(crate) fn expand_eq(s: &mut [u8], offset: usize, r: &[crate::field::Ext5]) {
    use crate::field::{Ext5 as F, SlabExt};
    F::ONE.write_le(s, offset * 40);
    for (k, &x) in r.iter().enumerate() {
        let width = 1 << k;
        let last = offset + width - 1;
        let mut rest = x;
        if k != 0 {
            let pre = x.pre_mul();
            for i in offset..last {
                let lo = F::read_le(s, i * 40);
                let hi = F::pre_mul_apply(&pre, lo);
                rest ^= hi;
                hi.write_le(s, (i + width) * 40);
                (lo ^ hi).write_le(s, i * 40);
            }
        }
        rest.write_le(s, (last + width) * 40);
        (F::read_le(s, last * 40) ^ rest).write_le(s, last * 40);
    }
}

/// One deterministic transition. The account owner guarantees that scratch
/// starts zero, and only successful steps are committed to the account.
/// After the last reduction step the proof prefix becomes scratch. Keep
/// the same program-owned proof buffer for all subsequent steps.
#[cfg(feature = "row-verifier")]
#[inline(never)]
pub fn step(
    h: &impl Keccak256Oracle,
    phase: u8,
    sched: Schedule,
    statement: &[u8],
    proof: &mut [u8],
    scratch: &mut [u8],
) -> Option<u8> {
    use crate::{row_bank as bank, row_prefix as prefix, row_scalar as scalar, row_tree::suffix};
    const {
        assert!(BANK_OUTPUT <= 23344);
        assert!(prefix::FRAMES_BYTES + bank::SCRATCH <= TEMP);
        assert!(suffix::SCRATCH_BYTES + scalar::SCRATCH <= TEMP);
    }
    let pre = scratch.get_mut(..WORK)?;
    if proof.len() < prefix::SUFFIX_OFFSET { return None; }
    let done = match phase {
        REPLAY => {
            prefix::replay(h, sched, statement, proof, pre)?;
            // Reuse the contiguous hash preimage area. Challenges before
            // it and continuation fields after it remain live.
            let (frames, tmp) = pre.split_at_mut(prefix::FRAMES_BYTES);
            tmp[..bank::SCRATCH].fill(0);
            // The WordAnd outer and public wiring factors fit the upload tail.
            if bank::step(statement, proof, frames, &mut tmp[..bank::SCRATCH])? {
                return None;
            }
            true
        }
        REDUCE => {
            let (frames, tmp) = pre.split_at_mut(prefix::FRAMES_BYTES);
            let ok = bank::step(statement, proof, frames, &mut tmp[..bank::SCRATCH])?;
            if ok {
                // Only the verifier can write after replay. The public
                // sends have all been contracted and the root was saved
                // during replay. Keep the statement and suffix intact.
                proof[..BANK_OUTPUT].copy_from_slice(&tmp[..BANK_OUTPUT]);
                // Expand the last residual immediately, leaving BIND to
                // derive the initial scalar and prepare the shared map.
                if prefix::step(h, sched, statement, proof, &proof[..BANK_OUTPUT], pre)? {
                    return None;
                }
            }
            ok
        }
        BIND => {
            let ok = prefix::step(h, sched, statement, proof, &proof[..BANK_OUTPUT], pre)?;
            if ok {
                // The lane equation has already written the alpha map in
                // scalar scratch. Clear only the opening area.
                let result = prefix::result(sched, proof, pre)?;
                let (opening, rest) =
                    pre[prefix::OPEN_START..][..TEMP].split_at_mut(suffix::SCRATCH_BYTES);
                opening.fill(0);
                scalar::init(&mut rest[..scalar::SCRATCH], &result.point);
            }
            ok
        }
        OPEN | SCALAR => {
            let result = prefix::result(sched, proof, pre)?;
            let bank = &proof[..BANK_OUTPUT];
            let work = &mut pre[prefix::OPEN_START..][..TEMP];
            let (opening, rest) = work.split_at_mut(suffix::SCRATCH_BYTES);
            if phase == OPEN {
                suffix::crank(
                    h,
                    &result.boundary,
                    proof.get(result.suffix_offset..)?,
                    opening,
                )?
            } else {
                match scalar::step(
                    &mut rest[..scalar::SCRATCH],
                    &result.point,
                    suffix::weights(opening),
                    result.eta,
                    result.alpha,
                    &bank[40..],
                    suffix::projection(opening),
                )? {
                    None => false,
                    Some(sum) if sum == suffix::terminal_scalar(opening) => true,
                    Some(_) => return None,
                }
            }
        }
        _ => return None,
    };
    Some(phase + u8::from(done))
}
