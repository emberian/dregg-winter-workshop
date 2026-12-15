//! Stable theorem identity and a separate admission key for one permitted
//! proof profile and public shape. Closed theorem entries only.
use dsig_realcrypto::sha256::sha256;
use panzk_zkvm::zolean::{
    ZoleanDomain, ZoleanSmoothBucket, search::Claim, zkhol_semvm_program, zklean_semvm_program,
};

pub type Key = [u8; 32];

pub fn hex(key: &Key) -> String {
    key.iter().map(|b| format!("{b:02x}")).collect()
}

pub fn theorem(c: &Claim) -> Key {
    let program = match c.domain {
        ZoleanDomain::ZkLean => zklean_semvm_program(),
        ZoleanDomain::ZkHol => zkhol_semvm_program(),
    };
    sha256(
        &[
            b"PanZK/closed-theorem/v1".as_slice(),
            &[c.domain as u8],
            program.book_digest(),
            &c.root,
            &c.goal,
        ]
        .concat(),
    )
}

pub fn permit(c: &Claim, b: &ZoleanSmoothBucket) -> Key {
    sha256(
        &[
            b"PanZK/theorem-admission/v1".as_slice(),
            &theorem(c),
            &[c.profile.id()],
            &(b.region_lane_vars.len() as u64).to_be_bytes(),
            &b.region_lane_vars,
            &[b.arena_log_k, b.hash_log_instances],
            &b.fuel_bucket.to_be_bytes(),
        ]
        .concat(),
    )
}
