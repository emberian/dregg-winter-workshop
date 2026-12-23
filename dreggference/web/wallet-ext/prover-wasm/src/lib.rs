// SPDX-License-Identifier: AGPL-3.0-or-later
//! The wallet's prover. `wallet.wasm` makes a [`Job`] when the user has approved a spend of a shielded note; this module makes the
//! proof, on the same device, with the engine's own prover (`panzk_zkvm::solana_squared::shielded_spend`), and checks it as a
//! receiver does before anybody gets it.
//!
//! The module is apart from the wallet's because it is large: it is loaded when a spend is approved, and dropped after it. It imports
//! nothing, so it has no way to send what it is given anywhere.

use zeroize::Zeroize;

// What the engine's files take from their crate.
#[path = "../../../../../panzk/crates/panzk-zkvm/src/solana_squared/shielded_note.rs"]
#[allow(dead_code)]
pub mod shielded_note;
#[path = "../../../../../panzk/crates/panzk-zkvm/src/solana_squared/shielded_spend.rs"]
#[allow(dead_code)]
pub mod shielded_spend;

pub type Digest = [u8; 50];
type Key = Digest;
type Asset = u64;
const NATIVE: Asset = 0;

mod step {
    pub type Root = [u64; 4];
}

mod bushel_host {
    pub use dsig_field::keccak::digest50_framed as digest50;
}

use shielded_note::Job;
use shielded_spend::spend_circuit;

// The proof's randomness comes with the job. The crates below link a source for provers this module does not call.
#[cfg(target_arch = "wasm32")]
getrandom_02::register_custom_getrandom!(no_randomness);
#[cfg(target_arch = "wasm32")]
fn no_randomness(_: &mut [u8]) -> Result<(), getrandom_02::Error> {
    Err(getrandom_02::Error::UNSUPPORTED)
}

/// Prove the spend of `job`: [`shielded_spend::Spend::to_bytes`].
pub fn prove(job: &[u8]) -> Result<Vec<u8>, String> {
    let mut job = Job::from_bytes(job).ok_or("Not a spend to prove.")?;
    if *spend_circuit().digest50() != job.circuit {
        return Err("The account's notes are spent by another circuit than this prover's.".into());
    }
    let s = &job.spending;
    let proved = s.prove(job.profile, job.seed).and_then(|p| p.check(&s.scope, s.out, &s.binding, job.profile).map(|()| p.to_bytes()));
    job.seed.zeroize();
    job.spending.owned.key.zeroize();
    proved.map_err(|e| format!("The spend was not proved: {e}"))
}

#[cfg(target_arch = "wasm32")]
mod exports {
    /// Room for the `n` bytes of a job.
    #[unsafe(no_mangle)]
    extern "C" fn ssq_alloc(n: usize) -> *mut u8 {
        Box::into_raw(vec![0u8; n].into_boxed_slice()).cast()
    }

    /// Prove the job at `p`, which is wiped: `address << 32 | length` of an answer, which is a byte, zero for a spend, and then the
    /// spend or why there is none.
    #[unsafe(no_mangle)]
    extern "C" fn ssq_prove(p: *mut u8, n: usize) -> u64 {
        // SAFETY: `p` is of `ssq_alloc(n)` and is given once; the caller is this module's loader.
        let mut job = unsafe { Box::from_raw(std::ptr::slice_from_raw_parts_mut(p, n)) };
        let answer = super::prove(&job);
        zeroize::Zeroize::zeroize(&mut job);
        let b = match answer {
            Ok(b) => [&[0][..], &b].concat(),
            Err(e) => [&[1][..], e.as_bytes()].concat(),
        }
        .into_boxed_slice();
        let n = b.len() as u64;
        (Box::into_raw(b).cast::<u8>() as u64) << 32 | n
    }
}
