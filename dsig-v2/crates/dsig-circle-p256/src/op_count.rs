//! The calling thread's count of base-field multiplications (of the generic prime fields,
//! [`crate::field::MontFp`]; an inversion counts as one, the check `x x^-1 = 1` a verifier inside
//! another prover makes on a supplied inverse) and Keccak-p permutations hashed by BaseFold's Merkle checks: what a
//! verifier run inside another prover would emulate. Counted only with `--features op-count`;
//! otherwise every call is empty.

#[cfg(feature = "op-count")]
mod imp {
    use core::cell::Cell;
    std::thread_local! {
        static MULS: Cell<u64> = const { Cell::new(0) };
        static PERMS: Cell<u64> = const { Cell::new(0) };
    }
    #[inline(always)]
    pub fn mul() {
        MULS.with(|c| c.set(c.get() + 1));
    }
    #[inline(always)]
    pub fn perms(n: u64) {
        PERMS.with(|c| c.set(c.get() + n));
    }
    pub fn take() -> (u64, u64) {
        (MULS.with(|c| c.replace(0)), PERMS.with(|c| c.replace(0)))
    }
}

#[cfg(not(feature = "op-count"))]
mod imp {
    #[inline(always)]
    pub fn mul() {}
    #[inline(always)]
    pub fn perms(_n: u64) {}
    pub fn take() -> (u64, u64) {
        (0, 0)
    }
}

pub use imp::{mul, perms, take};
