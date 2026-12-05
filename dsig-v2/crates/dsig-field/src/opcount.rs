//! Operation counters for cost models: how many field multiplications and permutations a piece
//! of code performs. Counting is compiled in by the `opcount` feature; without it [`count`] is
//! empty and [`snapshot`] is all zeros.

/// A counted operation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op {
    /// `GF(2^320) x GF(2^320)`.
    ExtMul,
    /// `GF(2^320) x GF(2^64)`.
    ExtScalarMul,
    ExtSquare,
    /// `GF(2^64) x GF(2^64)`, squarings included.
    BaseMul,
    /// Carryless `64 x 64 -> 128` products, every one (the operations above included).
    Clmul,
    /// `Keccak-p[1600, 12]` permutations (`TurboSHAKE256`: commitments and transcripts).
    Permutation12,
    /// `Keccak-f[1600]` permutations.
    Permutation24,
}

pub const OPS: [Op; 7] = [Op::ExtMul, Op::ExtScalarMul, Op::ExtSquare, Op::BaseMul, Op::Clmul, Op::Permutation12, Op::Permutation24];

#[cfg(feature = "opcount")]
static COUNTERS: [core::sync::atomic::AtomicU64; OPS.len()] =
    [const { core::sync::atomic::AtomicU64::new(0) }; OPS.len()];

/// Record `n` operations `op`.
#[inline(always)]
pub fn count(op: Op, n: u64) {
    #[cfg(feature = "opcount")]
    COUNTERS[op as usize].fetch_add(n, core::sync::atomic::Ordering::Relaxed);
    #[cfg(not(feature = "opcount"))]
    let _ = (op, n);
}

/// The counts so far, in the order of [`OPS`].
pub fn snapshot() -> [u64; OPS.len()] {
    #[cfg(feature = "opcount")]
    return core::array::from_fn(|i| COUNTERS[i].load(core::sync::atomic::Ordering::Relaxed));
    #[cfg(not(feature = "opcount"))]
    [0; OPS.len()]
}

/// Whether counting is compiled in.
pub const ENABLED: bool = cfg!(feature = "opcount");
