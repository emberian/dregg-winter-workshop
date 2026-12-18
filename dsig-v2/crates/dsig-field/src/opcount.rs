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
    /// Zero checks of a compiled receiver (`assertZero`): each is one check row when the receiver
    /// is recorded as cycle rows.
    ZeroCheck,
    /// Products of a compiled receiver with an operand that depends on a received value (a
    /// carried value of the receiver's arena): the products that stay rows when a verified leaf
    /// leaves the key's weights, which depend on the challenges alone, to its receiver.
    ReceivedMul,
}

pub const OPS: [Op; 9] = [
    Op::ExtMul,
    Op::ExtScalarMul,
    Op::ExtSquare,
    Op::BaseMul,
    Op::Clmul,
    Op::Permutation12,
    Op::Permutation24,
    Op::ZeroCheck,
    Op::ReceivedMul,
];

/// The short names [`fmt_counts`] prints, in the order of [`OPS`].
const NAMES: [&str; OPS.len()] = ["ext", "ext*base", "ext^2", "base", "clmul", "p12", "p24", "zero", "recv*"];

/// The nonzero counts of `counts` (in the order of [`OPS`]) as `name n` pairs, for trace lines.
pub fn fmt_counts(counts: &[u64; OPS.len()], f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
    let mut first = true;
    for (name, &n) in NAMES.iter().zip(counts) {
        if n != 0 {
            write!(f, "{}{name} {n}", if first { "" } else { ", " })?;
            first = false;
        }
    }
    Ok(())
}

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
