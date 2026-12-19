//! The calling thread's count of base-field multiplications (of the generic prime fields,
//! [`crate::field::MontFp`]; an inversion counts as one, the check `x x^-1 = 1` a verifier inside
//! another prover makes on a supplied inverse) and Keccak-p permutations hashed by BaseFold's Merkle checks: what a
//! verifier run inside another prover would emulate. Counted only with `--features op-count`;
//! otherwise every call is empty.
//!
//! The verifier also splits its work by [`Purpose`]: each region of `Sidecar::verify`,
//! `quad_gkr::verify_layers` and `basefold::verify` enters its purpose with [`enter`], and every
//! multiplication, every Keccak-p[1600, 12] permutation (all of them, the transcript's included:
//! read from `dsig_field::opcount`, which the `op-count` feature turns on) and every challenge drawn
//! is charged to the innermost purpose entered. [`take_split`] returns the table. Whether a
//! purpose's products read a value received from the proof, or only the circuit, the public input
//! and the challenges, is [`Purpose::public_only`].

/// What a region of the verifier does.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Purpose {
    /// Outside every named region: in `Sidecar::verify`, the statement's transcript (circuit
    /// digest, copies, public bits, the root), the powers of `z1, z2` and the layers' check weights.
    Statement,
    /// Drawing a challenge from the transcript and reducing it into the field.
    Challenge,
    /// The GKR's sum-check rounds: absorb a round polynomial, draw `r`, interpolate.
    GkrRound,
    /// The GKR's per-layer algebra: the previous layer's mask coefficients, `y_u c y_v`, the next
    /// layer's claim.
    GkrLayer,
    /// The layer's wiring predicate at the round's challenges (`eval_wiring`).
    GkrWiring,
    /// The committed input's extension at the last layer's points (`InputMap::add_eval`).
    InputEval,
    /// The public pins: slot 0 of every copy, the packed public bits.
    Pins,
    /// The GKR masks' linear relations (`LibraMask` sum and evaluation weights).
    MaskWeights,
    /// BaseFold's sum-check rounds on the linear form (the first `fold0` and every later round's).
    FoldRound,
    /// The linear form folded by every opening challenge (`LinearForm::fold_eval`).
    FormFold,
    /// `<final_poly, W_folded>`.
    FinalInner,
    /// The proof-of-work check and the query indices.
    QueryIndex,
    /// Hashing the opened leaves (first tree's fibers with salt, each later round's fibers).
    MerkleLeaf,
    /// The Merkle paths: hashing nodes up to each root from the siblings.
    MerklePath,
    /// The domain's twiddles on the query paths.
    Twiddles,
    /// Folding each opened fiber by the round challenges, the consistency checks, the final
    /// polynomial at the last positions.
    QueryFold,
}

/// Every purpose, in table order.
pub const PURPOSES: [Purpose; 16] = [
    Purpose::Statement,
    Purpose::Challenge,
    Purpose::GkrRound,
    Purpose::GkrLayer,
    Purpose::GkrWiring,
    Purpose::InputEval,
    Purpose::Pins,
    Purpose::MaskWeights,
    Purpose::FoldRound,
    Purpose::FormFold,
    Purpose::FinalInner,
    Purpose::QueryIndex,
    Purpose::MerkleLeaf,
    Purpose::MerklePath,
    Purpose::Twiddles,
    Purpose::QueryFold,
];

impl Purpose {
    pub fn name(self) -> &'static str {
        match self {
            Purpose::Statement => "statement",
            Purpose::Challenge => "challenge",
            Purpose::GkrRound => "gkr round",
            Purpose::GkrLayer => "gkr layer",
            Purpose::GkrWiring => "gkr wiring",
            Purpose::InputEval => "input eval",
            Purpose::Pins => "pins",
            Purpose::MaskWeights => "mask weights",
            Purpose::FoldRound => "fold round",
            Purpose::FormFold => "form fold",
            Purpose::FinalInner => "final inner",
            Purpose::QueryIndex => "pow+indices",
            Purpose::MerkleLeaf => "merkle leaf",
            Purpose::MerklePath => "merkle path",
            Purpose::Twiddles => "twiddles",
            Purpose::QueryFold => "query fold",
        }
    }

    /// Whether the region's products read only the circuit, the public input and the challenges
    /// (the same circuit every slot: a weight a receiver may evaluate once for many proofs, as the
    /// cycle's key weights are), and never a value received from the proof.
    pub fn public_only(self) -> bool {
        matches!(
            self,
            Purpose::Statement
                | Purpose::Challenge
                | Purpose::GkrWiring
                | Purpose::InputEval
                | Purpose::Pins
                | Purpose::MaskWeights
                | Purpose::FormFold
                | Purpose::Twiddles
        )
    }
}

/// One purpose's counts.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Counts {
    /// Base-field multiplications (squarings and inversions included, one each).
    pub muls: u64,
    /// Keccak-p[1600, 12] permutations, every caller's (transcript and Merkle).
    pub perms: u64,
    /// Challenges drawn (field elements sampled from the transcript).
    pub challenges: u64,
}

#[cfg(feature = "op-count")]
mod imp {
    use super::{Counts, PURPOSES, Purpose};
    use core::cell::Cell;
    use dsig_field::opcount::{Op, snapshot};

    std::thread_local! {
        static MULS: Cell<u64> = const { Cell::new(0) };
        static PERMS: Cell<u64> = const { Cell::new(0) };
        static CURRENT: Cell<usize> = const { Cell::new(0) };
        static LAST_P12: Cell<u64> = const { Cell::new(0) };
        static TABLE: Cell<[Counts; PURPOSES.len()]> = const { Cell::new([Counts { muls: 0, perms: 0, challenges: 0 }; PURPOSES.len()]) };
    }

    fn charge(f: impl FnOnce(&mut Counts)) {
        let cur = CURRENT.with(|c| c.get());
        TABLE.with(|t| {
            let mut tab = t.get();
            f(&mut tab[cur]);
            t.set(tab);
        });
    }

    /// Charge the permutations counted since the last flush to the current purpose.
    fn flush() {
        let now = snapshot()[Op::Permutation12 as usize];
        let last = LAST_P12.with(|c| c.replace(now));
        charge(|c| c.perms += now.saturating_sub(last));
    }

    #[inline(always)]
    pub fn mul() {
        MULS.with(|c| c.set(c.get() + 1));
        charge(|c| c.muls += 1);
    }
    #[inline(always)]
    pub fn perms(n: u64) {
        PERMS.with(|c| c.set(c.get() + n));
    }
    #[inline(always)]
    pub fn challenge() {
        charge(|c| c.challenges += 1);
    }
    pub fn take() -> (u64, u64) {
        (MULS.with(|c| c.replace(0)), PERMS.with(|c| c.replace(0)))
    }

    /// Restores the enclosing purpose when dropped.
    pub struct Guard(usize);
    impl Drop for Guard {
        fn drop(&mut self) {
            flush();
            CURRENT.with(|c| c.set(self.0));
        }
    }
    pub fn enter(p: Purpose) -> Guard {
        flush();
        let i = PURPOSES.iter().position(|&q| q == p).unwrap_or(0);
        Guard(CURRENT.with(|c| c.replace(i)))
    }

    pub fn take_split() -> [(Purpose, Counts); PURPOSES.len()] {
        flush();
        let tab = TABLE.with(|t| t.replace([Counts::default(); PURPOSES.len()]));
        core::array::from_fn(|i| (PURPOSES[i], tab[i]))
    }
}

#[cfg(not(feature = "op-count"))]
mod imp {
    use super::{Counts, PURPOSES, Purpose};
    #[inline(always)]
    pub fn mul() {}
    #[inline(always)]
    pub fn perms(_n: u64) {}
    #[inline(always)]
    pub fn challenge() {}
    pub fn take() -> (u64, u64) {
        (0, 0)
    }
    pub struct Guard;
    impl Drop for Guard {
        #[inline(always)]
        fn drop(&mut self) {}
    }
    #[inline(always)]
    pub fn enter(_p: Purpose) -> Guard {
        Guard
    }
    pub fn take_split() -> [(Purpose, Counts); PURPOSES.len()] {
        core::array::from_fn(|i| (PURPOSES[i], Counts::default()))
    }
}

pub use imp::{Guard, challenge, enter, mul, perms, take, take_split};
