//! The Twist read/write memory argument ([`dsig_twist`]) as a coprocessor.
//!
//! `dsig-twist` is commitment-agnostic: it reduces "this trace of `T = 2^log_t` cycles on a
//! memory of `K = 2^log_k` 64-bit cells is consistent" to multilinear claims on bit columns.
//! Here the columns are segments of the table. Only one-bit address digits are supported
//! (`d = log_k`): an address digit column is then the address bit itself, which needs neither a
//! one-hot encoding nor a Hamming-weight argument.
//!
//! | segment | variables | bit `index` |
//! | --- | --- | --- |
//! | `rv`, `wv`, `inc` | `6 + log_t` | bit `u` of cycle `j` at `u + 64 j` |
//! | `addr` | `log_t + c` | cycle `j` of address column `col` at `j + T col` |
//!
//! Address column `i < log_k` is bit `i` of the read address and column `log_k + i` is bit `i`
//! of the write address; `c` is the least number of bits that indexes `2 log_k` columns and
//! makes the segment at least 64 bits. Unused address columns are not constrained.
//!
//! One cycle reads cell `ra`, giving `rv`, then writes `wv` to cell `wa`. A read-only cycle is
//! one with `wa = ra` and `wv = rv`; a system makes it so with [`crate::wiring`].

use dsig_binfield::BinTranscript;
use dsig_field::rng::XofRng;
use dsig_twist::{ColumnClaim, ColumnId, Init, TwistError, TwistParams, TwistProof, TwistWitness};

use crate::layout::{Layout, SegId};
use crate::slab::{Bits, Claim, CoProver, CoVerifier};

const LABEL: &[u8] = b"dsig-spine/twist";

/// A Twist instance on four segments of the table.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TwistCo {
    pub params: TwistParams,
    pub init: Init,
    pub addr: SegId,
    pub rv: SegId,
    pub wv: SegId,
    pub inc: SegId,
}

/// Parameters with one-bit address digits.
pub fn params(log_k: usize, log_t: usize) -> Result<TwistParams, TwistError> {
    TwistParams::new(log_k, log_t, log_k)
}

/// Column-index variables of the `addr` segment.
fn addr_col_vars(p: &TwistParams) -> usize {
    let cols = (2 * p.log_k).next_power_of_two().trailing_zeros() as usize;
    cols.max(6usize.saturating_sub(p.log_t))
}

/// `(suffix, variables)` of the four segments, in the order `addr, rv, wv, inc`.
pub fn segments(p: &TwistParams) -> [(&'static str, usize); 4] {
    let word = 6 + p.log_t;
    [("addr", p.log_t + addr_col_vars(p)), ("rv", word), ("wv", word), ("inc", word)]
}

impl TwistCo {
    /// The instance whose segments are named `"{prefix}/addr"`, `"{prefix}/rv"`,
    /// `"{prefix}/wv"` and `"{prefix}/inc"` in `layout`.
    pub fn new(layout: &Layout, prefix: &str, params: TwistParams, init: Init) -> Result<Self, TwistError> {
        if params.d() != params.log_k {
            return Err(TwistError::Params("the spine places one-bit address digits only"));
        }
        let mut ids = [SegId(0); 4];
        for (slot, (suffix, vars)) in ids.iter_mut().zip(segments(&params)) {
            match layout.id(&format!("{prefix}/{suffix}")) {
                Some(id) if layout.segment(id).vars == vars => *slot = id,
                _ => return Err(TwistError::Shape),
            }
        }
        let [addr, rv, wv, inc] = ids;
        Ok(Self { params, init, addr, rv, wv, inc })
    }

    fn cycles(&self) -> usize {
        1 << self.params.log_t
    }

    /// Table position of bit `bit` of `column` in cycle `cycle` (`bit` is `0` for an address
    /// column, whose address bit is the column's own index).
    pub fn position(&self, layout: &Layout, column: ColumnId, cycle: usize, bit: usize) -> usize {
        assert!(cycle < self.cycles(), "cycle in range");
        match column {
            // With one-bit digits, digit column `i` is address bit `i`, the same bit as `RaBit(i)`.
            ColumnId::Ra(i) | ColumnId::Wa(i) | ColumnId::RaBit(i) | ColumnId::WaBit(i) => {
                assert!(i < self.params.log_k && bit == 0, "address bit in range");
                let col = if matches!(column, ColumnId::Wa(_) | ColumnId::WaBit(_)) { self.params.log_k + i } else { i };
                layout.position(self.addr, cycle + (col << self.params.log_t))
            }
            ColumnId::Rv | ColumnId::Wv | ColumnId::Inc => {
                assert!(bit < 64, "bit of a 64-bit word");
                let seg = match column {
                    ColumnId::Rv => self.rv,
                    ColumnId::Wv => self.wv,
                    _ => self.inc,
                };
                layout.position(seg, bit + 64 * cycle)
            }
        }
    }

    /// Write the witness columns into `words` (the whole table).
    pub fn fill(&self, layout: &Layout, w: &TwistWitness, words: &mut [u64]) -> Result<(), TwistError> {
        let t = self.cycles();
        if [w.ra.len(), w.rv.len(), w.wa.len(), w.wv.len(), w.inc.len()] != [t; 5] {
            return Err(TwistError::Shape);
        }
        for (seg, column) in [(self.rv, &w.rv), (self.wv, &w.wv), (self.inc, &w.inc)] {
            words[layout.word_range(seg)].copy_from_slice(column);
        }
        for j in 0..t {
            for i in 0..self.params.log_k {
                for (column, a) in [(ColumnId::Ra(i), w.ra[j]), (ColumnId::Wa(i), w.wa[j])] {
                    let p = self.position(layout, column, j, 0);
                    let bit = ((a >> i) & 1) as u64;
                    words[p / 64] = (words[p / 64] & !(1 << (p % 64))) | (bit << (p % 64));
                }
            }
        }
        Ok(())
    }

    /// The witness the table holds.
    fn witness(&self, table: &Bits<'_>) -> TwistWitness {
        let address = |j: usize, column: fn(usize) -> ColumnId| {
            (0..self.params.log_k).fold(0u32, |a, i| a | ((table.bit(self.position(table.layout, column(i), j, 0)) as u32) << i))
        };
        let t = self.cycles();
        TwistWitness {
            ra: (0..t).map(|j| address(j, ColumnId::Ra)).collect(),
            rv: table.segment(self.rv).to_vec(),
            wa: (0..t).map(|j| address(j, ColumnId::Wa)).collect(),
            wv: table.segment(self.wv).to_vec(),
            inc: table.segment(self.inc).to_vec(),
        }
    }

    fn lift(&self, layout: &Layout, claim: &ColumnClaim) -> Result<Claim, TwistError> {
        if claim.point.len() != self.params.column_vars(claim.column) {
            return Err(TwistError::Shape);
        }
        let point = match claim.column {
            ColumnId::Ra(i) | ColumnId::RaBit(i) => layout.lift_sub(self.addr, &claim.point, i),
            ColumnId::Wa(i) | ColumnId::WaBit(i) => layout.lift_sub(self.addr, &claim.point, self.params.log_k + i),
            ColumnId::Rv => layout.lift(self.rv, &claim.point),
            ColumnId::Wv => layout.lift(self.wv, &claim.point),
            ColumnId::Inc => layout.lift(self.inc, &claim.point),
        };
        Ok((point, claim.value))
    }

    fn bind(&self, t: &mut BinTranscript) {
        let mut bytes = self.params.descriptor();
        for seg in [self.addr, self.rv, self.wv, self.inc] {
            bytes.extend_from_slice(&(seg.0 as u64).to_le_bytes());
        }
        t.absorb_header(LABEL, &bytes);
    }
}

impl CoProver for TwistCo {
    type Proof = TwistProof;
    type Error = TwistError;

    /// Proves the trace the table holds. If that trace is not consistent the proof is one the
    /// verifier rejects, or its claims are false of the table.
    fn prove(&self, table: &Bits<'_>, _rng: &mut XofRng, t: &mut BinTranscript) -> Result<(TwistProof, Vec<Claim>), TwistError> {
        self.bind(t);
        let (proof, claims) = dsig_twist::prove(&self.params, &self.init, &self.witness(table), t)?;
        let claims = claims.iter().map(|c| self.lift(table.layout, c)).collect::<Result<_, _>>()?;
        Ok((proof, claims))
    }
}

impl CoVerifier for TwistCo {
    type Proof = TwistProof;
    type Error = TwistError;

    fn verify(&self, layout: &Layout, proof: &TwistProof, t: &mut BinTranscript) -> Result<Vec<Claim>, TwistError> {
        self.bind(t);
        let claims = dsig_twist::verify(&self.params, &self.init, proof, t)?;
        claims.iter().map(|c| self.lift(layout, c)).collect()
    }
}

// ------------------------------------------------------------------------------------------------
// Zero-knowledge mode
// ------------------------------------------------------------------------------------------------

/// Twist in zero knowledge ([`dsig_twist::zk`]) on the zero-knowledge spine. Every column gets
/// one more variable `b`, right after its cycle bits; its `b = 1` half holds uniform bits no
/// relation reads.
///
/// | segment | variables | bit `index` |
/// | --- | --- | --- |
/// | `rv`, `wv`, `inc` | `7 + log_t` | bit `u` of cycle `j`, half `b`, at `u + 64 j + 64 T b` |
/// | `addr` | `log_t + 1 + c` | cycle `j` of address column `col`, half `b`, at `j + T b + 2 T col` |
///
/// Each claim [`dsig_twist::zk::prove_zk`] returns is on a column's `b`-extended point and
/// becomes a [`crate::zk::Blinding::Segment`] claim whose blinding coordinate is `b` and whose
/// span is the column's other coordinates. The two claims on `wa_i` and the two on `inc` share a
/// region and need joint rank `640` (`check_regions`), so `2^log_t >= 640` (the address claims)
/// and in practice `log_t >= 10`. `prove_zk` itself checks the increment column's three
/// functionals jointly (`TwistError::BlindingSpan`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TwistZkCo {
    pub params: TwistParams,
    pub init: Init,
    pub addr: SegId,
    pub rv: SegId,
    pub wv: SegId,
    pub inc: SegId,
}

/// `(suffix, variables)` of the four zero-knowledge segments, in the order `addr, rv, wv, inc`.
pub fn zk_segments(p: &TwistParams) -> [(&'static str, usize); 4] {
    let word = 7 + p.log_t;
    let cols = (2 * p.log_k).next_power_of_two().trailing_zeros() as usize;
    [("addr", p.log_t + 1 + cols.max(6usize.saturating_sub(p.log_t + 1))), ("rv", word), ("wv", word), ("inc", word)]
}

impl TwistZkCo {
    pub fn new(layout: &Layout, prefix: &str, params: TwistParams, init: Init) -> Result<Self, TwistError> {
        if params.d() != params.log_k {
            return Err(TwistError::Params("the spine places one-bit address digits only"));
        }
        let mut ids = [SegId(0); 4];
        for (slot, (suffix, vars)) in ids.iter_mut().zip(zk_segments(&params)) {
            match layout.id(&format!("{prefix}/{suffix}")) {
                Some(id) if layout.segment(id).vars == vars => *slot = id,
                _ => return Err(TwistError::Shape),
            }
        }
        let [addr, rv, wv, inc] = ids;
        Ok(Self { params, init, addr, rv, wv, inc })
    }

    fn cycles(&self) -> usize {
        1 << self.params.log_t
    }

    /// Table position of bit `bit` of `column` in cycle `cycle`, half `b` (`b = false` is the
    /// trace).
    pub fn position(&self, layout: &Layout, column: ColumnId, cycle: usize, bit: usize, b: bool) -> usize {
        let t = self.cycles();
        assert!(cycle < t, "cycle in range");
        match column {
            ColumnId::Ra(i) | ColumnId::Wa(i) | ColumnId::RaBit(i) | ColumnId::WaBit(i) => {
                assert!(i < self.params.log_k && bit == 0, "address bit in range");
                let col = if matches!(column, ColumnId::Wa(_) | ColumnId::WaBit(_)) { self.params.log_k + i } else { i };
                layout.position(self.addr, cycle + t * b as usize + 2 * t * col)
            }
            ColumnId::Rv | ColumnId::Wv | ColumnId::Inc => {
                assert!(bit < 64, "bit of a 64-bit word");
                let seg = match column {
                    ColumnId::Rv => self.rv,
                    ColumnId::Wv => self.wv,
                    _ => self.inc,
                };
                layout.position(seg, bit + 64 * cycle + 64 * t * b as usize)
            }
        }
    }

    fn write(&self, layout: &Layout, w: &TwistWitness, b: bool, words: &mut [u64]) -> Result<(), TwistError> {
        let t = self.cycles();
        if [w.ra.len(), w.rv.len(), w.wa.len(), w.wv.len(), w.inc.len()] != [t; 5] {
            return Err(TwistError::Shape);
        }
        let mut set = |p: usize, bit: bool| words[p / 64] = (words[p / 64] & !(1 << (p % 64))) | ((bit as u64) << (p % 64));
        for j in 0..t {
            for (column, word) in [(ColumnId::Rv, w.rv[j]), (ColumnId::Wv, w.wv[j]), (ColumnId::Inc, w.inc[j])] {
                for u in 0..64 {
                    set(self.position(layout, column, j, u, b), (word >> u) & 1 == 1);
                }
            }
            for i in 0..self.params.log_k {
                for (column, a) in [(ColumnId::Ra(i), w.ra[j]), (ColumnId::Wa(i), w.wa[j])] {
                    set(self.position(layout, column, j, 0, b), (a >> i) & 1 == 1);
                }
            }
        }
        Ok(())
    }

    /// Write the trace into the `b = 0` halves and uniform bits into the `b = 1` halves of the
    /// table's data half `words`.
    pub fn fill(&self, layout: &Layout, trace: &TwistWitness, words: &mut [u64], rng: &mut XofRng) -> Result<(), TwistError> {
        let zk = dsig_twist::ZkWitness::random(&self.params, trace.clone(), || rng.next_u64());
        self.write(layout, &zk.data, false, words)?;
        self.write(layout, &zk.blind, true, words)
    }

    fn read(&self, table: &crate::zk::ZkBits<'_>, b: bool) -> TwistWitness {
        let t = self.cycles();
        let word = |column: ColumnId, j: usize| (0..64).fold(0u64, |a, u| a | ((table.bit(self.position(table.layout, column, j, u, b)) as u64) << u));
        let address = |column: fn(usize) -> ColumnId, j: usize| {
            (0..self.params.log_k).fold(0u32, |a, i| a | ((table.bit(self.position(table.layout, column(i), j, 0, b)) as u32) << i))
        };
        TwistWitness {
            ra: (0..t).map(|j| address(ColumnId::Ra, j)).collect(),
            rv: (0..t).map(|j| word(ColumnId::Rv, j)).collect(),
            wa: (0..t).map(|j| address(ColumnId::Wa, j)).collect(),
            wv: (0..t).map(|j| word(ColumnId::Wv, j)).collect(),
            inc: (0..t).map(|j| word(ColumnId::Inc, j)).collect(),
        }
    }

    fn lift(&self, layout: &Layout, claim: &ColumnClaim) -> Result<crate::zk::ZkClaim, TwistError> {
        let vars = self.params.column_vars(claim.column) + 1;
        if claim.point.len() != vars {
            return Err(TwistError::Shape);
        }
        let mut point = match claim.column {
            ColumnId::Ra(i) | ColumnId::RaBit(i) => layout.lift_sub(self.addr, &claim.point, i),
            ColumnId::Wa(i) | ColumnId::WaBit(i) => layout.lift_sub(self.addr, &claim.point, self.params.log_k + i),
            ColumnId::Rv => layout.lift(self.rv, &claim.point),
            ColumnId::Wv => layout.lift(self.wv, &claim.point),
            ColumnId::Inc => layout.lift(self.inc, &claim.point),
        };
        point.push(dsig_binfield::BinExt::ZERO);
        let b = vars - 1;
        Ok(crate::zk::ZkClaim { point, value: claim.value, blind: crate::zk::Blinding::Segment { coord: b, span: 0..b } })
    }

    fn bind(&self, t: &mut BinTranscript) {
        let mut bytes = b"zk".to_vec();
        bytes.extend_from_slice(&self.params.descriptor());
        for seg in [self.addr, self.rv, self.wv, self.inc] {
            bytes.extend_from_slice(&(seg.0 as u64).to_le_bytes());
        }
        t.absorb_header(LABEL, &bytes);
    }
}

impl crate::zk::ZkCoProver for TwistZkCo {
    type Proof = dsig_twist::ZkTwistProof;
    type Error = TwistError;

    fn mask_degrees(&self, _layout: &Layout) -> Vec<Vec<usize>> {
        dsig_twist::mask_degrees(&self.params).to_vec()
    }

    fn prove_zk(
        &self,
        table: &crate::zk::ZkBits<'_>,
        masks: &[dsig_binfield::zk_sumcheck::Char2Mask],
        _rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<crate::zk::ZkProved<dsig_twist::ZkTwistProof>, TwistError> {
        let masks: &[dsig_binfield::zk_sumcheck::Char2Mask; 3] = masks.try_into().map_err(|_| TwistError::Shape)?;
        self.bind(t);
        let witness = dsig_twist::ZkWitness { data: self.read(table, false), blind: self.read(table, true) };
        let (proof, claims, queries) = dsig_twist::prove_zk(&self.params, &self.init, &witness, masks, t)?;
        let claims = claims.iter().map(|c| self.lift(table.layout, c)).collect::<Result<_, _>>()?;
        Ok((proof, claims, queries.to_vec()))
    }
}

impl crate::zk::ZkCoVerifier for TwistZkCo {
    type Proof = dsig_twist::ZkTwistProof;
    type Error = TwistError;

    fn mask_degrees(&self, _layout: &Layout) -> Vec<Vec<usize>> {
        dsig_twist::mask_degrees(&self.params).to_vec()
    }

    fn verify_zk(
        &self,
        layout: &Layout,
        proof: &dsig_twist::ZkTwistProof,
        t: &mut BinTranscript,
    ) -> Result<(Vec<crate::zk::ZkClaim>, Vec<dsig_binfield::zk_sumcheck::MaskQueries>), TwistError> {
        self.bind(t);
        let (claims, queries) = dsig_twist::verify_zk(&self.params, &self.init, proof, t)?;
        let claims = claims.iter().map(|c| self.lift(layout, c)).collect::<Result<_, _>>()?;
        Ok((claims, queries.to_vec()))
    }
}

// ------------------------------------------------------------------------------------------------
// Zero-knowledge committed `umem` continuation chaining (`Init_Commit -> Final_Commit`)
// ------------------------------------------------------------------------------------------------

/// Proof emitted by [`UmemTwistZk`] on a hiding slab: the Twist continuation proof plus the
/// verifier-checked boundary claims against `init_root` (when `Init::Committed`) and `final_root`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UmemTwistSlabProof {
    pub twist: dsig_twist::ZkContinuationProof,
    pub final_root: dsig_twist::UmemRoot,
    pub init_claim: Option<dsig_twist::BoundaryClaim>,
    pub final_claim: dsig_twist::BoundaryClaim,
}

/// Zero-knowledge `umem` Twist continuation coprocessor on [`crate::zk::ZkSlabProver`] /
/// [`crate::zk::ZkSlabVerifier`].
///
/// Chains `Turn 1.final_root == Turn 2.init_root` with `O(log K)` verifier time, full
/// zero-knowledge memory privacy, and zero in-circuit boundary hashing.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UmemTwistZk {
    pub inner: TwistZkCo,
    pub final_root: dsig_twist::UmemRoot,
    /// Prover-only blinded `(init, final)` memory witness (`None` on verifier instances).
    pub boundary_witness: Option<dsig_twist::ZkBoundaryWitness>,
}

impl UmemTwistZk {
    /// Prover instance binding `init` (`Zero`, `Image`, or `Init::Committed(init_root)`) to
    /// `final_root` with blinded boundary witness `boundary_witness`.
    pub fn for_prover(
        layout: &Layout,
        prefix: &str,
        params: TwistParams,
        init: Init,
        final_root: dsig_twist::UmemRoot,
        boundary_witness: dsig_twist::ZkBoundaryWitness,
    ) -> Result<Self, TwistError> {
        let inner = TwistZkCo::new(layout, prefix, params, init)?;
        Ok(Self { inner, final_root, boundary_witness: Some(boundary_witness) })
    }

    /// Verifier instance binding `init` to `final_root` (requires no cleartext memory when
    /// `Init::Committed`).
    pub fn for_verifier(
        layout: &Layout,
        prefix: &str,
        params: TwistParams,
        init: Init,
        final_root: dsig_twist::UmemRoot,
    ) -> Result<Self, TwistError> {
        let inner = TwistZkCo::new(layout, prefix, params, init)?;
        Ok(Self { inner, final_root, boundary_witness: None })
    }

    /// The `(init_root, final_root)` boundary when `init` is `Init::Committed`.
    pub fn boundary(&self) -> Option<dsig_twist::UmemBoundary> {
        match self.inner.init {
            Init::Committed(init_root) => Some(dsig_twist::UmemBoundary { init_root, final_root: self.final_root }),
            _ => None,
        }
    }

    pub fn fill(&self, layout: &Layout, trace: &TwistWitness, words: &mut [u64], rng: &mut XofRng) -> Result<(), TwistError> {
        self.inner.fill(layout, trace, words, rng)
    }

    pub fn position(&self, layout: &Layout, column: ColumnId, cycle: usize, bit: usize, b: bool) -> usize {
        self.inner.position(layout, column, cycle, bit, b)
    }

    fn bind(&self, t: &mut BinTranscript) {
        let mut bytes = b"umem-zk".to_vec();
        bytes.extend_from_slice(&self.inner.params.descriptor());
        for seg in [self.inner.addr, self.inner.rv, self.inner.wv, self.inner.inc] {
            bytes.extend_from_slice(&(seg.0 as u64).to_le_bytes());
        }
        bytes.extend_from_slice(&self.final_root.to_bytes());
        t.absorb_header(LABEL, &bytes);
    }
}

impl crate::zk::ZkCoProver for UmemTwistZk {
    type Proof = UmemTwistSlabProof;
    type Error = TwistError;

    fn mask_degrees(&self, _layout: &Layout) -> Vec<Vec<usize>> {
        dsig_twist::mask_degrees(&self.inner.params).to_vec()
    }

    fn prove_zk(
        &self,
        table: &crate::zk::ZkBits<'_>,
        masks: &[dsig_binfield::zk_sumcheck::Char2Mask],
        _rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<crate::zk::ZkProved<UmemTwistSlabProof>, TwistError> {
        let masks: &[dsig_binfield::zk_sumcheck::Char2Mask; 3] = masks.try_into().map_err(|_| TwistError::Shape)?;
        let bw = self.boundary_witness.as_ref().ok_or(TwistError::Shape)?;
        self.bind(t);
        let witness = dsig_twist::ZkWitness { data: self.inner.read(table, false), blind: self.inner.read(table, true) };
        let (twist, trace_claims, bclaims, queries) =
            dsig_twist::prove_zk_continuation(&self.inner.params, &self.inner.init, self.final_root, &witness, bw, masks, t)?;
        let claims = trace_claims.iter().map(|c| self.inner.lift(table.layout, c)).collect::<Result<_, _>>()?;
        let proof = UmemTwistSlabProof {
            twist,
            final_root: self.final_root,
            init_claim: bclaims.init,
            final_claim: bclaims.final_mem,
        };
        Ok((proof, claims, queries.to_vec()))
    }
}

impl crate::zk::ZkCoVerifier for UmemTwistZk {
    type Proof = UmemTwistSlabProof;
    type Error = TwistError;

    fn mask_degrees(&self, _layout: &Layout) -> Vec<Vec<usize>> {
        dsig_twist::mask_degrees(&self.inner.params).to_vec()
    }

    fn verify_zk(
        &self,
        layout: &Layout,
        proof: &UmemTwistSlabProof,
        t: &mut BinTranscript,
    ) -> Result<(Vec<crate::zk::ZkClaim>, Vec<dsig_binfield::zk_sumcheck::MaskQueries>), TwistError> {
        if proof.final_root != self.final_root {
            return Err(TwistError::Shape);
        }
        self.bind(t);
        let (trace_claims, bclaims, queries) =
            dsig_twist::verify_zk_continuation(&self.inner.params, &self.inner.init, self.final_root, &proof.twist, t)?;
        if proof.init_claim != bclaims.init || proof.final_claim != bclaims.final_mem {
            return Err(TwistError::Shape);
        }
        let claims = trace_claims.iter().map(|c| self.inner.lift(layout, c)).collect::<Result<_, _>>()?;
        Ok((claims, queries.to_vec()))
    }
}

/// One zero-knowledge `ZkSlab` turn proved with [`UmemTwistZk`] between committed `boundary` roots.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UmemTurnProof {
    pub boundary: dsig_twist::UmemBoundary,
    pub twist: UmemTwistSlabProof,
    pub opening: crate::zk::ZkSlabOpening,
}

/// A multi-turn zero-knowledge `umem` continuation chain (`R_0 -> R_1 -> ... -> R_S`) where every
/// adjacent pair satisfies `turns[i].boundary.final_root == turns[i + 1].boundary.init_root`, and
/// every boundary root `R_s` is opened at most once via hiding `ZkBaseFold` (`O(log K)` verifier).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UmemChainProof {
    pub roots: Vec<dsig_twist::UmemRoot>,
    pub turns: Vec<UmemTurnProof>,
    pub boundary_openings: Vec<dsig_binfield::zk_basefold::ZkBaseFoldProof>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum UmemChainError {
    Shape,
    BoundaryLinkMismatch { turn: usize },
    Twist(TwistError),
    Umem(dsig_twist::UmemError),
    Slab(String),
}

impl From<TwistError> for UmemChainError {
    fn from(e: TwistError) -> Self {
        Self::Twist(e)
    }
}

impl From<dsig_twist::UmemError> for UmemChainError {
    fn from(e: dsig_twist::UmemError) -> Self {
        Self::Umem(e)
    }
}

fn turn_transcript(turn_idx: usize, boundary: &dsig_twist::UmemBoundary) -> BinTranscript {
    let mut t = BinTranscript::new(b"dsig-slab/umem-twist-turn/v1");
    t.absorb_word(b"turn-idx", turn_idx as u64);
    boundary.absorb(&mut t);
    t
}

fn boundary_opening_transcript(root_idx: usize, root: dsig_twist::UmemRoot) -> BinTranscript {
    let mut t = BinTranscript::new(b"dsig-slab/umem-boundary-open/v1");
    t.absorb_word(b"root-idx", root_idx as u64);
    // The root's tag byte and digest in one message, a header string until the flip, which
    // absorbs the tag as one word and the digest as six (wire.md 9.5).
    t.absorb_header(b"root", &root.to_bytes());
    t
}

/// Prove one standalone `ZkSlab` turn of a `umem` continuation between `init_state` and `final_state`.
///
/// Leaves both `init_state` and `final_state` unconsumed so a suspended turn can wait for an
/// external tool call (e.g. `zkML` or `zkTLS`) and resume Turn 2 from `final_state` before
/// discharging each boundary root in ONE hiding `open_umem_basefold` opening.
#[allow(clippy::too_many_arguments)]
pub fn prove_umem_turn(
    layout: &Layout,
    prefix: &str,
    params: &TwistParams,
    turn_idx: usize,
    trace: &TwistWitness,
    init_state: &dsig_twist::UmemBaseFoldState,
    final_state: &dsig_twist::UmemBaseFoldState,
    profile: dsig_binfield::zk_ligero::BinZkProfile,
    mode: crate::zk::ZkPcsMode,
    rng: &mut XofRng,
) -> Result<UmemTurnProof, UmemChainError> {
    let boundary = dsig_twist::UmemBoundary { init_root: init_state.root(), final_root: final_state.root() };
    let bw = dsig_twist::ZkBoundaryWitness {
        init_data: init_state.memory().data.clone(),
        init_blind: init_state.memory().blind.clone(),
        final_data: final_state.memory().data.clone(),
        final_blind: final_state.memory().blind.clone(),
    };
    let co = UmemTwistZk::for_prover(
        layout,
        prefix,
        params.clone(),
        Init::Committed(boundary.init_root),
        boundary.final_root,
        bw,
    )?;
    let mut words = vec![0u64; layout.words()];
    co.fill(layout, trace, &mut words, rng)?;
    let shapes = vec![crate::zk::ZkCoProver::mask_degrees(&co, layout)];
    let mut t = turn_transcript(turn_idx, &boundary);
    let mut prover = crate::zk::ZkSlabProver::commit_with_mode(
        layout.clone(),
        &words,
        &shapes,
        &boundary.to_bytes(),
        profile,
        mode,
        rng,
        &mut t,
    )
    .map_err(|e| UmemChainError::Slab(format!("{e:?}")))?;
    let twist = prover.run(&co, rng, &mut t).map_err(|e| UmemChainError::Slab(format!("{e:?}")))?;
    let opening = prover.open_slab(&mut t).map_err(|e| UmemChainError::Slab(format!("{e:?}")))?;
    Ok(UmemTurnProof { boundary, twist, opening })
}

/// Verify one `ZkSlab` turn of a `umem` continuation against its stated [`dsig_twist::UmemBoundary`].
///
/// The boundary claims (`turn.twist.init_claim`, `turn.twist.final_claim`) must still be discharged
/// against `boundary.init_root` and `boundary.final_root` (see [`verify_umem_chain`]).
pub fn verify_umem_turn(
    layout: &Layout,
    prefix: &str,
    params: &TwistParams,
    turn_idx: usize,
    turn: &UmemTurnProof,
    profile: dsig_binfield::zk_ligero::BinZkProfile,
    mode: crate::zk::ZkPcsMode,
) -> Result<(), UmemChainError> {
    let co = UmemTwistZk::for_verifier(
        layout,
        prefix,
        params.clone(),
        Init::Committed(turn.boundary.init_root),
        turn.boundary.final_root,
    )?;
    let shapes = vec![crate::zk::ZkCoVerifier::mask_degrees(&co, layout)];
    let mut t = turn_transcript(turn_idx, &turn.boundary);
    let mut verifier = crate::zk::ZkSlabVerifier::new_with_mode(
        layout.clone(),
        &shapes,
        &turn.opening,
        &turn.boundary.to_bytes(),
        profile,
        mode,
        &mut t,
    )
    .map_err(|e| UmemChainError::Slab(format!("{e:?}")))?;
    verifier.run(&co, &turn.twist, &mut t).map_err(|e| UmemChainError::Slab(format!("{e:?}")))?;
    verifier.finish_slab(&turn.opening, &mut t).map_err(|e| UmemChainError::Slab(format!("{e:?}")))
}

/// Prove a complete multi-turn `umem` continuation chain over `(init_mem, turn_traces, post_mems)`
/// (`post_mems.len() == turn_traces.len() >= 1`), chaining `Turn i.final_root == Turn (i+1).init_root`
/// with one hiding `ZkBaseFold` opening per committed memory snapshot.
#[allow(clippy::too_many_arguments)]
pub fn prove_umem_chain(
    layout: &Layout,
    prefix: &str,
    params: &TwistParams,
    init_mem: Vec<u64>,
    turn_traces: &[TwistWitness],
    post_mems: Vec<Vec<u64>>,
    profile: dsig_binfield::zk_ligero::BinZkProfile,
    mode: crate::zk::ZkPcsMode,
    rng: &mut XofRng,
) -> Result<UmemChainProof, UmemChainError> {
    let n_turns = turn_traces.len();
    if n_turns == 0 || post_mems.len() != n_turns {
        return Err(UmemChainError::Shape);
    }
    let mut states = Vec::with_capacity(n_turns + 1);
    let mut roots = Vec::with_capacity(n_turns + 1);
    let (r0, st0) = dsig_twist::commit_umem_basefold(params.log_k, init_mem, profile, rng)?;
    roots.push(r0);
    states.push(st0);
    for mem in post_mems {
        let (r, st) = dsig_twist::commit_umem_basefold(params.log_k, mem, profile, rng)?;
        roots.push(r);
        states.push(st);
    }
    let mut turns = Vec::with_capacity(n_turns);
    for s in 0..n_turns {
        let turn = prove_umem_turn(layout, prefix, params, s, &turn_traces[s], &states[s], &states[s + 1], profile, mode, rng)?;
        turns.push(turn);
    }
    let mut boundary_openings = Vec::with_capacity(n_turns + 1);
    for (s, st) in states.into_iter().enumerate() {
        let mut claims = Vec::with_capacity(2);
        if s > 0 {
            claims.push(turns[s - 1].twist.final_claim.clone());
        }
        if s < n_turns {
            claims.push(turns[s].twist.init_claim.clone().ok_or(UmemChainError::Shape)?);
        }
        let mut t = boundary_opening_transcript(s, roots[s]);
        boundary_openings.push(dsig_twist::open_umem_basefold(st, &claims, &mut t)?);
    }
    Ok(UmemChainProof { roots, turns, boundary_openings })
}

/// Verify a complete multi-turn `umem` continuation chain in `O(S * log K)` boundary time with
/// zero in-circuit boundary hashing.
pub fn verify_umem_chain(
    layout: &Layout,
    prefix: &str,
    params: &TwistParams,
    proof: &UmemChainProof,
    profile: dsig_binfield::zk_ligero::BinZkProfile,
    mode: crate::zk::ZkPcsMode,
) -> Result<(), UmemChainError> {
    let n_turns = proof.turns.len();
    if n_turns == 0 || proof.roots.len() != n_turns + 1 || proof.boundary_openings.len() != n_turns + 1 {
        return Err(UmemChainError::Shape);
    }
    for s in 0..n_turns {
        let b = proof.turns[s].boundary;
        if b.init_root != proof.roots[s] || b.final_root != proof.roots[s + 1] {
            return Err(UmemChainError::BoundaryLinkMismatch { turn: s });
        }
        verify_umem_turn(layout, prefix, params, s, &proof.turns[s], profile, mode)?;
    }
    for s in 0..=n_turns {
        let mut claims = Vec::with_capacity(2);
        if s > 0 {
            claims.push(proof.turns[s - 1].twist.final_claim.clone());
        }
        if s < n_turns {
            claims.push(proof.turns[s].twist.init_claim.clone().ok_or(UmemChainError::Shape)?);
        }
        let mut t = boundary_opening_transcript(s, proof.roots[s]);
        dsig_twist::verify_umem_basefold(
            params.log_k,
            proof.roots[s],
            &claims,
            &proof.boundary_openings[s],
            profile,
            &mut t,
        )?;
    }
    Ok(())
}
