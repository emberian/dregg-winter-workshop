//! Shared Keccak and canopy reductions for two to four verifier tables.
//! Only the joint transcript changes. A sealed child's own transcript,
//! key, and compiled verifier are untouched.
use super::*;
use crate::circuit_layout::{STEP_CANOPY_LOG_K, STEP_CANOPY_LOG_N, STEP_CANOPY_VAL_BITS};
use dsig_keccak_gkr::{Boundary, BoundaryClaim, Variant, WORDS_PER_STATE};
use dsig_slab::word_ops::ShiftOp;
use dsig_slab::{SelfShoutCo, ShoutDigitBase};

pub(super) const LABEL: &[u8] = b"dsig-sheetpan/packed-dag/v1";
pub(super) const MAGIC: &[u8; 4] = b"SDG2";
const KECCAK: &[u8] = b"dsig-sheetpan/packed-keccak/v1";
const OLD_SHIFT: u8 = 36;
const SHIFT: u8 = 40;
const VIEWS: usize = 4;

pub(super) struct Shared<'a> {
    vk: &'a StepVk,
    bits: usize,
    lookup: SelfShoutCo,
    packed: Layout,
}

fn packed_lookup(bits: usize) -> Result<(Layout, SelfShoutCo), StepError> {
    // A full new base-four digit in the address, even for two seals.
    // For a pair the two arenas repeat in the upper half, so the
    // unused high address coordinate evaluates a constant polynomial.
    let k = STEP_CANOPY_LOG_K + 2;
    let n = STEP_CANOPY_LOG_N + bits;
    let v = STEP_CANOPY_VAL_BITS;
    let base = ShoutDigitBase::Base4;
    let packed = Layout::new(&[
        ("arena", SelfShoutCo::arena_vars(k, v)),
        ("queries", SelfShoutCo::query_vars(k, n, v, base)),
    ])
    .map_err(|_| StepError::Codec)?;
    let lookup = SelfShoutCo::new(&packed, "arena", "queries", k, n, v, base)
        .map_err(|_| StepError::Codec)?;
    Ok((packed, lookup))
}

impl<'a> Shared<'a> {
    pub(super) fn new(vk: &'a StepVk, count: usize) -> Result<Self, StepError> {
        if !(2..=VIEWS).contains(&count) {
            return Err(StepError::BadStatement(
                "packed graph requires two to four seals",
            ));
        }
        let bits = count.next_power_of_two().trailing_zeros() as usize;
        let (packed, lookup) = packed_lookup(bits)?;
        if packed.segment(lookup.arena_seg).vars != vk.layout.segment(vk.segs.canopy).vars + 2
            || vk.layout.word_range(vk.segs.keccak).len()
                != 2 * STEP_KECCAK_INSTANCES * WORDS_PER_STATE
        {
            return Err(StepError::BadStatement("changed packed verifier layout"));
        }
        if packed.segment(lookup.query_seg).vars != vk.layout.segment(vk.segs.canopy_q).vars + bits
        {
            return Err(StepError::BadStatement("changed canopy query layout"));
        }
        Ok(Self {
            vk,
            bits,
            lookup,
            packed,
        })
    }

    /// Constrain packed addresses in the outer proof, including the row
    /// namespace. The original verification key still governs the child.
    pub(super) fn register(view: &mut View<'_>) -> Result<(), StepError> {
        let mut rows = Vec::with_capacity(17);
        for region in &mut view.spec.word_regions {
            if region.seg != view.vk.segs.canopy_q {
                continue;
            }
            for row in &mut region.rows {
                let [term] = &mut row.c.terms[..] else {
                    return Err(StepError::Codec);
                };
                if term.op != ShiftOp::Srl(OLD_SHIFT) {
                    return Err(StepError::Codec);
                }
                rows.push((term, &mut row.c.constant));
            }
        }
        if rows.len() != 17 {
            return Err(StepError::BadStatement("unexpected canopy address rules"));
        }
        for (term, constant) in rows {
            term.op = ShiftOp::Srl(SHIFT);
            *constant ^= (view.index as u64) << STEP_CANOPY_LOG_K;
        }
        Ok(())
    }

    /// Place the extra one-hot digit and move the existing address up
    /// four bits. Value words and the original nine digits stay put.
    pub(super) fn populate(&self, words: &mut Vec<u64>, count: usize) {
        let width = self.vk.layout.words();
        while words.len() < width * (1 << self.bits) {
            words.extend_from_within(..width);
        }
        let q = self.vk.layout.word_range(self.vk.segs.canopy_q);
        for (i, view) in words.chunks_exact_mut(width).enumerate() {
            let index = if i < count { i } else { 0 };
            for row in view[q.clone()].chunks_exact_mut(2) {
                let old = row[1];
                let addr = (old >> OLD_SHIFT) | ((index as u64) << STEP_CANOPY_LOG_K);
                row[1] = (old & ((1 << OLD_SHIFT) - 1))
                    | (1 << (OLD_SHIFT as usize + index))
                    | (addr << SHIFT);
            }
        }
    }

    fn tables(&self, table: &Bits<'_>) -> Vec<u64> {
        let local = &self.vk.layout;
        let mut words = vec![0; self.packed.words()];
        for (src, dst) in [
            (self.vk.segs.canopy, self.lookup.arena_seg),
            (self.vk.segs.canopy_q, self.lookup.query_seg),
        ] {
            let range = local.word_range(src);
            for (k, out) in words[self.packed.word_range(dst)]
                .chunks_exact_mut(range.len())
                .enumerate()
            {
                let start = (k % (1 << self.bits)) * local.words() + range.start;
                out.copy_from_slice(&table.words[start..start + range.len()]);
            }
        }
        words
    }

    fn keccak(&self, boundary: Vec<BoundaryClaim>) -> Result<Vec<Claim>, String> {
        let layout = &self.vk.layout;
        let seg = self.vk.segs.keccak;
        let vars = layout.segment(seg).vars - 1;
        boundary
            .into_iter()
            .map(|c| {
                if c.point.len() != vars + self.bits {
                    return Err("wrong shared GKR width".into());
                }
                let mut z = c.point;
                let selector = z.split_off(vars);
                z.push(match c.table {
                    Boundary::Input => BinExt::ZERO,
                    Boundary::Output => BinExt::ONE,
                    Boundary::Midpoint => return Err("unexpected midpoint".into()),
                });
                let mut point = layout.lift(seg, &z);
                point.extend(selector);
                Ok((point, c.value))
            })
            .collect()
    }

    fn canopy(&self, claims: Vec<Claim>) -> Result<Vec<Claim>, String> {
        if claims.len() != 2 {
            return Err("wrong shared lookup claim count".into());
        }
        let layout = &self.vk.layout;
        claims
            .into_iter()
            .zip([self.vk.segs.canopy, self.vk.segs.canopy_q])
            .map(|((z, v), seg)| {
                let vars = layout.segment(seg).vars;
                // SelfShout lifts both claims into the entire packed
                // table, including the segment selectors above the view.
                if z.len() != self.packed.bit_vars() || z.len() < vars + self.bits {
                    return Err("wrong shared lookup width".into());
                }
                let mut point = layout.lift(seg, &z[..vars]);
                point.extend_from_slice(&z[vars..vars + self.bits]);
                Ok((point, v))
            })
            .collect()
    }
}

impl CoProver for Shared<'_> {
    type Proof = (GkrProof, SelfShoutProof);
    type Error = String;
    fn prove(
        &self,
        table: &Bits<'_>,
        rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<(Self::Proof, Vec<Claim>), String> {
        let local = &self.vk.layout;
        let k = local.word_range(self.vk.segs.keccak);
        let mut states = Vec::with_capacity(STEP_KECCAK_INSTANCES << self.bits);
        for row in table.words.chunks_exact(local.words()) {
            states.extend(
                row[k.clone()]
                    .chunks_exact(WORDS_PER_STATE)
                    .take(STEP_KECCAK_INSTANCES)
                    .map(|s| core::array::from_fn(|i| s[i])),
            );
        }
        let (bounds, proof) = dsig_keccak_gkr::prove(Variant::TurboShake12, KECCAK, &states, t);
        let mut claims = self.keccak(bounds.claims)?;
        let words = self.tables(table);
        let (look, lc) = self
            .lookup
            .prove(
                &Bits {
                    layout: &self.packed,
                    words: &words,
                },
                rng,
                t,
            )
            .map_err(reason)?;
        claims.extend(self.canopy(lc)?);
        Ok(((proof, look), claims))
    }
}

impl CoVerifier for Shared<'_> {
    type Proof = (GkrProof, SelfShoutProof);
    type Error = String;
    fn verify(
        &self,
        _: &Layout,
        (proof, look): &Self::Proof,
        t: &mut BinTranscript,
    ) -> Result<Vec<Claim>, String> {
        let boundary = dsig_keccak_gkr::verify(
            Variant::TurboShake12,
            STEP_KECCAK_INSTANCES << self.bits,
            KECCAK,
            proof,
            t,
        )
        .map_err(reason)?;
        let mut claims = self.keccak(boundary)?;
        claims.extend(self.canopy(self.lookup.verify(&self.packed, look, t).map_err(reason)?)?);
        Ok(claims)
    }
}

/// Once the global boundary claims have entered Slab, each view
/// contributes only its local constraint reduction.
pub(super) struct Local<'a>(pub(super) &'a View<'a>);
impl CoProver for Local<'_> {
    type Proof = UnifiedStepProof;
    type Error = String;
    fn prove(
        &self,
        table: &Bits<'_>,
        rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<(Self::Proof, Vec<Claim>), String> {
        let view = self.0;
        let layout = &view.vk.layout;
        let start = view.index * layout.words();
        let local = Bits {
            layout,
            words: &table.words[start..start + layout.words()],
        };
        let (proof, claims) = view.unified(&[]).prove(&local, rng, t).map_err(reason)?;
        Ok((proof, view.lift(table.layout, claims)))
    }
}
impl CoVerifier for Local<'_> {
    type Proof = UnifiedStepProof;
    type Error = String;
    fn verify(
        &self,
        layout: &Layout,
        proof: &Self::Proof,
        t: &mut BinTranscript,
    ) -> Result<Vec<Claim>, String> {
        let view = self.0;
        let claims = view
            .unified(&[])
            .verify(&view.vk.layout, proof, t)
            .map_err(reason)?;
        Ok(view.lift(layout, claims))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn packed_digit_is_one_hot_and_bound_to_the_numeric_view() {
        let (layout, lookup) = packed_lookup(1).unwrap();
        let mut words = vec![0; layout.words()];
        let n = 1 << STEP_CANOPY_LOG_N;
        let queries: Vec<_> = (0..2 * n)
            .map(|i| ((i / n) << STEP_CANOPY_LOG_K, 0))
            .collect();
        lookup.fill_queries(&layout, &queries, &mut words);
        // Equal values everywhere. Only the digit equations can reject
        // a mismatched indicator. Keep the numeric address at view 1.
        let col = lookup.indicator_bit_position(&layout, n, STEP_CANOPY_LOG_K / 2, 0);
        assert_eq!(col % 64, OLD_SHIFT as usize);
        assert_eq!(lookup.addr_bit_position(&layout, n, 0), col + 4);
        let mut rng = XofRng::from_seed([31; 32]);
        for digit in [2, 0, 3, 1, 7] {
            let w = &mut words[col / 64];
            *w = (*w & !(15 << OLD_SHIFT)) | (digit << OLD_SHIFT);
            let transcript = || BinTranscript::new(b"packed-lookup-test");
            let bits = Bits {
                layout: &layout,
                words: &words,
            };
            let (proof, claims) = lookup.prove(&bits, &mut rng, &mut transcript()).unwrap();
            let result = lookup.verify(&layout, &proof, &mut transcript());
            if digit == 2 {
                assert_eq!(result.unwrap(), claims);
            } else {
                assert_eq!(result, Err(dsig_slab::SelfShoutError::OneHotFinal));
            }
        }
    }
}
