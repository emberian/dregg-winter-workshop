// SPDX-License-Identifier: AGPL-3.0-or-later
//! Aligned witness segments (Magnetar §5.3, Dsig.Compiler.VirtualMosaic).
//!
//! Run the row argument on the logical table. Commit only the packed direct
//! segments. A successful split still owes every owner claim: route the direct
//! ones to the slab opening and consume the others with their registered owners.
//! The transparent interface exposes segment evaluations, as does the row proof.

use crate::{
    Bits, Claim, CoProver, CoVerifier, Layout, LoadedSlabCircuit, SegId, SimdWordAndCo, SimdWordAndProof, WordSystem,
};
use dsig_binfield::mosaic_gbf2::MosaicSubcubeDesc;
use dsig_binfield::poly::mle_eval_bits;
use dsig_binfield::{BinExt, BinTranscript, ChallengeField};
use dsig_field::rng::XofRng;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Owner {
    Direct = 0,
    Twist = 1,
    Shout = 2,
    Router = 3,
    Padding = 4,
}

/// Consecutive segments in logical word order. The table ID is the list index.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Segment {
    pub words: usize,
    pub owner: Owner,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    Layout,
    Witness,
    Padding,
    Rows,
    Split,
    Owner,
}

#[derive(Clone, Debug)]
pub struct VirtualLayout {
    segments: Vec<Segment>,
    starts: Vec<usize>,
    width: usize,
    lanes: usize,
    logical: Layout,
    packed: Layout,
    desc: MosaicSubcubeDesc,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OwnerClaim<E: ChallengeField = BinExt> {
    pub segment: usize,
    pub owner: Owner,
    /// For direct claims, the lifted point on G. Otherwise, (local column, lane).
    pub claim: Claim<E>,
}

#[must_use = "discharge every owner and open all remaining direct claims"]
#[derive(Debug, PartialEq, Eq)]
pub struct Obligations<E: ChallengeField = BinExt>(pub Vec<OwnerClaim<E>>);

impl<E: ChallengeField> Obligations<E> {
    /// The caller supplies the registered virtual verifiers. They must check
    /// the supplied point and value and return any resulting claims on G.
    pub fn discharge(
        self,
        mut verify: impl FnMut(OwnerClaim<E>) -> Result<Vec<Claim<E>>, Error>,
    ) -> Result<Vec<Claim<E>>, Error> {
        let mut out = Vec::new();
        for item in self.0 {
            if item.owner == Owner::Direct {
                out.push(item.claim);
            } else {
                out.extend(verify(item)?);
            }
        }
        Ok(out)
    }
}

pub struct RowProof {
    pub rows: SimdWordAndProof,
    pub values: Vec<BinExt>,
}

fn log(n: usize) -> usize {
    n.trailing_zeros() as usize
}

impl VirtualLayout {
    pub fn new(segments: Vec<Segment>, lanes: usize) -> Result<Self, Error> {
        if !lanes.is_power_of_two() || segments.len() > u32::MAX as usize {
            return Err(Error::Layout);
        }
        let mut starts = Vec::new();
        let mut width = 0usize;
        let mut specs = Vec::new();
        for (id, s) in segments.iter().enumerate() {
            if !s.words.is_power_of_two() || !width.is_multiple_of(s.words) {
                return Err(Error::Layout);
            }
            starts.push(width);
            width = width.checked_add(s.words).ok_or(Error::Layout)?;
            if s.owner == Owner::Direct {
                specs.push((id as u32, (6 + log(s.words) + log(lanes)) as u32));
            }
        }
        if !width.is_power_of_two() || log(width) + log(lanes) > 24 || specs.is_empty() {
            return Err(Error::Layout);
        }
        let logical = Layout::new(&[("W", 6 + log(width) + log(lanes))]).map_err(|_| Error::Layout)?;
        let mut desc = MosaicSubcubeDesc::pack_layout(&specs);
        let packed = Layout::new(&[("G", desc.total_vars as usize)]).map_err(|_| Error::Layout)?;
        // BinPcs imposes a minimum table size. All extra high coordinates pin to zero.
        desc.total_vars = packed.bit_vars() as u32;
        if !desc.valid() {
            return Err(Error::Layout);
        }
        Ok(Self {
            segments,
            starts,
            width,
            lanes,
            logical,
            packed,
            desc,
        })
    }

    pub fn logical(&self) -> &Layout {
        &self.logical
    }
    pub fn packed(&self) -> &Layout {
        &self.packed
    }
    pub fn descriptor(&self) -> &MosaicSubcubeDesc {
        &self.desc
    }
    pub fn segments(&self) -> &[Segment] {
        &self.segments
    }
    pub fn width(&self) -> usize {
        self.width
    }
    pub fn lanes(&self) -> usize {
        self.lanes
    }

    pub fn owner(&self, word: usize) -> Option<Owner> {
        (word < self.width).then(|| self.segments[self.starts.partition_point(|&start| start <= word) - 1].owner)
    }

    /// Unambiguous public statement suffix. The owner assignment matters even
    /// when two assignments yield the very same packed descriptor.
    pub fn statement(&self) -> Vec<u8> {
        let mut bytes = b"VIRTMOS1".to_vec();
        bytes.extend_from_slice(&(self.lanes as u32).to_le_bytes());
        bytes.extend_from_slice(&(self.segments.len() as u32).to_le_bytes());
        for s in &self.segments {
            bytes.extend_from_slice(&(s.words as u32).to_le_bytes());
            bytes.push(s.owner as u8);
        }
        bytes.extend(self.desc.encode_bytes());
        bytes
    }

    fn check(&self, words: &[u64]) -> Result<(), Error> {
        if words.len() != self.logical.words() {
            return Err(Error::Witness);
        }
        if words[self.lanes * self.width..].iter().any(|&x| x != 0) {
            return Err(Error::Padding);
        }
        for (i, s) in self.segments.iter().enumerate() {
            if s.owner == Owner::Padding && self.column(words, i).any(|x| x != 0) {
                return Err(Error::Padding);
            }
        }
        Ok(())
    }

    fn column<'a>(&self, words: &'a [u64], i: usize) -> impl Iterator<Item = u64> + 'a {
        let start = self.starts[i];
        let end = start + self.segments[i].words;
        words
            .chunks_exact(self.width)
            .take(self.lanes)
            .flat_map(move |lane| lane[start..end].iter().copied())
    }

    /// The only words passed to the PCS. No virtual slot, including one filled
    /// with zero, is allocated in G.
    pub fn pack(&self, words: &[u64]) -> Result<Vec<u64>, Error> {
        self.check(words)?;
        let mut g = vec![0; self.packed.words()];
        for slot in &self.desc.slots {
            let start = slot.base_offset as usize / 64;
            for (dst, src) in g[start..start + slot.size() / 64]
                .iter_mut()
                .zip(self.column(words, slot.table_id as usize))
            {
                *dst = src;
            }
        }
        Ok(g)
    }

    /// Full SLBC witness validation precedes elision, including multiplications,
    /// lookups and public words. Each lane has the same registered circuit.
    pub fn pack_region(&self, circuit: &LoadedSlabCircuit, words: &[u64], public: &[Vec<u64>]) -> Result<Vec<u64>, Error> {
        if public.len() != self.lanes || circuit.num_words().checked_next_power_of_two() != Some(self.width) {
            return Err(Error::Witness);
        }
        self.check(words)?;
        for (lane, io) in words.chunks_exact(self.width).zip(public) {
            let (row, pad) = lane.split_at(circuit.num_words());
            if pad.iter().any(|&x| x != 0) {
                return Err(Error::Padding);
            }
            circuit.check_witness(io, row).map_err(|_| Error::Rows)?;
        }
        self.pack(words)
    }

    fn point<'a, E: ChallengeField>(&self, z: &'a [E]) -> Result<(&'a [E], &'a [E]), Error> {
        let n = 6 + log(self.width) + log(self.lanes);
        if z.len() != self.logical.bit_vars() || z[n..].iter().any(|&x| x != E::ZERO) {
            return Err(Error::Split);
        }
        Ok(z[..n].split_at(6 + log(self.width)))
    }

    fn item<E: ChallengeField>(&self, i: usize, mut z: Vec<E>, y: E) -> Result<OwnerClaim<E>, Error> {
        let owner = self.segments[i].owner;
        if owner == Owner::Direct {
            let slot = self.desc.find_slot(i as u32).ok_or(Error::Layout)?;
            z.extend(slot.suffix_point::<E>(self.desc.total_vars));
        }
        Ok(OwnerClaim {
            segment: i,
            owner,
            claim: (z, y),
        })
    }

    /// Rebase a claim confined to one segment (for instance a router source
    /// word or selector). Reject non-Boolean suffixes instead of rounding.
    pub fn project<E: ChallengeField>(&self, (z, y): Claim<E>) -> Result<OwnerClaim<E>, Error> {
        let (col, lane) = self.point(&z)?;
        for (i, s) in self.segments.iter().enumerate() {
            let k = 6 + log(s.words);
            let suffix = self.starts[i] / s.words;
            if col[k..]
                .iter()
                .enumerate()
                .all(|(b, &x)| x == if (suffix >> b) & 1 == 1 { E::ONE } else { E::ZERO })
            {
                if s.owner == Owner::Padding {
                    return Err(Error::Owner);
                }
                return self.item(i, [&col[..k], lane].concat(), y);
            }
        }
        Err(Error::Split)
    }

    /// Send one evaluation per segment, at its local point. Padding is zero.
    pub fn values<E: ChallengeField>(&self, words: &[u64], z: &[E]) -> Result<Vec<E>, Error> {
        self.check(words)?;
        let (col, lane) = self.point(z)?;
        Ok(self
            .segments
            .iter()
            .enumerate()
            .map(|(i, s)| {
                let k = 6 + log(s.words);
                mle_eval_bits(&self.column(words, i).collect::<Vec<_>>(), &[&col[..k], lane].concat())
            })
            .collect())
    }

    pub fn split<E: ChallengeField>(
        &self,
        claim: &Claim<E>,
        values: &[E],
        t: &mut BinTranscript,
    ) -> Result<Obligations<E>, Error> {
        let (col, lane) = self.point(&claim.0)?;
        if values.len() != self.segments.len() {
            return Err(Error::Split);
        }
        let mut sum = E::ZERO;
        let mut out = Vec::new();
        for (i, (s, &y)) in self.segments.iter().zip(values).enumerate() {
            if s.owner == Owner::Padding {
                if y != E::ZERO {
                    return Err(Error::Padding);
                }
                continue;
            }
            let k = 6 + log(s.words);
            let suffix = self.starts[i] / s.words;
            let weight = col[k..]
                .iter()
                .enumerate()
                .fold(E::ONE, |w, (b, &x)| w * if (suffix >> b) & 1 == 1 { x } else { E::ONE + x });
            sum += weight * y;
            out.push(self.item(i, [&col[..k], lane].concat(), y)?);
        }
        if sum != claim.1 {
            return Err(Error::Split);
        }
        t.absorb_ext(b"virtual-mosaic/values", values);
        Ok(Obligations(out))
    }

    /// Use the existing SIMD row reduction on W, without committing W. The
    /// caller first commits G with the layout statement and the registered key.
    pub fn prove_rows(
        &self,
        system: &WordSystem,
        words: &[u64],
        rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<(RowProof, Obligations), Error> {
        self.check(words)?;
        t.absorb_header(b"virtual-mosaic", &self.statement());
        let co = SimdWordAndCo::new(&self.logical, "W", system, log(self.lanes)).map_err(|_| Error::Rows)?;
        let (rows, claims) = co
            .prove(
                &Bits {
                    layout: &self.logical,
                    words,
                },
                rng,
                t,
            )
            .map_err(|_| Error::Rows)?;
        let [claim] = claims.as_slice() else { return Err(Error::Rows) };
        let values = self.values(words, &claim.0)?;
        let pending = self.split(claim, &values, t)?;
        Ok((RowProof { rows, values }, pending))
    }

    pub fn verify_rows(&self, system: &WordSystem, proof: &RowProof, t: &mut BinTranscript) -> Result<Obligations, Error> {
        t.absorb_header(b"virtual-mosaic", &self.statement());
        let co = SimdWordAndCo::new(&self.logical, "W", system, log(self.lanes)).map_err(|_| Error::Rows)?;
        let claims = co.verify(&self.logical, &proof.rows, t).map_err(|_| Error::Rows)?;
        let [claim] = claims.as_slice() else { return Err(Error::Rows) };
        self.split(claim, &proof.values, t)
    }

    pub fn host(&self) -> crate::twist::one_hot::LaneHost {
        crate::twist::one_hot::LaneHost {
            seg: SegId(0),
            word_vars: log(self.width),
            lane_vars: log(self.lanes),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{BinaryRouterCo, Routing, Selector, ShiftKind, SlabProver, SlabVerifier};
    use dsig_binfield::{BinTarget, Destination};

    fn seg(words: usize, owner: Owner) -> Segment {
        Segment { words, owner }
    }

    // Two real SLBC AND rows read all four virtual outputs.
    fn circuit() -> LoadedSlabCircuit {
        let mut bytes = b"SLBC".to_vec();
        for n in [1u32, 8, 0, 2, 0, 0, 0] {
            bytes.extend(n.to_le_bytes());
        }
        for w in [4u32, 6, 2, 5, 7, 3] {
            bytes.extend(0u64.to_le_bytes());
            bytes.extend(1u32.to_le_bytes());
            bytes.extend(w.to_le_bytes());
            bytes.extend([0, 0]);
        }
        LoadedSlabCircuit::from_slbc_bytes(&bytes).unwrap()
    }

    fn fixture() -> (VirtualLayout, BinaryRouterCo, Vec<u64>) {
        let l = VirtualLayout::new(
            vec![
                seg(4, Owner::Direct),
                seg(2, Owner::Twist),
                seg(1, Owner::Shout),
                seg(1, Owner::Router),
            ],
            64,
        )
        .unwrap();
        let co = BinaryRouterCo::new(
            l.logical(),
            l.host(),
            Routing::Shift32,
            7,
            vec![0],
            vec![Selector::OneHot { at: 64, vars: 4 }, Selector::OneHot { at: 80, vars: 3 }],
        )
        .unwrap();
        let mut words = vec![0; l.logical().words()];
        for (i, row) in words.chunks_exact_mut(8).enumerate() {
            row[0] = 0x80001234 + i as u64;
            co.select(row, Routing::shift32(ShiftKind::ArithmeticRight, i % 32));
            co.solve(row);
            row[4] = (3 * i) as u64;
            row[5] = !row[4];
            row[6] = [0xaa, 0xbb, 0xcc, 0xdd][i % 4];
            row[2] = row[4] & row[6];
            row[3] = row[5] & row[7];
        }
        (l, co, words)
    }

    #[test]
    fn committed_words_and_owner_openings() {
        let (l, co, words) = fixture();
        let c = circuit();
        let public = vec![Vec::new(); l.lanes()];
        let g = l.pack_region(&c, &words, &public).unwrap();
        let full = VirtualLayout::new(vec![seg(8, Owner::Direct)], 64).unwrap();
        let before = full.pack_region(&c, &words, &public).unwrap();
        assert_eq!((before.len(), g.len()), (512, 256));
        assert_eq!(
            g,
            words.chunks_exact(8).flat_map(|r| r[..4].iter().copied()).collect::<Vec<_>>()
        );
        let mut changed = words.clone();
        changed[4] ^= 2;
        assert_eq!(l.pack(&changed).unwrap(), g);
        assert!(l.pack_region(&c, &changed, &public).is_err());

        let (target, dest) = (BinTarget::Everyday80, Destination::Offchain);
        let tx = || BinTranscript::new(b"virtual-slab");
        let mut t = tx();
        let mut sp = SlabProver::commit(l.packed().clone(), g, target, dest, &l.statement(), &mut t).unwrap();
        assert_eq!(sp.committed_words().len(), 256);
        let (rows, pending) = l
            .prove_rows(c.word_system(), &words, &mut XofRng::from_seed([42; 32]), &mut t)
            .unwrap();
        let direct = |claims: Vec<Claim>| -> Result<Vec<Claim>, Error> {
            claims
                .into_iter()
                .map(|claim| {
                    let item = l.project(claim)?;
                    if item.owner != Owner::Direct {
                        return Err(Error::Owner);
                    }
                    Ok(item.claim)
                })
                .collect()
        };
        let mut router = None;
        let claims = pending
            .discharge(|item| {
                if item.owner != Owner::Router {
                    return Ok(vec![]);
                }
                let (proof, inputs) = co
                    .prove_at(
                        &Bits {
                            layout: l.logical(),
                            words: &words,
                        },
                        &item.claim,
                        &mut t,
                    )
                    .unwrap();
                router = Some(proof);
                direct(inputs)
            })
            .unwrap();
        sp.push_claims(claims, &mut t).unwrap();
        let opening = sp.open(&mut t).unwrap();
        let mut t = tx();
        let mut sv =
            SlabVerifier::new(l.packed().clone(), &opening.commitment, target, dest, &l.statement(), &mut t).unwrap();
        let pending = l.verify_rows(c.word_system(), &rows, &mut t).unwrap();
        // The memory and ROM reads in this fixture are public. Recompute
        // independently so that the verifier never reads the private witness.
        let claims = pending
            .discharge(|item| {
                let values: Vec<u64> = match item.owner {
                    Owner::Router => {
                        return direct(
                            co.verify_at(l.logical(), &item.claim, router.as_ref().unwrap(), &mut t)
                                .unwrap(),
                        );
                    }
                    Owner::Shout => (0..64).map(|i| [0xaa, 0xbb, 0xcc, 0xdd][i % 4]).collect(),
                    Owner::Twist => (0..64u64).flat_map(|i| [3 * i, !(3 * i)]).collect(),
                    _ => return Err(Error::Owner),
                };
                if mle_eval_bits(&values, &item.claim.0) != item.claim.1 {
                    return Err(Error::Owner);
                }
                Ok(Vec::new())
            })
            .unwrap();
        // Keep the same row and owner transcripts, but drop the last
        // routed input before opening G. The full proof must no longer verify.
        let mut omit = SlabVerifier::new(
            l.packed().clone(),
            &opening.commitment,
            target,
            dest,
            &l.statement(),
            &mut tx(),
        )
        .unwrap();
        let mut shortened = t.clone();
        assert!(claims.len() > 1);
        omit.push_claims(claims[..claims.len() - 1].iter().cloned(), &mut shortened)
            .unwrap();
        assert!(omit.finish(&opening, &mut shortened).is_err());
        sv.push_claims(claims, &mut t).unwrap();
        sv.finish(&opening, &mut t).unwrap();
    }

    #[test]
    fn split_rejects_misalignment_wrong_values_and_nonzero_padding() {
        assert!(VirtualLayout::new(vec![seg(1, Owner::Direct), seg(2, Owner::Twist), seg(1, Owner::Direct)], 64).is_err());
        let l = VirtualLayout::new(vec![seg(1, Owner::Direct), seg(1, Owner::Padding), seg(2, Owner::Direct)], 64).unwrap();
        let mut words = vec![1; l.logical().words()];
        assert_eq!(l.pack(&words), Err(Error::Padding));
        words.chunks_exact_mut(4).for_each(|r| r[1] = 0);
        let g = l.pack(&words).unwrap();
        let mut t = BinTranscript::new(b"split");
        let z = t.challenge_fields::<BinExt>(l.logical().bit_vars());
        let mut v = l.values(&words, &z).unwrap();
        let claim = (z.clone(), mle_eval_bits(&words, &z));
        assert!(l.project(claim.clone()).is_err());
        for item in l.split(&claim, &v, &mut t).unwrap().0 {
            assert_eq!(mle_eval_bits(&g, &item.claim.0), item.claim.1);
        }
        v[0] += BinExt::ONE;
        assert_eq!(l.split(&claim, &v, &mut t), Err(Error::Split));
        v[1] += BinExt::ONE;
        assert_eq!(l.split(&claim, &v, &mut t), Err(Error::Padding));
    }
}
