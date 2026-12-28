//! Register two compact verifiers with a common *message* schedule.
//! This never identifies their digests, pin locations, or matrix queries.
//! Normalize before hashing the keys and deriving any witness challenges.
use crate::fft_gkr::Radix4FftGkrSpec;
use crate::structured::{RowBinExtRegion as Ext, StructWordRegion as Word};
use crate::unified::UnifiedStepSpec as Spec;
use dsig_slab::{Layout, SegId};
use std::cmp::Reverse;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Shape {
    word: Vec<usize>,
    ext: Vec<usize>,
    links: [usize; 3],
    pins: usize,
    fft: Option<Radix4FftGkrSpec>,
    transcript: bool,
    squeeze: bool,
    // Existing segment geometries attaining the two tail maxima.
    slots: Axes,
    lanes: Axes,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Axes {
    seg: SegId,
    lane: usize,
    slot: usize,
}

impl Axes {
    fn empty(self) -> Ext {
        let mut reg = Ext::new(self.seg, self.lane, self.slot);
        // Empty rows alone do NOT suffice: canonical padding on a foreign
        // segment could silently introduce constraints on its packed words.
        reg.tail_lane_end = 0;
        reg
    }
}

fn axes(r: &Ext) -> Axes {
    Axes {
        seg: r.seg,
        lane: r.lane_vars,
        slot: r.slot_vars,
    }
}

fn links(s: &Spec) -> [usize; 3] {
    let (r, l, p) = s.link_dims();
    [r, l, p]
}

// Matching sorted widths yields the smallest common order statistics.
// Do not widen every region to the largest table.
fn envelope(mut a: Vec<usize>, mut b: Vec<usize>) -> Vec<usize> {
    a.sort_by_key(|x| Reverse(*x));
    b.sort_by_key(|x| Reverse(*x));
    let n = a.len().max(b.len());
    a.resize(n, 0);
    b.resize(n, 0);
    a.into_iter().zip(b).map(|(x, y)| x.max(y)).collect()
}

impl Shape {
    fn check(&self, s: &Spec) -> Result<(), String> {
        if s.dynamic_positions.len() != self.pins
            || s.fft_gkr != self.fft
            || s.transcript.is_some() != self.transcript
            || s.squeeze.is_some() != self.squeeze
            || s.bshout.is_some()
            || s.ring_frob.is_some()
        {
            return Err("incompatible compact child protocol".into());
        }
        // A leaf without a child may have no extension rows. `missing`
        // supplies rowless ones at the tail geometries of the other key.
        if s.word_regions.is_empty() {
            return Err("missing compact child regions".into());
        }
        Ok(())
    }

    // Dummy regions use geometries already present in one of the two
    // registrations. They restore all shared tail challenge dimensions.
    fn missing(&self, s: &Spec) -> impl Iterator<Item = Axes> {
        let slots = s
            .binext_regions
            .iter()
            .any(|r| r.slot_vars == self.slots.slot);
        let lanes = s
            .binext_regions
            .iter()
            .any(|r| r.lane_vars == self.lanes.lane);
        [
            (!slots).then_some(self.slots),
            (!lanes && (slots || self.slots.lane != self.lanes.lane)).then_some(self.lanes),
        ]
        .into_iter()
        .flatten()
    }

    /// The common schedule of the keys of one registration: two for a
    /// chain, three with a Join key.
    pub(super) fn union(specs: &[&Spec]) -> Result<Self, String> {
        let first = *specs.first().ok_or("no key to normalize")?;
        let all = specs.iter().flat_map(|s| &s.binext_regions).map(axes);
        let slots = all
            .clone()
            .min_by_key(|r| (Reverse(r.slot), r.lane, r.seg.0))
            .ok_or("missing tail slots")?;
        let lanes = all
            .min_by_key(|r| (Reverse(r.lane), r.slot, r.seg.0))
            .ok_or("missing tail lanes")?;
        let mut shape = Self {
            word: vec![],
            ext: vec![],
            links: [0; 3],
            pins: first.dynamic_positions.len(),
            fft: first.fft_gkr,
            transcript: first.transcript.is_some(),
            squeeze: first.squeeze.is_some(),
            slots,
            lanes,
        };
        for s in specs {
            shape.check(s)?;
            let l = links(s);
            shape.links = std::array::from_fn(|j| shape.links[j].max(l[j]));
        }
        for s in specs {
            let word = s.word_regions.iter().map(Word::outer_vars).collect();
            shape.word = envelope(std::mem::take(&mut shape.word), word);
            let ext = s
                .binext_regions
                .iter()
                .map(Ext::outer_vars)
                .chain(shape.missing(s).map(|x| x.lane))
                .collect();
            shape.ext = envelope(std::mem::take(&mut shape.ext), ext);
        }
        if shape.word.len() + shape.ext.len() > 128
            || shape.pins > 9600
            || shape.word.iter().chain(&shape.ext).any(|&w| w >= 32)
        {
            return Err(format!(
                "uniform verifier exceeds compact recorder: {} word and {} extension regions of 128, {} pins of 9600, outer rounds {:?} and {:?} under 32",
                shape.word.len(), shape.ext.len(), shape.pins, shape.word, shape.ext
            ));
        }
        Ok(shape)
    }

    pub(super) fn apply(&self, layout: &Layout, s: &mut Spec) -> Result<(), String> {
        self.check(s)?;
        if links(s)
            .iter()
            .zip(self.links)
            .any(|(&actual, cap)| actual > cap)
            || s.binext_regions
                .iter()
                .any(|r| r.lane_vars > self.lanes.lane || r.slot_vars > self.slots.slot)
        {
            return Err("uniform challenge count exceeded".into());
        }
        let missing: Vec<_> = self.missing(s).collect();
        if s.word_regions.len() > self.word.len()
            || s.binext_regions.len() + missing.len() > self.ext.len()
        {
            return Err("uniform final count exceeded".into());
        }
        s.min_link_dims = self.links;
        s.binext_regions
            .extend(missing.into_iter().map(Axes::empty));
        s.word_regions.sort_by_key(|r| Reverse(r.outer_vars()));
        s.binext_regions.sort_by_key(|r| Reverse(r.outer_vars()));
        // Extra finals after sorting are the smallest widths. Reuse a
        // small segment for a rowless register, without extending the table.
        let (seg, vars) = layout
            .segments()
            .iter()
            .enumerate()
            .filter_map(|(i, x)| {
                let d = x.vars.checked_sub(9)?;
                (d <= self.slots.slot + self.lanes.lane).then_some((SegId(i), d))
            })
            .min_by_key(|&(_, d)| d)
            .ok_or("missing compact padding segment")?;
        for (i, &target) in self.word.iter().enumerate() {
            if i == s.word_regions.len() {
                let lane = (target - 6).min(vars + 3);
                s.word_regions.push(Word::new(seg, lane, vars + 3 - lane));
            }
            let r = &mut s.word_regions[i];
            if r.outer_vars() > target {
                return Err("oversized word region".into());
            }
            r.min_row_vars = target - 6 - r.lane_vars;
        }
        for (i, &target) in self.ext.iter().enumerate() {
            if i == s.binext_regions.len() {
                let lane = target.min(vars).min(self.lanes.lane);
                if vars - lane > self.slots.slot {
                    return Err("incompatible dummy geometry".into());
                }
                s.binext_regions.push(
                    Axes {
                        seg,
                        lane,
                        slot: vars - lane,
                    }
                    .empty(),
                );
            }
            let r = &mut s.binext_regions[i];
            if r.outer_vars() > target {
                return Err("oversized extension region".into());
            }
            r.min_row_vars = target - r.lane_vars;
        }
        s.validate(layout)
            .map_err(|e| format!("uniform verifier: {e:?}"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::structured::{RowBinExtLin, StructWordLin};
    use crate::transition::wrap::opening::empty;
    use crate::unified::UnifiedStepCo;
    use dsig_binfield::BinTranscript;
    use dsig_field::rng::XofRng;
    use dsig_slab::{Bits, CoProver, CoVerifier};

    #[test]
    fn uniform_preserves_obligations() {
        let layout = Layout::new(&[("u", 14)]).unwrap();
        let u = layout.id("u").unwrap();
        let mut left = empty();
        let mut right = empty();
        for (s, lanes) in [(&mut left, 2), (&mut right, 4)] {
            let mut w = Word::new(u, lanes, 8 - lanes);
            w.push_xor(0, 1, StructWordLin::same(0));
            s.word_regions.push(w);
            let mut e = Ext::new(u, lanes, 5 - lanes);
            e.push_lin(0, 1, RowBinExtLin::same(0));
            e.tail_lane_end = 1;
            s.binext_regions.push(e);
            s.dynamic_positions.push(1);
        }
        left.word_regions.push(Word::new(u, 7, 1));
        left.min_link_dims = [4, 0, 0];
        right.min_link_dims = [1, 2, 3];
        let shape = Shape::union(&[&left, &right]).unwrap();
        let mut words = vec![0; layout.words()];
        // Outside either real tail span. Padding must never constrain it.
        words[8 * 24 + 5] = u64::MAX;
        let mut size = None;
        for s in [&mut left, &mut right] {
            shape.apply(&layout, s).unwrap();
            let digest = s.spec_digest();
            shape.apply(&layout, s).unwrap();
            assert_eq!(digest, s.spec_digest());
            assert_eq!(s.link_dims(), (4, 2, 3));
            let table = Bits {
                layout: &layout,
                words: &words,
            };
            s.check_witness(&table, &[0]).unwrap();
            let u = UnifiedStepCo {
                spec: s,
                vk_digest: digest,
                dynamic_values: &[0],
                prior_claims: &[],
                bound: false,
            };
            let mut t = BinTranscript::new(b"uniform");
            let mut control = t.clone();
            let (proof, out) = u
                .prove(&table, &mut XofRng::from_seed([4; 32]), &mut t)
                .unwrap();
            assert_eq!(u.verify(&layout, &proof, &mut control).unwrap(), out);
            assert_eq!(
                *size.get_or_insert(proof.to_bytes().len()),
                proof.to_bytes().len()
            );
            for i in [0, 5] {
                words[i] ^= 1;
                assert!(
                    s.check_witness(
                        &Bits {
                            layout: &layout,
                            words: &words
                        },
                        &[0]
                    )
                    .is_err()
                );
                words[i] ^= 1;
            }
        }
        assert_eq!(Shape::union(&[&left, &right]).unwrap(), shape);
        assert_ne!(left.spec_digest(), right.spec_digest());
        right.dynamic_positions.push(0);
        assert!(Shape::union(&[&left, &right]).is_err());
    }
}
