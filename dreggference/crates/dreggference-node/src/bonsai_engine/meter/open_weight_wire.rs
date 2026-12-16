//! Bounded, canonical OpenWeight proof for one single-matrix checkpoint.
//! OWP1 fixes WeightAuth::OpenWeight, opened activations and no PCS opening.
//! The caller supplies trusted dimensions, a separately authenticated local
//! checkpoint, and the transcript binding the projection and ordered requests.
//! Parsing alone authenticates neither the activations nor the proof.
//!
//! Layout (little endian): magic, four u32 dimensions, 32-byte weight digest,
//! all projection claims, then each pair of packed X,Y vectors in claim order.
//! A claim has three u32 values (matrix index, token count, round count),
//! claim_y, eval_x, eval_w, followed by (q0,q1,q2) per round. Each extension
//! element is five canonical Fp61 limbs in transcript order.
use super::packed_y;
use bonsai_model::four_russians_sumcheck::{
    fp_to_centered_i64, ActivationOpening, B61Ext5, BatchedPrefillProof, BatchedProjectionProof,
    Fp, WeightAuth, P61,
};

const HEADER: usize = 20;
const MAX_VALUES: usize = 1 << 20;

pub struct Shape {
    parts: usize,
    rows: usize,
    k: usize,
    n: usize,
}

fn take<const N: usize>(cur: &mut &[u8]) -> Option<[u8; N]> {
    let (head, tail) = cur.split_first_chunk::<N>()?;
    *cur = tail;
    Some(*head)
}

fn read_ext(cur: &mut &[u8]) -> Option<B61Ext5> {
    let mut limbs = [0; 5];
    for v in &mut limbs {
        *v = u64::from_le_bytes(take(cur)?);
        if *v >= P61 {
            return None;
        }
    }
    B61Ext5::from_raw_u64s(limbs)
}

fn write_ext(out: &mut Vec<u8>, value: B61Ext5) {
    for limb in value.to_raw_u64s() {
        out.extend_from_slice(&limb.to_le_bytes());
    }
}

// Symmetric 10-bit activation quantization in the registered model.
// Outputs can use every centered field value.
fn valid_input(values: &[Fp]) -> bool {
    values
        .iter()
        .all(|&v| fp_to_centered_i64(v).unsigned_abs() <= 511)
}

impl Shape {
    /// Up to four equal-sized claims with eight total rows. The four-row
    /// vocabulary head needs 4 * (2048 + 248320) field elements.
    pub fn new(parts: usize, rows: usize, k: usize, n: usize) -> Option<Self> {
        if !(1..=4).contains(&parts)
            || !(1..=8 / parts).contains(&rows)
            || k == 0
            || n == 0
            || k.checked_add(n)?.checked_mul(parts * rows)? > MAX_VALUES
        {
            return None;
        }
        Some(Self { parts, rows, k, n })
    }

    /// Read exactly one length-prefixed OWP1 frame using an independent
    /// local schedule. A list of frames still needs an exact count and EOF.
    pub fn read_frame(
        &self,
        input: &mut impl std::io::Read,
    ) -> std::io::Result<BatchedPrefillProof> {
        let mut size = [0; 4];
        input.read_exact(&mut size)?;
        let n = u32::from_le_bytes(size) as usize;
        let bad =
            || std::io::Error::new(std::io::ErrorKind::InvalidData, "invalid open-weight frame");
        if !(self.prefix_bytes()..=self.max_bytes()).contains(&n) {
            return Err(bad());
        }
        let mut bytes = vec![0; n];
        input.read_exact(&mut bytes)?;
        self.decode(&bytes).ok_or_else(bad)
    }

    fn rounds(&self) -> usize {
        self.k.next_power_of_two().ilog2() as usize
    }

    fn header(&self) -> [u8; HEADER] {
        let mut header = [0; HEADER];
        header[..4].copy_from_slice(b"OWP1");
        for (dst, val) in header[4..]
            .chunks_exact_mut(4)
            .zip([self.parts, self.rows, self.k, self.n])
        {
            dst.copy_from_slice(&(val as u32).to_le_bytes());
        }
        header
    }

    pub fn prefix_bytes(&self) -> usize {
        HEADER + 32 + self.parts * (12 + 120 * (1 + self.rounds()))
    }

    // Original proof_bytes() counts one u32 length per X and Y vector.
    // This also bounds packed_y's <=61 bits/value and two bytes/block.
    pub fn raw_xy_bytes(&self) -> usize {
        self.parts * (8 + 8 * self.rows * (self.k + self.n))
    }

    pub fn max_bytes(&self) -> usize {
        self.prefix_bytes() + self.raw_xy_bytes()
    }

    pub fn encode(&self, proof: &BatchedPrefillProof) -> Option<Vec<u8>> {
        let ActivationOpening::Opened { x, y } = &proof.activations else {
            return None;
        };
        if proof.weight_auth != WeightAuth::OpenWeight
            || proof.weight_opening.is_some()
            || proof.projections.len() != self.parts
            || x.len() != self.parts
            || y.len() != self.parts
        {
            return None;
        }
        let mut out = Vec::with_capacity(self.prefix_bytes() + self.raw_xy_bytes() / 3);
        out.extend_from_slice(&self.header());
        out.extend_from_slice(&proof.weight_binding);
        for p in &proof.projections {
            if p.matrix_idx != 0 || p.t_tok != self.rows || p.round_polys.len() != self.rounds() {
                return None;
            }
            for val in [p.matrix_idx, p.t_tok, p.round_polys.len()] {
                out.extend_from_slice(&(val as u32).to_le_bytes());
            }
            for value in [p.claim_y, p.eval_x, p.eval_w] {
                write_ext(&mut out, value);
            }
            for &(a, b, c) in &p.round_polys {
                for value in [a, b, c] {
                    write_ext(&mut out, value);
                }
            }
        }
        debug_assert_eq!(out.len(), self.prefix_bytes());
        for (a, b) in x.iter().zip(y) {
            if a.len() != self.rows * self.k || b.len() != self.rows * self.n || !valid_input(a) {
                return None;
            }
            packed_y::write(&mut out, a);
            packed_y::write(&mut out, b);
        }
        Some(out)
    }

    /// Require exactly one frame. Reject shape discrepancies before
    /// allocating projection or activation vectors from the local schedule.
    pub fn decode(&self, bytes: &[u8]) -> Option<BatchedPrefillProof> {
        if bytes.len() > self.max_bytes() || bytes.len() < self.prefix_bytes() {
            return None;
        }
        let mut cur = bytes.strip_prefix(self.header().as_slice())?;
        let weight_binding = take(&mut cur)?;
        let mut projections = Vec::with_capacity(self.parts);
        for _ in 0..self.parts {
            let matrix_idx = u32::from_le_bytes(take(&mut cur)?) as usize;
            let t_tok = u32::from_le_bytes(take(&mut cur)?) as usize;
            let rounds = u32::from_le_bytes(take(&mut cur)?) as usize;
            if matrix_idx != 0 || t_tok != self.rows || rounds != self.rounds() {
                return None;
            }
            let claim_y = read_ext(&mut cur)?;
            let eval_x = read_ext(&mut cur)?;
            let eval_w = read_ext(&mut cur)?;
            let mut round_polys = Vec::with_capacity(self.rounds());
            for _ in 0..self.rounds() {
                round_polys.push((
                    read_ext(&mut cur)?,
                    read_ext(&mut cur)?,
                    read_ext(&mut cur)?,
                ));
            }
            projections.push(BatchedProjectionProof {
                matrix_idx,
                t_tok,
                claim_y,
                eval_x,
                eval_w,
                round_polys,
            });
        }
        let mut x = Vec::with_capacity(self.parts);
        let mut y = Vec::with_capacity(self.parts);
        for _ in 0..self.parts {
            let input = packed_y::read(&mut cur, self.rows * self.k).ok()?;
            if !valid_input(&input) {
                return None;
            }
            x.push(input);
            y.push(packed_y::read(&mut cur, self.rows * self.n).ok()?);
        }
        cur.is_empty().then_some(BatchedPrefillProof {
            weight_auth: WeightAuth::OpenWeight,
            weight_binding,
            projections,
            activations: ActivationOpening::Opened { x, y },
            weight_opening: None,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use bonsai_model::four_russians_sumcheck::fp_from_i64;

    // Distinct, nontrivial limbs for each field in the codec fixture.
    // Mathematical validity is exercised separately on the registered model.
    fn fixture() -> (Shape, BatchedPrefillProof) {
        let shape = Shape::new(2, 1, 3, 129).unwrap();
        let mut id = 0u64;
        let mut next = || {
            id += 1;
            B61Ext5::from_raw_u64s([id, id * 2, id * 3, id * 5, P61 - id]).unwrap()
        };
        let projections = (0..2)
            .map(|_| BatchedProjectionProof {
                matrix_idx: 0,
                t_tok: 1,
                claim_y: next(),
                eval_x: next(),
                eval_w: next(),
                round_polys: vec![(next(), next(), next()), (next(), next(), next())],
            })
            .collect();
        let half = (P61 / 2) as i64;
        let mut y = vec![fp_from_i64(0); 129];
        y[0] = fp_from_i64(-half);
        y[127] = fp_from_i64(half);
        y[128] = fp_from_i64(-(1i64 << 59));
        let activations = ActivationOpening::Opened {
            x: vec![
                vec![fp_from_i64(-511), fp_from_i64(0), fp_from_i64(511)],
                vec![fp_from_i64(0); 3],
            ],
            y: vec![y, vec![fp_from_i64(0); 129]],
        };
        (
            shape,
            BatchedPrefillProof {
                weight_auth: WeightAuth::OpenWeight,
                weight_binding: [31; 32],
                projections,
                activations,
                weight_opening: None,
            },
        )
    }

    #[test]
    fn cohort_codec_exact_and_canonical() {
        let (shape, p) = fixture();
        let bytes = shape.encode(&p).unwrap();
        assert!(bytes.len() <= shape.max_bytes());
        let mut stream = (bytes.len() as u32).to_le_bytes().to_vec();
        stream.extend_from_slice(&bytes);
        assert!(shape.read_frame(&mut stream.as_slice()).unwrap() == p);
        assert!(shape.read_frame(&mut &stream[..stream.len() - 1]).is_err());
        assert!(shape
            .read_frame(&mut u32::MAX.to_le_bytes().as_slice())
            .is_err());
        let decoded = shape.decode(&bytes).unwrap();
        assert_eq!(p, decoded);
        assert_eq!(bytes, shape.encode(&decoded).unwrap());
        let mut extra = bytes.clone();
        extra.push(0);
        assert!(shape.decode(&extra).is_none());
        for end in 0..bytes.len() {
            assert!(shape.decode(&bytes[..end]).is_none());
        }
        let claim = HEADER + 32;
        let a = shape.prefix_bytes();
        for (offset, mask) in [
            (0, 1),
            (4, 1),
            (8, 1),
            (12, 1),
            (16, 1),
            (claim, 1),
            (claim + 4, 1),
            (claim + 8, 1),
            // The first X has three ten-bit codes and two spare high bits.
            (a, 64),
            (a + 1, 128),
            (a + 5, 128),
        ] {
            let mut bad = bytes.clone();
            bad[offset] ^= mask;
            assert!(shape.decode(&bad).is_none(), "offset {offset}");
        }
        // Check every limb position, including the final polynomial.
        for part in 0..2 {
            let start = claim + part * (12 + 9 * 40) + 12;
            for offset in (start..start + 9 * 40).step_by(8) {
                let mut bad = bytes.clone();
                bad[offset..offset + 8].copy_from_slice(&P61.to_le_bytes());
                assert!(shape.decode(&bad).is_none());
            }
        }
    }

    #[test]
    fn cohort_codec_bounds_and_activation_domain() {
        for (p, r, k, n) in [
            (0, 1, 1, 1),
            (5, 1, 1, 1),
            (4, 3, 1, 1),
            (1, 0, 1, 1),
            (1, 2, usize::MAX, 1),
            (1, 1, 1, usize::MAX),
            (4, 1, 2048, 262144),
        ] {
            assert!(Shape::new(p, r, k, n).is_none());
        }
        let (shape, mut proof) = fixture();
        let bytes = shape.encode(&proof).unwrap();
        assert!(Shape::new(2, 2, 3, 129).unwrap().decode(&bytes).is_none());
        for bad in [-512, 512] {
            let ActivationOpening::Opened { x, y } = &mut proof.activations else {
                unreachable!()
            };
            x[0][0] = fp_from_i64(bad);
            let mut invalid = bytes[..shape.prefix_bytes()].to_vec();
            for (a, b) in x.iter().zip(y.iter()) {
                packed_y::write(&mut invalid, a);
                packed_y::write(&mut invalid, b);
            }
            assert!(shape.decode(&invalid).is_none());
            assert!(shape.encode(&proof).is_none());
        }
    }

    #[test]
    fn cohort_codec_refuses_mixed_profiles_and_wrong_counts() {
        let (shape, p) = fixture();
        let mut bad = p.clone();
        bad.weight_auth = WeightAuth::WhirCheckpoint;
        assert!(shape.encode(&bad).is_none());
        let mut bad = p.clone();
        bad.projections[1].round_polys.pop();
        assert!(shape.encode(&bad).is_none());
        let mut bad = p.clone();
        bad.projections[0].matrix_idx = 1;
        assert!(shape.encode(&bad).is_none());
        let mut bad = p.clone();
        bad.projections.pop();
        assert!(shape.encode(&bad).is_none());
        let mut bad = p;
        let ActivationOpening::Opened { x, .. } = &mut bad.activations else {
            unreachable!()
        };
        x[1].pop();
        assert!(shape.encode(&bad).is_none());
    }
}
