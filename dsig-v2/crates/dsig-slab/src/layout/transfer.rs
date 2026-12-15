//! Proof-independent segment placement for a verifier that compiles a
//! registered layout. See PanZk.Zkvm.FpClaimTransfer for the circuit consumer.
//! Unlike ClaimView::terms this retains zero-weight pieces. No query point,
//! transcript or proof is needed at registration time.

use super::{Cover, ReservedLayout, SegId};

impl ReservedLayout {
    /// Compact rows for a lifted claim. Header [segment index, segment vars,
    /// committed vars]. Then one row per physical piece, beginning with the
    /// committed bit offset. Each subsequent triple is (axis vars, free + 1,
    /// offset) for a block or (axis vars, 0, live) for a repeated suffix.
    /// Consecutive logical axes start at bit six. The first six coordinates
    /// are shared by all pieces. A lift fixes the outer segment selector,
    /// so pieces belonging to any other segment contribute zero.
    ///
    /// For registration only. The verifier must bind these rows to its own
    /// layout, including the resolved reserved blocks and bank placement.
    pub fn segment_transfer(&self, id: SegId) -> Vec<Vec<u64>> {
        let vars = self.logical.segment(id).vars;
        let mut rows = vec![vec![id.0 as u64, vars as u64, self.committed_vars as u64]];
        for p in &self.pieces[self.piece_range[id.0].clone()] {
            let mut row = vec![p.offset];
            for (axis, cover) in self.logical.parts[id.0][p.part].iter().zip(&p.covers) {
                let (tag, offset) = match *cover {
                    Cover::Block { free, offset } => (free + 1, offset),
                    Cover::Repeat { live } => (0, live),
                };
                row.extend([axis.vars as u64, tag as u64, offset as u64]);
            }
            rows.push(row);
        }
        rows
    }
}

#[cfg(test)]
mod tests {
    use crate::claim_batch::ClaimView;
    use crate::{Axis, Layout};
    use dsig_binfield::{BinExt, GF2_64};

    fn eq_bit(x: BinExt, index: u64, bit: usize) -> BinExt {
        x ^ BinExt::from_bit((index >> bit) & 1 == 0)
    }

    // Independent evaluator for the circuit registration. For a suffix,
    // process the high bits first and accumulate strictly smaller prefixes.
    fn weight(rows: &[Vec<u64>], z: &[BinExt], rho: &[BinExt]) -> BinExt {
        assert_eq!(&rows[0][1..], &[z.len() as u64, rho.len() as u64]);
        let mut sum = BinExt::ZERO;
        for row in &rows[1..] {
            let mut term = BinExt::ONE;
            let (mut i, mut j) = (6, 6);
            for axis in row[1..].chunks_exact(3) {
                let (width, tag, offset) = (axis[0] as usize, axis[1] as usize, axis[2]);
                if tag == 0 {
                    let mut equal = BinExt::ONE;
                    let mut suffix = BinExt::ONE;
                    for k in (0..width).rev() {
                        if (offset >> k) & 1 != 0 {
                            suffix ^= equal * (BinExt::ONE ^ z[i + k]);
                        }
                        equal *= eq_bit(z[i + k], offset, k);
                    }
                    term *= suffix;
                } else {
                    for k in 0..width {
                        if k < tag - 1 {
                            term *= BinExt::ONE ^ z[i + k] ^ rho[j];
                            j += 1;
                        } else {
                            term *= eq_bit(z[i + k], offset, k);
                        }
                    }
                }
                i += width;
            }
            assert_eq!(i, z.len());
            for (k, &r) in rho.iter().enumerate().skip(j) {
                term *= eq_bit(r, row[0], k);
            }
            sum ^= term;
        }
        for i in 0..6 {
            sum *= BinExt::ONE ^ z[i] ^ rho[i];
        }
        sum
    }

    #[test]
    fn registered_transfer_matches_lifted_claims() {
        let lanes = Axis::repeat(3, 5);
        let slots = [Axis::zero(3, 5), Axis::zero(3, 6), Axis::only(1, 1), lanes];
        let body = [Axis::zero(7, 37), lanes];
        let layout = Layout::tiled_parts(&[
            ("entry", &[&[Axis::zero(5, 26)]]),
            ("region", &[&body, &slots]),
            ("split", &[&[Axis::whole(9)]]),
            ("one", &[&[]]),
        ])
        .unwrap();
        let holes: Vec<_> = (0..32).map(|i| (256 * i, 64)).collect();
        let view = layout.place_with_reserved(19, &holes, 200, 64).unwrap();
        let draw = |k: usize| {
            BinExt(core::array::from_fn(|i| {
                GF2_64((73 * k + 7 * i + 9) as u64)
            }))
        };
        let rho: Vec<_> = (0..19).map(draw).collect();
        for name in ["entry", "region", "split", "one"] {
            let id = layout.id(name).unwrap();
            let rows = view.segment_transfer(id);
            if name == "split" {
                assert!(rows.len() > 2);
            }
            let n = layout.segment(id).vars;
            for sub in [None, Some(0), Some(1), Some(3)] {
                let z: Vec<_> = (0..n)
                    .map(|i| match sub {
                        Some(index) if i >= n - 2 => {
                            BinExt::from_bit(index >> (i + 2 - n) & 1 != 0)
                        }
                        _ => draw(i + 20),
                    })
                    .collect();
                let lifted = match sub {
                    Some(index) => layout.lift_sub(id, &z[..n - 2], index),
                    None => layout.lift(id, &z),
                };
                let native = view
                    .terms(&lifted)
                    .iter()
                    .fold(BinExt::ZERO, |sum, t| sum ^ t.weight_at(&rho));
                assert_eq!(weight(&rows, &z, &rho), native, "{name} {sub:?}");
            }
        }
    }
}
