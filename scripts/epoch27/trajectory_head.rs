//! Evaluate the vocabulary inside the local replay process. The engine calls
//! this backend after the same normalization and rotation as its local path.
use super::*;

#[derive(Clone, Copy)]
pub(super) enum Head<'a> {
    Local,
    Control,
    Fast(&'a Packed),
}

pub(super) struct Readout<'a> {
    pub trunk: Backend<'a>,
    pub weight: &'a BonsaiPtq1Weight,
    pub kernel: Head<'a>,
    pub elapsed: Duration,
    pub rows: usize,
}

impl BonsaiProjectionBackend for Readout<'_> {
    fn prepare_weight(&mut self, w: &BonsaiPtq1Weight) -> Result<(), InferenceError> {
        self.trunk.prepare_weight(w)
    }
    fn project_rotated(
        &mut self,
        w: &BonsaiPtq1Weight,
        x: &[f32],
        rows: usize,
    ) -> Result<Vec<f32>, InferenceError> {
        // Keep head projections out of the trunk's ordinal, residual and
        // activation-boundary accounting. Match the model's exact weight.
        if !std::ptr::eq(self.weight, w) {
            return self.trunk.project_rotated(w, x, rows);
        }
        let start = Instant::now();
        let y = match self.kernel {
            Head::Local => unreachable!("engine owns the local head"),
            Head::Control => w.apply_col_quant_rows(x, rows, Q.0, Q.1)?,
            Head::Fast(p) => project(p, w, x, rows),
        };
        self.elapsed += start.elapsed();
        self.rows += rows;
        Ok(y)
    }
    fn stats(&self) -> BonsaiProjStats {
        self.trunk.stats()
    }
}

// Packed::project uses 8/4/2/1-row batches. Replace a residual 4+2+1
// or 2+1 with one batch, costing just one dummy lane. This is outside
// the causal model. Quantization and scaling are independent per row.
fn project(p: &Packed, w: &BonsaiPtq1Weight, x: &[f32], rows: usize) -> Vec<f32> {
    if rows % 4 != 3 {
        return p.project(w, x, rows);
    }
    assert_eq!(x.len(), rows * w.k);
    let mut padded = Vec::with_capacity((rows + 1) * w.k);
    padded.extend_from_slice(x);
    padded.resize((rows + 1) * w.k, 0.);
    let mut y = p.project(w, &padded, rows + 1);
    y.truncate(rows * w.n);
    y
}

#[cfg(test)]
#[test]
fn one_row_and_partial_head_batches() {
    use bonsai_model::algebraic::pack_ptq1_0_block;
    let (k, n) = (256, 32);
    let mut raw_blocks = Vec::new();
    for j in 0..n {
        for b in 0..k / 128 {
            let trits = std::array::from_fn(|i| ((i * (j + 1) + b) % 3) as i8 - 1);
            raw_blocks.extend(pack_ptq1_0_block(
                &trits,
                if b == 0 { 0x3c00 } else { 0x3900 },
            ));
        }
    }
    let w = BonsaiPtq1Weight {
        name: "head".into(),
        k,
        n,
        rotated: true,
        quant: BonsaiWeightQuant::Ptq1_0,
        raw_blocks,
    };
    let p = Packed::new(&w);
    let x: Vec<f32> = (0..15 * k).map(|i| (i % 139) as f32 - 64.).collect();
    let expected = w.apply_col_quant_rows(&x, 15, Q.0, Q.1).unwrap();
    for rows in 1..=15 {
        let got = project(&p, &w, &x[..rows * k], rows);
        assert!(got
            .iter()
            .map(|v| v.to_bits())
            .eq(expected[..rows * n].iter().map(|v| v.to_bits())));
    }
}
