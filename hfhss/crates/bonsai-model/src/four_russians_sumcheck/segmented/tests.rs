// The protocol's own tests are `dsig_projection`'s, over `MXFP4`. These run it over `PTQ1_0`.
use super::folded::FoldedCheckpoint;
use super::*;
use crate::four_russians_sumcheck::{fp_from_i64, fp_to_centered_i64, FourRussiansTranscript};
use std::borrow::Cow;

const M: MatrixShape =
    MatrixShape { id: MatrixId { layer: 3, slot: 1, expert: DENSE }, rows: 37, cols: 384, tile_rows: 16 };

struct One(Vec<u8>);

impl BlockSource for One {
    type Format = Ptq1_0;

    fn read_rows(&self, m: &MatrixShape, start: usize, rows: usize) -> Result<Cow<'_, [u8]>, SumcheckVerifyError> {
        let b = Ptq1_0::block_bytes(1, m.cols);
        Ok(Cow::Borrowed(&self.0[start * b..(start + rows) * b]))
    }
}

fn lcg(s: &mut u64) -> u64 {
    *s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    *s >> 33
}

#[test]
fn ptq1_0_tiles_and_groups_prove_the_integer_product() {
    let mut s = 11;
    let mut raw = Vec::new();
    for _ in 0..M.rows * M.cols / 128 {
        raw.extend((0..26).map(|_| (lcg(&mut s) % 243) as u8));
        raw.extend((0x2c00 + (lcg(&mut s) % 0x400) as u16).to_le_bytes());
    }
    let src = One(raw);
    let x: Vec<Fp> = (0..3 * M.cols).map(|_| fp_from_i64((lcg(&mut s) % 255) as i64 - 127)).collect();
    let xi: Vec<i64> = x.iter().map(|&v| fp_to_centered_i64(v)).collect();
    let w = Ptq1_0::decode(M.rows, M.cols, &src.0).unwrap();
    let y: Vec<Fp> = w.cleartext_gemm_i64(&xi, 3).into_iter().map(fp_from_i64).collect();
    let mut bad = y.clone();
    bad[40] += Fp::ONE;
    let of = |y| Projection { id: M.id, t_tok: 3, x: &x, y };
    let tr = || FourRussiansTranscript::new(b"ptq1_0");

    let man = Manifest::build(&src, &[M], TileCommitments { whir: true, zoda: None }).unwrap();
    for auth in [TileAuth::Bytes, TileAuth::Whir] {
        let check = |y, pf: &SegmentProof| verify_segment(&mut tr(), &man.root(), Some(&src), &of(y), auth, pf);
        let pf = prove_segment(&mut tr(), &man, &src, &of(&y), auth).unwrap();
        check(&y, &pf).unwrap();
        let pf = prove_segment(&mut tr(), &man, &src, &of(&bad), auth).unwrap();
        assert_eq!(check(&bad, &pf), Err(SumcheckVerifyError::InitialClaimMismatch));
    }
    let cp = FoldedCheckpoint::build(&src, &[M]).unwrap();
    let pf = cp.prove(&mut tr(), &src, &[of(&y)]).unwrap();
    pf.verify(&mut tr(), &cp.digest(), &[of(&y)]).unwrap();
    assert!(pf.verify(&mut tr(), &cp.digest(), &[of(&bad)]).is_err());
}
