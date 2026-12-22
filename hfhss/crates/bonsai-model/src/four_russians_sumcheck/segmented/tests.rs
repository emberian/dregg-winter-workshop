use super::*;
use crate::four_russians_sumcheck::fp_from_i64;
use dsig_binfield::zoda::{reconstruct_from_rows, sample_zoda_das, verify_zoda_sample};
use dsig_binfield::BinTranscript;
use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap};

/// Matrices in memory; records which were read.
#[derive(Clone, Default)]
struct Mem {
    raw: HashMap<MatrixId, Vec<u8>>,
    read: RefCell<BTreeSet<MatrixId>>,
}

impl BlockSource for Mem {
    fn read_rows(&self, m: &MatrixShape, start: usize, rows: usize) -> Result<Cow<'_, [u8]>, SumcheckVerifyError> {
        self.read.borrow_mut().insert(m.id);
        let b = block_bytes(1, m.cols);
        Ok(Cow::Borrowed(&self.raw[&m.id][start * b..(start + rows) * b]))
    }
}

fn lcg(s: &mut u64) -> u64 {
    *s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    *s >> 33
}

fn id(layer: u32, slot: u32, expert: u32) -> MatrixId {
    MatrixId { layer, slot, expert }
}

impl Mem {
    fn add(&mut self, id: MatrixId, rows: usize, cols: usize, seed: u64) {
        let mut s = seed;
        let mut raw = Vec::new();
        for _ in 0..rows * cols / 128 {
            raw.extend((0..26).map(|_| (lcg(&mut s) % 243) as u8));
            raw.extend((0x2c00 + (lcg(&mut s) % 0x400) as u16).to_le_bytes());
        }
        self.raw.insert(id, raw);
    }

    fn gemm(&self, m: &MatrixShape, x: &[Fp]) -> Vec<Fp> {
        let w = PackedFourRussiansTernary::from_ptq1_0_blocks(m.rows, m.cols, &self.raw[&m.id]).unwrap();
        let xi: Vec<i64> = x.iter().map(|&v| fp_to_centered_i64(v)).collect();
        w.cleartext_gemm_i64(&xi, x.len() / m.cols).into_iter().map(fp_from_i64).collect()
    }
}

fn acts(t: usize, d: usize, seed: u64) -> Vec<Fp> {
    let mut s = seed;
    (0..t * d).map(|_| fp_from_i64((lcg(&mut s) % 255) as i64 - 127)).collect()
}

fn tr() -> FourRussiansTranscript {
    FourRussiansTranscript::new(b"segmented-test")
}

const NO_SOURCE: Option<&Mem> = None;

fn two_layers() -> (Mem, Vec<MatrixShape>) {
    let mut mem = Mem::default();
    let ms = vec![
        MatrixShape { id: id(0, 0, DENSE), rows: 37, cols: 384, tile_rows: 16 },
        MatrixShape { id: id(1, 0, DENSE), rows: 37, cols: 384, tile_rows: 16 },
        MatrixShape { id: id(1, 1, DENSE), rows: 5, cols: 128, tile_rows: 8 },
    ];
    for (i, m) in ms.iter().enumerate() {
        mem.add(m.id, m.rows, m.cols, 11 + i as u64);
    }
    (mem, ms)
}

#[test]
fn segmented_chain_verifies_from_bytes_and_from_whir_roots() {
    let (mem, ms) = two_layers();
    let man = Manifest::build(&mem, &ms, TileCommitments { whir: true, zoda: None }).unwrap();
    assert_eq!(man.entries().len(), 3 + 3 + 1);
    let cases: Vec<_> = ms.iter().map(|m| {
        let x = acts(3, m.cols, 5);
        (m, mem.gemm(m, &x), x)
    }).collect();
    for auth in [TileAuth::Bytes, TileAuth::Whir] {
        let (mut tp, mut tv) = (tr(), tr());
        for (m, y, x) in &cases {
            let p = Projection { id: m.id, t_tok: 3, x, y };
            let proof = prove_segment(&mut tp, &man, &mem, &p, auth).unwrap();
            let src = (auth == TileAuth::Bytes).then_some(&mem);
            verify_segment(&mut tv, &man.root(), src, &p, auth, &proof).unwrap();
        }
        assert_eq!(tp.digest(), tv.digest());
    }
}

#[test]
fn segmented_rejects_wrong_output_layer_tile_and_weights() {
    let (mem, ms) = two_layers();
    let man = Manifest::build(&mem, &ms, TileCommitments { whir: true, zoda: None }).unwrap();
    let root = man.root();
    let x = acts(3, 384, 5);
    let y = mem.gemm(&ms[0], &x);
    let p = Projection { id: ms[0].id, t_tok: 3, x: &x, y: &y };
    let whir = prove_segment(&mut tr(), &man, &mem, &p, TileAuth::Whir).unwrap();
    let bytes = prove_segment(&mut tr(), &man, &mem, &p, TileAuth::Bytes).unwrap();
    let check = |p: &Projection<'_>, pf: &SegmentProof| verify_segment(&mut tr(), &root, NO_SOURCE, p, TileAuth::Whir, pf);
    check(&p, &whir).unwrap();

    // A changed output, proved honestly from there on.
    let mut bad = y.clone();
    bad[40] = bad[40] + Fp::ONE;
    let q = Projection { y: &bad, ..p };
    let pf = prove_segment(&mut tr(), &man, &mem, &q, TileAuth::Whir).unwrap();
    assert_eq!(check(&q, &pf), Err(SumcheckVerifyError::InitialClaimMismatch));

    // Layer 1's weights offered as layer 0's: as they are, and renamed.
    let y1 = mem.gemm(&ms[1], &x);
    let one = Projection { id: ms[1].id, t_tok: 3, x: &x, y: &y1 };
    let mut pf = prove_segment(&mut tr(), &man, &mem, &one, TileAuth::Whir).unwrap();
    check(&one, &pf).unwrap();
    let claimed = Projection { id: ms[0].id, ..one };
    assert!(matches!(check(&claimed, &pf), Err(SumcheckVerifyError::InvalidShape(_))));
    pf.entries.iter_mut().for_each(|e| e.matrix.id = ms[0].id);
    assert_eq!(check(&claimed, &pf), Err(SumcheckVerifyError::WeightCommitmentMismatch));

    // Tiles dropped or exchanged.
    let mut pf = whir.clone();
    pf.entries.pop();
    assert!(check(&p, &pf).is_err());
    let mut pf = whir.clone();
    pf.entries.swap(0, 1);
    assert!(check(&p, &pf).is_err());

    // Tile values that keep the sum but not each tile.
    let mut pf = whir.clone();
    let hi = {
        let mut t = tr();
        absorb_segment(&mut t, &root, TileAuth::Whir, &ms[0], &p);
        t.challenge_vec(b"r_t", 2);
        eq_evals(&t.challenge_vec(b"r_n", 6)[4..])
    };
    pf.tile_evals[0] = pf.tile_evals[0] + hi[1];
    pf.tile_evals[1] = pf.tile_evals[1] - hi[0];
    assert_eq!(check(&p, &pf), Err(SumcheckVerifyError::WeightOpeningMismatch));

    // One scale and one trit byte changed in the prover's weights, with its own consistent output.
    for at in [2 * 28 + 26, 2 * 28 + 3] {
        let mut forged = mem.clone();
        let b = &mut forged.raw.get_mut(&ms[0].id).unwrap()[at];
        *b = if *b == 0 { 1 } else { *b - 1 };
        let y = forged.gemm(&ms[0], &x);
        let q = Projection { y: &y, ..p };
        // The honest manifest, the forged bytes.
        let pf = prove_segment(&mut tr(), &man, &forged, &q, TileAuth::Bytes).unwrap();
        let v = verify_segment(&mut tr(), &root, Some(&mem), &q, TileAuth::Bytes, &pf);
        assert_eq!(v, Err(SumcheckVerifyError::WeightOpeningMismatch));
        // A verifier whose own file is the corrupted one learns so.
        let v = verify_segment(&mut tr(), &root, Some(&forged), &p, TileAuth::Bytes, &bytes);
        assert_eq!(v, Err(SumcheckVerifyError::WeightCommitmentMismatch));
    }
}

fn moe() -> (Mem, Vec<MatrixShape>) {
    let mut mem = Mem::default();
    let mut ms = vec![MatrixShape { id: id(0, 9, DENSE), rows: 16, cols: 128, tile_rows: 16 }];
    for e in 0..16 {
        for slot in [0, 1] {
            ms.push(MatrixShape { id: id(0, slot, e), rows: 24, cols: 128, tile_rows: 16 });
        }
    }
    for (i, m) in ms.iter().enumerate() {
        mem.add(m.id, m.rows, m.cols, 100 + i as u64);
    }
    (mem, ms)
}

#[test]
fn moe_opens_only_routed_experts_and_refuses_the_next_one() {
    let (mem, ms) = moe();
    let man = Manifest::build(&mem, &ms, TileCommitments { whir: true, zoda: None }).unwrap();
    let x = acts(2, 128, 3);
    let logits = mem.gemm(&ms[0], &x);
    let block = MoeBlock { router: ms[0].id, slots: &[0, 1], experts: 16, k: 3, t_tok: 2, x: &x, logits: &logits };
    let run = |routes: Vec<Route>, auth| {
        let outs: Vec<ExpertOutput> = block.expert_inputs(&routes).into_iter().map(|(id, _, x)| {
            ExpertOutput { id, y: mem.gemm(&man.find(id).unwrap().1, &x) }
        }).collect();
        mem.read.borrow_mut().clear();
        let pf = prove_moe(&mut tr(), &man, &mem, &block, routes, &outs, auth).unwrap();
        (outs, pf)
    };
    let routes = block.routes().unwrap();
    for auth in [TileAuth::Bytes, TileAuth::Whir] {
        let (outs, pf) = run(routes.clone(), auth);
        let mut want: BTreeSet<_> = outs.iter().map(|o| o.id).collect();
        want.insert(ms[0].id);
        assert_eq!(*mem.read.borrow(), want);
        assert!(want.len() <= 1 + 2 * 6);
        verify_moe(&mut tr(), &man.root(), Some(&mem), &block, &outs, auth, &pf).unwrap();
    }

    // Token 0's third expert exchanged for its fourth, everything else proved for that choice.
    let l0 = block.logits_of(0);
    let four = select_top_k(&l0, 4).unwrap();
    let mut forged = routes.clone();
    forged[0].experts = four.experts.iter().copied().filter(|&e| e != routes[0].threshold).collect();
    for t in forged[0].experts.clone() {
        forged[0].threshold = t;
        let (outs, pf) = run(forged.clone(), TileAuth::Bytes);
        let v = verify_moe(&mut tr(), &man.root(), Some(&mem), &block, &outs, TileAuth::Bytes, &pf);
        assert!(matches!(v, Err(SumcheckVerifyError::InvalidShape(m)) if m.contains("token 0")));
    }
    // Inputs so large that the logits could wrap modulo p.
    let big: Vec<Fp> = x.iter().map(|&v| v * fp_from_i64(1 << 40)).collect();
    let l: Vec<Fp> = logits.iter().map(|&v| v * fp_from_i64(1 << 40)).collect();
    let wrap = MoeBlock { x: &big, logits: &l, ..block };
    let r = wrap.routes().unwrap();
    let outs: Vec<_> = wrap.expert_inputs(&r).into_iter()
        .map(|(id, t, _)| ExpertOutput { id, y: vec![Fp::ZERO; t * 24] }).collect();
    let v = prove_moe(&mut tr(), &man, &mem, &wrap, r, &outs, TileAuth::Bytes);
    assert!(matches!(v, Err(SumcheckVerifyError::InvalidShape(m)) if m.contains("integer logits")));

    // Logits changed to justify that choice are not the router's.
    let mut l = logits.clone();
    l[routes[0].threshold as usize] = fp_from_i64(-(1 << 50));
    let lied = MoeBlock { logits: &l, ..block };
    let r = lied.routes().unwrap();
    let outs: Vec<_> = lied.expert_inputs(&r).into_iter()
        .map(|(id, _, x)| ExpertOutput { id, y: mem.gemm(&man.find(id).unwrap().1, &x) }).collect();
    let pf = prove_moe(&mut tr(), &man, &mem, &lied, r, &outs, TileAuth::Bytes).unwrap();
    assert_eq!(
        verify_moe(&mut tr(), &man.root(), Some(&mem), &lied, &outs, TileAuth::Bytes, &pf),
        Err(SumcheckVerifyError::InitialClaimMismatch)
    );
}

#[test]
fn top_k_check_accepts_exactly_the_sorted_choice() {
    let mut s = 1;
    for _ in 0..200 {
        // Few distinct values: many ties.
        let g: Vec<i64> = (0..6).map(|_| (lcg(&mut s) % 3) as i64 - 1).collect();
        for k in 1..=6 {
            let best = select_top_k(&g, k).unwrap();
            for mask in 0u32..64 {
                let experts: Vec<u32> = (0..6).filter(|e| mask >> e & 1 == 1).collect();
                for threshold in 0..6 {
                    let r = Route { experts: experts.clone(), threshold };
                    assert_eq!(check_top_k(&g, k, &r), r == best, "{g:?} {r:?}");
                }
            }
        }
    }
    assert!(!check_top_k(&[7, 1], 2, &Route { experts: vec![0, 0], threshold: 0 }));
    assert!(check_top_k(&[i64::MAX, i64::MIN], 1, &Route { experts: vec![0], threshold: 0 }));
}

#[test]
fn zoda_tile_commitment_samples_and_recovers_the_bytes() {
    let (mem, ms) = two_layers();
    let target = ZodaSecurityTarget::Das80;
    let man = Manifest::build(&mem, &ms, TileCommitments { whir: false, zoda: Some(target) }).unwrap();
    let e = &man.entries()[0];
    let raw = mem.read_rows(&ms[0], 0, 16).unwrap();
    let (c, state) = zoda_commit(&raw, target).unwrap();
    assert_eq!(Some(c), e.zoda);
    let plan = zoda_plan(raw.len(), target).unwrap();
    let (proof, v) = sample_zoda_das(&state, &mut BinTranscript::new(b"z")).unwrap();
    assert_eq!(verify_zoda_sample(&plan, &c, &proof, &mut BinTranscript::new(b"z")).unwrap(), v);
    // Any quarter of the coded rows gives the tile back.
    let rows: Vec<usize> = (0..plan.rows()).map(|i| 4 * i + 1).collect();
    let shares: Vec<_> = rows.iter().map(|&r| (r, state.x_row(r).to_vec())).collect();
    let words = reconstruct_from_rows(&plan, &shares).unwrap();
    let bytes: Vec<u8> = words.iter().flat_map(|w| w.0.to_le_bytes()).collect();
    assert_eq!(&bytes[..raw.len()], &raw[..]);
    assert!(prove_segment(&mut tr(), &man, &mem, &Projection {
        id: ms[0].id, t_tok: 1, x: &acts(1, 384, 1), y: &vec![Fp::ZERO; 37],
    }, TileAuth::Whir).is_err());
}
