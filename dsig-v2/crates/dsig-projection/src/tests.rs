use crate::folded::{FoldedCheckpoint, FoldedProof, Routed};
use crate::mxfp4::{BIAS, Mxfp4, Mxfp4Tile, TWICE};
use crate::release::*;
use crate::*;
use dsig_binfield::zoda::ZodaSecurityTarget;
use dsig_whir::fp_zoda;
use std::borrow::Cow;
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
    type Format = Mxfp4;

    fn read_rows(&self, m: &MatrixShape, start: usize, rows: usize) -> Result<Cow<'_, [u8]>> {
        self.read.borrow_mut().insert(m.id);
        let b = Mxfp4::block_bytes(1, m.cols);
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
        for _ in 0..rows * cols / 32 {
            raw.extend((0..16).map(|_| lcg(&mut s) as u8));
            raw.push(BIAS + (lcg(&mut s) % 12) as u8);
        }
        self.raw.insert(id, raw);
    }

    fn tile(&self, m: &MatrixShape) -> Mxfp4Tile {
        Mxfp4::decode(m.rows, m.cols, &self.raw[&m.id]).unwrap()
    }

    fn gemm(&self, m: &MatrixShape, x: &[Fp]) -> Vec<Fp> {
        let x: Vec<i16> = x.iter().map(|&v| fp_to_centered_i64(v) as i16).collect();
        self.tile(m).product(&x).into_iter().map(fp_from_i64).collect()
    }
}

fn acts(t: usize, d: usize, seed: u64) -> Vec<Fp> {
    let mut s = seed;
    (0..t * d).map(|_| fp_from_i64((lcg(&mut s) % 255) as i64 - 127)).collect()
}

fn tr() -> Transcript {
    Transcript::new(b"segmented-test")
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

    // One scale and one element byte changed in the prover's weights, with its own consistent output.
    for at in [2 * 17 + 16, 2 * 17 + 3] {
        let mut forged = mem.clone();
        let b = &mut forged.raw.get_mut(&ms[0].id).unwrap()[at];
        *b ^= 1;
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

#[test]
fn folded_ragged_group_is_weightless_and_canonical() {
    let (mem, ms) = two_layers();
    let cp = FoldedCheckpoint::build(&mem, &ms).unwrap();
    // Two 37 x 384 matrices and one 5 x 128. Per-axis padding would need 17 bits.
    assert_eq!(cp.num_vars(), 15);
    let pin = cp.digest();
    let data: Vec<_> = ms.iter().map(|m| {
        let x = acts(3, m.cols, 5);
        let y = mem.gemm(m, &x);
        (x, y)
    }).collect();
    let mut ps: Vec<_> = ms.iter().zip(&data).map(|(m, (x, y))| Projection { id: m.id, t_tok: 3, x, y }).collect();
    let mut tp = tr();
    let pf = cp.prove(&mut tp, &mem, &ps).unwrap();
    let wire = pf.to_bytes();
    let ids: Vec<_> = ps.iter().map(|p| p.id).collect();
    assert!(wire.len() <= folded::proof_bytes_bound(&ms, &ids).unwrap());
    let got = FoldedProof::from_bytes(&wire).unwrap();
    assert_eq!(pf, got);
    let mut tv = tr();
    got.verify(&mut tv, &pin, &ps).unwrap();
    assert_eq!(tp.digest(), tv.digest());
    assert!(FoldedProof::from_bytes(&wire[..wire.len()-1]).is_err());
    let mut longer = wire.clone();
    longer.push(0);
    assert!(FoldedProof::from_bytes(&longer).is_err());
    // The root, the count of out-of-domain values, the first of them, and every 97th byte after.
    for i in [0, 50, 58].into_iter().chain((59..wire.len()).step_by(97)).chain([wire.len() - 1]) {
        let mut bad = wire.clone();
        bad[i] ^= 1;
        assert!(FoldedProof::from_bytes(&bad).and_then(|p| p.verify(&mut tr(), &pin, &ps)).is_err(), "byte {i}");
    }
    // The same proof under a header with another out-of-domain value is another group: its digest
    // differs, and a verifier pinning that digest refuses the proof too, since the digest seeds
    // the transcript (`dsig_whir::lift` has the case of an opening made for changed values).
    let mut other = wire.clone();
    other[58] ^= 1;
    let other = FoldedProof::from_bytes(&other).unwrap();
    assert_ne!(other.digest(), pin);
    assert!(other.verify(&mut tr(), &other.digest(), &ps).is_err());
    let mut wrong = pin;
    wrong[0] ^= 1;
    assert!(pf.verify(&mut tr(), &wrong, &ps).is_err());
    assert!(pf.verify(&mut tr(), &pin, &ps[1..]).is_err());
    ps.swap(0, 1);
    assert!(pf.verify(&mut tr(), &pin, &ps).is_err());
    ps.swap(0, 1);
    let mut y = ps[0].y.to_vec();
    y[36] += Fp::ONE;
    ps[0].y = &y;
    assert!(pf.verify(&mut tr(), &pin, &ps).is_err());
}

#[test]
fn folded_router_uses_fixed_roster_but_only_reads_active_experts() {
    let (mem, ms) = moe();
    let cp = FoldedCheckpoint::build(&mem, &ms).unwrap();
    let pin = cp.digest();
    let x = acts(2, 128, 3);
    let logits = mem.gemm(&ms[0], &x);
    let block = MoeBlock { router: ms[0].id, slots: &[0, 1], experts: 16, k: 3, t_tok: 2, x: &x, logits: &logits };
    let routes = block.routes().unwrap();
    let mut outputs: Vec<_> = block.expert_inputs(&routes).into_iter().map(|(id, _, x)| {
        ExpertOutput { id, y: mem.gemm(ms.iter().find(|m| m.id == id).unwrap(), &x) }
    }).collect();
    let routed = Routed { block, outputs: &outputs, down: None };
    mem.read.borrow_mut().clear();
    let pf = routed.prove(&mut tr(), &cp, &mem).unwrap();
    let mut want: BTreeSet<_> = outputs.iter().map(|o| o.id).collect();
    want.insert(block.router);
    assert_eq!(*mem.read.borrow(), want);
    routed.verify(&mut tr(), &pin, &pf).unwrap();

    // A second token batch under the *same* precommitted roster.
    let x2 = acts(2, 128, 45);
    let logits2 = mem.gemm(&ms[0], &x2);
    let second = MoeBlock { x: &x2, logits: &logits2, ..block };
    let routes2 = second.routes().unwrap();
    assert_ne!(routes, routes2);
    let outs2: Vec<_> = second.expert_inputs(&routes2).into_iter().map(|(id, _, x)| {
        ExpertOutput { id, y: mem.gemm(ms.iter().find(|m| m.id == id).unwrap(), &x) }
    }).collect();
    let again = Routed { block: second, outputs: &outs2, down: None };
    let pf2 = again.prove(&mut tr(), &cp, &mem).unwrap();
    again.verify(&mut tr(), &pin, &pf2).unwrap();
    assert!(again.verify(&mut tr(), &pin, &pf).is_err());
    let mut bad = logits.clone();
    bad[0] += Fp::ONE;
    let changed = Routed { block: MoeBlock { logits: &bad, ..block }, outputs: &outputs, down: None };
    assert!(changed.verify(&mut tr(), &pin, &pf).is_err());
    outputs[0].id.expert ^= 1;
    assert!(Routed { block, outputs: &outputs, down: None }.verify(&mut tr(), &pin, &pf).is_err());
}

#[test]
fn fp_zoda_tile_recovery_and_ext5_segment_claims() {
    use fp_zoda::{Axis, Target};
    let (mem, ms) = two_layers();
    let m = ms[0];
    let man = Manifest::build_fp_zoda(&mem, &[m]).unwrap();
    let root = man.root();
    let x = acts(3, m.cols, 89);
    let y = mem.gemm(&m, &x);
    let p = Projection { id: m.id, t_tok: 3, x: &x, y: &y };
    for target in [Target::Das80, Target::Das128, Target::Qrom128] {
        let auth = TileAuth::FpZoda(target);
        let (mut tp, mut tv) = (tr(), tr());
        let mut pf = prove_segment(&mut tp, &man, &mem, &p, auth).unwrap();
        assert!(pf.openings.is_empty());
        assert_eq!(pf.fp_samples.len(), 3);
        verify_segment(&mut tv, &root, NO_SOURCE, &p, auth, &pf).unwrap();
        assert_eq!(tp.digest(), tv.digest());
        pf.fp_samples[2].w[1] += B61Ext5::ONE;
        assert!(verify_segment(&mut tr(), &root, NO_SOURCE, &p, auth, &pf).is_err());
        pf.fp_samples.pop();
        assert!(verify_segment(&mut tr(), &root, NO_SOURCE, &p, auth, &pf).is_err());
    }
    let (start, rows) = m.tile(2);
    let raw = mem.read_rows(&m, start, rows).unwrap();
    let w = Mxfp4::decode(rows, m.cols, &raw).unwrap();
    let st = fp_zoda_tile(&m, &w).unwrap();
    let ids: Vec<_> = (0..16).map(|i| 4*i+3).collect();
    let strips = st.strips(Axis::Rows, &ids).unwrap();
    let pin = man.entries()[2].fp_zoda.unwrap();
    let table = fp_zoda_plan(&m).unwrap().recover(&pin, Axis::Rows, &ids, &strips).unwrap();
    for (i, &v) in table.iter().enumerate() {
        let (r, c) = (i / 512, i % 512);
        assert_eq!(v, if r < rows && c < m.cols { fp_from_i64(w.weight(r, c)) } else { Fp::ZERO });
    }
}

#[test]
fn folded_single_row_and_duplicate_matrix_use_independent_activations() {
    let mut src = Mem::default();
    let m = MatrixShape { id: id(2, 5, DENSE), rows: 1, cols: 384, tile_rows: 1 };
    src.add(m.id, m.rows, m.cols, 9);
    let w = src.tile(&m);
    let acts1 = acts(1, m.cols, 41);
    let acts5 = acts(5, m.cols, 19);
    let dense = |x: &[Fp]| -> Vec<Fp> {
        x.chunks_exact(m.cols).map(|row| row.iter().enumerate()
            .map(|(k,&a)| a * fp_from_i64(w.weight(0, k))).sum()).collect()
    };
    let (y1, y5) = (dense(&acts1), dense(&acts5));
    let ps = [
        Projection { id: m.id, t_tok: 1, x: &acts1, y: &y1 },
        Projection { id: m.id, t_tok: 5, x: &acts5, y: &y5 },
    ];
    let cp = FoldedCheckpoint::build(&src, &[m]).unwrap();
    // 384 cells, laid in the smallest table that has a lifted plan.
    assert_eq!(cp.num_vars(), 10);
    let pin = cp.digest();
    let first = cp.prove(&mut tr(), &src, &ps).unwrap();
    first.verify(&mut tr(), &pin, &ps).unwrap();
    // The commitment is opened by reference: the same batch again is the same proof, and another
    // batch is opened from the same state.
    assert_eq!(cp.prove(&mut tr(), &src, &ps).unwrap(), first);
    let again = [ps[1]];
    let second = cp.prove(&mut tr(), &src, &again).unwrap();
    second.verify(&mut tr(), &pin, &again).unwrap();
    assert!(second.verify(&mut tr(), &pin, &ps).is_err());
    assert_eq!(second.opening.rows.len(), 8 * 2, "eight row values for each of the batch's two subcube claims");
    let b = first.to_bytes();
    for i in 0..b.len() {
        assert!(FoldedProof::from_bytes(&b[..i]).is_err());
    }
    let mut x = acts5.clone();
    x[1] += Fp::ONE;
    let bad = [ps[0], Projection { x: &x, ..ps[1] }];
    assert!(first.verify(&mut tr(), &pin, &bad).is_err());
}

#[test]
fn folded_layer_wire_budgets_include_the_roster_and_all_claims() {
    let layer: Vec<_> = [(6144, 5120), (10240, 5120), (5120, 17408), (17408, 5120), (17408, 5120), (5120, 6144)]
        .into_iter().enumerate().map(|(s,(r,c))| MatrixShape::tiled(id(0,s as u32,DENSE), r,c,22)).collect();
    let mut qwen = vec![MatrixShape::tiled(id(0,9,DENSE), 128,2048,22)];
    for e in 0..8 {
        for s in 0..2 { qwen.push(MatrixShape::tiled(id(0,s,e), 768,2048,22)); }
        qwen.push(MatrixShape::tiled(id(0,2,e), 2048,768,22));
    }
    for group in [&layer,&qwen] {
        let ids: Vec<_> = group.iter().map(|m|m.id).collect();
        let bound = folded::proof_bytes_bound(group, &ids).unwrap();
        eprintln!("{} matrices, at most {bound} B", group.len());
        assert!(bound < 1_000_000);
    }
}

/// The kernels against the definition: every code, shifts from none to the largest, a zero block with any scale.
#[test]
fn mxfp4_kernels_equal_the_entrywise_sums() {
    let (rows, cols) = (151, 96);
    let mut s = 3;
    let mut raw: Vec<u8> = Vec::new();
    for i in 0..rows * cols / 32 {
        raw.extend((0..16).map(|j| if i == 5 { 0x80 } else { (lcg(&mut s) as u8) ^ j }));
        raw.push(if i == 5 { 7 } else { BIAS + (lcg(&mut s) % 29) as u8 });
    }
    let w = Mxfp4::decode(rows, cols, &raw).unwrap();
    let eq: Vec<B61Ext5> = eq_evals(&(0..8).map(|i| B61Ext5::from_u64s([lcg(&mut s), i, lcg(&mut s) << 27, 1, 9])).collect::<Vec<_>>());
    let naive: Vec<B61Ext5> =
        (0..cols).map(|c| (0..rows).fold(B61Ext5::ZERO, |a, r| a + eq[r].mul_base(fp_from_i64(w.weight(r, c))))).collect();
    assert_eq!(w.bind_rows(&eq), naive);
    assert_eq!(w.bind_rows_portable(&eq), naive);
    let mut cells = vec![Fp::ZERO; 256 * 128];
    w.fill(&mut cells, 7);
    let mut most = 0;
    for (i, v) in cells.iter().enumerate() {
        let (r, c) = (i / 128, i % 128);
        let want = if r < rows && c < cols { w.weight(r, c) } else { 0 };
        assert_eq!(*v, fp_from_i64(want));
        most = most.max(want.unsigned_abs());
    }
    assert_eq!(w.magnitude(), most);
    let x: Vec<i16> = (0..3 * cols).map(|i| if i < cols { i16::MIN } else { lcg(&mut s) as i16 }).collect();
    let y = w.product(&x);
    for (i, v) in y.iter().enumerate() {
        let (t, r) = (i / rows, i % rows);
        assert_eq!(*v, (0..cols).map(|c| w.weight(r, c) * i64::from(x[t * cols + c])).sum::<i64>());
    }
    // A scale outside the unit's range, and NaN even over zeros.
    for (at, v) in [(16, BIAS - 1), (16, BIAS + 29), (16, 255), (5 * 17 + 16, 255)] {
        let mut bad = raw.clone();
        bad[at] = v;
        assert!(Mxfp4::decode(rows, cols, &bad).is_err());
    }
    assert_eq!(TWICE.map(|v| v.unsigned_abs())[..8], TWICE.map(|v| v.unsigned_abs())[8..]);
}
