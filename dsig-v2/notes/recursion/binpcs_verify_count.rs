//! Data for the count of the `BinPcs` verifier as a program: honest openings at plan rows, the
//! distinct fibers, siblings and Merkle hashes per stage, and the Rust verifier's operation counts
//! (`--features opcount`). Writes each case in `BinPcsVerifyKatData.lean`'s line format.
use dsig_binfield::pcs::{commit, open, verify};
use dsig_binfield::poly::mle_eval_bits;
use dsig_binfield::{BinExt, BinPcsParams, BinTarget, BinTranscript, GF2_64};
use dsig_field::rng::SplitMix64;

fn hex(b: &[u8]) -> String { b.iter().map(|x| format!("{x:02x}")).collect() }
fn rext(r: &mut SplitMix64) -> BinExt { BinExt([(); 5].map(|_| GF2_64(r.next_u64()))) }

fn main() {
    let out = std::env::args().nth(1).expect("output file");
    let mut lines = String::new();
    for &(bits, nc, seed) in &[(13usize, 1usize, 0xC13u64), (17, 1, 0xC17), (17, 3, 0xC17), (22, 1, 0xC22), (22, 2, 0xC22), (24, 1, 0xC24), (27, 1, 0xC27)] {
        let mut rng = SplitMix64::new(seed);
        let p = BinPcsParams::for_target(bits, BinTarget::Classical128).unwrap();
        let words: Vec<u64> = (0..1usize << p.word_vars).map(|_| rng.next_u64()).collect();
        let (comm, st) = commit(&p, &words);
        let claims: Vec<(Vec<BinExt>, BinExt)> = (0..nc).map(|_| { let z: Vec<BinExt> = (0..bits).map(|_| rext(&mut rng)).collect(); let v = mle_eval_bits(&words, &z); (z, v) }).collect();
        let proto = format!("binpcs-count/c{bits}k{nc}").into_bytes();
        let pf = open(&p, &st, &claims, &mut BinTranscript::new(&proto)).unwrap();
        #[cfg(feature = "opcount")]
        let before = dsig_field::opcount::snapshot();
        verify(&p, &comm, &claims, &pf, &mut BinTranscript::new(&proto)).unwrap();
        #[cfg(feature = "opcount")]
        let ops: Vec<u64> = dsig_field::opcount::snapshot().iter().zip(before.iter()).map(|(a, b)| a - b).collect();
        #[cfg(not(feature = "opcount"))]
        let ops: Vec<u64> = vec![];
        let mut n_prev = 0usize;
        let mut stages = String::new();
        for (s, &k) in p.fold_schedule.iter().enumerate() {
            let o = &pf.openings[s];
            let n = if s == 0 { o.base_fibers.len() >> k } else { (o.ext_fibers.len() + n_prev) >> k };
            stages += &format!(" s{s}:k={k},fibers={n},sent={},sibs={},nodes={}", o.base_fibers.len() + o.ext_fibers.len(), o.siblings.len(), n + o.siblings.len() - 1);
            n_prev = n;
        }
        println!("row {bits} claims {nc} rate {} folds {:?} final {} queries {} pow {} d0 {} proof_bytes {} ops {:?}{stages}",
            p.log_inv_rate, p.fold_schedule, p.final_vars, p.queries, p.pow_bits, p.word_vars + p.log_inv_rate, pf.to_bytes().len(), ops);
        let cl: Vec<String> = claims.iter().map(|(z, v)| { let zb: Vec<u8> = z.iter().flat_map(|e| e.to_bytes()).collect(); format!("{}:{}", hex(&zb), hex(&v.to_bytes())) }).collect();
        lines += &format!("case c{bits}k{nc}/honest {} {} {} {} {} ok\n", hex(&proto), hex(&p.descriptor()), hex(&comm.root), cl.join(","), hex(&pf.to_bytes()));
    }
    std::fs::write(out, lines).unwrap();
}
