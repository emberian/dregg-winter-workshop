//! Server-side cost of a two-server DPF-PIR read over N records of W = 61 bits:
//! one full-domain DPF evaluation (hfhss fixed-key AES GGM, early termination at 8 slots per leaf)
//! plus the inner product of the expanded shares with the database. This is the linear scan a
//! garbled RAM lookup has to beat. Single thread; the answer is checked to reconstruct the record.
use dark_nonlin::aes_ggm::{vdpf_eval_full_into, vdpf_gen, AesGgm, VdpfScratch};
use dark_nonlin::field61::{fp61_reduce128, P61};
use std::time::Instant;

fn main() {
    let g = AesGgm::new();
    eprintln!("aes backend: {:?}", g.backend());
    for bits in [12usize, 14, 16, 18, 19] {
        let n = 1usize << bits;
        let db: Vec<u64> = (0..n as u64).map(|i| (i.wrapping_mul(0x9E3779B97F4A7C15) >> 3) % P61).collect();
        let alpha = (n * 5 / 7) | 1;
        let (k0, k1) = vdpf_gen(&g, bits, alpha, &[1], [7u8; 16], [9u8; 16]);
        let mut out0 = vec![0u64; n];
        let mut out1 = vec![0u64; n];
        let mut sc = VdpfScratch::new();
        let reps = (1usize << 24) / n;
        let answer = |out: &[u64]| -> u64 {
            let mut acc: u128 = 0;
            for (chunk_o, chunk_d) in out.chunks(64).zip(db.chunks(64)) {
                let mut s: u128 = 0;
                for (o, d) in chunk_o.iter().zip(chunk_d) {
                    s += (*o as u128) * (*d as u128);
                }
                acc += fp61_reduce128(s) as u128;
            }
            fp61_reduce128(acc)
        };
        // Correctness: the two answers reconstruct db[alpha].
        vdpf_eval_full_into(&g, &k0, &mut out0, &mut sc);
        vdpf_eval_full_into(&g, &k1, &mut out1, &mut sc);
        let rec = (answer(&out0) + answer(&out1)) % P61;
        assert_eq!(rec, db[alpha], "PIR reconstruction failed at 2^{bits}");
        let t = Instant::now();
        let mut sink = 0u64;
        for _ in 0..reps {
            vdpf_eval_full_into(&g, &k0, &mut out0, &mut sc);
            sink ^= answer(&out0);
        }
        let ns = t.elapsed().as_secs_f64() * 1e9 / (reps * n) as f64;
        println!("{{\"log2_n\": {bits}, \"ns_per_record\": {ns:.3}, \"us_per_query\": {:.1}, \"sink\": {}}}", ns * n as f64 / 1e3, sink & 1);
    }
}
