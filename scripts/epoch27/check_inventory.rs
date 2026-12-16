// Verify a mask producer's work without an encrypted activation or a
// decryption. This offline fixture reads locally generated records only.
// Do not serve the probes to a worker or expose a repeatable verdict oracle.
use dark_pouw::{stream_reinspire::*, xof::SeedSource};
use std::{fs, time::Instant};

fn uploads() -> [BsgsSubringKskUpload; 2] {
    let cfg = BsgsSubringConfig::everyday80();
    std::array::from_fn(|i| {
        // Recover public material from this completed benchmark. A live
        // buyer already holds these uploads. No queries may be issued here.
        assert!(std::path::Path::new(&format!("claimed-{i}")).is_file());
        let seed = fs::read(format!("private-{i}")).unwrap();
        assert_eq!(seed.len(), 32);
        BsgsSubringSession::new(&cfg, &[19; 32], &SeedSource::FixedForBenchmark(&seed))
            .unwrap()
            .ksk()
            .clone()
    })
}
fn main() {
    let keys = uploads();
    let start = Instant::now();
    let mut live_bytes = 0;
    let mut check = 0.;
    let mut negatives = 0;
    for i in 0..256 {
        let bytes = fs::read(format!("layer-{i}")).unwrap();
        let len = u64::from_le_bytes(bytes[..8].try_into().unwrap()) as usize;
        let r = BsgsSketchRecord::decode(&bytes[8..8 + len]).unwrap();
        let lp = &r.layer;
        assert_eq!(
            (lp.layer, lp.config, lp.seed),
            (i as u64, BsgsSubringConfig::everyday80(), [19; 32])
        );
        let key = i / 128;
        let cfg = lp.config;
        let stride = lp.out_blocks * cfg.n * 8;
        let banks = &bytes[8 + len..];
        assert_eq!(banks.len(), 2 * stride);
        let selected = &banks[key * stride..(key + 1) * stride];
        let mut m = Vec::with_capacity(9 * lp.n_cols);
        for t in 0..9 {
            for j in 0..lp.n_cols {
                let offset = 8 * (j / cfg.d_feat * cfg.n + t * cfg.d_feat + j % cfg.d_feat);
                m.push(u64::from_le_bytes(
                    selected[offset..offset + 8].try_into().unwrap(),
                ));
            }
        }
        live_bytes += m.len() * 8;
        let zero = vec![0; 9 * lp.k];
        let before = Instant::now();
        assert!(
            r.sketch.verify_slice(lp, 0, 9, &zero, &m, &keys[key]),
            "matrix {i}"
        );
        check += before.elapsed().as_secs_f64();
        // One negative witness per disposable record. Each must retire the sketch.
        let mut use_key = key;
        let mut slot = 0;
        match i % 4 {
            0 => m[0] = (m[0] + 1) % Q_STREAM,
            1 => {
                m[0] = (m[0] + 1) % Q_STREAM;
                m[lp.n_cols] = (m[lp.n_cols] + Q_STREAM - 1) % Q_STREAM;
            }
            2 => use_key = 1 - key,
            _ => slot = 1,
        }
        assert!(!r
            .sketch
            .verify_slice(lp, slot, 9, &zero, &m, &keys[use_key]));
        assert!(r.sketch.is_retired());
        negatives += 1;
    }
    assert_eq!(live_bytes, 280756224);
    println!("PASS offline inventory matrices=256 slots=2304 bytes={live_bytes} honest_check_s={check:.4} rejects={negatives} wall_with_load_and_negatives_s={:.4}",start.elapsed().as_secs_f64());
}
