// Replay all public registration work against a *completed* experiment.
// Old session seeds are used only to reconstruct public uploads. This job
// has no activation inputs, creates no queries and cannot consume slots.
include!("weights.rs");
use dark_pouw::{
    par::par_map,
    stream_reinspire::{epoch_batch::BsgsEpochBatch, *},
    xof::SeedSource,
};
use std::io::Write;
extern "C" {
    fn correlate_public(
        raw: *const u8,
        k: usize,
        n: usize,
        windows: *const i64,
        cols: *const *mut u64,
    ) -> f64;
}
fn gpu_stage(
    i: usize,
    line: &str,
    file: &mut File,
    cfg: &BsgsSubringConfig,
) -> (Vec<Vec<u64>>, f64) {
    let dims: Vec<usize> = line
        .split_whitespace()
        .map(|v| v.parse().unwrap())
        .collect();
    let k = dims[0];
    let n: usize = dims[1..].chunks(2).map(|p| p[1]).sum();
    assert!(matches!(k, 5120 | 6144 | 17408) && matches!(n, 5120 | 14336 | 16384 | 34816));
    assert_eq!((cfg.n, cfg.d_feat), (2048, 32));
    let mut raw = Vec::with_capacity(k * n / 128 * 28);
    for part in dims[1..].chunks_exact(2) {
        file.seek(SeekFrom::Start(part[0] as u64)).unwrap();
        let offset = raw.len();
        raw.resize(offset + part[1] * (k / 128) * 28, 0);
        file.read_exact(&mut raw[offset..]).unwrap();
    }
    let mut a = Vec::with_capacity(k / 32 * (2048 + 31));
    for b in 0..k / 32 {
        let offset = a.len();
        for v in expand_bsgs_a_block(&[19; 32], cfg, i as u64, b) {
            a.push(if v <= Q_STREAM / 2 {
                v as i64
            } else {
                v as i64 - Q_STREAM as i64
            });
        }
        for j in 0..31 {
            a.push(-a[offset + j]);
        }
    }
    let mut cols = vec![vec![0u64; 2048]; n];
    let ptrs: Vec<_> = cols.iter_mut().map(|col| col.as_mut_ptr()).collect();
    assert_eq!((a.len(), raw.len()), (k / 32 * 2079, k * n / 128 * 28));
    // SAFETY: input and output dimensions checked above. Each output
    // points to its own polynomial and the call is synchronous.
    let ms = unsafe { correlate_public(raw.as_ptr(), k, n, a.as_ptr(), ptrs.as_ptr()) };
    (cols, ms * 0.001)
}

// This is an equivalence check, not a cache authentication protocol. The
// saved reference masks inside this private run are the acceptance oracle.
fn replay(engine: &BsgsSubringEngine, batch: &BsgsEpochBatch) {
    let cfg = BsgsSubringConfig::everyday80();
    let block = digit_cache::block_bytes(&cfg).unwrap();
    let mut totals = [0.; 3];
    let mut cells = 0;
    let mut bytes = 0;
    let start = Instant::now();
    for i in (3..256).step_by(4) {
        let old = std::fs::read(format!("layer-{i}")).unwrap();
        let len = u64::from_le_bytes(old[..8].try_into().unwrap()) as usize;
        let rec = BsgsSketchRecord::decode(&old[8..8 + len]).unwrap();
        assert_eq!(
            (rec.layer.layer, rec.layer.k, rec.layer.n_cols),
            (i as u64, 17408, 5120)
        );
        let (raw, read) = timed(|| std::fs::read(format!("public-down/{i}")).unwrap());
        assert_eq!(raw.len(), block * rec.layer.out_blocks);
        bytes += raw.len();
        let (blocks, decode) = timed(|| {
            par_map(rec.layer.out_blocks, |ob| {
                digit_cache::decode(
                    &cfg,
                    &raw[ob * block..ob * block + block],
                    &rec.mask.a_pub[ob],
                )
                .unwrap()
            })
        });
        let (out, apply) = timed(|| {
            batch
                .prestage_blocks(engine, &blocks, rec.layer.n_cols)
                .unwrap()
        });
        cells += compare(&old[8 + len..], out, i);
        for (v, d) in totals.iter_mut().zip([read, decode, apply]) {
            *v += d;
        }
    }
    assert_eq!((cells, bytes), (64 * 5120 * 64 * 2, 64 * 160 * block));
    println!(
        "replay 64 cells={cells} bytes={bytes} times={totals:?} wall={:.4}",
        start.elapsed().as_secs_f64()
    );
}

fn compare(reference: &[u8], out: Vec<BsgsPrestagedMasks>, i: usize) -> u64 {
    let mut expected = reference.chunks_exact(8);
    let mut count = 0;
    for m in out {
        for v in m.m_blocks.into_iter().flatten() {
            assert_eq!(
                v,
                u64::from_le_bytes(expected.next().unwrap().try_into().unwrap()),
                "wrong mask at {i}"
            );
            count += 1;
        }
    }
    assert!(expected.len() == 0 && expected.remainder().is_empty());
    count
}
fn main() {
    let cfg = BsgsSubringConfig::everyday80();
    let start = Instant::now();
    let public: Vec<_> = (0..2)
        .map(|id| {
            assert!(std::path::Path::new(&format!("claimed-{id}")).is_file());
            let seed = std::fs::read(format!("private-{id}")).unwrap();
            assert_eq!(seed.len(), 32);
            BsgsSubringSession::new(&cfg, &[19; 32], &SeedSource::FixedForBenchmark(&seed))
                .unwrap()
                .ksk()
                .clone()
        })
        .collect();
    let engine = BsgsSubringEngine::new(&cfg, &[19; 32]).unwrap();
    let batch = BsgsEpochBatch::new(&cfg, &public).unwrap();
    if std::env::args().nth(1).as_deref() == Some("--replay-down") {
        return replay(&engine, &batch);
    }
    let (send, recv) = std::sync::mpsc::sync_channel(0);
    let source = std::thread::spawn(move || {
        let mut file = File::open(std::env::args_os().nth(1).unwrap()).unwrap();
        let index = std::fs::read_to_string("index").unwrap();
        assert_eq!(index.lines().count(), 256);
        for (i, line) in index.lines().enumerate() {
            let ((cols, kernel), elapsed) = timed(|| gpu_stage(i, line, &mut file, &cfg));
            send.send((i, cols, kernel, elapsed)).unwrap();
        }
    });
    let mut total = [0.; 6];
    let mut cache_bytes = 0;
    let mut count = 0;
    let mut masks = 0;
    let mut saved = 0;
    let retain = std::env::var_os("RETAIN_DOWN").is_some();
    if retain {
        std::fs::create_dir("public-down").unwrap();
    }
    for (i, cols, kernel, gpu) in recv {
        assert_eq!(i, count);
        let ((blocks, mask), fold) = timed(|| engine.compile_coefficients(&cols).unwrap());
        let n = cols.len();
        drop(cols);
        let bytes = std::fs::read(format!("layer-{i}")).unwrap();
        let len = u64::from_le_bytes(bytes[..8].try_into().unwrap()) as usize;
        let rec = BsgsSketchRecord::decode(&bytes[8..8 + len]).unwrap();
        assert_eq!(rec.layer.layer, i as u64);
        assert_eq!(rec.layer.n_cols, n);
        assert!(mask == rec.mask, "different public polynomial at {i}");
        let (packed, encode) = timed(|| {
            par_map(blocks.len(), |j| {
                digit_cache::encode(&cfg, &blocks[j]).unwrap()
            })
        });
        let size: usize = packed.iter().map(Vec::len).sum();
        cache_bytes += size;
        if retain && i % 4 == 3 {
            let mut f = File::create_new(format!("public-down/{i}")).unwrap();
            for b in &packed {
                f.write_all(b).unwrap();
            }
            saved += size;
        }
        let (restored, decode) = timed(|| {
            par_map(blocks.len(), |j| {
                digit_cache::decode(&cfg, &packed[j], &mask.a_pub[j]).unwrap()
            })
        });
        for (a, b) in blocks.iter().zip(&restored) {
            assert!(a.d1 == b.d1 && a.d2 == b.d2 && a.a_pub == b.a_pub);
        }
        drop(blocks);
        drop(packed);
        let (out, apply) = timed(|| batch.prestage_blocks(&engine, &restored, n).unwrap());
        masks += compare(&bytes[8 + len..], out, i);
        for (t, d) in total
            .iter_mut()
            .zip([kernel, gpu, fold, encode, decode, apply])
        {
            *t += d;
        }
        count += 1;
        println!("rebuild {i} {n} {kernel:.5} {gpu:.5} {fold:.5} {encode:.5} {decode:.5} {apply:.5} {:.3}",start.elapsed().as_secs_f64());
    }
    source.join().unwrap();
    assert_eq!(
        (count, masks, cache_bytes),
        (256, 499122176u64, 65135443968usize)
    );
    println!(
        "matched {count} {masks} {cache_bytes} saved={saved} times={total:?} wall={:.4}",
        start.elapsed().as_secs_f64()
    );
}

#[test]
fn vulkan_public_coefficients_include_negacyclic_wrap() {
    const K: usize = 128;
    const N: usize = 64;
    const R: usize = 2048;
    let mut raw = vec![];
    let mut trits = vec![];
    for j in 0..N {
        let t = std::array::from_fn(|i| match j {
            0 => (i == 0) as i8,
            1 => -((i == 127) as i8),
            _ => ((i * 7 + j * 11 + i * j / 19) % 3) as i8 - 1,
        });
        trits.push(t);
        raw.extend(bonsai_model::algebraic::pack_ptq1_0_block(&t, 0x3c00));
    }
    let h = (Q_STREAM / 2) as i64;
    let value = |b: usize, t: usize| {
        [0, 1, -1, h, -h, h - 1, -h + 1, 259, -129, 128][(b + 7 * t + t / 13) % 10]
    };
    let mut tape = vec![];
    for b in 0..K / 32 {
        for t in 0..R {
            tape.push(value(b, t));
        }
        for t in 0..31 {
            tape.push(-value(b, t));
        }
    }
    let mut got = vec![vec![0u64; R]; N];
    let ptrs: Vec<_> = got.iter_mut().map(|v| v.as_mut_ptr()).collect();
    // SAFETY: exact packed shape, R+31 coefficients per input tile, N distinct outputs.
    unsafe {
        correlate_public(raw.as_ptr(), K, N, tape.as_ptr(), ptrs.as_ptr());
    }
    for (j, col) in got.iter().enumerate() {
        for (t, &v) in col.iter().enumerate() {
            let mut s = 0i128;
            for i in 0..K {
                let u = t + i % 32;
                let a = if u < R {
                    value(i / 32, u)
                } else {
                    -value(i / 32, u - R)
                };
                s += a as i128 * trits[j][i] as i128 * 127;
            }
            assert_eq!(
                v,
                s.rem_euclid(Q_STREAM as i128) as u64,
                "col {j} shift {t}"
            );
        }
    }
}
