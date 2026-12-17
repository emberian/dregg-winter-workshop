//! Buyer-only local preparation. Use the independently registered layer
//! parameters, discarding the original probe records. New keys, new probes.
//! The optional down-projection cache must come from the trusted local GPU
//! rebuild. No previous key or personalized mask is opened or reissued.
include!("weights.rs");
include!("tiled.rs");
use dark_pouw::{
    par::par_map,
    stream_reinspire::{epoch_batch::BsgsEpochBatch, *},
    xof::SeedSource,
};
use std::io::Write;
include!("correlations.rs");

fn main() {
    let model = std::env::args_os().nth(1).unwrap();
    let trusted = std::path::PathBuf::from(std::env::args_os().nth(2).unwrap());
    let cfg = BsgsSubringConfig::everyday80();
    let crs = [19u8; 32];
    let start = Instant::now();
    let public: [_; 2] = std::array::from_fn(|id| {
        let seed = SeedSource::OsEntropy.draw(b"window-offline");
        let mut file = File::create_new(format!("private-{id}")).unwrap();
        file.write_all(&seed).unwrap();
        file.sync_all().unwrap();
        let sess =
            BsgsSubringSession::new(&cfg, &crs, &SeedSource::FixedForBenchmark(&seed)).unwrap();
        BsgsSubringKskUpload::from_bytes(&sess.ksk().to_bytes(&cfg), &cfg).unwrap()
    });
    assert_ne!(public[0], public[1]);
    let batch = BsgsEpochBatch::new(&cfg, &public).unwrap();
    let engine = BsgsSubringEngine::new(&cfg, &crs).unwrap();
    let idx = std::fs::read_to_string("index").unwrap();
    assert_eq!(idx.lines().count(), 256);
    let cached = std::path::Path::new("public-down").is_dir();
    let (tx, rx) = std::sync::mpsc::sync_channel(0);
    let gpu_file = model.clone();
    let source = std::thread::spawn(move || {
        let mut file = File::open(gpu_file).unwrap();
        let idx = std::fs::read_to_string("index").unwrap();
        for (i, line) in idx.lines().enumerate() {
            if cached && i % 4 == 3 {
                continue;
            }
            let ((cols, kernel), elapsed) = timed(|| gpu_stage(i, line, &mut file, &cfg));
            tx.send((i, cols, kernel, elapsed)).unwrap();
        }
    });
    let mut file = File::open(model).unwrap();
    let mut totals = [0.; 6];
    for (i, line) in idx.lines().enumerate() {
        let mut f = File::open(trusted.join(format!("layer-{i}"))).unwrap();
        let mut b = [0; 8];
        f.read_exact(&mut b).unwrap();
        let mut data = vec![0; usize::try_from(u64::from_le_bytes(b)).unwrap()];
        f.read_exact(&mut data).unwrap();
        let r = BsgsSketchRecord::decode(&data).unwrap();
        data.fill(0);
        let lp = &r.layer;
        assert_eq!((lp.layer, lp.seed, lp.config), (i as u64, crs, cfg));
        let (w, load) = timed(|| tiled(&mut file, line));
        let (mut kernel, mut producer) = (0., 0.);
        let (blocks, fold) = if cached && i % 4 == 3 {
            timed(|| {
                let block = digit_cache::block_bytes(&cfg).unwrap();
                let raw = std::fs::read(format!("public-down/{i}")).unwrap();
                assert_eq!(raw.len(), block * lp.out_blocks);
                par_map(lp.out_blocks, |j| {
                    digit_cache::decode(&cfg, &raw[block * j..block * (j + 1)], &r.mask.a_pub[j])
                        .unwrap()
                })
            })
        } else {
            let (id, cols, d, e) = rx.recv().unwrap();
            assert_eq!(i, id);
            kernel = d;
            producer = e;
            timed(|| engine.compile_coefficients(&cols).unwrap().0)
        };
        let (srv, mask) = BsgsSubringServerLayer::from_trusted_blocks(lp, &w, blocks).unwrap();
        assert!(r.mask == mask);
        drop(r);
        let (sketch, sk) = timed(|| {
            srv.build_seeded_sketch(&w, &SeedSource::OsEntropy, 3)
                .unwrap()
        });
        let (personal, apply) = timed(|| batch.prestage(&srv).unwrap());
        let mut record = BsgsSketchRecord::new(srv.public, mask, sketch)
            .unwrap()
            .encode()
            .unwrap();
        let temp = format!("part-{i}");
        let name = format!("layer-{i}");
        assert!(!std::path::Path::new(&name).exists());
        let mut out = std::io::BufWriter::new(File::create_new(&temp).unwrap());
        out.write_all(&(record.len() as u64).to_le_bytes()).unwrap();
        out.write_all(&record).unwrap();
        record.fill(0);
        for mask in personal {
            for v in mask.m_blocks.into_iter().flatten() {
                out.write_all(&v.to_le_bytes()).unwrap();
            }
        }
        out.flush().unwrap();
        std::fs::rename(temp, name).unwrap();
        for (total, t) in totals
            .iter_mut()
            .zip([load, kernel, producer, fold, sk, apply])
        {
            *total += t;
        }
        println!("{i} {:.4} {totals:?}", start.elapsed().as_secs_f64());
    }
    source.join().unwrap();
}
