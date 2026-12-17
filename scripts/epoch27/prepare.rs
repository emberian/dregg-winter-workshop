include!("weights.rs");
use dark_pouw::{stream_reinspire::*, xof::SeedSource};
use std::io::Write;
fn main() {
    let mut f = File::open(std::env::args_os().nth(1).unwrap()).unwrap();
    let cfg = BsgsSubringConfig::everyday80();
    let crs = [19; 32];
    let start = Instant::now();
    // Trusted buyer offline job. Generate two independent sessions before
    // reading any activation. Give the public contraction only serialized
    // key-switch material. The sketch and job directory remain buyer-only.
    let uploads: [_; 2] = std::array::from_fn(|id| {
        let seed = SeedSource::OsEntropy.draw(b"isolated-epoch-probe");
        let mut file = File::create_new(format!("private-{id}")).unwrap();
        file.write_all(&seed).unwrap();
        file.sync_all().unwrap();
        let (session, t) = timed(|| {
            BsgsSubringSession::new(&cfg, &crs, &SeedSource::FixedForBenchmark(&seed)).unwrap()
        });
        let bytes = session.ksk().to_bytes(&cfg);
        println!("key {id} {t} {}", bytes.len());
        BsgsSubringKskUpload::from_bytes(&bytes, &cfg).unwrap()
    });
    assert_ne!(uploads[0], uploads[1]);
    let (batch, key_ntt) = timed(|| epoch_batch::BsgsEpochBatch::new(&cfg, &uploads).unwrap());
    println!("upload_transform_s {key_ntt:.6}");
    let idx = std::fs::read_to_string("index").unwrap();
    assert_eq!(idx.lines().count(), 256);
    println!("threads {}", dark_pouw::par::num_threads());
    for (i, line) in idx.lines().enumerate() {
        let path = format!("layer-{i}");
        assert!(!std::path::Path::new(&path).exists());
        let t = Instant::now();
        let (w, load) = timed(|| weights(&mut f, line));
        let ((srv, mask), compile) =
            timed(|| BsgsSubringServerLayer::setup(&cfg, &crs, i as u64, &w).unwrap());
        assert!(srv.public.msg_abs_max as u64 >= 511 * w.col_l1_max);
        let (sketch, sk) = timed(|| {
            if std::env::var("EPOCH_PHASE32").as_deref() == Ok("1") {
                srv.build_seeded_sketch(&w, &SeedSource::OsEntropy, 3)
            } else {
                srv.build_sketch(&w, &SeedSource::OsEntropy, 3)
            }
            .unwrap()
        });
        let record = BsgsSketchRecord::new(srv.public, mask, sketch)
            .unwrap()
            .encode()
            .unwrap();
        let mut out = std::io::BufWriter::new(File::create_new(format!("part-{i}")).unwrap());
        out.write_all(&(record.len() as u64).to_le_bytes()).unwrap();
        out.write_all(&record).unwrap();
        let (masks, pk) = timed(|| batch.prestage(&srv).unwrap());
        for pre in masks {
            for blk in pre.m_blocks {
                for x in blk {
                    out.write_all(&x.to_le_bytes()).unwrap();
                }
            }
        }
        out.flush().unwrap();
        std::fs::rename(format!("part-{i}"), &path).unwrap();
        println!(
            "batch {i} {} {} {} {} {load:.4} {compile:.4} {sk:.4} {pk:.4} {:.4} {:.4}",
            w.k,
            w.n,
            srv.digit_table_bytes(),
            record.len(),
            t.elapsed().as_secs_f64(),
            start.elapsed().as_secs_f64()
        );
    }
}
