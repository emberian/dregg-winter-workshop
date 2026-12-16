// Control: consume the very same inputs through R1. Prepare nine independent
// masks per matrix on the GPU in one visit to its weights, before any query.
include!("weights.rs");
mod kernel;
include!("io.rs");
use dark_pouw::{stream_reinspire::*, xof::SeedSource};
const SEED: [u8; 32] = [19; 32];
extern "C" {
    fn pack(
        i: usize,
        k: usize,
        n: usize,
        w: *const i8,
        key: *const u64,
        out: *mut u64,
        first: bool,
    );
    fn adjoint(i: usize, k: usize, n: usize, w: *const i8, probes: *const u64, out: *mut u64);
}
struct Gpu;
impl LocalR1Adjoint for Gpu {
    fn contract(
        &mut self,
        p: &StreamParams,
        seed: &[u8; 32],
        layer: u64,
        w: &IntWeight,
        probes: &[u64],
        out: &mut [u64],
    ) -> Result<(), StreamError> {
        let len = w.n.div_ceil(2048) * 2048;
        assert_eq!(p, &StreamReinsPireProfile::Everyday80.params());
        assert_eq!(*seed, SEED);
        assert_eq!(
            (w.w.len(), probes.len(), out.len()),
            (w.k * w.n, 2 * len, 34 * len)
        );
        // SAFETY: checked sizes, synchronous helper in this single-threaded driver.
        unsafe {
            adjoint(
                layer as usize,
                w.k,
                w.n,
                w.w.as_ptr(),
                probes.as_ptr(),
                out.as_mut_ptr(),
            );
        }
        Ok(())
    }
}
fn main() {
    let args: Vec<_> = std::env::args().collect();
    let mut file = File::open(&args[1]).unwrap();
    let count: usize = args[2].parse().unwrap();
    assert!((1..=9).contains(&count));
    let cfg = StreamReinsPireProfile::Everyday80.params();
    let idx = std::fs::read_to_string("index").unwrap();
    assert_eq!(idx.lines().count(), 256);
    let (sessions, key_time) = timed(|| {
        (0..count)
            .map(|_| StreamSession::new_single(&cfg, &SEED, &SeedSource::OsEntropy).unwrap())
            .collect::<Vec<_>>()
    });
    let keys: Vec<_> = sessions
        .iter()
        .map(|s| s.upload()[0].flatten_gadget_major())
        .collect();
    eprintln!(
        "keys {} time={key_time} bytes={}",
        count,
        count * cfg.upload_bytes_per_row()
    );
    let mut layers = vec![];
    let mut pack_time = vec![0.; count];
    let mut load_time = 0.;
    let mut adj_time = 0.;
    for (i, line) in idx.lines().enumerate() {
        let ((mw, w), d) = timed(|| {
            (
                Matrix::new(columns(&mut file, line)),
                weights(&mut file, line),
            )
        });
        load_time += d;
        let ((srv, mask, sketch), d) = timed(|| {
            PackedStreamServerLayer::setup_with_local_adjoint(
                &cfg,
                &SEED,
                i as u64,
                &w,
                1,
                cfg.n,
                &SeedSource::OsEntropy,
                2,
                Some(&mut Gpu),
                false,
            )
            .unwrap()
        });
        adj_time += d;
        let mut masks = vec![];
        for (t, key) in keys.iter().enumerate() {
            let mut out = vec![0u64; w.n];
            assert_eq!(key.len(), 2048 * 8);
            let start = Instant::now();
            // SAFETY: a single 58-bit packed key, dense k*n input and n output cells.
            unsafe {
                pack(
                    i,
                    w.k,
                    w.n,
                    w.w.as_ptr(),
                    key.as_ptr(),
                    out.as_mut_ptr(),
                    t == 0,
                );
            }
            pack_time[t] += start.elapsed().as_secs_f64();
            masks.push(out);
        }
        layers.push((mw, srv, mask, sketch, masks));
        if i < 4 || i % 16 == 15 {
            eprintln!(
                "R1 {} load={load_time:.3} adjoint={adj_time:.3} pack={pack_time:?}",
                i + 1
            );
        }
    }
    let mut times = [0.; 3];
    let mut tx = 0;
    let mut rx = 0;
    serve(|i, t, k, n, x| {
        let (w, srv, mask, sketch, packs) = &layers[i];
        let out = project(w, k, n, x, |a, _| {
            let mut y = vec![];
            for (dr, row) in a.chunks_exact(k).enumerate() {
                let session = &sessions[t + dr];
                let ((q, p), d) =
                    timed(|| session.query_packed_rows_i16(&srv.public, row, 1).unwrap());
                tx += q.wire_bytes();
                times[0] += d;
                let (r, d) = timed(|| {
                    let b: Vec<_> = q
                        .b_packed
                        .iter()
                        .map(|v| v.rem_euclid(Q_STREAM as i64) as u64)
                        .collect();
                    let mut v = w.scan::<8>(&b, Q_STREAM);
                    for (c, &m) in v.iter_mut().zip(&packs[t + dr]) {
                        *c = (*c + m) % Q_STREAM;
                    }
                    // Same arithmetic boundary as BSGS. No receipt or court evidence.
                    PackedStreamResponse {
                        packed_rows: 1,
                        n_cols: n,
                        b_star: v,
                        y_root: [0; 32],
                    }
                });
                rx += r.wire_bytes();
                times[1] += d;
                let (mut yy, d) = timed(|| {
                    session
                        .verify_and_decrypt_packed(p, &srv.public, &r, mask, sketch)
                        .unwrap()
                });
                times[2] += d;
                y.append(&mut yy);
            }
            y
        });
        if i == 255 {
            eprintln!("pass t={t} cumulative={times:?} tx={tx} rx={rx}");
        }
        out
    });
}
