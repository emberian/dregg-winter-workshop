// Benchmark only. Local directory under a trusted buyer account.
// The opaque worker interface is respond(). Neither the verifier record,
// keys, nor unmasked values may be sent to a provider.
include!("weights.rs");
mod kernel;
mod mask_window;
use mask_window::{Masks, Window};
include!("io.rs");
use dark_pouw::{stream_reinspire::*, xof::SeedSource};
const EPOCH_ROWS: usize = 9;
const CFG_SEED: [u8; 32] = [19; 32];

struct Worker {
    weight: Matrix,
    masks: Masks,
}
impl Worker {
    fn respond(&self, epoch: usize, q: &BsgsSubringBatchQuery) -> BsgsSubringResponse {
        let w = &self.weight;
        assert_eq!(q.k, w.k);
        assert_eq!(q.b_packed.len(), q.active_rows * w.k);
        assert!(q.row_offset + q.active_rows <= 64);
        let mask = self
            .masks
            .rows(epoch, q.row_offset, q.active_rows)
            .expect("unstaged mask slot");
        let a: Vec<_> = q
            .b_packed
            .iter()
            .map(|&x| x.rem_euclid(Q_STREAM as i64) as u64)
            .collect();
        let mut b_star = w.scan_rows::<8>(&a, Q_STREAM);
        for (dr, y) in b_star.chunks_exact_mut(w.n).enumerate() {
            for (j, v) in y.iter_mut().enumerate() {
                let m = mask[dr * w.n + j];
                *v = (*v + m) % Q_STREAM;
            }
        }
        BsgsSubringResponse {
            row_offset: q.row_offset,
            active_rows: q.active_rows,
            n_cols: w.n,
            b_star,
        }
    }
}

// Exactly two precomputed masks per projection in this experiment. The
// separate worker receives no private probes, session secrets or clear x.
// The stdin/stdout pair inherited from the model driver remains buyer-only.
fn run_worker(path: &str) {
    let mut model = File::open(path).unwrap();
    let mut input = BufReader::new(std::io::stdin().lock());
    let mut output = BufWriter::new(std::io::stdout().lock());
    let index = std::fs::read_to_string("index").unwrap();
    let mut workers = Vec::new();
    let mut resident = 0;
    for (i, line) in index.lines().enumerate() {
        let weight = Matrix::new(columns(&mut model, line));
        let masks = Window::benchmark(i, EPOCH_ROWS)
            .receive(weight.n, &mut input)
            .unwrap();
        resident += weight.bytes() + masks.bytes();
        workers.push(Worker { weight, masks });
    }
    assert_eq!(workers.len(), 256);
    eprintln!("worker weights+masks={resident}");
    output.write_all(b"WORKER27").unwrap();
    output.flush().unwrap();
    let mut count = 0;
    let mut elapsed = 0.;
    loop {
        let mut h = [0; 4];
        if input.read(&mut h[..1]).unwrap() == 0 {
            break;
        }
        input.read_exact(&mut h[1..]).unwrap();
        let [i, id, off, rows] = h.map(usize::from);
        let w = &workers[i];
        assert!(id < 2 && rows > 0 && off + rows <= 64);
        let mut data = vec![0; 8 * rows * w.weight.k];
        input.read_exact(&mut data).unwrap();
        let q = BsgsSubringBatchQuery {
            layer: i as u64,
            row_offset: off,
            active_rows: rows,
            k: w.weight.k,
            b_packed: data
                .chunks_exact(8)
                .map(|b| i64::from_le_bytes(b.try_into().unwrap()))
                .collect(),
        };
        let (r, dt) = timed(|| w.respond(id, &q));
        elapsed += dt;
        count += 1;
        for v in r.b_star {
            output.write_all(&v.to_le_bytes()).unwrap();
        }
        output.flush().unwrap();
    }
    assert_eq!(count, 256 * (5 + 1) + 1);
    eprintln!("worker calls={count} scan+add={elapsed:.4}");
}
use std::process::{ChildStdin, ChildStdout, Command, Stdio};
struct Remote {
    tx: BufWriter<ChildStdin>,
    rx: BufReader<ChildStdout>,
    sent: usize,
    received: usize,
}
impl Remote {
    fn respond(
        &mut self,
        epoch: usize,
        q: &BsgsSubringBatchQuery,
        n: usize,
    ) -> BsgsSubringResponse {
        let h = [q.layer as usize, epoch, q.row_offset, q.active_rows]
            .map(|v| u8::try_from(v).unwrap());
        self.tx.write_all(&h).unwrap();
        for v in &q.b_packed {
            self.tx.write_all(&v.to_le_bytes()).unwrap();
        }
        self.tx.flush().unwrap();
        self.sent += h.len() + 8 * q.b_packed.len();
        let mut bytes = vec![0; 8 * n * q.active_rows];
        self.rx.read_exact(&mut bytes).unwrap();
        self.received += bytes.len();
        BsgsSubringResponse {
            row_offset: q.row_offset,
            active_rows: q.active_rows,
            n_cols: n,
            b_star: bytes
                .chunks_exact(8)
                .map(|b| u64::from_le_bytes(b.try_into().unwrap()))
                .collect(),
        }
    }
}
fn load(i: usize, tx: &mut impl Write) -> (BsgsSketchRecord, usize) {
    let bytes = std::fs::read(format!("layer-{i}")).unwrap();
    let len = u64::from_le_bytes(bytes[0..8].try_into().unwrap()) as usize;
    let r = BsgsSketchRecord::decode(&bytes[8..8 + len]).unwrap();
    let lp = &r.layer;
    assert_eq!(
        (lp.layer, lp.seed, lp.config),
        (i as u64, CFG_SEED, BsgsSubringConfig::everyday80())
    );
    let count = lp.out_blocks * lp.config.n;
    assert_eq!(bytes.len(), 8 + len + 2 * count * 8);
    let data = &bytes[8 + len..];
    assert!(data
        .chunks_exact(8)
        .all(|b| u64::from_le_bytes(b.try_into().unwrap()) < Q_STREAM));
    let sent = Window::benchmark(i, EPOCH_ROWS)
        .send(lp.n_cols, data, tx)
        .unwrap();
    (r, sent)
}
// Construct the worker namespace in the trusted launcher before exec.
// In particular, never bind the buyer's job directory. Bubblewrap closes
// unrelated inherited descriptors. No network or host PID namespace.
fn isolated_worker(model: &str, mode: &str) -> std::process::Child {
    Command::new("bwrap")
        .args([
            "--unshare-all",
            "--new-session",
            "--die-with-parent",
            "--clearenv",
            "--ro-bind",
            "/lib",
            "/lib",
            "--ro-bind-try",
            "/lib64",
            "/lib64",
            "--proc",
            "/proc",
            "--ro-bind",
        ])
        .arg(std::env::current_exe().unwrap())
        .args(["/epoch", "--ro-bind"])
        .arg(std::fs::canonicalize(model).unwrap())
        .args(["/model", "--ro-bind"])
        .arg(std::fs::canonicalize("index").unwrap())
        .args([
            "/index",
            "--chdir",
            "/",
            "--remount-ro",
            "/",
            "/epoch",
            "/model",
            mode,
        ])
        .arg(std::env::current_dir().unwrap())
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("launch isolated epoch worker")
}

fn main() {
    let args: Vec<_> = std::env::args().collect();
    if args.get(2).is_some_and(|s| s == "worker" || s == "probe") {
        let host = std::path::Path::new(&args[3]);
        assert!(host.is_absolute());
        for name in (0..256)
            .map(|i| format!("layer-{i}"))
            .chain(["private-0".into(), "private-1".into()])
        {
            let denied = File::open(host.join(name)).unwrap_err().kind();
            assert!(matches!(
                denied,
                std::io::ErrorKind::NotFound | std::io::ErrorKind::PermissionDenied
            ));
        }
        File::open("index").unwrap();
        File::open(&args[1]).unwrap();
        eprintln!("worker namespace denied 258 private paths");
        if args[2] == "probe" {
            return;
        }
        return run_worker(&args[1]);
    }
    if args.get(2).is_some_and(|s| s == "test-namespace") {
        assert!(isolated_worker(&args[1], "probe").wait().unwrap().success());
        return;
    }
    let mut child = isolated_worker(&args[1], "worker");
    let mut remote = Remote {
        tx: BufWriter::new(child.stdin.take().unwrap()),
        rx: BufReader::new(child.stdout.take().unwrap()),
        sent: 0,
        received: 0,
    };
    let mut file = File::open(&args[1]).unwrap();
    let cfg = BsgsSubringConfig::everyday80();
    let idx = std::fs::read_to_string("index").unwrap();
    assert_eq!(idx.lines().count(), 256);
    let mut records = vec![];
    let mut scales = vec![];
    let mut mask_bytes = 0;
    let mut weight_time = 0.;
    let mut reload_time = 0.;
    let mut input_count = [0usize; 2];
    for (i, line) in idx.lines().enumerate() {
        let ((r, bytes), dt) = timed(|| load(i, &mut remote.tx));
        mask_bytes += bytes;
        reload_time += dt;
        let (w, dt) = timed(|| columns(&mut file, line));
        weight_time += dt;
        let lp = &r.layer;
        assert_eq!((w.k, w.n), (lp.k, lp.n_cols));
        assert!(lp.col_l1_max * 511 <= lp.msg_abs_max as u64);
        input_count[i / 128] += w.k;
        records.push(r);
        scales.push(w.scales);
        if i % 32 == 31 {
            eprintln!(
                "load {} model={weight_time:.4} records={reload_time:.4}",
                i + 1
            );
        }
    }
    remote.tx.flush().unwrap();
    let mut ready = [0; 8];
    remote.rx.read_exact(&mut ready).unwrap();
    assert_eq!(&ready, b"WORKER27");
    // Conservative benchmark schedule. The core-SVP estimate in the
    // profile uses m <= 2^24. Do not infer a full-model lifetime from
    // the number of slots available in a single matrix.
    // Each key has one half of the model, plus one alternate-key control
    // row for the other half, and at most one last-projection fault probe.
    for id in 0..2 {
        assert!(
            input_count[id] * EPOCH_ROWS
                + input_count[1 - id]
                + records[255].layer.k
                + cfg.num_ksk_polys() * cfg.n
                <= 1 << 24
        );
    }
    assert_eq!(mask_bytes, 311_992_320);
    let start = Instant::now();
    let sessions: [_; 2] = std::array::from_fn(|id| {
        let seed = std::fs::read(format!("private-{id}")).unwrap();
        assert_eq!(seed.len(), 32);
        BsgsSubringSession::new(&cfg, &CFG_SEED, &SeedSource::FixedForBenchmark(&seed)).unwrap()
    });
    assert_ne!(
        sessions[0].ksk().to_bytes(&cfg),
        sessions[1].ksk().to_bytes(&cfg)
    );
    // Fail closed on restart. In this one-process experiment the local
    // directory, immutable files and durable allocation are buyer-owned.
    for id in 0..2 {
        File::create_new(format!("claimed-{id}"))
            .unwrap()
            .sync_all()
            .unwrap();
    }
    File::open(".").unwrap().sync_all().unwrap();
    let mut clients: Vec<_> = records
        .iter()
        .enumerate()
        .map(|(i, r)| BsgsEpochClient::new(&sessions[i / 128], r).unwrap())
        .collect();
    let init = start.elapsed();
    let (_, prep_inputs) = timed(|| {
        for c in &mut clients {
            c.stage_inputs(EPOCH_ROWS).unwrap();
        }
    });
    eprintln!("input_noise_setup_s={prep_inputs:.6}");
    let (_, prep_check) = timed(|| {
        let keys = sessions.each_ref().map(|s| BsgsCheckKey::new(s).unwrap());
        for (i, c) in clients.iter_mut().enumerate() {
            c.prepare_checks(&keys[i / 128]).unwrap();
        }
    });
    eprintln!("check_setup_s={prep_check:.6}");
    let mut times = [0.; 3];
    let mut tx = 0;
    let mut rx = 0;
    let mut consumed = 0;
    let mut control = 0.;
    let mut compared = 0;
    eprintln!("ready buyer_sessions={:.4}s rows={EPOCH_ROWS} worker_mask_bytes={} inputs={input_count:?} ksk_bytes_each={}",init.as_secs_f64(),mask_bytes,sessions[0].ksk().wire_bytes(&cfg));
    serve(|i, t, k, n, x| {
        assert_eq!((k, n), (records[i].layer.k, records[i].layer.n_cols));
        let out = project_scaled(&scales[i], k, n, x, |a, rows| {
            assert!(t + rows <= EPOCH_ROWS);
            if i == 0 {
                assert_eq!(consumed, t);
                consumed += rows;
            }
            let epoch = i / 128;
            let ((q, p), d) = timed(|| clients[i].query_slice_i16(a, t, rows).unwrap());
            times[0] += d;
            tx += q.wire_bytes();
            let (r, d) = timed(|| remote.respond(epoch, &q, n));
            times[1] += d;
            rx += r.wire_bytes();
            let (y, d) = timed(|| clients[i].verify_and_decrypt_slice(p, &r).unwrap());
            times[2] += d;
            if t + rows == EPOCH_ROWS {
                // One full alternate-key, uncached control pass on the last
                // live row, using the far end of the polynomial in every matrix.
                let now = Instant::now();
                let alt = &sessions[1 - epoch];
                let rec = &records[i];
                let (qq, pp) = alt
                    .query_slice_i16(&rec.layer, &a[(rows - 1) * k..], 63, 1)
                    .unwrap();
                let rr = remote.respond(1 - epoch, &qq, n);
                let yy = alt
                    .verify_and_decrypt_slice(pp, &rec.layer, &rr, &rec.mask, &rec.sketch)
                    .unwrap();
                assert_eq!(yy, &y[(rows - 1) * n..]);
                compared += 1;
                control += now.elapsed().as_secs_f64();
            }
            y
        });
        if i == 255 {
            eprintln!("pass t={t} rows={consumed} cumulative={times:?} tx={tx} rx={rx} phase_reads={:?} products={} control={control:.4} compared={compared}",sessions.each_ref().map(|s|s.sk_reads()),clients.iter().map(|c|c.product_bytes()).sum::<usize>());
        }
        out
    });
    assert_eq!(consumed, EPOCH_ROWS);
    assert_eq!(compared, 256);
    assert!(sessions.iter().all(|s| s.sk_reads() == 256));
    let i = 255;
    let w = &records[i].layer;
    let c = &mut clients[i];
    let row = vec![511; w.k];
    assert_eq!(
        c.query_slice_i16(&row, 0, 1).err(),
        Some(StreamError::SecretReuse)
    );
    let (q, p) = c.query_slice_i16(&row, EPOCH_ROWS, 1).unwrap();
    let r = remote.respond(0, &q, w.n_cols);
    assert_eq!(c.verify_and_decrypt_slice(p, &r), Err(StreamReject::Direct));
    assert_eq!(sessions[1].sk_reads(), 256);
    assert!(records[i].sketch.is_retired());
    assert!(c.query_slice_i16(&row, 10, 1).is_err());
    eprintln!(
        "actual ciphertext pipe incl control and fault tx={} rx={}",
        remote.sent, remote.received
    );
    drop(remote);
    assert!(child.wait().unwrap().success());
    eprintln!("PASS rejected slot reuse and wrong epoch on last down projection, sketch retired");
}
