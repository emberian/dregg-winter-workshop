//! Whole-model compact epoch buyer. Use fresh_window with a new private
//! directory. The existing epoch worker sees only the ordinary online frames.
//! Do not reload the record after consumption or disclose diagnostic logs.
include!("weights.rs");
mod first_use;
mod kernel;
mod mask_window;
mod sandbox;
use mask_window::{Masks, Window};
include!("io.rs");
use dark_pouw::{stream_reinspire::*, xof::SeedSource};
const EPOCH_ROWS: usize = 9;
const CFG_SEED: [u8; 32] = [19; 32];
include!("epoch_worker.rs");

fn total(clients: &[BsgsWindowClient<'_>]) -> usize {
    clients.iter().map(|c| c.payload_bytes()).sum()
}
fn memory() -> String {
    std::fs::read_to_string("/proc/self/status")
        .unwrap()
        .lines()
        .filter(|s| s.starts_with("VmRSS:") || s.starts_with("VmHWM:"))
        .collect::<Vec<_>>()
        .join(" ")
}
fn main() {
    let args: Vec<_> = std::env::args().collect();
    if sandbox::preflight(&args) {
        return;
    }
    if args.get(2).is_some_and(|x| x == "worker") {
        assert_eq!(args.len(), 3);
        return run_worker(&args[1]);
    }
    let mut child = sandbox::isolated_worker(&args[1], "worker");
    let mut remote = Remote {
        tx: BufWriter::new(child.stdin.take().unwrap()),
        rx: BufReader::new(child.stdout.take().unwrap()),
        sent: 0,
        calls: 0,
        received: 0,
    };
    let idx = std::fs::read_to_string("index").unwrap();
    assert_eq!(idx.lines().count(), 256);
    let start = Instant::now();
    let (scales, scale_seconds) = timed(|| first_use::replay_scales("cache.bin", &idx));
    let cfg = BsgsSubringConfig::everyday80();
    // The benchmark has one owner. Durable allocations are consumed before
    // any private work, even if setup, transport or verification later fails.
    for id in 0..2 {
        File::create_new(format!("claimed-{id}"))
            .unwrap()
            .sync_all()
            .unwrap();
    }
    File::open(".").unwrap().sync_all().unwrap();
    let sessions: [_; 2] = std::array::from_fn(|id| {
        let mut seed = std::fs::read(format!("private-{id}")).unwrap();
        assert_eq!(seed.len(), 32);
        let s = BsgsSubringSession::new(&cfg, &CFG_SEED, &SeedSource::FixedForBenchmark(&seed))
            .unwrap();
        seed.fill(0);
        s
    });
    assert_ne!(sessions[0].ksk(), sessions[1].ksk());
    let keys = sessions.each_ref().map(|s| BsgsCheckKey::new(s).unwrap());
    let mut clients = Vec::new();
    let mut sum_k = 0usize;
    let mut sum_n = 0usize;
    let mut per_key = [cfg.num_ksk_polys() * cfg.n; 2];
    let mut sent = 0;
    let mut stages = [0f64; 3];
    for i in 0..256 {
        let ((rec, packed, scheduled), dt) = timed(|| {
            let bytes = std::fs::read(format!("layer-{i}")).unwrap();
            let len = u64::from_le_bytes(bytes[..8].try_into().unwrap()) as usize;
            let mut bytes = bytes;
            let r = BsgsSketchRecord::decode(&bytes[8..8 + len]).unwrap();
            bytes[..8 + len].fill(0);
            let lp = &r.layer;
            assert_eq!((lp.layer, lp.seed, lp.config), (i as u64, CFG_SEED, cfg));
            assert_eq!(lp.n_cols, scales[i].len());
            assert!(lp.col_l1_max * 511 <= lp.msg_abs_max as u64);
            let data = &bytes[8 + len..];
            assert_eq!(data.len(), lp.out_blocks * cfg.n * 8 * 2);
            assert!(data
                .chunks_exact(8)
                .all(|b| u64::from_le_bytes(b.try_into().unwrap()) < Q_STREAM));
            let mut packed = Vec::new();
            let plan = Window::benchmark(i, EPOCH_ROWS);
            plan.send(lp.n_cols, data, &mut packed).unwrap();
            let rows = EPOCH_ROWS + usize::from(i == 255);
            let buyer = Window::new(i / 128, 0..rows, &[63]).unwrap();
            let mut selected = Vec::new();
            buyer.send(lp.n_cols, data, &mut selected).unwrap();
            let m = buyer.receive(lp.n_cols, &mut selected.as_slice()).unwrap();
            (r, packed, m)
        });
        stages[0] += dt;
        let lp = rec.layer;
        let primary = i / 128;
        let rows = EPOCH_ROWS + usize::from(i == 255);
        sum_k += lp.k;
        sum_n += lp.n_cols;
        per_key[primary] += rows * lp.k;
        per_key[1 - primary] += lp.k;
        let plans = [
            BsgsWindowPlan {
                key: &keys[primary],
                first: 0,
                rows,
                correction: scheduled.rows(primary, 0, rows).unwrap(),
            },
            BsgsWindowPlan {
                key: &keys[1 - primary],
                first: 63,
                rows: 1,
                correction: scheduled.rows(1 - primary, 63, 1).unwrap(),
            },
        ];
        let (client, dt) = timed(|| BsgsWindowClient::prepare(rec, &plans).unwrap());
        stages[1] += dt;
        clients.push(client);
        let (_, dt) = timed(|| remote.tx.write_all(&packed).unwrap());
        stages[2] += dt;
        sent += packed.len();
    }
    drop(keys);
    assert!(per_key.iter().all(|&m| m <= 1 << 24));
    assert_eq!(sent, 311_992_320);
    remote.tx.flush().unwrap();
    let mut ack = [0; 8];
    remote.rx.read_exact(&mut ack).unwrap();
    assert_eq!(&ack, b"WORKER27");
    let reads = sessions.each_ref().map(|s| s.sk_reads());
    assert_eq!(reads, [256, 256]);
    let usage = total(&clients);
    let extra = clients[255].layer().k + clients[255].layer().n_cols + 3;
    let live = 8 * (3 * (sum_k + sum_n) + EPOCH_ROWS * (sum_k + sum_n + 3 * 256));
    assert_eq!(usage, live + 8 * (sum_k + sum_n + 3 * 256 + extra));
    eprintln!("ready_s={:.6} scales_s={scale_seconds:.6} load_prepare_send={stages:?} live={live} incl_controls={usage} samples={per_key:?} {}",start.elapsed().as_secs_f64(),memory());
    let mut times = [0.; 3];
    let mut control = 0.;
    let mut checked = 0;
    let mut cursor = 0;
    serve(|i, t, k, n, x| {
        let lp = clients[i].layer();
        assert_eq!((lp.k, lp.n_cols), (k, n));
        let out = project_scaled(&scales[i], k, n, x, |a, rows| {
            if i == 0 {
                assert_eq!(t, cursor);
                cursor += rows;
            }
            assert!(t + rows <= EPOCH_ROWS);
            let c = &mut clients[i];
            let (q, dt) = timed(|| c.query_slice_i16(0, a, t, rows).unwrap());
            times[0] += dt;
            let (r, dt) = timed(|| remote.respond(i / 128, &q, n));
            times[1] += dt;
            let (y, dt) = timed(|| c.verify_and_decrypt(&r).unwrap());
            times[2] += dt;
            if t + rows == EPOCH_ROWS {
                let start = Instant::now();
                let q = c.query_slice_i16(1, &a[(rows - 1) * k..], 63, 1).unwrap();
                let r = remote.respond(1 - i / 128, &q, n);
                let alt = c.verify_and_decrypt(&r).unwrap();
                assert_eq!(alt, &y[(rows - 1) * n..]);
                checked += 1;
                control += start.elapsed().as_secs_f64();
            }
            y
        });
        if i == 255 {
            eprintln!("cursor={cursor} query_scan_verify={times:?} control_s={control:.6} checked={checked} payload={} {}",total(&clients),memory());
        }
        out
    });
    assert_eq!((cursor, checked), (9, 256));
    assert_eq!(total(&clients), 8 * (3 * (sum_k + sum_n) + extra));
    let c = &mut clients[255];
    let (k, n) = (c.layer().k, c.layer().n_cols);
    let row = vec![511; k];
    assert_eq!(
        c.query_slice_i16(0, &row, 0, 1).err(),
        Some(StreamError::SecretReuse)
    );
    assert_eq!(
        c.query_slice_i16(0, &row, 10, 1).err(),
        Some(StreamError::Shape)
    );
    let q = c.query_slice_i16(0, &row, 9, 1).unwrap();
    // The scheduled diagnostic response at this slot uses the OTHER key.
    let bad = remote.respond(0, &q, n);
    assert_eq!(c.verify_and_decrypt(&bad), Err(StreamReject::Direct));
    assert!(c.is_retired() && c.payload_bytes() == 0 && c.query_slice_i16(1, &row, 63, 1).is_err());
    assert_eq!(sessions.each_ref().map(|s| s.sk_reads()), reads);
    assert_eq!(remote.calls, 1537);
    eprintln!(
        "PASS calls={} tx={} rx={} no_online_phase_reads=true retired=true",
        remote.calls, remote.sent, remote.received
    );
    drop(remote);
    assert!(child.wait().unwrap().success());
}
