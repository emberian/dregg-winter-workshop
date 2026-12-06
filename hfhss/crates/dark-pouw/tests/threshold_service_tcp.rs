// SPDX-License-Identifier: Apache-2.0 OR MIT
//! The settled Q5 threshold service as three `dark_custodiand` processes on TCP, driven by the owner
//! client in this process. Each daemon is provisioned with its own identity, its two pair keys and its
//! own state directory. The main weight is a `5120 x 384` `PTQ1_0` matrix with six-row jobs.

#[allow(dead_code)]
#[path = "../examples/threshold_q5_fixture.rs"]
mod fixture;

use dark_pouw::bonsai_ternary_pouw::SAMPLE_CAP5;
use dark_pouw::threshold_decrypt::ThresholdDecryptError as Error;
use dark_pouw::threshold_service::{Endpoint, IdentityKey, IdentitySeed, Q5Product, ThresholdClient};
use dark_pouw::xof::Digest;
use fixture::{Batch, Dealer};
use std::io::{BufRead, BufReader, Read, Write};
use std::os::unix::fs::{OpenOptionsExt, PermissionsExt};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};

const DAEMON: &str = env!("CARGO_BIN_EXE_dark_custodiand");
const ROWS: usize = 6;
/// Bound on a session that aborts inside the rounding protocol. The custodians' link timeout is 60 s.
#[cfg(feature = "fault-injection")]
const ABORT_BOUND: std::time::Duration = std::time::Duration::from_secs(20);

struct Cluster {
    dir: PathBuf,
    ports: [u16; 3],
    daemons: Vec<Child>,
    owner_seed: IdentitySeed,
    custodian_keys: [IdentityKey; 3],
}

fn write_private(path: &Path, bytes: &[u8]) {
    let mut file = std::fs::OpenOptions::new().write(true).create(true).truncate(true).mode(0o600).open(path).unwrap();
    file.write_all(bytes).unwrap();
}

/// A 57-byte Ed448 seed or key from its JSON byte array.
fn bytes57(json: &[u8]) -> [u8; 57] {
    serde_json::from_slice::<Vec<u8>>(json).unwrap().try_into().unwrap()
}

/// Create an identity with the daemon's own helper and return its verifying key.
fn identity(path: &Path) -> IdentityKey {
    let out = Command::new(DAEMON).arg("--threshold-identity").arg(path).output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    assert_eq!(path.metadata().unwrap().permissions().mode() & 0o077, 0);
    bytes57(&out.stdout)
}

impl Cluster {
    fn provision(tag: &str, dealer: &Dealer) -> Self {
        let dir = std::env::temp_dir().join(format!("q5svc-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir(&dir).unwrap();
        std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o700)).unwrap();
        std::fs::write(dir.join("weights.q5w"), &dealer.weight_file).unwrap();
        let ports: [u16; 3] = std::array::from_fn(|_| {
            std::net::TcpListener::bind("127.0.0.1:0").unwrap().local_addr().unwrap().port()
        });
        let custodian_keys: [IdentityKey; 3] = std::array::from_fn(|id| identity(&dir.join(format!("identity-{id}.json"))));
        let owner_key = identity(&dir.join("identity-owner.json"));
        let owner_seed = bytes57(&std::fs::read(dir.join("identity-owner.json")).unwrap());
        for id in 0..3 {
            let config = serde_json::json!({
                "custodian": id,
                "listen": format!("tcp://127.0.0.1:{}", ports[id]),
                "peers": ports.map(|port| format!("tcp://127.0.0.1:{port}")),
                "identity": dir.join(format!("identity-{id}.json")),
                "custodian_keys": custodian_keys.map(|key| key.to_vec()),
                "owner_key": owner_key.to_vec(),
                "pair_keys": dealer.pair_keys[id],
                "key_id": dealer.key_id,
                "weights": dir.join("weights.q5w"),
                "state_dir": dir.join(format!("state-{id}")),
            });
            write_private(&dir.join(format!("custodian-{id}.json")), &serde_json::to_vec(&config).unwrap());
        }
        Self { dir, ports, daemons: Vec::new(), owner_seed, custodian_keys }
    }

    /// Start the three daemons, each with its own extra arguments, and wait until all listen.
    fn start(&mut self, extra: [&[&str]; 3]) {
        assert!(self.daemons.is_empty());
        for id in 0..3 {
            let mut child = Command::new(DAEMON)
                .args(["--threshold-q5", "--threads", "2", "--config"])
                .arg(self.dir.join(format!("custodian-{id}.json")))
                .args(extra[id])
                .stdout(Stdio::piped())
                .stderr(std::fs::File::create(self.dir.join(format!("custodian-{id}.err"))).unwrap())
                .spawn()
                .unwrap();
            let mut ready = String::new();
            BufReader::new(child.stdout.take().unwrap()).read_line(&mut ready).unwrap();
            assert_eq!(ready, "READY\n", "custodian {id}: {}", self.stderr(id));
            self.daemons.push(child);
        }
    }

    fn stop(&mut self) {
        for mut child in self.daemons.drain(..) {
            child.kill().unwrap();
            child.wait().unwrap();
        }
    }

    fn stderr(&self, id: usize) -> String {
        std::fs::read_to_string(self.dir.join(format!("custodian-{id}.err"))).unwrap_or_default()
    }

    fn client(&self) -> ThresholdClient {
        self.client_as(&self.owner_seed)
    }

    fn client_as(&self, seed: &IdentitySeed) -> ThresholdClient {
        let endpoints = self.ports.map(|port| Endpoint::Tcp(format!("127.0.0.1:{port}")));
        ThresholdClient::new(seed, endpoints, &self.custodian_keys).unwrap()
    }

    /// The journal directory of custodian `id`'s pair keys.
    fn journal(&self, id: usize) -> PathBuf {
        let mut dirs = std::fs::read_dir(self.dir.join(format!("state-{id}"))).unwrap();
        let dir = dirs.next().expect("one key directory").unwrap().path();
        assert!(dirs.next().is_none());
        dir
    }

    fn ledger(&self, id: usize) -> PathBuf {
        self.journal(id).join(format!("q5-rows-{}", "00".repeat(32)))
    }

    /// Rows charged at each custodian.
    fn charged(&self) -> [u64; 3] {
        std::array::from_fn(|id| u64::from_le_bytes(std::fs::read(self.ledger(id)).unwrap().try_into().unwrap()))
    }

    fn burned(&self, id: usize, nonce: &Digest) -> bool {
        self.journal(id).join(nonce.iter().map(|b| format!("{b:02x}")).collect::<String>()).exists()
    }
}

impl Drop for Cluster {
    fn drop(&mut self) {
        self.stop();
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

fn with_nonce(batch: &Batch, nonce: Digest) -> fixture::Batch {
    let mut job = batch.job.clone();
    job.nonce = nonce;
    Batch { job, product: batch.product.clone(), expected: batch.expected.clone() }
}

#[test]
fn tcp_custodians_decrypt_exactly_and_reject_before_spending_state() {
    let dealer = Dealer::new(5120, 384, 0x5120_0384);
    let mut cluster = Cluster::provision("main", &dealer);
    cluster.start([&[], &[], &[]]);
    let client = cluster.client();
    let first = dealer.encrypt(ROWS, 11, [3; 32], [1; 32]);
    assert!(first.expected.iter().any(|&m| m.unsigned_abs() > 1000), "the cleartext is not trivial");

    // Exact release, with the rows charged once at every custodian.
    assert_eq!(client.decrypt(&first.job, &first.product).unwrap(), first.expected);
    assert_eq!(cluster.charged(), [ROWS as u64; 3]);

    // A daemon survives garbage and an oversized length prefix from an unauthenticated peer.
    for junk in [vec![0xff; 8], b"GET / HTTP/1.1\r\n\r\n".to_vec(), vec![7; 4096]] {
        let mut raw = std::net::TcpStream::connect(("127.0.0.1", cluster.ports[0])).unwrap();
        raw.write_all(&junk).unwrap();
        let mut reply = Vec::new();
        let _ = raw.read_to_end(&mut reply);
        assert!(reply.is_empty(), "nothing is sent before authentication");
    }
    // A client with another identity is refused in the handshake.
    let stranger = cluster.client_as(&[0x5a; 57]);
    assert!(matches!(stranger.decrypt(&first.job, &first.product), Err(Error::Transport(_))));

    // A tampered product is rejected by every custodian before the nonce or a row is spent.
    let second = with_nonce(&first, [2; 32]);
    let mut forged = second.product.clone();
    forged.y[ROWS * 384 - 1] += 1;
    assert_eq!(client.decrypt(&second.job, &forged), Err(Error::SettledStatementMismatch));
    let mut forged = second.product.clone();
    forged.z[0] += 1;
    assert_eq!(client.decrypt(&second.job, &forged), Err(Error::SettledStatementMismatch));
    assert_eq!(cluster.charged(), [ROWS as u64; 3]);
    assert!((0..3).all(|id| !cluster.burned(id, &[2; 32])));
    assert_eq!(client.decrypt(&second.job, &second.product).unwrap(), second.expected);
    assert_eq!(cluster.charged(), [2 * ROWS as u64; 3]);

    // Two locally valid but different statements under one header fail the custodians' comparison.
    let third = dealer.encrypt(ROWS, 12, [3; 32], [4; 32]);
    let other = dealer.encrypt(ROWS, 13, [3; 32], [4; 32]);
    assert_ne!(third.expected, other.expected);
    let honest = (&third.job, &third.product);
    assert_eq!(client.decrypt_each([honest, (&other.job, &other.product), honest]), Err(Error::SettledStatementMismatch));
    assert_eq!(cluster.charged(), [2 * ROWS as u64; 3]);
    assert!((0..3).all(|id| !cluster.burned(id, &[4; 32])));
    assert_eq!(client.decrypt(&third.job, &third.product).unwrap(), third.expected);
    assert_eq!(cluster.charged(), [3 * ROWS as u64; 3]);

    // A header for another shape is refused before its body is read.
    let narrow = Dealer::new(128, 384, 5).encrypt(1, 14, [3; 32], [5; 32]);
    let mut misfit = narrow.job.clone();
    misfit.key_id = dealer.key_id;
    assert_eq!(client.decrypt(&misfit, &narrow.product), Err(Error::DimensionMismatch));
    let short = Q5Product { y: first.product.y[1..].to_vec(), z: first.product.z[1..].to_vec() };
    assert!(client.decrypt(&with_nonce(&first, [5; 32]).job, &short).is_err());
    assert!((0..3).all(|id| !cluster.burned(id, &[5; 32])));

    // A used nonce is refused, also by freshly started daemons.
    assert_eq!(client.decrypt(&first.job, &first.product), Err(Error::SessionUnavailable));
    cluster.stop();
    cluster.start([&[], &[], &[]]);
    assert_eq!(client.decrypt(&first.job, &first.product), Err(Error::SessionUnavailable));
    assert_eq!(cluster.charged(), [3 * ROWS as u64; 3]);

    // The row cap holds across a restart. One row short of the request: rejected with nothing spent.
    cluster.stop();
    for id in 0..3 {
        std::fs::write(cluster.ledger(id), (SAMPLE_CAP5 - ROWS as u64 + 1).to_le_bytes()).unwrap();
    }
    cluster.start([&[], &[], &[]]);
    let last = with_nonce(&first, [6; 32]);
    assert_eq!(client.decrypt(&last.job, &last.product), Err(Error::RowBudgetExhausted));
    assert!((0..3).all(|id| !cluster.burned(id, &[6; 32])));
    // A single custodian out of budget stops all three.
    for id in 0..2 {
        std::fs::write(cluster.ledger(id), (SAMPLE_CAP5 - ROWS as u64).to_le_bytes()).unwrap();
    }
    assert_eq!(client.decrypt(&last.job, &last.product), Err(Error::RowBudgetExhausted));
    assert!((0..3).all(|id| !cluster.burned(id, &[6; 32])));
    // Exactly enough rows: accepted, and the ledger then sits at the cap.
    std::fs::write(cluster.ledger(2), (SAMPLE_CAP5 - ROWS as u64).to_le_bytes()).unwrap();
    assert_eq!(client.decrypt(&last.job, &last.product).unwrap(), last.expected);
    assert_eq!(cluster.charged(), [SAMPLE_CAP5; 3]);
    cluster.stop();
    cluster.start([&[], &[], &[]]);
    let over = with_nonce(&first, [7; 32]);
    assert_eq!(client.decrypt(&over.job, &over.product), Err(Error::RowBudgetExhausted));
    assert_eq!(cluster.charged(), [SAMPLE_CAP5; 3]);
}

/// More outputs than one rounding batch carries (`2^15`), so the session runs two batches.
#[test]
fn wide_output_runs_as_several_rounding_batches() {
    let dealer = Dealer::new(256, 8448, 0x0256_8448);
    let mut cluster = Cluster::provision("wide", &dealer);
    cluster.start([&[], &[], &[]]);
    let batch = dealer.encrypt(4, 31, [3; 32], [1; 32]);
    assert_eq!(batch.expected.len(), (1 << 15) + 1024);
    assert_eq!(cluster.client().decrypt(&batch.job, &batch.product).unwrap(), batch.expected);
    assert_eq!(cluster.charged(), [4; 3]);
}

#[cfg(not(feature = "fault-injection"))]
#[test]
fn default_daemon_refuses_diagnostic_deviations() {
    let out = Command::new(DAEMON).args(["--threshold-q5", "--config", "/nonexistent", "--tamper", "hint:0:1"]).output().unwrap();
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("fault-injection"));
}

/// One custodian deviates inside the rounding protocol. The honest custodians detect it with the
/// `Ext2` MAC check or the triple sacrifice and release nothing.
#[cfg(feature = "fault-injection")]
#[test]
fn corrupt_custodian_aborts_before_any_plaintext_is_released() {
    let dealer = Dealer::new(5120, 384, 0x5120_0385);
    let batch = dealer.encrypt(ROWS, 21, [3; 32], [1; 32]);
    let cases = [
        (1, "hint:5:1"), (2, "m61:0:3"), (0, "beaver:1:9"), (1, "final:2:1"),
        // `inv2` in a carry-extraction mask bit vector, a dealer MAC shift on `B`, a forged `sigma`.
        (0, "inv2:2:1"), (1, "inv2:1:1"), (2, "inv2:2:0"), (2, "bmac:0:5"), (1, "sigma:1:5"),
    ];
    for (case, (corrupt, spec)) in cases.into_iter().enumerate() {
        let mut cluster = Cluster::provision(&format!("mac{case}"), &dealer);
        let tamper: [&str; 2] = ["--tamper", spec];
        cluster.start(std::array::from_fn(|id| if id == corrupt { &tamper[..] } else { &[][..] }));
        let client = cluster.client();
        let started = std::time::Instant::now();
        let outcome = client.decrypt(&batch.job, &batch.product);
        assert!(
            matches!(outcome, Err(Error::MacCheckFailed { .. } | Error::SacrificeCheckFailed { .. })),
            "{spec} at custodian {corrupt}: {outcome:?}"
        );
        // No custodian waits out a link timeout on a peer that already stopped.
        assert!(started.elapsed() < ABORT_BOUND, "{spec}: abort took {:?}", started.elapsed());
        // The rows are spent and the key stays locked: an abort after reservation needs new pair keys.
        assert_eq!(cluster.charged(), [ROWS as u64; 3]);
        assert!((0..3).all(|id| cluster.journal(id).join("in-flight").exists()));
        let retry = with_nonce(&batch, [2; 32]);
        assert_eq!(client.decrypt(&retry.job, &retry.product), Err(Error::SessionUnavailable));
    }
}
