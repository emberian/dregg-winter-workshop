use dark_ram::cluster::Cluster;
use dark_ram::scan::{RamError, ScanConfig};
use dark_ram::RamBackend;

fn mix(mut z: u64) -> u64 {
    z = z.wrapping_add(0x9e37_79b9_7f4a_7c15);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

fn random_memory(n_bits: usize, w: usize, seed: u64) -> Vec<u64> {
    (0..(1u64 << n_bits) * w as u64).map(|i| mix(i ^ seed)).collect()
}

fn configs() -> Vec<ScanConfig> {
    // sub_depth 0: 8-record chunks, so shifted windows straddle chunk boundaries and wrap past the end.
    vec![ScanConfig { sub_depth: 0, threads: 1 }, ScanConfig { sub_depth: 2, threads: 3 }, ScanConfig { sub_depth: 9, threads: 2 }]
}

#[test]
fn batched_reads_match_cleartext_memory() {
    for cfg in configs() {
        for &(n_bits, w) in &[(3usize, 1usize), (7, 1), (10, 3)] {
            let mut c = Cluster::new(n_bits, w, cfg, 11 + n_bits as u64);
            let plain = random_memory(n_bits, w, 5);
            c.load(&plain);
            let n = 1u64 << n_bits;
            let idx = vec![0, n - 1, 5 % n, 5 % n, (n * 2) / 3, 1];
            let got = c.read_batch(&idx).unwrap();
            for (k, &i) in idx.iter().enumerate() {
                assert_eq!(got[k], plain[i as usize * w..(i as usize + 1) * w], "cfg {cfg:?} n {n_bits} w {w} idx {i}");
            }
            c.check_replicas().unwrap();
        }
    }
}

#[test]
fn add_batch_accumulates_repeated_indices() {
    for cfg in configs() {
        let (n_bits, w) = (8, 2);
        let mut c = Cluster::new(n_bits, w, cfg, 3);
        let mut plain = random_memory(n_bits, w, 9);
        c.load(&plain);
        let idx = [17u64, 255, 17, 0];
        let delta: Vec<Vec<u64>> = (0..4u64).map(|k| vec![mix(k), u64::MAX - k]).collect();
        c.add_batch(&idx, &delta).unwrap();
        for (k, &i) in idx.iter().enumerate() {
            for j in 0..w {
                let p = &mut plain[i as usize * w + j];
                *p = p.wrapping_add(delta[k][j]);
            }
        }
        assert_eq!(c.open_memory().unwrap(), plain, "cfg {cfg:?}");
        c.check_replicas().unwrap();
    }
}

#[test]
fn writes_then_reads_match_cleartext_memory() {
    let (n_bits, w) = (9, 2);
    let mut c = Cluster::new(n_bits, w, ScanConfig { sub_depth: 1, threads: 2 }, 21);
    let mut plain = random_memory(n_bits, w, 1);
    c.load(&plain);
    let mut s = 77u64;
    for step in 0..12 {
        s = mix(s);
        let i = s % (1 << n_bits);
        let v = vec![mix(s ^ 1), mix(s ^ 2)];
        c.write(i, &v).unwrap();
        plain[i as usize * w..(i as usize + 1) * w].copy_from_slice(&v);
        // Read back that index and one other in a batch.
        let other = mix(s ^ 3) % (1 << n_bits);
        let got = c.read_batch(&[i, other]).unwrap();
        assert_eq!(got[0], v, "step {step}");
        assert_eq!(got[1], plain[other as usize * w..(other as usize + 1) * w], "step {step}");
    }
    assert_eq!(c.open_memory().unwrap(), plain);
    c.check_replicas().unwrap();
}

/// A party that applies a different write increment to its copy of a component it shares (here: one extra unit
/// at the written record) is caught by the honest co-holder in the replica check.
#[test]
fn rejects_tampered_write_share() {
    let (n_bits, w) = (8, 1);
    let mut c = Cluster::new(n_bits, w, ScanConfig::default(), 4);
    c.load(&random_memory(n_bits, w, 2));
    c.write(200, &[42]).unwrap();
    c.check_replicas().unwrap();
    // P1 holds X_2 (field a) and X_0 (field b). Corrupt its copy of X_0 at the written record.
    c.parties[1].ram.mem.b[200] = c.parties[1].ram.mem.b[200].wrapping_add(1);
    assert_eq!(c.check_replicas(), Err(RamError::ReplicaMismatch { component: 0 }));
    // The reconstruction also sees two different copies of X_0.
    assert!(c.open_memory().is_err());
}

/// The difference in a tampered copy can be any word; one that changes only the high half must also be caught.
#[test]
fn rejects_tampered_write_share_in_high_half_only() {
    let (n_bits, w) = (6, 1);
    let mut c = Cluster::new(n_bits, w, ScanConfig::default(), 8);
    c.load(&random_memory(n_bits, w, 3));
    c.parties[0].ram.mem.a[63] ^= 1 << 63; // P0's copy of X_1
    assert_eq!(c.check_replicas(), Err(RamError::ReplicaMismatch { component: 1 }));
}

/// The same reads, adds and writes with the custodians generating every DPF pair themselves.
#[test]
fn dealer_free_preprocessing_reads_adds_and_writes() {
    let (n_bits, w) = (7, 2);
    let mut c = Cluster::new(n_bits, w, ScanConfig { sub_depth: 1, threads: 2 }, 17);
    c.dealer_free = true;
    let mut plain = random_memory(n_bits, w, 4);
    c.load(&plain);
    let idx = [0u64, 127, 64, 64, 3];
    let got = c.read_batch(&idx).unwrap();
    for (k, &i) in idx.iter().enumerate() {
        assert_eq!(got[k], plain[i as usize * w..(i as usize + 1) * w]);
    }
    let delta: Vec<Vec<u64>> = (0..3u64).map(|k| vec![mix(k + 50), k]).collect();
    c.add_batch(&[9, 9, 100], &delta).unwrap();
    for (k, i) in [9usize, 9, 100].into_iter().enumerate() {
        for j in 0..w {
            plain[i * w + j] = plain[i * w + j].wrapping_add(delta[k][j]);
        }
    }
    c.write(5, &[7, 8]).unwrap();
    plain[10..12].copy_from_slice(&[7, 8]);
    assert_eq!(c.open_memory().unwrap(), plain);
    assert_eq!(c.dealer_bytes, [0, 0, 0], "no dealer traffic");
    c.check_replicas().unwrap();
}

/// A custodian that sends back its co-holder's replica sketch instead of computing one (here with a corrupted
/// copy) is refused: its commitment opens as the peer's, not as its own. Without commitments the echo passed.
#[test]
fn rejects_replica_digest_echoed_from_peer() {
    let (n_bits, w) = (6, 1);
    let mut c = Cluster::new(n_bits, w, ScanConfig::default(), 12);
    c.load(&random_memory(n_bits, w, 6));
    c.check_replicas().unwrap();
    c.parties[1].ram.mem.a[7] ^= 0xff;
    c.parties[1].ram.fault_echo_replica = true;
    assert_eq!(c.check_replicas(), Err(RamError::DigestCommitMismatch { peer: 1 }));
}
