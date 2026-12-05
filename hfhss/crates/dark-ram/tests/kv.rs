use dark_ram::cluster::Cluster;
use dark_ram::kv::{KvError, KvParams, KvStore};
use dark_ram::scan::ScanConfig;
use dark_ram::tree::{TreeCluster, TreeParams};
use dark_ram::RamBackend;
use std::collections::BTreeMap;

fn mix(mut z: u64) -> u64 {
    z = z.wrapping_add(0x9e37_79b9_7f4a_7c15);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// A random sequence of inserts (new keys and replacements, including the key edges `0` and `2^m - 1`) and lookups
/// (present and absent keys) against a `BTreeMap`; every lookup's `found` bit and value must agree, and every insert
/// must log the same work as every other insert (and lookups likewise).
fn run_against_reference<R: RamBackend>(kv: &mut KvStore<R>, ops: usize, seed: u64) {
    let p = kv.p;
    let top = (1u64 << p.key_bits) - 1;
    let mut reference: BTreeMap<u64, Vec<u64>> = BTreeMap::new();
    let mut s = seed;
    for step in 0..ops {
        s = mix(s);
        let key = match step % 7 {
            0 => 0,
            1 => top,
            // A small key range so replacements and splits both happen.
            _ => (s >> 8) % 40,
        };
        if (s >> 40) % 3 != 0 {
            let v: Vec<u64> = (0..p.w as u64).map(|i| mix(s ^ i)).collect();
            kv.insert(key, &v).unwrap_or_else(|e| panic!("step {step}: insert {key} failed with {e:?}"));
            reference.insert(key, v);
        } else {
            let (found, v) = kv.lookup(key).unwrap();
            match reference.get(&key) {
                Some(want) => {
                    assert!(found, "step {step}: key {key} not found");
                    assert_eq!(&v, want, "step {step}: key {key}");
                }
                None => {
                    assert!(!found, "step {step}: absent key {key} found");
                    assert!(v.iter().all(|&x| x == 0), "step {step}: absent key {key} returned {v:?}");
                }
            }
        }
    }
    // Every key, present or not, at the end.
    for key in (0..45).chain([top]) {
        let (found, v) = kv.lookup(key).unwrap();
        assert_eq!(found, reference.contains_key(&key), "final key {key}");
        if found {
            assert_eq!(&v, &reference[&key]);
        }
    }
    for kind in ["insert", "lookup"] {
        let works: Vec<_> = kv.log.iter().filter(|(k, _)| *k == kind).map(|(_, w)| w).collect();
        assert!(works.len() > 3);
        assert!(works.iter().all(|w| *w == works[0]), "{kind}s did different work: {:?} vs {:?}", works[0], works.iter().find(|w| **w != works[0]));
    }
}

#[test]
fn kv_over_scan_ram_matches_btreemap() {
    let p = KvParams { fanout: 4, key_bits: 12, w: 2, height: 3 };
    let ram = Cluster::new(8, p.record(), ScanConfig { sub_depth: 2, threads: 1 }, 1);
    let mut kv = KvStore::new(ram, p, 2);
    run_against_reference(&mut kv, 60, 3);
}

#[test]
fn kv_over_tree_ram_matches_btreemap() {
    let p = KvParams { fanout: 4, key_bits: 10, w: 1, height: 3 };
    let ram = TreeCluster::new(TreeParams { n_bits: 7, w: p.record(), z: 4, stash: 32, pack_bits: 3, base_bits: 3 }, 4);
    let mut kv = KvStore::new(ram, p, 5);
    run_against_reference(&mut kv, 30, 6);
}

/// Height 1: the root (three keys at most) over leaves of three keys. Increasing keys fill the root; the insert that
/// finds it full fails with `Full` before writing, and every key inserted before it is still there.
#[test]
fn full_root_aborts_without_writing() {
    let p = KvParams { fanout: 4, key_bits: 8, w: 1, height: 1 };
    let ram = Cluster::new(6, p.record(), ScanConfig::default(), 7);
    let mut kv = KvStore::new(ram, p, 8);
    let mut done = Vec::new();
    let mut err = None;
    let mut mem_before = kv.ram.open_memory().unwrap();
    for key in 0..20u64 {
        match kv.insert(key, &[key * 10 + 1]) {
            Ok(()) => {
                done.push(key);
                mem_before = kv.ram.open_memory().unwrap();
            }
            Err(e) => {
                err = Some(e);
                break;
            }
        }
    }
    assert_eq!(kv.ram.open_memory().unwrap(), mem_before, "the failed insert changed the RAM");
    assert_eq!(err, Some(KvError::Full), "a height-1 tree took 20 keys");
    // The failed insert wrote nothing: the RAM is as the last successful insert left it, and its log shows no write.
    let (name, work) = kv.log.last().unwrap();
    assert_eq!((*name, work.writes), ("insert", 0));
    // A root of 3 keys has 4 leaves; with preemptive splitting at least 1 + 3 keys fit before it fills.
    assert!(done.len() >= 4, "only {} keys fit", done.len());
    for &key in &done {
        assert_eq!(kv.lookup(key).unwrap(), (true, vec![key * 10 + 1]), "key {key}");
    }
}

/// The public allocation bound refuses an insert that could need more records than the RAM has.
#[test]
fn insert_beyond_ram_capacity_is_refused() {
    let p = KvParams { fanout: 4, key_bits: 8, w: 1, height: 2 };
    // 8 records: h + 1 = 3 to start, 2 per insert: two inserts fit, the third is refused.
    let ram = Cluster::new(3, p.record(), ScanConfig::default(), 9);
    let mut kv = KvStore::new(ram, p, 10);
    kv.insert(5, &[1]).unwrap();
    kv.insert(6, &[2]).unwrap();
    assert_eq!(kv.insert(7, &[3]), Err(KvError::Capacity));
    assert_eq!(kv.lookup(6).unwrap(), (true, vec![2]));
}
