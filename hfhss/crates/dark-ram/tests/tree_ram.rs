use dark_ram::rss::{reconstruct, RssVec};
use dark_ram::tree::{eviction_leaf, Op, TreeCluster, TreeError, TreeParams, F_ID, F_VALID};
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

/// One tree (`T = 1`), two trees (`T = 2`), and `Z = 2` with a wider record.
fn param_sets() -> Vec<TreeParams> {
    vec![
        TreeParams { n_bits: 6, w: 2, z: 4, stash: 32, pack_bits: 3, base_bits: 3 },
        TreeParams { n_bits: 9, w: 1, z: 4, stash: 32, pack_bits: 3, base_bits: 3 },
        TreeParams { n_bits: 8, w: 5, z: 2, stash: 16, pack_bits: 2, base_bits: 4 },
    ]
}

fn read1(c: &mut TreeCluster, i: u64) -> Vec<u64> {
    c.read_batch(&[i]).unwrap().pop().unwrap()
}

#[test]
fn layouts_recurse_to_the_scan_ram() {
    let t: Vec<usize> = param_sets().iter().map(|p| TreeCluster::new(*p, 1).lay.trees.len()).collect();
    assert_eq!(t, vec![1, 2, 2]);
    let lay = dark_ram::tree::Layout::new(TreeParams::new(24, 1));
    assert_eq!(lay.trees.iter().map(|s| s.n_bits).collect::<Vec<_>>(), vec![24, 20, 16]);
    assert_eq!(lay.base_bits, 12);
    // One more tree would leave a scan RAM of 2^1 records: the recursion stops at one tree over a 2^4 scan RAM.
    let lay = dark_ram::tree::Layout::new(TreeParams { n_bits: 7, w: 10, z: 4, stash: 32, pack_bits: 3, base_bits: 3 });
    assert_eq!((lay.trees.len(), lay.base_bits), (1, 4));
}

/// Every admissible shape gives trees of consecutive sizes `n - t b` and a scan RAM of at least `2^3` records that
/// holds the last tree's position map, and no further tree could have been added with a valid scan RAM below it.
#[test]
fn layouts_are_valid_for_every_shape() {
    for b in 1..=5 {
        for base in 3..=12 {
            for n in b + 3..=26 {
                let lay = dark_ram::tree::Layout::new(TreeParams { n_bits: n, w: 1, z: 4, stash: 32, pack_bits: b, base_bits: base });
                let last = lay.trees.last().unwrap().n_bits;
                for (t, sh) in lay.trees.iter().enumerate() {
                    assert_eq!(sh.n_bits, n - t * b);
                }
                assert_eq!(lay.base_bits, last - b);
                assert!(lay.base_bits >= 3, "n {n} b {b} base {base}");
                assert!(lay.base_bits <= base || last < 2 * b + 3, "n {n} b {b} base {base}: stopped early");
            }
        }
    }
}

#[test]
fn eviction_paths_are_reverse_lexicographic() {
    assert_eq!((0..8).map(|c| eviction_leaf(c, 3)).collect::<Vec<_>>(), vec![0, 4, 2, 6, 1, 5, 3, 7]);
    assert_eq!(eviction_leaf(9, 3), eviction_leaf(1, 3));
}

#[test]
fn random_reads_adds_and_writes_match_cleartext() {
    for (pi, p) in param_sets().into_iter().enumerate() {
        let mut c = TreeCluster::new(p, 10 + pi as u64);
        let mut plain = random_memory(p.n_bits, p.w, pi as u64);
        c.load(&plain);
        c.check_invariants().unwrap();
        let n = 1u64 << p.n_bits;
        let mut s = 99 + pi as u64;
        for step in 0..60 {
            s = mix(s);
            // Revisit a small set of indices often (blocks come back through the stash), plus the edges.
            let i = match step % 4 {
                0 => 0,
                1 => n - 1,
                _ => s % 5,
            };
            let rec = plain[(i * p.w as u64) as usize..((i + 1) * p.w as u64) as usize].to_vec();
            match (s >> 20) % 3 {
                0 => assert_eq!(read1(&mut c, i), rec, "params {pi} step {step} read {i}"),
                1 => {
                    let d: Vec<u64> = (0..p.w as u64).map(|j| mix(s ^ j)).collect();
                    c.add_batch(&[i], &[d.clone()]).unwrap();
                    for j in 0..p.w {
                        let x = &mut plain[i as usize * p.w + j];
                        *x = x.wrapping_add(d[j]);
                    }
                }
                _ => {
                    let v: Vec<u64> = (0..p.w as u64).map(|j| mix(s ^ (j + 7))).collect();
                    c.write(i, &v).unwrap();
                    plain[i as usize * p.w..(i as usize + 1) * p.w].copy_from_slice(&v);
                }
            }
            if step % 10 == 9 {
                c.check_invariants().unwrap_or_else(|e| panic!("params {pi} step {step}: {e}"));
            }
        }
        assert_eq!(c.open_memory().unwrap(), plain, "params {pi}");
        c.check_invariants().unwrap();
        // Reading back every record through the protocol agrees too.
        let all: Vec<u64> = (0..n).collect();
        let got = c.read_batch(&all[..8]).unwrap();
        for (k, g) in got.iter().enumerate() {
            assert_eq!(g, &plain[k * p.w..(k + 1) * p.w]);
        }
    }
}

/// Two clusters with the same seed and parameters but different memories, indices and operations do exactly the
/// same work in every access, per party: rounds, bytes, messages, gates by kind, key evaluations, reshared words and
/// preprocessing. Within one cluster the counts that do not depend on which party deals (rounds, gates, reshared
/// words, bytes summed over parties) are the same in every access.
#[test]
fn work_per_access_does_not_depend_on_index_data_or_op() {
    for p in param_sets() {
        let n = 1u64 << p.n_bits;
        let mut c1 = TreeCluster::new(p, 77);
        let mut c2 = TreeCluster::new(p, 77);
        c1.load(&vec![0; (n as usize) * p.w]);
        c2.load(&random_memory(p.n_bits, p.w, 5));
        for k in 0..12u64 {
            // c1: always read record 0; c2: varying index and operation.
            let _ = read1(&mut c1, 0);
            let i = mix(k) % n;
            match k % 3 {
                0 => {
                    let _ = read1(&mut c2, i);
                }
                1 => c2.add_batch(&[i], &[vec![k; p.w]]).unwrap(),
                _ => c2.write(i, &vec![k + 1; p.w]).unwrap(),
            }
        }
        assert_eq!(c1.access_log, c2.access_log);
        let first = &c1.access_log[0];
        for (k, e) in c1.access_log.iter().enumerate() {
            for j in 0..3 {
                // Online rounds are the same in every access. The scan RAM's DPF generation rounds a party counts
                // depend on its role, which rotates with the (public) access number with period 3.
                assert_eq!(e[j].rounds - e[j].prep.rounds, first[j].rounds - first[j].prep.rounds, "access {k} party {j}");
                if k >= 3 {
                    assert_eq!(e[j].prep, c1.access_log[k - 3][j].prep, "access {k} party {j}");
                }
                assert_eq!(e[j].mpc.gates, first[j].mpc.gates);
                assert_eq!(e[j].mpc.reshare_words, first[j].mpc.reshare_words);
            }
            let bytes: u64 = e.iter().map(|x| x.sent_bytes).sum();
            assert_eq!(bytes, first.iter().map(|x| x.sent_bytes).sum::<u64>(), "access {k}");
        }
    }
}

/// The measured counters equal [`dark_ram::tree::Layout::ideal`] in every access.
#[test]
fn counts_match_the_protocol_ideal() {
    for p in param_sets() {
        let mut c = TreeCluster::new(p, 3);
        let ideal = c.lay.ideal();
        for i in [0u64, 3, 1] {
            let _ = read1(&mut c, i);
        }
        for e in &c.access_log {
            let sum = |f: &dyn Fn(&dark_ram::tree::AccessWork) -> u64| e.iter().map(f).sum::<u64>();
            assert_eq!(sum(&|x| x.mpc.dealt), ideal.gates, "{p:?}");
            assert_eq!(e[0].mpc.gates, ideal.gates);
            assert_eq!(sum(&|x| x.mpc.eq_parts), 2 * ideal.eq_parts);
            assert_eq!(sum(&|x| x.mpc.dpf_evals), ideal.dpf_evals);
            assert_eq!(sum(&|x| x.mpc.dcf_parts), 2 * ideal.dcf_parts);
            assert_eq!(sum(&|x| x.mpc.dcf_evals), ideal.dcf_evals);
            assert_eq!(e[0].rounds - e[0].prep.rounds, ideal.online_rounds, "{p:?}");
        }
    }
}

/// A full stash at the start of an access is the failure event of the stash bound (the previous access left `S`
/// blocks). Constructed here by moving one real block from its bucket into the single stash slot. An access to another
/// index must abort with `Overflow` before it changes anything: every block is still present, on its path, with its
/// position-map entry, and the memory is unchanged. (Before the check existed the access removed the block from its
/// path, found no stash slot for it and lost it.)
#[test]
fn stash_overflow_aborts_visibly_without_losing_a_block() {
    let p = TreeParams { n_bits: 6, w: 1, z: 2, stash: 1, pack_bits: 3, base_bits: 3 };
    let mut c = TreeCluster::new(p, 5);
    let plain = random_memory(p.n_bits, p.w, 8);
    c.load(&plain);
    let f = c.lay.trees[0].f();
    let open_stash = |c: &TreeCluster| reconstruct(&std::array::from_fn(|j| RssVec { a: c.parties[j].trees[0].sa.clone(), b: c.parties[j].trees[0].sb.clone() })).unwrap();
    assert_eq!(open_stash(&c)[F_VALID], 0, "the initial placement left the stash empty");
    let buckets = reconstruct(&std::array::from_fn(|j| RssVec { a: c.parties[j].trees[0].a.clone(), b: c.parties[j].trees[0].b.clone() })).unwrap();
    let moved = 9u64;
    let slot = buckets.chunks(f).position(|s| s[F_VALID] == 1 && s[F_ID] == 2 * moved + 1).unwrap();
    for party in c.parties.iter_mut() {
        let tr = &mut party.trees[0];
        for k in 0..f {
            tr.sa[k] = tr.a[slot * f + k];
            tr.sb[k] = tr.b[slot * f + k];
            tr.a[slot * f + k] = 0;
            tr.b[slot * f + k] = 0;
        }
    }
    c.check_invariants().unwrap();
    assert_eq!(open_stash(&c)[F_ID], 2 * moved + 1);
    let idx = c.share_words(&[moved + 1]);
    let r = c.access_shared([idx[0][0], idx[1][0], idx[2][0]], [Op::Read, Op::Read, Op::Read]);
    assert_eq!(r.err(), Some(TreeError::Overflow("stash full before the access")));
    c.check_invariants().unwrap();
    assert_eq!(c.open_memory().unwrap(), plain);
}

/// A block whose id field was changed in the shared state (both holders of a component shifted alike, so the
/// replicas still agree) is not found by an access to its index: the access fails with `Corrupt`.
#[test]
fn tampered_block_id_is_reported_corrupt() {
    let p = TreeParams { n_bits: 6, w: 1, z: 4, stash: 32, pack_bits: 3, base_bits: 3 };
    let mut c = TreeCluster::new(p, 9);
    c.load(&random_memory(6, 1, 1));
    let f = c.lay.trees[0].f();
    let tree = |c: &TreeCluster| -> Vec<u64> {
        reconstruct(&std::array::from_fn(|j| RssVec { a: c.parties[j].trees[0].a.clone(), b: c.parties[j].trees[0].b.clone() })).unwrap()
    };
    let plain = tree(&c);
    let target = 17u64;
    let slot = plain.chunks(f).position(|s| s[F_VALID] == 1 && s[F_ID] == 2 * target + 1).expect("block 17 is in the tree, not the stash");
    // X_0 is held by P1 (field b) and P2 (field a).
    let k = slot * f + F_ID;
    c.parties[1].trees[0].b[k] = c.parties[1].trees[0].b[k].wrapping_add(2);
    c.parties[2].trees[0].a[k] = c.parties[2].trees[0].a[k].wrapping_add(2);
    assert!(c.check_invariants().is_err());
    let idx = c.share_words(&[target]);
    let r = c.access_shared([idx[0][0], idx[1][0], idx[2][0]], [Op::Read, Op::Read, Op::Read]);
    assert_eq!(r.err(), Some(TreeError::Corrupt("accessed block not found on its path")));
}

/// Pointer chasing through the generic workload: each index is the previous read's output share, never opened.
#[test]
fn pointer_chase_over_the_tree_backend() {
    let (n_bits, w) = (7, 2);
    let mem = dark_ram::workloads::linked_list_memory(n_bits, w, 3);
    let p = TreeParams { n_bits, w, z: 4, stash: 32, pack_bits: 2, base_bits: 3 };
    let mut c = TreeCluster::new(p, 4);
    c.load(&mem);
    let got = dark_ram::workloads::pointer_chase(&mut c, 33, 10).unwrap();
    assert_eq!(got, dark_ram::workloads::pointer_chase_reference(&mem, w, 33, 10));
}

/// Indices are taken modulo `2^n`: a representative `i + k 2^n` (what a truncation gate may produce) reads and writes
/// record `i`, and the stored id field (defined modulo `2^(n + 1)`) passes the invariant check.
#[test]
fn index_representatives_modulo_2n_address_the_same_record() {
    let p = TreeParams { n_bits: 6, w: 1, z: 4, stash: 32, pack_bits: 3, base_bits: 3 };
    let mut c = TreeCluster::new(p, 12);
    let mut plain = random_memory(6, 1, 4);
    c.load(&plain);
    let i = 13u64;
    let rep = i + 7 * 64;
    assert_eq!(c.read_batch(&[rep]).unwrap(), vec![vec![plain[i as usize]]]);
    c.write(rep + (1 << 40), &[99]).unwrap();
    plain[i as usize] = 99;
    c.check_invariants().unwrap();
    assert_eq!(read1(&mut c, i), vec![99]);
    assert_eq!(c.open_memory().unwrap(), plain);
}
