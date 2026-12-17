//! Local measurement of a shared path update for an append-only Pool5 tree.
//! Inputs are independently pinned (pool scope, leaf count, root) at both ends.
//! This refreshes membership only. It cannot recover a missing note, identify
//! new payments, check nullifiers, or prove consistency of the entire tree.
use dreggference_wire::{
    anon_pool::CHECKPOINT_INTERVAL as UNIT,
    pool5::{
        refresh::{publish, refresh, update_len, Snapshot, MAX_UPDATE_BYTES},
        Pool5Params, Pool5State, SparsePool5Tree, POOL5_QUAD_DEPTH as D,
    },
};

type Hash = [u8; 32];

// A mirror serves one object per interval. Its only lookup is the right
// edge of the old prefix, opened at the new snapshot.
fn object(mirror: &SparsePool5Tree, old: Snapshot, new: Snapshot) -> Vec<u8> {
    let edge = old.count - 1;
    let (path, root) = mirror.opening_at(edge, new.count).unwrap();
    assert_eq!(root, new.root);
    let mut bytes = [0; MAX_UPDATE_BYTES];
    let written = publish(old, new, cm(edge), &path, &mut bytes).unwrap();
    assert_eq!(written, update_len(old, new).unwrap());
    bytes[..written].to_vec()
}

fn cm(i: u32) -> Hash {
    let mut h = [17; 32];
    h[..4].copy_from_slice(&i.to_le_bytes());
    h
}

// A cache shared across offline wallets. Intervals start on multiples of
// their length. Larger updates use the same algorithm as the smaller ones.
fn catch_up(mirror: &SparsePool5Tree, snap: impl Fn(u32) -> Snapshot, radix: u32) {
    use std::collections::BTreeMap;
    let end = mirror.len();
    let mut cache = BTreeMap::new();
    let mut width = UNIT;
    while width < end {
        for n in (width..=end - width).step_by(width as usize) {
            let m = n + width;
            cache.insert((n, m), object(mirror, snap(n), snap(m)));
        }
        width *= radix;
    }
    let mut costs = vec![];
    let mut all_direct = 0;
    let mut to_latest = Vec::new();
    let mut max_hops = 0;
    for start in (UNIT..end).step_by(UNIT as usize) {
        let mut n = start;
        let i = (n / UNIT).wrapping_mul(2654435761) % n;
        if radix == 2 {
            // Price every direct update without materializing quadratic storage.
            for m in (start + UNIT..=end).step_by(UNIT as usize) {
                let bytes = update_len(snap(start), snap(m)).unwrap();
                all_direct += bytes;
            }
        }
        let mut path: [_; D] = mirror.opening_at(i, n).unwrap().0.try_into().unwrap();
        if radix == 2 {
            let direct = object(mirror, snap(n), snap(end));
            let current = refresh(snap(n), snap(end), i, cm(i), &path, &direct).unwrap();
            assert_eq!(current.as_slice(), mirror.opening(i).unwrap().0.as_slice());
            to_latest.push(direct.len());
        }
        let (mut bytes, mut hops) = (0, 0);
        while n < end {
            let mut step = UNIT;
            while n % (step * radix) == 0 && n + step * radix <= end {
                step *= radix;
            }
            let m = n + step;
            let update = &cache[&(n, m)];
            bytes += update.len();
            hops += 1;
            path = refresh(snap(n), snap(m), i, cm(i), &path, update).unwrap();
            n = m;
        }
        assert_eq!(path.as_slice(), mirror.opening(i).unwrap().0.as_slice());
        costs.push(bytes);
        max_hops = max_hops.max(hops);
    }
    if radix == 2 {
        to_latest.sort_unstable();
        println!(
            "direct updates: {all_direct} B for all pairs, {} B to latest only, median {} B, max {} B",
            to_latest.iter().sum::<usize>(),
            to_latest[to_latest.len() / 2],
            to_latest.last().unwrap()
        );
    }
    costs.sort_unstable();
    let total: usize = cache.values().map(Vec::len).sum();
    println!(
        "radix {radix}: {} objects, {total} B, {} starting checkpoints, max {max_hops} hops, median {} B, max {} B",
        cache.len(), costs.len(), costs[costs.len()/2], costs.last().unwrap()
    );
}

fn main() {
    let mut pool = Pool5State::new_boxed(&Pool5Params {
        pool_id: [3; 32],
        cluster_genesis: [2; 32],
        verifier_program: [4; 32],
        spend_vk_digest: [6; 32],
        coreceipt_fill_vk_digest: [7; 32],
        payword_vk_digest: [5; 32],
        joinsplit_vk_digest: [8; 32],
        association_vk_digest: [9; 32],
        depth: D as u8,
        bump: 1,
        min_security_tier: 1,
    })
    .unwrap();
    let mut mirror = SparsePool5Tree::new(D).unwrap();
    let program = [1; 32];
    assert!(Snapshot::from_pool(&pool, &program).is_err());
    let mut snapshots = Vec::with_capacity(40000);
    let mut alive = [0; 2];
    for i in 0..40000 {
        let a = pool.insert_leaf(cm(i)).unwrap();
        assert_eq!(mirror.insert(cm(i)), Some(a));
        let snapshot = Snapshot::from_pool(&pool, &program).unwrap();
        assert_eq!((snapshot.count, snapshot.root), (i + 1, a.1));
        snapshots.push(snapshot);
        for (j, n) in [64, 65].into_iter().enumerate() {
            if i + 1 >= n && pool.is_known_root(&snapshots[n as usize - 1].root) {
                alive[j] += 1
            }
        }
    }
    assert_eq!(alive, [4096, 208]);
    assert!(mirror.opening_at(64, 64).is_none());
    println!(
        "Retained root lifetimes in appends: checkpoint {}, ordinary {}",
        alive[0], alive[1]
    );
    let snap = |count: u32| snapshots[count as usize - 1];
    for radix in [2, 4] {
        catch_up(&mirror, snap, radix);
    }
    let mut checked = 0;
    let mut trial = |n: u32, m: u32, negative: bool| {
        let delta = object(&mirror, snap(n), snap(m));
        let mut caught = vec![false; delta.len() / 32];
        if negative {
            let mut other = snap(m);
            other.scope[0] ^= 1;
            let (path, _) = mirror.opening_at(n - 1, m).unwrap();
            let mut bytes = [0; MAX_UPDATE_BYTES];
            assert!(update_len(snap(n), other).is_err());
            assert!(publish(snap(n), other, cm(n - 1), &path, &mut bytes).is_err());
            assert!(publish(
                snap(n),
                snap(m),
                cm(n - 1),
                &path,
                &mut bytes[..delta.len() - 1]
            )
            .is_err());
            let mut wrong = snap(n);
            wrong.root[0] ^= 1;
            assert!(publish(wrong, snap(m), cm(n - 1), &path, &mut bytes).is_err());
        }
        for i in 0..n {
            let (old, _) = mirror.opening_at(i, n).unwrap();
            let (want, _) = mirror.opening_at(i, m).unwrap();
            let apply = |d: &[u8]| refresh(snap(n), snap(m), i, cm(i), &old, d);
            assert_eq!(apply(&delta).unwrap().as_slice(), want.as_slice());
            checked += 1;
            if negative {
                assert!(apply(&delta[1..]).is_err());
                assert!(apply(&delta[32..]).is_err());
                assert!(refresh(snap(n), snap(n), i, cm(i), &old, &delta).is_err());
                assert!(refresh(snap(m), snap(n), i, cm(i), &want, &delta).is_err());
                let mut wrong = snap(m);
                wrong.scope[0] ^= 1;
                assert!(refresh(snap(n), wrong, i, cm(i), &old, &delta).is_err());
                wrong = snap(m);
                wrong.root[0] ^= 1;
                assert!(refresh(snap(n), wrong, i, cm(i), &old, &delta).is_err());
                let mut invalid = old.clone();
                invalid[0].position |= 4;
                assert!(refresh(snap(n), snap(m), i, cm(i), &invalid, &delta).is_err());
                let mut bad = delta.clone();
                bad.extend_from_slice(&[0; 32]);
                assert!(apply(&bad).is_err());
                assert!(refresh(snap(n), snap(m), i, cm(i + 1), &old, &delta).is_err());
                for (k, detected) in caught.iter_mut().enumerate() {
                    let mut bad = delta.clone();
                    bad[32 * k] ^= 1;
                    match apply(&bad) {
                        Ok(got) => assert_eq!(got.as_slice(), want.as_slice()), // irrelevant branch
                        Err(_) => *detected = true,
                    }
                }
            }
        }
        if negative {
            assert!(caught.into_iter().all(|x| x))
        }
        delta.len()
    };
    for n in 1..=32 {
        for m in n + 1..=40 {
            trial(n, m, true);
        }
    }
    for (n, m) in [
        (63, 64),
        (64, 128),
        (65, 129),
        (4096, 36864),
        (4137, 36905),
        (7232, 40000),
    ] {
        println!(
            "{n} -> {m}, {} bytes for {n} prior leaves",
            trial(n, m, false)
        );
    }
    println!("{checked} updated paths matched full mirror");
}
