//! Local measurement of a shared path update for an append-only Pool5 tree.
//! Inputs are independently pinned (pool scope, leaf count, root) at both ends.
//! This refreshes membership only. It cannot recover a missing note, identify
//! new payments, check nullifiers, or prove consistency of the entire tree.
use dreggference_wire::{
    pool5::{Pool5Params, Pool5State, SparsePool5Tree, POOL5_QUAD_DEPTH as D},
    pool_spend::{quad_node_hash, quad_path_root, QuadStep},
};
type Hash = [u8; 32];
#[derive(Clone, Copy)]
struct Snapshot {
    n: u32,
    root: Hash,
}

// At each level only the parent of old leaf n-1 can contain both old and
// appended leaves. Send a child iff it intersects [n,m) and has another
// child of that parent containing an old leaf. Both sides know the order.
fn changes(n: u32, m: u32, l: usize) -> impl Iterator<Item = usize> {
    let width = 1u32 << (2 * l);
    let base = ((n - 1) / (4 * width)) * (4 * width);
    (0..4).filter(move |&k| {
        let start = base + k as u32 * width;
        start < m && start + width > n && (k > 0 || base + width < n)
    })
}

// Publisher needs one opening in the target tree for the last old commitment.
// No recipient index is requested.
fn publish(n: u32, target: Snapshot, last: Hash, path: &[QuadStep]) -> Vec<Hash> {
    assert!(0 < n && n < target.n && target.n <= 1 << (2 * D) && path.len() == D);
    let mut child = last;
    let mut out = vec![];
    for (l, step) in path.iter().enumerate() {
        assert_eq!(step.position as u32, ((n - 1) >> (2 * l)) & 3);
        let row = step.children(&child);
        out.extend(changes(n, target.n, l).map(|k| row[k]));
        child = quad_node_hash(&row);
    }
    assert_eq!(child, target.root);
    assert!(out.len() <= 3 * D);
    out
}

fn refresh(
    old: Snapshot,
    new: Snapshot,
    index: u32,
    leaf: Hash,
    prior: &[QuadStep],
    update: &[Hash],
) -> Option<Vec<QuadStep>> {
    if !(index < old.n && old.n < new.n && new.n <= 1 << (2 * D))
        || prior.len() != D
        || update.len() > 3 * D
        || quad_path_root(&leaf, prior) != old.root
    {
        return None;
    }
    let mut staged = prior.to_vec();
    let mut hashes = update.iter();
    for (l, step) in staged.iter_mut().enumerate() {
        let pos = step.position as usize;
        if pos != ((index >> (2 * l)) & 3) as usize {
            return None;
        }
        let same_parent = (index >> (2 * l + 2)) == ((old.n - 1) >> (2 * l + 2));
        for k in changes(old.n, new.n, l) {
            let hash = *hashes.next()?;
            if same_parent && k != pos {
                step.siblings[k - usize::from(k > pos)] = hash;
            }
        }
    }
    (hashes.next().is_none() && quad_path_root(&leaf, &staged) == new.root).then_some(staged)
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
    const UNIT: u32 = 64;
    let end = mirror.len();
    let mut cache = BTreeMap::new();
    let mut width = UNIT;
    while width < end {
        for n in (width..=end - width).step_by(width as usize) {
            let m = n + width;
            let (path, _) = mirror.opening_at(n - 1, m).unwrap();
            cache.insert((n, m), publish(n, snap(m), cm(n - 1), &path));
        }
        width *= radix;
    }
    let mut costs = vec![];
    let mut all_direct = 0;
    let mut to_latest = 0;
    let mut max_hops = 0;
    for start in (UNIT..end).step_by(UNIT as usize) {
        let mut n = start;
        let i = (n / UNIT).wrapping_mul(2654435761) % n;
        // Direct deltas for all ordered checkpoint pairs use quadratic
        // storage. Count the hashes without materializing the entire set.
        for m in (start + UNIT..=end).step_by(UNIT as usize) {
            let bytes = 32 * (0..D).map(|l| changes(start, m, l).count()).sum::<usize>();
            all_direct += bytes;
            if m == end {
                to_latest += bytes;
            }
        }
        let mut path = mirror.opening_at(i, n).unwrap().0;
        let (mut bytes, mut hops) = (0, 0);
        while n < end {
            let mut step = UNIT;
            while n % (step * radix) == 0 && n + step * radix <= end {
                step *= radix;
            }
            let m = n + step;
            let update = &cache[&(n, m)];
            bytes += 32 * update.len();
            hops += 1;
            path = refresh(snap(n), snap(m), i, cm(i), &path, update).unwrap();
            n = m;
        }
        assert_eq!(path, mirror.opening(i).unwrap().0);
        costs.push(bytes);
        max_hops = max_hops.max(hops);
    }
    if radix == 2 {
        println!("direct updates: {all_direct} B for all pairs, {to_latest} B to latest only");
    }
    costs.sort_unstable();
    let total: usize = cache.values().map(|p| 32 * p.len()).sum();
    println!("radix {radix}: {} objects, {total} B, {} starting checkpoints, max {max_hops} hops, median {} B, max {} B",cache.len(),costs.len(),costs[costs.len()/2],costs.last().unwrap());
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
        depth: 12,
        bump: 1,
        min_security_tier: 1,
    })
    .unwrap();
    let mut mirror = SparsePool5Tree::new(D).unwrap();
    let mut roots = vec![[0; 32]];
    let mut alive = [0; 2];
    for i in 0..40000 {
        let a = pool.insert_leaf(cm(i)).unwrap();
        assert_eq!(mirror.insert(cm(i)), Some(a));
        roots.push(a.1);
        for (j, n) in [64, 65].into_iter().enumerate() {
            if i + 1 >= n && pool.is_known_root(&roots[n as usize]) {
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
    let snap = |n: u32| Snapshot {
        n,
        root: roots[n as usize],
    };
    for radix in [2, 4] {
        catch_up(&mirror, snap, radix);
    }
    let mut checked = 0;
    let mut trial = |n: u32, m: u32, negative: bool| {
        let (path, root) = mirror.opening_at(n - 1, m).unwrap();
        assert_eq!(root, snap(m).root);
        let delta = publish(n, snap(m), cm(n - 1), &path);
        let mut caught = vec![false; delta.len()];
        for i in 0..n {
            let (old, _) = mirror.opening_at(i, n).unwrap();
            let (want, _) = mirror.opening_at(i, m).unwrap();
            let apply = |d: &[Hash]| refresh(snap(n), snap(m), i, cm(i), &old, d);
            assert_eq!(apply(&delta).unwrap(), want);
            checked += 1;
            if negative {
                assert!(apply(&delta[1..]).is_none());
                assert!(refresh(snap(n), snap(n), i, cm(i), &old, &delta).is_none());
                let mut wrong = snap(m);
                wrong.root[0] ^= 1;
                assert!(refresh(snap(n), wrong, i, cm(i), &old, &delta).is_none());
                let mut invalid = old.clone();
                invalid[0].position |= 4;
                assert!(refresh(snap(n), snap(m), i, cm(i), &invalid, &delta).is_none());
                let mut bad = delta.clone();
                bad.push([0; 32]);
                assert!(apply(&bad).is_none());
                assert!(refresh(snap(n), snap(m), i, cm(i + 1), &old, &delta).is_none());
                for k in 0..delta.len() {
                    let mut bad = delta.clone();
                    bad[k][0] ^= 1;
                    match apply(&bad) {
                        Some(got) => assert_eq!(got, want), // another branch was irrelevant
                        None => caught[k] = true,
                    }
                }
            }
        }
        if negative {
            assert!(caught.into_iter().all(|x| x))
        }
        delta.len() * 32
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
