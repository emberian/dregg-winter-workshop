use dsig_binfield::{BinExt as E, poly::eq_table};

// Find a right inverse on one aligned 256-word block. Each control bit
// changes the final bit evaluation by its 20-variable equality weight.
// Use only the 32 aligned words [224, 256) covered by the rank bound.
pub(super) fn compensate(point: &[E], mut target: E) -> [u64; 56] {
    let lanes = eq_table(&point[..6]);
    let words = eq_table(&point[6..]);
    let mut basis = vec![(E::ZERO, [0u64; 56]); 320];
    let pivot = |x: E| {
        x.0.iter()
            .enumerate()
            .find(|(_, k)| k.0 != 0)
            .map(|(i, k)| 64 * i + k.0.trailing_zeros() as usize)
    };
    for (j, &w) in words[200..256].iter().enumerate().skip(24) {
        for (b, &a) in lanes.iter().enumerate() {
            let mut x = a * w;
            let mut v = [0; 56];
            v[j] = 1u64 << b;
            while let Some(i) = pivot(x) {
                if basis[i].0 == E::ZERO {
                    basis[i] = (x, v);
                    break;
                }
                x ^= basis[i].0;
                for (t, d) in v.iter_mut().zip(basis[i].1) {
                    *t ^= d;
                }
            }
        }
    }
    assert!(basis.iter().all(|(x, _)| *x != E::ZERO));
    let mut out = [0; 56];
    while let Some(i) = pivot(target) {
        target ^= basis[i].0;
        for (t, d) in out.iter_mut().zip(basis[i].1) {
            *t ^= d;
        }
    }
    out
}

// docs/notes/no-y-masks.md derives the per-step probability bounds.
// Only paths with dimension < 320 can end in failure.
#[test]
fn quarter_scalar_replay_rank_bound() {
    let mut costs = [usize::MAX; 320];
    costs[1] = 0;
    for _ in 0..11 {
        let mut next = [usize::MAX; 320];
        for (d, &cost) in costs.iter().enumerate().skip(1) {
            if cost == usize::MAX {
                continue;
            }
            for (t, entry) in next.iter_mut().enumerate().take(2 * d + 1).skip(d) {
                let loss = if t == 2 * d {
                    0
                } else {
                    320.max(2 * d) - t - 1
                };
                *entry = (*entry).min(cost + loss);
            }
        }
        costs = next;
    }
    assert_eq!(costs.into_iter().min(), Some(477));
}
