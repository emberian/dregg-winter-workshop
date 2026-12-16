//! How much of one common linear map is fixed by the entire live fixture?
//! Instrumentation retains the nine quantized input rows per projection.
//! The two right probes are 1 and j, as in syndrome.rs.
#[allow(dead_code)]
mod test {
    include!("stock.rs");

    fn elt(x: i16) -> u64 {
        (x as i64).rem_euclid(P as i64) as u64
    }
    fn rank(x: &[i16], k: usize) -> usize {
        // Row-reduce columns over M31. Stop when all nine axes are spanned.
        assert_eq!(x.len(), 9 * k);
        let mut basis = [[0u64; 9]; 9];
        let mut r = 0;
        for j in 0..k {
            let mut v: [u64; 9] = std::array::from_fn(|i| elt(x[i * k + j]));
            for i in 0..9 {
                let a = v[i];
                if a == 0 {
                    continue;
                }
                if basis[i][i] == 0 {
                    let (mut b, mut e, mut z) = (a, P - 2, 1);
                    while e > 0 {
                        if e & 1 == 1 {
                            z = z * b % P;
                        }
                        b = b * b % P;
                        e >>= 1;
                    }
                    basis[i] = v.map(|u| u * z % P);
                    assert_eq!(basis[i][i], 1);
                    r += 1;
                    break;
                }
                for l in i..9 {
                    v[l] = (v[l] + P - a * basis[i][l] % P) % P;
                }
            }
            if r == 9 {
                break;
            }
        }
        r
    }
    pub fn run() {
        let mut f = File::open(&std::env::args().nth(1).unwrap()).unwrap();
        let index = std::fs::read_to_string("index").unwrap();
        let lines: Vec<_> = index.lines().collect();
        assert_eq!(lines.len(), 256);
        let ws: Vec<_> = lines
            .iter()
            .map(|l| Matrix::new(columns(&mut f, l)))
            .collect();
        assert!(ws.iter().all(|w| w.col_l1() * 511 <= P / 2));
        let mut xs: Vec<_> = ws.iter().map(|w| Vec::with_capacity(9 * w.k)).collect();
        let mut rows = 0;
        serve(|i, t, k, n, x| {
            let w = &ws[i];
            project(w, k, n, x, |a, count| {
                assert_eq!(t * k, xs[i].len());
                assert!(t + count <= 9 && a.iter().all(|z| (-511..=511).contains(z)));
                xs[i].extend_from_slice(a);
                rows += count;
                let v: Vec<_> = a.iter().copied().map(elt).collect();
                w.scan_rows::<4>(&v, P)
                    .into_iter()
                    .map(|v| {
                        if v > P / 2 {
                            v as i64 - P as i64
                        } else {
                            v as i64
                        }
                    })
                    .collect()
            })
        });
        assert_eq!(rows, 2304);
        let mut hist = [0; 10];
        let (mut empty, mut duplicates, mut nullity, mut silent_matrices) = (0, 0, 0u64, 0);
        for (x, w) in xs.iter().zip(&ws) {
            let r = rank(x, w.k);
            hist[r] += 1;
            nullity += ((w.k - r) * (w.n - 2)) as u64;
            let mut unique = std::collections::HashSet::new();
            let mut silent = false;
            for j in 0..w.k {
                let mut col: [i16; 9] = std::array::from_fn(|l| x[l * w.k + j]);
                match col.iter().find(|&&z| z != 0) {
                    None => {
                        empty += 1;
                        silent = true;
                        continue;
                    }
                    Some(z) if *z < 0 => col = col.map(|v| -v),
                    _ => {}
                }
                if !unique.insert(col) {
                    duplicates += 1;
                }
            }
            silent_matrices += usize::from(silent);
        }
        eprintln!("rank_hist={hist:?} nullity={nullity} silent_axes={empty} matrices_with_silent_axes={silent_matrices} proportional_pm_pairs={duplicates}");
    }

    #[test]
    fn ranks_include_dependent_rows() {
        let mut a = vec![0i16; 9 * 9];
        assert_eq!(rank(&a, 9), 0);
        for i in 0..9 {
            a[9 * i + i] = i as i16 - 10;
        }
        assert_eq!(rank(&a, 9), 9);
        a[8 * 9 + 8] = 0;
        a[8 * 9 + 6] = 2;
        a[8 * 9 + 7] = -3;
        assert_eq!(rank(&a, 9), 8);
    }
}
fn main() {
    test::run();
}
