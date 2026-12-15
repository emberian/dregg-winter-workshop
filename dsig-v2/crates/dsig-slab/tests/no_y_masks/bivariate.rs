//! Arithmetic check on the replay table. Fixed coins, no commitment or ZK.
use dsig_binfield::{BinExt as E, poly::eq_table};
use dsig_field::{Fp, poly::eq_table as eq_p};
use dsig_slab::layout::ReservedLayout;

type Grid = [[i32; 127]; 9];

fn support(e: E) -> Vec<(usize, usize)> {
    (0..320)
        .filter(|&k| e.bit(k) != 0)
        .map(|k| (k / 64, k % 64))
        .collect()
}

// Subtract binary quotient products over Z. Odd leading coefficients,
// including negative ones, select the monomials of each quotient.
fn check_carries(mut z: Grid, sigma: E) {
    for row in &mut z {
        for x in (64..127).rev() {
            if row[x] & 1 != 0 {
                for i in [0, 1, 3, 4, 64] {
                    row[x - 64 + i] -= 1;
                }
            }
        }
    }
    for y in (5..9).rev() {
        for x in 0..64 {
            if z[y][x] & 1 != 0 {
                for i in [0, 2, 5] {
                    z[y - 5 + i][x] -= 1;
                }
            }
        }
    }
    for (y, x) in support(sigma) {
        z[y][x] -= 1;
    }
    for residual in z.into_iter().flatten() {
        assert_eq!(residual & 1, 0);
        assert!((0..1 << 27).contains(&((residual + 8) / 2)));
    }
}

pub(super) fn check(
    view: &ReservedLayout,
    table: &[u64],
    point: &[E],
    terms: &[(usize, E)],
    mix: E,
    sigma: E,
) {
    // Derive the active blocks independently of any secret bits.
    let mut occupied = vec![0; table.len()];
    let mut trace = vec![0; view.logical().words()];
    trace[..6176].fill(1);
    view.fill_committed_table(&trace, &[E::ONE; 578], &mut occupied)
        .unwrap();
    occupied[..2954].fill(1);
    let blocks: Vec<_> = occupied
        .chunks_exact(16)
        .enumerate()
        .filter_map(|(j, c)| c.contains(&1).then_some(j))
        .collect();
    assert_eq!(occupied.iter().sum::<u64>(), 9130);
    assert_eq!(blocks.len(), 571);
    assert!(
        table
            .iter()
            .zip(&occupied)
            .all(|(&w, &active)| active == 1 || w == 0)
    );
    let low = eq_table(&point[..10]);
    let high = eq_table(&point[10..]);
    let mut weights = [E::ZERO; 578];
    for &(s, c) in terms {
        weights[s] ^= mix * c;
    }

    let mut z: Grid = [[0; 127]; 9];
    let low_support: Vec<_> = low.iter().copied().map(support).collect();
    let alpha = Fp::new(1729);
    let beta = Fp::new(103);
    let lift = |e: E| {
        support(e)
            .into_iter()
            .map(|(y, x)| alpha.pow(x as u64) * beta.pow(y as u64))
            .sum::<Fp>()
    };
    let a: Vec<_> = low.iter().copied().map(lift).collect();
    let b: Vec<_> = blocks.iter().map(|&j| lift(high[j])).collect();
    let mut dense = vec![Fp::ZERO; blocks.len() * 1024];
    let mut selected = Vec::new();
    for (col, &j) in blocks.iter().enumerate() {
        // Aggregate the selected low factors before integer convolution.
        let mut subtotal = [[0; 64]; 5];
        for i in 0..1024 {
            dense[col * 1024 + i] = a[i] * b[col];
            if table[j * 16 + i / 64] >> (i % 64) & 1 == 1 {
                selected.push(col * 1024 + i);
                for &(y, x) in &low_support[i] {
                    subtotal[y][x] += 1;
                }
            }
        }
        for (y, x) in support(high[j]) {
            for (l, row) in subtotal.iter().enumerate() {
                for (k, &v) in row.iter().enumerate() {
                    z[y + l][x + k] += v;
                }
            }
        }
    }
    let r: Vec<_> = (2..22).map(Fp::new).collect();
    let dot = |x: &[Fp], y: &[Fp]| x.iter().zip(y).map(|(&a, &b)| a * b).sum::<Fp>();
    let word_eq = eq_p(&r[6..]);
    let mut bank = Fp::ZERO;
    for (s, c) in weights.into_iter().enumerate() {
        let coeff = lift(c);
        let bits = support(c);
        for l in 0..5 {
            let word = view.bank_word_index(5 * s + l);
            let idx = 16 * blocks.binary_search(&(word / 16)).unwrap() + word % 16;
            let factor = coeff * beta.pow(l as u64);
            bank += word_eq[idx] * factor;
            for k in 0..64 {
                dense[idx * 64 + k] += factor * alpha.pow(k as u64);
                if table[word] >> k & 1 == 1 {
                    for &(y, x) in &bits {
                        z[y + l][x + k] += 1;
                    }
                }
            }
        }
    }
    check_carries(z, sigma);
    let eval: Fp = z.iter().rev().fold(Fp::ZERO, |s, row| {
        s * beta
            + row
                .iter()
                .rev()
                .fold(Fp::ZERO, |t, &c| t * alpha + Fp::new(c as u64))
    });
    assert_eq!(eval, selected.into_iter().map(|i| dense[i]).sum::<Fp>());

    // Sumcheck terminal weight, evaluated without the dense matrix.
    let powers: Vec<_> = (0..64).map(|i| alpha.pow(i)).collect();
    let terminal =
        dot(&a, &eq_p(&r[..10])) * dot(&b, &eq_p(&r[10..])) + bank * dot(&powers, &eq_p(&r[..6]));
    assert_eq!(terminal, dot(&dense, &eq_p(&r)));
}
