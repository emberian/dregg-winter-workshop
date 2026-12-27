// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use super::super::Epoch;

pub(crate) const TOY: Shape = Shape {
    ell: 16,
    h: 256,
    cosets: 2,
    t: 4,
};
const EPOCH: Epoch = Epoch {
    number: 7,
    first_slot: 100,
    slots: 8,
};

/// A statement digest, the public columns and their witness.
fn instance(s: &Setup, member: usize) -> (Hash, Vec<Vec<u32>>, Vec<Vec<u32>>) {
    let samples = s.samples(&EPOCH, member, [member as u8; 32]);
    let (pairs, _, witness) = s.build(member, samples);
    (
        s.statement(&EPOCH, member, &pairs),
        s.columns(&pairs).unwrap(),
        witness,
    )
}

#[test]
fn the_standard_shape_gives_128_bits_at_each_stage() {
    let shape = Shape::standard();
    assert_eq!(
        (shape.t, shape.k(), shape.n(), shape.passing()),
        (138, 394, 8192, 4293)
    );
    assert!(shape.query_bits() >= 128.0);
    assert!(
        Shape {
            t: shape.t - 1,
            ..shape
        }
        .query_bits()
            < 128.0
    );
    for q in [16_760_833, 33_550_337, 67_104_769, 134_176_769] {
        assert!(
            shape.challenge_bits(q) >= 128.0,
            "{}",
            shape.challenge_bits(q)
        );
    }
    // Five base elements would not do at the 25-bit modulus.
    assert!(5.0 * 33_550_337f64.log2() < 128.0);
}

#[test]
fn every_part_of_a_proof_is_checked() {
    for (n, k) in [(16, 4), (300, 5), (2048, 4)] {
        let s = Setup::with_rank([8; 32], n, k).unwrap();
        let ctx = Ctx::new(&s, TOY);
        let (statement, cols, xs) = instance(&s, 2);
        let proof = ctx.prove(&statement, &cols, &xs, &[1; 32]).unwrap();
        assert!(ctx.verify(&statement, &cols, &proof));

        let bits = s.field.bits;
        let m_wit = WIT_BLOCKS * k * D;
        let w = 32;
        let g = w + packed_len(TOY.k() * EXT, bits);
        let column = g + packed_len(TOY.g_len() * EXT, bits);
        let masks = column + packed_len(m_wit, bits) - 1;
        let salt = column + packed_len(m_wit + BLIND, bits);
        let path = salt + SALT;
        let second = path + 32 * 9;
        // Four queries; two of them may coincide.
        assert!((proof.len() - column) / (second - column) >= TOY.t - 1);
        for at in [
            0,
            31,
            w,
            g - 1,
            g,
            column - 1,
            column,
            masks,
            salt - 1,
            salt,
            path,
            second - 1,
            second,
            proof.len() - 1,
        ] {
            let mut bad = proof.clone();
            bad[at] ^= 1;
            assert!(!ctx.verify(&statement, &cols, &bad), "byte {at}");
        }
        assert!(!ctx.verify(&statement, &cols, &proof[..proof.len() - 1]));
        assert!(!ctx.verify(&statement, &cols, &[&proof[..], &[0]].concat()));
        assert!(!ctx.verify(&statement, &cols, &[]));

        let mut other = statement;
        other[0] ^= 1;
        assert!(!ctx.verify(&other, &cols, &proof));
        for (j, r) in [(0, 0), (15, k * D - 1)] {
            let mut changed = cols.clone();
            changed[j][r] = s.field.add(changed[j][r], 1);
            assert!(!ctx.verify(&statement, &changed, &proof));
        }
        // The same columns under another shape are another proof.
        let wider = Ctx::new(&s, Shape { t: 5, ..TOY });
        assert!(!wider.verify(&statement, &cols, &proof));
    }
}

/// Each of the two column checks is needed on its own: a prover that
/// shifts w or g before the queries are drawn is otherwise consistent.
#[test]
fn a_changed_combination_or_quotient_is_refused() {
    let s = Setup::new([8; 32], 16).unwrap();
    let ctx = Ctx::new(&s, TOY);
    let (statement, cols, xs) = instance(&s, 0);
    let (honest, exact) = ctx.prove_any(&statement, &cols, &xs, &[1; 32], |_, _| ());
    assert!(exact && ctx.verify(&statement, &cols, &honest));
    let w_bytes = packed_len(TOY.k() * EXT, s.field.bits);
    let g_bytes = packed_len(TOY.g_len() * EXT, s.field.bits);
    // Bit 0 of an interior byte: the 25-bit element stays below q and padding bits stay 0.
    for byte in [0, w_bytes - 2] {
        let (proof, _) = ctx.prove_any(&statement, &cols, &xs, &[1; 32], |w, _| w[byte] ^= 1);
        assert!(unpack_ext(&proof[32..32 + w_bytes], TOY.k(), &s.field).is_some());
        assert!(!ctx.verify(&statement, &cols, &proof));
    }
    for byte in [0, g_bytes - 2] {
        let (proof, _) = ctx.prove_any(&statement, &cols, &xs, &[1; 32], |_, g| g[byte] ^= 1);
        assert!(!ctx.verify(&statement, &cols, &proof));
    }
}

/// A proof has one encoding. A prover that writes an element of w or g as
/// itself plus q, or sets a padding bit, and is consistent from there on
/// (the queries are drawn from the bytes it sends), is refused; the same
/// run without the change is accepted.
#[test]
fn a_second_encoding_of_a_proof_is_refused() {
    // The 27-bit modulus, under which one element in 3,300 is small enough to be written a second way;
    // t = 5 leaves padding bits after w and after g.
    let shape = Shape { t: 5, ..TOY };
    let s = Setup::new([8; 32], 2048).unwrap();
    let ctx = Ctx::new(&s, shape);
    let f = &s.field;
    let (statement, cols, xs) = instance(&s, 0);
    let spare = (1 << f.bits) - f.q;
    let (w_len, g_len) = (shape.k() * EXT, shape.g_len() * EXT);
    assert!(!(w_len * f.bits).is_multiple_of(8) && !(g_len * f.bits).is_multiple_of(8));
    let lenient = |raw: &[u8]| {
        super::super::wire::unpack(raw, f.bits)
            .map(|v| v as u32)
            .collect::<Vec<_>>()
    };
    assert!(spare > 0);
    // Coins under which g, and then w, has an element small enough that adding q still fits its 27 bits.
    for (seed, in_w) in [(19u8, false), (64, true)] {
        let run = |adjust: &dyn Fn(&mut Vec<u8>, &mut Vec<u8>)| {
            let (proof, exact) = ctx.prove_any(&statement, &cols, &xs, &[seed; 32], adjust);
            assert!(exact);
            ctx.verify(&statement, &cols, &proof)
        };
        assert!(run(&|_, _| ()));
        if in_w {
            assert!(!run(&|w, _| *w.last_mut().unwrap() |= 0x80));
            assert!(!run(&|_, g| *g.last_mut().unwrap() |= 0x40));
        }
        // Not the constant term, whose sum is compared unreduced.
        let rewrite = |raw: &mut Vec<u8>, count: usize| -> bool {
            let mut values = lenient(raw);
            values.truncate(count);
            let Some(at) = (EXT..count).find(|&i| values[i] < spare) else {
                return false;
            };
            values[at] += f.q;
            *raw = pack(values, f.bits);
            true
        };
        let found = std::cell::Cell::new(false);
        let accepted = match in_w {
            true => run(&|w, _| found.set(rewrite(w, w_len))),
            false => run(&|_, g| found.set(rewrite(g, g_len))),
        };
        assert!(found.get() && !accepted, "seed {seed}");
    }
}

/// One coefficient of the witness or of a derived error outside {-1, 0, 1},
/// in any slot, witness block and row, and the honest algorithm has no proof;
/// the proof it would send with the remainder dropped is refused.
#[test]
fn a_witness_that_is_not_ternary_has_no_proof() {
    let s = Setup::new([8; 32], 16).unwrap();
    let ctx = Ctx::new(&s, TOY);
    let f = &s.field;
    let m = s.k * D;
    let (statement, cols, xs) = instance(&s, 1);
    let refused = |cols: &[Vec<u32>], xs: &[Vec<u32>]| {
        assert!(ctx.prove(&statement, cols, xs, &[2; 32]).is_none());
        let (proof, exact) = ctx.prove_any(&statement, cols, xs, &[2; 32], |_, _| ());
        assert!(!exact && !ctx.verify(&statement, cols, &proof));
    };
    // Check perturbations across both the 3-ternary a-column witness blocks (0..5)
    // and the b-column witness block (5).
    for (slot, block, r) in [
        (0, 0, 0),
        (3, 1, 300),
        (5, 2, m - 1),
        (2, 3, 77),
        (6, 4, 512),
        (7, 5, m - 1),
    ] {
        let row = block * m + r;
        // The witness moves by three (outside {-1, 0, 1}) and the key does not.
        let mut other = xs.clone();
        other[slot][row] = f.add(other[slot][row], 3);
        refused(&cols, &other);
        // The public column moves by three: witness is ternary, derived error is not.
        let col_idx = if block < 5 { 2 * slot } else { 2 * slot + 1 };
        let mut key = cols.clone();
        key[col_idx][r] = f.add(key[col_idx][r], 3);
        refused(&key, &xs);
        // Witness coordinate 2 with the public column adjusted to keep the derived error ternary!
        let mut two = xs.clone();
        two[slot][row] = 2;
        let diff = f.sub(2, xs[slot][row]);
        let mut key = cols.clone();
        if block < 3 || block == 5 {
            let mut delta = vec![0; m];
            delta[r] = diff;
            for (c, d) in key[col_idx].iter_mut().zip(ctx.apply(&delta)) {
                *c = f.add(*c, d);
            }
        } else {
            // Committed error summand x'_1 or x'_2 set to 2, public a_s shifted by diff
            // so derived x'_3 stays ternary!
            key[col_idx][r] = f.add(key[col_idx][r], diff);
        }
        refused(&key, &two);
    }
    // A column that is no key at all (both an a-column and a b-column).
    for bad_col in [4, 5] {
        let mut key = cols.clone();
        key[bad_col] = (0..m).map(|i| f.red(i as u64 * 0x9e37_79b9)).collect();
        refused(&key, &xs);
    }
}

/// prod (X - x), low coefficient first.
fn vanishing(f: &Field, xs: &[u32]) -> Vec<u32> {
    xs.iter().fold(vec![1], |acc, &x| {
        let mut next = vec![0; acc.len() + 1];
        for (d, &c) in acc.iter().enumerate() {
            next[d + 1] = f.add(next[d + 1], c);
            next[d] = f.sub(next[d], f.mul(c, x));
        }
        next
    })
}
fn interpolate(f: &Field, xs: &[u32], ys: &[Ext]) -> Vec<Ext> {
    let z = vanishing(f, xs);
    let mut out = vec![ZERO; xs.len()];
    for (&x, y) in xs.iter().zip(ys) {
        let mut quotient = vec![0; xs.len()];
        let mut carry = 0;
        for d in (1..=xs.len()).rev() {
            carry = f.add(z[d], f.mul(carry, x));
            quotient[d - 1] = carry;
        }
        let at = quotient
            .iter()
            .rev()
            .fold(0, |acc, &c| f.add(f.mul(acc, x), c));
        let scale = f.ext_scale(y, f.inv(at));
        for (o, &c) in out.iter_mut().zip(&quotient) {
            *o = f.ext_add(o, &f.ext_scale(&scale, c));
        }
    }
    out
}
fn times(f: &Field, a: &[Ext], b: &[u32]) -> Vec<Ext> {
    let mut out = vec![ZERO; a.len() + b.len() - 1];
    for (i, x) in a.iter().enumerate() {
        for (j, &y) in b.iter().enumerate() {
            out[i + j] = f.ext_add(&out[i + j], &f.ext_scale(x, y));
        }
    }
    out
}
/// a + sign * b, with b no longer than a.
fn plus(f: &Field, a: &[Ext], b: &[Ext], subtract: bool) -> Vec<Ext> {
    let mut out = a.to_vec();
    for (o, x) in out.iter_mut().zip(b) {
        *o = if subtract {
            f.ext_sub(o, x)
        } else {
            f.ext_add(o, x)
        };
    }
    out
}

/// Zero knowledge of the algebraic view, exactly, in the interactive form:
/// for fixed challenges and t distinct queried columns, the opened
/// columns, w and g of an honest prover are uniform over the views that
/// pass, whatever the witness.
///
/// A view is drawn here without the witness: uniform columns, then w and g
/// uniform among the polynomials that pass at those columns. The test then
/// computes the prover's coins that produce exactly this view for the real
/// witness, and runs the prover on them. Coins and passing views have the
/// same number of free field elements, so the prover's map is a bijection
/// between them and the view of a uniform prover is uniform.
///
/// Outside this check: the Merkle root and the salted leaves that stay
/// closed, which hide by the hash; and the step from chosen challenges to
/// the hashed ones.
#[test]
fn every_passing_view_comes_from_exactly_one_choice_of_coins() {
    let s = Setup::new([5; 32], 16).unwrap();
    let ctx = Ctx::new(&s, TOY);
    let (f, m) = (&s.field, s.k * D);
    let m_wit = WIT_BLOCKS * m;
    let (ell, t, k, g_len) = (TOY.ell, TOY.t, TOY.k(), TOY.g_len());
    assert_eq!(
        m_wit * t + BLIND * k,
        (m_wit + BLIND) * t + EXT * (k - t) + EXT * (g_len - t)
    );
    let mut rng = xof(&[b"a view"]);
    let alpha: Vec<Ext> = (0..m_wit + G_MASKS)
        .map(|_| f.sample_ext(&mut rng))
        .collect();
    let gamma: Vec<Ext> = (0..m_wit + 2 * m)
        .map(|_| f.sample_ext(&mut rng))
        .collect();
    let picks = [3usize, 200, 256, 511];
    let points = picks.map(|p| ctx.point(p));
    let z = vanishing(f, &points);
    for member in [0, 1] {
        let (_, cols, xs) = instance(&s, member);

        // The view, from public data alone.
        let columns: Vec<Vec<u32>> = picks
            .iter()
            .map(|_| (0..m_wit + BLIND).map(|_| f.sample(&mut rng)).collect())
            .collect();
        let targets: Vec<(Ext, Ext)> = picks
            .iter()
            .zip(&columns)
            .map(|(&p, c)| ctx.targets(&cols, &alpha, &gamma, p, c))
            .collect();
        let w_at: Vec<Ext> = targets.iter().map(|x| x.0).collect();
        let g_at: Vec<Ext> = points
            .iter()
            .zip(&targets)
            .map(|(&eta, x)| f.ext_scale(&x.1, f.inv(f.sub(f.pow(eta, ell as u64), 1))))
            .collect();
        let mut free = |len| (0..len).map(|_| f.sample_ext(&mut rng)).collect::<Vec<_>>();
        let w = plus(
            f,
            &times(f, &free(k - t), &z),
            &interpolate(f, &points, &w_at),
            false,
        );
        let g = plus(
            f,
            &times(f, &free(g_len - t), &z),
            &interpolate(f, &points, &g_at),
            false,
        );
        assert_eq!((w.len(), g.len()), (k, g_len));
        for (&p, x) in picks.iter().zip(&targets) {
            assert!(ctx.passes(&w, &g, p, x));
        }

        // The coins. Row randomness from the opened witness entries.
        let rho: Vec<Vec<u32>> = (0..m_wit)
            .map(|r| {
                let mut message = vec![0; ell];
                for (slot, x) in message.iter_mut().zip(&xs) {
                    *slot = x[r];
                }
                ctx.small.transform(f, &mut message, true);
                let values: Vec<Ext> = points
                    .iter()
                    .zip(&columns)
                    .map(|(&eta, column)| {
                        let at = message
                            .iter()
                            .rev()
                            .fold(0, |acc, &c| f.add(f.mul(acc, eta), c));
                        let vanish = f.sub(f.pow(eta, ell as u64), 1);
                        f.ext(f.mul(f.sub(column[r], at), f.inv(vanish)))
                    })
                    .collect();
                interpolate(f, &points, &values)
                    .iter()
                    .map(|x| x[0])
                    .collect()
            })
            .collect();
        // Without masks the prover's answers are sum alpha p and the bare quotient.
        let n = TOY.n();
        let bare = Randomness {
            rho: rho.clone(),
            blind: vec![vec![0; k]; BLIND],
            salts: vec![[0; SALT]; n],
        };
        let (w0, g0, exact) = ctx.respond(&cols, &ctx.commit(&xs, &bare), &alpha, &gamma);
        assert!(exact);
        // b_i = (interpolant of its opened entries) + Z_T b'_i, and the
        // b'_i are the G_MASKS blocks of (g - g0 - interpolants) / Z_T.
        let opened = |i: usize| -> Vec<Ext> {
            columns
                .iter()
                .map(|c| std::array::from_fn(|l| c[m_wit + EXT * i + l]))
                .collect()
        };
        let through: Vec<Vec<Ext>> = (1..=G_MASKS)
            .map(|i| interpolate(f, &points, &opened(i)))
            .collect();
        let mut rest = plus(f, &g, &g0, true);
        for (i, poly) in through.iter().enumerate() {
            for (d, c) in poly.iter().enumerate() {
                rest[i * ell + d] = f.ext_sub(&rest[i * ell + d], c);
            }
        }
        // Division by the monic Z_T, high coefficients first.
        let mut quotient = vec![ZERO; g_len - t];
        for d in (t..g_len).rev() {
            let lead = rest[d];
            quotient[d - t] = lead;
            for (j, &c) in z.iter().enumerate() {
                rest[d - t + j] = f.ext_sub(&rest[d - t + j], &f.ext_scale(&lead, c));
            }
        }
        assert!(rest.iter().all(|x| *x == ZERO));
        let mut masks: Vec<Vec<Ext>> = (0..G_MASKS)
            .map(|i| {
                plus(
                    f,
                    &times(f, &quotient[i * ell..(i + 1) * ell], &z),
                    &through[i],
                    false,
                )
            })
            .collect();
        let mut first = plus(f, &w, &w0, true);
        for (i, b) in masks.iter().enumerate() {
            for (slot, x) in first.iter_mut().zip(b) {
                *slot = f.ext_sub(slot, &f.ext_mul(&alpha[m_wit + i], x));
            }
        }
        masks.insert(0, first);
        let blind: Vec<Vec<u32>> = masks
            .iter()
            .flat_map(|poly| (0..EXT).map(move |l| poly.iter().map(|x| x[l]).collect()))
            .collect();
        assert!(blind.iter().all(|row| row.len() == k));

        // The prover, on those coins, gives the view.
        let coins = Randomness {
            rho,
            blind,
            salts: vec![[0; SALT]; n],
        };
        let committed = ctx.commit(&xs, &coins);
        let (w1, g1, exact) = ctx.respond(&cols, &committed, &alpha, &gamma);
        assert!(exact);
        assert!(w1 == w && g1 == g);
        let proof = ctx.assemble(committed, &coins, &[], &[], &picks);
        let bytes = packed_len(m_wit + BLIND, f.bits);
        let opening = bytes + SALT + 32 * n.trailing_zeros() as usize;
        assert_eq!(proof.len(), 32 + picks.len() * opening);
        for (raw, column) in proof[32..].chunks_exact(opening).zip(&columns) {
            assert_eq!(&unpack(&raw[..bytes], m_wit + BLIND, f).unwrap(), column);
        }
    }
}
