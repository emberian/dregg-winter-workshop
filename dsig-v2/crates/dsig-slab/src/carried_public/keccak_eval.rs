//! Evaluate the two Keccak wiring claims at their final sumcheck points.
//! A bit index has six low bits for z and five high bits for the lane x + 5y.
//! Since eq factors across those coordinates, the verifier can contract the
//! rotation with z first and work on only 25 lanes. Padded lanes get no weight.
use dsig_binfield::{BinExt as F, poly::eq_table};
use dsig_field::keccak::{RC, RHO};

// For every cyclic offset t, sum_z eq(u,z) eq(j,z+t). Peel the low bit:
// even t has no carry, odd t has a carry exactly when the low input bit is 1.
fn rotations(u: &[F], j: &[F]) -> [F; 64] {
    // For low bits x,y the even coefficient is 1+x+y. The two odd
    // coefficients sum to x+y, and the carry coefficient is x(1+y).
    let mut a = [F::ZERO; 64];
    a[0] = F::ONE;
    let mut n = 1;
    for (&x, &y) in u.iter().zip(j).rev() {
        let mut b = [F::ZERO; 64];
        let carry = x * (F::ONE ^ y);
        for t in 0..n {
            let mix = a[t] * (x ^ y);
            b[2 * t] = a[t] ^ mix;
            b[2 * t + 1] = mix ^ (carry * (a[t] ^ a[(t + 1) % n]));
        }
        a = b;
        n *= 2;
    }
    a
}

// pi moves (x,y) to (y,2x+3y), then chi reads horizontal offsets 0,1,2.
fn project(lanes: [F; 25], j: &[F], m: &[F]) -> F {
    let w = eq_table(&j[6..]);
    let s = eq_table(m);
    let mut out = [F::ZERO; 3];
    for (i, &val) in lanes.iter().enumerate() {
        let (x, y) = (i % 5, i / 5);
        let row = 5 * ((2 * x + 3 * y) % 5);
        for k in 0..3 {
            out[k] ^= val * w[row + (y + 5 - k) % 5];
        }
    }
    out[0] * s[0] ^ out[1] * s[1] ^ out[2] * s[2]
}

pub(super) fn linear(p: &[F]) -> F {
    let (u, j, m) = (&p[..11], &p[11..22], &p[22..]);
    let w = eq_table(&u[6..]);
    let r = rotations(&u[..6], &j[..6]);
    let mut c = [F::ZERO; 5];
    for i in 0..25 {
        c[i % 5] ^= w[i];
    }
    // Theta adds the previous column and the next column rotated by one.
    // Rho then shifts both terms by this lane's rotation.
    let lanes = std::array::from_fn(|i| {
        let t = RHO[i] as usize;
        (w[i] ^ c[(i + 4) % 5]) * r[t] ^ c[(i + 1) % 5] * r[(t + 1) % 64]
    });
    project(lanes, j, m)
}

pub(super) fn iota(p: &[F]) -> F {
    let (j, rc, m) = (&p[..11], &p[11..16], &p[16..]);
    let w = eq_table(rc);
    let z = eq_table(&j[..6]);
    let mut bits = [F::ZERO; 64];
    for (i, &v) in RC.iter().enumerate() {
        let mut b = v;
        while b != 0 {
            bits[b.trailing_zeros() as usize] ^= w[i];
            b &= b - 1;
        }
    }
    // RC is injected in lane (0,0). Theta spreads it to columns 1 and
    // 4, rotating the latter by one. RC only uses positions 2^i - 1.
    let mut lanes = [F::ZERO; 25];
    for i in 0..25 {
        if i != 0 && i % 5 != 1 && i % 5 != 4 {
            continue;
        }
        let t = RHO[i] as usize + usize::from(i % 5 == 4);
        for k in [0, 1, 3, 7, 15, 31, 63] {
            lanes[i] ^= bits[k] * z[(k + t) % 64];
        }
    }
    project(lanes, j, m)
}

#[cfg(test)]
mod tests {
    use super::super::{KECCAK_IOTA_VARS, KECCAK_LINEAR_VARS, KECCAK_STATE_BITS, KeccakIotaOracle};
    use super::*;
    use dsig_binfield::{GF2_64, ext::dot};
    use dsig_field::rng::XofRng;
    use dsig_keccak_gkr::wiring_vector_sides;

    #[test]
    fn factored_claims_match_dense_wiring() {
        let mut rng = XofRng::from_seed([77; 32]);
        for t in 0..128 {
            let p: [F; KECCAK_LINEAR_VARS] = std::array::from_fn(|_| {
                if t < 64 {
                    if rng.next_u64() & 1 == 0 {
                        F::ZERO
                    } else {
                        F::ONE
                    }
                } else {
                    F(std::array::from_fn(|_| GF2_64(rng.next_u64())))
                }
            });
            let u = eq_table(&p[..11]);
            let j = eq_table(&p[11..22]);
            let s = eq_table(&p[22..]);
            let w = wiring_vector_sides(&j, [s[0], s[1], s[2]]);
            assert_eq!(
                linear(&p),
                dot(&w[..KECCAK_STATE_BITS], &u[..KECCAK_STATE_BITS])
            );
            let p = &p[..KECCAK_IOTA_VARS];
            let rc = eq_table(&p[11..16]);
            let side = eq_table(&p[16..]);
            let mut expected = F::ZERO;
            for (idx, imgs) in KeccakIotaOracle::rc_images().iter().enumerate() {
                for k in 0..3 {
                    expected ^= rc[idx] * side[k] * KeccakIotaOracle::dot_bits(&imgs[k], &u);
                }
            }
            assert_eq!(iota(p), expected);
        }
    }

    #[test]
    fn rotation_offsets_include_wraparound() {
        for a in 0..64 {
            for b in 0..64 {
                let point = |x: usize| -> [F; 6] {
                    std::array::from_fn(|i| if x >> i & 1 == 1 { F::ONE } else { F::ZERO })
                };
                let r = rotations(&point(a), &point(b));
                for (i, v) in r.into_iter().enumerate() {
                    assert_eq!(v, if (i + a) % 64 == b { F::ONE } else { F::ZERO });
                }
            }
        }
    }
}
