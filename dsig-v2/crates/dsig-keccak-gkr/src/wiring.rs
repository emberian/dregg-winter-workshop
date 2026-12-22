//! Evaluate the two Keccak wiring claims at their final sumcheck points.
//! A bit index has six low bits for z and five high bits for the lane x + 5y.
//! Since eq factors across those coordinates, the verifier can contract the
//! rotation with z first and work on only 25 lanes. Padded lanes get no weight.
use crate::ROW_VARS;
use dsig_binfield::{ChallengeField, poly::eq_table};
use dsig_field::keccak::RHO;

// For every cyclic offset t, sum_z eq(u,z) eq(j,z+t). Peel the low bit:
// even t has no carry, odd t has a carry exactly when the low input bit is 1.
fn rotations<F: ChallengeField>(u: &[F], j: &[F]) -> [F; 64] {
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
fn project<F: ChallengeField>(lanes: [F; 25], j: &[F; ROW_VARS]) -> [F; 3] {
    let w = eq_table(&j[6..]);
    let mut out = [F::ZERO; 3];
    for (i, &val) in lanes.iter().enumerate() {
        let (x, y) = (i % 5, i / 5);
        let row = 5 * ((2 * x + 3 * y) % 5);
        for k in 0..3 {
            out[k] ^= val * w[row + (y + 5 - k) % 5];
        }
    }
    out
}

/// The three chi inputs at row j after applying theta, rho and pi to eq(u).
pub fn linear_sides<F: ChallengeField>(j: &[F; ROW_VARS], u: &[F; ROW_VARS]) -> [F; 3] {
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
    project(lanes, j)
}

/// The same map on a public round constant, possibly interpolated across rounds.
/// Only positions 2^i - 1 are used by the Keccak constants.
pub fn iota_sides<F: ChallengeField>(j: &[F; ROW_VARS], bits: &[F; 64]) -> [F; 3] {
    let z = eq_table(&j[..6]);
    // RC is injected in lane (0,0). Theta spreads it to columns 1 and
    // 4, rotating the latter by one. RC only uses positions 2^i - 1.
    let mut lanes = [F::ZERO; 25];
    for i in 0..25 {
        if i != 0 && i % 5 != 1 && i % 5 != 4 {
            continue;
        }
        let t = RHO[i] as usize + usize::from(i % 5 == 4);
        for k in [0, 1, 3, 7, 15, 31, 63] {
            let v = z[(k + t) % 64];
            if bits[k] == F::ONE {
                lanes[i] ^= v;
            } else if bits[k] != F::ZERO {
                lanes[i] ^= bits[k] * v;
            }
        }
    }
    project(lanes, j)
}

pub(crate) fn round_sides<F: ChallengeField>(j: &[F; ROW_VARS], rc: u64) -> [F; 3] {
    let bits = std::array::from_fn(|k| if rc >> k & 1 == 1 { F::ONE } else { F::ZERO });
    iota_sides(j, &bits)
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_binfield::BinExt as F;
    use dsig_binfield::GF2_64;
    use dsig_field::{keccak::RC, rng::XofRng};

    #[test]
    fn fixed_rounds_match_dense_wiring() {
        let mut rng = XofRng::from_seed([41; 32]);
        for rc in RC {
            let j = std::array::from_fn(|_| F(std::array::from_fn(|_| GF2_64(rng.next_u64()))));
            let eq = eq_table(&j);
            let actual = round_sides(&j, rc);
            for side in 0..3 {
                let weights = crate::wiring_vector_sides(
                    &eq,
                    std::array::from_fn(|i| if i == side { F::ONE } else { F::ZERO }),
                );
                let expected = (0..64)
                    .filter(|z| rc >> z & 1 == 1)
                    .fold(F::ZERO, |a, z| a ^ weights[z]);
                assert_eq!(actual[side], expected);
            }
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
