//! Interpolate the same three public wiring evaluations used in eager verification.
use dsig_binfield::{BinExt as F, poly::eq_table};
use dsig_field::keccak::RC;
use dsig_keccak_gkr::wiring::{iota_sides, linear_sides};

fn project(out: [F; 3], m: &[F]) -> F {
    let s = eq_table(m);
    out[0] * s[0] ^ out[1] * s[1] ^ out[2] * s[2]
}

pub(super) fn linear(p: &[F]) -> F {
    let u = p[..11].try_into().unwrap();
    let j = p[11..22].try_into().unwrap();
    project(linear_sides(j, u), &p[22..])
}

pub(super) fn iota(p: &[F]) -> F {
    let (j, rc, m) = (&p[..11], &p[11..16], &p[16..]);
    let w = eq_table(rc);
    let mut bits = [F::ZERO; 64];
    for (i, &v) in RC.iter().enumerate() {
        let mut b = v;
        while b != 0 {
            bits[b.trailing_zeros() as usize] ^= w[i];
            b &= b - 1;
        }
    }
    project(iota_sides(j.try_into().unwrap(), &bits), m)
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
}
