// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Division-free exact Barrett reduction re-exported from `hfhss-wire::barrett`.

pub use hfhss_wire::barrett::Barrett;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn barrett_matches_rem_euclid_on_edges_and_random_inputs() {
        for q in [175_107_974_924_611u64, 771_400_770_593, (1 << 47) + 5, (1 << 48) - 1, 251, 3] {
            let b = Barrett::new(q);
            let lim: i128 = (1i128 << b.input_bits()) - 1;
            let mut edges: Vec<i128> = vec![0, 1, -1, lim, -lim, q as i128, -(q as i128), q as i128 - 1, 1 - q as i128];
            for m in [2i128, 3, 1 << 20, 1 << 40] {
                let v = m * q as i128;
                if v + 1 <= lim {
                    edges.extend([v, v - 1, v + 1, -v, -v - 1, -v + 1]);
                }
            }
            let mut s = 0x2545_F491_4F6C_DD1Du64 ^ q;
            for _ in 0..200_000 {
                s ^= s << 13;
                s ^= s >> 7;
                s ^= s << 17;
                let hi = s;
                s ^= s << 13;
                s ^= s >> 7;
                s ^= s << 17;
                let raw = (((hi as u128) << 64) | s as u128) as i128;
                let shift = (s % b.input_bits() as u64) as u32;
                edges.push((raw >> (128 - b.input_bits())) >> shift);
            }
            for x in edges {
                assert!(x.unsigned_abs() <= lim as u128);
                assert_eq!(b.reduce_i128(x) as i128, x.rem_euclid(q as i128), "q={q} x={x}");
            }
        }
    }

    #[test]
    fn barrett_rejects_correction_steps_are_live_and_bounded() {
        let q = 175_107_974_924_611u64;
        let b = Barrett::new(q);
        let mut needs = [0usize; 3];
        let mut s = 0x9E37_79B9_7F4A_7C15u64;
        for _ in 0..1_000_000 {
            s ^= s << 13;
            s ^= s >> 7;
            s ^= s << 17;
            let x = ((s as u128) << 32 | (s >> 7) as u128) & ((1u128 << b.input_bits()) - 1);
            let raw = b.raw_remainder(x);
            assert!(raw < 3 * q);
            needs[(raw / q) as usize] += 1;
        }
        assert!(needs[1] > 0, "{needs:?}");
        let x = (1u128 << b.input_bits()) - 1;
        assert!(b.raw_remainder(x) >= q && b.reduce_u128(x) as u128 == x % q as u128);
    }
}
