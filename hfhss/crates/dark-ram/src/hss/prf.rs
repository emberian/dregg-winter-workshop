//! The wire-mask PRF evaluated inside the HSS (the private HGate's extra cost, Fickes–He–Lin Section 4.4).
//!
//! **Function.** A Goldreich-style local function: for wire identifier `id`, a public hypergraph (AES-128 under a
//! public key) picks five distinct key positions `(i_1..i_5)` and
//! `PRF_sk(id) = sk[i_1] xor sk[i_2] xor sk[i_3] xor (sk[i_4] and sk[i_5])` (the `XOR_3 + AND_2` predicate, "P5").
//! Pseudorandomness of the masks over the set of wire ids is the assumption that Goldreich's generator with this
//! predicate and stretch `m = #wires` is a PRG; the published cryptanalysis of this predicate (Couteau, Dupin,
//! Meaux, Rossi, Rotella, Asiacrypt 2018) asks for stretch well below `n^{1.5}` for an `n`-bit key, so a circuit
//! with `2^30` wires wants `n >= 2^22` (stretch `n^{1.36}`; at `n = 2^21` it would be only `2^{-1.5}` below
//! `n^{1.5}`). This is our reading of that analysis, not re-derived here.
//! That key length sets the size of the public data, not the per-gate cost: two input encodings per key bit are
//! about 0.5 MB at `N = 2^12`, 1 MB at `N = 2^13` and 2 MB at `N = 2^14`, so `n = 2^22` means 4 to 8 TB at
//! `N = 2^13..2^14`.
//!
//! **HSS evaluation.** The HSS multiplies memory values by inputs, so the PRF is applied as the character
//! `chi(id) = (-1)^{PRF_sk(id)} = (1 - 2a)(1 - 2b)(1 - 2c)(1 - 2de)`: with public inputs `Enc(1 - 2 sk_i)` and
//! `Enc(sk_i)` for every key bit,
//! `M chi = M3 - 2 (M3 d) e` where `M3 = M (1-2a)(1-2b)(1-2c)`: **five HSS multiplications** per application.
//! Public data: two input encodings per key bit.

use super::bks::{Hss, HssSecret, InputCt, MemShare, OpCount};
use super::ring::SecretRng;

pub struct LocalPrf {
    pub key_bits: usize,
    graph: dark_nonlin::aes_ggm::Aes128,
}

/// The public HSS encodings of the PRF key: `(Enc(sk_i), Enc(1 - 2 sk_i))` per key bit.
pub struct PrfPd {
    pub enc: Vec<(InputCt, InputCt)>,
}

impl PrfPd {
    pub fn encode(hss: &Hss, sk_hss: &HssSecret, key: &[u8], rng: &mut SecretRng) -> Self {
        let n = hss.n();
        let konst = |c: i64| -> Vec<i64> {
            let mut v = vec![0i64; n];
            v[0] = c;
            v
        };
        let enc = key.iter().map(|&b| (hss.encode_input(sk_hss, &konst(b as i64), rng), hss.encode_input(sk_hss, &konst(1 - 2 * b as i64), rng))).collect();
        PrfPd { enc }
    }

    /// Bytes of public data per key bit.
    pub fn bytes_per_key_bit(&self) -> usize {
        self.enc.first().map(|(a, b)| a.stored_bytes() + b.stored_bytes()).unwrap_or(0)
    }
}

impl LocalPrf {
    pub fn new(key_bits: usize, graph_seed: [u8; 16]) -> Self {
        assert!(key_bits >= 5);
        Self { key_bits, graph: dark_nonlin::aes_ggm::Aes128::new(&graph_seed) }
    }

    /// The five distinct key positions of wire `id` (public).
    pub fn indices(&self, id: u64) -> [usize; 5] {
        let mut out = [usize::MAX; 5];
        let mut k = 0usize;
        let mut ctr = 0u64;
        while k < 5 {
            let mut blk = [[0u8; 16]; 1];
            blk[0][..8].copy_from_slice(&id.to_le_bytes());
            blk[0][8..].copy_from_slice(&ctr.to_le_bytes());
            self.graph.encrypt_blocks(&mut blk);
            ctr += 1;
            for half in 0..2 {
                let w = u64::from_le_bytes(blk[0][8 * half..8 * half + 8].try_into().unwrap());
                // Rejection below the largest multiple of key_bits keeps the index uniform.
                let lim = u64::MAX - u64::MAX % self.key_bits as u64;
                if w >= lim || k == 5 {
                    continue;
                }
                let i = (w % self.key_bits as u64) as usize;
                if !out[..k].contains(&i) {
                    out[k] = i;
                    k += 1;
                }
            }
        }
        out
    }

    /// The mask bit in the clear (garbler side and tests).
    pub fn eval_clear(&self, key: &[u8], id: u64) -> u8 {
        let [a, b, c, d, e] = self.indices(id);
        key[a] ^ key[b] ^ key[c] ^ (key[d] & key[e])
    }

    /// `M * (-1)^{PRF_sk(id)}` inside the HSS (either party, on its own share). `op` numbers the five
    /// multiplications' public offsets and must be equal for both parties.
    pub fn mul_chi(&self, hss: &Hss, pd: &PrfPd, m: &MemShare, id: u64, op: u64) -> MemShare {
        let [a, b, c, d, e] = self.indices(id);
        let m1 = hss.mul(&pd.enc[a].1, m, op);
        let m2 = hss.mul(&pd.enc[b].1, &m1, op + 1);
        let m3 = hss.mul(&pd.enc[c].1, &m2, op + 2);
        let md = hss.mul(&pd.enc[d].0, &m3, op + 3);
        let mde = hss.mul(&pd.enc[e].0, &md, op + 4);
        hss.sub(&m3, &hss.scale(&mde, 2))
    }

    pub const MULS_PER_CHI: u64 = 5;

    pub fn mul_chi_count(hss: &Hss) -> OpCount {
        hss.mul_count().times(Self::MULS_PER_CHI)
    }
}

#[cfg(test)]
mod tests {
    use super::super::bks::tests::seed16;
    use super::super::ring::{negacyclic_mul_i64, sample_ternary, P61, Q62A};
    use super::*;
    use rand::{RngCore, SeedableRng};

    /// Flipping key bit `j` flips the mask of every id whose XOR positions contain `j`, never changes an id that
    /// does not index `j`, and flips the AND term exactly when the other AND input is 1. A key-independent or
    /// wrongly indexed PRF fails this.
    #[test]
    fn masks_depend_on_exactly_the_indexed_key_bits() {
        let prf = LocalPrf::new(16, seed16(2));
        let key: Vec<u8> = (0..16).map(|i| ((i * 7 + 3) % 5 % 2) as u8).collect();
        let mut flips = 0;
        for j in 0..16 {
            let mut k2 = key.clone();
            k2[j] ^= 1;
            for id in 0..300u64 {
                let ix = prf.indices(id);
                let want = if ix[..3].contains(&j) {
                    1
                } else if ix[3] == j {
                    key[ix[4]]
                } else if ix[4] == j {
                    key[ix[3]]
                } else {
                    0
                };
                let got = prf.eval_clear(&key, id) ^ prf.eval_clear(&k2, id);
                assert_eq!(got, want, "key bit {j}, id {id}");
                flips += got as u32;
            }
        }
        assert!(flips > 0);
    }

    #[test]
    fn indices_are_distinct_and_in_range() {
        let prf = LocalPrf::new(7, seed16(1));
        for id in 0..2000u64 {
            let ix = prf.indices(id);
            for (i, &a) in ix.iter().enumerate() {
                assert!(a < 7);
                assert!(!ix[i + 1..].contains(&a));
            }
        }
    }

    /// Inside the HSS, `M chi(id)` opens to `M * (-1)^{PRF(id)}` for both mask values (the HSS evaluation agrees
    /// with the clear function), and the realized masks over many ids are balanced.
    #[test]
    fn chi_inside_hss_matches_clear_mask() {
        let n = 1 << 12;
        let hss = Hss::new(n, &[P61, Q62A], seed16(5));
        let mut rng = SecretRng::seed_from_u64(99);
        let s = sample_ternary(&mut rng, n);
        let sk = hss.secret(&s);
        let key: Vec<u8> = (0..32).map(|_| (rng.next_u32() & 1) as u8).collect();
        let prf = LocalPrf::new(key.len(), seed16(6));
        let pd = PrfPd::encode(&hss, &sk, &key, &mut rng);
        let mut seen = [false; 2];
        for id in 0..8u64 {
            let mut y = vec![0i64; n];
            y[0] = 3;
            let (g, e) = hss.deal_memory(&sk, &y, &mut rng);
            let g2 = prf.mul_chi(&hss, &pd, &g, id, 10 * id);
            let e2 = prf.mul_chi(&hss, &pd, &e, id, 10 * id);
            let r = prf.eval_clear(&key, id);
            seen[r as usize] = true;
            let want: Vec<i64> = y.iter().map(|&v| if r == 1 { -v } else { v }).collect();
            let (ov, osv) = hss.open_lifted(&g2, &e2);
            assert_eq!(ov, want);
            assert_eq!(osv, negacyclic_mul_i64(&s, &want));
        }
        assert!(seen[0] && seen[1], "masks over 8 ids should take both values");
        let ones: u32 = (0..4096u64).map(|id| prf.eval_clear(&key, id) as u32).sum();
        assert!((1748..=2348).contains(&ones), "mask balance {ones}/4096");
    }
}
