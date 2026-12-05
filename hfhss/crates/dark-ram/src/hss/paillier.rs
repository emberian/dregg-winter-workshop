//! Paillier HSS of Orlandi–Scholl–Yakoubov ("The Rise of Paillier", Eurocrypt 2021, ePrint 2021/262),
//! Construction 4.5, with the errorless distributed discrete log (their Algorithm 3.2).
//!
//! - Decryption key `d` with `d = 0 mod lambda(N)` and `d = 1 mod N`, written in `ell` digits of `B_sk` bits.
//! - **Input** `x`: `X = Enc(x)` and `X^(i) = Enc(d_i x)` (the latter as `r^N (D^(i))^x`, `D^(i) = Enc(d_i)`).
//! - **Memory** `y`: subtractive shares over `Z` of `y` and of every `y d_i`.
//! - **Mult**: `<yd>_b = sum_i B^i <y d_i>_b`; then `<xy>_b = DDLog(X^{<yd>_b}) + F(id)` and
//!   `<xy d_i>_b = DDLog((X^(i))^{<yd>_b}) + F(id, i)` mod `N`, which are subtractive shares over `Z` unless the
//!   evaluator's share falls below the value (probability `value / N`).
//!
//! **Message bound.** Every memory value, including every product, must stay below `B_msg = 2^kappa` (OSY
//! Def. 4.2: the program is undefined otherwise). Then `value * d_i < 2^{|N| - kappa - 1}` and each lifted share
//! is exact except with probability below `2^{-kappa}`. Inputs are checked against the bound; memory values are
//! secret-shared and cannot be, so the caller's program must respect it.
//!
//! Cost of one multiplication, per party: `ell + 1` exponentiations mod `N^2` with an exponent of about
//! `(ell - 1) B_sk + |N|` bits, and `ell + 1` DDLogs (one inverse mod `N` each). A party that knows the
//! factorization (the garbler, who generated `N`) may exponentiate by CRT mod `P^2` and `Q^2`
//! ([`PaillierHss::mul_crt`]); the result is the same element of `Z_{N^2}`, so the shares are bit-identical.

use num_bigint::{BigInt, BigUint, RandBigInt, Sign};
use num_integer::Integer;
use num_traits::{One, Zero};
use rand::{RngCore, SeedableRng};
use rand_chacha::ChaCha20Rng;

/// Miller–Rabin with `rounds` random bases after trial division by the primes below 2000.
pub fn is_probable_prime(n: &BigUint, rounds: usize, rng: &mut impl RngCore) -> bool {
    let two = BigUint::from(2u32);
    if *n < two {
        return false;
    }
    for sp in small_primes() {
        let spb = BigUint::from(sp);
        if *n == spb {
            return true;
        }
        if (n % &spb).is_zero() {
            return false;
        }
    }
    let n1 = n - 1u32;
    let s = n1.trailing_zeros().unwrap_or(0);
    let d = &n1 >> s;
    'outer: for _ in 0..rounds {
        let a = rng.gen_biguint_range(&two, &n1);
        let mut x = a.modpow(&d, n);
        if x.is_one() || x == n1 {
            continue;
        }
        for _ in 1..s {
            x = x.modpow(&two, n);
            if x == n1 {
                continue 'outer;
            }
        }
        return false;
    }
    true
}

fn small_primes() -> impl Iterator<Item = u32> {
    (3u32..2000).step_by(2).filter(|&k| (3..).step_by(2).take_while(|d| d * d <= k).all(|d| k % d != 0))
}

/// A random prime of exactly `bits` bits with the top two bits set (so a product of two has `2 bits` bits).
pub fn random_prime(bits: u64, rng: &mut impl RngCore) -> BigUint {
    loop {
        let mut c = rng.gen_biguint(bits);
        c |= BigUint::one() << (bits - 1);
        c |= BigUint::one() << (bits - 2);
        c |= BigUint::one();
        if is_probable_prime(&c, 32, rng) {
            return c;
        }
    }
}

/// Uniform element of `Z_n^*`. A non-unit `r` makes `r^N` a non-unit mod `N^2`, so the ciphertext
/// would reveal a factor of `N` to anyone taking a gcd.
fn sample_unit(n: &BigUint, rng: &mut impl RngCore) -> BigUint {
    loop {
        let r = rng.gen_biguint_below(n);
        if r.gcd(n).is_one() {
            return r;
        }
    }
}

/// The key holder's secrets (the garbler in a garbled RAM).
pub struct PaillierSecret {
    pub p: BigUint,
    pub q: BigUint,
    pub d: BigUint,
    p2: BigUint,
    q2: BigUint,
    ord_p: BigUint,
    ord_q: BigUint,
    /// `(P^2)^{-1} mod Q^2`.
    p2_inv_q2: BigUint,
}

/// Public parameters: modulus, the encrypted key digits and the digit layout.
pub struct PaillierHss {
    pub n: BigUint,
    pub n2: BigUint,
    pub modulus_bits: u64,
    pub kappa: u64,
    /// Digit width `log2 B_sk`.
    pub digit_bits: u64,
    pub ell: usize,
    pub d_enc: Vec<BigUint>,
}

/// A party's evaluation key: shares of the key digits and the PRF key for re-randomizing shares.
#[derive(Clone)]
pub struct EvalKey {
    pub d_digits: Vec<BigInt>,
    pub prf_key: [u8; 32],
}

/// An input value: `X = Enc(x)` and `X^(i) = Enc(d_i x)`.
#[derive(Clone)]
pub struct Input {
    pub x: BigUint,
    pub xd: Vec<BigUint>,
}

/// One party's memory share: `<y>` and `<y d_i>` over `Z`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Mem {
    pub y: BigInt,
    pub yd: Vec<BigInt>,
}

impl PaillierHss {
    /// Setup at modulus size `modulus_bits` and statistical parameter `kappa`: memory values up to `2^kappa`.
    pub fn setup(modulus_bits: u64, kappa: u64, rng: &mut ChaCha20Rng) -> (PaillierHss, PaillierSecret, [EvalKey; 2]) {
        let (p, q, n) = loop {
            let p = random_prime(modulus_bits / 2, rng);
            let q = random_prime(modulus_bits / 2, rng);
            if p != q {
                let n = &p * &q;
                if n.bits() == modulus_bits {
                    break (p, q, n);
                }
            }
        };
        let n2 = &n * &n;
        let lambda = (&p - 1u32).lcm(&(&q - 1u32));
        let lambda_inv = lambda.modinv(&n).expect("gcd(lambda, N) = 1");
        let d = &lambda * &lambda_inv; // = 0 mod lambda, = 1 mod N, < lambda N
        // B_msg * B_sk * 2^kappa <= N with B_msg = 2^kappa: digit_bits = |N| - 2 kappa - 1.
        let digit_bits = modulus_bits - 2 * kappa - 1;
        let ell = d.bits().div_ceil(digit_bits) as usize;
        let mask = (BigUint::one() << digit_bits) - 1u32;
        let digits: Vec<BigUint> = (0..ell).map(|i| (&d >> (i as u64 * digit_bits)) & &mask).collect();
        let hss = PaillierHss { n: n.clone(), n2: n2.clone(), modulus_bits, kappa, digit_bits, ell, d_enc: Vec::new() };
        let d_enc = digits.iter().map(|di| hss.enc(di, rng)).collect();
        let hss = PaillierHss { d_enc, ..hss };
        // Shares over Z: <d_i>_1 uniform in [0, 2^kappa B_sk), <d_i>_0 = <d_i>_1 - d_i.
        let bound = BigUint::one() << (kappa + digit_bits);
        let mut e0 = Vec::with_capacity(ell);
        let mut e1 = Vec::with_capacity(ell);
        for di in &digits {
            let s1 = rng.gen_biguint_below(&bound);
            e0.push(BigInt::from(s1.clone()) - BigInt::from(di.clone()));
            e1.push(BigInt::from(s1));
        }
        let mut prf_key = [0u8; 32];
        rng.fill_bytes(&mut prf_key);
        let p2 = &p * &p;
        let q2 = &q * &q;
        let sk = PaillierSecret {
            ord_p: &p2 - &p,
            ord_q: &q2 - &q,
            p2_inv_q2: (&p2 % &q2).modinv(&q2).expect("coprime"),
            p,
            q,
            d,
            p2,
            q2,
        };
        (hss, sk, [EvalKey { d_digits: e0, prf_key }, EvalKey { d_digits: e1, prf_key }])
    }

    /// `Enc(m) = (1 + m N) r^N mod N^2`.
    pub fn enc(&self, m: &BigUint, rng: &mut impl RngCore) -> BigUint {
        let r = sample_unit(&self.n, rng);
        let g = (BigUint::one() + (m % &self.n) * &self.n) % &self.n2;
        g * r.modpow(&self.n, &self.n2) % &self.n2
    }

    pub fn dec(&self, sk: &PaillierSecret, c: &BigUint) -> BigUint {
        let u = c.modpow(&sk.d, &self.n2);
        (u - 1u32) / &self.n
    }

    /// Input encoding of `x < 2^kappa` (the message bound `B_msg` the digit width was chosen for; larger values
    /// make `d_i x` exceed `N / 2^kappa` and the share lifting fails).
    pub fn input(&self, x: &BigUint, rng: &mut impl RngCore) -> Input {
        assert!(x.bits() <= self.kappa, "input exceeds the message bound 2^kappa");
        let xd = self
            .d_enc
            .iter()
            .map(|di| {
                let r = sample_unit(&self.n, rng);
                r.modpow(&self.n, &self.n2) * di.modpow(x, &self.n2) % &self.n2
            })
            .collect();
        Input { x: self.enc(x, rng), xd }
    }

    /// Bytes of public data per input (the `ell + 1` ciphertexts mod `N^2`).
    pub fn input_bytes(&self) -> usize {
        (self.ell + 1) * (2 * self.modulus_bits as usize).div_ceil(8)
    }

    /// `F(id, j)`: a pseudorandom value in `[0, bound)` from the shared PRF key.
    fn prf(key: &[u8; 32], id: u64, j: u64, bound: &BigUint) -> BigUint {
        let mut r = ChaCha20Rng::from_seed(*key);
        r.set_stream(id);
        r.set_word_pos((j as u128) << 32);
        let bits = bound.bits() + 128;
        r.gen_biguint(bits) % bound
    }

    /// Errorless distributed discrete log: `g = h + h' N` with `h, h' < N`, output `h' h^{-1} mod N`.
    pub fn ddlog(&self, g: &BigUint) -> BigUint {
        let (hp, h) = g.div_rem(&self.n);
        let hinv = h.modinv(&self.n).expect("g is a unit mod N^2");
        hp * hinv % &self.n
    }

    fn pow_signed(&self, base: &BigUint, e: &BigInt) -> BigUint {
        match e.sign() {
            Sign::Minus => base.modinv(&self.n2).expect("unit").modpow(e.magnitude(), &self.n2),
            _ => base.modpow(e.magnitude(), &self.n2),
        }
    }

    fn pow_signed_crt(&self, sk: &PaillierSecret, base: &BigUint, e: &BigInt) -> BigUint {
        let ep = BigInt::from(sk.ord_p.clone());
        let eq = BigInt::from(sk.ord_q.clone());
        let e_p = e.mod_floor(&ep).to_biguint().unwrap();
        let e_q = e.mod_floor(&eq).to_biguint().unwrap();
        let a = (base % &sk.p2).modpow(&e_p, &sk.p2);
        let b = (base % &sk.q2).modpow(&e_q, &sk.q2);
        // CRT: x = a + P^2 * ((b - a) * (P^2)^{-1} mod Q^2)
        let diff = (&b + &sk.q2 - (&a % &sk.q2)) % &sk.q2;
        a + &sk.p2 * (diff * &sk.p2_inv_q2 % &sk.q2)
    }

    /// The combined exponent `<yd> = sum_i B^i <y d_i>`.
    fn yd(&self, m: &Mem) -> BigInt {
        m.yd.iter().enumerate().fold(BigInt::zero(), |acc, (i, v)| acc + (v << (i as u64 * self.digit_bits)))
    }

    fn finish(&self, ek: &EvalKey, gs: impl Iterator<Item = BigUint>, id: u64) -> Mem {
        let mut out: Vec<BigInt> = gs.enumerate().map(|(j, g)| BigInt::from((self.ddlog(&g) + Self::prf(&ek.prf_key, id, j as u64, &self.n)) % &self.n)).collect();
        let y = out.remove(0);
        Mem { y, yd: out }
    }

    /// Mult(input x, memory y) for one party, plain exponentiation mod `N^2` (the evaluator's path).
    pub fn mul(&self, ek: &EvalKey, x: &Input, m: &Mem, id: u64) -> Mem {
        assert_ne!(id, u64::MAX, "id u64::MAX is reserved for the memory value 1");
        let e = self.yd(m);
        let gs = std::iter::once(&x.x).chain(&x.xd).map(|b| self.pow_signed(b, &e)).collect::<Vec<_>>();
        self.finish(ek, gs.into_iter(), id)
    }

    /// The same multiplication by CRT, for the party that knows the factorization.
    pub fn mul_crt(&self, sk: &PaillierSecret, ek: &EvalKey, x: &Input, m: &Mem, id: u64) -> Mem {
        assert_ne!(id, u64::MAX, "id u64::MAX is reserved for the memory value 1");
        let e = self.yd(m);
        let gs = std::iter::once(&x.x).chain(&x.xd).map(|b| self.pow_signed_crt(sk, b, &e)).collect::<Vec<_>>();
        self.finish(ek, gs.into_iter(), id)
    }

    /// The memory value `1`: `<1>_1 = F(1) + 1`, `<1>_0 = F(1)` (over `[0, 2^kappa)`), with the key-digit shares.
    pub fn one(&self, ek: &EvalKey, party: usize) -> Mem {
        let f = BigInt::from(Self::prf(&ek.prf_key, u64::MAX, 0, &(BigUint::one() << self.kappa)));
        Mem { y: if party == 1 { f + 1 } else { f }, yd: ek.d_digits.clone() }
    }

    /// ConvertInput: `Mult(input, 1)`.
    pub fn convert_input(&self, ek: &EvalKey, party: usize, x: &Input, id: u64) -> Mem {
        self.mul(ek, x, &self.one(ek, party), id)
    }

    /// The digits of `d` (for checking shares in tests).
    pub fn digits(&self, sk: &PaillierSecret) -> Vec<BigUint> {
        let mask = (BigUint::one() << self.digit_bits) - 1u32;
        (0..self.ell).map(|i| (&sk.d >> (i as u64 * self.digit_bits)) & &mask).collect()
    }

    /// Bits of the exponent `<yd>` for a share (for the cost model).
    pub fn exponent_bits(&self, m: &Mem) -> u64 {
        self.yd(m).bits()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn check(bits: u64, seed: u64) {
        let mut rng = ChaCha20Rng::seed_from_u64(seed);
        let (hss, sk, [ek0, ek1]) = PaillierHss::setup(bits, 40, &mut rng);
        assert_eq!(hss.n.bits(), bits);
        assert!((&sk.d % &hss.n).is_one());
        let digits = hss.digits(&sk);
        let check_mem = |m0: &Mem, m1: &Mem, want: u64| {
            assert_eq!(&m1.y - &m0.y, BigInt::from(want), "value share");
            for (i, di) in digits.iter().enumerate() {
                assert_eq!(&m1.yd[i] - &m0.yd[i], BigInt::from(di.clone()) * want, "digit {i} share");
            }
        };
        // The last triple puts the product near the message bound 2^40 (x y w ~ 2^40 - 2^21).
        for (t, (x, y, w)) in [(3u64, 5u64, 7u64), (0, 9, 1), (65535, 65521, 2), ((1 << 20) - 1, (1 << 19) - 1, 2)].into_iter().enumerate() {
            let ix = hss.input(&BigUint::from(x), &mut rng);
            let iy = hss.input(&BigUint::from(y), &mut rng);
            let iw = hss.input(&BigUint::from(w), &mut rng);
            assert_eq!(hss.dec(&sk, &ix.x), BigUint::from(x));
            let base = 10 * t as u64;
            let my0 = hss.convert_input(&ek0, 0, &iy, base);
            let my1 = hss.convert_input(&ek1, 1, &iy, base);
            check_mem(&my0, &my1, y);
            let m0 = hss.mul(&ek0, &ix, &my0, base + 1);
            let m1 = hss.mul(&ek1, &ix, &my1, base + 1);
            check_mem(&m0, &m1, x * y);
            // The key holder's CRT path gives bit-identical shares.
            assert_eq!(hss.mul_crt(&sk, &ek0, &ix, &my0, base + 1), m0);
            let c0 = hss.mul(&ek0, &iw, &m0, base + 2);
            let c1 = hss.mul(&ek1, &iw, &m1, base + 2);
            check_mem(&c0, &c1, x * y * w);
        }
    }

    /// Over a modulus where non-units are common, every sampled value is a unit, and all units occur.
    #[test]
    fn encryption_randomness_is_a_unit() {
        let mut rng = ChaCha20Rng::seed_from_u64(7);
        let n = BigUint::from(3u32 * 5 * 7);
        let mut seen = std::collections::BTreeSet::new();
        for _ in 0..4000 {
            let r = sample_unit(&n, &mut rng);
            assert!(r < n && r.gcd(&n).is_one(), "r = {r}");
            seen.insert(r);
        }
        assert_eq!(seen.len(), 2 * 4 * 6);
    }

    #[test]
    fn paillier_mult_matches_clear_n2048() {
        check(2048, 1);
    }

    #[test]
    fn paillier_mult_matches_clear_n3072() {
        check(3072, 2);
    }
}
