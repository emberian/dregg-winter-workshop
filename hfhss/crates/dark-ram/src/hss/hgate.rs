//! HGate (ILL25b; Fickes–He–Lin Algorithm 1): one-hot encodings by aHMAC EvalTag/EvalKey, then ExtEval of `F`.
//!
//! **Privacy-free** (Eq. (1)): `F` is the public truth table of `g`, so ExtEval is the linear map
//! `<s z> = sum_v g(v) <s 1_v(x)>`, `<z>_E = g(x)`, `<z>_G = 0`, and no message is sent.
//!
//! **Private** (Eq. (2)): wires carry masked bits `xbar = x xor r` with `r = PRF_sk(wire id)`, and
//! `F_v(sk) = PRF_sk(out) xor g(v xor PRF_sk(in))`. With the one-hot memory values `M_v = <1_v(xbar)>`
//! (garbler share `(0, k_v)`, evaluator share `(1_v(xbar), sigma_v)`), ExtEval computes, entirely by HSS:
//!
//! - `A_w = sum_v g(v xor w) M_v` and `Ahat_T = sum_w (-1)^{|w and T|} A_w` (linear);
//! - `2^k g(x) = sum_T Ahat_T chi_T` with `chi_T = prod_{j in T} (-1)^{r_j}`, so
//!   `B = 2^{-k} sum_T chi_T(Ahat_T)`, which takes `5 * k 2^{k-1}` HSS multiplications ([`super::prf`]);
//! - `zbar = (1 - chi_out (1 - 2 B)) / 2` (five more).
//!
//! For a 2-input gate that is 25 HSS multiplications per party. The garbler sends the parity of its share of
//! `zbar` (1 bit); the evaluator adds the parity of its own share. Both parties run the identical HSS program on
//! their own shares, so the garbler's cost equals the evaluator's.

use super::ahmac::{AhmacPd, AhmacSecret};
use super::bks::{Hss, MemShare, OpCount};
use super::prf::{LocalPrf, PrfPd};

/// A gate on `arity` bits given by its truth table; bit `i` of the table index is input `i`.
#[derive(Clone, Debug)]
pub struct Gate {
    pub arity: usize,
    pub table: Vec<u8>,
}

impl Gate {
    /// Largest arity whose public-offset identifiers stay inside the per-gate ranges below
    /// (`2^k - k - 1 < 2^8` aHMAC products and `5 (k 2^{k-1} + 1) < 2^12` HSS multiplications).
    pub const MAX_ARITY: usize = 7;

    pub fn from_fn(arity: usize, f: impl Fn(usize) -> u8) -> Self {
        assert!((1..=Self::MAX_ARITY).contains(&arity), "gate arity {arity} outside 1..={}", Self::MAX_ARITY);
        Self { arity, table: (0..1usize << arity).map(f).collect() }
    }
    pub fn and2() -> Self {
        Self::from_fn(2, |v| ((v & 1) & (v >> 1)) as u8)
    }
    pub fn xor2() -> Self {
        Self::from_fn(2, |v| ((v & 1) ^ (v >> 1)) as u8)
    }
    /// `(x0 and x1) xor (x2 or x3)`: a 4-input gate whose table has no low-degree shortcut.
    pub fn mix4() -> Self {
        Self::from_fn(4, |v| (((v & 1) & ((v >> 1) & 1)) ^ (((v >> 2) & 1) | ((v >> 3) & 1))) as u8)
    }
    pub fn eval(&self, bits: &[u8]) -> u8 {
        let v = bits.iter().enumerate().fold(0usize, |a, (i, &b)| a | ((b as usize) << i));
        self.table[v]
    }
}

/// Monomial tags/keys `m_T = prod_{i in T} x_i` for every `T` (index = bitmask; `m_0` is the wire `1`),
/// by prefix products `m_T = m_{T - top} * x_top`. `bits` is `Some` for the evaluator (EvalTag) and `None`
/// for the garbler (EvalKey). Operand NTTs are taken once per wire and reused.
fn monomials(pd: &AhmacPd, one: &[u64], inputs: &[&[u64]], bits: Option<&[u8]>, id_base: u64, cnt: &mut OpCount) -> (Vec<Vec<u64>>, Vec<u8>) {
    let k = inputs.len();
    let full = 1usize << k;
    let mut m: Vec<Vec<u64>> = vec![Vec::new(); full];
    let mut mb = vec![0u8; full];
    let mut ntt: Vec<Option<Vec<u64>>> = vec![None; full];
    m[0] = one.to_vec();
    mb[0] = 1;
    let mut mult = 0u64;
    for t in 1..full {
        let top = usize::BITS as usize - 1 - t.leading_zeros() as usize;
        let rest = t & !(1 << top);
        if rest == 0 {
            m[t] = inputs[top].to_vec();
            mb[t] = bits.map_or(0, |b| b[top]);
            continue;
        }
        let single = 1usize << top;
        for idx in [rest, single] {
            if ntt[idx].is_none() {
                ntt[idx] = Some(pd.to_ntt(&m[idx]));
                *cnt = *cnt + pd.to_ntt_count();
            }
        }
        let (l, r) = (ntt[rest].as_ref().unwrap(), ntt[single].as_ref().unwrap());
        let id = id_base + mult;
        mult += 1;
        m[t] = match bits {
            Some(_) => pd.eval_tag_mul(l, r, mb[rest], mb[single], id),
            None => pd.eval_key_mul(l, r, id),
        };
        *cnt = *cnt + pd.mul_count(bits.map(|_| (mb[rest], mb[single])));
        mb[t] = mb[rest] & mb[single];
    }
    (m, mb)
}

/// One-hot encodings `<s 1_v(x)>` for all `v` by Moebius inversion of the monomials:
/// `1_v = sum_{T superset of v} (-1)^{|T| - |v|} m_T`.
pub fn onehot(pd: &AhmacPd, one: &[u64], inputs: &[&[u64]], bits: Option<&[u8]>, id_base: u64, cnt: &mut OpCount) -> Vec<Vec<u64>> {
    let k = inputs.len();
    let (m, _) = monomials(pd, one, inputs, bits, id_base, cnt);
    (0..1usize << k)
        .map(|v| {
            let terms: Vec<(i64, &[u64])> = (0..1usize << k)
                .filter(|t| t & v == v)
                .map(|t| (if (t.count_ones() - v.count_ones()) % 2 == 0 { 1 } else { -1 }, m[t].as_slice()))
                .collect();
            pd.lin(&terms)
        })
        .collect()
}

/// Privacy-free HGate, garbler: the output key.
pub fn garble_public(pd: &AhmacPd, one_key: &[u64], in_keys: &[&[u64]], gate: &Gate, gate_id: u64) -> (Vec<u64>, OpCount) {
    assert_eq!(in_keys.len(), gate.arity);
    let mut cnt = OpCount::default();
    let oh = onehot(pd, one_key, in_keys, None, gate_id << 8, &mut cnt);
    (ext_eval_public(pd, &oh, gate), cnt)
}

/// Privacy-free HGate, evaluator: the output bit and its tag.
pub fn eval_public(pd: &AhmacPd, one_tag: &[u64], in_tags: &[&[u64]], bits: &[u8], gate: &Gate, gate_id: u64) -> (u8, Vec<u64>, OpCount) {
    assert_eq!(in_tags.len(), gate.arity);
    let mut cnt = OpCount::default();
    let oh = onehot(pd, one_tag, in_tags, Some(bits), gate_id << 8, &mut cnt);
    (gate.eval(bits), ext_eval_public(pd, &oh, gate), cnt)
}

/// ExtEval for a public table: `sum_v g(v) <s 1_v>`.
fn ext_eval_public(pd: &AhmacPd, oh: &[Vec<u64>], gate: &Gate) -> Vec<u64> {
    let terms: Vec<(i64, &[u64])> = oh.iter().zip(&gate.table).filter(|(_, &g)| g == 1).map(|(t, _)| (1i64, t.as_slice())).collect();
    pd.lin(&terms)
}

/// Everything the private HGate needs besides the parties' shares.
pub struct PrivateCtx<'a> {
    pub pd: &'a AhmacPd,
    pub hss: &'a Hss,
    pub prf: &'a LocalPrf,
    pub prf_pd: &'a PrfPd,
}

impl PrivateCtx<'_> {
    /// HSS multiplications per party for a private gate of arity `k`.
    pub fn hss_muls(k: usize) -> u64 {
        assert!((1..=Gate::MAX_ARITY).contains(&k));
        LocalPrf::MULS_PER_CHI * (k as u64 * (1u64 << (k - 1)) + 1)
    }

    /// Memory value of an aHMAC wire: `(1_v, tag)` for the evaluator, `(0, key)` for the garbler.
    fn memory(&self, tag_or_key: &[u64], bit: Option<u8>) -> MemShare {
        let n = self.hss.n();
        let mut v = vec![0u64; n];
        if let Some(b) = bit {
            v[0] = b as u64;
        }
        MemShare { v, sv: tag_or_key.to_vec() }
    }

    /// ExtEval of `F_v(sk) = PRF(out) xor g(v xor PRF(in))` on one party's one-hot memory values.
    fn ext_eval_private(&self, onehot: &[MemShare], one: &MemShare, gate: &Gate, in_ids: &[u64], out_id: u64, op_base: u64, cnt: &mut OpCount) -> MemShare {
        let hss = self.hss;
        let k = gate.arity;
        let full = 1usize << k;
        let zero = || MemShare { v: vec![0; hss.n()], sv: vec![0; hss.n()] };
        // A_w = sum_v g(v xor w) M_v
        let a: Vec<MemShare> = (0..full)
            .map(|w| (0..full).filter(|&v| gate.table[v ^ w] == 1).fold(zero(), |acc, v| hss.add(&acc, &onehot[v])))
            .collect();
        let mut op = op_base;
        let mut acc = zero();
        for t in 0..full {
            // Ahat_T = sum_w (-1)^{|w and T|} A_w
            let mut ah = zero();
            for (w, aw) in a.iter().enumerate() {
                ah = if (w & t).count_ones() % 2 == 0 { hss.add(&ah, aw) } else { hss.sub(&ah, aw) };
            }
            for (j, &wid) in in_ids.iter().enumerate() {
                if t >> j & 1 == 1 {
                    ah = self.prf.mul_chi(hss, self.prf_pd, &ah, wid, op);
                    op += LocalPrf::MULS_PER_CHI;
                    *cnt = *cnt + LocalPrf::mul_chi_count(hss);
                }
            }
            acc = hss.add(&acc, &ah);
        }
        let b = hss.scale(&acc, hss.inv_mod_p(full as u64));
        let c = hss.sub(one, &hss.scale(&b, 2));
        let d = self.prf.mul_chi(hss, self.prf_pd, &c, out_id, op);
        *cnt = *cnt + LocalPrf::mul_chi_count(hss);
        hss.scale(&hss.sub(one, &d), hss.inv_mod_p(2))
    }

    fn parity(&self, share: &MemShare) -> u8 {
        (self.hss.rns.center_p(share.v[0]).rem_euclid(2)) as u8
    }

    /// Private HGate, garbler: `(output key, the 1-bit message, aHMAC count, HSS count)`.
    pub fn garble(&self, one_key: &[u64], in_keys: &[&[u64]], gate: &Gate, in_ids: &[u64], out_id: u64, gate_id: u64) -> (Vec<u64>, u8, OpCount, OpCount) {
        let mut ca = OpCount::default();
        let mut ch = OpCount::default();
        let oh = onehot(self.pd, one_key, in_keys, None, gate_id << 8, &mut ca);
        let mem: Vec<MemShare> = oh.iter().map(|k| self.memory(k, None)).collect();
        let one = self.memory(one_key, None);
        let z = self.ext_eval_private(&mem, &one, gate, in_ids, out_id, gate_id << 12, &mut ch);
        let msg = self.parity(&z);
        (z.sv, msg, ca, ch)
    }

    /// Private HGate, evaluator, given the garbler's bit: `(zbar, output tag, aHMAC count, HSS count)`.
    #[allow(clippy::too_many_arguments)]
    pub fn eval(&self, one_tag: &[u64], in_tags: &[&[u64]], bits: &[u8], gate: &Gate, in_ids: &[u64], out_id: u64, gate_id: u64, msg: u8) -> (u8, Vec<u64>, OpCount, OpCount) {
        let mut ca = OpCount::default();
        let mut ch = OpCount::default();
        let oh = onehot(self.pd, one_tag, in_tags, Some(bits), gate_id << 8, &mut ca);
        let k = gate.arity;
        let v = bits.iter().enumerate().fold(0usize, |a, (i, &b)| a | ((b as usize) << i));
        let mem: Vec<MemShare> = oh.iter().enumerate().map(|(u, t)| self.memory(t, Some(u8::from(u == v)))).collect();
        debug_assert_eq!(mem.len(), 1 << k);
        let one = self.memory(one_tag, Some(1));
        let z = self.ext_eval_private(&mem, &one, gate, in_ids, out_id, gate_id << 12, &mut ch);
        (self.parity(&z) ^ msg, z.sv, ca, ch)
    }
}

/// Garbler-side setup shared by the tests and the benchmark.
pub struct Setup {
    pub pd: AhmacPd,
    pub sk: AhmacSecret,
    pub hss: Hss,
    pub prf: LocalPrf,
    pub prf_pd: PrfPd,
    pub prf_key: Vec<u8>,
    /// `(k_1, sigma_1)`: the authenticated constant 1.
    pub one: (Vec<u64>, Vec<u64>),
}

impl Setup {
    pub fn new(n: usize, prf_key_bits: usize, seed: u64) -> Self {
        use super::ring::{sample_ternary, SecretRng, P61, Q62A, Q62B};
        use rand::{RngCore, SeedableRng};
        let mut rng = SecretRng::seed_from_u64(seed);
        let s = sample_ternary(&mut rng, n);
        let (pd, sk) = AhmacPd::keygen(n, &[P61, Q62A, Q62B], &s, [0xa5; 16], &mut rng);
        let hss = Hss::new(n, &[P61, Q62A], [0x5a; 16]);
        let hsk = hss.secret(&s);
        let prf_key: Vec<u8> = (0..prf_key_bits).map(|_| (rng.next_u32() & 1) as u8).collect();
        let prf = LocalPrf::new(prf_key_bits, [0x3c; 16]);
        let prf_pd = PrfPd::encode(&hss, &hsk, &prf_key, &mut rng);
        let one = pd.auth(&sk, 1, &mut rng);
        Setup { pd, sk, hss, prf, prf_pd, prf_key, one }
    }

    pub fn ctx(&self) -> PrivateCtx<'_> {
        PrivateCtx { pd: &self.pd, hss: &self.hss, prf: &self.prf, prf_pd: &self.prf_pd }
    }
}

#[cfg(test)]
mod tests {
    use super::super::ring::SecretRng;
    use super::*;
    use rand::SeedableRng;

    fn check_public(gate: &Gate, n: usize, seed: u64, mutate: Option<&dyn Fn(&mut Vec<u8>, &mut Vec<Vec<u64>>)>) -> usize {
        let st = Setup::new(n, 8, seed);
        let mut rng = SecretRng::seed_from_u64(seed + 1);
        let k = gate.arity;
        let mut rejected = 0;
        for v in 0..1usize << k {
            let bits: Vec<u8> = (0..k).map(|i| ((v >> i) & 1) as u8).collect();
            let auth: Vec<(Vec<u64>, Vec<u64>)> = bits.iter().map(|&b| st.pd.auth(&st.sk, b, &mut rng)).collect();
            let keys: Vec<&[u64]> = auth.iter().map(|(k, _)| k.as_slice()).collect();
            let (kz, _) = garble_public(&st.pd, &st.one.0, &keys, gate, v as u64);
            let mut ebits = bits.clone();
            let mut etags: Vec<Vec<u64>> = auth.iter().map(|(_, t)| t.clone()).collect();
            if let Some(f) = mutate {
                f(&mut ebits, &mut etags);
            }
            let tags: Vec<&[u64]> = etags.iter().map(|t| t.as_slice()).collect();
            let (z, tz, _) = eval_public(&st.pd, &st.one.1, &tags, &ebits, gate, v as u64);
            let ok = st.pd.verify(&st.sk, &kz, &tz, z as i64);
            if mutate.is_none() {
                assert_eq!(z, gate.eval(&bits));
                assert!(ok, "tag equation fails at input {v:b}");
                assert!(st.pd.verify_lifted(&st.sk, &kz, &tz, z as i64));
            } else if !ok {
                rejected += 1;
            }
        }
        rejected
    }

    #[test]
    fn public_hgate_tag_equation_and2_xor2_mix4() {
        for n in [1usize << 12, 1 << 13] {
            check_public(&Gate::and2(), n, 1, None);
            check_public(&Gate::xor2(), n, 2, None);
        }
        check_public(&Gate::mix4(), 1 << 12, 3, None);
    }

    #[test]
    fn rejects_flipped_wire_value_by_tag_equation() {
        let flip: &dyn Fn(&mut Vec<u8>, &mut Vec<Vec<u64>>) = &|b, _| b[0] ^= 1;
        for gate in [Gate::and2(), Gate::xor2(), Gate::mix4()] {
            let total = 1usize << gate.arity;
            assert_eq!(check_public(&gate, 1 << 12, 5, Some(flip)), total, "every flipped input must break the tag equation");
        }
    }

    #[test]
    fn rejects_tampered_tag_share_by_tag_equation() {
        let bump: &dyn Fn(&mut Vec<u8>, &mut Vec<Vec<u64>>) = &|_, t| t[1][17] = (t[1][17] + 1) % super::super::ring::P61;
        for gate in [Gate::and2(), Gate::xor2(), Gate::mix4()] {
            let total = 1usize << gate.arity;
            assert_eq!(check_public(&gate, 1 << 12, 6, Some(bump)), total, "every tampered tag must break the tag equation");
        }
    }

    fn run_private(st: &Setup, gate: &Gate, x: [u8; 2], ids: [u64; 3], gate_id: u64, rng: &mut SecretRng) -> (u8, bool, u8) {
        let ctx = st.ctx();
        let r = [st.prf.eval_clear(&st.prf_key, ids[0]), st.prf.eval_clear(&st.prf_key, ids[1])];
        let xbar = [x[0] ^ r[0], x[1] ^ r[1]];
        let a: Vec<(Vec<u64>, Vec<u64>)> = xbar.iter().map(|&b| st.pd.auth(&st.sk, b, rng)).collect();
        let (kz, msg, _, _) = ctx.garble(&st.one.0, &[&a[0].0, &a[1].0], gate, &ids[..2], ids[2], gate_id);
        let (zbar, tz, _, _) = ctx.eval(&st.one.1, &[&a[0].1, &a[1].1], &xbar, gate, &ids[..2], ids[2], gate_id, msg);
        let ok = st.pd.verify(&st.sk, &kz, &tz, zbar as i64) && st.pd.verify_lifted(&st.sk, &kz, &tz, zbar as i64);
        (zbar, ok, gate.eval(&x) ^ st.prf.eval_clear(&st.prf_key, ids[2]))
    }

    #[test]
    fn private_hgate_outputs_masked_value_with_valid_tag() {
        let st = Setup::new(1 << 12, 64, 42);
        let mut rng = SecretRng::seed_from_u64(43);
        let mut gid = 0;
        for gate in [Gate::and2(), Gate::xor2()] {
            for v in 0..4u8 {
                for ids in [[1u64, 2, 3], [10, 11, 12]] {
                    gid += 1;
                    let (zbar, ok, want) = run_private(&st, &gate, [v & 1, v >> 1], ids, gid, &mut rng);
                    assert_eq!(zbar, want, "gate {:?} x={v:02b} ids={ids:?}", gate.table);
                    assert!(ok);
                }
            }
        }
    }

    /// The evaluator runs the private gate on a flipped masked input bit (with its honest tag and the garbler's
    /// honest message): the output tag must fail the tag equation for whatever output it computes.
    #[test]
    fn rejects_flipped_masked_input_in_private_gate_by_tag_equation() {
        let st = Setup::new(1 << 12, 64, 44);
        let ctx = st.ctx();
        let mut rng = SecretRng::seed_from_u64(45);
        for gate in [Gate::and2(), Gate::xor2()] {
            for v in 0..4u8 {
                let xbar = [v & 1, v >> 1];
                let a: Vec<(Vec<u64>, Vec<u64>)> = xbar.iter().map(|&b| st.pd.auth(&st.sk, b, &mut rng)).collect();
                let gid = 200 + v as u64;
                let (kz, msg, _, _) = ctx.garble(&st.one.0, &[&a[0].0, &a[1].0], &gate, &[4, 5], 6, gid);
                let bad = [xbar[0] ^ 1, xbar[1]];
                let (z, tz, _, _) = ctx.eval(&st.one.1, &[&a[0].1, &a[1].1], &bad, &gate, &[4, 5], 6, gid, msg);
                assert!(!st.pd.verify(&st.sk, &kz, &tz, z as i64), "gate {:?} xbar={v:02b}", gate.table);
                assert!(!st.pd.verify(&st.sk, &kz, &tz, 1 - z as i64));
            }
        }
    }

    /// Two private gates in sequence: `(x0 and x1) xor x2`, the first gate's output wire feeding the second.
    #[test]
    fn private_hgate_chain_of_two_gates() {
        let st = Setup::new(1 << 12, 64, 46);
        let ctx = st.ctx();
        let mut rng = SecretRng::seed_from_u64(47);
        let mask = |id| st.prf.eval_clear(&st.prf_key, id);
        for v in 0..8u8 {
            let x = [v & 1, (v >> 1) & 1, v >> 2];
            let xbar: Vec<u8> = (0..3).map(|i| x[i] ^ mask(i as u64)).collect();
            let a: Vec<(Vec<u64>, Vec<u64>)> = xbar.iter().map(|&b| st.pd.auth(&st.sk, b, &mut rng)).collect();
            let gid = 10 * v as u64;
            let (k3, m1, _, _) = ctx.garble(&st.one.0, &[&a[0].0, &a[1].0], &Gate::and2(), &[0, 1], 3, gid);
            let (z3, t3, _, _) = ctx.eval(&st.one.1, &[&a[0].1, &a[1].1], &xbar[..2], &Gate::and2(), &[0, 1], 3, gid, m1);
            let (k4, m2, _, _) = ctx.garble(&st.one.0, &[&k3, &a[2].0], &Gate::xor2(), &[3, 2], 4, gid + 1);
            let (z4, t4, _, _) = ctx.eval(&st.one.1, &[&t3, &a[2].1], &[z3, xbar[2]], &Gate::xor2(), &[3, 2], 4, gid + 1, m2);
            assert_eq!(z4 ^ mask(4), (x[0] & x[1]) ^ x[2]);
            assert!(st.pd.verify(&st.sk, &k4, &t4, z4 as i64));
        }
    }
}
