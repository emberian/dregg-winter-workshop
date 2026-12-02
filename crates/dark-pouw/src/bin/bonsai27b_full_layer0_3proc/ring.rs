//! Rings of the authenticated wires: [`Fp61`] (one plane, the wires of [`Au`]) and [`Zm`] `= F_p61 x F_m61`, the
//! two-plane ring of the wrap-free truncation over `M = p61 * m61` ([`super::rnsgates`]).
//!
//! An element of [`Zm`] is the pair of its residues; every protocol message of a [`Zm`] primitive carries the two planes
//! of each element next to each other (16 bytes per element), so a two-plane primitive takes exactly the rounds of its
//! one-plane original ([`super::ringmpc`]). The MAC key is an element of the same ring: plane `p` uses `Delta_i`, plane
//! `q` the separate key parts `Delta'_i` (`rnsgates::plane_q_key_part`), so a forgery has to guess the missing key part
//! in each plane independently.
//!
//! Linear maps act plane by plane, each with its own field arithmetic ([`Plane`]): [`Aw::lin`] takes the map once
//! instantiated for `p61` and once for `m61` and applies each to its plane. At [`Fp61`] only the first is used, so a
//! generic primitive or linear helper at `R = Fp61` computes exactly what today's `Fp61` code computes.

use super::rnsgates::Au2;
use super::*;
use dark_nonlin::rns_trunc::{m61_add, m61_from_i128, m61_mul, m61_reduce128, m61_sub, M61};

/// Ring arithmetic and the uniform sampler both holders of a stream draw identically.
pub trait Arith: Sized + 'static {
    type E: Copy + Default + PartialEq + std::fmt::Debug + Send + Sync;
    /// Deferred-reduction accumulator of up to 32 products ([`Arith::acc`], [`Arith::fold`]).
    type Acc: Copy + Default;
    const NAME: &'static str;
    fn add(a: Self::E, b: Self::E) -> Self::E;
    fn sub(a: Self::E, b: Self::E) -> Self::E;
    fn mul(a: Self::E, b: Self::E) -> Self::E;
    /// The residue(s) of an integer.
    fn from_i128(v: i128) -> Self::E;
    /// Uniform element (each plane bias `< 2^-67`). At [`Fp61`] this is `Stream::fp`.
    fn rand(s: &mut Stream) -> Self::E;
    fn acc(acc: Self::Acc, a: Self::E, b: Self::E) -> Self::Acc;
    fn fold(acc: Self::Acc) -> Self::E;
    fn zero() -> Self::E {
        Self::E::default()
    }
    fn neg(a: Self::E) -> Self::E {
        Self::sub(Self::zero(), a)
    }
    fn rands(s: &mut Stream, n: usize) -> Vec<Self::E> {
        (0..n).map(|_| Self::rand(s)).collect()
    }
    fn vadd(a: &[Self::E], b: &[Self::E]) -> Vec<Self::E> {
        a.iter().zip(b).map(|(&x, &y)| Self::add(x, y)).collect()
    }
    fn vsub(a: &[Self::E], b: &[Self::E]) -> Vec<Self::E> {
        a.iter().zip(b).map(|(&x, &y)| Self::sub(x, y)).collect()
    }
    fn vneg(a: &[Self::E]) -> Vec<Self::E> {
        a.iter().map(|&x| Self::neg(x)).collect()
    }
}

/// One plane: a prime field of 61-bit words.
pub trait Plane: Arith<E = u64, Acc = u128> {}

/// `F_p61`, `p61 = 2^61 - 2^54 + 1`.
pub struct Fp61;
/// `F_m61`, `m61 = 2^61 - 1` (plane `q` of [`Zm`]).
pub struct Fm61;
/// `Z_M = F_p61 x F_m61`, `M = p61 m61`.
pub struct Zm;

impl Arith for Fp61 {
    type E = u64;
    type Acc = u128;
    const NAME: &'static str = "fp61";
    #[inline]
    fn add(a: u64, b: u64) -> u64 {
        fp61_add(a, b)
    }
    #[inline]
    fn sub(a: u64, b: u64) -> u64 {
        fp61_sub(a, b)
    }
    #[inline]
    fn mul(a: u64, b: u64) -> u64 {
        fp61_mul(a, b)
    }
    fn from_i128(v: i128) -> u64 {
        fp_from_i128(v)
    }
    #[inline]
    fn rand(s: &mut Stream) -> u64 {
        s.fp()
    }
    #[inline]
    fn acc(acc: u128, a: u64, b: u64) -> u128 {
        acc + a as u128 * b as u128
    }
    #[inline]
    fn fold(acc: u128) -> u64 {
        fp61_reduce128(acc)
    }
}

impl Plane for Fp61 {
}

impl Arith for Fm61 {
    type E = u64;
    type Acc = u128;
    const NAME: &'static str = "m61";
    #[inline]
    fn add(a: u64, b: u64) -> u64 {
        m61_add(a, b)
    }
    #[inline]
    fn sub(a: u64, b: u64) -> u64 {
        m61_sub(a, b)
    }
    #[inline]
    fn mul(a: u64, b: u64) -> u64 {
        m61_mul(a, b)
    }
    fn from_i128(v: i128) -> u64 {
        m61_from_i128(v)
    }
    #[inline]
    fn rand(s: &mut Stream) -> u64 {
        m61_reduce128(s.u128())
    }
    #[inline]
    fn acc(acc: u128, a: u64, b: u64) -> u128 {
        acc + a as u128 * b as u128
    }
    #[inline]
    fn fold(acc: u128) -> u64 {
        m61_reduce128(acc)
    }
}

impl Plane for Fm61 {
}

impl Arith for Zm {
    type E = (u64, u64);
    type Acc = (u128, u128);
    const NAME: &'static str = "zm";
    #[inline]
    fn add(a: (u64, u64), b: (u64, u64)) -> (u64, u64) {
        (fp61_add(a.0, b.0), m61_add(a.1, b.1))
    }
    #[inline]
    fn sub(a: (u64, u64), b: (u64, u64)) -> (u64, u64) {
        (fp61_sub(a.0, b.0), m61_sub(a.1, b.1))
    }
    #[inline]
    fn mul(a: (u64, u64), b: (u64, u64)) -> (u64, u64) {
        (fp61_mul(a.0, b.0), m61_mul(a.1, b.1))
    }
    fn from_i128(v: i128) -> (u64, u64) {
        (fp_from_i128(v), m61_from_i128(v))
    }
    /// Plane `p` then plane `q` from the same stream.
    #[inline]
    fn rand(s: &mut Stream) -> (u64, u64) {
        let p = s.fp();
        (p, m61_reduce128(s.u128()))
    }
    #[inline]
    fn acc(acc: (u128, u128), a: (u64, u64), b: (u64, u64)) -> (u128, u128) {
        (acc.0 + a.0 as u128 * b.0 as u128, acc.1 + a.1 as u128 * b.1 as u128)
    }
    #[inline]
    fn fold(acc: (u128, u128)) -> (u64, u64) {
        (fp61_reduce128(acc.0), m61_reduce128(acc.1))
    }
}

/// The protocol-facing side of a ring: wire encoding, the MAC key, plane-wise linear maps, and the two operations whose
/// construction differs between the rings (the verified truncation and the opening of its output).
pub trait Ring: Arith {
    /// Bytes per element on the wire.
    const BYTES: usize;
    fn enc(v: &[Self::E]) -> Vec<u8>;
    /// Decode a received message. [`Zm`] aborts on a word that is not a reduced element of its plane (an honest sender
    /// only sends reduced words); [`Fp61`] decodes as today's `dec_u64`.
    fn dec(b: &[u8]) -> Vec<Self::E>;
    /// Append the words of `v` to a MAC-check stream.
    fn words(v: &[Self::E], out: &mut Vec<u64>);
    /// `Delta_i` (both planes' key parts at [`Zm`]); `p` must hold it (`i != p.id`).
    fn key_part(p: &Party, i: usize) -> Self::E;
    /// A linear map given per plane: `fp` on plane `p` (the whole element at [`Fp61`]), `fq` on plane `q`.
    fn lin(x: &[Self::E], fp: impl Fn(&[u64]) -> Vec<u64>, fq: impl Fn(&[u64]) -> Vec<u64>) -> Vec<Self::E>;
    /// Verified truncation `round(x / 2^s) + e` of `|x| < 2^vb` with first dealer `dealer`: [`Party::trunc_v`] at
    /// [`Fp61`] (`e in {-1, 0, 1}`, output pair-held by the dealer's evaluators, range check of the output), and
    /// [`Party::trunc_rns`] at [`Zm`] (`e in (-2, 2)`, output three-way, no range check).
    fn trunc(p: &mut Party, x: &Aw<Self>, vb: u32, s: u32, dealer: Option<usize>) -> Aw<Self>;
    /// MAC-checked opening between `d`'s evaluators of a value derived from a [`Ring::trunc`] output: at [`Fp61`] it is
    /// pair-held and [`Party::open_pair`] opens it; at [`Zm`] it is three-way and [`Party::open_any_r`] folds `d`'s
    /// shares in through padded hand-overs, in the same single round. `d` gets an empty vector.
    fn open_trunc(p: &mut Party, d: usize, w: &Aw<Self>, tclass: &str) -> Vec<Self::E>;
    /// A [`Ring::trunc`] output made pair-held by `d`'s evaluators, as the pair-held matrix work needs: already so at
    /// [`Fp61`] (returned unchanged, no message); at [`Zm`], `d` hands its shares over ([`Party::to_pair_r`]).
    fn pair_held(p: &mut Party, x: &Aw<Self>, d: usize) -> Aw<Self>;
    /// Single-unpack authenticated ternary GEMM: unpacks each row of `codes` ONCE across all value and MAC planes.
    fn ternary_gemm(codes: &linear::Codes, q: &[i128], n: usize, k: usize, x: &Aw<Self>, t: usize) -> Aw<Self>;
    /// Multithreaded cache-blocked matrix product `X (m x k) * Y` (`Y` is `k x n`, or `n x k` if `ytrans`).
    fn matmul_fast(x: &[Self::E], y: &[Self::E], m: usize, k: usize, n: usize, ytrans: bool) -> Vec<Self::E>;
    /// Expand `len` replicated CNF PCG components `(own, prev)` for custodian `id` from `pcg` and pairwise seeds.
    fn pcg_take(pcg: &mut super::pcgcorr::Pcg, id: usize, pair: &[[u8; 32]; 3], len: usize) -> (Vec<Self::E>, Vec<Self::E>);
}

impl Ring for Fp61 {
    const BYTES: usize = 8;
    fn enc(v: &[u64]) -> Vec<u8> {
        enc_u64(v)
    }
    fn dec(b: &[u8]) -> Vec<u64> {
        dec_u64(b)
    }
    fn words(v: &[u64], out: &mut Vec<u64>) {
        out.extend_from_slice(v);
    }
    fn key_part(p: &Party, i: usize) -> u64 {
        assert_ne!(i, p.id, "custodian {} does not hold Delta_{i}", p.id);
        p.dk[i]
    }
    fn lin(x: &[u64], fp: impl Fn(&[u64]) -> Vec<u64>, _fq: impl Fn(&[u64]) -> Vec<u64>) -> Vec<u64> {
        fp(x)
    }
    fn trunc(p: &mut Party, x: &Aw<Self>, vb: u32, s: u32, dealer: Option<usize>) -> Aw<Self> {
        p.trunc_v(&x.to_au(), vb, s, true, dealer).into()
    }
    fn open_trunc(p: &mut Party, d: usize, w: &Aw<Self>, tclass: &str) -> Vec<u64> {
        p.open_pair(d, &w.to_au(), tclass)
    }
    fn pair_held(_p: &mut Party, x: &Aw<Self>, _d: usize) -> Aw<Self> {
        x.clone()
    }
    fn ternary_gemm(codes: &linear::Codes, q: &[i128], n: usize, k: usize, x: &Aw<Self>, t: usize) -> Aw<Self> {
        linear::gemm_fp61_aw(codes, q, n, k, x, t)
    }
    fn matmul_fast(x: &[u64], y: &[u64], m: usize, k: usize, n: usize, ytrans: bool) -> Vec<u64> {
        linear::matmul_plane::<Fp61>(x, y, m, k, n, ytrans)
    }
    fn pcg_take(pcg: &mut super::pcgcorr::Pcg, _id: usize, _pair: &[[u8; 32]; 3], len: usize) -> (Vec<u64>, Vec<u64>) {
        pcg.take_raw(len)
    }
}

impl Ring for Zm {
    const BYTES: usize = 16;
    fn enc(v: &[(u64, u64)]) -> Vec<u8> {
        let mut out = Vec::with_capacity(16 * v.len());
        for &(p, q) in v {
            out.extend_from_slice(&p.to_le_bytes());
            out.extend_from_slice(&q.to_le_bytes());
        }
        out
    }
    fn dec(b: &[u8]) -> Vec<(u64, u64)> {
        assert_eq!(b.len() % 16, 0, "malformed two-plane message: {} bytes", b.len());
        b.chunks_exact(16)
            .enumerate()
            .map(|(i, c)| {
                let (p, q) = (u64::from_le_bytes(c[..8].try_into().unwrap()), u64::from_le_bytes(c[8..].try_into().unwrap()));
                if p >= P61 || q >= M61 {
                    panic!("malformed two-plane message: element {i} = ({p}, {q}) is not reduced");
                }
                (p, q)
            })
            .collect()
    }
    fn words(v: &[(u64, u64)], out: &mut Vec<u64>) {
        out.reserve(2 * v.len());
        for &(p, q) in v {
            out.push(p);
            out.push(q);
        }
    }
    fn key_part(p: &Party, i: usize) -> (u64, u64) {
        assert_ne!(i, p.id, "custodian {} does not hold Delta_{i}", p.id);
        (p.dk[i], p.dk_q[i])
    }
    fn lin(x: &[(u64, u64)], fp: impl Fn(&[u64]) -> Vec<u64>, fq: impl Fn(&[u64]) -> Vec<u64>) -> Vec<(u64, u64)> {
        let (p, q): (Vec<u64>, Vec<u64>) = x.iter().copied().unzip();
        let (yp, yq) = (fp(&p), fq(&q));
        assert_eq!(yp.len(), yq.len(), "a plane-wise linear map gave planes of different lengths");
        yp.into_iter().zip(yq).collect()
    }
    fn trunc(p: &mut Party, x: &Aw<Self>, vb: u32, s: u32, dealer: Option<usize>) -> Aw<Self> {
        (&p.trunc_rns(&x.to_au2(), vb, s, dealer)).into()
    }
    fn open_trunc(p: &mut Party, d: usize, w: &Aw<Self>, tclass: &str) -> Vec<(u64, u64)> {
        let (z, mz) = p.open_any_r::<Zm>(d, w, tclass);
        if p.id != d {
            p.record_r::<Zm>(d, &z, &mz);
        }
        z
    }
    fn pair_held(p: &mut Party, x: &Aw<Self>, d: usize) -> Aw<Self> {
        p.to_pair_r::<Zm>(x, d)
    }
    fn ternary_gemm(codes: &linear::Codes, q: &[i128], n: usize, k: usize, x: &Aw<Self>, t: usize) -> Aw<Self> {
        linear::gemm_zm_aw(codes, q, n, k, x, t)
    }
    fn matmul_fast(x: &[(u64, u64)], y: &[(u64, u64)], m: usize, k: usize, n: usize, ytrans: bool) -> Vec<(u64, u64)> {
        let (xp, xq): (Vec<u64>, Vec<u64>) = x.iter().copied().unzip();
        let (yp, yq): (Vec<u64>, Vec<u64>) = y.iter().copied().unzip();
        let rp = linear::matmul_plane::<Fp61>(&xp, &yp, m, k, n, ytrans);
        let rq = linear::matmul_plane::<Fm61>(&xq, &yq, m, k, n, ytrans);
        rp.into_iter().zip(rq).collect()
    }
    fn pcg_take(pcg: &mut super::pcgcorr::Pcg, id: usize, pair: &[[u8; 32]; 3], len: usize) -> (Vec<(u64, u64)>, Vec<(u64, u64)>) {
        let cur = pcg.cursor();
        let (po, pp) = pcg.take_raw(len);
        // Plane `q` (`m61`) CNF replicated components from the same pair seeds `S_id = {id, id+1}` and `S_{id-1} = {id-1, id}`,
        // bound to `cur` so every slot is fresh and party `i`'s `own` matches party `i + 1`'s `prev`.
        let qo = Fm61::rands(&mut Stream::new(&pair[(id + 1) % 3], "pcg/m61/rep", cur), len);
        let qp = Fm61::rands(&mut Stream::new(&pair[(id + 2) % 3], "pcg/m61/rep", cur), len);
        (po.into_iter().zip(qo).collect(), pp.into_iter().zip(qp).collect())
    }
}

/// Authenticated additive share over ring `R`: value shares `v` and MAC shares `m`, `sum_p m_p = Delta sum_p v_p`.
pub struct Aw<R: Arith> {
    pub v: Vec<R::E>,
    pub m: Vec<R::E>,
}

impl<R: Arith> Clone for Aw<R> {
    fn clone(&self) -> Self {
        Self { v: self.v.clone(), m: self.m.clone() }
    }
}

impl<R: Arith> Default for Aw<R> {
    fn default() -> Self {
        Self { v: Vec::new(), m: Vec::new() }
    }
}

impl<R: Arith> std::fmt::Debug for Aw<R> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Aw").field("ring", &R::NAME).field("v", &self.v).field("m", &self.m).finish()
    }
}

impl<R: Arith> Aw<R> {
    pub fn zeros(n: usize) -> Self {
        Self { v: vec![R::zero(); n], m: vec![R::zero(); n] }
    }
    pub fn len(&self) -> usize {
        self.v.len()
    }
    pub fn range(&self, r: std::ops::Range<usize>) -> Self {
        Self { v: self.v[r.clone()].to_vec(), m: self.m[r].to_vec() }
    }
    pub fn gather(&self, idx: &[usize]) -> Self {
        Self { v: idx.iter().map(|&i| self.v[i]).collect(), m: idx.iter().map(|&i| self.m[i]).collect() }
    }
    pub fn add(&self, o: &Self) -> Self {
        Self { v: R::vadd(&self.v, &o.v), m: R::vadd(&self.m, &o.m) }
    }
    pub fn sub(&self, o: &Self) -> Self {
        Self { v: R::vsub(&self.v, &o.v), m: R::vsub(&self.m, &o.m) }
    }
    pub fn neg(&self) -> Self {
        Self { v: R::vneg(&self.v), m: R::vneg(&self.m) }
    }
    pub fn extend(&mut self, o: &Self) {
        self.v.extend_from_slice(&o.v);
        self.m.extend_from_slice(&o.m);
    }
    pub fn is_zero(&self) -> bool {
        self.v.iter().chain(&self.m).all(|&x| x == R::zero())
    }
}

impl<R: Ring> Aw<R> {
    /// The same plane-wise linear map on value and MAC shares ([`Ring::lin`]).
    pub fn lin(&self, fp: impl Fn(&[u64]) -> Vec<u64>, fq: impl Fn(&[u64]) -> Vec<u64>) -> Self {
        Self { v: R::lin(&self.v, &fp, &fq), m: R::lin(&self.m, &fp, &fq) }
    }
}

impl From<Au> for Aw<Fp61> {
    fn from(a: Au) -> Self {
        Self { v: a.v, m: a.m }
    }
}

impl From<Aw<Fp61>> for Au {
    fn from(a: Aw<Fp61>) -> Self {
        Au { v: a.v, m: a.m }
    }
}

impl Aw<Fp61> {
    pub fn to_au(&self) -> Au {
        Au { v: self.v.clone(), m: self.m.clone() }
    }
}

impl From<&Au2> for Aw<Zm> {
    fn from(a: &Au2) -> Self {
        assert_eq!(a.p.len(), a.q.len(), "two-plane wire with planes of different lengths");
        Self { v: a.p.v.iter().copied().zip(a.q.v.iter().copied()).collect(), m: a.p.m.iter().copied().zip(a.q.m.iter().copied()).collect() }
    }
}

impl Aw<Zm> {
    pub fn to_au2(&self) -> Au2 {
        let (pv, qv): (Vec<u64>, Vec<u64>) = self.v.iter().copied().unzip();
        let (pm, qm): (Vec<u64>, Vec<u64>) = self.m.iter().copied().unzip();
        Au2 { p: Au { v: pv, m: pm }, q: Au { v: qv, m: qm } }
    }
}

/// Plane-generic linear helpers of the Mode A block (`layer.rs`), each the same arithmetic as its `Fp61` original at
/// `F = Fp61`.
pub mod linear {
    use super::*;
    use dark_pouw::bonsai_ternary_pouw::GROUP;

    /// [`dark_pouw::bonsai_ternary_pouw::signed_fwht_fp61`] over the plane `F`: `x <- H_block (signs * x)` per block.
    pub fn signed_fwht<F: Plane>(x: &mut [u64], signs: &[i8], block: usize) {
        assert!(block.is_power_of_two() && x.len() % block == 0 && signs.len() == x.len());
        for (v, &s) in x.iter_mut().zip(signs) {
            if s < 0 {
                *v = F::neg(*v);
            }
        }
        for blk in x.chunks_exact_mut(block) {
            let mut h = 1;
            while h < block {
                for base in (0..block).step_by(2 * h) {
                    for i in base..base + h {
                        let (a, b) = (blk[i], blk[i + h]);
                        blk[i] = F::add(a, b);
                        blk[i + h] = F::sub(a, b);
                    }
                }
                h *= 2;
            }
        }
    }

    /// `layer::rotate` over the plane `F`.
    pub fn rotate<F: Plane>(x: &[u64], t: usize, signs: &[i8], block: usize) -> Vec<u64> {
        let k = signs.len();
        let mut y = x.to_vec();
        for r in 0..t {
            signed_fwht::<F>(&mut y[r * k..(r + 1) * k], signs, block);
        }
        y
    }

    /// Ternary codes of an `n x k` projection, row-major: one byte per code, or packed two bits per code (the MLX
    /// layout, 16 codes per word, field `c + 1`), a quarter of the memory, for the full model's 64 layers held by every
    /// custodian process.
    pub enum Codes {
        I8(Vec<i8>),
        Packed(Vec<u32>),
    }

    impl Codes {
        /// Pack `{-1, 0, 1}` codes (`k` per row, a multiple of 16).
        pub fn pack(c: &[i8]) -> Self {
            assert_eq!(c.len() % 16, 0);
            Codes::Packed(
                c.chunks_exact(16)
                    .map(|ch| {
                        ch.iter().enumerate().fold(0u32, |w, (l, &v)| {
                            assert!((-1..=1).contains(&v), "code {v} is not ternary");
                            w | (((v + 1) as u32) << (2 * l))
                        })
                    })
                    .collect(),
            )
        }
        /// Number of codes (`k` codes per row).
        pub fn len(&self, k: usize) -> usize {
            match self {
                Codes::I8(c) => c.len(),
                Codes::Packed(w) => {
                    let _ = k;
                    16 * w.len()
                }
            }
        }
        /// Row `j`'s `k` codes into `out`.
        #[inline]
        pub fn row(&self, j: usize, k: usize, out: &mut [i8]) {
            match self {
                Codes::I8(c) => out.copy_from_slice(&c[j * k..(j + 1) * k]),
                Codes::Packed(w) => {
                    for (i, &word) in w[j * k / 16..(j + 1) * k / 16].iter().enumerate() {
                        for l in 0..16 {
                            out[16 * i + l] = ((word >> (2 * l)) & 3) as i8 - 1;
                        }
                    }
                }
            }
        }
    }

    /// `IntProj::gemm` over the plane `F`: `codes` (`n x k`, ternary), integer group scales `q` (`n x k / GROUP`). Each
    /// 61-bit share entry is split into 8 unsigned byte planes; per `(row, group)` the eight `u8 x s8` dot products
    /// accumulate exactly in `i32`, recombine into an `i128`, reduce once into `F` and take the group scale.
    pub fn gemm<F: Plane>(codes: &Codes, q: &[i128], n: usize, k: usize, x: &[u64], t: usize) -> Vec<u64> {
        let g = k / GROUP;
        assert_eq!(x.len(), t * k);
        assert_eq!(codes.len(k), n * k);
        let qf: Vec<u64> = q.iter().map(|&v| F::from_i128(v)).collect();
        let mut planes = vec![0u8; t * 8 * k];
        for r in 0..t {
            for c in 0..k {
                let v = x[r * k + c];
                for l in 0..8 {
                    planes[(r * 8 + l) * k + c] = (v >> (8 * l)) as u8;
                }
            }
        }
        const NB: usize = 32;
        let blocks = par_map(n.div_ceil(NB), |cb| {
            let (n0, n1) = (cb * NB, ((cb + 1) * NB).min(n));
            let mut out = vec![0u64; t * (n1 - n0)];
            let mut row = vec![0i8; k];
            for j in n0..n1 {
                codes.row(j, k, &mut row);
                let cr = &row[..];
                let qr = &qf[j * g..(j + 1) * g];
                for r in 0..t {
                    let mut acc = 0u64;
                    for gi in 0..g {
                        let cs = &cr[gi * GROUP..(gi + 1) * GROUP];
                        let mut p: i128 = 0;
                        for l in 0..8 {
                            let pl = &planes[(r * 8 + l) * k + gi * GROUP..(r * 8 + l) * k + (gi + 1) * GROUP];
                            let mut s = 0i32;
                            for c in 0..GROUP {
                                s += cs[c] as i32 * pl[c] as i32;
                            }
                            p += (s as i128) << (8 * l);
                        }
                        acc = F::add(acc, F::mul(F::from_i128(p), qr[gi]));
                    }
                    out[r * (n1 - n0) + (j - n0)] = acc;
                }
            }
            out
        });
        let mut y = vec![0u64; t * n];
        for (cb, blk) in blocks.into_iter().enumerate() {
            let (n0, n1) = (cb * NB, ((cb + 1) * NB).min(n));
            for r in 0..t {
                y[r * n + n0..r * n + n1].copy_from_slice(&blk[r * (n1 - n0)..(r + 1) * (n1 - n0)]);
            }
        }
        y
    }

    /// `layer::dense` over the plane `F`: integer weights `w` (`rows x cols`), exact `i128` accumulation.
    pub fn dense<F: Plane>(x: &[u64], t: usize, w: &[i64], rows: usize, cols: usize) -> Vec<u64> {
        let mut y = vec![0u64; t * rows];
        for r in 0..t {
            for o in 0..rows {
                let mut acc: i128 = 0;
                for c in 0..cols {
                    acc += w[o * cols + c] as i128 * x[r * cols + c] as i128;
                }
                y[r * rows + o] = F::from_i128(acc);
            }
        }
        y
    }

    /// `layer::scale_cols` over the plane `F`: `x_i w_(i mod |w|)` for integer `w`.
    pub fn scale_cols<F: Plane>(x: &[u64], w: &[i128]) -> Vec<u64> {
        let wf: Vec<u64> = w.iter().map(|&v| F::from_i128(v)).collect();
        let n = wf.len();
        x.iter().enumerate().map(|(i, &v)| F::mul(v, wf[i % n])).collect()
    }

    /// `layer::row_sums` over the plane `F`.
    pub fn row_sums<F: Plane>(x: &[u64], group: usize) -> Vec<u64> {
        x.chunks_exact(group).map(|c| c.iter().fold(0, |s, &v| F::add(s, v))).collect()
    }

    /// Single-unpack 2-stream ternary GEMM over `Fp61`: unpacks each row of `codes` ONCE across `(x.v, x.m)` and
    /// accumulates using three 21-bit `i32` limbs per 61-bit element (`|sum_{c<128} code * limb| <= 2^28 < i32::MAX`).
    pub fn gemm_fp61_aw(codes: &Codes, q: &[i128], n: usize, k: usize, x: &Aw<Fp61>, t: usize) -> Aw<Fp61> {
        let g = k / GROUP;
        assert_eq!(x.len(), t * k);
        assert_eq!(codes.len(k), n * k);
        let qp: Vec<u64> = q.iter().map(|&v| Fp61::from_i128(v)).collect();
        let mut limbs = vec![0i32; t * 6 * k];
        const M21: u64 = (1u64 << 21) - 1;
        for r in 0..t {
            let base = r * 6 * k;
            for c in 0..k {
                for (s, &v) in [x.v[r * k + c], x.m[r * k + c]].iter().enumerate() {
                    let sb = base + s * 3 * k;
                    limbs[sb + c] = (v & M21) as i32;
                    limbs[sb + k + c] = ((v >> 21) & M21) as i32;
                    limbs[sb + 2 * k + c] = (v >> 42) as i32;
                }
            }
        }
        const NB: usize = 32;
        let blocks = par_map(n.div_ceil(NB), |cb| {
            let (n0, n1) = (cb * NB, ((cb + 1) * NB).min(n));
            let nb = n1 - n0;
            let mut out_v = vec![0u64; t * nb];
            let mut out_m = vec![0u64; t * nb];
            let mut row_i8 = vec![0i8; k];
            let mut row = vec![0i32; k];
            for j in n0..n1 {
                codes.row(j, k, &mut row_i8);
                for c in 0..k {
                    row[c] = row_i8[c] as i32;
                }
                let qpr = &qp[j * g..(j + 1) * g];
                for r in 0..t {
                    let base = r * 6 * k;
                    let (mut av, mut am) = (0u64, 0u64);
                    for gi in 0..g {
                        let go = gi * GROUP;
                        let cs = &row[go..go + GROUP];
                        let mut p = [0i128; 2];
                        for s in 0..2 {
                            let sb = base + s * 3 * k + go;
                            let l0 = &limbs[sb..sb + GROUP];
                            let l1 = &limbs[sb + k..sb + k + GROUP];
                            let l2 = &limbs[sb + 2 * k..sb + 2 * k + GROUP];
                            let (mut s0, mut s1, mut s2) = (0i32, 0i32, 0i32);
                            for c in 0..GROUP {
                                let w = cs[c];
                                s0 += w * l0[c];
                                s1 += w * l1[c];
                                s2 += w * l2[c];
                            }
                            p[s] = (s0 as i128) + ((s1 as i128) << 21) + ((s2 as i128) << 42);
                        }
                        let gp = qpr[gi];
                        av = Fp61::add(av, Fp61::mul(Fp61::from_i128(p[0]), gp));
                        am = Fp61::add(am, Fp61::mul(Fp61::from_i128(p[1]), gp));
                    }
                    let idx = r * nb + (j - n0);
                    out_v[idx] = av;
                    out_m[idx] = am;
                }
            }
            (out_v, out_m)
        });
        let mut yv = vec![0u64; t * n];
        let mut ym = vec![0u64; t * n];
        for (cb, (bv, bm)) in blocks.into_iter().enumerate() {
            let (n0, n1) = (cb * NB, ((cb + 1) * NB).min(n));
            let nb = n1 - n0;
            for r in 0..t {
                yv[r * n + n0..r * n + n1].copy_from_slice(&bv[r * nb..(r + 1) * nb]);
                ym[r * n + n0..r * n + n1].copy_from_slice(&bm[r * nb..(r + 1) * nb]);
            }
        }
        Aw { v: yv, m: ym }
    }

    /// Unpack row `j` (`k` codes, `k % 16 == 0`) from a borrowed slice of MLX-packed 2-bit ternary words (`c + 1`).
    #[inline]
    pub fn unpack_packed_row(words: &[u32], j: usize, k: usize, out: &mut [i8]) {
        for (i, &word) in words[j * k / 16..(j + 1) * k / 16].iter().enumerate() {
            for l in 0..16 {
                out[16 * i + l] = ((word >> (2 * l)) & 3) as i8 - 1;
            }
        }
    }

    /// Single-unpack 4-stream ternary GEMM over `Zm` from borrowed packed words (zero clone of weight storage).
    pub fn gemm_zm_packed(words: &[u32], q: &[i128], n: usize, k: usize, x: &Aw<Zm>, t: usize) -> Aw<Zm> {
        assert_eq!(16 * words.len(), n * k);
        gemm_zm_with(q, n, k, x, t, |j, row| unpack_packed_row(words, j, k, row))
    }

    /// Single-unpack 4-stream ternary GEMM over `Zm`: unpacks each 2-bit `Codes` row ONCE and accumulates
    /// `(v.p, v.q, m.p, m.q)` in one `par_map` pass using three 21-bit `i32` limbs per 61-bit element
    /// (`|sum_{c<128} code * limb| <= 2^28 < i32::MAX`, auto-vectorizing cleanly on AVX2 and ARM64 SIMD).
    pub fn gemm_zm_aw(codes: &Codes, q: &[i128], n: usize, k: usize, x: &Aw<Zm>, t: usize) -> Aw<Zm> {
        assert_eq!(codes.len(k), n * k);
        gemm_zm_with(q, n, k, x, t, |j, row| codes.row(j, k, row))
    }

    fn gemm_zm_with(q: &[i128], n: usize, k: usize, x: &Aw<Zm>, t: usize, row_fn: impl Fn(usize, &mut [i8]) + Sync) -> Aw<Zm> {
        let g = k / GROUP;
        assert_eq!(x.len(), t * k);
        let qp: Vec<u64> = q.iter().map(|&v| Fp61::from_i128(v)).collect();
        let qq: Vec<u64> = q.iter().map(|&v| Fm61::from_i128(v)).collect();
        let mut limbs = vec![0i32; t * 12 * k];
        const M21: u64 = (1u64 << 21) - 1;
        for r in 0..t {
            let base = r * 12 * k;
            for c in 0..k {
                let (vp, vq) = x.v[r * k + c];
                let (mp, mq) = x.m[r * k + c];
                for (s, &v) in [vp, vq, mp, mq].iter().enumerate() {
                    let sb = base + s * 3 * k;
                    limbs[sb + c] = (v & M21) as i32;
                    limbs[sb + k + c] = ((v >> 21) & M21) as i32;
                    limbs[sb + 2 * k + c] = (v >> 42) as i32;
                }
            }
        }
        const NB: usize = 32;
        let blocks = par_map(n.div_ceil(NB), |cb| {
            let (n0, n1) = (cb * NB, ((cb + 1) * NB).min(n));
            let nb = n1 - n0;
            let mut out_v = vec![(0u64, 0u64); t * nb];
            let mut out_m = vec![(0u64, 0u64); t * nb];
            let mut row_i8 = vec![0i8; k];
            let mut row = vec![0i32; k];
            for j in n0..n1 {
                row_fn(j, &mut row_i8);
                for c in 0..k {
                    row[c] = row_i8[c] as i32;
                }
                let qpr = &qp[j * g..(j + 1) * g];
                let qqr = &qq[j * g..(j + 1) * g];
                for r in 0..t {
                    let base = r * 12 * k;
                    let (mut avp, mut avq, mut amp, mut amq) = (0u64, 0u64, 0u64, 0u64);
                    for gi in 0..g {
                        let go = gi * GROUP;
                        let cs = &row[go..go + GROUP];
                        let mut p = [0i128; 4];
                        for s in 0..4 {
                            let sb = base + s * 3 * k + go;
                            let l0 = &limbs[sb..sb + GROUP];
                            let l1 = &limbs[sb + k..sb + k + GROUP];
                            let l2 = &limbs[sb + 2 * k..sb + 2 * k + GROUP];
                            let (mut s0, mut s1, mut s2) = (0i32, 0i32, 0i32);
                            for c in 0..GROUP {
                                let w = cs[c];
                                s0 += w * l0[c];
                                s1 += w * l1[c];
                                s2 += w * l2[c];
                            }
                            p[s] = (s0 as i128) + ((s1 as i128) << 21) + ((s2 as i128) << 42);
                        }
                        let (gp, gq) = (qpr[gi], qqr[gi]);
                        avp = Fp61::add(avp, Fp61::mul(Fp61::from_i128(p[0]), gp));
                        avq = Fm61::add(avq, Fm61::mul(Fm61::from_i128(p[1]), gq));
                        amp = Fp61::add(amp, Fp61::mul(Fp61::from_i128(p[2]), gp));
                        amq = Fm61::add(amq, Fm61::mul(Fm61::from_i128(p[3]), gq));
                    }
                    let idx = r * nb + (j - n0);
                    out_v[idx] = (avp, avq);
                    out_m[idx] = (amp, amq);
                }
            }
            (out_v, out_m)
        });
        let mut yv = vec![(0u64, 0u64); t * n];
        let mut ym = vec![(0u64, 0u64); t * n];
        for (cb, (bv, bm)) in blocks.into_iter().enumerate() {
            let (n0, n1) = (cb * NB, ((cb + 1) * NB).min(n));
            let nb = n1 - n0;
            for r in 0..t {
                yv[r * n + n0..r * n + n1].copy_from_slice(&bv[r * nb..(r + 1) * nb]);
                ym[r * n + n0..r * n + n1].copy_from_slice(&bm[r * nb..(r + 1) * nb]);
            }
        }
        Aw { v: yv, m: ym }
    }

    /// Multithreaded cache-blocked matrix multiplication over prime plane `F`: `X (m x k) * Y` (`k x n`, or `n x k`
    /// when `ytrans` is set). Uses `k`-partitioning on small-output GEMVs (such as `T = 1` LoRA), 4-row unrolled IKJ
    /// tiles for row-major `Y`, and 4x4 register-blocked tiles for transposed `Y`.
    pub fn matmul_plane<F: Plane>(x: &[u64], y: &[u64], m: usize, k: usize, n: usize, ytrans: bool) -> Vec<u64> {
        assert_eq!(x.len(), m * k);
        assert_eq!(y.len(), if ytrans { n * k } else { k * n });
        if m == 0 || n == 0 || k == 0 {
            return vec![0u64; m * n];
        }
        let nth = dark_pouw::par::num_threads().max(1);
        if m * n <= 256 && k >= 512 && nth > 1 {
            let chunks = nth.min(k / 256).max(1);
            let step = k.div_ceil(chunks);
            let parts = par_map(chunks, |ci| {
                let (k0, k1) = (ci * step, ((ci + 1) * step).min(k));
                let mut out = vec![0u64; m * n];
                if k0 >= k1 {
                    return out;
                }
                if !ytrans {
                    let mut acc = vec![0u128; n];
                    for i in 0..m {
                        let or = &mut out[i * n..(i + 1) * n];
                        let mut t0 = k0;
                        while t0 < k1 {
                            let t1 = (t0 + 32).min(k1);
                            acc.fill(0);
                            for t in t0..t1 {
                                let xv = x[i * k + t] as u128;
                                let yr = &y[t * n..(t + 1) * n];
                                for j in 0..n {
                                    acc[j] += xv * yr[j] as u128;
                                }
                            }
                            for j in 0..n {
                                or[j] = F::add(or[j], F::fold(acc[j]));
                            }
                            t0 = t1;
                        }
                    }
                } else {
                    for i in 0..m {
                        let xr = &x[i * k..(i + 1) * k];
                        for j in 0..n {
                            let yr = &y[j * k..(j + 1) * k];
                            let mut res = 0u64;
                            let mut t0 = k0;
                            while t0 < k1 {
                                let t1 = (t0 + 32).min(k1);
                                let mut acc = 0u128;
                                for t in t0..t1 {
                                    acc += xr[t] as u128 * yr[t] as u128;
                                }
                                res = F::add(res, F::fold(acc));
                                t0 = t1;
                            }
                            out[i * n + j] = res;
                        }
                    }
                }
                out
            });
            let mut out = vec![0u64; m * n];
            for p in parts {
                for (a, b) in out.iter_mut().zip(p) {
                    *a = F::add(*a, b);
                }
            }
            return out;
        }
        let mb = if m >= 64 { 16 } else if m >= 16 { 8 } else { m };
        let nb = if n >= 64 { 32 } else if n >= 16 { 16 } else { n };
        let mt = m.div_ceil(mb);
        let nt = n.div_ceil(nb);
        let tiles = mt * nt;
        let eval_tile = |tid: usize| -> Vec<u64> {
            let (mi, ni) = (tid / nt, tid % nt);
            let (i0, i1) = (mi * mb, ((mi + 1) * mb).min(m));
            let (j0, j1) = (ni * nb, ((ni + 1) * nb).min(n));
            let (lm, ln) = (i1 - i0, j1 - j0);
            let mut out = vec![0u64; lm * ln];
            if !ytrans {
                let mut ii = 0;
                while ii + 4 <= lm {
                    let (mut a0, mut a1, mut a2, mut a3) = ([0u128; 32], [0u128; 32], [0u128; 32], [0u128; 32]);
                    let (r0, r1, r2, r3) = ((i0 + ii) * k, (i0 + ii + 1) * k, (i0 + ii + 2) * k, (i0 + ii + 3) * k);
                    let mut t0 = 0;
                    while t0 < k {
                        let t1 = (t0 + 32).min(k);
                        for jj in 0..ln {
                            a0[jj] = 0;
                            a1[jj] = 0;
                            a2[jj] = 0;
                            a3[jj] = 0;
                        }
                        for t in t0..t1 {
                            let (x0, x1, x2, x3) = (x[r0 + t] as u128, x[r1 + t] as u128, x[r2 + t] as u128, x[r3 + t] as u128);
                            let yr = &y[t * n + j0..t * n + j1];
                            for jj in 0..ln {
                                let yv = yr[jj] as u128;
                                a0[jj] += x0 * yv;
                                a1[jj] += x1 * yv;
                                a2[jj] += x2 * yv;
                                a3[jj] += x3 * yv;
                            }
                        }
                        for jj in 0..ln {
                            out[ii * ln + jj] = F::add(out[ii * ln + jj], F::fold(a0[jj]));
                            out[(ii + 1) * ln + jj] = F::add(out[(ii + 1) * ln + jj], F::fold(a1[jj]));
                            out[(ii + 2) * ln + jj] = F::add(out[(ii + 2) * ln + jj], F::fold(a2[jj]));
                            out[(ii + 3) * ln + jj] = F::add(out[(ii + 3) * ln + jj], F::fold(a3[jj]));
                        }
                        t0 = t1;
                    }
                    ii += 4;
                }
                while ii < lm {
                    let mut a0 = [0u128; 32];
                    let r0 = (i0 + ii) * k;
                    let mut t0 = 0;
                    while t0 < k {
                        let t1 = (t0 + 32).min(k);
                        for jj in 0..ln {
                            a0[jj] = 0;
                        }
                        for t in t0..t1 {
                            let x0 = x[r0 + t] as u128;
                            let yr = &y[t * n + j0..t * n + j1];
                            for jj in 0..ln {
                                a0[jj] += x0 * yr[jj] as u128;
                            }
                        }
                        for jj in 0..ln {
                            out[ii * ln + jj] = F::add(out[ii * ln + jj], F::fold(a0[jj]));
                        }
                        t0 = t1;
                    }
                    ii += 1;
                }
            } else {
                let mut ii = 0;
                while ii < lm {
                    let im = (lm - ii).min(4);
                    let mut jj = 0;
                    while jj < ln {
                        let jn = (ln - jj).min(4);
                        let mut res = [[0u64; 4]; 4];
                        let mut t0 = 0;
                        while t0 < k {
                            let t1 = (t0 + 32).min(k);
                            let mut acc = [[0u128; 4]; 4];
                            for t in t0..t1 {
                                let mut xv = [0u128; 4];
                                let mut yv = [0u128; 4];
                                for a in 0..im {
                                    xv[a] = x[(i0 + ii + a) * k + t] as u128;
                                }
                                for b in 0..jn {
                                    yv[b] = y[(j0 + jj + b) * k + t] as u128;
                                }
                                for a in 0..im {
                                    for b in 0..jn {
                                        acc[a][b] += xv[a] * yv[b];
                                    }
                                }
                            }
                            for a in 0..im {
                                for b in 0..jn {
                                    res[a][b] = F::add(res[a][b], F::fold(acc[a][b]));
                                }
                            }
                            t0 = t1;
                        }
                        for a in 0..im {
                            for b in 0..jn {
                                out[(ii + a) * ln + (jj + b)] = res[a][b];
                            }
                        }
                        jj += jn;
                    }
                    ii += im;
                }
            }
            out
        };
        let blocks: Vec<Vec<u64>> = if tiles > 1 && m * k * n >= 16_384 && nth > 1 {
            par_map(tiles, eval_tile)
        } else {
            (0..tiles).map(eval_tile).collect()
        };
        let mut out = vec![0u64; m * n];
        for (tid, blk) in blocks.into_iter().enumerate() {
            let (mi, ni) = (tid / nt, tid % nt);
            let (i0, i1) = (mi * mb, ((mi + 1) * mb).min(m));
            let (j0, j1) = (ni * nb, ((ni + 1) * nb).min(n));
            let ln = j1 - j0;
            for ii in 0..(i1 - i0) {
                out[(i0 + ii) * n + j0..(i0 + ii) * n + j1].copy_from_slice(&blk[ii * ln..(ii + 1) * ln]);
            }
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ternary_gemm_single_unpack_matches_four_plane_gemms() {
        let mut st = Stream::new(&[0x42; 32], "ring/tgemm-test", 0);
        let (n, k, t) = (37usize, 256usize, 3usize);
        let g = k / dark_pouw::bonsai_ternary_pouw::GROUP;
        let raw_codes: Vec<i8> = (0..n * k).map(|_| (st.below(3) as i8) - 1).collect();
        let q: Vec<i128> = (0..n * g).map(|_| st.below(1 << 20) as i128 - (1 << 19)).collect();
        let x = Aw::<Zm> { v: Zm::rands(&mut st, t * k), m: Zm::rands(&mut st, t * k) };
        for codes in [linear::Codes::I8(raw_codes.clone()), linear::Codes::pack(&raw_codes)] {
            let fast = Zm::ternary_gemm(&codes, &q, n, k, &x, t);
            let slow = x.lin(|v| linear::gemm::<Fp61>(&codes, &q, n, k, v, t), |v| linear::gemm::<Fm61>(&codes, &q, n, k, v, t));
            assert_eq!(fast.v, slow.v);
            assert_eq!(fast.m, slow.m);
        }
        let xf = Aw::<Fp61> { v: Fp61::rands(&mut st, t * k), m: Fp61::rands(&mut st, t * k) };
        let packed = linear::Codes::pack(&raw_codes);
        let fast_f = Fp61::ternary_gemm(&packed, &q, n, k, &xf, t);
        let slow_f = xf.lin(|v| linear::gemm::<Fp61>(&packed, &q, n, k, v, t), |_| unreachable!());
        assert_eq!(fast_f.v, slow_f.v);
        assert_eq!(fast_f.m, slow_f.m);
    }

    #[test]
    fn matmul_fast_matches_naive_on_fp61_and_zm() {
        let mut st = Stream::new(&[0x99; 32], "ring/matmul-test", 0);
        let naive = |x: &[(u64, u64)], y: &[(u64, u64)], m: usize, k: usize, n: usize, ytrans: bool| -> Vec<(u64, u64)> {
            let mut out = vec![Zm::zero(); m * n];
            for i in 0..m {
                for j in 0..n {
                    let mut res = Zm::zero();
                    let mut acc = (0u128, 0u128);
                    for t in 0..k {
                        let yv = if ytrans { y[j * k + t] } else { y[t * n + j] };
                        acc = Zm::acc(acc, x[i * k + t], yv);
                        if t % 32 == 31 {
                            res = Zm::add(res, Zm::fold(acc));
                            acc = (0, 0);
                        }
                    }
                    out[i * n + j] = Zm::add(res, Zm::fold(acc));
                }
            }
            out
        };
        for &(m, k, n, ytrans) in &[(1, 1024, 32, false), (1, 1024, 32, true), (7, 130, 41, false), (7, 130, 41, true), (35, 97, 69, false), (35, 97, 69, true)] {
            let x = Zm::rands(&mut st, m * k);
            let y = Zm::rands(&mut st, if ytrans { n * k } else { k * n });
            let got = Zm::matmul_fast(&x, &y, m, k, n, ytrans);
            let exp = naive(&x, &y, m, k, n, ytrans);
            assert_eq!(got, exp, "shape ({m}, {k}, {n}, ytrans={ytrans})");
        }
    }
}
