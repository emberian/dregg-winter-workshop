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
pub trait Plane: Arith<E = u64> {}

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
}
