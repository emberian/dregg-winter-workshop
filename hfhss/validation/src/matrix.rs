// Every timed crossing returns the dense W x vector, including all d coordinates.
use crate::custody::{C127_DEG, C127_OMEGA_P61, C127_W0_P61};
use crate::*;
use std::sync::Arc;
const SCALE: u64 = 1 << 27;
const PT: u64 = 65537;

fn modpow(mut a: u64, mut e: u64, p: u64) -> u64 {
    let mut r = 1;
    while e != 0 {
        if e & 1 != 0 {
            r = r * a % p;
        }
        a = a * a % p;
        e >>= 1;
    }
    r
}

struct Ntt {
    n: usize,
    twist: Vec<u64>,
    untwist: Vec<u64>,
    roots: Vec<u64>,
    back: Vec<u64>,
    rev: Vec<usize>,
    p: u64,
}
impl Ntt {
    fn new(n: usize, p: u64) -> Self {
        assert!(n.is_power_of_two() && (p - 1).is_multiple_of(2 * n as u64));
        let power = |x, e| if p == P { pow(x, e) } else { modpow(x, e, p) };
        let g = (2..).find(|&g| power(g, (p - 1) / 2) != 1).unwrap();
        let psi = power(g, (p - 1) / (2 * n as u64));
        let table = |a: u64, init: u64| {
            let mut x = init;
            (0..n)
                .map(|_| {
                    let last = x;
                    x = (x as u128 * a as u128 % p as u128) as u64;
                    last
                })
                .collect()
        };
        let inv = power(psi, p - 2);
        Self {
            n,
            p,
            twist: table(psi, 1),
            untwist: table(inv, power(n as u64, p - 2)),
            roots: table(power(psi, 2), 1),
            back: table(power(inv, 2), 1),
            rev: (0..n)
                .map(|i| i.reverse_bits() >> (usize::BITS - n.trailing_zeros()))
                .collect(),
        }
    }
    fn transform(&self, a: &mut [u64], inverse: bool) {
        let n = self.n;
        assert_eq!(a.len(), n);
        if !inverse {
            for (x, t) in a.iter_mut().zip(&self.twist) {
                *x = self.product(*x, *t);
            }
        }
        for (i, &j) in self.rev.iter().enumerate() {
            if i < j {
                a.swap(i, j);
            }
        }
        let roots = if inverse { &self.back } else { &self.roots };
        let mut width = 2;
        while width <= n {
            for chunk in a.chunks_exact_mut(width) {
                let (lo, hi) = chunk.split_at_mut(width / 2);
                for j in 0..lo.len() {
                    let u = lo[j];
                    let v = self.product(hi[j], roots[j * (n / width)]);
                    let sum = u + v;
                    lo[j] = if sum >= self.p { sum - self.p } else { sum };
                    hi[j] = if u >= v { u - v } else { u + self.p - v };
                }
            }
            width *= 2;
        }
        if inverse {
            for (x, t) in a.iter_mut().zip(&self.untwist) {
                *x = self.product(*x, *t);
            }
        }
    }
    #[inline]
    fn product(&self, a: u64, b: u64) -> u64 {
        if self.p == P {
            mul(a, b)
        } else {
            a * b % PT
        }
    }
}

fn clear(d: usize, h: usize) -> (Vec<u64>, Vec<u64>, Vec<u64>) {
    let mut st = 41 + h as u64;
    let mut values = |n| {
        (0..n)
            .map(|_| {
                st = st.wrapping_mul(6364136223846793005).wrapping_add(1);
                st >> 61
            })
            .collect::<Vec<_>>()
    };
    let w = values(d * d);
    let x = values(d);
    let y = w
        .chunks_exact(d)
        .map(|row| row.iter().zip(&x).map(|(a, b)| a * b).sum())
        .collect();
    (w, x, y)
}

fn noise(r: &mut Entropy) -> u64 {
    sub(r.word() & 1, r.word() & 1)
}
fn small_secret(r: &mut Entropy) -> u64 {
    loop {
        match r.word() & 3 {
            0 => return 0,
            1 => return 1,
            2 => return P - 1,
            _ => {}
        }
    }
}
fn shares(r: &mut Entropy, a: &[u64]) -> [Vec<u64>; 3] {
    let mut s = std::array::from_fn(|_| Vec::with_capacity(a.len()));
    for &v in a {
        for (out, x) in s.iter_mut().zip(r.shares(v)) {
            out.push(x);
        }
    }
    s
}

fn period_to_slots_p61(per: &[u64; C127_DEG]) -> [u64; C127_DEG] {
    let mut slots = [0u64; C127_DEG];
    for (l, slot) in slots.iter_mut().enumerate() {
        let mut acc = 0u128;
        for (w, &pw) in per.iter().enumerate() {
            acc += (C127_OMEGA_P61[(l + w) % C127_DEG] as u128) * (pw as u128);
        }
        *slot = reduce_p61_u128(acc);
    }
    slots
}

/// Odd-conductor `C_{127}^{(7)}` (`deg_W = 18`, `n_Y = max(d, 256)`, `gcd(2*n_Y, 127) = 1`,
/// `N_sec = 18 * n_Y >= 4,608`) dual-share `TM-HSS` head with strict per-custodian contraction.
struct TraceHead {
    left: [Vec<u64>; 3],
    right: [Vec<u64>; 3],
    b_l0: Vec<u64>,
    a_weighted: Vec<u64>,
    d: usize,
    nsec: usize,
}
impl TraceHead {
    fn new(d: usize, w: &[u64], x: &[u64], r: &mut Entropy) -> Self {
        let ny = d.max(256).next_power_of_two();
        let nsec = C127_DEG * ny;
        let q_ntt = Ntt::new(ny, P);

        // Sample ternary secret in O_M[Y]/(Y^{ny} + 1), map to 18 W-slots, and compute s_conj
        let mut s_slots = vec![vec![0u64; ny]; C127_DEG];
        let mut s_conj_ntt = vec![vec![0u64; ny]; C127_DEG];
        for y in 0..ny {
            let per: [u64; C127_DEG] = std::array::from_fn(|_| small_secret(r));
            let sl = period_to_slots_p61(&per);
            for (slot_row, &sl_l) in s_slots.iter_mut().zip(&sl) {
                slot_row[y] = sl_l;
            }
        }
        for l in 0..C127_DEG {
            s_conj_ntt[l][0] = s_slots[l][0];
            for y in 1..ny {
                s_conj_ntt[l][y] = sub(0, s_slots[l][ny - y]);
            }
            q_ntt.transform(&mut s_slots[l], false);
            q_ntt.transform(&mut s_conj_ntt[l], false);
        }

        // Compute right = s(Y, eta) * W_row for each of the d rows across all 18 W-slots
        let mut sw = Vec::with_capacity(d * nsec);
        let mut row_ntt = vec![0u64; ny];
        let mut prod = vec![0u64; ny];
        for row in w.chunks_exact(d) {
            row_ntt.fill(0);
            row_ntt[..d].copy_from_slice(row);
            q_ntt.transform(&mut row_ntt, false);
            for s_slot_l in &s_slots {
                for y in 0..ny {
                    prod[y] = mul(row_ntt[y], s_slot_l[y]);
                }
                q_ntt.transform(&mut prod, true);
                sw.extend_from_slice(&prod);
            }
        }

        // Encrypt query x in O_M[Y]/(Y^{ny} + 1) and project via L_0 weights
        let mut a_slots = vec![vec![0u64; ny]; C127_DEG];
        let mut e_slots = vec![vec![0u64; ny]; C127_DEG];
        for y in 0..ny {
            let a_per: [u64; C127_DEG] = std::array::from_fn(|_| r.field());
            let e_per: [u64; C127_DEG] = std::array::from_fn(|_| noise(r));
            let asl = period_to_slots_p61(&a_per);
            let esl = period_to_slots_p61(&e_per);
            for l in 0..C127_DEG {
                a_slots[l][y] = asl[l];
                e_slots[l][y] = esl[l];
            }
        }

        let mut b_slots = vec![vec![0u64; d]; C127_DEG];
        for l in 0..C127_DEG {
            let mut a_ntt = a_slots[l].clone();
            q_ntt.transform(&mut a_ntt, false);
            for y in 0..ny {
                a_ntt[y] = mul(a_ntt[y], s_conj_ntt[l][y]);
            }
            q_ntt.transform(&mut a_ntt, true);
            for j in 0..d {
                b_slots[l][j] = sub(add(SCALE * x[j], e_slots[l][j]), a_ntt[j]);
            }
        }

        let mut b_l0 = vec![0u64; d];
        for (j, dst) in b_l0.iter_mut().enumerate() {
            let mut acc = 0u128;
            for (l, b_sl) in b_slots.iter().enumerate() {
                acc += (C127_W0_P61[l] as u128) * (b_sl[j] as u128);
            }
            *dst = reduce_p61_u128(acc);
        }

        let mut a_weighted = Vec::with_capacity(nsec);
        for (l, a_sl) in a_slots.iter().enumerate() {
            let w0 = C127_W0_P61[l];
            for &ay in a_sl {
                a_weighted.push(mul(w0, ay));
            }
        }

        Self {
            left: shares(r, w),
            right: shares(r, &sw),
            b_l0,
            a_weighted,
            d,
            nsec,
        }
    }

    fn contract_custodian(&self, c: usize, out: &mut [u64]) {
        for (dst, (u, su)) in out.iter_mut().zip(
            self.left[c]
                .chunks_exact(self.d)
                .zip(self.right[c].chunks_exact(self.nsec)),
        ) {
            *dst = add(dot_p61(u, &self.b_l0), dot_p61(su, &self.a_weighted));
        }
    }

    fn run(&self) -> Vec<u64> {
        let mut c0 = vec![0u64; self.d];
        let mut c1 = vec![0u64; self.d];
        let mut c2 = vec![0u64; self.d];
        self.contract_custodian(0, &mut c0);
        self.contract_custodian(1, &mut c1);
        self.contract_custodian(2, &mut c2);
        let y: Vec<u64> = (0..self.d)
            .map(|i| add(add(c0[i], c1[i]), c2[i]))
            .collect();
        round(y)
    }
}

fn round(mut y: Vec<u64>) -> Vec<u64> {
    for v in &mut y {
        *v = add(*v, SCALE / 2) / SCALE;
    }
    y
}

struct M1 {
    ntt: Arc<Ntt>,
    left: [Vec<u64>; 3],
    right: [Vec<u64>; 3],
    a: Vec<u64>,
    b: Vec<u64>,
    d: usize,
}
impl M1 {
    fn new(ntt: Arc<Ntt>, d: usize, w: &[u64], x: &[u64], r: &mut Entropy) -> Self {
        let n = ntt.n;
        let mut enc = vec![0; n];
        for i in 0..d {
            for j in 0..d {
                enc[(i + 1) * d - j] = w[i * d + j];
            }
        }
        ntt.transform(&mut enc, false);
        let mut s = (0..n).map(|_| small_secret(r)).collect::<Vec<_>>();
        ntt.transform(&mut s, false);
        let mut a = (0..n).map(|_| r.field()).collect::<Vec<_>>();
        let mut b = (0..n)
            .map(|j| add(x.get(j).copied().unwrap_or(0) * SCALE, noise(r)))
            .collect::<Vec<_>>();
        ntt.transform(&mut a, false);
        ntt.transform(&mut b, false);
        for i in 0..n {
            b[i] = sub(b[i], mul(s[i], a[i]));
            s[i] = mul(s[i], enc[i]);
        }
        ntt.transform(&mut a, true);
        ntt.transform(&mut b, true);
        Self {
            ntt,
            left: shares(r, &enc),
            right: shares(r, &s),
            a,
            b,
            d,
        }
    }
    fn run(&self) -> Vec<u64> {
        let (mut a, mut b) = (self.a.clone(), self.b.clone());
        self.ntt.transform(&mut a, false);
        self.ntt.transform(&mut b, false);
        let mut y = vec![0; self.d];
        for c in 0..3 {
            let mut prod = (0..a.len())
                .map(|j| add(mul(self.left[c][j], b[j]), mul(self.right[c][j], a[j])))
                .collect::<Vec<_>>();
            self.ntt.transform(&mut prod, true);
            for (i, yi) in y.iter_mut().enumerate() {
                *yi = add(*yi, prod[(i + 1) * self.d]);
            }
        }
        round(y)
    }
}

const MODS: [u64; 8] = [256, 255, 253, 251, 247, 241, 239, 233];
const Q28: u64 = 268435399;
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn dot8_avx(a: &[u8], b: &[u8]) -> u32 {
    use std::arch::x86_64::*;
    let mut acc = _mm256_setzero_si256();
    for (a, b) in a.as_chunks::<16>().0.iter().zip(b.as_chunks::<16>().0) {
        let a = _mm256_cvtepu8_epi16(_mm_loadu_si128(a.as_ptr().cast()));
        let b = _mm256_cvtepu8_epi16(_mm_loadu_si128(b.as_ptr().cast()));
        acc = _mm256_add_epi32(acc, _mm256_madd_epi16(a, b));
    }
    let mut sums = [0u32; 8];
    _mm256_storeu_si256(sums.as_mut_ptr().cast(), acc);
    sums.iter().sum()
}
fn dot8(a: &[u8], b: &[u8]) -> u32 {
    #[cfg(target_arch = "x86_64")]
    if a.len().is_multiple_of(16) && std::is_x86_feature_detected!("avx2") {
        return unsafe { dot8_avx(a, b) };
    }
    a.iter().zip(b).map(|(&x, &y)| x as u32 * y as u32).sum()
}

struct Ozaki {
    a: [Vec<u8>; 8],
    bt: [Vec<u8>; 8],
    inverse: [u64; 8],
    d: usize,
}
impl Ozaki {
    fn new(d: usize, a: &[u64], bt: &[u64]) -> Self {
        let pack =
            |x: &[u64]| std::array::from_fn(|j| x.iter().map(|&v| (v % MODS[j]) as u8).collect());
        let inverse = std::array::from_fn(|j| {
            let m = MODS[j];
            let prefix = MODS[..j].iter().product::<u64>() % m;
            (1..m).find(|i| i * prefix % m == 1).unwrap()
        });
        Self {
            a: pack(a),
            bt: pack(bt),
            inverse,
            d,
        }
    }
    fn run(&self) -> Vec<u64> {
        let d = self.d;
        let cols = self.bt[0].len() / d;
        let mut out = vec![0; d * cols];
        for i in 0..d {
            for j in 0..cols {
                for off in (0..d).step_by(128) {
                    let len = 128.min(d - off);
                    let mut x = 0u64;
                    let mut prefix = 1u64;
                    for (m, &q) in MODS.iter().enumerate() {
                        let ai = i * d + off;
                        let bj = j * d + off;
                        let res =
                            dot8(&self.a[m][ai..ai + len], &self.bt[m][bj..bj + len]) as u64 % q;
                        let digit = ((res + q - x % q) * self.inverse[m]) % q;
                        x += prefix * digit;
                        prefix *= q;
                    }
                    out[i * cols + j] = (out[i * cols + j] + x % Q28) % Q28;
                }
            }
        }
        out
    }
}

type Cipher = [Vec<u64>; 2];
struct Rotation {
    perm: Vec<usize>,
    key: Vec<Cipher>,
}
struct Bsgs {
    ntt: Arc<Ntt>,
    plain: Arc<Ntt>,
    slots: Vec<usize>,
    secret: Vec<u64>,
    input: Cipher,
    baby: Vec<Rotation>,
    giant: Vec<Rotation>,
    diags: Vec<Vec<u64>>,
    d: usize,
}
impl Bsgs {
    fn new(
        ntt: Arc<Ntt>,
        plain: Arc<Ntt>,
        d: usize,
        w: &[u64],
        x: &[u64],
        r: &mut Entropy,
    ) -> Self {
        let n = ntt.n;
        let m = 2 * n;
        let mut g = 1;
        let mut slots = vec![0; n];
        for j in 0..n / 2 {
            slots[j] = (g - 1) / 2;
            slots[n / 2 + j] = (m - g - 1) / 2;
            g = g * 5 % m;
        }
        let encode_slots = |f: &dyn Fn(usize) -> u64| {
            let mut poly = vec![0; n];
            for (j, &idx) in slots.iter().enumerate() {
                poly[idx] = f(j % d);
            }
            plain.transform(&mut poly, true);
            for v in &mut poly {
                if *v > PT / 2 {
                    *v = P - (PT - *v);
                }
            }
            ntt.transform(&mut poly, false);
            poly
        };
        let mut secret = (0..n).map(|_| small_secret(r)).collect::<Vec<_>>();
        ntt.transform(&mut secret, false);
        let mut encrypt = |msg: &[u64]| {
            let a = (0..n).map(|_| r.field()).collect::<Vec<_>>();
            let mut b = (0..n).map(|_| mul(PT, noise(r))).collect::<Vec<_>>();
            ntt.transform(&mut b, false);
            for i in 0..n {
                b[i] = sub(add(b[i], msg[i]), mul(a[i], secret[i]));
            }
            [b, a]
        };
        let input = encrypt(&encode_slots(&|j| x[j]));
        let mut rot = |step: usize| {
            let gal = modpow(5, step as u64, m as u64) as usize;
            let perm = (0..n)
                .map(|i| (((2 * i + 1) * gal % m) - 1) / 2)
                .collect::<Vec<_>>();
            let mut msg = perm.iter().map(|&j| secret[j]).collect::<Vec<_>>();
            let key = (0..11)
                .map(|_| {
                    let ct = encrypt(&msg);
                    for v in &mut msg {
                        *v = mul(*v, 64);
                    }
                    ct
                })
                .collect();
            Rotation { perm, key }
        };
        let b = d.isqrt();
        let groups = d.div_ceil(b);
        let baby = (1..b).map(&mut rot).collect();
        let giant = (1..groups).map(|i| rot(i * b)).collect();
        let diags = (0..d)
            .map(|s| {
                encode_slots(&|j| {
                    let row = (j + d - (s / b) * b) % d;
                    w[row * d + (row + s) % d]
                })
            })
            .collect();
        Self {
            ntt,
            plain,
            slots,
            secret,
            input,
            baby,
            giant,
            diags,
            d,
        }
    }
    fn rotate(&self, ct: &Cipher, r: &Rotation) -> Cipher {
        let n = self.ntt.n;
        let mut coef = r.perm.iter().map(|&i| ct[1][i]).collect::<Vec<_>>();
        self.ntt.transform(&mut coef, true);
        let mut out = [
            r.perm.iter().map(|&i| ct[0][i]).collect::<Vec<_>>(),
            vec![0; n],
        ];
        let mut digit = vec![0; n];
        for key in &r.key {
            for (v, c) in digit.iter_mut().zip(&mut coef) {
                *v = *c & 63;
                *c >>= 6;
            }
            self.ntt.transform(&mut digit, false);
            for j in 0..2 {
                for i in 0..n {
                    out[j][i] = add(out[j][i], mul(digit[i], key[j][i]));
                }
            }
        }
        out
    }
    fn run(&self) -> Vec<u64> {
        let n = self.ntt.n;
        let mut babies = vec![self.input.clone()];
        babies.extend(self.baby.iter().map(|rot| self.rotate(&self.input, rot)));
        let mut result = [vec![0; n], vec![0; n]];
        for (g, ds) in self.diags.chunks(babies.len()).enumerate() {
            let mut subtotal = [vec![0; n], vec![0; n]];
            for (diag, ct) in ds.iter().zip(&babies) {
                for j in 0..2 {
                    for i in 0..n {
                        subtotal[j][i] = add(subtotal[j][i], mul(diag[i], ct[j][i]));
                    }
                }
            }
            if g != 0 {
                subtotal = self.rotate(&subtotal, &self.giant[g - 1]);
            }
            for j in 0..2 {
                for i in 0..n {
                    result[j][i] = add(result[j][i], subtotal[j][i]);
                }
            }
        }
        let mut msg = result[0].clone();
        for (i, m_i) in msg.iter_mut().enumerate() {
            *m_i = add(*m_i, mul(result[1][i], self.secret[i]));
        }
        self.ntt.transform(&mut msg, true);
        for v in &mut msg {
            *v = if *v <= P / 2 {
                *v % PT
            } else {
                (PT - (P - *v) % PT) % PT
            };
        }
        self.plain.transform(&mut msg, false);
        self.slots[..self.d].iter().map(|&i| msg[i]).collect()
    }
}

enum Head {
    Tm(TraceHead),
    M1(M1),
    Crt(Box<Ozaki>),
    Rlwe(Box<Bsgs>),
}

pub struct MatrixSet {
    heads: Vec<(Head, Vec<u64>)>,
}
impl MatrixSet {
    pub fn new(name: &str, d: usize, h: usize) -> Self {
        let mut r = Entropy::open().unwrap();
        let ntt = match name {
            "m1" => Some(Arc::new(Ntt::new((2 * d * d).max(4096), P))),
            "bsgs" => Some(Arc::new(Ntt::new(4096, P))),
            _ => None,
        };
        let plain = (name == "bsgs").then(|| Arc::new(Ntt::new(4096, PT)));
        let heads = (0..h)
            .map(|i| {
                let (w, x, mut y) = clear(d, i);
                let head = match name {
                    "tm" => Head::Tm(TraceHead::new(d, &w, &x, &mut r)),
                    "m1" => Head::M1(M1::new(ntt.clone().unwrap(), d, &w, &x, &mut r)),
                    "ozaki" => Head::Crt(Box::new(Ozaki::new(d, &w, &x))),
                    "gemm" => {
                        let bt = (0..d * d)
                            .map(|j| (w[j] * 30_000_011 + (j % d) as u64) % Q28)
                            .collect::<Vec<_>>();
                        let aa = w.iter().map(|&v| Q28 - 1 - v).collect::<Vec<_>>();
                        y = (0..d * d)
                            .map(|j| {
                                aa[(j / d) * d..(j / d + 1) * d]
                                    .iter()
                                    .zip(&bt[(j % d) * d..(j % d + 1) * d])
                                    .map(|(&a, &b)| a as u128 * b as u128)
                                    .sum::<u128>()
                                    .rem_euclid(Q28 as u128) as u64
                            })
                            .collect();
                        Head::Crt(Box::new(Ozaki::new(d, &aa, &bt)))
                    }
                    "bsgs" => Head::Rlwe(Box::new(Bsgs::new(
                        ntt.clone().unwrap(),
                        plain.clone().unwrap(),
                        d,
                        &w,
                        &x,
                        &mut r,
                    ))),
                    _ => panic!("unknown matrix workload"),
                };
                (head, y)
            })
            .collect();
        Self { heads }
    }
    pub fn run(&self, threads: usize) {
        std::thread::scope(|scope| {
            for heads in self.heads.chunks(self.heads.len().div_ceil(threads)) {
                scope.spawn(move || {
                    for (head, expected) in heads {
                        let actual = match head {
                            Head::Tm(t) => t.run(),
                            Head::M1(m) => m.run(),
                            Head::Crt(c) => c.run(),
                            Head::Rlwe(b) => b.run(),
                        };
                        assert_eq!(&actual, expected, "matrix readout");
                    }
                });
            }
        });
    }
}
