//! Transpose the direct Pool5 gates into a single wiring sumcheck.
//!
//! Each stencil is a rank-one tensor on (word,bit). The Keccak map is
//! reused across every active permutation round. The original descriptor
//! supplies the irregular shifts and aliases, never their evaluations.
//! For the first six rounds, contract the high axis before touching the
//! field multipliers. Only two dense vectors of 65536 elements are needed.
//! The byte lookup and scatter are data-dependent, for prover custody only.
use super::p3_native_trace::Plan;
use p3_binary_field::{Poly64 as K, Poly192 as F};

const Z: F = F::new([K::new(0); 3]);
const I: F = F::new([K::new(1), K::new(0), K::new(0)]);
const WORDS: usize = 1 << 16;
const MASK_AT: usize = 65024;
type Low = [F; 64];

pub(crate) fn eq(point: &[F]) -> Vec<F> {
    let mut v = Vec::with_capacity(1 << point.len());
    v.push(I);
    for &t in point {
        for j in 0..v.len() {
            let d = v[j] * t;
            v[j] += d;
            v.push(d);
        }
    }
    v
}

fn add(set: &mut [F], mut x: u64, scale: F) {
    while x != 0 {
        set[x.trailing_zeros() as usize] += scale;
        x &= x - 1;
    }
}

fn select(bits: &Low, mut x: u64) -> F {
    let mut v = Z;
    while x != 0 {
        v += bits[x.trailing_zeros() as usize];
        x &= x - 1;
    }
    v
}

fn dot(x: &[F], y: &[F]) -> F {
    debug_assert_eq!(x.len(), y.len());
    x.iter().zip(y).fold(Z, |s, (&u, &v)| s + u * v)
}

struct Stencil {
    lo: Low,
    hi: Vec<(usize, F)>,
}

pub(crate) struct Terms {
    constant: F,
    terms: Vec<Stencil>,
}
impl Terms {
    fn new() -> Self {
        Self {
            constant: Z,
            terms: vec![],
        }
    }
    fn push(&mut self, lo: Low) -> usize {
        let i = self.terms.len();
        self.terms.push(Stencil { lo, hi: vec![] });
        i
    }
    fn eval(&self, hi: &[F], lo: &[F]) -> F {
        self.terms.iter().fold(Z, |s, t| {
            s + dot(&t.lo, lo) * t.hi.iter().fold(Z, |a, &(i, v)| a + v * hi[i])
        })
    }
}

// Pullback of A = 1 + B[x+1], B' = B[x+2], C = B[x] + next + RC,
// where B = pi(rho(theta(state))). All lanes are in y-major order.
fn keccak(plan: &Plan, u: &[F], gamma: F) -> Terms {
    let bits: Low = eq(&u[..6]).try_into().unwrap();
    let lane = eq(&u[6..11]);
    let round = eq(&u[11..16]);
    let port = eq(&u[16..22]);
    let mut out = Terms::new();
    let gg = gamma * gamma;
    let mut state = [[Z; 64]; 25];
    let mut columns = [[Z; 64]; 5];
    for (k, &t) in plan.rho.iter().enumerate() {
        let (x, y) = (k % 5, k / 5);
        let (a, b) = (y, 5 * ((2 * x + 3 * y) % 5));
        let scale = lane[b + (a + 4) % 5] + gamma * lane[b + (a + 3) % 5] + gg * lane[b + a];
        for i in 0..64 {
            let w = scale * bits[(i + t as usize) % 64];
            state[k][i] += w;
            columns[(x + 4) % 5][i] += w;
            columns[(x + 1) % 5][(i + 63) % 64] += w;
        }
    }
    for k in 0..25 {
        for i in 0..64 {
            state[k][i] += columns[k % 5][i];
        }
        out.push(state[k]);
        out.push(bits.map(|x| x * gg * lane[k]));
    }
    let lane_sum = lane[..25].iter().fold(Z, |s, &x| s + x);
    for p in 0..48 {
        let start = if p < 42 { 0 } else { 12 };
        for t in start..24 {
            let first = 1024 * p + 32 * t;
            let w = port[p] * round[t];
            out.constant += w * (lane_sum + gg * lane[0] * select(&bits, plan.rc[t]));
            for j in 0..25 {
                out.terms[2 * j].hi.push((first + j, w));
                out.terms[2 * j + 1].hi.push((first + 32 + j, w));
            }
        }
    }
    out
}

fn shift(bits: &Low, tag: u8, n: u8) -> Low {
    let n = n as usize;
    core::array::from_fn(|i| match tag {
        0 => bits[i],
        1 => {
            if i + n < 64 {
                bits[i + n]
            } else {
                Z
            }
        }
        2 => {
            if i >= n {
                bits[i - n]
            } else {
                Z
            }
        }
        3 => {
            if i == 63 {
                I
            } else {
                Z
            }
        }
        5 => bits[(i + 64 - n) % 64],
        _ => unreachable!(),
    })
}

fn ordinary(plan: &Plan, public: &[u64], u: &[F], gamma: F) -> Terms {
    affine(u, gamma, |emit| {
        plan.forms(public, |word, j, b, items| {
            if word >= 49152 {
                emit(word, j, b, items);
            }
        })
    })
}

pub(crate) fn affine(
    u: &[F],
    gamma: F,
    visit: impl FnOnce(&mut dyn FnMut(usize, usize, u64, &[super::p3_native_trace::Term])),
) -> Terms {
    let bits: Low = eq(&u[..6]).try_into().unwrap();
    let high = eq(&u[6..]);
    let scale = [I, gamma, gamma * gamma];
    let mut classes = [usize::MAX; 6 * 64];
    let mut out = Terms::new();
    visit(&mut |word, j, b, items| {
        let wt = high[word] * scale[j];
        out.constant += wt * select(&bits, b);
        for term in items {
            let slot = &mut classes[term.tag as usize * 64 + term.arg as usize];
            if *slot == usize::MAX {
                *slot = out.push(shift(&bits, term.tag, term.arg));
            }
            out.terms[*slot].hi.push((term.word, wt));
        }
    });
    out
}

// Each m_i is sent as c0,c2,…,cd. Its coefficient on X is the sum of
// c2,…,cd. The product over coordinates *after* i follows the low-bit
// first round order. The masks are plain Poly192 limbs, not powers of X.
pub(crate) fn mask_terms(u: &[F], gamma: F, eta: F, mask_at: usize) -> Terms {
    let mut weights = vec![Z; 5 + 3 * u.len()];
    let delta = u[0] * (I + u[0]);
    weights[0] = delta;
    weights[1] = delta * gamma;
    weights[2] = weights[1] * gamma;
    let mut suffix = eta;
    for i in (0..u.len()).rev() {
        let p = if i == 0 { 3 } else { 8 + 3 * (i - 1) };
        weights[p] = suffix;
        let mut x = u[i];
        for j in 1..if i == 0 { 5 } else { 3 } {
            x *= u[i];
            weights[p + j] = suffix * (u[i] + x);
        }
        suffix *= u[i];
    }
    let mut out = Terms::new();
    for j in 0..3 {
        let slot = out.push(core::array::from_fn(|b| {
            let mut x = [K::new(0); 3];
            x[j] = K::new(1 << b);
            F::new(x)
        }));
        for (i, &w) in weights.iter().enumerate() {
            out.terms[slot].hi.push((mask_at + 4 * i + j, w));
        }
    }
    out
}

fn parts(plan: &Plan, public: &[u64], u: &[F], gamma: F, eta: F) -> [Terms; 3] {
    [
        keccak(plan, u, gamma),
        ordinary(plan, public, u, gamma),
        mask_terms(u, gamma, eta, MASK_AT),
    ]
}

/// Return the affine constant and the terminal matrix reading. The
/// selector coordinate is absent because the two shares use equal weights.
pub fn evaluate(plan: &Plan, public: &[u64], u: &[F], gamma: F, eta: F, v: &[F]) -> (F, F) {
    assert_eq!((u.len(), public.len()), (22, 44));
    assert!(matches!(v.len(), 22 | 23));
    terminal(&parts(plan, public, u, gamma, eta), &v[..22])
}

pub(crate) fn terminal(terms: &[Terms], point: &[F]) -> (F, F) {
    let hi = eq(&point[6..]);
    let lo = eq(&point[..6]);
    terms
        .iter()
        .fold((Z, Z), |(a, b), t| (a + t.constant, b + t.eval(&hi, &lo)))
}

fn message(a: &[F], b: &[F], m: &mut [F; 2]) {
    for (p, q) in a.chunks_exact(2).zip(b.chunks_exact(2)) {
        m[0] += p[0] * q[0];
        m[1] += (p[0] + p[1]) * (q[0] + q[1]);
    }
}

fn fold(x: &mut [F], t: F) {
    for i in 0..x.len() / 2 {
        let a = x[2 * i];
        x[i] = a + t * (a + x[2 * i + 1]);
    }
}

fn images(coins: &[F]) -> [[F; 256]; 8] {
    let mut table = [[Z; 256]; 8];
    for (group, weights) in table.iter_mut().zip(eq(coins).chunks_exact(8)) {
        for (i, &w) in weights.iter().enumerate() {
            for k in 0..1 << i {
                group[(1 << i) + k] = group[k] + w;
            }
        }
    }
    table
}

/// First fold the two shares along coordinate 22, then bit 0 through 21.
/// Return Z(v). Check A'+γB'+γ²C'+ηM+constant externally against the
/// sumcheck and bind the very same point and value to the bit opening.
pub fn prove(
    plan: &Plan,
    trace: &[u64],
    public: &[u64],
    u: &[F],
    gamma: F,
    eta: F,
    round: impl FnMut(&[F]) -> F,
) -> Result<F, String> {
    if (trace.len(), public.len(), u.len()) != (2 * WORDS, 44, 22) {
        return Err("wire shape".into());
    }
    prove_terms(parts(plan, public, u, gamma, eta), trace, round)
}

pub(crate) fn prove_terms<const N: usize>(
    terms: [Terms; N],
    trace: &[u64],
    mut round: impl FnMut(&[F]) -> F,
) -> Result<F, String> {
    let words = trace.len() / 2;
    assert!(words.is_power_of_two() && words * 2 == trace.len());
    let mut stencils: Vec<_> = terms.into_iter().flat_map(|t| t.terms).collect();
    let mut projected = vec![[[Z; 64]; 2]; stencils.len()];
    let mut c0 = Z;
    for (s, xy) in stencils.iter().zip(&mut projected) {
        for &(i, w) in &s.hi {
            add(&mut xy[0], trace[i], w);
            add(&mut xy[1], trace[i + words], w);
        }
        c0 += dot(&s.lo, &xy[0]);
    }
    let selector = round(&[c0]);
    for [v, w] in &mut projected {
        for i in 0..64 {
            v[i] += selector * (v[i] + w[i])
        }
    }
    let mut coins = [Z; 6];
    for (k, coin) in coins.iter_mut().enumerate() {
        let n = 64 >> k;
        let mut msg = [Z; 2];
        for (s, [y, _]) in stencils.iter().zip(&projected) {
            message(&s.lo[..n], &y[..n], &mut msg)
        }
        let t = round(&msg);
        *coin = t;
        for (s, [y, _]) in stencils.iter_mut().zip(&mut projected) {
            fold(&mut s.lo[..n], t);
            fold(&mut y[..n], t);
        }
    }
    let mut weights = vec![Z; words];
    for s in &stencils {
        for &(i, w) in &s.hi {
            weights[i] += s.lo[0] * w;
        }
    }
    drop(stencils);
    drop(projected);
    let tab = images(&coins);
    let read = |x: u64| {
        x.to_le_bytes()
            .into_iter()
            .zip(&tab)
            .fold(Z, |v, (b, table)| v + table[b as usize])
    };
    let mut w = vec![Z; words];
    for i in 0..words {
        let a = read(trace[i]);
        w[i] = a + selector * (a + read(trace[i + words]));
    }
    for k in 0..words.ilog2() {
        let n = words >> k;
        let mut msg = [Z; 2];
        message(&weights[..n], &w[..n], &mut msg);
        let t = round(&msg);
        fold(&mut weights[..n], t);
        fold(&mut w[..n], t);
    }
    Ok(w[0])
}

/// The tape and the seven register fields of an `ordinaryTape` and
/// `ordinaryFields` pair of a JSON book.
#[cfg(test)]
pub(crate) fn ordinary_tape(book: &serde_json::Value) -> (Vec<u8>, Vec<usize>) {
    let text = book["ordinaryTape"].as_str().unwrap();
    let tape = (0..text.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&text[i..i + 2], 16).unwrap())
        .collect();
    let fields = book["ordinaryFields"]
        .as_array()
        .unwrap()
        .iter()
        .map(|x| x.as_u64().unwrap() as usize)
        .collect();
    (tape, fields)
}

/// Run an ordinary wiring tape on field elements the way
/// `P3NativeOrdinary.progLayout` runs it on the EVM: registers 0 and 1 hold
/// zero and one, then `scalars` (the coordinates of `u` and `v`, then
/// `gamma`) and the statement words projected on the bit weights the tape's
/// prefix computes; after the prefix, runs of XORs and products alternate,
/// each behind its length.
#[cfg(test)]
pub(crate) fn run_tape(tape: &[u8], fields: &[usize], scalars: &[F], public: &[u64]) -> (F, F) {
    const REG_BASE: usize = 261;
    let &[n, first, slots, bits0, bits1, constant_at, matrix_at] = fields else {
        panic!("seven ordinary fields")
    };
    assert_eq!(n, 2 + scalars.len() + public.len());
    let mut regs = vec![Z; slots];
    regs[1] = I;
    regs[2..2 + scalars.len()].copy_from_slice(scalars);
    for k in 0..first / 4 {
        let ins = u32::from_be_bytes(tape[4 * k..4 * k + 4].try_into().unwrap());
        let (a, b) = ((ins >> 16 & 0x7fff) as usize, (ins & 0x7fff) as usize);
        regs[n + k] = if ins >> 31 == 1 { regs[a] * regs[b] } else { regs[a] + regs[b] };
    }
    let weights: Vec<F> = (0..64)
        .map(|k| if k < 32 { regs[bits0 + k] } else { regs[bits1 + k - 32] })
        .collect();
    for (i, &w) in public.iter().enumerate() {
        regs[2 + scalars.len() + i] =
            (0..64).filter(|k| w >> k & 1 == 1).fold(Z, |s, k| s + weights[k]);
    }
    let reg = |at: usize| u16::from_be_bytes([tape[at], tape[at + 1]]) as usize - REG_BASE;
    let (mut pos, mut dst, mut product) = (first, n + first / 4, false);
    while pos < tape.len() {
        let len = u16::from_be_bytes([tape[pos], tape[pos + 1]]) as usize;
        pos += 2;
        for at in (pos..pos + len).step_by(4) {
            let (x, y) = (regs[reg(at)], regs[reg(at + 2)]);
            regs[dst] = if product { x * y } else { x + y };
            dst += 1;
        }
        pos += len;
        product = !product;
    }
    assert_eq!((pos, dst), (tape.len(), slots));
    (regs[constant_at], regs[matrix_at])
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::Path;

    struct TestRng(u64);
    impl TestRng {
        fn raw(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }
        fn draw(&mut self) -> F {
            F::new([(); 3].map(|_| K::new(self.raw())))
        }
    }

    // Independent dense evaluation at a point of the original gate table.
    // The mask terms are evaluated by forward Horner, without pulling
    // any wiring coefficients back to witness addresses.
    fn expected(plan: &Plan, logical: &[u64], public: &[u64], u: &[F], gamma: F, eta: F) -> F {
        let gates = plan.gates(logical, public).unwrap();
        let lo = eq(&u[..6]).try_into().unwrap();
        let high = eq(&u[6..]);
        let mask = |i: usize| {
            F::new(core::array::from_fn(|j| {
                K::new(logical[MASK_AT + 4 * i + j])
            }))
        };
        let mut inputs = [Z; 3];
        for (gate, &w) in gates.iter().zip(&high) {
            for j in 0..3 {
                inputs[j] += w * select(&lo, gate[j])
            }
        }
        for j in 0..3 {
            inputs[j] += mask(j) * u[0] * (I + u[0]);
        }
        let mut m = Z;
        let mut next = 3;
        for (i, &t) in u.iter().enumerate() {
            let degree = if i == 0 { 5 } else { 3 };
            let mut p = Z;
            let mut s = Z;
            for j in (1..degree).rev() {
                p = p * t + mask(next + j);
                s += mask(next + j);
            }
            m = m * t + mask(next) + t * (s + t * p);
            next += degree;
        }
        assert_eq!(next, 71);
        inputs[0] + gamma * (inputs[1] + gamma * inputs[2]) + eta * m
    }

    fn read(dir: &Path, key: &str) -> Vec<u64> {
        std::fs::read(dir.join(format!("{key}.bin")))
            .unwrap()
            .chunks_exact(8)
            .map(|x| u64::from_le_bytes(x.try_into().unwrap()))
            .collect()
    }

    fn direct(values: &[u64], point: &[F]) -> F {
        let lo = eq(&point[..6]).try_into().unwrap();
        let hi = eq(&point[6..]);
        assert_eq!(values.len(), hi.len());
        values
            .iter()
            .zip(&hi)
            .fold(Z, |v, (&word, &scale)| v + scale * select(&lo, word))
    }

    fn replay(mut claim: F, proof: &[Vec<F>], v: &[F]) -> F {
        assert_eq!(proof.len(), 23);
        claim = proof[0][0] + v[22] * claim;
        for (msg, &t) in proof[1..].iter().zip(v) {
            let c = msg[1];
            claim = msg[0] + t * (claim + c + t * c);
        }
        claim
    }

    /// The S03 tape `P3OrdinaryTape.lean` compiles returns, at sampled
    /// points, the constant and matrix of the ordinary gates that
    /// `evaluate` adds to the Keccak and mask parts.
    #[test]
    fn ordinary_tape_matches_the_ordinary_terms() {
        let book: serde_json::Value = serde_json::from_str(include_str!(
            "../../../lean/Dreggference/Evm/P3S03Ordinary.json"
        ))
        .unwrap();
        let (tape, fields) = ordinary_tape(&book);
        let plan = Plan::parse(include_bytes!(
            "../../../lean/Dreggference/Evm/P3S03Graph.bin"
        ))
        .unwrap();
        let mut rng = TestRng(0x0a7d_1a5e);
        for _ in 0..4 {
            let u = [(); 22].map(|_| rng.draw());
            let v = [(); 23].map(|_| rng.draw());
            let gamma = rng.draw();
            let public: Vec<u64> = (0..44).map(|_| rng.raw()).collect();
            let want = terminal(&[ordinary(&plan, &public, &u, gamma)], &v[..22]);
            let scalars: Vec<F> = u.iter().chain(&v).copied().chain([gamma]).collect();
            assert_eq!(run_tape(&tape, &fields, &scalars, &public), want);
        }
    }

    #[test]
    #[ignore = "requires plan.bin and transfer, partial and withdraw public and trace files in P3_NATIVE_FIXTURES"]
    fn exact_wire() {
        let dir = std::path::PathBuf::from(std::env::var_os("P3_NATIVE_FIXTURES").unwrap());
        let plan = Plan::parse(&std::fs::read(dir.join("plan.bin")).unwrap()).unwrap();
        let used = plan.used_words();
        assert!(used[MASK_AT..].iter().all(|used| !*used));
        let mut rng = TestRng(543212345);
        for name in ["transfer", "partial", "withdraw"] {
            let path = dir.join(name);
            let public = read(&path, "public");
            let mut logical = read(&path, "trace");
            logical.truncate(WORDS);
            for (x, &active) in logical.iter_mut().zip(&used) {
                if !active {
                    *x = rng.raw();
                }
            }
            let mut trace: Vec<_> = (0..WORDS).map(|_| rng.raw()).collect();
            for i in 0..WORDS {
                trace.push(trace[i] ^ logical[i]);
            }
            let u = [(); 22].map(|_| rng.draw());
            let gamma = rng.draw();
            let eta = rng.draw();
            let expected = expected(&plan, &logical, &public, &u, gamma, eta);
            let v = [(); 23].map(|_| rng.draw());
            let mut proof = Vec::new();
            let at = std::time::Instant::now();
            let y = prove(&plan, &trace, &public, &u, gamma, eta, |msg| {
                let i = proof.len();
                assert_eq!(msg.len(), if i == 0 { 1 } else { 2 });
                proof.push(msg.to_vec());
                v[(i + 22) % 23]
            })
            .unwrap();
            let elapsed = at.elapsed();
            let (constant, weight) = evaluate(&plan, &public, &u, gamma, eta, &v);
            assert_eq!(y, direct(&trace, &v));
            assert_eq!(replay(expected + constant, &proof, &v), weight * y);
            let mut wrong = public.clone();
            wrong[0] ^= 1;
            let (bad, same) = evaluate(&plan, &wrong, &u, gamma, eta, &v);
            assert_eq!(weight, same);
            assert_ne!(replay(expected + bad, &proof, &v), weight * y);
            for i in 0..proof.len() {
                for j in 0..proof[i].len() {
                    proof[i][j] += I;
                    assert_ne!(replay(expected + constant, &proof, &v), weight * y);
                    proof[i][j] += I;
                }
            }
            assert!(prove(&plan, &trace[1..], &public, &u, gamma, eta, |_| Z).is_err());
            println!(
                "{name}: wire prover {elapsed:?}, 45 coefficients, 23 rounds, all checks passed"
            );
        }
    }
}
