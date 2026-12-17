//! Elliptic-curve arithmetic inside the slab prover.
//!
//! The circuits are authored and proved about in Lean (`dsig-v2/lean/Dsig/Curves`) and emitted by
//! `lake exe dsig-curves-emit dsig-v2/crates/dsig-curves/artifacts` as `SLBC` bytes, which
//! [`dsig_slab::slab_circuit`] runs, together with a *witness recipe* (`WREC` bytes): the steps
//! that compute every non-input word of the trace from the inputs. This crate interprets recipes
//! ([`Recipe`]) and pins the emitted bytes; it builds no constraint of its own.
//!
//! | artifact | statement (Lean) |
//! |---|---|
//! | [`FIELDMUL`] | `Dsig.Curves.Circuits.fieldMulCircuit_sound`: the product words are `a * b mod 2^255 - 19` |
//! | `FIELDMUL_CHAIN_*` | `fieldMulChain_sound`: `x_n ≡ a * b^n (mod 2^255 - 19)` |
//! | [`ED25519_2`] | `Dsig.Curves.Ed25519.ed25519Circuit_sound`: the blocks start with `R || A`, `k` is their SHA-512 digest mod `L`, the encodings decode to `A`, `R`, `S < L`, and `[S] B + [k] (-A) = R` |
//! | `BENCH_*` | per-row unit costs, no statement |
//!
//! A field element is four little-endian 64-bit words holding any value below `2^256`.

use dsig_slab::word_ops::ShiftOp;

/// An emitted circuit and its witness recipe, read from `artifacts/<name>.slbc` and `.wrec`.
#[derive(Clone, Debug)]
pub struct Artifact {
    pub slbc: Vec<u8>,
    pub wrec: Vec<u8>,
}

/// The crate's artifact directory.
pub const ARTIFACTS: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/artifacts");

impl Artifact {
    /// Load `<name>.slbc` and `<name>.wrec` from [`ARTIFACTS`], each from its gzip file
    /// (`<name>.slbc.gz`) when there is one.
    pub fn load(name: &str) -> std::io::Result<Self> {
        let read = |ext: &str| -> std::io::Result<Vec<u8>> {
            let path = format!("{ARTIFACTS}/{name}.{ext}");
            match std::fs::File::open(format!("{path}.gz")) {
                Ok(f) => {
                    let mut out = Vec::new();
                    std::io::Read::read_to_end(&mut flate2::read::GzDecoder::new(f), &mut out)?;
                    Ok(out)
                }
                Err(_) => std::fs::read(path),
            }
        };
        Ok(Self { slbc: read("slbc")?, wrec: read("wrec")? })
    }
}

/// One multiplication modulo `2^255 - 19`: public `a` (words 0..4), `b` (4..8), product (8..12),
/// then the quotient (12..17) and the carry word pair (17, 18) of the two sum rows of Lean
/// `Fp25519.fieldMul`, all from hint kind 6 ([`curve_hints`]).
pub const FIELDMUL: &str = "fieldmul";
/// `n` chained multiplications `x_{k+1} = x_k * b`, `n = 32, 128`.
pub const FIELDMUL_CHAIN_32: &str = "fieldmul_chain_32";
pub const FIELDMUL_CHAIN_128: &str = "fieldmul_chain_128";
/// `n` bare `64 x 64 -> 128` multiplication rows.
pub const BENCH_MUL_1024: &str = "bench_mul_1024";
pub const BENCH_MUL_4096: &str = "bench_mul_4096";
/// `n` bare `128 x 128 -> 256` multiplications, one sum row each (Lean `SumRow.product`).
pub const BENCH_WIDE_1024: &str = "bench_wide_1024";
pub const BENCH_WIDE_4096: &str = "bench_wide_4096";
/// `n` bare carry rows (one 64-bit addition with carry each).
pub const BENCH_ADC_4096: &str = "bench_adc_4096";
pub const BENCH_ADC_16384: &str = "bench_adc_16384";
/// `n` reads of a public 256-entry table.
pub const BENCH_READ_4096: &str = "bench_read_4096";
pub const BENCH_READ_16384: &str = "bench_read_16384";
/// Ed25519 verification of a message hashed as two SHA-512 blocks, so of 48 to 175 bytes
/// (`Dsig.Curves.Ed25519.ed25519Circuit 2`). Public: `S`, the encodings of `A` and `R`, and the
/// padded blocks of `R || A || M` as big-endian words. See [`ed25519_trace`].
pub const ED25519_2: &str = "ed25519_2";

/// A `GF(2)`-linear form over witness words, as `SLBC` encodes it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Lin {
    pub constant: u64,
    pub terms: Vec<(usize, ShiftOp)>,
}

impl Lin {
    pub fn eval(&self, w: &[u64]) -> u64 {
        self.terms.iter().fold(self.constant, |acc, &(i, op)| acc ^ op.apply(w[i]))
    }
}

/// How a prover computes one word.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Step {
    /// The carry word of `a + b + (cin & 1)`: bit `i` is the carry out of bit `i`.
    Carry(Lin, Lin, Lin),
    MulLo(Lin, Lin),
    MulHi(Lin, Lin),
    Lin(Lin),
    /// Output word `k` of hint `kind` on `args`.
    Hint { kind: u32, k: u32, args: Vec<Lin> },
    /// `(a & b) ^ c`.
    AndXor(Lin, Lin, Lin),
    /// Word `k` of `(a0 + 2^64 a1) * (b0 + 2^64 b1)`.
    MulWide { a: [Lin; 2], b: [Lin; 2], k: u32 },
}

/// A decoded `WREC` v1 witness recipe.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Recipe {
    pub num_words: usize,
    pub input_words: usize,
    pub steps: Vec<(usize, Step)>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RecipeError {
    Codec(&'static str),
    InputLength,
    /// A step reads a word that no earlier step or input defined.
    ReadsUndefined(usize),
    /// No prover-side computation is known for this hint.
    UnknownHint(u32),
}

struct Rd<'a> {
    b: &'a [u8],
    pos: usize,
}

impl Rd<'_> {
    fn take(&mut self, n: usize) -> Result<&[u8], RecipeError> {
        let end = self.pos.checked_add(n).filter(|&e| e <= self.b.len()).ok_or(RecipeError::Codec("truncated"))?;
        let s = &self.b[self.pos..end];
        self.pos = end;
        Ok(s)
    }
    fn u8(&mut self) -> Result<u8, RecipeError> {
        Ok(self.take(1)?[0])
    }
    fn u32(&mut self) -> Result<usize, RecipeError> {
        Ok(u32::from_le_bytes(self.take(4)?.try_into().unwrap()) as usize)
    }
    fn u64(&mut self) -> Result<u64, RecipeError> {
        Ok(u64::from_le_bytes(self.take(8)?.try_into().unwrap()))
    }
    fn lin(&mut self, num_words: usize) -> Result<Lin, RecipeError> {
        let constant = self.u64()?;
        let n = self.u32()?;
        let mut terms = Vec::with_capacity(n.min(1 << 16));
        for _ in 0..n {
            let idx = self.u32()?;
            let tag = self.u8()?;
            let amt = self.u8()?;
            let op = ShiftOp::unpack(u32::from(tag) | (u32::from(amt) << 8)).ok_or(RecipeError::Codec("shift op"))?;
            if idx >= num_words {
                return Err(RecipeError::Codec("word index"));
            }
            terms.push((idx, op));
        }
        Ok(Lin { constant, terms })
    }
}

impl Recipe {
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, RecipeError> {
        let mut r = Rd { b: bytes, pos: 0 };
        if r.take(4)? != b"WREC" || r.u32()? != 1 {
            return Err(RecipeError::Codec("magic or version"));
        }
        let num_words = r.u32()?;
        let input_words = r.u32()?;
        let count = r.u32()?;
        let mut steps = Vec::with_capacity(count.min(1 << 20));
        for _ in 0..count {
            let dst = r.u32()?;
            if dst >= num_words {
                return Err(RecipeError::Codec("destination"));
            }
            let step = match r.u8()? {
                0 => Step::Carry(r.lin(num_words)?, r.lin(num_words)?, r.lin(num_words)?),
                1 => Step::MulLo(r.lin(num_words)?, r.lin(num_words)?),
                2 => Step::MulHi(r.lin(num_words)?, r.lin(num_words)?),
                3 => Step::Lin(r.lin(num_words)?),
                4 => {
                    let kind = r.u32()? as u32;
                    let k = r.u32()? as u32;
                    let n = r.u32()?;
                    let args = (0..n).map(|_| r.lin(num_words)).collect::<Result<_, _>>()?;
                    Step::Hint { kind, k, args }
                }
                5 => Step::AndXor(r.lin(num_words)?, r.lin(num_words)?, r.lin(num_words)?),
                6 => {
                    let k = r.u32()? as u32;
                    if k > 3 {
                        return Err(RecipeError::Codec("product word"));
                    }
                    let a = [r.lin(num_words)?, r.lin(num_words)?];
                    let b = [r.lin(num_words)?, r.lin(num_words)?];
                    Step::MulWide { a, b, k }
                }
                _ => return Err(RecipeError::Codec("step tag")),
            };
            steps.push((dst, step));
        }
        if r.pos != bytes.len() {
            return Err(RecipeError::Codec("trailing bytes"));
        }
        Ok(Self { num_words, input_words, steps })
    }

    /// Fill the trace from its first `input_words` words. `hint(kind, k, args)` computes hint
    /// outputs. Every word a step reads must already be defined.
    pub fn run(
        &self,
        inputs: &[u64],
        hint: &dyn Fn(u32, u32, &[u64]) -> Option<u64>,
    ) -> Result<Vec<u64>, RecipeError> {
        if inputs.len() != self.input_words {
            return Err(RecipeError::InputLength);
        }
        let mut w = vec![0u64; self.num_words];
        let mut defined = vec![false; self.num_words];
        w[..inputs.len()].copy_from_slice(inputs);
        defined[..inputs.len()].iter_mut().for_each(|d| *d = true);
        let check = |defined: &[bool], l: &Lin| -> Result<(), RecipeError> {
            match l.terms.iter().find(|&&(i, _)| !defined[i]) {
                Some(&(i, _)) => Err(RecipeError::ReadsUndefined(i)),
                None => Ok(()),
            }
        };
        for (dst, step) in &self.steps {
            let v = match step {
                Step::Carry(a, b, cin) => {
                    for l in [a, b, cin] {
                        check(&defined, l)?;
                    }
                    let (a, b, c) = (a.eval(&w), b.eval(&w), cin.eval(&w) & 1);
                    let (s1, o1) = a.overflowing_add(b);
                    let (s, o2) = s1.overflowing_add(c);
                    let into = a ^ b ^ s;
                    (into >> 1) | (u64::from(o1 || o2) << 63)
                }
                Step::MulLo(a, b) | Step::MulHi(a, b) => {
                    check(&defined, a)?;
                    check(&defined, b)?;
                    let p = u128::from(a.eval(&w)) * u128::from(b.eval(&w));
                    if matches!(step, Step::MulLo(..)) { p as u64 } else { (p >> 64) as u64 }
                }
                Step::Lin(a) => {
                    check(&defined, a)?;
                    a.eval(&w)
                }
                Step::AndXor(a, b, c) => {
                    for l in [a, b, c] {
                        check(&defined, l)?;
                    }
                    (a.eval(&w) & b.eval(&w)) ^ c.eval(&w)
                }
                Step::MulWide { a, b, k } => {
                    for l in a.iter().chain(b) {
                        check(&defined, l)?;
                    }
                    let (a, b) = ([a[0].eval(&w), a[1].eval(&w)], [b[0].eval(&w), b[1].eval(&w)]);
                    let mut out = [0u64; 4];
                    for i in 0..2 {
                        let mut carry = 0u128;
                        for j in 0..2 {
                            let t = u128::from(a[i]) * u128::from(b[j]) + u128::from(out[i + j]) + carry;
                            out[i + j] = t as u64;
                            carry = t >> 64;
                        }
                        out[i + 2] = carry as u64;
                    }
                    out[*k as usize]
                }
                Step::Hint { kind, k, args } => {
                    for l in args {
                        check(&defined, l)?;
                    }
                    let vals: Vec<u64> = args.iter().map(|l| l.eval(&w)).collect();
                    hint(*kind, *k, &vals).ok_or(RecipeError::UnknownHint(*kind))?
                }
            };
            w[*dst] = v;
            defined[*dst] = true;
        }
        Ok(w)
    }
}

/// `p = 2^255 - 19` and `2 p`, little-endian words.
const P_WORDS: [u64; 4] = [0xFFFF_FFFF_FFFF_FFED, u64::MAX, u64::MAX, 0x7FFF_FFFF_FFFF_FFFF];
const P2_WORDS: [u64; 4] = [0xFFFF_FFFF_FFFF_FFDA, u64::MAX, u64::MAX, u64::MAX];

/// Prover-side hints of the curve circuits: kind 1 (`Dsig.Curves.Verify.zeroHint`) is the masks
/// that write a residue known to be `0 mod p` as `0`, `p` or `2 p`; kind 2 (`sqrtHint`) is word `k`
/// of the `x` an RFC 8032 point encoding decodes to (zero when it does not decode; the circuit then
/// has no satisfying trace); kind 5 (`Dsig.Curves.Strict.invHint`) is word `k` of the inverse modulo
/// `p` of a residue (zero for zero); kind 6 (`Fp25519.fieldMul`) is word `k` of the 11 words of a
/// multiplication modulo `p` ([`field_mul_words`]).
pub fn curve_hints(kind: u32, k: u32, args: &[u64]) -> Option<u64> {
    match (kind, k) {
        (1, 0) => Some(if args == P_WORDS { u64::MAX } else { 0 }),
        (1, 1) => Some(if args == P2_WORDS { u64::MAX } else { 0 }),
        (2, k @ 0..=3) => {
            let x = decode_x(args.try_into().ok()?).unwrap_or_default();
            Some(x[k as usize])
        }
        (5, k @ 0..=3) => {
            let p = big(&P_WORDS);
            let mut d = (big(args) % &p).modpow(&(&p - 2u8), &p).to_u64_digits();
            d.resize(4, 0);
            Some(d[k as usize])
        }
        (6, k @ 0..=10) => {
            let (a, b) = args.split_at_checked(4).filter(|(_, b)| b.len() == 4)?;
            Some(field_mul_words(a.try_into().ok()?, b.try_into().ok()?)[k as usize])
        }
        _ => None,
    }
}

/// The 11 words Lean `Fp25519.fieldMul a b base` writes for `a, b < 2^256` (four little-endian
/// words each), with `p = 2^255 - 19`: words 0..4 are `r = a b mod p`, words 4..9 are
/// `q = floor(a b / p)` (258 bits), words 9, 10 are
/// `t = (S + 19 (q mod 2^200) - (r mod 2^200)) / 2^200` (74 bits), where
/// `S = (a mod 2^128)(b mod 2^128) + 2^128 ((a mod 2^72)(b >> 128 mod 2^72) + (a >> 128 mod 2^72)(b mod 2^72))`.
/// Modulo `2^200`, `S` is `a b` and `p q` is `-19 q`, so the division is exact and `t >= 0`.
pub fn field_mul_words(a: [u64; 4], b: [u64; 4]) -> [u64; 11] {
    use num_bigint::BigUint;
    let (p, a, b) = (big(&P_WORDS), big(&a), big(&b));
    let low = |x: &BigUint, bits: u32| x % (BigUint::from(1u8) << bits);
    let (q, r) = (&a * &b / &p, &a * &b % &p);
    let s = low(&a, 128) * low(&b, 128) + ((low(&a, 72) * low(&(&b >> 128u32), 72) + low(&(&a >> 128u32), 72) * low(&b, 72)) << 128u32);
    let t = (s + low(&q, 200) * 19u8 - low(&r, 200)) >> 200u32;
    let words = |x: &BigUint, n: usize| {
        let mut d = x.to_u64_digits();
        d.resize(n, 0);
        d
    };
    let mut out = [0u64; 11];
    out[..4].copy_from_slice(&words(&r, 4));
    out[4..9].copy_from_slice(&words(&q, 5));
    out[9..].copy_from_slice(&words(&t, 2));
    out
}

fn big(words: &[u64]) -> num_bigint::BigUint {
    words.iter().rev().fold(num_bigint::BigUint::default(), |acc, &w| (acc << 64u32) + w)
}

/// RFC 8032 section 5.1.3: the `x` of the point the encoding `enc` names, as four words.
pub fn decode_x(enc: [u64; 4]) -> Option<[u64; 4]> {
    use num_bigint::BigUint;
    let p = big(&P_WORDS);
    let sign = enc[3] >> 63;
    let y = big(&[enc[0], enc[1], enc[2], enc[3] & 0x7FFF_FFFF_FFFF_FFFF]);
    if y >= p {
        return None;
    }
    let d = (&p - BigUint::from(121_665u32)) * BigUint::from(121_666u32).modpow(&(&p - 2u8), &p) % &p;
    let y2 = &y * &y % &p;
    let u = (&y2 + &p - 1u8) % &p;
    let v = (d * &y2 + 1u8) % &p;
    let v3 = &v * &v % &p * &v % &p;
    let v7 = &v3 * &v3 % &p * &v % &p;
    let mut x = &u * &v3 % &p * (&u * &v7 % &p).modpow(&((&p - 5u8) >> 3u32), &p) % &p;
    let vx2 = &v * &x % &p * &x % &p;
    if vx2 != u {
        if vx2 != (&p - &u) % &p {
            return None;
        }
        x = x * BigUint::from(2u8).modpow(&((&p - 1u8) >> 2u32), &p) % &p;
    }
    if x == BigUint::default() && sign == 1 {
        return None;
    }
    if (&x % 2u8) != BigUint::from(sign) {
        x = &p - x;
    }
    let mut d = x.to_u64_digits();
    d.resize(4, 0);
    Some([d[0], d[1], d[2], d[3]])
}

/// The group order `L` of edwards25519.
fn ell() -> num_bigint::BigUint {
    (num_bigint::BigUint::from(1u8) << 252u32)
        + num_bigint::BigUint::parse_bytes(b"27742317777372353535851937790883648493", 10).unwrap()
}

/// `R || A || M` with SHA-512 padding, as big-endian 64-bit words (16 per block).
pub fn ed25519_blocks(public: &[u8; 32], msg: &[u8], sig: &[u8; 64]) -> Vec<u64> {
    let mut bytes = [&sig[..32], &public[..], msg].concat();
    let bit_len = (bytes.len() as u128) * 8;
    bytes.push(0x80);
    while bytes.len() % 128 != 112 {
        bytes.push(0);
    }
    bytes.extend_from_slice(&bit_len.to_be_bytes());
    bytes.chunks_exact(8).map(|c| u64::from_be_bytes(c.try_into().unwrap())).collect()
}

/// Fill the trace of an Ed25519 circuit for `(public, msg, sig)`: the recipe must be the one of
/// the circuit whose block count is that of `R || A || M` padded. Returns the trace; the public
/// statement is the circuit's public words of it.
pub fn ed25519_trace(recipe: &Recipe, public: &[u8; 32], msg: &[u8], sig: &[u8; 64]) -> Result<Vec<u64>, RecipeError> {
    let le = |b: &[u8]| -> [u64; 4] { std::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap())) };
    let blocks = ed25519_blocks(public, msg, sig);
    let inputs = [le(&sig[32..]), [0; 4], le(public), le(&sig[..32])].concat();
    let hint = |kind: u32, k: u32, args: &[u64]| -> Option<u64> {
        match kind {
            3 => {
                let (q, r) = (big(args) / ell(), big(args) % ell());
                let mut digits = if k < 5 { q.to_u64_digits() } else { r.to_u64_digits() };
                digits.resize(5, 0);
                Some(digits[(if k < 5 { k } else { k - 5 }) as usize])
            }
            4 => blocks.get(k as usize).copied(),
            _ => curve_hints(kind, k, args),
        }
    };
    recipe.run(&inputs, &hint)
}
