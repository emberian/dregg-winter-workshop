//! The parity link: `n` copies' linked bits tied to a binary-field proof by `R` MACs over
//! `GF(2^128)` with tensor challenges, the MAC's bits proved over `F_p` as parities
//! (`Dsig.Sidecar.ParityLink`). For batches of public data (an EVM block's signatures, an epoch's
//! keys); the passkey's single hidden signature keeps the product link ([`crate::mac_link`]).
//!
//! **The string.** Copy `c`'s slot `s` is position `p = c · 2^lb + s` (`lb` the circuit's block
//! bits), for `c < n` and `s` in the circuit's `linkRange`; every other position of the
//! `2^(7 + k)` (`k = lb + log_copies - 7`) is zero. Block `j` is `X_j = Σ_ℓ x(128 j + ℓ) z^ℓ`.
//!
//! **The MAC.** After both proofs' roots the link challenge gives, per repetition `r`, `β_0 .. β_k`
//! ([`challenges`]), and `MAC_r = Σ_j a_j X_j` with `a_j = β_0 Π_{t < k} (bit t of j ? β_{t+1} : 1)`.
//! Two strings that differ give equal MACs for at most `(k + 1) / 2^128` of the challenges per
//! repetition (`ParityLink.mac_count`, `mac_reps_count`); [`reps`] is 1 at `Everyday80` and 3 at
//! `Standard128`.
//!
//! **The parity.** Bit `c` of `MAC_r` is the parity of the integer `S_c = Σ_p x_p Ã(p)[c]`, where
//! `Ã(p) = M_{β_0} M_{β_k}^{j_{k-1}} ⋯ M_{β_1}^{j_0} e_ℓ` is the product of the 0/1 multiplication
//! matrices taken over the integers (`lift_mod_two`, `parity_mac`), and `S_c ≤ 2^7 · 129^k`
//! (`lift_sum_le`, [`sum_bound`]). The prover reveals every `S_c` ([`ParityLinkProof`]); the
//! verifier checks each against the bound and takes the MAC bits as their parities. For `γ`
//! drawn after them, `Σ_c γ_c S_c = ⟨W, V_D⟩` is one more linear claim in `V_D`'s opening, with
//! `W` the [`ChainTerm`] of the `γ`-combined lift, whose fold the verifier computes per digit
//! (`O(log n)` vectors of 128 entries; `Dsig.Sidecar.SuccinctChain.foldAll_chain`, and
//! `chainBlock_weight` for [`chain_term`]'s weights being the lift). Unless `γ` falls in a set of
//! at most `|S|^(128 R - 1)` (`lin_modP`), every `S_c` equals the committed string's sum modulo
//! `p`, and both are below `p`, so over the integers (`parity_of_eq`, `link_bits_revealed`;
//! `link_sound` composes the whole link). `Dsig.Sidecar.ParityLinkSound` proves that the claim
//! [`claim`] forms, batched with the GKR's in the opening, is `link_sound`'s equation
//! (`claim_hcheck`, `link_claim_sound`, with [`crate::sidecar::InputLayout`]'s regions as
//! `Succinct.regions`, the `n` committed copies), and for secp256k1 composes the opening and
//! [`check_sums`] to `Secp256k1.Linked` over `GF(2^128)` (`secp256k1_link_sound_gf128`). The link
//! reveals the sums, so it does not hide the linked bits; there is no mask.

use dsig_field::Transcript;
use dsig_field::keccak::{DOMAIN_IDEAL_ORACLE, turboshake256};

use crate::basefold::CircleP256Profile;
use crate::field::{PrimeField, Scalar};
use crate::linear_form::{ChainBlock, ChainTerm, Digit, LiftOp, LinearForm, gf128_mul_z};
use crate::mac_link::{MacLinkError, gf128_mul};
use crate::sidecar::InputLayout;

/// MAC repetitions at `profile`.
pub const fn reps(profile: CircleP256Profile) -> usize {
    match profile {
        CircleP256Profile::Everyday80 => 1,
        CircleP256Profile::Standard128 => 3,
    }
}

/// The largest `k` (`2^(7 + k)` link positions) whose sums fit the `u128` they are sent in:
/// `2^7 · 129^17 < 2^128 ≤ 2^7 · 129^18` (`ParityLink.bound_lt_two128`). The sidecar's primes
/// would allow far more (`ParityLink.bound_lt_secpP`); the sums' width is what binds.
pub const MAX_K: usize = 17;

/// `2^7 · 129^k`, the bound on every sum `S_c` (`ParityLink.lift_sum_le`), for `k ≤ MAX_K`.
pub fn sum_bound(k: usize) -> u128 {
    assert!(k <= MAX_K, "at most 2^24 positions");
    (0..k).fold(1u128 << 7, |b, _| b * 129)
}

/// The link's shape for `n` copies of a circuit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParityShape {
    pub reps: usize,
    pub k: usize,
    pub log_block: usize,
    pub n: usize,
    pub link_start: usize,
    pub link_end: usize,
}

impl ParityShape {
    pub fn new(profile: CircleP256Profile, log_block: usize, log_copies: usize, n: usize, link_start: usize, link_count: usize) -> Option<Self> {
        let d = log_block + log_copies;
        if !(7..=7 + MAX_K).contains(&d) || link_count == 0 || link_start + link_count > 1usize << log_block || n > 1usize << log_copies {
            return None;
        }
        Some(Self { reps: reps(profile), k: d - 7, log_block, n, link_start, link_end: link_start + link_count })
    }

    pub fn mac_bits(&self) -> usize {
        128 * self.reps
    }

    /// The string's `2^k` blocks; `bit(c, s)` is copy `c`'s slot `s`.
    pub fn blocks(&self, bit: impl Fn(usize, usize) -> bool) -> Vec<u128> {
        let mut out = vec![0u128; 1usize << self.k];
        for c in 0..self.n {
            for s in self.link_start..self.link_end {
                if bit(c, s) {
                    let p = (c << self.log_block) + s;
                    out[p >> 7] |= 1u128 << (p & 127);
                }
            }
        }
        out
    }
}

/// `β_{r,0} .. β_{r,k}` for every repetition from the link challenge (`TurboSHAKE256`,
/// `DOMAIN_IDEAL_ORACLE`: a 50-byte seed, then 16 bytes per `(r, t)`).
pub fn challenges(link: &[u8], reps: usize, k: usize) -> Vec<Vec<u128>> {
    let mut pre = Vec::with_capacity(36 + link.len());
    pre.extend_from_slice(b"dsig-sidecar/parity-link/v1");
    pre.extend_from_slice(&(link.len() as u64).to_le_bytes());
    pre.extend_from_slice(link);
    let mut seed = [0u8; 50];
    turboshake256(&pre, DOMAIN_IDEAL_ORACLE, &mut seed);
    (0..reps)
        .map(|r| {
            (0..=k)
                .map(|t| {
                    let mut buf = [0u8; 53];
                    buf[..50].copy_from_slice(&seed);
                    buf[50] = r as u8;
                    buf[51..53].copy_from_slice(&(t as u16).to_le_bytes());
                    let mut out = [0u8; 16];
                    turboshake256(&buf, DOMAIN_IDEAL_ORACLE, &mut out);
                    u128::from_le_bytes(out)
                })
                .collect()
        })
        .collect()
}

/// `Σ_j a_j X_j` with `a_j = β_0 Π_t (bit t of j ? β_{t+1} : 1)`, by pairing the lowest digit first.
pub fn mac(betas: &[u128], blocks: &[u128]) -> u128 {
    let k = betas.len() - 1;
    assert_eq!(blocks.len(), 1usize << k);
    let mut level = blocks.to_vec();
    for &beta in &betas[1..] {
        level = level.chunks_exact(2).map(|p| p[0] ^ gf128_mul(beta, p[1])).collect();
    }
    gf128_mul(betas[0], level[0])
}

/// One MAC per repetition.
pub fn macs(betas: &[Vec<u128>], blocks: &[u128]) -> Vec<u128> {
    betas.iter().map(|b| mac(b, blocks)).collect()
}

/// The MACs a receiver computes from public data under the link challenge, for the verifier to
/// compare the revealed sums' parities with ([`check_sums`]): copy `c`'s slot `s` is
/// `strings[c][s - link_start]`. For an EVM block's secp256k1 batch, copy `c`'s string is
/// [`crate::secp256k1::public_bits`] of transaction `c`'s key, signing hash, `r`, `s` and parity,
/// the signature circuit's public words 1 to 6 (`Dreggference.Evm.TxSigLink.sigMac` over
/// `sigVals`; `senders_of_opening` is what the comparison then gives; `tests/evm_sig_link.rs`
/// runs it on a recorded block). `None` unless there are `n` strings of the linked width.
pub fn receiver_macs(shape: &ParityShape, link_challenge: &[u8], strings: &[Vec<bool>]) -> Option<Vec<u128>> {
    let width = shape.link_end - shape.link_start;
    if strings.len() != shape.n || strings.iter().any(|b| b.len() != width) {
        return None;
    }
    let betas = challenges(link_challenge, shape.reps, shape.k);
    Some(macs(&betas, &shape.blocks(|c, s| strings[c][s - shape.link_start])))
}

fn columns(g: u128) -> [u128; 128] {
    let mut c = [0u128; 128];
    let mut x = g;
    for col in &mut c {
        *col = x;
        x = gf128_mul_z(x);
    }
    c
}

/// `M_g v` over the integers.
fn lift(cols: &[u128; 128], v: &[u128; 128]) -> [u128; 128] {
    let mut out = [0u128; 128];
    for (a, &va) in v.iter().enumerate() {
        if va == 0 {
            continue;
        }
        let mut m = cols[a];
        while m != 0 {
            out[m.trailing_zeros() as usize] += va;
            m &= m - 1;
        }
    }
    out
}

/// `S_c = Σ_p x_p Ã(p)[c]` for every `c` (at most [`sum_bound`]): the integer lift summed
/// digit by digit from the lowest, as the MAC is.
pub fn parity_sums(betas: &[u128], blocks: &[u128]) -> [u128; 128] {
    let mut level: Vec<Option<Box<[u128; 128]>>> = blocks
        .iter()
        .map(|&x| (x != 0).then(|| Box::new(core::array::from_fn(|l| (x >> l) & 1))))
        .collect();
    for &beta in &betas[1..] {
        let cols = columns(beta);
        level = level
            .chunks_exact(2)
            .map(|p| match (&p[0], &p[1]) {
                (lo, None) => lo.clone(),
                (lo, Some(hi)) => {
                    let mut v = lift(&cols, hi);
                    if let Some(lo) = lo {
                        v.iter_mut().zip(lo.iter()).for_each(|(a, &b)| *a += b);
                    }
                    Some(Box::new(v))
                }
            })
            .collect();
    }
    level[0].as_ref().map_or([0u128; 128], |v| lift(&columns(betas[0]), v))
}

/// Aligned blocks `(start, free bits)` covering `[a, b)`.
fn dyadic(mut a: usize, b: usize) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    while a < b {
        let mut f = if a == 0 { usize::BITS as usize - 1 } else { a.trailing_zeros() as usize };
        while a + (1usize << f) > b {
            f -= 1;
        }
        out.push((a, f));
        a += 1usize << f;
    }
    out
}

/// The digits of a subcube `(val, f)` over `bits` digits with `op(t)` at digit `t`.
fn cube_digits(val: usize, f: usize, bits: usize, op: impl Fn(usize) -> LiftOp) -> Vec<Digit> {
    (0..bits)
        .map(|t| {
            if t < f {
                Digit::Free(vec![], vec![op(t)])
            } else if (val >> t) & 1 == 1 {
                Digit::Fixed(true, vec![op(t)])
            } else {
                Digit::Fixed(false, vec![])
            }
        })
        .collect()
}

/// Put `ops` before the first digit's ops (Lean `SuccinctChain.prefixD`); a list without digits
/// takes only no ops.
fn prefix(ds: &mut [Digit], mut ops: Vec<LiftOp>) {
    let Some(d) = ds.first_mut() else {
        assert!(ops.is_empty(), "ops on no digit");
        return;
    };
    match d {
        Digit::Free(z, o) => {
            let mut z2 = ops.clone();
            z2.append(z);
            *z = z2;
            ops.append(o);
            *o = ops;
        }
        Digit::Fixed(_, f) => {
            ops.append(f);
            *f = ops;
        }
    }
}

/// The weights `W(i) = Σ_c γ_c Ã(p(i))[c]` on `V_D` of one repetition (Lean
/// `SuccinctChain.chainBlock`, `chainBlock_weight`): one block per region of the input layout,
/// which holds slots `lo .. lo + 2^e` of the committed copies `c0 .. c0 + 2^m`. Its linked slots
/// are subcubes on the low `e` digits; its one high digit list is the `m` copy digits, all free,
/// then the region's index fixed, with the ops of `c0`'s digits `m .. log_copies` prefixed to the
/// first index digit and those of `lo`'s digits `e .. lb` to the first high digit: the ops of
/// position `2^lb (c0 + c) + lo + u`'s digits, lowest first. The layout commits exactly the
/// shape's `n` copies.
pub fn chain_term<S: Scalar>(shape: &ParityShape, layout: &InputLayout, betas: &[u128], gamma: &[S]) -> ChainTerm<S> {
    assert_eq!(layout.copies, shape.n, "the layout commits the linked copies");
    let lb = shape.log_block;
    let op = |d: usize| if d < 7 { LiftOp::Shift(d as u32) } else { LiftOp::Mul(betas[d - 6]) };
    let cols0 = columns(betas[0]);
    let row: Vec<S> = (0..128)
        .map(|a| {
            let mut m = cols0[a];
            let mut acc = S::ZERO;
            while m != 0 {
                acc += gamma[m.trailing_zeros() as usize];
                m &= m - 1;
            }
            acc
        })
        .collect();
    let lc = layout.log_copies;
    let mut blocks = Vec::new();
    for r in &layout.regions {
        let e = r.log_size;
        let (a, b) = (shape.link_start.max(r.lo), shape.link_end.min(r.lo + (1usize << e)));
        if a >= b {
            continue;
        }
        let low: Vec<Vec<Digit>> = dyadic(a - r.lo, b - r.lo).into_iter().map(|(v, f)| cube_digits(v, f, e, op)).collect();
        let m = r.log_group;
        let above = e + m;
        let base_hi = r.base >> above;
        let mut index: Vec<Digit> = (0..layout.log_len - above).map(|t| Digit::Fixed((base_hi >> t) & 1 == 1, vec![])).collect();
        prefix(&mut index, (m..lc).filter(|&t| (r.c0 >> t) & 1 == 1).map(|t| op(lb + t)).collect());
        let mut high = cube_digits(0, m, m, |t| op(lb + t));
        high.extend(index);
        prefix(&mut high, (e..lb).filter(|&d| (r.lo >> d) & 1 == 1).map(op).collect());
        blocks.push(ChainBlock { low, high: vec![high] });
    }
    ChainTerm { row, blocks }
}

/// The parity link's part of a linked proof: the sums `S_c`, repetition after repetition.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParityLinkProof {
    pub sums: Vec<u128>,
}

impl ParityLinkProof {
    pub fn to_bytes(&self) -> Vec<u8> {
        self.sums.iter().flat_map(|s| s.to_le_bytes()).collect()
    }

    pub fn read_bytes(input: &[u8], shape: &ParityShape) -> Option<Self> {
        (input.len() == 16 * shape.mac_bits())
            .then(|| Self { sums: input.chunks_exact(16).map(|c| u128::from_le_bytes(c.try_into().unwrap())).collect() })
    }

    /// The MACs the sums give: bit `c` of `MAC_r` is the parity of `S_{128 r + c}`.
    pub fn macs(&self) -> Vec<u128> {
        self.sums.chunks(128).map(|ch| ch.iter().enumerate().fold(0u128, |m, (c, &s)| m | ((s & 1) << c))).collect()
    }
}

/// The prover's sums for every repetition.
pub fn prove_sums(betas: &[Vec<u128>], blocks: &[u128]) -> ParityLinkProof {
    ParityLinkProof { sums: betas.iter().flat_map(|b| parity_sums(b, blocks)).collect() }
}

/// The verifier's checks of the revealed sums: one per MAC bit, each at most [`sum_bound`], and
/// their parities the MACs `macs` the other prover's verifier holds.
pub fn check_sums(shape: &ParityShape, proof: &ParityLinkProof, macs: &[u128]) -> Result<(), MacLinkError> {
    let bound = sum_bound(shape.k);
    if proof.sums.len() != shape.mac_bits() || macs.len() != shape.reps {
        return Err(MacLinkError::Shape);
    }
    if proof.sums.iter().any(|&s| s > bound) || proof.macs() != macs {
        return Err(MacLinkError::MacMismatch);
    }
    Ok(())
}

/// Absorb the sums.
pub fn absorb_sums(t: &mut Transcript, proof: &ParityLinkProof) {
    t.absorb(b"parity sums", &proof.to_bytes());
}

fn from_u128<S: Scalar>(v: u128) -> S {
    let lo = S::from_base(<S::Base as PrimeField>::from_u64(v as u64));
    let hi = S::from_base(<S::Base as PrimeField>::from_u64((v >> 64) as u64));
    lo + hi * S::from_base(<S::Base as PrimeField>::from_u64(1 << 32)).square()
}

/// `γ` (after the sums) and the claim `⟨W, V_D⟩ = Σ_c γ_c S_c` for `V_D`'s opening, `W` the
/// repetitions' chain terms under `γ`.
pub fn claim<S: Scalar>(shape: &ParityShape, layout: &InputLayout, betas: &[Vec<u128>], proof: &ParityLinkProof, t: &mut Transcript) -> (LinearForm<S>, S) {
    let gamma: Vec<S> = (0..shape.mac_bits()).map(|_| S::sample_transcript(t)).collect();
    let mut form = LinearForm::new(layout.log_len);
    for (r, b) in betas.iter().enumerate() {
        form.add_chain(chain_term(shape, layout, b, &gamma[128 * r..128 * (r + 1)]));
    }
    let value = gamma.iter().zip(&proof.sums).fold(S::ZERO, |acc, (&g, &s)| acc + g * from_u128::<S>(s));
    (form, value)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::domain::fold_scalar_in_place;
    use dsig_field::rng::XofRng;
    use crate::fields::{FpSecp256k1, FpSecp256k1Ext2};

    /// The MAC's bits are the parities of the lifted sums, for a sparse random string.
    #[test]
    fn parity_sums_are_the_mac_bits() {
        let mut rng = XofRng::from_seed([0x31; 32]);
        for k in [0usize, 1, 3, 6] {
            let betas = &challenges(b"seed", 1, k)[0];
            let blocks: Vec<u128> = (0..1usize << k).map(|_| u128::from_le_bytes(core::array::from_fn(|_| rng.next_u64() as u8))).collect();
            let m = mac(betas, &blocks);
            let s = parity_sums(betas, &blocks);
            let bound = sum_bound(k);
            for c in 0..128 {
                assert_eq!((s[c] & 1) == 1, (m >> c) & 1 == 1, "k {k} bit {c}");
                assert!(s[c] <= bound);
            }
        }
    }

    /// The chain term's materialized weights against the lift computed position by position, and
    /// its fold against folding the materialized weights, on small layouts of `n` committed copies
    /// (`n` not a power of two, so the copies fall in groups of several sizes).
    fn chain_matches<S: Scalar<Base = FpSecp256k1>>() {
        // (in_size, log_block, log_copies, n, log_len, link_start, link_count)
        for (in_size, lb, lc, n, l, ls, lcount) in
            [(300, 9, 2, 3, 13, 5, 265), (300, 9, 3, 7, 13, 0, 300), (77, 7, 3, 5, 10, 1, 70), (100, 7, 4, 11, 11, 3, 97)]
        {
            chain_matches_on::<S>(InputLayout::new(in_size, lb, lc, n, l).unwrap(), ParityShape::new(CircleP256Profile::Everyday80, lb, lc, n, ls, lcount).unwrap());
        }
    }

    fn chain_matches_on<S: Scalar<Base = FpSecp256k1>>(layout: InputLayout, shape: ParityShape) {
        let mut rng = XofRng::from_seed([0x52; 32]);
        let betas = challenges(b"chain", 1, shape.k);
        let gamma: Vec<S> = (0..128).map(|_| S::sample_rng(&mut rng)).collect();
        let term = chain_term(&shape, &layout, &betas[0], &gamma);
        let mut form = LinearForm::<S>::new(layout.log_len);
        form.add_chain(term);
        let w = form.materialize();
        // Position by position: W at copy c's slot s is γ · Ã(p).
        let mut want = vec![S::ZERO; 1usize << layout.log_len];
        for c in 0..shape.n {
            for s in shape.link_start..shape.link_end {
                let p = (c << shape.log_block) + s;
                let mut blocks = vec![0u128; 1usize << shape.k];
                blocks[p >> 7] = 1u128 << (p & 127);
                let lifted = parity_sums(&betas[0], &blocks);
                let mut acc = S::ZERO;
                for (cc, &v) in lifted.iter().enumerate() {
                    acc += gamma[cc] * S::from_base(FpSecp256k1::from_u64(v as u64));
                }
                want[layout.slot(c, s)] = acc;
            }
        }
        assert_eq!(w, want);
        for big_m in [0usize, 3, 9, 11, layout.log_len - 3, layout.log_len].into_iter().filter(|&m| m <= layout.log_len) {
            let rs: Vec<S> = (0..big_m).map(|_| S::sample_rng(&mut rng)).collect();
            let mut dense = w.clone();
            for &r in &rs {
                fold_scalar_in_place(&mut dense, r);
            }
            assert_eq!(form.fold_eval(&rs), dense, "M = {big_m}");
        }
    }

    /// `gf128_mul` is the product of `Dsig.BinField.GF2_128` on the words of its `gmul_kat`, and
    /// `z^127 · z` reduces to `z^7 + z^2 + z + 1`.
    #[test]
    fn gf128_mul_matches_the_lean_product() {
        assert_eq!(gf128_mul(0x0123456789abcdef0fedcba987654321, 0xdeadbeefcafebabe1122334455667788), 111154965883873792892834604977040492515);
        assert_eq!(gf128_mul(1 << 127, 2), 0x87);
    }

    #[test]
    fn chain_term_materializes_the_lift_and_folds_in_closed_form() {
        chain_matches::<FpSecp256k1>();
        chain_matches::<FpSecp256k1Ext2>();
    }
}
