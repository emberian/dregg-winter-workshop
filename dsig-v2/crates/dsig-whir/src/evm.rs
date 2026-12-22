//! WHIR for an EVM verifier: the [`Keccak256`] hash mode, a Keccak-256 Fiat–Shamir channel
//! ([`KeccakChannel`]), the deployed schedules ([`EvmTier`], [`EvmProfile`]) and the calldata
//! layout ([`encode_calldata`], [`decode_calldata`]).
//!
//! Everything here is chosen so the verifier runs on the `KECCAK256` opcode over bytes it reads
//! from calldata as they are: every 64-bit word the transcript absorbs is 8 big-endian bytes (an
//! `Ext5` is its five limbs in order, 40 bytes), which is also how the calldata carries field
//! elements, so an absorb is a `CALLDATACOPY` and one hash.
//!
//! # The channel
//!
//! The state is one 32-byte value `h`:
//!
//! * start: `h = keccak256("dsig-whir/keccak256-channel/v1" || protocol)`;
//! * absorb `(label, data)`: `h = keccak256(h || label32 || data)`, where `label32` is the label
//!   left-aligned in a 32-byte word (labels are under 32 bytes, without zero bytes);
//! * draw a word: when no squeezed word is left, `h = keccak256(h)` and its four 8-byte big-endian
//!   words are the next four draws. An absorb discards unread words.
//!
//! Each step hashes the whole history through `h`, and the three input lengths keep the step kinds
//! apart (an absorb hashes at least 64 bytes, a squeeze exactly 32).
//!
//! A protocol that expands a drawn seed into public randomness (`FastBool`'s ternary cores) asks the
//! channel how ([`WordChannel::seed_expansion`]); this one answers
//! [`SeedExpansion::Keccak256`], block `i` of seed `s` being `keccak256(s || i)`.
//!
//! # Calldata
//!
//! `statement || body`, every integer big-endian:
//!
//! ```text
//! statement = root (32) || [tree_nonce (32), zero knowledge] || nclaims (u32)
//!             || nclaims x (z: num_vars x 40 || value: 40)
//! body      = ood (ood0 x 40)
//!             for each round i:
//!               sumcheck (fold_vars x 80: c0 || c2)
//!               [mask_claim (40), zero knowledge, round 0]
//!               i < last:  next_root (32) || next_ood (ood_next x 40)
//!               i = last:  final_poly (final_dim x 40)
//!               nonce (8, when the schedule grinds)
//!               nq (u16) || nsib (u16)
//!               leaves: nq x (round 0: [salt (32)] || 2^fold_vars x 8 || [mask value (40)];
//!                             later: 2^fold_vars x 40)
//!               siblings: nsib x 32
//! ```
//!
//! A zero-knowledge round-0 leaf is laid out `salt || values || mask`, so its digest
//! `keccak256(tree_nonce || salt || values || mask)` is the tree nonce followed by the leaf's bytes
//! as they stand in calldata.
//!
//! `nq` is the number of distinct queried leaves and `nsib` the multi-opening's sibling count:
//! both follow from the transcript, so a verifier that samples the queries checks them; they make
//! the layout decodable without replaying the transcript. The statement's hash is the
//! `statementsRoot` an on-chain caller pins, and `keccak256(descriptor)` (the parameters with this
//! mode's tag, [`WhirParams::descriptor_for`]) is the verifying key digest.

use dsig_field::keccak::keccak256;
use dsig_field::transcript::SeedExpansion;
use dsig_field::{Ext5, Fp, WordChannel, par};

use crate::merkle::{Digest32, Keccak256, ext5_be, fp_be};
use crate::params::WhirParams;
use crate::proof::{Commitment, Opening, RoundProof, WhirError, WhirProof};
use crate::schedule::{Config, DEFAULT_FOLD, LOG_QUERY_BUDGET, Regime, ScheduleError, qrom_bits};

/// Domain of [`KeccakChannel`]'s starting state.
pub const CHANNEL_DOMAIN: &[u8] = b"dsig-whir/keccak256-channel/v1";
/// The protocol label of EVM-verified WHIR openings.
pub const EVM_PROTOCOL: &[u8] = b"dsig-whir/evm";

/// The Keccak-256 Fiat–Shamir channel (see the module docs).
#[derive(Clone, Debug)]
pub struct KeccakChannel {
    h: [u8; 32],
    /// Words of `h` already drawn since the last squeeze (`4`: none left).
    used: usize,
    /// `KECCAK256` evaluations so far (absorbs and squeezes).
    pub hashes: u64,
}

/// `label` left-aligned in a 32-byte word.
pub fn label_word(label: &[u8]) -> [u8; 32] {
    assert!(label.len() < 32 && !label.contains(&0), "a channel label is under 32 nonzero bytes");
    let mut w = [0u8; 32];
    w[..label.len()].copy_from_slice(label);
    w
}

impl KeccakChannel {
    pub fn new(protocol: &[u8]) -> Self {
        let mut buf = CHANNEL_DOMAIN.to_vec();
        buf.extend_from_slice(protocol);
        Self { h: keccak256(&buf), used: 4, hashes: 1 }
    }

    /// The channel of EVM-verified openings ([`EVM_PROTOCOL`]).
    pub fn evm() -> Self {
        Self::new(EVM_PROTOCOL)
    }

    /// The current state `h`.
    pub fn state(&self) -> [u8; 32] {
        self.h
    }

    pub fn absorb(&mut self, label: &[u8], data: &[u8]) {
        let mut buf = Vec::with_capacity(64 + data.len());
        buf.extend_from_slice(&self.h);
        buf.extend_from_slice(&label_word(label));
        buf.extend_from_slice(data);
        self.h = keccak256(&buf);
        self.used = 4;
        self.hashes += 1;
    }

    fn next_word(&mut self) -> u64 {
        if self.used == 4 {
            self.h = keccak256(&self.h);
            self.used = 0;
            self.hashes += 1;
        }
        let w = u64::from_be_bytes(self.h[8 * self.used..8 * self.used + 8].try_into().unwrap());
        self.used += 1;
        w
    }

    /// Whether nonce `n` passes `bits` bits of proof of work from state `h` under `label`.
    fn pow_passes(h: &[u8; 32], label: &[u8; 32], n: u64, mask: u64) -> bool {
        let mut buf = [0u8; 72];
        buf[..32].copy_from_slice(h);
        buf[32..64].copy_from_slice(label);
        buf[64..].copy_from_slice(&n.to_be_bytes());
        let after = keccak256(&buf);
        let block = keccak256(&after);
        u64::from_be_bytes(block[..8].try_into().unwrap()) & mask == 0
    }
}

impl WordChannel for KeccakChannel {
    fn absorb_words(&mut self, label: &[u8], words: &[u64]) {
        let data: Vec<u8> = words.iter().flat_map(|w| w.to_be_bytes()).collect();
        self.absorb(label, &data);
    }

    fn absorb_bytes(&mut self, label: &[u8], bytes: &[u8]) {
        self.absorb(label, bytes);
    }

    fn draw_word(&mut self) -> u64 {
        self.next_word()
    }

    fn seed_expansion(&self) -> SeedExpansion {
        SeedExpansion::Keccak256
    }

    fn find_pow_nonce(&self, label: &[u8], bits: u32, workers_override: Option<usize>) -> u64 {
        assert!((1..=63).contains(&bits));
        let mask = (1u64 << bits) - 1;
        let lw = label_word(label);
        let h = self.h;
        let workers = workers_override.unwrap_or_else(par::threads).max(1);
        const CHUNK: u64 = 1 << 12;
        let best = std::sync::atomic::AtomicU64::new(u64::MAX);
        let search = |j: usize| {
            let mut c = j as u64;
            while c * CHUNK < best.load(std::sync::atomic::Ordering::Relaxed) {
                for n in c * CHUNK..(c + 1) * CHUNK {
                    if Self::pow_passes(&h, &lw, n, mask) {
                        best.fetch_min(n, std::sync::atomic::Ordering::Relaxed);
                        return;
                    }
                }
                c += workers as u64;
            }
        };
        if workers == 1 {
            search(0);
        } else if workers <= par::threads() {
            par::for_each_worker(workers, search);
        } else {
            std::thread::scope(|sc| {
                for j in 0..workers {
                    sc.spawn(move || search(j));
                }
            });
        }
        best.into_inner()
    }

}

/// A deployed security level of an EVM-verified opening. The RBR figure is the round-by-round
/// soundness error `eps_RBR <= 2^-bits` of the schedule ([`crate::schedule`]), the notion
/// "`k`-bit" FRI and STARK deployments quote; a classical adversary making `2^t` hash queries
/// succeeds with probability up to `2^(t - bits)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum EvmTier {
    /// `eps_RBR <= 2^-106`, `[DKT26]` linear-`n` Johnson proximity, 22 bits of proof of work.
    Johnson106,
    /// `eps_RBR <= 2^-128`, `[DKT26]` linear-`n` Johnson proximity, 20 bits of proof of work.
    Johnson128,
    /// The `Everyday80` target (`>= 80` `[CDHZ25]` QROM bits at `2^40` queries, `eps_RBR <=
    /// 2^-168.35`) at the unique-decoding radius, 20 bits of proof of work.
    Unique80,
    /// `>= 128` `[CDHZ25]` QROM bits at `2^64` queries (`eps_RBR <= 2^-264.35`), `[DKT26]`
    /// Johnson proximity, 20 bits of proof of work.
    Qrom128,
}

impl EvmTier {
    pub const ALL: [EvmTier; 4] = [EvmTier::Johnson106, EvmTier::Johnson128, EvmTier::Unique80, EvmTier::Qrom128];

    pub const fn name(self) -> &'static str {
        match self {
            EvmTier::Johnson106 => "Johnson106",
            EvmTier::Johnson128 => "Johnson128",
            EvmTier::Unique80 => "Unique80",
            EvmTier::Qrom128 => "Qrom128",
        }
    }

    pub const fn regime(self) -> Regime {
        match self {
            EvmTier::Unique80 => Regime::UniqueDecoding,
            _ => Regime::JohnsonLinear,
        }
    }

    pub const fn grind_bits(self) -> usize {
        match self {
            EvmTier::Johnson106 => 22,
            _ => 20,
        }
    }

    /// The `Config::target_bits` (QROM bits at `2^64` queries) whose RBR floor is the tier's: for
    /// the RBR tiers this is the QROM level that floor gives, negative because `2^64` quantum
    /// queries break them.
    pub fn config_target_bits(self) -> f64 {
        match self {
            EvmTier::Johnson106 => qrom_bits(106.0, 0, LOG_QUERY_BUDGET),
            EvmTier::Johnson128 => qrom_bits(128.0, 0, LOG_QUERY_BUDGET),
            EvmTier::Unique80 => crate::SecurityTier::Everyday80.config_target_bits(),
            EvmTier::Qrom128 => crate::schedule::DEFAULT_TARGET_BITS,
        }
    }
}

/// A tier at a size: `(tier, num_vars, zero knowledge, log_domains, folds)`, found by
/// `examples/evm_plan_search.rs` (the cheapest schedule under its EVM gas model among folds
/// `1..=8`, at most six rounds, initial rates down to `2^-9` and adaptive domains, restricted to
/// the fold sizes the EVM verifier has kernels for: `4, 5` in round 0, `2, 3` later).
pub const EVM_PLANS: &[(EvmTier, usize, bool, &[usize], &[usize])] = &[
    (EvmTier::Johnson106, 16, false, &[25, 24, 23], &[5, 3, 3]),
    (EvmTier::Johnson128, 16, false, &[25, 24, 23], &[5, 3, 3]),
    (EvmTier::Unique80, 16, false, &[22, 17, 14], &[5, 3, 3]),
    (EvmTier::Qrom128, 16, false, &[23, 22, 21, 20], &[4, 3, 2, 3]),
    (EvmTier::Johnson106, 20, false, &[28, 27, 26, 25, 24], &[4, 3, 3, 3, 3]),
    (EvmTier::Johnson128, 20, false, &[28, 27, 26, 25, 24], &[4, 3, 3, 3, 3]),
    (EvmTier::Johnson106, 16, true, &[25, 24, 23, 22], &[5, 3, 3, 2]),
    (EvmTier::Johnson128, 16, true, &[25, 24, 23, 22], &[5, 3, 3, 2]),
];

/// A deployed EVM schedule.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct EvmProfile {
    pub tier: EvmTier,
    pub num_vars: usize,
    /// Honest-verifier zero knowledge ([`crate::zk`]): blinded oracle, mask line, salted leaves.
    pub zk: bool,
}

impl EvmProfile {
    pub fn all() -> impl Iterator<Item = EvmProfile> {
        EVM_PLANS.iter().map(|&(tier, num_vars, zk, _, _)| EvmProfile { tier, num_vars, zk })
    }

    pub fn name(&self) -> String {
        format!("n{}_{}{}", self.num_vars, self.tier.name().to_lowercase(), if self.zk { "_zk" } else { "" })
    }

    /// The pinned plan, `None` for a size without one.
    pub fn plan(&self) -> Option<(&'static [usize], &'static [usize])> {
        EVM_PLANS
            .iter()
            .find(|(t, n, zk, _, _)| *t == self.tier && *n == self.num_vars && *zk == self.zk)
            .map(|&(_, _, _, lds, folds)| (lds, folds))
    }

    pub fn config(&self) -> Config {
        Config {
            num_vars: self.num_vars,
            fold: DEFAULT_FOLD,
            regime: self.tier.regime(),
            target_bits: self.tier.config_target_bits(),
            zk: self.zk,
        }
    }

    /// The schedule, recomputed (and checked against its target) by the calculator.
    pub fn params(&self) -> Result<WhirParams, ScheduleError> {
        let (lds, folds) = self.plan().ok_or(ScheduleError::Size)?;
        WhirParams::with_plan_domains_grinding(self.config(), lds.to_vec(), folds.to_vec(), self.tier.grind_bits())
    }
}

/// `keccak256` of the parameters with the [`Keccak256`] tag: the verifying key digest.
pub fn vk_digest(params: &WhirParams) -> [u8; 32] {
    keccak256(&params.descriptor_for::<Keccak256>())
}

/// The channel state after the parameters are absorbed, the first thing [`crate::verify`] does:
/// a constant of the schedule.
pub fn channel_after_params(params: &WhirParams) -> [u8; 32] {
    let mut t = KeccakChannel::evm();
    t.absorb(b"whir/params", &params.descriptor_for::<Keccak256>());
    t.state()
}

/// The statement bytes: `root || [tree_nonce] || nclaims || claims`.
pub fn encode_statement(commitment: &Commitment<Keccak256>, claims: &[(Vec<Ext5>, Ext5)]) -> Vec<u8> {
    let mut out = commitment.root.to_vec();
    if let Some(n) = &commitment.tree_nonce {
        out.extend_from_slice(n);
    }
    out.extend_from_slice(&u32::try_from(claims.len()).expect("claims").to_be_bytes());
    for (z, v) in claims {
        z.iter().for_each(|x| out.extend_from_slice(&ext5_be(*x)));
        out.extend_from_slice(&ext5_be(*v));
    }
    out
}

/// `keccak256(statement)`.
pub fn statements_root(commitment: &Commitment<Keccak256>, claims: &[(Vec<Ext5>, Ext5)]) -> [u8; 32] {
    keccak256(&encode_statement(commitment, claims))
}

fn put_exts(out: &mut Vec<u8>, xs: &[Ext5]) {
    xs.iter().for_each(|x| out.extend_from_slice(&ext5_be(*x)));
}

/// The calldata `statement || body` of an opening (see the module docs).
pub fn encode_calldata(
    params: &WhirParams,
    commitment: &Commitment<Keccak256>,
    claims: &[(Vec<Ext5>, Ext5)],
    proof: &WhirProof<Keccak256>,
) -> Vec<u8> {
    assert_eq!(params.zk(), commitment.tree_nonce.is_some(), "the commitment's nonce matches the schedule");
    let s = &params.schedule;
    let last = s.rounds.len() - 1;
    let mut out = encode_statement(commitment, claims);
    put_exts(&mut out, &proof.ood);
    for (i, (spec, rp)) in s.rounds.iter().zip(&proof.rounds).enumerate() {
        for [c0, c2] in &rp.sumcheck {
            put_exts(&mut out, &[*c0, *c2]);
        }
        if let Some(mu) = rp.mask_claim {
            put_exts(&mut out, &[mu]);
        }
        if i < last {
            out.extend_from_slice(&rp.next_root.expect("a next root"));
            put_exts(&mut out, &rp.next_ood);
        } else {
            put_exts(&mut out, &proof.final_poly);
        }
        if let Some(n) = proof.pow_nonces.get(i) {
            out.extend_from_slice(&n.to_be_bytes());
        }
        let width = 1usize << spec.fold_vars;
        let o = &rp.opening;
        let nq = if i == 0 { o.base.len() / width } else { o.ext.len() / width };
        out.extend_from_slice(&u16::try_from(nq).expect("queries").to_be_bytes());
        out.extend_from_slice(&u16::try_from(o.siblings.len()).expect("siblings").to_be_bytes());
        if i == 0 && params.zk() {
            for k in 0..nq {
                out.extend_from_slice(&o.salts[k]);
                o.base[k * width..(k + 1) * width].iter().for_each(|x| out.extend_from_slice(&fp_be(*x)));
                put_exts(&mut out, &o.ext[k..k + 1]);
            }
        } else {
            o.base.iter().for_each(|x| out.extend_from_slice(&fp_be(*x)));
            put_exts(&mut out, &o.ext);
        }
        o.siblings.iter().for_each(|d| out.extend_from_slice(d));
    }
    out
}

struct Cursor<'a>(&'a [u8]);

impl<'a> Cursor<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], WhirError> {
        if self.0.len() < n {
            return Err(WhirError::Encoding);
        }
        let (a, b) = self.0.split_at(n);
        self.0 = b;
        Ok(a)
    }
    fn u64(&mut self) -> Result<u64, WhirError> {
        Ok(u64::from_be_bytes(self.take(8)?.try_into().unwrap()))
    }
    fn fp(&mut self) -> Result<Fp, WhirError> {
        Fp::from_canonical(self.u64()?).ok_or(WhirError::Encoding)
    }
    fn ext(&mut self) -> Result<Ext5, WhirError> {
        Ok(Ext5([self.fp()?, self.fp()?, self.fp()?, self.fp()?, self.fp()?]))
    }
    fn exts(&mut self, n: usize) -> Result<Vec<Ext5>, WhirError> {
        (0..n).map(|_| self.ext()).collect()
    }
    fn digest(&mut self) -> Result<Digest32, WhirError> {
        Ok(self.take(32)?.try_into().unwrap())
    }
    fn u16(&mut self) -> Result<usize, WhirError> {
        Ok(u16::from_be_bytes(self.take(2)?.try_into().unwrap()) as usize)
    }
}

/// The inverse of [`encode_calldata`]; rejects non-canonical limbs, truncation and trailing bytes.
#[allow(clippy::type_complexity)]
pub fn decode_calldata(
    params: &WhirParams,
    bytes: &[u8],
) -> Result<(Commitment<Keccak256>, Vec<(Vec<Ext5>, Ext5)>, WhirProof<Keccak256>), WhirError> {
    let s = &params.schedule;
    let n = params.num_vars();
    let last = s.rounds.len() - 1;
    let mut c = Cursor(bytes);
    let root = c.digest()?;
    let tree_nonce = if params.zk() { Some(c.digest()?) } else { None };
    let nclaims = u32::from_be_bytes(c.take(4)?.try_into().unwrap()) as usize;
    if nclaims > bytes.len() / 40 {
        return Err(WhirError::Encoding);
    }
    let claims = (0..nclaims).map(|_| Ok((c.exts(n)?, c.ext()?))).collect::<Result<Vec<_>, WhirError>>()?;
    let ood = c.exts(s.ood0)?;
    let mut rounds = Vec::with_capacity(s.rounds.len());
    let mut final_poly = Vec::new();
    let mut pow_nonces = Vec::new();
    let grinds = s.rounds[0].grind_bits > 0;
    for (i, spec) in s.rounds.iter().enumerate() {
        let sumcheck = (0..spec.fold_vars).map(|_| Ok([c.ext()?, c.ext()?])).collect::<Result<Vec<_>, WhirError>>()?;
        let mask_claim = if i == 0 && params.zk() { Some(c.ext()?) } else { None };
        let (next_root, next_ood) = if i < last {
            (Some(c.digest()?), c.exts(spec.ood_next)?)
        } else {
            final_poly = c.exts(s.final_dim)?;
            (None, Vec::new())
        };
        if grinds {
            pow_nonces.push(c.u64()?);
        }
        let (nq, nsib) = (c.u16()?, c.u16()?);
        let width = 1usize << spec.fold_vars;
        let mut opening = Opening::<Keccak256>::default();
        if i == 0 && params.zk() {
            for _ in 0..nq {
                opening.salts.push(c.digest()?);
                for _ in 0..width {
                    opening.base.push(c.fp()?);
                }
                opening.ext.push(c.ext()?);
            }
        } else if i == 0 {
            opening.base = (0..nq * width).map(|_| c.fp()).collect::<Result<_, _>>()?;
        } else {
            opening.ext = c.exts(nq * width)?;
        }
        opening.siblings = (0..nsib).map(|_| c.digest()).collect::<Result<_, _>>()?;
        rounds.push(RoundProof { sumcheck, mask_claim, next_root, next_ood, opening });
    }
    if !c.0.is_empty() {
        return Err(WhirError::Encoding);
    }
    Ok((Commitment { root, tree_nonce }, claims, WhirProof { ood, rounds, final_poly, pow_nonces }))
}

/// Byte length of the statement of `nclaims` claims on `num_vars` variables.
pub fn statement_bytes(num_vars: usize, nclaims: usize, zk: bool) -> usize {
    32 + if zk { 32 } else { 0 } + 4 + nclaims * 40 * (num_vars + 1)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::schedule::Schedule;
    use crate::{commit_with, open, verify};
    use dsig_field::poly::mle_eval_base;
    use dsig_field::rng::XofRng;

    type Claims = Vec<(Vec<Ext5>, Ext5)>;

    /// A small Johnson106 schedule (`2^10` variables) with 8 bits of grinding, for tests.
    fn small() -> WhirParams {
        let cfg = Config {
            num_vars: 10,
            fold: DEFAULT_FOLD,
            regime: Regime::JohnsonLinear,
            target_bits: EvmTier::Johnson106.config_target_bits(),
            zk: false,
        };
        WhirParams::with_plan_domains_grinding(cfg, vec![16, 15], vec![4, 3], 8).unwrap()
    }

    fn instance(p: &WhirParams, seed: u8) -> (Commitment<Keccak256>, Claims, WhirProof<Keccak256>) {
        let n = p.num_vars();
        let mut rng = XofRng::from_seed([seed; 32]);
        let evals: Vec<Fp> = (0..1usize << n).map(|_| rng.fp()).collect();
        let (c, st) = commit_with::<Keccak256>(p, &evals, &mut rng);
        let z: Vec<Ext5> = (0..n).map(|_| rng.ext5()).collect();
        let v = mle_eval_base(&evals, &z);
        let claims = vec![(z, v)];
        let proof = open(p, st, &claims, &mut KeccakChannel::evm()).unwrap();
        (c, claims, proof)
    }

    #[test]
    fn channel_matches_its_definition() {
        let mut t = KeccakChannel::new(b"p");
        let mut h = keccak256(b"dsig-whir/keccak256-channel/v1p");
        t.absorb_words(b"lbl", &[1, 2]);
        let mut buf = h.to_vec();
        buf.extend_from_slice(&label_word(b"lbl"));
        buf.extend_from_slice(&1u64.to_be_bytes());
        buf.extend_from_slice(&2u64.to_be_bytes());
        h = keccak256(&buf);
        let block = keccak256(&h);
        for j in 0..4 {
            assert_eq!(t.draw_word(), u64::from_be_bytes(block[8 * j..8 * j + 8].try_into().unwrap()));
        }
        assert_eq!(t.draw_word(), u64::from_be_bytes(keccak256(&block)[..8].try_into().unwrap()));
    }

    #[test]
    fn pow_search_is_the_smallest_passing_nonce() {
        let t = KeccakChannel::new(b"pow");
        let passes = |n: u64| {
            let mut x = t.clone();
            x.absorb_words(b"whir/pow", &[n]);
            x.draw_word() & 0x3ff == 0
        };
        let smallest = (0..).find(|&n| passes(n)).unwrap();
        for w in [1, 3, 8] {
            assert_eq!(t.find_pow_nonce(b"whir/pow", 10, Some(w)), smallest);
        }
    }

    #[test]
    fn keccak_mode_opens_verifies_and_round_trips_calldata() {
        let p = small();
        let (c, claims, proof) = instance(&p, 1);
        assert_eq!(verify(&p, &c, &claims, &proof, &mut KeccakChannel::evm()), Ok(()));
        let bytes = encode_calldata(&p, &c, &claims, &proof);
        let (c2, claims2, proof2) = decode_calldata(&p, &bytes).unwrap();
        assert_eq!((c2, &claims2, &proof2), (c, &claims, &proof));
        assert_eq!(WhirProof::<Keccak256>::decode(&proof.to_bytes()).as_ref(), Ok(&proof));
        assert_eq!(decode_calldata(&p, &bytes[..bytes.len() - 1]).err(), Some(WhirError::Encoding));
        let mut long = bytes.clone();
        long.push(0);
        assert_eq!(decode_calldata(&p, &long).err(), Some(WhirError::Encoding));
        // The last round's leaves travel whole: no pivot recovery in this mode.
        let last = proof.rounds.last().unwrap();
        let spec = p.schedule.rounds.last().unwrap();
        assert_eq!(last.opening.ext.len() % (1 << spec.fold_vars), 0);
    }

    #[test]
    fn keccak_mode_rejects_tampering() {
        let p = small();
        let (c, claims, proof) = instance(&p, 2);
        let check = |c: &Commitment<Keccak256>, cl: &Claims, pr: &WhirProof<Keccak256>| verify(&p, c, cl, pr, &mut KeccakChannel::evm());
        let mut bad = proof.clone();
        bad.rounds[0].opening.siblings[0][0] ^= 1;
        assert_eq!(check(&c, &claims, &bad), Err(WhirError::Merkle { round: 0 }));
        let mut bad = proof.clone();
        bad.pow_nonces[1] ^= 1;
        assert_eq!(check(&c, &claims, &bad), Err(WhirError::ProofOfWork { round: 1 }));
        let mut bad = proof.clone();
        bad.final_poly[0] += Ext5::ONE;
        assert!(check(&c, &claims, &bad).is_err());
        let mut bad_claims = claims.clone();
        bad_claims[0].1 += Ext5::ONE;
        assert!(check(&c, &bad_claims, &proof).is_err());
        let mut bad = proof.clone();
        bad.ood[0] += Ext5::ONE;
        assert!(check(&c, &claims, &bad).is_err());
        let mut bad = proof.clone();
        bad.rounds[1].opening.ext[3] += Ext5::ONE;
        assert_eq!(check(&c, &claims, &bad), Err(WhirError::Merkle { round: 1 }));
        // A TurboSHAKE transcript of the same schedule does not verify a Keccak proof.
        assert!(verify(&p, &c, &claims, &proof, &mut dsig_field::Transcript::new(b"dsig-whir/evm")).is_err());
    }

    fn small_zk() -> WhirParams {
        let cfg = Config {
            num_vars: 10,
            fold: DEFAULT_FOLD,
            regime: Regime::JohnsonLinear,
            target_bits: EvmTier::Johnson106.config_target_bits(),
            zk: true,
        };
        WhirParams::with_plan_domains_grinding(cfg, vec![16, 15], vec![4, 3], 8).unwrap()
    }

    #[test]
    fn zero_knowledge_openings_round_trip_calldata_and_reject_tampering() {
        let p = small_zk();
        let (c, claims, proof) = instance(&p, 5);
        assert!(c.tree_nonce.is_some() && proof.rounds[0].mask_claim.is_some());
        assert_eq!(verify(&p, &c, &claims, &proof, &mut KeccakChannel::evm()), Ok(()));
        let bytes = encode_calldata(&p, &c, &claims, &proof);
        let (c2, claims2, proof2) = decode_calldata(&p, &bytes).unwrap();
        assert_eq!((c2, &claims2, &proof2), (c, &claims, &proof));
        let check = |c: &Commitment<Keccak256>, pr: &WhirProof<Keccak256>| verify(&p, c, &claims, pr, &mut KeccakChannel::evm());
        let mut bad = proof.clone();
        bad.rounds[0].opening.salts[0][5] ^= 1;
        assert_eq!(check(&c, &bad), Err(WhirError::Merkle { round: 0 }));
        let mut bad = proof.clone();
        bad.rounds[0].opening.ext[0] += Ext5::ONE;
        assert_eq!(check(&c, &bad), Err(WhirError::Merkle { round: 0 }));
        let mut bad = proof.clone();
        *bad.rounds[0].mask_claim.as_mut().unwrap() += Ext5::ONE;
        assert!(check(&c, &bad).is_err());
        let mut bad_c = c;
        bad_c.tree_nonce.as_mut().unwrap()[0] ^= 1;
        assert!(check(&bad_c, &proof).is_err());
    }

    #[test]
    fn default_mode_descriptor_is_unchanged_and_keccak_is_tagged() {
        let p = small();
        assert_eq!(p.descriptor_for::<crate::TurboShake400>(), p.descriptor());
        assert_ne!(p.descriptor_for::<Keccak256>(), p.descriptor());
    }

    #[test]
    fn every_profile_schedule_meets_its_tier() {
        for prof in EvmProfile::all() {
            let p = prof.params().unwrap_or_else(|e| panic!("{}: {e:?}", prof.name()));
            let s: &Schedule = &p.schedule;
            let floor = match prof.tier {
                EvmTier::Johnson106 => 106.0,
                EvmTier::Johnson128 => 128.0,
                EvmTier::Unique80 => 168.35,
                EvmTier::Qrom128 => 264.35,
            };
            assert!(s.rbr_bits >= floor - 1e-9, "{}: rbr {} < {floor}", prof.name(), s.rbr_bits);
            assert!(s.rounds.iter().all(|r| r.grind_bits == prof.tier.grind_bits()));
            assert_eq!(s.config.regime, prof.tier.regime());
        }
    }
}
