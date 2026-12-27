// SPDX-License-Identifier: AGPL-3.0-or-later
//! The relation a reader proves about its request, and the public inputs
//! of that proof, computed the same way by the reader and by a seat.
//!
//! The reader knows a seed and ternary `r`, `e` with `B = A r + e + H(seed)`
//! modulo 2^64. It commits to them and to the carries `T` of
//! `B - M r - (H + e) = 2^64 T`, where `M` is the integer matrix of `A`
//! with centred coefficients. One challenge `lambda` in [0, 2^128)^3072 is
//! drawn from the commitment, and the relation is the single equation
//! `sum_i lambda_i (w0_i + 2^64 T'_i) + sum_j mu_j r_j = rho` modulo 2^192
//! with `mu = M^T lambda` and `rho = sum_i lambda_i (B_i + 2^64 * 128)`.
//! A commitment whose values miss the request modulo 2^64 in some
//! coordinate satisfies it for at most one value of that coordinate's
//! challenge.
//!
//! The proof of the relation is one circuit,
//! `Dreggference.ToprfRequest.toprfRequestCircuit`, whose public words are
//! [`RequestPublic::words`] and whose soundness theorem
//! (`toprfRequestCircuit_sound`) states the relation that
//! [`RequestPublic::holds`] evaluates.
use super::*;
use dsig_binfield::{BinZkProfile, Destination};
use dsig_realcrypto::sha256::sha256;
use dsig_slab::slab_circuit::{prove_slab_circuit, verify_slab_circuit, LoadedSlabCircuit, SlabCircuitProof};
use std::sync::OnceLock;

const CODE_BITS: usize = 4;
const CARRY_OFFSET: i128 = 128;
/// Sixteen bytes, so that the data that follows starts on a word.
const COMMIT_TAG: &[u8; 16] = b"DRGTOPRF/CMT/v4\0";

const CIRCUIT: &[u8] = include_bytes!("../../../artifacts/toprf_request_v4.slbc");
#[cfg(test)]
const EMITTED_RUN: &[u8] = include_bytes!("../../../artifacts/toprf_request_v4.slrn");
const CIRCUIT_SHA: [u8; 32] = [
    0x23, 0x0d, 0x81, 0x5a, 0x07, 0x29, 0xc2, 0xf8, 0x66, 0x55, 0x91, 0x5a, 0x2b, 0xa3, 0xf9, 0x2e, 0xa0,
    0x42, 0x26, 0xd4, 0x24, 0x26, 0xd1, 0x14, 0x59, 0xf2, 0xc1, 0xbd, 0x18, 0xe4, 0xc5, 0x3b,
];
const RUN_SHA: [u8; 32] = [
    0x54, 0x12, 0x98, 0x16, 0x5a, 0x13, 0x88, 0x84, 0xd9, 0x9e, 0x06, 0x3c, 0x48, 0xa1, 0xec, 0xb7, 0x88,
    0x3a, 0xf0, 0x31, 0xd3, 0xcf, 0x2d, 0x2f, 0xe8, 0x95, 0x70, 0xd6, 0x65, 0xd7, 0x91, 0xc6,
];
/// Words, AND rows (1,467 of their own and 127,693 in blocks), multiplication rows of the circuit.
const CIRCUIT_COUNTS: (usize, usize, usize, usize, usize) = (169_100, 129_160, 4 * DIM, 0, 0);
const BAD_PROOF: ToprfError = ToprfError::InvalidBlindRequest("request proof rejected");

/// Build the deterministic SLRN v1 witness-order bytes for `toprf_request_v4` (`issuance = false`)
/// or `toprf_issue_v4` (`issuance = true`), matching Lean `EmitToprfRequest` bit-for-bit without
/// embedding two ~3 MiB uncompressed `u32` schedules in `names.wasm`. Verified against `RUN_SHA`.
pub(super) fn build_slrn(n: usize, issuance: bool) -> Vec<u8> {
    let pub_n = 7 + 5 * n;
    let bk_base = pub_n + 4 + 2 * n;
    let n_h = (n + 16) / 17;
    let cmt_len = 6 + n / 16 + n / 8;
    let n_c = cmt_len / 17 + 1;
    let n_slots = n_h + n_c;
    let pk_base = bk_base + 325 * n_slots;
    let lc_base = pk_base + n / 16 + n / 8;
    let fin_base = lc_base + 25 * n + 6;
    let num_w = fin_base + 3;
    let slot = |base: usize, s: usize| base + 325 * s;
    let win = |i: usize, q: usize| lc_base + 25 * i + q;
    let c_slot = |m: usize| slot(bk_base, n_h + m);

    let mut inputs: Vec<u32> = (0..bk_base as u32).collect();
    if issuance {
        inputs.extend((0..72u32).map(|k| num_w as u32 + k));
        inputs.extend((0..DEGREE).map(|i| win(DIM + i, 6) as u32));
    }
    let mut out = Vec::with_capacity(if issuance { 3_180_620 } else { 2_817_244 });
    out.extend_from_slice(b"SLRN");
    out.extend_from_slice(&1u32.to_le_bytes());
    out.extend_from_slice(&(inputs.len() as u32).to_le_bytes());
    for (idx, w) in inputs.into_iter().enumerate() {
        out.extend_from_slice(&w.to_le_bytes());
        out.extend_from_slice(&(idx as u32).to_le_bytes());
    }
    let count_pos = out.len();
    out.extend_from_slice(&0u32.to_le_bytes());
    let mut n_defs = 0u32;
    let mut push = |xs: &[usize]| {
        for &x in xs {
            out.extend_from_slice(&(x as u32).to_le_bytes());
        }
        n_defs += 1;
    };
    for j in 0..n_h {
        let b = slot(bk_base, j);
        for l in 0..25 {
            push(&[3, b + l, 1, j, l]);
        }
        for r in 0..300 {
            push(&[3, b + 25 + r, 0, j, r]);
        }
    }
    for k in 0..n / 16 {
        push(&[0, pk_base + k, k]);
    }
    for k in 0..n / 8 {
        push(&[0, pk_base + n / 16 + k, n / 16 + k]);
    }
    for m in 0..n_c {
        let b = c_slot(m);
        for j in 0..25 {
            push(&[0, b + j, n / 16 + n / 8 + 25 * m + j]);
        }
        for r in 0..300 {
            push(&[3, b + 25 + r, 0, n_h + m, r]);
        }
    }
    for q in 0..6 {
        push(&[0, win(0, q), n / 16 + n / 8 + 25 * n_c + q]);
    }
    const COORD_DSTS: [usize; 16] = [15, 16, 17, 18, 25, 19, 20, 21, 26, 22, 23, 24, 27, 28, 29, 30];
    for i in 0..n {
        if !(issuance && win(i, 6) >= win(DIM, 6)) {
            push(&[13, win(i, 6), 3 + i % 17, i / 17, 0]);
        }
        for k in 0..4 {
            push(&[5, win(i, 7 + 2 * k), win(i, 8 + 2 * k), 4 * i + k]);
        }
        for (idx, dst_q) in COORD_DSTS.into_iter().enumerate() {
            push(&[3, win(i, dst_q), 2, i, 2 + idx]);
        }
    }
    for k in 0..3 {
        push(&[2, fin_base + k, n / 16 + n / 8 + 25 * n_c + 6 + k]);
    }
    if issuance {
        let cmp0 = num_w + 8 + 1 + 63;
        let bank = cmp0 + 63 * 7 + 256 * 2;
        let base_rows = n / 16 + n / 8 + 25 * n_c + 6 + 6;
        for i in 0..63 * 7 + 512 {
            push(&[2, cmp0 + i, base_rows + i]);
        }
        for s in 0..19 {
            let b = bank + 325 * s;
            for j in 0..25 {
                push(&[0, b + j, base_rows + 63 * 7 + 512 + 25 * s + j]);
            }
            for r in 0..300 {
                push(&[3, b + 25 + r, 20, s, r]);
            }
        }
    }
    drop(push);
    out[count_pos..count_pos + 4].copy_from_slice(&n_defs.to_le_bytes());
    out
}

fn run_bytes() -> Result<&'static [u8], ToprfError> {
    static BUILT: OnceLock<Option<Vec<u8>>> = OnceLock::new();
    BUILT
        .get_or_init(|| {
            let bytes = build_slrn(DIM, false);
            #[cfg(test)]
            assert_eq!(bytes.as_slice(), EMITTED_RUN, "generated request SLRN must match Lean artifact");
            (sha256(&bytes) == RUN_SHA).then_some(bytes)
        })
        .as_deref()
        .ok_or(ToprfError::InvalidCommitteeParams("request run artifact mismatch"))
}

fn circuit() -> Result<&'static LoadedSlabCircuit, ToprfError> {
    static LOADED: OnceLock<Option<LoadedSlabCircuit>> = OnceLock::new();
    LOADED
        .get_or_init(|| {
            if sha256(CIRCUIT) != CIRCUIT_SHA {
                return None;
            }
            let c = LoadedSlabCircuit::from_slbc_bytes(CIRCUIT).ok()?;
            (c.mosaic_cost_counts() == CIRCUIT_COUNTS && c.pub_io_words().iter().copied().eq(0..7 + 5 * DIM))
                .then_some(c)
        })
        .as_ref()
        .ok_or(ToprfError::InvalidCommitteeParams("request circuit artifact mismatch"))
}

/// What the artifact itself counts, and the two files' lengths.
#[cfg(test)]
pub(super) fn artifact() -> Option<((usize, usize, usize, usize, usize), usize, usize)> {
    let c = LoadedSlabCircuit::from_slbc_bytes(CIRCUIT).ok()?;
    Some((c.mosaic_cost_counts(), CIRCUIT.len(), run_bytes().ok()?.len()))
}

/// Whether the circuit's rows hold for an opening on these public words:
/// the relation as the proof checks it.
#[cfg(test)]
pub(super) fn circuit_accepts(public: &[u64], w: &RequestWitness) -> bool {
    let (Ok(circuit), Ok(run)) = (circuit(), run_bytes()) else {
        return false;
    };
    let mut values = Zeroizing::new(public.to_vec());
    values.extend_from_slice(&w.words());
    circuit
        .run(run, &values)
        .is_ok_and(|witness| circuit.check_witness(public, &witness).is_ok())
}

/// An integer modulo 2^192, little-endian limbs.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct U192(pub [u64; 3]);

impl U192 {
    pub(super) fn add(self, o: Self) -> Self {
        let mut out = [0u64; 3];
        let mut carry = 0u128;
        for k in 0..3 {
            let s = u128::from(self.0[k]) + u128::from(o.0[k]) + carry;
            out[k] = s as u64;
            carry = s >> 64;
        }
        Self(out)
    }

    pub(super) fn neg(self) -> Self {
        Self(self.0.map(|v| !v)).add(Self([1, 0, 0]))
    }

    pub(super) fn shl64(self) -> Self {
        Self([0, self.0[0], self.0[1]])
    }

    /// `l * a` for a 128-bit `l` and a 64-bit `a`: the product is below 2^192.
    pub(super) fn product(l: u128, a: u64) -> Self {
        let lo = u128::from(l as u64) * u128::from(a);
        let hi = u128::from((l >> 64) as u64) * u128::from(a);
        let mid = (lo >> 64) + u128::from(hi as u64);
        Self([lo as u64, mid as u64, ((hi >> 64) + (mid >> 64)) as u64])
    }
}

/// What the reader commits to. `xi[i]` codes coordinate `i` of `r` in bits
/// 0 and 1 (nonzero, negative) and of `e` in bits 2 and 3 (nonzero,
/// negative); `tb[i]` is the carry of coordinate `i` plus 128.
pub struct RequestWitness {
    pub(super) seed: Zeroizing<[u8; 32]>,
    pub(super) xi: Zeroizing<Vec<u64>>,
    pub(super) tb: Zeroizing<Vec<u64>>,
}

pub(super) fn coefficient(crs: &[Poly], i: usize, j: usize) -> i128 {
    // Row i = (p, c) and column j = (q, d) of the map r -> A r: coefficient
    // (c - d) mod 256 of A[p][q], negated when the product wraps past X^256.
    let (p, c) = (i / DEGREE, i % DEGREE);
    let (q, d) = (j / DEGREE, j % DEGREE);
    let a = i128::from(crs[RANK * p + q][(c + DEGREE - d) % DEGREE] as i64);
    if d <= c {
        a
    } else {
        -a
    }
}

impl RequestWitness {
    /// The opening of a request made by [`blind`]. Fails (with probability
    /// far below 2^-60) when a carry leaves [-128, 127]; blind again then.
    pub fn of(p: &PublicParams, state: &BlindState) -> Result<Self, ToprfError> {
        let h = Zeroizing::new(*hash_to_ring(&state.seed));
        let mut xi = Zeroizing::new(vec![0u64; DIM]);
        let mut tb = Zeroizing::new(vec![0u64; DIM]);
        for i in 0..DIM {
            let (poly, at) = (i / DEGREE, i % DEGREE);
            let mut mr = 0i128;
            for j in 0..DIM {
                mr += coefficient(&p.crs, i, j) * i128::from(state.r[j / DEGREE][j % DEGREE]);
            }
            let e = state.e[poly][at];
            let w0 = h[poly][at].wrapping_add(e as i64 as u64);
            let rest = i128::from(state.b[poly][at]) - mr - i128::from(w0);
            let carry = (rest >> 64) + CARRY_OFFSET;
            if rest & i128::from(u64::MAX) != 0 || !(0..256).contains(&carry) {
                return Err(ToprfError::RejectionSamplingExhausted);
            }
            let r = state.r[poly][at];
            xi[i] = u64::from(r != 0) | u64::from(r < 0) << 1 | u64::from(e != 0) << 2 | u64::from(e < 0) << 3;
            tb[i] = carry as u64;
        }
        Ok(Self {
            seed: state.seed.clone(),
            xi,
            tb,
        })
    }

    /// TurboSHAKE256 of the tag, the seed, the codes packed sixteen to a
    /// word and the carries packed eight to a word.
    pub fn commitment(&self) -> [u8; 32] {
        let mut data = Zeroizing::new(Vec::with_capacity(32 + DIM / 2 + DIM));
        data.extend_from_slice(&self.seed[..]);
        for codes in self.xi.chunks_exact(64 / CODE_BITS) {
            let word = codes.iter().enumerate().fold(0u64, |w, (t, &x)| w ^ x << (CODE_BITS * t));
            data.extend(word.to_le_bytes());
        }
        for carries in self.tb.chunks_exact(8) {
            let word = carries.iter().enumerate().fold(0u64, |w, (t, &x)| w ^ x << (8 * t));
            data.extend(word.to_le_bytes());
        }
        tshake32(&[COMMIT_TAG, &data])
    }

    /// The circuit's private inputs after the public words: the seed as
    /// four words, the codes, the carries.
    pub(super) fn words(&self) -> Zeroizing<Vec<u64>> {
        let mut out = Zeroizing::new(Vec::with_capacity(4 + 2 * DIM));
        out.extend(self.seed.chunks_exact(8).map(|b| u64::from_le_bytes(b.try_into().unwrap())));
        out.extend_from_slice(&self.xi);
        out.extend_from_slice(&self.tb);
        out
    }
}

/// The public inputs of the request proof for one request and commitment.
pub struct RequestPublic {
    pub c: [u8; 32],
    pub rho: U192,
    pub lam: Vec<u128>,
    pub mu: Vec<U192>,
}

impl RequestPublic {
    /// For the request `b` of committee `p` and the reader's commitment `c`.
    pub fn derive(p: &PublicParams, b: &Vector, c: &[u8; 32]) -> Self {
        let mut raw = vec![0u8; 16 * DIM];
        tshake_into(&[b"DRGTOPRF/FS/v4", &p.statement(&b[..]), c], &mut raw);
        let lam: Vec<u128> = raw
            .chunks_exact(16)
            .map(|v| u128::from_le_bytes(v.try_into().unwrap()))
            .collect();
        let mut rho = U192::default();
        let mut mu = vec![U192::default(); DIM];
        for i in 0..DIM {
            let l = lam[i];
            rho = rho
                .add(U192::product(l, b[i / DEGREE][i % DEGREE]))
                .add(U192::product(l, CARRY_OFFSET as u64).shl64());
            for j in 0..DIM {
                let a = coefficient(&p.crs, i, j);
                let term = U192::product(l, a.unsigned_abs() as u64);
                mu[j] = mu[j].add(if a < 0 { term.neg() } else { term });
            }
        }
        Self { c: *c, rho, lam, mu }
    }

    /// The words the request circuit takes, in its order: the commitment,
    /// `rho`, two words per `lambda_i`, three per `mu_i`.
    pub fn words(&self) -> Vec<u64> {
        let mut out = Vec::with_capacity(7 + 5 * DIM);
        out.extend(self.c.chunks_exact(8).map(|b| u64::from_le_bytes(b.try_into().unwrap())));
        out.extend(self.rho.0);
        out.extend(self.lam.iter().flat_map(|l| [*l as u64, (*l >> 64) as u64]));
        out.extend(self.mu.iter().flat_map(|m| m.0));
        out
    }

    /// The relation itself, evaluated on an opening.
    pub fn holds(&self, w: &RequestWitness) -> bool {
        let h = Zeroizing::new(*hash_to_ring(&w.seed));
        let mut ok = w.xi.len() == DIM && w.tb.len() == DIM && w.commitment() == self.c;
        let mut sum = U192::default();
        for i in 0..DIM {
            if !ok {
                break;
            }
            let (x, t) = (w.xi[i], w.tb[i]);
            ok &= x < 16 && (x & 2 == 0 || x & 1 == 1) && (x & 8 == 0 || x & 4 == 4) && t < 256;
            let e = if x & 8 == 8 { u64::MAX } else { x >> 2 & 1 };
            let w0 = h[i / DEGREE][i % DEGREE].wrapping_add(e);
            let l = self.lam[i];
            sum = sum.add(U192::product(l, w0)).add(U192::product(l, t).shl64());
            if x & 1 == 1 {
                sum = sum.add(if x & 2 == 2 { self.mu[i].neg() } else { self.mu[i] });
            }
        }
        ok && sum == self.rho
    }
}

/// What binds a proof to its request: the committee, the request and the commitment.
fn context(statement: &[u8; 32], c: &[u8; 32]) -> [u8; 32] {
    tshake32(&[b"DRGTOPRF/PROOF/v4", statement, c])
}

/// A request, the commitment to its opening and the proof that the opening
/// satisfies the request relation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProvenRequest {
    pub b: Vector,
    pub c: [u8; 32],
    pub proof: Vec<u8>,
}

/// Prove the request made by [`blind`]. `entropy` must be fresh and private:
/// the proof's masks are drawn from it.
pub fn prove(p: &PublicParams, state: &BlindState, entropy: &[u8; 32]) -> Result<ProvenRequest, ToprfError> {
    if state.pin != p.key_commit {
        return Err(BAD_PARAMS);
    }
    let w = RequestWitness::of(p, state)?;
    let c = w.commitment();
    let public = RequestPublic::derive(p, &state.b, &c).words();
    let mut values = Zeroizing::new(public.clone());
    values.extend_from_slice(&w.words());
    let circuit = circuit()?;
    let witness = Zeroizing::new(circuit.run(run_bytes()?, &values).map_err(|_| BAD_PROOF)?);
    let statement = p.statement(&state.b[..]);
    let mut rng = XofRng::from_seed(tshake32(&[b"DRGTOPRF/PROVE/v4", entropy, &statement, &c]));
    let proof = prove_slab_circuit(
        circuit,
        &public,
        &witness,
        &context(&statement, &c),
        BinZkProfile::Standard128,
        Destination::Offchain,
        &mut rng,
    )
    .map_err(|_| BAD_PROOF)?
    .to_wire_bytes();
    Ok(ProvenRequest {
        b: state.b.clone(),
        c,
        proof,
    })
}

impl VerifiedRequest {
    /// Check the proof of a request against this committee. A seat calls
    /// this after it has spent the request's ticket.
    pub fn from_proof(p: &PublicParams, req: &ProvenRequest) -> Result<Self, ToprfError> {
        let statement = p.statement(&req.b[..]);
        let proof = SlabCircuitProof::from_wire_bytes(&req.proof).map_err(|_| BAD_PROOF)?;
        verify_slab_circuit(
            circuit()?,
            &RequestPublic::derive(p, &req.b, &req.c).words(),
            &context(&statement, &req.c),
            BinZkProfile::Standard128,
            Destination::Offchain,
            &proof,
        )
        .map_err(|_| BAD_PROOF)?;
        Ok(Self {
            b: req.b.clone(),
            statement,
        })
    }
}
