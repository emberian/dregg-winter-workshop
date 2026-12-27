// SPDX-License-Identifier: AGPL-3.0-or-later
//! A seat's proof that its share was made with the keys the committee
//! published for it.
//!
//! In a quorum a seat answers for some of the subsets it belongs to. With
//! `K` the sum of their keys, `e` the sum of their key errors and `E` the
//! seat's noise, the public values are `vk = A^T K + e` (the sum of those
//! subsets' verification keys) and the share `y = <B, K> + E`, modulo 2^64.
//! The seat proves that it knows `K`, `e` with coefficients in [-128, 127]
//! and `E` with coefficients in [-2^30, 2^30] for which both hold: 3,328
//! rows `rhs_i = sum_j M[i][j] K_j + x_i` modulo 2^64, where `M` is the
//! integer matrix of `K -> (A^T K, <B, K>)` with centred coefficients and
//! `x` is `e` followed by `E`.
//!
//! As for a request, the seat commits to its codes (`K_j + 128`, `e_i + 128`,
//! `E + 2^30`), to the carries `t_i` of `rhs_i - (M K)_i - x_i = 2^64 t_i`
//! (as `t_i + 2^18`) and to a salt. One challenge `lambda` in
//! [0, 2^128)^3328 is drawn from the commitment, the request, the quorum, the
//! seat and the share, and the relation is the single equation
//! `sum_i lambda_i (XC_i + 2^64 TC_i) + sum_j mu_j KC_j = rho` modulo 2^192
//! with `mu = M^T lambda` and
//! `rho = sum_i lambda_i (rhs_i + offset_i + 2^82) + 128 sum_j mu_j`. The
//! challenge has 128 bits for each of the 3,328 rows. A commitment whose
//! values miss a row modulo 2^64 satisfies the equation for at most one
//! value of that row's challenge whatever the others are: for a fraction
//! 2^-128 of the (2^128)^3328 challenges.
//!
//! The proof of the relation is one circuit,
//! `Dreggference.ToprfShare.toprfShareCircuit`, whose public words are
//! [`SharePublic::words`] and whose soundness theorem
//! (`toprfShareCircuit_sound`) states the relation that
//! [`SharePublic::holds`] evaluates. That the equation over the derived
//! `mu` and `rho` is the projection of the 3,328 rows, and what the rows
//! give the reader (`ShareOpens`: the share is within the seat's noise of
//! `<B, K>`), is `Dreggference.ToprfShare.toprfShare_opens_or_challenge_is_rare`
//! over `PanZk.Zkvm.ObliviousDirectoryShareProjection`.
use super::super::MAX_SHARE_PROOF_BYTES;
use super::*;
use dsig_binfield::{BinZkProfile, Destination};
use dsig_realcrypto::sha256::sha256;
use dsig_slab::slab_circuit::{prove_slab_circuit, verify_slab_circuit, LoadedSlabCircuit, SlabCircuitProof};
use std::sync::OnceLock;

pub type Signed = [i64; DEGREE];

/// Rows of the relation: the key's, then the share's.
const ROWS: usize = DIM + DEGREE;
/// Key, key error, noise.
const PARTS: usize = 2 * RANK + 1;
/// A key or key-error coefficient is in [-128, 127] and its code is the coefficient plus 128.
const KEY_OFFSET: i64 = 128;
/// A noise coefficient is in [-2^30, 2^30] and its code is the coefficient plus 2^30.
const NOISE_OFFSET: i64 = SMUDGE_BOUND as i64;
/// A carry is within 196,610 for every witness in range, and its word is the carry plus 2^18.
const CARRY_OFFSET: i128 = 1 << 18;
const CARRY_LIMIT: i128 = 1 << 19;
/// Sixteen bytes, so that the data that follows starts on a word.
const COMMIT_TAG: &[u8; 16] = b"DRGTOPRF/SHR/v4\0";

const CIRCUIT: &[u8] = include_bytes!("../../../artifacts/toprf_share_v4.slbc");
#[cfg(test)]
const EMITTED_RUN: &[u8] = include_bytes!("../../../artifacts/toprf_share_v4.slrn");
const CIRCUIT_SHA: [u8; 32] = [/*SHARE_SLBC_SHA*/ 0x22, 0xc6, 0x76, 0x90, 0xdc, 0x7d, 0x92, 0xd4, 0x10, 0x60, 0xb3, 0x88, 0x70, 0xdb, 0xd5, 0x86, 0x43, 0x2a, 0x7c, 0xc8, 0x86, 0xd7, 0xe2, 0x65, 0xa4, 0x23, 0x9d, 0xaa, 0xd7, 0xab, 0x0d, 0x1d, /*END*/];
const RUN_SHA: [u8; 32] = [/*SHARE_SLRN_SHA*/ 0xe4, 0x65, 0x72, 0xfc, 0x92, 0xf1, 0xca, 0x7e, 0x9f, 0x6f, 0xb1, 0x13, 0x29, 0x73, 0x8a, 0xd0, 0x32, 0x6f, 0x23, 0xb2, 0xd3, 0x12, 0x3e, 0x40, 0x9f, 0x2f, 0x16, 0x73, 0x82, 0x56, 0xc5, 0x11, /*END*/];
/// Words, AND rows (2,066 of their own and 106,259 in blocks), multiplication rows of the circuit.
const CIRCUIT_COUNTS: (usize, usize, usize, usize, usize) = (169_257, 108_325, 4 * ROWS + 3 * DIM, 0, 0);
const PUBLIC_WORDS: usize = 7 + 2 * ROWS + 3 * DIM;
const BAD_ARTIFACT: ToprfError = ToprfError::InvalidCommitteeParams("share circuit artifact mismatch");
const BAD_WITNESS: ToprfError = ToprfError::InvalidCommitteeParams("share witness out of range");

/// The deterministic SLRN v1 witness order of `toprf_share_v4`, as
/// `Dreggference.ToprfShare.shareOrder` lists it. Verified against `RUN_SHA`, and in tests against
/// the emitted file.
fn build_slrn() -> Vec<u8> {
    let (d, e) = (DIM, DEGREE);
    let rows = d + e;
    let n_car = 3 * ((rows + 2) / 3);
    let pub_w = 7 + 2 * rows + 3 * d;
    let tc_at = pub_w + 4 + 2 * d + e;
    let msg_at = tc_at + n_car;
    let m_len = 6 + d / 8 + d / 8 + e / 2 + n_car / 3;
    let n_blk = m_len / 17 + 1;
    let iv_at = msg_at + 17 * n_blk;
    let bank = iv_at + 25;
    let rw = |i: usize, q: usize| bank + 325 * n_blk + 18 * i + q;
    let kw = |j: usize, q: usize| rw(rows, 0) + 14 * j + q;
    let fin = kw(d, 0);
    let pad_n = n_car - rows;
    let flat = pad_n + 17 * n_blk;

    let inputs = (tc_at + rows) as u32;
    let mut out = Vec::with_capacity(3_400_000);
    out.extend_from_slice(b"SLRN");
    out.extend_from_slice(&1u32.to_le_bytes());
    out.extend_from_slice(&inputs.to_le_bytes());
    for w in 0..inputs {
        out.extend_from_slice(&w.to_le_bytes());
        out.extend_from_slice(&w.to_le_bytes());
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
    for t in 0..pad_n {
        push(&[0, tc_at + rows + t, t]);
    }
    for l in 0..17 * n_blk {
        push(&[0, msg_at + l, pad_n + l]);
    }
    for l in 0..25 {
        push(&[0, iv_at + l, flat + l]);
    }
    for m in 0..n_blk {
        let slot = bank + 325 * m;
        for l in 0..25 {
            push(&[3, slot + l, 1, m, l]);
        }
        for r in 0..300 {
            push(&[3, slot + 25 + r, 0, m, r]);
        }
    }
    for q in 0..6 {
        push(&[0, rw(0, q), flat + 29 + q]);
    }
    const ROW_DSTS: [usize; 10] = [18, 14, 15, 19, 16, 17, 20, 21, 22, 23];
    for i in 0..rows {
        for k in 0..4 {
            push(&[5, rw(i, 6 + 2 * k), rw(i, 7 + 2 * k), 4 * i + k]);
        }
        for (idx, q) in ROW_DSTS.into_iter().enumerate() {
            push(&[3, rw(i, q), 2, i, 1 + idx]);
        }
    }
    const KEY_DSTS: [usize; 8] = [14, 12, 15, 13, 16, 17, 18, 19];
    for j in 0..d {
        for k in 0..3 {
            push(&[5, kw(j, 6 + 2 * k), kw(j, 7 + 2 * k), 4 * rows + 3 * j + k]);
        }
        for (idx, q) in KEY_DSTS.into_iter().enumerate() {
            push(&[3, kw(j, q), 3, j, 1 + idx]);
        }
    }
    for k in 0..3 {
        push(&[2, fin + 6 + k, flat + 35 + k]);
    }
    drop(push);
    out[count_pos..count_pos + 4].copy_from_slice(&n_defs.to_le_bytes());
    out
}

fn run_bytes() -> Result<&'static [u8], ToprfError> {
    static BUILT: OnceLock<Option<Vec<u8>>> = OnceLock::new();
    BUILT
        .get_or_init(|| {
            let bytes = build_slrn();
            #[cfg(test)]
            assert!(bytes.as_slice() == EMITTED_RUN, "generated share SLRN must match Lean artifact");
            (sha256(&bytes) == RUN_SHA).then_some(bytes)
        })
        .as_deref()
        .ok_or(BAD_ARTIFACT)
}

fn circuit() -> Result<&'static LoadedSlabCircuit, ToprfError> {
    static LOADED: OnceLock<Option<LoadedSlabCircuit>> = OnceLock::new();
    LOADED
        .get_or_init(|| {
            if sha256(CIRCUIT) != CIRCUIT_SHA {
                return None;
            }
            let c = LoadedSlabCircuit::from_slbc_bytes(CIRCUIT).ok()?;
            (c.mosaic_cost_counts() == CIRCUIT_COUNTS && c.pub_io_words().iter().copied().eq(0..PUBLIC_WORDS))
                .then_some(c)
        })
        .as_ref()
        .ok_or(BAD_ARTIFACT)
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
pub(super) fn circuit_accepts(public: &[u64], w: &ShareWitness) -> bool {
    let (Ok(circuit), Ok(run)) = (circuit(), run_bytes()) else {
        return false;
    };
    let mut values = Zeroizing::new(public.to_vec());
    values.extend_from_slice(&w.words());
    circuit
        .run(run, &values)
        .is_ok_and(|witness| circuit.check_witness(public, &witness).is_ok())
}

/// The polynomial that multiplies `K_q` in the rows of block `block`: entry `A[q][block]` of the
/// matrix for the twelve blocks of the key, the request's `B_q` for the share's block.
fn row_poly<'a>(crs: &'a [Poly], b: &'a [Poly], block: usize, q: usize) -> &'a Poly {
    if block < RANK {
        &crs[RANK * q + block]
    } else {
        &b[q]
    }
}

/// The coefficient of `K_q[d]` in coefficient `c` of `poly * K_q`, centred: entry `(c - d) mod 256`
/// of `poly`, negated when the product wraps past X^256.
fn entry(poly: &Poly, c: usize, d: usize) -> i128 {
    let a = i128::from(poly[(c + DEGREE - d) % DEGREE] as i64);
    if d <= c {
        a
    } else {
        -a
    }
}

/// `m * k` modulo 2^192.
fn scale(m: U192, k: u64) -> U192 {
    let mut out = [0u64; 3];
    let mut carry = 0u128;
    for (o, limb) in out.iter_mut().zip(m.0) {
        let p = u128::from(limb) * u128::from(k) + carry;
        *o = p as u64;
        carry = p >> 64;
    }
    U192(out)
}

/// `per` codes of `width` bits to a word, little-endian.
fn pack(out: &mut Vec<u8>, codes: &[u64], per: usize, width: usize) {
    for chunk in codes.chunks(per) {
        let word = chunk.iter().enumerate().fold(0u64, |w, (t, &x)| w ^ x << (width * t));
        out.extend(word.to_le_bytes());
    }
}

/// What the seat commits to. `kc[j]` is coordinate `j` of `K` plus 128; `xc[i]` is coordinate `i`
/// of `e` plus 128 for `i < 3072` and coefficient `i - 3072` of `E` plus 2^30 after; `tc[i]` is the
/// carry of row `i` plus 2^18.
pub struct ShareWitness {
    pub(super) salt: Zeroizing<[u8; 32]>,
    pub(super) kc: Zeroizing<Vec<u64>>,
    pub(super) xc: Zeroizing<Vec<u64>>,
    pub(super) tc: Zeroizing<Vec<u64>>,
}

impl ShareWitness {
    /// The opening of `target = (vk, y)` by `w = (K, e, E)` for the request `b`. Fails when a
    /// coefficient of `w` is out of range or a row does not hold modulo 2^64; no carry of a witness
    /// in range leaves its word.
    pub(super) fn of(
        p: &PublicParams,
        b: &[Poly],
        target: &[Poly],
        w: &[Signed],
        salt: [u8; 32],
    ) -> Result<Self, ToprfError> {
        if w.len() != PARTS || target.len() != RANK + 1 || b.len() != RANK {
            return Err(BAD_WITNESS);
        }
        let mut kc = Zeroizing::new(vec![0u64; DIM]);
        let mut xc = Zeroizing::new(vec![0u64; ROWS]);
        let mut tc = Zeroizing::new(vec![0u64; ROWS]);
        for j in 0..DIM {
            let k = w[j / DEGREE][j % DEGREE];
            if !(-KEY_OFFSET..KEY_OFFSET).contains(&k) {
                return Err(BAD_WITNESS);
            }
            kc[j] = (k + KEY_OFFSET) as u64;
        }
        for i in 0..ROWS {
            let (block, c) = (i / DEGREE, i % DEGREE);
            let x = w[RANK + block][c];
            let in_range = if block < RANK {
                (-KEY_OFFSET..KEY_OFFSET).contains(&x)
            } else {
                (-NOISE_OFFSET..=NOISE_OFFSET).contains(&x)
            };
            if !in_range {
                return Err(BAD_WITNESS);
            }
            let mut mk = 0i128;
            for q in 0..RANK {
                let poly = row_poly(&p.crs, b, block, q);
                for d in 0..DEGREE {
                    mk += entry(poly, c, d) * i128::from(w[q][d]);
                }
            }
            let rest = i128::from(target[block][c]) - mk - i128::from(x);
            let carry = (rest >> 64) + CARRY_OFFSET;
            if rest & i128::from(u64::MAX) != 0 || !(0..CARRY_LIMIT).contains(&carry) {
                return Err(BAD_WITNESS);
            }
            xc[i] = (x + if block < RANK { KEY_OFFSET } else { NOISE_OFFSET }) as u64;
            tc[i] = carry as u64;
        }
        Ok(Self {
            salt: Zeroizing::new(salt),
            kc,
            xc,
            tc,
        })
    }

    /// TurboSHAKE256 of the tag, the salt, the key codes and the key errors packed eight to a word,
    /// the noise codes two to a word and the carries three to a word.
    pub fn commitment(&self) -> [u8; 32] {
        let mut data = Zeroizing::new(Vec::with_capacity(32 + DIM + DIM + 4 * DEGREE + 8 * ROWS.div_ceil(3)));
        data.extend_from_slice(&self.salt[..]);
        pack(&mut data, &self.kc, 8, 8);
        pack(&mut data, &self.xc[..DIM.min(self.xc.len())], 8, 8);
        pack(&mut data, &self.xc[DIM.min(self.xc.len())..], 2, 32);
        pack(&mut data, &self.tc, 3, 21);
        tshake32(&[COMMIT_TAG, &data])
    }

    /// The circuit's private inputs after the public words: the salt as four words, the key codes,
    /// the remainder codes, the carries.
    pub(super) fn words(&self) -> Zeroizing<Vec<u64>> {
        let mut out = Zeroizing::new(Vec::with_capacity(4 + DIM + 2 * ROWS));
        out.extend(self.salt.chunks_exact(8).map(|b| u64::from_le_bytes(b.try_into().unwrap())));
        out.extend_from_slice(&self.kc);
        out.extend_from_slice(&self.xc);
        out.extend_from_slice(&self.tc);
        out
    }
}

/// The public inputs of the share proof for one request, seat key, share and commitment.
pub struct SharePublic {
    pub c: [u8; 32],
    pub rho: U192,
    pub lam: Vec<u128>,
    pub mu: Vec<U192>,
}

impl SharePublic {
    /// For the request `b` of committee `p`, `target = (vk, y)` and the seat's commitment `c`.
    /// `statement` binds the request, the quorum, the seat and the share.
    pub(super) fn derive(p: &PublicParams, b: &[Poly], target: &[Poly], statement: &[u8; 32], c: &[u8; 32]) -> Self {
        let mut raw = vec![0u8; 16 * ROWS];
        tshake_into(&[b"DRGTOPRF/SHARE-FS/v4", statement, c], &mut raw);
        let lam: Vec<u128> = raw
            .chunks_exact(16)
            .map(|v| u128::from_le_bytes(v.try_into().unwrap()))
            .collect();
        let mut rho = U192::default();
        let mut mu = vec![U192::default(); DIM];
        for i in 0..ROWS {
            let (block, at) = (i / DEGREE, i % DEGREE);
            let l = lam[i];
            let offset = (if block < RANK { KEY_OFFSET } else { NOISE_OFFSET }) as u64;
            rho = rho
                .add(U192::product(l, target[block][at]))
                .add(U192::product(l, offset))
                .add(U192::product(l, CARRY_OFFSET as u64).shl64());
            for q in 0..RANK {
                let poly = row_poly(&p.crs, b, block, q);
                for d in 0..DEGREE {
                    let a = entry(poly, at, d);
                    let term = U192::product(l, a.unsigned_abs() as u64);
                    let m = &mut mu[DEGREE * q + d];
                    *m = m.add(if a < 0 { term.neg() } else { term });
                }
            }
        }
        let total = mu.iter().fold(U192::default(), |s, m| s.add(*m));
        rho = rho.add(scale(total, KEY_OFFSET as u64));
        Self { c: *c, rho, lam, mu }
    }

    /// The words the share circuit takes, in its order: the commitment,
    /// `rho`, two words per `lambda_i`, three per `mu_j`.
    pub fn words(&self) -> Vec<u64> {
        let mut out = Vec::with_capacity(PUBLIC_WORDS);
        out.extend(self.c.chunks_exact(8).map(|b| u64::from_le_bytes(b.try_into().unwrap())));
        out.extend(self.rho.0);
        out.extend(self.lam.iter().flat_map(|l| [*l as u64, (*l >> 64) as u64]));
        out.extend(self.mu.iter().flat_map(|m| m.0));
        out
    }

    /// The relation itself, evaluated on an opening.
    pub fn holds(&self, w: &ShareWitness) -> bool {
        let mut ok = w.kc.len() == DIM && w.xc.len() == ROWS && w.tc.len() == ROWS && w.commitment() == self.c;
        let mut sum = U192::default();
        for i in 0..ROWS {
            if !ok {
                break;
            }
            let (x, t) = (w.xc[i], w.tc[i]);
            ok &= t < 1 << 19 && if i < DIM { x < 256 } else { x <= 1 << 31 };
            let l = self.lam[i];
            sum = sum.add(U192::product(l, x)).add(U192::product(l, t).shl64());
        }
        for j in 0..DIM {
            if !ok {
                break;
            }
            ok &= w.kc[j] < 256;
            sum = sum.add(scale(self.mu[j], w.kc[j]));
        }
        ok && sum == self.rho
    }
}

/// What binds a proof to its share: the statement and the commitment.
fn context(statement: &[u8; 32], c: &[u8; 32]) -> [u8; 32] {
    tshake32(&[b"DRGTOPRF/SHARE-PROOF/v4", statement, c])
}

/// The commitment to the seat's opening and the proof that the opening satisfies the share
/// relation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShareProof {
    pub c: [u8; 32],
    pub proof: Vec<u8>,
}

impl ShareProof {
    /// The commitment, the proof's length and the proof.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(36 + self.proof.len());
        out.extend(self.c);
        out.extend((self.proof.len() as u32).to_le_bytes());
        out.extend(&self.proof);
        out
    }

    /// Read one proof from the front of `b`: the proof and what follows it. A proof longer than
    /// [`MAX_SHARE_PROOF_BYTES`] is refused.
    pub fn from_prefix(b: &[u8]) -> Option<(Self, &[u8])> {
        let (head, rest) = b.split_at_checked(36)?;
        let len = u32::from_le_bytes(head[32..].try_into().unwrap()) as usize;
        if len > MAX_SHARE_PROOF_BYTES {
            return None;
        }
        let (proof, rest) = rest.split_at_checked(len)?;
        Some((
            Self {
                c: head[..32].try_into().unwrap(),
                proof: proof.to_vec(),
            },
            rest,
        ))
    }
}

/// Prove that `w = (K, e, E)` opens the seat's key and share `target = (vk, y)` for the request
/// `b`. `entropy` must be fresh and private: the salt of the commitment and the proof's masks are
/// drawn from it.
pub(super) fn prove(
    p: &PublicParams,
    b: &[Poly],
    target: &[Poly],
    statement: &[u8; 32],
    w: &[Signed],
    entropy: &[u8; 32],
) -> Result<ShareProof, ToprfError> {
    let salt = tshake32(&[b"DRGTOPRF/SHARE-SALT/v4", entropy, statement]);
    let opening = ShareWitness::of(p, b, target, w, salt)?;
    let c = opening.commitment();
    let public = SharePublic::derive(p, b, target, statement, &c).words();
    let mut values = Zeroizing::new(public.clone());
    values.extend_from_slice(&opening.words());
    let circuit = circuit()?;
    let witness = Zeroizing::new(circuit.run(run_bytes()?, &values).map_err(|_| BAD_WITNESS)?);
    let mut rng = XofRng::from_seed(tshake32(&[b"DRGTOPRF/SHARE-PROVE/v4", entropy, statement, &c]));
    let proof = prove_slab_circuit(
        circuit,
        &public,
        &witness,
        &context(statement, &c),
        BinZkProfile::Standard128,
        Destination::Offchain,
        &mut rng,
    )
    .map_err(|_| BAD_WITNESS)?
    .to_wire_bytes();
    if proof.len() > MAX_SHARE_PROOF_BYTES {
        // No reader would take it. The seat answers again with other entropy.
        return Err(ToprfError::RejectionSamplingExhausted);
    }
    Ok(ShareProof { c, proof })
}

/// Whether `proof` shows an opening of `target = (vk, y)` for the request `b`.
pub(super) fn verify(p: &PublicParams, b: &[Poly], target: &[Poly], statement: &[u8; 32], proof: &ShareProof) -> bool {
    if target.len() != RANK + 1 || b.len() != RANK || proof.proof.len() > MAX_SHARE_PROOF_BYTES {
        return false;
    }
    let (Ok(circuit), Ok(slab)) = (circuit(), SlabCircuitProof::from_wire_bytes(&proof.proof)) else {
        return false;
    };
    verify_slab_circuit(
        circuit,
        &SharePublic::derive(p, b, target, statement, &proof.c).words(),
        &context(statement, &proof.c),
        BinZkProfile::Standard128,
        Destination::Offchain,
        &slab,
    )
    .is_ok()
}
