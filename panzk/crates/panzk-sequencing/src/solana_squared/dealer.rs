// SPDX-License-Identifier: AGPL-3.0-or-later
//! Dealer proofs consume the private opening without exporting it.
use dsig_binfield::{BinZkProfile, Destination};
use dsig_field::keccak::{TurboShake256, digest50_framed};
use dsig_field::rng::XofRng;
use dsig_slab::slab_circuit::{
    LoadedSlabCircuit, SlabCircuitProof, prove_slab_circuit, verify_slab_circuit,
};
use zeroize::Zeroizing;
use super::flow_curve::FLOW_DEGREE;

type Hash = [u8; 32];

/// Venue-pinned verification key emitted by `private-defi-emit flow-dealer`.
pub struct DealerKey(LoadedSlabCircuit);

use super::flow_curve::{
    CrtPoly, FLOW_RANK, FlowSeatSecret, FlowV3sShortnessCert, PSI0, PSI1, Q0, Q1,
    crt_ntt_pointwise_mul_acc, crt_ntt256, crt_poly_add, expand_flow_matrix_ntt, pow_mod,
};
use super::tape::Tape;
use zeroize::Zeroize;

const DEALER_LIMB_POLYS: usize = FLOW_RANK * (FLOW_RANK + 1);
const MATRIX_WORDS: usize = 2 * DEALER_LIMB_POLYS * FLOW_DEGREE;
const DEALER_COORDS: usize = 2 * FLOW_RANK * FLOW_DEGREE;
const PROJ_ROW_WORDS: usize = DEALER_COORDS / 32;
const PROJ_PACKED_WORDS: usize = 64 * PROJ_ROW_WORDS;
// Each 16-bit SIMD lane accumulates one shifted product (at most 16) per group.
const _: () = assert!(DEALER_COORDS % 32 == 0 && DEALER_COORDS / 4 * 16 <= u16::MAX as usize);
const PROJ_TARGET_WORDS: usize = 64;
const DEALER_STMT_WORDS: usize = MATRIX_WORDS + PROJ_PACKED_WORDS + PROJ_TARGET_WORDS;
const DEALER_PUB_WORDS: usize = 4;
const PROJECTION_OFFSET: u64 = 131_072;
const LANE_ONES: u64 = 0x0001_0001_0001_0001;
const MASK_16: u64 = 0xFFFF;
/// `"ssq/flow-dealer/stmt/v2\0"` as 3 little-endian 64-bit words (matching Lean `dealerStmtPrefix`).
const DEALER_STMT_PREFIX: [u64; 3] = [
    0x776f_6c66_2f71_7373,
    0x2f72_656c_6165_642d,
    0x0032_762f_746d_7473,
];

pub struct PrivateTape(pub Tape);
impl Drop for PrivateTape {
    fn drop(&mut self) {
        self.0.0.zeroize();
    }
}

pub fn turbo_shake_words_digest(pfx: &[u64], words: &[u64]) -> [u64; 4] {
    let mut h = TurboShake256::new(0x1f);
    for &w in pfx {
        h.absorb(&w.to_le_bytes());
    }
    for &w in words {
        h.absorb(&w.to_le_bytes());
    }
    let mut out = [0u8; 32];
    h.squeeze(&mut out);
    std::array::from_fn(|i| u64::from_le_bytes(out[8 * i..8 * i + 8].try_into().unwrap()))
}

struct DealerStatement {
    stmt_hash: [u64; 4],
    words: Vec<u64>,
}

fn dealer_statement(
    cert: &FlowV3sShortnessCert,
    seed: &Hash,
    b: &[CrtPoly; FLOW_RANK],
) -> Option<DealerStatement> {
    if !cert.valid_public(b) {
        return None;
    }
    let matrix = expand_flow_matrix_ntt(seed);
    let four = crt_ntt256(&[[4, 4]; FLOW_DEGREE]);
    let mut adjusted = *b;
    for col in 0..FLOW_RANK {
        adjusted[col] = crt_poly_add(&adjusted[col], &four);
        for row in matrix.iter() {
            crt_ntt_pointwise_mul_acc(&mut adjusted[col], &row[col], &four);
        }
    }
    let mut words = Vec::with_capacity(DEALER_STMT_WORDS);
    for limb in 0..2 {
        for poly in matrix.iter().flat_map(|r| r.iter()).chain(&adjusted) {
            words.extend(poly.iter().map(|v| v[limb]));
        }
    }
    let bytes = cert.projection_matrix(seed);
    let mut targets = Vec::with_capacity(PROJ_TARGET_WORDS);
    for (row, &v) in bytes
        .chunks_exact(DEALER_COORDS / 4)
        .zip(&cert.projection_v0)
    {
        let mut sum_r = 0i64;
        for idx in 0..PROJ_ROW_WORDS {
            let mut pw = 0u64;
            for g in 0..8 {
                let t = idx * 8 + g;
                for m in 0..4 {
                    let j = t * 4 + m;
                    let r = match (row[j / 4] >> (2 * (j % 4))) & 3 {
                        1 => 1i64,
                        2 => -1,
                        _ => 0,
                    };
                    let code = (r + 1) as u64;
                    pw |= code << (16 * m + 2 * g);
                    sum_r += r;
                }
            }
            words.push(pw);
        }
        // dot((R+1),(z+4)) + offset + (y+128) = target + sum(z+4).
        targets.push(u64::try_from(v + 4 * sum_r + 128 + PROJECTION_OFFSET as i64).ok()?);
    }
    words.extend(targets);
    debug_assert_eq!(words.len(), DEALER_STMT_WORDS);
    let stmt_hash = turbo_shake_words_digest(&DEALER_STMT_PREFIX, &words);
    Some(DealerStatement { stmt_hash, words })
}

pub fn residue_tape(t: &mut Tape, x: u64, y: u64, q: u64) -> Option<u64> {
    let (_, rem) = t.div_mod_wide(x, y, q)?;
    Some(rem)
}

// Match Dealer.addTerm. The incoming residue and seven more terms fit in a word.
pub fn add_term(t: &mut Tape, i: usize, acc: u64, term: u64, q: u64) -> Option<u64> {
    let sum = t.add(acc, term)?;
    if i % 7 == 6 { residue_tape(t, sum, 1, q) } else { Some(sum) }
}

pub fn transform_tape(
    t: &mut Tape,
    q: u64,
    roots: &[u64],
    coeff: &[u64],
    normalize_halfway: bool,
) -> Option<Zeroizing<Vec<u64>>> {
    let mut a = Zeroizing::new(coeff.to_vec());
    let mut k = 1usize;
    for level in 0..8 {
        let width = 128 >> level;
        for block in a.chunks_exact_mut(2 * width) {
            let z = roots[k];
            k += 1;
            for j in 0..width {
                let base = block[j];
                let u = residue_tape(t, z, block[j + width], q)?;
                let minus = t.sub_no_underflow(q, u)?;
                block[j] = t.add(base, u)?;
                block[j + width] = t.add(base, minus)?;
            }
        }
        if normalize_halfway && level == 3 {
            for x in a.iter_mut() {
                *x = residue_tape(t, *x, 1, q)?;
            }
        }
    }
    for x in a.iter_mut() {
        *x = residue_tape(t, *x, 1, q)?;
    }
    Some(a)
}

fn dealer_tape(
    stmt: &DealerStatement,
    opening: &[[i64; FLOW_DEGREE]; 2 * FLOW_RANK],
) -> Option<PrivateTape> {
    let mut secret = PrivateTape(Tape(Vec::new()));
    let t = &mut secret.0;
    t.words(stmt.stmt_hash);
    t.0.extend_from_slice(&stmt.words);
    let coeff = Zeroizing::new(
        opening
            .iter()
            .flatten()
            .map(|&z| (z + 4) as u64)
            .collect::<Vec<_>>(),
    );
    t.0.extend_from_slice(&coeff);
    let dig = t.sponge_words_bank(&DEALER_STMT_PREFIX, &stmt.words);
    if dig != stmt.stmt_hash {
        return None;
    }
    t.words([1, 8]);
    for &x in coeff.iter() {
        t.at_most(x, 8);
    }
    let data = &stmt.words[..MATRIX_WORDS];
    let proj_packed = &stmt.words[MATRIX_WORDS..MATRIX_WORDS + PROJ_PACKED_WORDS];
    let proj_targets = &stmt.words[MATRIX_WORDS + PROJ_PACKED_WORDS..];
    for (limb, (q, psi)) in [(Q0, PSI0), (Q1, PSI1)].into_iter().enumerate() {
        t.word(q);
        let mut roots = vec![1u64];
        for i in 1..=255u8 {
            roots.push(t.word(pow_mod(psi, u64::from(i.reverse_bits()), q)));
        }
        let mut hats = Vec::new();
        for poly in coeff.chunks_exact(FLOW_DEGREE) {
            hats.push(transform_tape(t, q, &roots, poly, false)?);
        }
        for col in 0..FLOW_RANK {
            for k in 0..FLOW_DEGREE {
                let mut acc = hats[FLOW_RANK + col][k];
                for (row, hat) in hats.iter().take(FLOW_RANK).enumerate() {
                    let mat = data[(limb * DEALER_LIMB_POLYS + row * FLOW_RANK + col) * FLOW_DEGREE + k];
                    let term = residue_tape(t, mat, hat[k], q)?;
                    acc = add_term(t, row, acc, term, q)?;
                }
                if residue_tape(t, acc, 1, q)? != data[(limb * DEALER_LIMB_POLYS + FLOW_RANK * FLOW_RANK + col) * FLOW_DEGREE + k] {
                    return None;
                }
            }
        }
    }
    t.words([0, PROJECTION_OFFSET, 255]);
    let mut sum = 0;
    for &x in coeff.iter() {
        sum = t.add(sum, x)?;
    }
    let mut small4 = Zeroizing::new(Vec::with_capacity(DEALER_COORDS / 4));
    for chunk in coeff.chunks_exact(4) {
        let s4 = chunk[0] ^ (chunk[1] << 16) ^ (chunk[2] << 32) ^ (chunk[3] << 48);
        small4.push(t.word(s4));
    }
    for row in 0..64 {
        let mut acc = 0u64;
        for step in 0..DEALER_COORDS / 4 {
            let pw = proj_packed[row * PROJ_ROW_WORDS + step / 8];
            let g = step % 8;
            let b0 = t.word((pw >> (2 * g)) & LANE_ONES);
            let b1 = t.word((pw >> (2 * g + 1)) & LANE_ONES);
            if b0 & b1 != 0 {
                return None;
            }
            let m0 = b0 ^ (b0 << 1) ^ (b0 << 2) ^ (b0 << 3);
            let m1 = b1 ^ (b1 << 1) ^ (b1 << 2) ^ (b1 << 3);
            let p0 = t.word(small4[step] & m0);
            let p1 = t.word(small4[step] & m1);
            let term = t.word(p0 ^ (p1 << 1));
            acc = t.add(acc, term)?;
        }
        let l0 = t.word(acc & MASK_16);
        let l1 = t.word((acc >> 16) & MASK_16);
        let l2 = t.word((acc >> 32) & MASK_16);
        let l3 = t.word((acc >> 48) & MASK_16);
        let s01 = t.add(l0, l1)?;
        let s23 = t.add(l2, l3)?;
        let dot = t.add(s01, s23)?;
        let lhs = t.add(dot, PROJECTION_OFFSET)?;
        let rhs = t.add(proj_targets[row], sum)?;
        let blind = t.sub_no_underflow(rhs, lhs)?;
        if blind > 255 {
            return None;
        }
        t.at_most(blind, 255);
    }
    Some(secret)
}

impl DealerKey {
    pub fn load(slbc: &[u8], pinned_digest: &[u8; 50]) -> Result<Self, String> {
        let c = LoadedSlabCircuit::from_slbc_bytes(slbc)
            .map_err(|e| format!("dealer circuit: {e:?}"))?;
        if c.digest50() != pinned_digest || c.pub_io_len() != DEALER_PUB_WORDS {
            return Err("dealer circuit differs from the pinned key".into());
        }
        Ok(Self(c))
    }

    fn context(cert: &FlowV3sShortnessCert, seed: &Hash) -> [u8; 50] {
        digest50_framed(
            b"ssq/flow-curve/dealer-opening/v2",
            &[seed, &cert.dealer_seat.to_le_bytes()],
        )
    }

    pub fn prove(
        &self,
        cert: &FlowV3sShortnessCert,
        seed: &Hash,
        b: &[CrtPoly; FLOW_RANK],
        dealer: &FlowSeatSecret,
        rng: &mut XofRng,
    ) -> Result<SlabCircuitProof, String> {
        let stmt = dealer_statement(cert, seed, b).ok_or("invalid public dealer contribution")?;
        let opening = cert
            .opening(seed, b, dealer)
            .ok_or("invalid dealer opening")?;
        let w =
            dealer_tape(&stmt, &opening).ok_or("dealer matrix or projection relation failed")?;
        self.0
            .check_witness(&stmt.stmt_hash, &w.0.0)
            .map_err(|e| format!("dealer witness: {e:?}"))?;
        prove_slab_circuit(
            &self.0,
            &stmt.stmt_hash,
            &w.0.0,
            &Self::context(cert, seed),
            BinZkProfile::Standard128,
            Destination::Offchain,
            rng,
        )
        .map_err(|e| format!("dealer proof: {e:?}"))
    }

    /// Verify a dealer contribution against this pinned circuit without the opening.
    pub fn check(
        &self,
        cert: &FlowV3sShortnessCert,
        seed: &Hash,
        b: &[CrtPoly; FLOW_RANK],
        proof: &SlabCircuitProof,
    ) -> bool {
        let Some(stmt) = dealer_statement(cert, seed, b) else {
            return false;
        };
        verify_slab_circuit(
            &self.0,
            &stmt.stmt_hash,
            &Self::context(cert, seed),
            BinZkProfile::Standard128,
            Destination::Offchain,
            proof,
        )
        .is_ok()
    }
}

/// The dealer half of the cross-crate admission layout test.
#[cfg(feature = "deterministic-testing")]
pub fn check_dealer_tape(deal: &super::flow_curve::FlowKeyDeal) {
    let key = &deal.epoch_key;
    let cert = &deal.v3s_certs[0];
    let b = &cert.b_dealer_ntt;
    let public = dealer_statement(cert, &key.matrix_seed, b).unwrap();
    let secret = cert.opening(&key.matrix_seed, b, &deal.seat_secrets[0]).unwrap();
    let dealer = dealer_tape(&public, &secret).expect("dealer matrix and all projection rows");
    // numWords of the Lean flow-dealer and root-admission circuits at rank 25.
    assert_eq!(dealer.0.0.len(), 14_205_028);
    assert_eq!(&dealer.0.0[..4], &public.stmt_hash);
    drop(dealer);
}
