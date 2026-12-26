// SPDX-License-Identifier: AGPL-3.0-or-later
//! The hiding order proof for `PanZk.Pool.RootFlowAdmission.relationBodyM`.

use super::super::{flow_curve::*, tape::Tape};
use super::{
    Hash, MAX_ROOT_GOODS, PrivateTape, RootOrder, RootOrderWitness, RootSystemFlowBook,
    append_words, key_id, residue_tape, transform_tape, turbo_shake_words_digest,
};
use dsig_binfield::{BinZkProfile, Destination};
use dsig_field::{
    keccak::{RC12, State, digest50_framed, round},
    rng::XofRng,
};
use dsig_slab::slab_circuit::{
    LoadedSlabCircuit, SlabCircuitProof, prove_slab_circuit, verify_slab_circuit,
};
use zeroize::{Zeroize, Zeroizing};

const GOOD_ASSETS_OFF: usize = 13;
const GOOD_CMS_OFF: usize = GOOD_ASSETS_OFF + 4 * MAX_ROOT_GOODS;
const GOOD_ACTIVE_OFF: usize = GOOD_CMS_OFF + 4 * MAX_ROOT_GOODS;
const BOUNDS_OFF: usize = GOOD_ACTIVE_OFF + MAX_ROOT_GOODS;
const OUTLAY_OFF: usize = BOUNDS_OFF + FLOW_DEGREE;
const SOURCE_BITS_OFF: usize = OUTLAY_OFF + FLOW_DEGREE;
const PARAMS_OFF: usize = SOURCE_BITS_OFF + 4 * MAX_ROOT_GOODS;
const LIMB_POLYS: usize = (FLOW_RANK + 1) * (FLOW_RANK + 1);
const STMT_WORDS: usize = PARAMS_OFF + 2 * LIMB_POLYS * FLOW_DEGREE;
const PUB_WORDS: usize = 4;

/// `"ssq/root-admit/stmt/v2\0\0"` as 3 little-endian 64-bit words (matching Lean `admitStmtPrefix`).
const ADMIT_STMT_PREFIX: [u64; 3] = [
    u64::from_le_bytes(*b"ssq/root"),
    u64::from_le_bytes(*b"-admit/s"),
    u64::from_le_bytes(*b"tmt/v2\0\0"),
];
const PREFIX: &[u8] = b"ssq/flow-curve/schedule/v1";
const U_BOUND: u64 = FLOW_EFF_U_ERR_BOUND as u64;
const W_BOUND: u64 = FLOW_EFF_W_ERR_BOUND as u64;

struct AdmissionStatement {
    stmt_hash: [u64; 4],
    words: Vec<u64>,
}

/// Public statement hashed into the compact 4-word `stmt_hash`: venue, cash, cash escrow cm,
/// lot cap, per-good asset IDs, per-good escrow cms, active good masks, slot ceilings, positive
/// marginal outlays, per-good source-slot bitmasks, and verifier-expanded NTT matrices/targets.
fn statement(
    book: &RootSystemFlowBook,
    key: &FlowEpochKey,
    ct: &FlowOrderCiphertext,
    good_escrow_cms: &[Hash],
    cap: u64,
) -> Result<AdmissionStatement, FlowError> {
    key.check_shape()?;
    if book.venue != ct.venue_id
        || cap == 0
        || cap > FLOW_MAX_AGGREGATE_LOTS
        || good_escrow_cms.len() != book.assets.len()
        || book.assets.len() > MAX_ROOT_GOODS
    {
        return Err(FlowError::InvalidParameters);
    }
    let mut words = Vec::with_capacity(STMT_WORDS);
    for h in [&book.venue, &book.cash, &ct.escrow_note_cm] {
        append_words(&mut words, h);
    }
    words.push(cap);
    for g in 0..MAX_ROOT_GOODS {
        let asset = book.assets.get(g).copied().unwrap_or([0; 32]);
        append_words(&mut words, &asset);
    }
    for g in 0..MAX_ROOT_GOODS {
        let cm = good_escrow_cms.get(g).copied().unwrap_or([0; 32]);
        append_words(&mut words, &cm);
    }
    for g in 0..MAX_ROOT_GOODS {
        words.push(if g < book.assets.len() { u64::MAX } else { 0 });
    }
    let n = book.channels.len() * book.tiers;
    words.resize(BOUNDS_OFF + n, cap);
    words.resize(BOUNDS_OFF + FLOW_DEGREE, 0);
    words.extend(
        book.channels
            .iter()
            .flat_map(|c| c.marginal.iter().map(|p| (*p).max(0) as u64)),
    );
    words.resize(OUTLAY_OFF + FLOW_DEGREE, 0);
    let mut source_bits = [0u64; 4 * MAX_ROOT_GOODS];
    for (c_idx, c) in book.channels.iter().enumerate() {
        if let Some(g) = c.source {
            for t in 0..book.tiers {
                let slot = c_idx * book.tiers + t;
                source_bits[g * 4 + slot / 64] |= 1u64 << (slot % 64);
            }
        }
    }
    words.extend_from_slice(&source_bits);
    debug_assert_eq!(words.len(), PARAMS_OFF);
    let a = expand_flow_matrix_ntt(&key.matrix_seed);
    let r_bias = crt_ntt256(&[[4, 4]; FLOW_DEGREE]);
    let e1_bias = crt_ntt256(&[[U_BOUND, U_BOUND]; FLOW_DEGREE]);
    let e2_bias = crt_ntt256(&[[W_BOUND, W_BOUND]; FLOW_DEGREE]);
    let u = ct.decompress_u()?;
    let w = ct.decompress_w()?;
    let rows = a.iter().chain(std::iter::once(&key.b_agg));
    let adjusted: Vec<_> = rows
        .clone()
        .enumerate()
        .map(|(i, row)| {
            let mut y = if i < FLOW_RANK {
                crt_poly_add(&crt_ntt256(&u[i]), &e1_bias)
            } else {
                crt_poly_add(&crt_ntt256(&w), &e2_bias)
            };
            for col in row.iter() {
                crt_ntt_pointwise_mul_acc(&mut y, col, &r_bias);
            }
            y
        })
        .collect();
    for limb in 0..2 {
        for poly in rows.clone().flat_map(|r| r.iter()).chain(&adjusted) {
            words.extend(poly.iter().map(|c| c[limb]));
        }
    }
    debug_assert_eq!(words.len(), STMT_WORDS);
    let stmt_hash = turbo_shake_words_digest(&ADMIT_STMT_PREFIX, &words);
    Ok(AdmissionStatement { stmt_hash, words })
}

fn effective_errors(
    key: &FlowEpochKey,
    ct: &FlowOrderCiphertext,
    opening: &FlowOrderWitness,
) -> Result<Zeroizing<Vec<u64>>, FlowError> {
    let a = expand_flow_matrix_ntt(&key.matrix_seed);
    let mut coeff = Zeroizing::new(Vec::with_capacity((2 * FLOW_RANK + 1) * FLOW_DEGREE));
    let mut r = Zeroizing::new(Vec::with_capacity(FLOW_RANK));
    for poly in opening.r_o.iter() {
        let mut raw = Zeroizing::new([[0u64; 2]; FLOW_DEGREE]);
        for (dst, &z) in raw.iter_mut().zip(poly) {
            if z.unsigned_abs() > 4 {
                return Err(FlowError::WitnessNormExceeded);
            }
            coeff.push((z + 4) as u64);
            *dst = i128_to_crt(i128::from(z));
        }
        r.push(crt_ntt256(&raw));
    }
    let u = ct.decompress_u()?;
    let w = ct.decompress_w()?;
    for (i, row) in a.iter().chain(std::iter::once(&key.b_agg)).enumerate() {
        let mut accum = Zeroizing::new([[0; 2]; FLOW_DEGREE]);
        for (a, z) in row.iter().zip(&*r) {
            crt_ntt_pointwise_mul_acc(&mut accum, a, z);
        }
        let product = Zeroizing::new(crt_intt256(&accum));
        let (residual, bound) = if i < FLOW_RANK {
            (crt_poly_sub(&u[i], &product), U_BOUND)
        } else {
            (
                crt_poly_sub(
                    &crt_poly_sub(&w, &product),
                    &opening.schedule.scaled_crt_poly(),
                ),
                W_BOUND,
            )
        };
        let residual = Zeroizing::new(residual);
        for &x in residual.iter() {
            let v = crt_reconstruct_centered(x);
            if v.unsigned_abs() > u128::from(bound) {
                return Err(FlowError::NttRelationFailed);
            }
            coeff.push((v + i128::from(bound)) as u64);
        }
    }
    Ok(coeff)
}

fn schedule_digest(t: &mut Tape, qty: &[u64]) -> [u64; 4] {
    let mut bytes = Zeroizing::new(Vec::with_capacity(16 * 136));
    bytes.extend_from_slice(PREFIX);
    bytes.extend(qty.iter().flat_map(|v| v.to_le_bytes()));
    bytes.push(0x1f);
    let padded_len = bytes.len().next_multiple_of(136);
    bytes.resize(padded_len, 0);
    *bytes.last_mut().unwrap() ^= 0x80;
    let mut state: State = [0; 25];
    for block in bytes.chunks_exact(136) {
        for (v, w) in state.iter_mut().zip(block.chunks_exact(8)) {
            *v ^= u64::from_le_bytes(w.try_into().unwrap());
        }
        t.words(state);
        for rc in RC12 {
            round(&mut state, rc);
            t.words(state);
        }
    }
    let digest = state[..4].try_into().unwrap();
    state.zeroize();
    digest
}

fn tape(
    stmt: &AdmissionStatement,
    opening: &RootOrderWitness,
    coeff: &[u64],
    words: usize,
) -> Option<PrivateTape> {
    let mut private = PrivateTape(Tape(Vec::with_capacity(words)));
    let t = &mut private.0;
    t.words(stmt.stmt_hash);
    t.0.extend_from_slice(&stmt.words);
    let qty = Zeroizing::new(
        opening
            .flow
            .schedule
            .buy_steps
            .iter()
            .chain(&opening.flow.schedule.sell_steps)
            .copied()
            .collect::<Vec<_>>(),
    );
    t.0.extend_from_slice(&qty);
    t.0.extend_from_slice(coeff);
    let note = &opening.flow.escrow_note;
    t.word(note.amount);
    append_words(&mut t.0, &note.owner_root);
    append_words(&mut t.0, &note.salt);
    for g in 0..MAX_ROOT_GOODS {
        let amt = opening.good_escrows.get(g).map_or(0, |n| n.amount);
        t.word(amt);
    }
    for g in 0..MAX_ROOT_GOODS {
        let owner = opening.good_escrows.get(g).map_or([0; 32], |n| n.owner_root);
        append_words(&mut t.0, &owner);
    }
    for g in 0..MAX_ROOT_GOODS {
        let salt = opening.good_escrows.get(g).map_or([0; 24], |n| n.salt);
        append_words(&mut t.0, &salt);
    }
    let dig = t.sponge_words_bank(&ADMIT_STMT_PREFIX, &stmt.words);
    if dig != stmt.stmt_hash {
        return None;
    }
    let io = &stmt.words;
    t.words([0, 1, 8, 2 * U_BOUND, 2 * W_BOUND]);
    let (mut volume, mut cost) = (0u64, 0u64);
    for (i, &n) in qty.iter().enumerate() {
        t.at_most(n, io[BOUNDS_OFF + i]);
        volume = t.add(volume, n)?;
        let outlay = t.mul_no_overflow(n, io[OUTLAY_OFF + i])?;
        cost = t.add(cost, outlay)?;
    }
    t.nonzero(volume);
    t.at_most(volume, io[12]);
    t.at_most(cost, note.amount);
    let digest = schedule_digest(t, &qty);
    let tag = t.sponge(
        FLOW_ESCROW_APP_TAG_DOMAIN,
        &[&io[..4], &digest, &[0][..]].concat(),
    );
    let mut body = Zeroizing::new(Vec::new());
    body.extend(&io[4..8]);
    body.push(note.amount);
    append_words(&mut body, &note.owner_root);
    body.extend(tag);
    append_words(&mut body, &note.salt);
    let cash_cm = t.sponge(b"DRGPN5\x01", &body);
    if cash_cm != io[8..12] {
        return None;
    }
    for g in 0..MAX_ROOT_GOODS {
        let mut good_need = 0u64;
        for (j, &n) in qty.iter().enumerate() {
            let bit = t.word((io[SOURCE_BITS_OFF + g * 4 + j / 64] >> (j % 64)) & 1);
            let mask = t.bit_mask(bit);
            let contrib = t.word(n & mask);
            good_need = t.add(good_need, contrib)?;
        }
        let active = io[GOOD_ACTIVE_OFF + g];
        if (!active) & good_need != 0 {
            return None;
        }
        let g_amt = opening.good_escrows.get(g).map_or(0, |n| n.amount);
        if good_need > g_amt {
            return None;
        }
        t.at_most(good_need, g_amt);
        let g_owner = opening.good_escrows.get(g).map_or([0; 32], |n| n.owner_root);
        let g_salt = opening.good_escrows.get(g).map_or([0; 24], |n| n.salt);
        let mut g_body = Zeroizing::new(Vec::new());
        g_body.extend(&io[GOOD_ASSETS_OFF + g * 4..GOOD_ASSETS_OFF + (g + 1) * 4]);
        g_body.push(g_amt);
        append_words(&mut g_body, &g_owner);
        g_body.extend(tag);
        append_words(&mut g_body, &g_salt);
        let g_cm = t.sponge(b"DRGPN5\x01", &g_body);
        for k in 0..4 {
            if (active & g_cm[k]) != io[GOOD_CMS_OFF + g * 4 + k] {
                return None;
            }
        }
    }
    for (j, &v) in coeff.iter().enumerate() {
        t.at_most(
            v,
            if j < FLOW_RANK * FLOW_DEGREE {
                8
            } else if j < 2 * FLOW_RANK * FLOW_DEGREE {
                2 * U_BOUND
            } else {
                2 * W_BOUND
            },
        );
    }
    for (limb, (q, psi)) in [(Q0, PSI0), (Q1, PSI1)].into_iter().enumerate() {
        let delta = (FLOW_DELTA % u128::from(q)) as u64;
        t.words([q, delta]);
        let mut roots = vec![1];
        for i in 1..=255u8 {
            roots.push(t.word(pow_mod(psi, u64::from(i.reverse_bits()), q)));
        }
        let mut hats = Vec::new();
        for poly in coeff.chunks_exact(FLOW_DEGREE) {
            hats.push(transform_tape(t, q, &roots, poly, false)?);
        }
        let msg = transform_tape(t, q, &roots, &qty, true)?;
        for row in 0..=FLOW_RANK {
            for k in 0..FLOW_DEGREE {
                let mut acc = hats[FLOW_RANK + row][k];
                for (col, z) in hats.iter().take(FLOW_RANK).enumerate() {
                    let prod = residue_tape(
                        t,
                        io[PARAMS_OFF + (limb * LIMB_POLYS + row * FLOW_RANK + col) * 256 + k],
                        z[k],
                        q,
                    )?;
                    acc = super::add_term(t, col, acc, prod, q)?;
                }
                if row == FLOW_RANK {
                    let message = residue_tape(t, delta, msg[k], q)?;
                    acc = t.add(acc, message)?;
                }
                if residue_tape(t, acc, 1, q)? != io[PARAMS_OFF + (limb * LIMB_POLYS + (FLOW_RANK + 1) * FLOW_RANK + row) * 256 + k]
                {
                    return None;
                }
            }
        }
    }
    Some(private)
}

/// Admission key for the 256-slot shape with cash + up to 8 source-good escrows and compact
/// 4-word (`32`-byte) `pubIo` commitment. The same circuit works for all venue parameters.
pub struct RootAdmissionKey(LoadedSlabCircuit);

impl RootAdmissionKey {
    pub fn load(slbc: &[u8], expected: &[u8; 50]) -> Result<Self, String> {
        let c = LoadedSlabCircuit::from_slbc_bytes(slbc)
            .map_err(|e| format!("order circuit: {e:?}"))?;
        if c.digest50() != expected || c.pub_io_len() != PUB_WORDS {
            return Err("wrong root admission key".into());
        }
        Ok(Self(c))
    }

    fn context(
        book: &RootSystemFlowBook,
        key: &FlowEpochKey,
        ct: &FlowOrderCiphertext,
        good_escrow_cms: &[Hash],
    ) -> [u8; 50] {
        let kid = key_id(key);
        let ct_bytes = ct.to_bytes();
        let mut parts: Vec<&[u8]> = vec![&book.venue, &kid, &ct_bytes];
        for cm in good_escrow_cms {
            parts.push(cm);
        }
        digest50_framed(b"ssq/root-book/admission/v2", &parts)
    }

    pub fn prove(
        &self,
        book: &RootSystemFlowBook,
        key: &FlowEpochKey,
        ct: &FlowOrderCiphertext,
        opening: &RootOrderWitness,
        lot_ceiling: u64,
        rng: &mut XofRng,
    ) -> Result<SlabCircuitProof, String> {
        let good_cms: Vec<Hash> = opening
            .good_escrows
            .iter()
            .map(dreggference_wire::pool5::DrgPool5Note::commitment)
            .collect();
        let stmt = statement(book, key, ct, &good_cms, lot_ceiling)
            .map_err(|e| format!("order statement: {e:?}"))?;
        let coeff = effective_errors(key, ct, &opening.flow)
            .map_err(|e| format!("order opening: {e:?}"))?;
        let w = tape(&stmt, opening, &coeff, self.0.num_words()).ok_or("invalid packed order")?;
        self.0
            .check_witness(&stmt.stmt_hash, &w.0.0)
            .map_err(|e| format!("order constraints: {e:?}"))?;
        prove_slab_circuit(
            &self.0,
            &stmt.stmt_hash,
            &w.0.0,
            &Self::context(book, key, ct, &good_cms),
            BinZkProfile::Standard128,
            Destination::Offchain,
            rng,
        )
        .map_err(|e| format!("order proof: {e:?}"))
    }

    /// A batcher checks the encrypted order, cash note, and every source-good escrow commitment
    /// without receiving their openings.
    pub fn admit(
        &self,
        book: &RootSystemFlowBook,
        key: &FlowEpochKey,
        ct: FlowOrderCiphertext,
        good_escrow_cms: Vec<Hash>,
        lot_ceiling: u64,
        proof: &SlabCircuitProof,
    ) -> Result<RootOrder, String> {
        let stmt = statement(book, key, &ct, &good_escrow_cms, lot_ceiling)
            .map_err(|e| format!("order statement: {e:?}"))?;
        verify_slab_circuit(
            &self.0,
            &stmt.stmt_hash,
            &Self::context(book, key, &ct, &good_escrow_cms),
            BinZkProfile::Standard128,
            Destination::Offchain,
            proof,
        )
        .map_err(|e| format!("order proof: {e:?}"))?;
        Ok(RootOrder {
            ciphertext: ct,
            good_escrow_cms,
            volume: lot_ceiling,
            key: key_id(key),
        })
    }
}

/// Exercise both layouts without generating a large proof or depending on a cached emitter run.
#[test]
fn full_rank_dealer_and_order_tapes() {
    use super::{BasisChannel, dealer_statement, dealer_tape};
    use dreggference_wire::pool5::DrgPool5Note;
    std::thread::Builder::new().stack_size(32 << 20).spawn(|| {
        let deal = FlowKeyDeal::deal_seeded([71; 32], 3, 2, 0, 0).unwrap();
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

        let goods = [[0x30; 32], [0x31; 32]];
        let book = RootSystemFlowBook::new([7; 32], [2; 32], goods.to_vec(), vec![
            BasisChannel { source: None, target: Some(0), marginal: vec![3, 2] },
            BasisChannel { source: Some(1), target: None, marginal: vec![-1, -3] },
        ], 1).unwrap();
        let lots = [0, 4, 3, 1];
        let terms = book.escrow_terms(&lots).unwrap();
        let note = |asset_id, amount, salt| DrgPool5Note {
            asset_id, amount, owner_root: [18; 32], app_tag: terms.app_tag, salt: [salt; 24],
        };
        let cash = note([2; 32], terms.cash, 97);
        let escrows = vec![note(goods[0], terms.goods[0], 98), note(goods[1], terms.goods[1], 99)];
        let cms: Vec<_> = escrows.iter().map(DrgPool5Note::commitment).collect();
        let (ct, opening) = book.encrypt(key, &lots, cash, escrows, &[5; 32]).unwrap();
        let stmt = statement(&book, key, &ct, &cms, 32).unwrap();
        let coeff = effective_errors(key, &ct, &opening.flow).unwrap();
        assert_eq!(coeff.len(), (2 * FLOW_RANK + 1) * FLOW_DEGREE);
        let witness = tape(&stmt, &opening, &coeff, 0).expect("all matrix rows and escrows");
        assert_eq!(witness.0.0.len(), 12_981_878);
        assert_eq!(&witness.0.0[..4], &stmt.stmt_hash);
    }).unwrap().join().unwrap();
}
