// SPDX-License-Identifier: AGPL-3.0-or-later
//! Private DRGPOOL5 fold preparation. Public inputs come from the caller.
//! Each private witness is checked by the banked Lean spend circuit. The
//! projected conservation row does not replace that circuit. This module
//! provides no new spend admission path or network proof format.
//!
//! An outer prover must enforce verify_batch on the same ordered inputs.
//! Anchor membership, prior nullifier use and transaction policy remain
//! obligations of the ledger. Never send the private opening to a receiver.
#![forbid(unsafe_code)]

use std::{collections::BTreeSet, sync::OnceLock};

use dreggference_wire::pool5::{
    POOL5_QUAD_DEPTH, POOL5_SPEND_PUB_WORDS, Pool5SpendPublic, Pool5SpendWitness,
};
use dreggference_wire::pool5_banked::{BankedCircuit, bank_map};
use dsig_field::keccak::Shake256;
use dsig_slab::high_arity_ring_fold::{
    B, FoldError, FoldObligation, FoldOutput, FoldProof, Forms, HighArityProver, HighArityVerifier,
    MAX_ARITY, MIN_ARITY, Q, RelaxedRingInstance, RingKey,
};
use zeroize::Zeroizing;

use super::shielded_spend::spend_circuit;

const D: usize = 256;
const R: u64 = 17;
const PUB: usize = POOL5_SPEND_PUB_WORDS * 8;
const INPUT: usize = 128 + 1 + 8 + 32 + 32 + POOL5_QUAD_DEPTH * (1 + 3 * 32);
const IN_BASE: usize = PUB + 32;
const OUT_BASE: usize = IN_BASE + 2 * INPUT;
const PRODUCT: usize = OUT_BASE + 3 * 128;
const BYTES: usize = PRODUCT + 8;
// [constant 1, low nibble, high nibble, ... , zero padding].
const COLS: usize = (1 + 2 * BYTES).div_ceil(D);
const _: () = {
    assert!(1 + 2 * BYTES * 15 * 15 <= (B * B) as usize);
    assert!(POOL5_SPEND_PUB_WORDS == 37 && POOL5_QUAD_DEPTH == 12);
    assert!(panzk_sequencing::solana_squared::flow_curve::Q1 == Q);
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SpendFoldError {
    Batch,
    Scope,
    ReusedNullifier,
    Statement,
    Spend,
    Fold(FoldError),
}

impl From<FoldError> for SpendFoldError {
    fn from(e: FoldError) -> Self {
        Self::Fold(e)
    }
}

type Result<T> = core::result::Result<T, SpendFoldError>;

fn mul(x: u64, y: u64) -> u64 {
    (x as u128 * y as u128 % Q as u128) as u64
}

/// The public multiplier is always 1..16. The private decider checks
/// full-width conservation before evaluating the modular equation.
fn multiplier(x: &Pool5SpendPublic) -> u64 {
    1 + u64::from(x.nf0[0] & 15)
}

fn public_eval(x: &Pool5SpendPublic) -> u64 {
    x.public_words().into_iter().rev().fold(0, |mut y, w| {
        for i in (0..16).rev() {
            y = (mul(y, R) + ((w >> (4 * i)) & 15)) % Q;
        }
        y
    })
}

fn add_amount(f: &mut Vec<(usize, u64)>, offset: usize, positive: bool) {
    let mut weight = 1;
    for j in 0..16 {
        f.push((
            1 + 2 * offset + j,
            if positive { weight } else { Q - weight },
        ));
        weight = mul(weight, 16);
    }
}

fn key() -> &'static RingKey {
    static KEY: OnceLock<RingKey> = OnceLock::new();
    KEY.get_or_init(|| {
        let mut forms: Forms = Default::default();
        // The amount in a standard note body begins at byte 32. Dummy notes
        // have zero value under build_statement_and_trace.
        for i in 0..2 {
            add_amount(&mut forms[0], IN_BASE + i * INPUT + 32, true);
        }
        for i in 0..3 {
            add_amount(&mut forms[0], OUT_BASE + i * 128 + 32, false);
        }
        forms[1] = vec![(0, 1), (1 + 2 * 64, 1)]; // low nibble of public word 8
        add_amount(&mut forms[2], PRODUCT, true);
        let mut weight = 1;
        for i in 0..2 * PUB {
            forms[3].push((i + 1, weight));
            weight = mul(weight, R);
        }
        let mut seed = [0; 32];
        Shake256::new()
            .update(b"DRGPOOL5/lf3/ajtai/Q1/v1")
            .squeeze(&mut seed);
        RingKey::new(D, COLS, seed, R, forms).expect("fixed DRGPOOL5 opening dimensions")
    })
}

/// Every byte of the spend witness has a fixed position. Commit the preimage
/// from which the circuit trace is regenerated, including both paths, without
/// the intermediate Keccak states. The public words supply root/scope/out/binding.
fn checked_opening(x: &Pool5SpendPublic, w: &Pool5SpendWitness) -> Result<Zeroizing<Vec<i64>>> {
    if w.depth != POOL5_QUAD_DEPTH || w.in_notes.iter().any(|i| i.path.len() != POOL5_QUAD_DEPTH) {
        return Err(SpendFoldError::Spend);
    }
    let (statement, flat) = w
        .build_statement_and_trace()
        .map_err(|_| SpendFoldError::Spend)?;
    let flat = Zeroizing::new(flat);
    if x != &statement {
        return Err(SpendFoldError::Statement);
    }
    let trace = bank_map(BankedCircuit::Spend, POOL5_QUAD_DEPTH)
        .and_then(|map| map.bank(&flat))
        .ok_or(SpendFoldError::Spend)?;
    spend_circuit()
        .check_witness(&x.public_words(), &trace)
        .map_err(|_| SpendFoldError::Spend)?;

    let mut v = Zeroizing::new(Vec::with_capacity(key().width()));
    v.push(1);
    let mut put = |bytes: &[u8]| {
        for b in bytes {
            v.push(i64::from(b & 15));
            v.push(i64::from(b >> 4));
        }
    };
    for word in x.public_words() {
        put(&word.to_le_bytes());
    }
    put(&w.tx_asset_id);
    for inp in &w.in_notes {
        put(&inp.note.body_bytes());
        put(&[u8::from(inp.is_dummy)]);
        put(&inp.leaf_idx.to_le_bytes());
        put(&inp.sk_spend);
        put(&inp.guardian_policy_root);
        for step in &inp.path {
            put(&[step.position]);
            put(step.siblings.as_flattened());
        }
    }
    for note in &w.out_notes {
        put(&note.body_bytes());
    }
    put(&mul(multiplier(x), x.pub_out % Q).to_le_bytes());
    if v.len() != 1 + 2 * BYTES {
        return Err(SpendFoldError::Spend);
    }
    v.resize(key().width(), 0);
    Ok(v)
}

/// Client-facing public data. The verifier reconstructs all scalar claims
/// from the expected Pool5 statement, ignoring any purported proof metadata.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SymphonySpend {
    pub statement: Pool5SpendPublic,
    pub cm: Vec<u64>,
}

impl SymphonySpend {
    pub fn commit(statement: Pool5SpendPublic, w: &Pool5SpendWitness) -> Result<Self> {
        let v = checked_opening(&statement, w)?;
        let cm = key().ajtai_commit(&v)?;
        Ok(Self { statement, cm })
    }

    fn instance(&self) -> RelaxedRingInstance {
        let x = &self.statement;
        let a = x.pub_out % Q;
        let b = multiplier(x);
        RelaxedRingInstance {
            cm: self.cm.clone(),
            u_scalar: 1,
            x_pub: public_eval(x),
            r_pt: R,
            v_claim: [a, b, mul(a, b)],
            error: 0,
        }
    }
}

fn context(scope: &[u8; 32], clients: &[SymphonySpend]) -> Result<[u8; 32]> {
    if !(MIN_ARITY..=MAX_ARITY).contains(&clients.len()) {
        return Err(SpendFoldError::Batch);
    }
    let mut seen = BTreeSet::new();
    let mut s = Shake256::new();
    s.update(b"DRGPOOL5/lf3/ordered-statements/v1")
        .update(scope)
        .update(&(clients.len() as u64).to_le_bytes());
    for client in clients {
        let x = &client.statement;
        if &x.pool_scope != scope {
            return Err(SpendFoldError::Scope);
        }
        if client.cm.len() != key().commitment_bytes() / 8 || client.cm.iter().any(|&c| c >= Q) {
            return Err(SpendFoldError::Statement);
        }
        if !seen.insert(x.nf0) || !seen.insert(x.nf1) {
            return Err(SpendFoldError::ReusedNullifier);
        }
        s.update(&x.public_io());
    }
    let mut root = [0; 32];
    s.finalize_into(&mut root);
    Ok(root)
}

/// Ordered, externally supplied public inputs for the wrapper host.
pub struct SymphonyStatements<'a> {
    root: [u8; 32],
    clients: &'a [SymphonySpend],
    xs: Vec<RelaxedRingInstance>,
}

impl<'a> SymphonyStatements<'a> {
    pub fn new(scope: &[u8; 32], clients: &'a [SymphonySpend]) -> Result<Self> {
        let root = context(scope, clients)?;
        let xs = clients.iter().map(SymphonySpend::instance).collect();
        Ok(Self { root, clients, xs })
    }

    /// Public transcript replay. The private spend and opening relations
    /// must still be discharged against this exact list of statements.
    pub fn prepare<'b>(&'b self, claim: &'b FoldProof) -> Result<FoldObligation<'b>> {
        Ok(HighArityVerifier {
            key: key(),
            context: self.root,
        }
        .prepare(&self.xs, claim)?)
    }

    fn openings(&self, witnesses: &[Pool5SpendWitness]) -> Result<Vec<Zeroizing<Vec<i64>>>> {
        if self.clients.len() != witnesses.len() {
            return Err(SpendFoldError::Batch);
        }
        self.clients
            .iter()
            .zip(witnesses)
            .map(|(c, w)| checked_opening(&c.statement, w))
            .collect()
    }
}

/// Private material for one SemVM / ZKU1 wrapper. Only claim().outer_words()
/// is public. Keep the individual private inputs until the outer proof is made.
pub struct SymphonySpendBatch {
    output: FoldOutput,
}

impl SymphonySpendBatch {
    pub fn fold_batch(
        scope: &[u8; 32],
        clients: &[SymphonySpend],
        witnesses: &[Pool5SpendWitness],
    ) -> Result<Self> {
        let i = SymphonyStatements::new(scope, clients)?;
        let ws = i.openings(witnesses)?;
        let output = HighArityProver {
            key: key(),
            context: i.root,
        }
        .fold_batch(&i.xs, &ws)?;
        Ok(Self { output })
    }

    pub fn claim(&self) -> &FoldProof {
        &self.output.proof
    }
    pub fn private_opening(&self) -> &[i64] {
        self.output.private_opening()
    }

    /// The exact private decider, also suitable for checking an externally
    /// prepared claim. No path here accepts just a sumcheck and a digest.
    pub fn verify_batch(
        scope: &[u8; 32],
        clients: &[SymphonySpend],
        witnesses: &[Pool5SpendWitness],
        claim: &FoldProof,
        z: &[i64],
    ) -> Result<()> {
        let public = SymphonyStatements::new(scope, clients)?;
        let obligation = public.prepare(claim)?;
        let ws = public.openings(witnesses)?;
        obligation.check_batch(&ws, z)?;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dreggference_wire::pool5::{
        DrgPool5Note, Pool5InputWitness, SparsePool5Tree, pool5_owner_root, pool5_pk_prf,
    };

    const SCOPE: [u8; 32] = [0x4a; 32];

    fn fixture() -> Vec<Pool5SpendWitness> {
        let asset = [0x23; 32];
        let guard = [0x41; 32];
        let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
        let mut inputs = Vec::new();
        for i in 0..128u8 {
            let sk = [i + 1; 32];
            let owner = pool5_owner_root(&pool5_pk_prf(&sk), &guard);
            let n = DrgPool5Note::standard(asset, 5000, owner, [i; 24]);
            let (at, _) = tree.insert(n.commitment()).unwrap();
            inputs.push((at, n, sk));
        }
        let input = |(at, n, sk)| Pool5InputWitness {
            note: n,
            is_dummy: false,
            leaf_idx: u64::from(at),
            sk_spend: sk,
            guardian_policy_root: guard,
            path: tree.opening(at).unwrap().0,
        };
        (0..64u8)
            .map(|i| {
                let k = usize::from(i) * 2;
                let out = u64::from(i);
                Pool5SpendWitness {
                    depth: POOL5_QUAD_DEPTH,
                    pool_root: tree.root(),
                    pool_scope: SCOPE,
                    tx_asset_id: asset,
                    in_notes: [input(inputs[k]), input(inputs[k + 1])],
                    out_notes: [
                        DrgPool5Note::standard(asset, 6000 - out, [0x15; 32], [i; 24]),
                        DrgPool5Note::standard(asset, 3000, [0x27; 32], [i; 24]),
                        DrgPool5Note::standard(asset, 1000, [0x39; 32], [i; 24]),
                    ],
                    pub_out: out,
                    binding: [i; 32],
                }
            })
            .collect()
    }

    #[test]
    fn sixty_four_real_spends_and_tampering() {
        let mut ws = fixture();
        let mut clients: Vec<_> = ws
            .iter()
            .map(|w| {
                let (x, trace) = w.build_statement_and_trace().unwrap();
                drop(Zeroizing::new(trace));
                SymphonySpend::commit(x, w).unwrap()
            })
            .collect();
        let batch = SymphonySpendBatch::fold_batch(&SCOPE, &clients, &ws).unwrap();
        let proof = batch.claim();
        let z = batch.private_opening();
        assert_eq!(proof.rounds.len(), 6);
        assert_eq!(proof.outer_words().len() * 8, 6440);
        assert_eq!(clients[0].cm.len() * 8, 6144);
        SymphonySpendBatch::verify_batch(&SCOPE, &clients, &ws, proof, z).unwrap();
        assert_eq!(context(&[0; 32], &clients), Err(SpendFoldError::Scope));
        assert!(clients.iter().any(|c| multiplier(&c.statement) > 1));
        assert!(proof.rounds.iter().any(|m| m[2] != 0));
        let original = context(&SCOPE, &clients).unwrap();
        clients.swap(0, 1);
        assert_ne!(context(&SCOPE, &clients).unwrap(), original);
        assert_eq!(
            SymphonySpendBatch::verify_batch(&SCOPE, &clients, &ws, proof, z),
            Err(SpendFoldError::Fold(FoldError::Transcript))
        );
        clients.swap(0, 1);
        let backup = clients[0].clone();
        clients[0].statement.nf1 = clients[3].statement.nf0;
        assert_eq!(
            context(&SCOPE, &clients),
            Err(SpendFoldError::ReusedNullifier)
        );
        clients[0] = backup.clone();
        clients[0].statement.cm_out[1][3] ^= 1;
        assert_ne!(context(&SCOPE, &clients).unwrap(), original);
        assert_eq!(
            SymphonySpendBatch::verify_batch(&SCOPE, &clients, &ws, proof, z),
            Err(SpendFoldError::Fold(FoldError::Transcript))
        );
        clients[0] = backup.clone();
        clients[0].statement.binding[0] ^= 1;
        assert_ne!(context(&SCOPE, &clients).unwrap(), original);
        clients[0] = backup;
        ws.swap(0, 1);
        assert_eq!(
            SymphonySpendBatch::verify_batch(&SCOPE, &clients, &ws, proof, z),
            Err(SpendFoldError::Statement)
        );
        ws.swap(0, 1);
        ws[0].in_notes[0].path[0].siblings[1][0] ^= 1;
        assert_eq!(
            SymphonySpendBatch::verify_batch(&SCOPE, &clients, &ws, proof, z),
            Err(SpendFoldError::Spend)
        );
    }

    #[test]
    fn no_empty_or_partial_batch() {
        assert!(matches!(
            SymphonySpendBatch::fold_batch(&SCOPE, &[], &[]),
            Err(SpendFoldError::Batch)
        ));
        let mut w = fixture().remove(0);
        let x = w.build_statement_and_trace().unwrap().0;
        w.depth -= 1;
        assert!(matches!(
            SymphonySpend::commit(x, &w),
            Err(SpendFoldError::Spend)
        ));
    }
}
