// SPDX-License-Identifier: AGPL-3.0-or-later
//! A frozen vault that checks notes itself takes an ordinary Pool5 spend.
//! Shared by the ledger and the browser's escape prover.

use super::{Hash, Spending, bytes, owner_of, words};
use dreggference_wire::pool5::{DrgPool5Note, POOL5_QUAD_DEPTH, Pool5InputWitness, Pool5SpendWitness};
use dreggference_wire::pool5_banked::{BankedCircuit, prove_banked_sbf};
use dreggference_wire::pool_spend::QuadStep;
use dsig_field::rng::XofRng;
use dsig_solana_wire::pcs::SolanaSecurityTier;
use dsig_solana_wire::prover::ProvedSlab;

/// A note on its way out of a frozen vault: the spend as the vault is told it, and its proof for the slab verifier on Solana.
#[derive(Clone, Debug)]
pub struct Leaving {
    /// Who is paid on Solana, and how much.
    pub to: Hash,
    pub out: u64,
    pub anchor: Hash,
    pub nullifiers: [Hash; 2],
    pub made: [Hash; 3],
    /// The proof, and the statements root that the verifier's receipt is for.
    pub proof: ProvedSlab,
}

impl Leaving {
    /// Prove `s`, a spend bound to `to` (`Shielded::leaving`), at `tier`. Made by the note's owner, who keeps its key.
    pub fn prove(s: &Spending, to: &Hash, tier: SolanaSecurityTier, seed: [u8; 32]) -> Result<Self, String> {
        if s.path.len() != POOL5_QUAD_DEPTH || s.second.as_ref().is_some_and(|sec| sec.path.len() != POOL5_QUAD_DEPTH) {
            return Err("the program of a frozen vault reads an opening of depth 12".into());
        }
        let made = s.made.map(|n| n.commitment());
        let w0 = words(&s.owned.key);
        let w1 = s.second.as_ref().map(|sec| words(&sec.owned.key));
        let mut rng = match &w1 {
            None => XofRng::bound(seed, b"solana-squared/shielded-leave/v1", &[&s.binding, &s.root, made.as_flattened()], &[&w0]),
            Some(w1) => XofRng::bound(seed, b"solana-squared/shielded-leave/v1", &[&s.binding, &s.root, made.as_flattened()], &[&w0, w1]),
        };
        let mut fresh = || bytes(&std::array::from_fn(|_| rng.next_u64()));
        let (key, guard) = (fresh(), fresh());
        let dummy = DrgPool5Note::standard(s.owned.note.asset_id, 0, owner_of(&key, &guard), fresh()[..24].try_into().expect("24 bytes"));
        let empty = QuadStep { position: 0, siblings: [[0; 32]; 3] };
        let in1 = match &s.second {
            Some(sec) => Pool5InputWitness {
                note: sec.owned.note,
                is_dummy: false,
                leaf_idx: sec.at.into(),
                sk_spend: sec.owned.key,
                guardian_policy_root: sec.owned.guard,
                path: sec.path.clone(),
            },
            None => Pool5InputWitness { note: dummy, is_dummy: true, leaf_idx: 0, sk_spend: key, guardian_policy_root: guard, path: vec![empty; POOL5_QUAD_DEPTH] },
        };
        let w = Pool5SpendWitness {
            depth: POOL5_QUAD_DEPTH,
            pool_root: s.root,
            pool_scope: s.scope,
            tx_asset_id: s.owned.note.asset_id,
            in_notes: [
                Pool5InputWitness {
                    note: s.owned.note, is_dummy: false, leaf_idx: s.at.into(), sk_spend: s.owned.key, guardian_policy_root: s.owned.guard, path: s.path.clone(),
                },
                in1,
            ],
            out_notes: s.made,
            pub_out: s.out,
            binding: s.binding,
        };
        let (st, flat) = w.build_statement_and_trace().map_err(|e| format!("{e:?}"))?;
        let flat = zeroize::Zeroizing::new(flat);
        let public: Vec<(u16, u64)> = st.public_words().into_iter().enumerate().map(|(i, w)| (i as u16, w)).collect();
        let proof = prove_banked_sbf(BankedCircuit::Spend, POOL5_QUAD_DEPTH, &[&flat], &[&public], tier, &fresh()).ok_or("a spend's proof for Solana")?;
        if proof.statements_root != st.statements_root() {
            return Err("a proof of another statement".into());
        }
        Ok(Leaving { to: *to, out: s.out, anchor: s.root, nullifiers: [st.nf0, st.nf1], made: st.cm_out, proof })
    }

    /// The spend as a run begins with it (`dsig_solana_wire::note_out::SPEND`): whom it pays, how much, its root, its nullifiers and the
    /// notes it makes. The account's key ([`Shielded::key_shown`]) and its record in the settled state come after.
    pub fn shown(&self) -> Vec<u8> {
        [&self.to[..], &self.out.to_le_bytes(), &self.anchor, self.nullifiers.as_flattened(), self.made.as_flattened()].concat()
    }
}
