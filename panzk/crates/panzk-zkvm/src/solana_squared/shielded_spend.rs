// SPDX-License-Identifier: AGPL-3.0-or-later
//! A spend of a shielded note, proved by its owner and checked by a receiver: a hiding proof of Lean `Pool5Spend.pool5SpendCircuit 12`.
//!
//! It has two forms ([`Proven`]), of one statement and one circuit: one that whoever receives it checks at once, and one that the slab verifier on Solana checks in as
//! many transactions as it takes, for an account whose key names that program (`shielded_note::WayOut::legs`).
//!
//! The browser wallet's `prover.wasm` (`dreggference/web/wallet-ext/prover-wasm`) is this file.

use std::sync::OnceLock;

use dreggference_wire::pool_spend::QuadStep;
use dreggference_wire::pool5::{DrgPool5Note, POOL5_QUAD_DEPTH, Pool5InputWitness, Pool5SpendPublic, Pool5SpendWitness};
use dreggference_wire::pool5_banked::{BankedCircuit, bank_map, banked_sbf_vk, banked_slbc, prove_banked_sbf};
use dsig_binfield::{BinZkProfile, Destination};
use dsig_field::laps::Laps;
use dsig_field::rng::XofRng;
use dsig_slab::slab_circuit::{LoadedSlabCircuit, SlabCircuitProof, prove_slab_circuit};
use dsig_solana_wire::pcs::SolanaSecurityTier;
use dsig_solana_wire::prover::{ProvedSlab, encode_batched_statements, verify_solana_slab_host_min_tier};
use dsig_solana_wire::slab::PROOF_MAGIC;
use zeroize::Zeroizing;

use crate::checked;

use super::shielded_note::{Hash, Spending, bytes, owner_of, words};

/// Lean `Pool5Spend.pool5SpendCircuit 12`, its Keccak calls in one bank.
pub fn spend_circuit() -> &'static LoadedSlabCircuit {
    static C: OnceLock<LoadedSlabCircuit> = OnceLock::new();
    C.get_or_init(|| {
        let slbc = banked_slbc(BankedCircuit::Spend, POOL5_QUAD_DEPTH).expect("the spend circuit is emitted at this depth");
        let mut laps = Laps::start("spend");
        let circuit = LoadedSlabCircuit::from_slbc_bytes(slbc).expect("the spend circuit loads");
        laps.lap("the circuit read");
        circuit
    })
}

/// The key of the spend circuit on Solana, and the digest it is sealed under there.
pub fn l1_spend_key() -> (&'static [u8], [u8; 32]) {
    banked_sbf_vk(BankedCircuit::Spend, POOL5_QUAD_DEPTH).expect("the spend circuit lowers to the verifier on Solana")
}

/// A proof about an account's notes, in the form that its key asks for.
#[derive(Clone, Debug)]
pub enum Proven {
    /// Each member of the committee checks it.
    Here(SlabCircuitProof),
    /// The program on Solana checks it.
    OnL1(Vec<u8>),
}

/// The public words of a statement where they are a circuit's first.
fn placed(words: &[u64]) -> Vec<(u16, u64)> {
    (0..).zip(words.iter().copied()).collect()
}

/// The tier of the verifier on Solana that `profile` asks for.
pub fn tier(profile: BinZkProfile) -> SolanaSecurityTier {
    if profile == BinZkProfile::Standard128 { SolanaSecurityTier::Standard128 } else { SolanaSecurityTier::Everyday80 }
}

impl Proven {
    pub fn to_bytes(&self) -> Vec<u8> {
        match self {
            Proven::Here(p) => p.to_bytes(),
            Proven::OnL1(b) => b.clone(),
        }
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        if b.starts_with(PROOF_MAGIC) { Some(Proven::OnL1(b.to_vec())) } else { SlabCircuitProof::from_bytes(b).map(Proven::Here) }
    }

    pub fn byte_len(&self) -> usize {
        match self {
            Proven::Here(p) => p.byte_len(),
            Proven::OnL1(b) => b.len(),
        }
    }

    /// As the program on Solana is given it, of the statement `words` under the key with the digest `key`.
    pub fn slab(&self, key: [u8; 32], words: &[u64], profile: BinZkProfile) -> Option<ProvedSlab> {
        let Proven::OnL1(b) = self else { return None };
        let statements_root = encode_batched_statements(&[&placed(words)]).1;
        Some(ProvedSlab { proof_bytes: b.clone(), vk_digest: key, statements_root, batch_count: 1, security_tier: tier(profile).tag() })
    }

    /// Check it as that program does, by its code.
    pub fn check_l1(&self, (payload, key): (&'static [u8], [u8; 32]), words: &[u64], profile: BinZkProfile) -> Result<(), String> {
        let Proven::OnL1(raw) = self else { return Err("a proof that the program on Solana does not read".into()) };
        let check = move |p: &Self, words: &[u64]| {
            let p = p.slab(key, words, profile).ok_or("a proof that the program on Solana does not read")?;
            verify_solana_slab_host_min_tier(payload, &p, tier(profile)).map(|_| ()).map_err(|e| format!("the program on Solana refuses it: {e}"))
        };
        let of = checked::key("slab on Solana", &[&key, &words.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<_>>(), &[profile.id()], raw]);
        checked::once(of, || check(self, words), || {
            let (p, words) = (self.clone(), words.to_vec());
            Box::new(move || check(&p, &words))
        })
    }
}

/// A spend as a receiver sees it: which note, it does not learn.
#[derive(Clone, Debug)]
pub struct Spend {
    pub anchor: Hash,
    pub nullifiers: [Hash; 2],
    /// The notes it makes. The first of an intent is the intent note.
    pub made: [Hash; 3],
    pub proof: Proven,
}

impl Spend {
    /// The root, the two nullifiers, the three commitments, and the proof in its own form.
    pub fn to_bytes(&self) -> Vec<u8> {
        [&self.anchor[..], self.nullifiers.as_flattened(), self.made.as_flattened(), &self.proof.to_bytes()].concat()
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let (head, proof) = b.split_first_chunk::<192>()?;
        let at = |i: usize| <Hash>::try_from(&head[32 * i..32 * i + 32]).expect("32 bytes");
        Some(Spend { anchor: at(0), nullifiers: [at(1), at(2)], made: [at(3), at(4), at(5)], proof: Proven::from_bytes(proof)? })
    }

    /// The statement of a spend that takes `out` lamports out of the notes.
    pub fn words(&self, scope: &Hash, out: u64, binding: &Hash) -> Vec<u64> {
        self.words_of(scope, (&[0; 32], out), binding)
    }

    /// [`Self::words`] where `out` of `asset` is taken out. Where nothing is, no asset is seen.
    fn words_of(&self, scope: &Hash, (asset, out): (&Hash, u64), binding: &Hash) -> Vec<u64> {
        let public = Pool5SpendPublic {
            pool_root: self.anchor,
            pool_scope: *scope,
            nf0: self.nullifiers[0],
            nf1: self.nullifiers[1],
            cm_out: self.made,
            pub_asset: if out == 0 { [0; 32] } else { *asset },
            pub_out: out,
            binding: *binding,
        };
        public.public_words().to_vec()
    }

    /// [`Self::check_for`] receivers that check it at once.
    pub fn check(&self, scope: &Hash, out: u64, binding: &Hash, profile: BinZkProfile) -> Result<(), String> {
        self.check_for(scope, out, binding, profile, false)
    }

    /// Whether it is one of `scope`'s, takes `out` lamports out and is bound to `binding`; `l1` says which form its account's key asks for.
    pub fn check_for(&self, scope: &Hash, out: u64, binding: &Hash, profile: BinZkProfile, l1: bool) -> Result<(), String> {
        self.check_of(scope, (&[0; 32], out), binding, profile, l1)
    }

    /// [`Self::check_for`] where the notes are of `asset` and `out` of that is taken out.
    pub fn check_of(&self, scope: &Hash, of: (&Hash, u64), binding: &Hash, profile: BinZkProfile, l1: bool) -> Result<(), String> {
        let words = self.words_of(scope, of, binding);
        let mut laps = Laps::start("spend");
        let checked = match (&self.proof, l1) {
            (Proven::Here(p), false) => checked::slab(spend_circuit(), &words, binding, profile, p).map_err(|e| format!("a spend: {e}")),
            (p @ Proven::OnL1(_), true) => p.check_l1(l1_spend_key(), &words, profile).map_err(|e| format!("a spend: {e}")),
            _ => Err("a spend in another form than the account's key asks for".into()),
        };
        laps.lap("the proof checked as a receiver does");
        checked
    }
}

impl Spending {
    /// What a proof of this spend from `seed` is made with: its randomness, and the dummy second input
    /// used when `self.second` is `None`: its key, its guard and its note.
    fn made_with(&self, seed: [u8; 32]) -> (XofRng, Hash, Hash, DrgPool5Note) {
        let made = self.made.map(|n| n.commitment());
        let w0 = words(&self.owned.key);
        let w1 = self.second.as_ref().map(|sec| words(&sec.owned.key));
        let mut rng = match &w1 {
            None => XofRng::bound(seed, b"solana-squared/shielded-spend/v1", &[&self.binding, &self.root, made.as_flattened()], &[&w0]),
            Some(w1) => XofRng::bound(seed, b"solana-squared/shielded-spend/v1", &[&self.binding, &self.root, made.as_flattened()], &[&w0, w1]),
        };
        let mut fresh = || bytes(&std::array::from_fn(|_| rng.next_u64()));
        let (key, guard) = (fresh(), fresh());
        let dummy = DrgPool5Note::standard(self.owned.note.asset_id, 0, owner_of(&key, &guard), fresh()[..24].try_into().expect("24 bytes"));
        (rng, key, guard, dummy)
    }

    /// The second input of the spend proved from `seed`: its key, its guard and its note. Another proof about the same spend has the
    /// same second nullifier by it (`super::credentials::Innocence`).
    pub fn second_input(&self, seed: [u8; 32]) -> (Hash, Hash, DrgPool5Note) {
        if let Some(sec) = &self.second {
            return (sec.owned.key, sec.owned.guard, sec.owned.note);
        }
        let (_, key, guard, dummy) = self.made_with(seed);
        (key, guard, dummy)
    }

    /// Prove it, for receivers that check it at once.
    pub fn prove(&self, profile: BinZkProfile, seed: [u8; 32]) -> Result<Spend, String> {
        self.prove_for(profile, seed, false)
    }

    /// Prove it, for the program on Solana where `l1` says so.
    pub fn prove_for(&self, profile: BinZkProfile, seed: [u8; 32], l1: bool) -> Result<Spend, String> {
        let mut laps = Laps::start("spend");
        let (owned, asset) = (&self.owned, self.owned.note.asset_id);
        let (mut rng, key, guard, dummy) = self.made_with(seed);
        let empty = QuadStep { position: 0, siblings: [[0; 32]; 3] };
        let in1 = match &self.second {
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
            pool_root: self.root,
            pool_scope: self.scope,
            tx_asset_id: asset,
            in_notes: [
                Pool5InputWitness {
                    note: owned.note, is_dummy: false, leaf_idx: self.at.into(), sk_spend: owned.key, guardian_policy_root: owned.guard, path: self.path.clone(),
                },
                in1,
            ],
            out_notes: self.made,
            pub_out: self.out,
            binding: self.binding,
        };
        let (st, flat) = w.build_statement_and_trace().map_err(|e| format!("{e:?}"))?;
        let flat = Zeroizing::new(flat);
        laps.lap("the statement and the witness");
        if l1 {
            let entropy = bytes(&std::array::from_fn(|_| rng.next_u64()));
            let public = placed(&st.public_words());
            let p = prove_banked_sbf(BankedCircuit::Spend, POOL5_QUAD_DEPTH, &[&flat], &[&public], tier(profile), &entropy).ok_or("a spend that does not prove")?;
            return Ok(Spend { anchor: self.root, nullifiers: [st.nf0, st.nf1], made: st.cm_out, proof: Proven::OnL1(p.proof_bytes) });
        }
        let trace = bank_map(BankedCircuit::Spend, POOL5_QUAD_DEPTH).and_then(|m| m.bank(&flat)).ok_or("the spend's trace")?;
        drop(flat);
        laps.lap("the witness in the circuit's form");
        let proof = prove_slab_circuit(spend_circuit(), &st.public_words(), &trace, &self.binding, profile, Destination::Offchain, &mut rng)
            .map_err(|e| format!("a spend: {e:?}"))?;
        laps.lap("the proof");
        Ok(Spend { anchor: self.root, nullifiers: [st.nf0, st.nf1], made: st.cm_out, proof: Proven::Here(proof) })
    }
}
