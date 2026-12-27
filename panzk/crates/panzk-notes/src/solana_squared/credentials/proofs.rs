// SPDX-License-Identifier: AGPL-3.0-or-later
//! The proofs a holder hands in at a venue, made on the holder's device: a presentation of a credential, and the innocence of a
//! note, with what a receiver checks of the proofs themselves.
//!
//! The browser wallet's prover (`dreggference/web/wallet-ext/prover-wasm`) includes this file.

use std::sync::OnceLock;

use dreggference_wire::pool5::DrgPool5Note;
use dreggference_wire::pool5_joinsplit::{
    POOL5_POI_BUS_SCHEMA_V1, Pool5JoinSplitForm, Pool5JoinSplitInput, Pool5JoinSplitPublic, Pool5JoinSplitRelayerTerms, Pool5JoinSplitWitness,
    pool5_joinsplit_banked_slbc,
};
use dreggference_wire::pool_spend::QuadStep;
use dsig_binfield::{BinZkProfile, Destination};
use dsig_field::rng::XofRng;
use dsig_slab::slab_circuit::{LoadedSlabCircuit, SlabCircuitProof, prove_slab_circuit, verify_slab_circuit};

use zeroize::Zeroizing;

use super::held::{Credential, CredentialPolicy, SetLists, Sets, UNLINKABLE_TRADE_SCOPE, context, short};
use super::shielded_note::{Consolidating, Hash, Spending};
use super::shielded_spend::Spend;
use crate::bushel_host::digest50;
use crate::pool5_joinsplit_poi::{BadDepositGapTree, CleanAssociationTree, PoiMode, Pool5PoiPublic, Pool5PoiWitness, prove_poi_uniform, verify_poi_uniform};
use crate::tab::TabSigner;
use crate::uniform_blind_vc::{
    UniformBlindVcCircuit, UniformBlindVcError, UniformBlindVcMachinePresentation, UniformBlindVcPresentation, UniformBlindVcWitness, UniformBusLink, UniformCapRecord, UniformCapRegistry,
    issuer_pk_digest,
};

/// The depth of the tree an ownership proof opens: a shielded account's.
pub const NOTE_DEPTH: usize = dreggference_wire::pool5::POOL5_QUAD_DEPTH;
/// The schema of the port a gated spend carries.
pub const PORT_SCHEMA: u64 = 0x5351_4352_4544_0001;
const OWNERSHIP: &[u8] = b"solana-squared/credential-ownership/v1";

/// The capability everybody presents under at a venue. Its key is made from the venue's name, so anybody has it.
pub struct Door {
    pub signer: TabSigner,
    pub cap: UniformCapRecord,
    pub registry: UniformCapRegistry,
}

pub fn door(venue: &Hash) -> Door {
    let signer = TabSigner::mldsa44(short(&digest50(b"solana-squared.credential-door/v1", &[venue])));
    let cap = UniformCapRecord::root(signer.party_id(), 0, u64::MAX, u64::MAX, 1, [0, 0]);
    let mut registry = UniformCapRegistry::new();
    registry.add_root(cap);
    Door { signer, cap, registry }
}

/// The root of a registry of no grants, which an issuer's word for an era names.
pub fn no_grants() -> Hash {
    UniformCapRegistry::new().root()
}

// --- What is handed in ---

/// The notes behind a spend, shown innocent: an ownership proof of the spend's own nullifiers, and an association proof of each input.
#[derive(Clone, Debug)]
pub struct Innocence {
    pub ownership: Pool5JoinSplitPublic,
    pub ownership_proof: SlabCircuitProof,
    pub association: [(Pool5PoiPublic, SlabCircuitProof); 2],
}

/// A presentation of a credential of a standard format: its outputs, and its proofs as `standard_vc::Presentation` writes them. Who
/// only carries it needs none of the code that checks it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StandardShown {
    pub scope_tag: Hash,
    pub bus_port_commit: Hash,
    pub proof: Vec<u8>,
}

/// A presentation of a credential of one of the kinds a venue may take (Lean `CredentialGate.Presentation`).
#[derive(Clone, Debug, PartialEq, Eq)]
#[allow(clippy::large_enum_variant)]
pub enum Presentation {
    /// Of an issuer that keeps a tree (`UniformBlindVcCircuit`, `Standard128` / `Everyday80`).
    UniformBlind(UniformBlindVcPresentation),
    /// Of an issuer that keeps a tree, proved under `Common128` (`CanopyPaths`, `BinExt192`) for
    /// `TransparentMachine` / `ClosingBook` lane-18 verification (`verifier/credential/verifier.desc`).
    UniformBlindMachine(UniformBlindVcMachinePresentation),
    /// Of an SD-JWT signed with ES256 (RFC 9901).
    StandardSdJwt(StandardShown),
    /// Of an ISO/IEC 18013-5 mobile document.
    StandardMdl(StandardShown),
    /// Of a document signed with post-quantum FIPS 204 `ML-DSA-65` (`standard_vc::DovetailPresentation`).
    DovetailMlDsa65(StandardShown),
}

impl Presentation {
    /// The credential's tag in the scope, and its port. They are the same two hashes for every kind, and nothing is known of them before the proof
    /// is checked.
    pub fn outputs(&self) -> (Hash, Hash) {
        match self {
            Presentation::UniformBlind(p) => (p.statement.scope_tag, p.statement.bus_port_commit),
            Presentation::UniformBlindMachine(p) => (p.statement.scope_tag, p.statement.bus_port_commit),
            Presentation::StandardSdJwt(p) | Presentation::StandardMdl(p) | Presentation::DovetailMlDsa65(p) => {
                (p.scope_tag, p.bus_port_commit)
            }
        }
    }

    pub fn uniform_blind(&self) -> Option<&UniformBlindVcPresentation> {
        if let Presentation::UniformBlind(p) = self { Some(p) } else { None }
    }

    pub fn uniform_blind_machine(&self) -> Option<&UniformBlindVcMachinePresentation> {
        if let Presentation::UniformBlindMachine(p) = self { Some(p) } else { None }
    }
}

/// What whoever comes to a venue hands in.
#[derive(Clone, Debug)]
pub struct Admission {
    pub presentation: Presentation,
    pub innocence: Option<Innocence>,
}

/// What whoever merges notes hands in at a gated venue: one presentation, and the innocence of the notes that are merged, two by two, the last alone when
/// their number is odd (`Consolidating::pairs`).
#[derive(Clone, Debug)]
pub struct MergeAdmission {
    pub presentation: Presentation,
    pub innocence: Vec<Innocence>,
}

/// The spend a gated admission is for, as the venue's account sees it.
#[derive(Clone, Copy, Debug)]
pub struct Spent<'a> {
    /// The account's scope ([`super::shielded_amm::Shielded::scope`]).
    pub scope: &'a Hash,
    pub spend: &'a Spend,
}

/// Why nobody comes in.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Refused {
    /// The issuer has no word for the tree the presentation is against, in this era.
    Stale,
    /// The issuer revoked the credential in this era.
    Revoked,
    /// The presentation does not verify under the policy: another issuer, another purpose, or no proof.
    Credential(String),
    /// The bounds proved of the first attribute are wider than the policy's.
    Range,
    /// An attribute the policy asks for is not shown, or is another.
    Attribute(usize),
    /// Another scope than the venue's, or no tag.
    Scope,
    /// The venue takes no credentials of this kind.
    Kind,
    /// The venue asks for innocence and the admission has none, or it is of another spend, other sets or another credential.
    Innocence(&'static str),
    AlreadyActed,
}

impl core::fmt::Display for Refused {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Refused::Stale => f.write_str("The issuer has renewed its list since this proof was made. Make it again."),
            Refused::Revoked => f.write_str("The issuer has revoked this credential."),
            Refused::Credential(e) => write!(f, "The credential's proof does not hold here: {e}"),
            Refused::Range => f.write_str("The proof does not show what this venue asks of the first attribute."),
            Refused::Attribute(i) => write!(f, "The proof does not show attribute {i} as this venue asks."),
            Refused::Scope => f.write_str("The proof is for another place than this."),
            Refused::Kind => f.write_str("This venue does not take this kind of credential."),
            Refused::Innocence(e) => write!(f, "The note is not shown innocent: {e}"),
            Refused::AlreadyActed => f.write_str("This credential has already acted in this scope"),
        }
    }
}

/// The two trees of a venue's sets, as their publisher made them.
pub fn trees(s: &SetLists) -> Result<(CleanAssociationTree, BadDepositGapTree), String> {
    let e = |e| format!("the venue's sets: {e:?}");
    let (mut clean, mut bad) = (CleanAssociationTree::new(s.depth).map_err(e)?, BadDepositGapTree::new(s.depth).map_err(e)?);
    s.clean.iter().try_for_each(|(at, cm)| clean.insert_clean(*at, *cm).map(drop)).map_err(e)?;
    s.bad.iter().try_for_each(|at| bad.sanction_deposit(*at)).map_err(e)?;
    Ok((clean, bad))
}

fn ownership_circuit() -> &'static LoadedSlabCircuit {
    static C: OnceLock<LoadedSlabCircuit> = OnceLock::new();
    C.get_or_init(|| {
        let slbc = pool5_joinsplit_banked_slbc(NOTE_DEPTH).expect("the JoinSplit circuit is emitted at this depth");
        LoadedSlabCircuit::from_slbc_bytes(slbc).expect("the JoinSplit circuit loads")
    })
}

/// What an ownership proof's binding must be: nothing leaves, and its memo is the credential's port.
fn ownership_terms(scope: &Hash, port: &Hash) -> Pool5JoinSplitRelayerTerms {
    Pool5JoinSplitRelayerTerms { recipient: [0; 32], relayer: [0; 32], relayer_fee: 0, public_withdraw_amount: 0, target_chain_scope: *scope, memo_hash: *port }
}

impl Innocence {
    /// Check it for `spent` and the port `port`, by the sets `sets` of depth `depth`.
    pub(super) fn check(&self, depth: usize, sets: &Sets, spent: &Spent<'_>, port: &Hash, profile: BinZkProfile) -> Result<(), Refused> {
        if [self.ownership.nf0, self.ownership.nf1] != spent.spend.nullifiers {
            return Err(Refused::Innocence("it is of another spend"));
        }
        self.check_held(depth, sets, spent.scope, &spent.spend.anchor, port, profile).map(drop)
    }

    /// Check it of notes of the tree with root `anchor`, under `scope`, whose owner names `memo`: what a reader checks who is shown that
    /// somebody holds innocent notes, and not which. The answer is the first note's name under `scope`: the same note has the same
    /// name there again, and another one under any other scope.
    pub fn check_held(&self, depth: usize, sets: &Sets, scope: &Hash, anchor: &Hash, memo: &Hash, profile: BinZkProfile) -> Result<Hash, Refused> {
        self.check_held_mode(depth, sets, scope, anchor, memo, PoiMode::Both, profile)
    }

    /// [`Self::check_held`] enforcing an explicit [`PoiMode`] (`CleanInclusion`, `BadGapExclusion`, or `Both`).
    pub fn check_held_mode(
        &self,
        depth: usize,
        sets: &Sets,
        scope: &Hash,
        anchor: &Hash,
        memo: &Hash,
        mode: PoiMode,
        profile: BinZkProfile,
    ) -> Result<Hash, Refused> {
        let (o, no) = (&self.ownership, Refused::Innocence);
        if o.pool_scope != *scope || o.pool_root != *anchor {
            return Err(no("it is of another spend"));
        }
        if *memo == [0; 32] || !o.verify_relayer_terms(&ownership_terms(scope, memo)) {
            return Err(no("it does not name this credential"));
        }
        let binding = o.relayer_recipient_binding;
        verify_slab_circuit(ownership_circuit(), &o.public_words(), &[OWNERSHIP, &binding[..]].concat(), profile, Destination::Offchain, &self.ownership_proof)
            .map_err(|_| no("the proof that the note is the spender's does not verify"))?;
        for (i, link) in [o.poi_link_commit0, o.poi_link_commit1].into_iter().enumerate() {
            let (st, proof) = &self.association[i];
            let asked = Pool5PoiPublic {
                pool_scope: o.pool_scope,
                bus_schema: POOL5_POI_BUS_SCHEMA_V1,
                poi_link_commit: link,
                clean_assoc_root: sets.clean_root,
                bad_gap_root: sets.bad_gap_root,
                mode,
            };
            if *st != asked {
                return Err(no("it is by other sets than the venue's are now"));
            }
            verify_poi_uniform(depth, st, profile, proof).map_err(|_| no("the association proof does not verify"))?;
        }
        Ok(o.nf0)
    }

    /// Prove that the notes `spending` takes are innocent by `clean` and `bad`, and that their owner names the credential behind `port`.
    /// `seed` is the seed the spend itself is proved from ([`Spending::prove`]), `entropy` is fresh.
    pub fn prove(
        spending: &Spending, seed: [u8; 32], clean: &CleanAssociationTree, bad: &BadDepositGapTree, port: &Hash, profile: BinZkProfile, entropy: [u8; 32],
    ) -> Result<Self, String> {
        Self::prove_mode(spending, seed, clean, bad, port, PoiMode::Both, profile, entropy)
    }

    /// [`Self::prove`] with an explicit [`PoiMode`] (`CleanInclusion`, `BadGapExclusion`, or `Both`).
    #[allow(clippy::too_many_arguments)]
    pub fn prove_mode(
        spending: &Spending, seed: [u8; 32], clean: &CleanAssociationTree, bad: &BadDepositGapTree, port: &Hash, mode: PoiMode, profile: BinZkProfile, entropy: [u8; 32],
    ) -> Result<Self, String> {
        Self::prove_held_mode(spending, spending.second_input(seed), clean, bad, port, mode, profile, entropy)
    }

    /// [`Self::prove`] with the second input given: for a note that is held and not spent, `spending` is of the note under the
    /// reader's scope, and the second input is any key, guard and empty note of theirs (ignored when `spending.second` is `Some`).
    pub fn prove_held(
        spending: &Spending, second: (Hash, Hash, DrgPool5Note), clean: &CleanAssociationTree, bad: &BadDepositGapTree, port: &Hash,
        profile: BinZkProfile, entropy: [u8; 32],
    ) -> Result<Self, String> {
        Self::prove_held_mode(spending, second, clean, bad, port, PoiMode::Both, profile, entropy)
    }

    /// [`Self::prove_held`] with an explicit [`PoiMode`] (`CleanInclusion`, `BadGapExclusion`, or `Both`).
    #[allow(clippy::too_many_arguments)]
    pub fn prove_held_mode(
        spending: &Spending, (key, guard, empty): (Hash, Hash, DrgPool5Note), clean: &CleanAssociationTree, bad: &BadDepositGapTree, port: &Hash,
        mode: PoiMode, profile: BinZkProfile, entropy: [u8; 32],
    ) -> Result<Self, String> {
        let (owned, depth) = (&spending.owned, clean.depth());
        if bad.depth() != depth {
            return Err("association sets of two depths".into());
        }
        let total = spending.input_amount().ok_or("spending input amounts overflow")?;
        let cm0 = owned.note.commitment();
        let w0 = super::shielded_note::words(&owned.key);
        let w1 = spending.second.as_ref().map(|sec| super::shielded_note::words(&sec.owned.key));
        let mut rng = match &w1 {
            None => XofRng::bound(entropy, b"solana-squared/credential-innocence/v1", &[&spending.binding, &spending.root, port], &[&w0]),
            Some(w1) => XofRng::bound(entropy, b"solana-squared/credential-innocence/v1", &[&spending.binding, &spending.root, port], &[&w0, w1]),
        };
        let [salt0, salt1, out_salt, e0, e1]: [Hash; 5] = std::array::from_fn(|_| super::shielded_note::bytes(&std::array::from_fn(|_| rng.next_u64())));
        let nothing = QuadStep { position: 0, siblings: [[0; 32]; 3] };
        let salt24 = |s: &Hash, i: u8| -> [u8; 24] {
            let mut out: [u8; 24] = s[..24].try_into().expect("24 bytes");
            out[0] ^= i;
            out
        };
        let in1 = match &spending.second {
            Some(sec) => Pool5JoinSplitInput {
                is_dummy: false,
                sk_spend: sec.owned.key,
                guardian_policy_root: sec.owned.guard,
                note: sec.owned.note,
                leaf_idx: sec.at.into(),
                path: sec.path.clone(),
                bus_salt: salt1,
            },
            None => Pool5JoinSplitInput { is_dummy: true, sk_spend: key, guardian_policy_root: guard, note: empty, leaf_idx: 0, path: vec![nothing; NOTE_DEPTH], bus_salt: salt1 },
        };
        let w = Pool5JoinSplitWitness {
            depth: NOTE_DEPTH,
            pool_root: spending.root,
            pool_scope: spending.scope,
            tx_asset_id: owned.note.asset_id,
            inputs: [
                Pool5JoinSplitInput {
                    is_dummy: false, sk_spend: owned.key, guardian_policy_root: owned.guard, note: owned.note, leaf_idx: spending.at.into(), path: spending.path.clone(), bus_salt: salt0,
                },
                in1,
            ],
            // The same total value under the same owner. These notes are of no tree.
            out_note0: DrgPool5Note::standard(owned.note.asset_id, total, owned.note.owner_root, salt24(&out_salt, 0)),
            out_note1: DrgPool5Note::standard(owned.note.asset_id, 0, owned.note.owner_root, salt24(&out_salt, 1)),
            relayer_terms: ownership_terms(&spending.scope, port),
        };
        let (ownership, _, trace) = w.build_statement_and_trace_in(Pool5JoinSplitForm::Banked).map_err(|e| format!("the ownership proof: {e:?}"))?;
        let trace = Zeroizing::new(trace);
        let binding = ownership.relayer_recipient_binding;
        let ownership_proof =
            prove_slab_circuit(ownership_circuit(), &ownership.public_words(), &trace, &[OWNERSHIP, &binding[..]].concat(), profile, Destination::Offchain, &mut rng)
                .map_err(|e| format!("the ownership proof: {e:?}"))?;
        let real_poi = |at: u32, cm: Hash, bus_salt: Hash| -> Result<Pool5PoiWitness, String> {
            let (assoc_leaf_idx, clean_path) = if mode.requires_clean() {
                clean.inclusion_proof(at.into(), cm).map_err(|_| "The note is not in the venue's clean set.")?
            } else {
                (0u64, vec![nothing; depth])
            };
            let (bad_gap_lo, bad_gap_hi, gap_slot_idx, gap_path) = if mode.requires_gap() {
                bad.exclusion_proof(at.into()).map_err(|_| "The note is in the venue's bad set.")?
            } else {
                (0u64, u64::MAX, 0u64, vec![nothing; depth])
            };
            Ok(Pool5PoiWitness {
                depth,
                pool_scope: spending.scope,
                bus_schema: POOL5_POI_BUS_SCHEMA_V1,
                clean_assoc_root: clean.root(),
                bad_gap_root: bad.root(),
                mode,
                is_dummy: false,
                note_cm: cm,
                deposit_leaf_idx: at.into(),
                bus_salt,
                assoc_leaf_idx,
                clean_path,
                bad_gap_lo,
                bad_gap_hi,
                gap_slot_idx,
                gap_path,
            })
        };
        let poi0 = real_poi(spending.at, cm0, salt0)?;
        let poi1 = match &spending.second {
            Some(sec) => real_poi(sec.at, sec.owned.note.commitment(), salt1)?,
            None => Pool5PoiWitness::dummy_for_joinsplit(depth, spending.scope, clean.root(), bad.root(), mode, empty.commitment(), 0, salt1),
        };
        let prove = |w: &Pool5PoiWitness, e: Hash| prove_poi_uniform(w, profile, e).map_err(|e| format!("the association proof: {e:?}"));
        let association = [prove(&poi0, e0)?, prove(&poi1, e1)?];
        if association[0].0.poi_link_commit != ownership.poi_link_commit0 || association[1].0.poi_link_commit != ownership.poi_link_commit1 {
            return Err("the association proofs are of other links".into());
        }
        Ok(Innocence { ownership, ownership_proof, association })
    }
}

/// Make a recursive `Common128` (`CanopyPaths`, `BinExt192`) presentation of `c` bound to `binding`
/// for `TransparentMachine` (`verifier/credential/verifier.desc`) / `ClosingBook` lane-18 verification.
pub fn present_machine(
    policy: &CredentialPolicy, c: &Credential, scope: &Hash, subject: &Hash, binding: &Hash, port: Option<[u8; 32]>, seed: [u8; 32],
) -> Result<UniformBlindVcMachinePresentation, String> {
    let mut door = door(&policy.venue);
    let wit = UniformBlindVcWitness {
        schema_id: c.schema_id,
        issuer_epoch: c.attestation.issuer_epoch,
        issuer_pk_digest: issuer_pk_digest(&c.attestation.issuer_vk),
        attrs: c.attrs,
        holder_blind: c.blind,
        cred_leaf_idx: c.slot,
        cred_path: c.path.clone(),
        cred_root: c.attestation.cred_root,
        disclose_mask: policy.must_show,
        range_lo: policy.range.0,
        range_hi: policy.range.1,
        scope: (*scope != UNLINKABLE_TRADE_SCOPE).then_some(*scope),
        root_cap: door.cap,
        cap_hops: Vec::new(),
        bus_link: port.map(|bus_salt| UniformBusLink { bus_schema: PORT_SCHEMA, bus_salt }),
    };
    let circuit = UniformBlindVcCircuit::load().map_err(|e| format!("{e:?}"))?;
    circuit.present_machine(&wit, &door.registry, c.attestation.clone(), &mut door.signer, &context(policy, scope, subject), binding, seed).map_err(|e| match e {
        UniformBlindVcError::RangeViolated => "This credential does not have what the venue asks of its first attribute.".to_string(),
        e => format!("The credential was not presented: {e:?}"),
    })
}

/// Make a presentation of `c` at a venue under `policy`, for `subject` in `scope`. It shows what the policy asks to see and proves
/// the policy's own bounds. With `port`, it carries a port another proof can name.
pub fn present(policy: &CredentialPolicy, c: &Credential, scope: &Hash, subject: &Hash, port: Option<[u8; 32]>, seed: [u8; 32]) -> Result<UniformBlindVcPresentation, String> {
    let mut door = door(&policy.venue);
    let wit = UniformBlindVcWitness {
        schema_id: c.schema_id,
        issuer_epoch: c.attestation.issuer_epoch,
        issuer_pk_digest: issuer_pk_digest(&c.attestation.issuer_vk),
        attrs: c.attrs,
        holder_blind: c.blind,
        cred_leaf_idx: c.slot,
        cred_path: c.path.clone(),
        cred_root: c.attestation.cred_root,
        disclose_mask: policy.must_show,
        range_lo: policy.range.0,
        range_hi: policy.range.1,
        scope: (*scope != UNLINKABLE_TRADE_SCOPE).then_some(*scope),
        root_cap: door.cap,
        cap_hops: Vec::new(),
        bus_link: port.map(|bus_salt| UniformBusLink { bus_schema: PORT_SCHEMA, bus_salt }),
    };
    let circuit = UniformBlindVcCircuit::load().map_err(|e| format!("{e:?}"))?;
    circuit.present(&wit, &door.registry, c.attestation.clone(), &mut door.signer, &context(policy, scope, subject), policy.profile, seed).map_err(|e| match e {
        UniformBlindVcError::RangeViolated => "This credential does not have what the venue asks of its first attribute.".to_string(),
        e => format!("The credential was not presented: {e:?}"),
    })
}

/// What a holder hands in with the spend `spending`, proved from `seed`: a presentation with a port, and with association the
/// notes' innocence by `sets`.
pub fn admission_for_spend(
    policy: &CredentialPolicy, c: &Credential, _era: u64, spending: &Spending, seed: [u8; 32], sets: Option<(&CleanAssociationTree, &BadDepositGapTree)>, entropy: [u8; 32],
) -> Result<Admission, String> {
    let mut rng = XofRng::bound(entropy, b"solana-squared/credential-admission/v1", &[&spending.binding, &spending.root], &[&c.blind[..]]);
    let mut fresh = || super::shielded_note::bytes(&std::array::from_fn(|_| rng.next_u64()));
    let (salt, e1, e2) = (fresh(), fresh(), fresh());
    let presentation = present(policy, c, &UNLINKABLE_TRADE_SCOPE, &spending.nullifier(), Some(salt), e1)?;
    let port = presentation.statement.bus_port_commit;
    let innocence = match (policy.association, sets) {
        (None, _) => None,
        (Some(_), None) => return Err("The venue asks for the note's innocence.".into()),
        (Some(_), Some((clean, bad))) => Some(Innocence::prove(spending, seed, clean, bad, &port, policy.profile, e2)?),
    };
    Ok(Admission { presentation: Presentation::UniformBlind(presentation), innocence })
}

/// What a holder hands in with the consolidation `merging`, proved from `seed`: a presentation with a port for the first note's nullifier, and with
/// association the innocence of every note that is merged, by `sets`. A note that is not in the clean set, or is in the bad one, is an error.
pub fn admission_for_merge(
    policy: &CredentialPolicy, c: &Credential, merging: &Consolidating, seed: [u8; 32], sets: Option<(&CleanAssociationTree, &BadDepositGapTree)>, entropy: [u8; 32],
) -> Result<MergeAdmission, String> {
    let nullifiers = merging.nullifiers();
    let subject = nullifiers.first().ok_or("A merge of no notes.")?;
    let mut rng = XofRng::bound(entropy, b"solana-squared/credential-merge/v1", &[&merging.binding, &merging.root, nullifiers.as_flattened()], &[&c.blind[..]]);
    let mut fresh = || super::shielded_note::bytes(&std::array::from_fn(|_| rng.next_u64()));
    let (salt, e1) = (fresh(), fresh());
    let presentation = present(policy, c, &UNLINKABLE_TRADE_SCOPE, subject, Some(salt), e1)?;
    let port = presentation.statement.bus_port_commit;
    let innocence = match (policy.association, sets) {
        (None, _) => Vec::new(),
        (Some(_), None) => return Err("The venue asks for the notes' innocence.".into()),
        (Some(_), Some((clean, bad))) => merging.pairs().iter().map(|pair| Innocence::prove(pair, seed, clean, bad, &port, policy.profile, fresh())).collect::<Result<_, _>>()?,
    };
    Ok(MergeAdmission { presentation: Presentation::UniformBlind(presentation), innocence })
}

// --- Bytes ---

const MAGIC: &[u8; 5] = b"SQAD2";
const MERGE_MAGIC: &[u8; 5] = b"SQAM1";
/// The most bytes of a standard presentation.
const STANDARD: usize = 4 << 20;

fn put_blob(out: &mut Vec<u8>, b: &[u8]) {
    out.extend((b.len() as u32).to_le_bytes());
    out.extend(b);
}

fn take<'a>(b: &mut &'a [u8], n: usize) -> Option<&'a [u8]> {
    let (head, rest) = b.split_at_checked(n)?;
    *b = rest;
    Some(head)
}

fn take_blob<'a>(b: &mut &'a [u8]) -> Option<&'a [u8]> {
    let n = u32::from_le_bytes(take(b, 4)?.try_into().ok()?) as usize;
    take(b, n)
}

fn take_hash(b: &mut &[u8]) -> Option<Hash> {
    take(b, 32)?.try_into().ok()
}

fn take_u64(b: &mut &[u8]) -> Option<u64> {
    Some(u64::from_le_bytes(take(b, 8)?.try_into().ok()?))
}

fn ownership_bytes(o: &Pool5JoinSplitPublic) -> Vec<u8> {
    let mut out = [o.pool_root, o.pool_scope, o.nf0, o.nf1, o.cm_out0, o.cm_out1, o.pub_asset].concat();
    out.extend([o.public_withdraw_amount.to_le_bytes(), o.relayer_fee.to_le_bytes()].concat());
    out.extend([o.relayer_recipient_binding, o.poi_link_commit0, o.poi_link_commit1].concat());
    out
}

const POI_MODE_MAGIC: &[u8; 5] = b"SQPM1";

pub fn poi_mode_of(m: u8) -> Option<PoiMode> {
    match m {
        0 => Some(PoiMode::CleanInclusion),
        1 => Some(PoiMode::BadGapExclusion),
        2 => Some(PoiMode::Both),
        _ => None,
    }
}

impl Innocence {
    fn put(&self, out: &mut Vec<u8>) {
        out.extend(ownership_bytes(&self.ownership));
        put_blob(out, &self.ownership_proof.to_bytes());
        for (st, proof) in &self.association {
            out.extend([st.clean_assoc_root, st.bad_gap_root].concat());
            put_blob(out, &proof.to_bytes());
        }
    }

    fn read_mode(b: &mut &[u8], mode: PoiMode) -> Option<Self> {
        let ownership = Pool5JoinSplitPublic {
            pool_root: take_hash(b)?,
            pool_scope: take_hash(b)?,
            nf0: take_hash(b)?,
            nf1: take_hash(b)?,
            cm_out0: take_hash(b)?,
            cm_out1: take_hash(b)?,
            pub_asset: take_hash(b)?,
            public_withdraw_amount: take_u64(b)?,
            relayer_fee: take_u64(b)?,
            relayer_recipient_binding: take_hash(b)?,
            poi_link_commit0: take_hash(b)?,
            poi_link_commit1: take_hash(b)?,
        };
        let ownership_proof = SlabCircuitProof::from_bytes(take_blob(b)?)?;
        let mut one = |link: Hash| {
            let st = Pool5PoiPublic {
                pool_scope: ownership.pool_scope,
                bus_schema: POOL5_POI_BUS_SCHEMA_V1,
                poi_link_commit: link,
                clean_assoc_root: take_hash(b)?,
                bad_gap_root: take_hash(b)?,
                mode,
            };
            Some((st, SlabCircuitProof::from_bytes(take_blob(b)?)?))
        };
        let association = [one(ownership.poi_link_commit0)?, one(ownership.poi_link_commit1)?];
        Some(Innocence { ownership, ownership_proof, association })
    }

    fn read(b: &mut &[u8]) -> Option<Self> {
        Self::read_mode(b, PoiMode::Both)
    }

    /// The ownership statement and proof, and each association statement's roots and proof. The rest of those statements is the
    /// receiver's. Legacy `PoiMode::Both` keeps exact byte layout; non-`Both` modes carry a `SQPM1` mode prefix.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        let mode = self.association[0].0.mode;
        if mode != PoiMode::Both || self.association[1].0.mode != PoiMode::Both {
            out.extend_from_slice(POI_MODE_MAGIC);
            out.push(mode.as_u64() as u8);
        }
        self.put(&mut out);
        out
    }

    pub fn from_bytes(mut b: &[u8]) -> Option<Self> {
        let mode = if let Some(rest) = b.strip_prefix(POI_MODE_MAGIC) {
            let (&m, tail) = rest.split_first()?;
            b = tail;
            poi_mode_of(m)?
        } else {
            PoiMode::Both
        };
        let i = Self::read_mode(&mut b, mode)?;
        b.is_empty().then_some(i)
    }
}

impl Presentation {
    /// The kind, and the presentation (`UVP1`; or the two outputs and `SVP1`).
    fn put(&self, out: &mut Vec<u8>) -> Result<(), String> {
        let (kind, standard) = match self {
            Presentation::UniformBlind(p) => {
                out.push(0);
                put_blob(out, &p.to_wire_bytes().map_err(|e| format!("{e:?}"))?);
                (0, None)
            }
            Presentation::UniformBlindMachine(p) => {
                out.push(0);
                put_blob(out, &p.to_wire_bytes().map_err(|e| format!("{e:?}"))?);
                (0, None)
            }
            Presentation::StandardSdJwt(p) => (1, Some(p)),
            Presentation::StandardMdl(p) => (2, Some(p)),
            Presentation::DovetailMlDsa65(p) => (3, Some(p)),
        };
        if let Some(p) = standard {
            out.push(kind);
            out.extend([p.scope_tag, p.bus_port_commit].concat());
            put_blob(out, &p.proof);
        }
        Ok(())
    }

    fn read(b: &mut &[u8]) -> Option<Self> {
        let standard = |b: &mut &[u8]| {
            let shown = StandardShown { scope_tag: take_hash(b)?, bus_port_commit: take_hash(b)?, proof: take_blob(b)?.to_vec() };
            (shown.proof.len() <= STANDARD).then_some(shown)
        };
        Some(match take(b, 1)? {
            [0] => {
                let blob = take_blob(b)?;
                if blob.len() >= 5 && &blob[..4] == b"UVP1" && blob[4] == BinZkProfile::Common128.id() {
                    Presentation::UniformBlindMachine(UniformBlindVcMachinePresentation::from_wire_bytes(blob).ok()?)
                } else {
                    Presentation::UniformBlind(UniformBlindVcPresentation::from_wire_bytes(blob).ok()?)
                }
            }
            [1] => Presentation::StandardSdJwt(standard(b)?),
            [2] => Presentation::StandardMdl(standard(b)?),
            [3] => Presentation::DovetailMlDsa65(standard(b)?),
            _ => return None,
        })
    }
}

impl MergeAdmission {
    /// The most proofs of innocence: one for every two notes of a consolidation.
    pub const MOST: usize = dreggference_wire::pool5::POOL5_CONSOLIDATE_INPUTS.div_ceil(2);

    /// `SQAM1`, the presentation as an [`Admission`] has it, how many proofs of innocence follow, and each ([`Innocence::to_bytes`]).
    pub fn to_bytes(&self) -> Result<Vec<u8>, String> {
        if self.innocence.len() > Self::MOST {
            return Err("more proofs of innocence than a consolidation has pairs of notes".into());
        }
        let mut out = MERGE_MAGIC.to_vec();
        self.presentation.put(&mut out)?;
        out.push(self.innocence.len() as u8);
        self.innocence.iter().for_each(|i| i.put(&mut out));
        Ok(out)
    }

    pub fn from_bytes(mut b: &[u8]) -> Option<Self> {
        let b = &mut b;
        if take(b, MERGE_MAGIC.len())? != MERGE_MAGIC {
            return None;
        }
        let presentation = Presentation::read(b)?;
        let n = usize::from(take(b, 1)?[0]);
        if n > Self::MOST {
            return None;
        }
        let innocence = (0..n).map(|_| Innocence::read(b)).collect::<Option<Vec<_>>>()?;
        b.is_empty().then_some(MergeAdmission { presentation, innocence })
    }
}

impl Admission {
    /// `SQAD2`, the kind, the presentation (`UVP1`; or the two outputs and `SVP1`), and a byte that says whether innocence follows
    /// ([`Innocence::to_bytes`]).
    pub fn to_bytes(&self) -> Result<Vec<u8>, String> {
        let mut out = MAGIC.to_vec();
        self.presentation.put(&mut out)?;
        out.push(self.innocence.is_some() as u8);
        if let Some(i) = &self.innocence {
            i.put(&mut out);
        }
        Ok(out)
    }

    pub fn from_bytes(mut b: &[u8]) -> Option<Self> {
        let b = &mut b;
        if take(b, MAGIC.len())? != MAGIC {
            return None;
        }
        let presentation = Presentation::read(b)?;
        let innocence = match take(b, 1)? {
            [0] => None,
            [1] => Some(Innocence::read(b)?),
            _ => return None,
        };
        b.is_empty().then_some(Admission { presentation, innocence })
    }
}
