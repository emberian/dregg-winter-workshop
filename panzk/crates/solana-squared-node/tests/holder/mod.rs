// SPDX-License-Identifier: AGPL-3.0-or-later
//! What the holder of a credential makes of the JSON under `/credentials`, and of nothing else.

use dsig_binfield::BinZkProfile;
use panzk_zkvm::solana_squared::credentials::{Admission, Credential, CredentialPolicy, Presentation, present, pass_subject, present_machine, scope_id};
use panzk_zkvm::solana_squared::shielded_note::{bytes as root_bytes, words as root_words};
use panzk_zkvm::solana_squared::step::Root;
use panzk_zkvm::solana_squared::step::closing::credential_door::{claim_binding, pass_binding, vote_binding};
use panzk_zkvm::tab::{PqSignature, PqVerifierKey};
use panzk_zkvm::uniform_blind_vc::{IssuerRootAttestation, QuadMerkleTree, UNIFORM_CRED_DEPTH};
use serde_json::Value;

/// What `solana_squared_node::credentials` says of an act that was done before, to the letter.
pub const ACTED: &str = "This credential has already acted in this scope";

pub fn num(v: &Value) -> u64 {
    v.as_str().unwrap_or_else(|| panic!("a number in a text: {v}")).parse().unwrap()
}

pub fn bytes(v: &Value) -> Vec<u8> {
    hex::decode(v.as_str().unwrap_or_else(|| panic!("hex: {v}"))).unwrap()
}

pub fn hash(v: &Value) -> [u8; 32] {
    bytes(v).try_into().unwrap()
}

/// The policy of a venue. `told` is what `GET /credentials` says.
pub fn policy(told: &Value, venue: &str) -> CredentialPolicy {
    let p = &told["venues"][venue];
    assert_eq!(p["profile"], "standard128");
    CredentialPolicy {
        venue: hash(&p["venue"]),
        issuer: PqVerifierKey::MlDsa44 { public_key: bytes(&told["issuer"]) },
        schema_id: num(&p["schema"]),
        must_show: num(&p["must_show"]),
        shown: std::array::from_fn(|i| num(&p["shown"][i])),
        range: (num(&p["range"][0]), num(&p["range"][1])),
        association: p["association"].as_u64().map(|d| d as usize),
        profile: BinZkProfile::Standard128,
    }
}

/// The credential in `slot`, with its path in the tree that `GET /credentials/tree` has.
pub fn credential(told: &Value, tree: &Value, slot: u64, attrs: [u64; 6], blind: [u64; 3]) -> Credential {
    let mut t = QuadMerkleTree::new(UNIFORM_CRED_DEPTH);
    for (i, l) in tree["leaves"].as_array().unwrap().iter().enumerate() {
        t.set_leaf(i, hash(l)).unwrap();
    }
    let a = &tree["attestation"];
    let attestation = IssuerRootAttestation {
        issuer_vk: PqVerifierKey::MlDsa44 { public_key: bytes(&told["issuer"]) },
        issuer_epoch: num(&a["issuer_epoch"]),
        cred_root: hash(&a["cred_root"]),
        signature: PqSignature::MlDsa44(bytes(&a["signature"])),
    };
    let c = Credential { schema_id: num(&told["schema"]), attrs, blind, slot, path: t.path(slot as usize).unwrap(), attestation };
    assert_eq!(t.root(), c.attestation.cred_root, "the leaves make the issuer's tree");
    assert_eq!(hash(&tree["leaves"][slot as usize]), c.leaf(), "the leaf is this credential's");
    c
}

/// An admission to one act: `kind` in `window`, for `subject`.
#[allow(dead_code)]
pub fn act(p: &CredentialPolicy, c: &Credential, kind: &[u8], window: u64, subject: &[u8; 32], seed: u8) -> Result<Admission, String> {
    let presentation = present(p, c, &scope_id(&p.venue, kind, window), subject, None, [seed; 32])?;
    Ok(Admission { presentation: Presentation::UniformBlind(presentation), innocence: None })
}

/// A recursive `Common128` machine admission bound to a `CredentialDoor` vote action.
#[allow(clippy::too_many_arguments)]
pub fn act_vote_bound(
    p: &CredentialPolicy, c: &Credential, inst: Root, door_account: Root, poll: u64, choice: u64, subject: &[u8; 32], seed: u8,
) -> Result<Admission, String> {
    let scope = scope_id(&p.venue, b"poll", poll);
    let binding = root_bytes(&vote_binding(inst, door_account, poll, choice, root_words(&scope)));
    let presentation = present_machine(p, c, &scope, subject, &binding, None, [seed; 32])?;
    Ok(Admission { presentation: Presentation::UniformBlindMachine(presentation), innocence: None })
}

/// A recursive `Common128` machine admission bound to a `CredentialDoor` faucet claim action.
#[allow(clippy::too_many_arguments)]
pub fn act_claim_bound(
    p: &CredentialPolicy, c: &Credential, inst: Root, door_account: Root, day: u64, to: &[u8; 32], subject: &[u8; 32], seed: u8,
) -> Result<Admission, String> {
    let scope = scope_id(&p.venue, b"faucet", day);
    let binding = root_bytes(&claim_binding(inst, door_account, day, root_words(to), root_words(&scope)));
    let presentation = present_machine(p, c, &scope, subject, &binding, None, [seed; 32])?;
    Ok(Admission { presentation: Presentation::UniformBlindMachine(presentation), innocence: None })
}

/// A pass for the transaction `tx` until the slot `until`: a presentation without a scope, which has no tag.
#[allow(dead_code)]
pub fn pass_bound(p: &CredentialPolicy, c: &Credential, inst: Root, door_account: Root, tx: Root, until: u64, seed: u8) -> Result<Admission, String> {
    let binding = root_bytes(&pass_binding(inst, door_account, tx, until));
    let presentation = present_machine(p, c, &[0; 32], &pass_subject(&root_bytes(&tx), until), &binding, None, [seed; 32])?;
    Ok(Admission { presentation: Presentation::UniformBlindMachine(presentation), innocence: None })
}
