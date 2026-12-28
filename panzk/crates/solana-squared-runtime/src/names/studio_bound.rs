// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bound-key `ClosingBook` lane-18 (`Shown::Transmitted`) Studio admission and recursive
//! proving for private-seed mints (`studio_mint_bound`) and handovers (`studio_move_bound`).
//!
//! The account pins the three drawing word circuits (`agate`, `bloom`, `weave`) and the Move
//! word circuit (`move`), each bound to its own transition statement by `studio_mint_bound` /
//! `studio_move_bound`. The verified L1 statement covers the pinned word circuit
//! for the selected drawing or move. Translation from the RV64 source into
//! the word circuit is part of the trusted build.

use std::sync::{Arc, OnceLock};
use dsig_binfield::BinZkProfile;
use dsig_field::keccak::digest50_framed;
use panzk_zkvm::solana_squared::collection::{
    Book as Studio, CollectionKey, CollectionLeg, CollectionMove, Given, Handover, Record,
    piece_program, word_guest::{self, HandoverProof, WordGuest},
};
use panzk_zkvm::solana_squared::step::claims::Claim;
use panzk_zkvm::solana_squared::step::closing::directory::{
    Binding, Candidate, Frame, handover_streams, mint_streams,
};
use panzk_zkvm::solana_squared::step::closing::Place;
use panzk_zkvm::solana_squared::evidence::Proof;
use panzk_zkvm::solana_squared::step::{Auth, Batch, Moves, Root, StepLeg, Transaction, wide};
use panzk_zkvm::solana_squared::Digest;
use crate::book::unhex;
use super::bound::BoundDirectoryEnv;

/// Hard wire cap on a submitted hiding `WordGuest` (`Common128` `BinExt192`) proof.
pub const MAX_STUDIO_WORD_PROOF_BYTES: usize = 2 << 20;

/// The build embeds both Move files. The account pins the verifier descriptor.
/// The local registration checks their layout against the collection guest.
pub fn move_word_guest() -> Result<&'static WordGuest<'static>, String> {
    static GUEST: OnceLock<Result<WordGuest<'static>, String>> = OnceLock::new();
    GUEST.get_or_init(|| {
        WordGuest::delivery()
    }).as_ref().map_err(Clone::clone)
}

/// The node embeds the public circuit and order for each drawing. The account
/// registers each verifier descriptor. The browser checks a separate compiled
/// digest before using the fetched bytes with a private seed.
pub fn drawing_guest(kind: u8) -> Result<&'static WordGuest<'static>, String> {
    static GUESTS: [OnceLock<Result<WordGuest<'static>, String>>; 3] = [const { OnceLock::new() }; 3];
    let source = piece_program(kind).ok_or("unknown Studio drawing program")?;
    macro_rules! guest {
        ($name:literal) => {
            (
                include_bytes!(concat!(
                    "../../../panzk-zkvm/artifacts/rvlift_art/gen_art_",
                    $name,
                    "/guest.words.slbc"
                ))
                .as_slice(),
                include_bytes!(concat!(
                    "../../../panzk-zkvm/artifacts/rvlift_art/gen_art_",
                    $name,
                    "/guest.words.slrn"
                ))
                .as_slice(),
            )
        };
    }
    let guest = GUESTS.get(usize::from(kind)).ok_or("unregistered Studio drawing")?;
    guest.get_or_init(|| {
        let (key, order) = [guest!("agate"), guest!("bloom"), guest!("weave")][usize::from(kind)];
        let pin = WordGuest::registration(source, key, order);
        WordGuest::load(source, key, order, &pin)
    }).as_ref().map_err(Clone::clone)
}

/// Exact `collection::move_binding` context for a free Studio handover (`tx = [0; 50]`).
pub fn handover_context(
    key: &CollectionKey,
    studio_account: &Digest,
    h: &Handover,
) -> Result<Digest, String> {
    let after = Record {
        holder: h.holder,
        moves: h
            .before
            .moves
            .checked_add(1)
            .ok_or("a piece that moved too often")?,
        ..h.before
    };
    Ok(digest50_framed(
        b"solana-squared.collection.move/v1",
        &[
            &key.digest(),
            studio_account,
            &[0; 50],
            &h.number.to_le_bytes(),
            &h.before.leaf(),
            &after.leaf(),
            &h.envelope.digest(),
        ],
    ))
}

/// Decode, verify (`machine::record`), and record the four hiding verifier streams for a
/// Studio handover's `WordGuest` (`move_envelope`) proof.
pub fn verify_and_record_handover_streams(
    key: &CollectionKey,
    studio_account: &Digest,
    h: &Handover,
    word_proof_hex: &str,
) -> Result<[Vec<u64>; 4], String> {
    let trimmed = word_proof_hex.trim();
    if trimmed.len() > 2 * MAX_STUDIO_WORD_PROOF_BYTES {
        return Err("Studio handover word_proof_hex exceeds size limit".into());
    }
    let raw = unhex("word_proof_hex", trimmed)?;
    if raw.len() > MAX_STUDIO_WORD_PROOF_BYTES {
        return Err("Studio handover word proof exceeds size limit".into());
    }
    let proof = word_guest::Proof::decode(&raw)
        .ok_or_else(|| "invalid Studio handover word proof".to_string())?;
    let context = handover_context(key, studio_account, h)?;
    let public: Vec<u64> = h.public_words().to_vec();
    handover_streams(
        move_word_guest()?,
        &HandoverProof {
            proof,
            context,
            public,
        },
    )
}

/// One bound Studio mint or handover claim already appended to `batch`, awaiting lane-18
/// proof at batch seal time.
#[derive(Clone)]
pub(crate) struct PendingStudio {
    pub claim_idx: usize,
    pub binding: Binding,
    pub before_frame: Frame,
    pub after_frame: Frame,
    pub leg: Box<CollectionLeg>,
    pub streams: [Vec<u64>; 4],
    pub profile: BinZkProfile,
}

fn studio_salt(seq: u64, nonce: u64, slot: u64) -> Root {
    [seq, super::SALT, nonce, (slot << 8) | 5]
}

/// Admit a Studio mint (`Given::New`) or handover (`Given::On`) onto a bound-key
/// `L1ZkProof` account:
/// - Refuses any mint or handover missing or failing `word_proof_hex` against the pinned
///   word circuit (`gen_art_{agate,bloom,weave}` or `move_envelope`);
/// - Appends the single-leg `Moves::lamports(0)` `Auth::Claimed` transition to `batch`
///   and validates `Candidate::studio` before mutating `studio`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn prepare_studio(
    env: &BoundDirectoryEnv,
    inst: &Root,
    names: &super::Names,
    studio: &mut Arc<Studio>,
    given_bytes: &[u8],
    word_proof_hex: Option<&str>,
    profile: BinZkProfile,
    batch: &mut Batch,
    seq: u64,
) -> Result<(u64, Vec<u8>, PendingStudio), String> {
    let word_hex = word_proof_hex.ok_or("bound Studio piece requires word_proof_hex")?;
    let given = Given::from_bytes(given_bytes).ok_or("not a piece")?;
    let body = given.body();
    let studio_acct = super::studio_of(inst);
    let number = match &given {
        Given::New(_) => {
            if studio.state().count == super::STUDIO {
                return Err("the studio is full".into());
            }
            studio.state().count
        }
        Given::On(h) => h.number,
    };
    let streams = match &given {
        Given::New(p) => {
            if word_hex.len() > 2 * MAX_STUDIO_WORD_PROOF_BYTES {
                return Err("Studio mint word proof exceeds size limit".into());
            }
            let proof = word_guest::Proof::decode(&unhex("word_proof_hex", word_hex)?)
                .ok_or("invalid Studio mint word proof")?;
            mint_streams(drawing_guest(p.kind)?, &studio.key, &studio_acct, p, &proof)?
        }
        Given::On(h) => verify_and_record_handover_streams(&studio.key, &studio_acct, h, word_hex)?,
    };
    let leg = studio.place(given)?;
    let mut after_studio = Studio::clone(studio);
    after_studio.take(&studio_acct, &[0; 50], &leg, profile)?;

    let key = super::account();
    let held = super::held(batch.ledger()).ok_or("missing bound Studio account")?;
    let before_frame = env.frame(names, studio);
    let after_frame = env.frame(names, &after_studio);
    if held.vk != wide(&env.key.bound_vk()) {
        return Err("Studio account is not keyed with the deployed boundKey".into());
    }
    if held.commitment != wide(&before_frame.commitment()) {
        return Err("Studio account commitment disagrees with bound frame".into());
    }

    let slot = batch.ledger().slot;
    let salt = studio_salt(seq, held.nonce, slot);
    let tx = Transaction {
        salt,
        legs: vec![StepLeg {
            key,
            commitment: after_frame.commitment(),
            moves: Moves::lamports(0),
            auth: Auth::Claimed,
        }],
        ..Transaction::default()
    };
    batch
        .transaction(&tx)
        .map_err(|e| format!("bound Studio transaction: {e:?}"))?;
    let claim_idx = batch.claims().len() - 1;
    let claim = &batch.claims()[claim_idx];
    let Claim::Leg {
        key: ck,
        vk,
        before,
        commitment,
        moves,
        ..
    } = claim
    else {
        return Err("expected leg claim for bound Studio transition".into());
    };
    if *ck != key
        || *vk != env.key.bound_vk()
        || *before != before_frame.commitment()
        || *commitment != after_frame.commitment()
        || *moves != Moves::lamports(0)
    {
        return Err("bound Studio claim violates key, frame, or zero-move invariant".into());
    }
    let place = Place::of(inst, claim).ok_or("missing bound Studio claim place")?;
    let binding = Binding {
        instance: place.inst,
        tx: place.tx,
        account: place.key,
        nonce: place.nonce,
        slot: place.slot,
    };
    let cand = Candidate::studio(
        env.pins,
        env.descs.studio_keys,
        binding,
        before_frame,
        &leg,
        profile,
    )
    .map_err(|e| format!("bound Studio candidate: {e:?}"))?;
    if cand.after() != after_frame {
        return Err("bound Studio post-frame disagrees with candidate".into());
    }

    *studio = Arc::new(after_studio);
    Ok((
        number,
        body,
        PendingStudio {
            claim_idx,
            binding,
            before_frame,
            after_frame,
            leg: Box::new(leg),
            streams,
            profile,
        },
    ))
}

/// Build the VM-verified [`Proof::Directory`] (`DirectoryWork`) for one `PendingStudio`
/// (`studio_mint_bound` or `studio_move_bound`) so batch assembly stays fast and `prove_span`
/// generates the lane-18 `ProgramCall` (`SSQREG01`) off the actor thread.
pub(crate) fn show_studio(
    env: &BoundDirectoryEnv,
    inst: &Root,
    claim: &Claim,
    pending: &PendingStudio,
) -> Result<Proof, String> {
    let cand = Candidate::studio(
        env.pins,
        env.descs.studio_keys,
        pending.binding,
        pending.before_frame,
        &pending.leg,
        pending.profile,
    )
    .map_err(|e| format!("bound Studio candidate: {e:?}"))?;
    if cand.after() != pending.after_frame {
        return Err("bound Studio post-frame disagrees".into());
    }
    let (guest_idx, guest) = match &pending.leg.action {
        CollectionMove::Mint(m) => (
            m.piece.kind,
            env.descs
                .drawings
                .get(usize::from(m.piece.kind))
                .ok_or("unknown Studio drawing program")?,
        ),
        CollectionMove::Transfer(_) => (3u8, &env.descs.move_desc),
    };
    let shapes = std::array::from_fn(|i| env.descs.shapes[i].digest());
    let work = cand
        .studio_work(shapes, guest_idx, guest, pending.streams.clone())
        .map_err(|e| format!("bound Studio work: {e:?}"))?;
    work.check(inst, claim)
        .map_err(|e| format!("bound Studio work check: {e}"))?;
    Ok(Proof::Directory(Box::new(work)))
}
