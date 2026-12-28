// SPDX-License-Identifier: AGPL-3.0-or-later
//! The key of the directory's account, and the proofs of what a batch does to it. The key takes six shapes of proof and no signature: `directory_seal` closes a batch, `directory_edit`
//! checks a change with a proof of the program that ran it (`directory_edit_child`), and the others are of the doors and of the studio.
//!
//! The verifiers are read once from the deployed directory. None of them ever comes from a client's proof.

use std::sync::{Arc, Mutex};

use panzk_zkvm::sem_vm::SemTileCounts;
use panzk_zkvm::solana_squared::Account;
use panzk_zkvm::solana_squared::collection::Book as Studio;
use panzk_zkvm::solana_squared::oblivious_directory_account as od;
use panzk_zkvm::solana_squared::step::claims::{Claim, key_of};
use panzk_zkvm::solana_squared::step::closed::directory::Replay;
use panzk_zkvm::solana_squared::step::closing::directory::{
    BOUND_SHAPE_NAMES, Binding, clock::{Profile, name_child_room}, Candidate, DirectoryMeta, Doors as FrameDoors, EditWitness, Frame,
    Pins, StudioKeys, TagSet, authority_root, build_edit_child_arena,
    dir_authority_with_roster_digest, edit_child_room, execute_edit_child,
};
use panzk_zkvm::solana_squared::step::closing::ProvenKey;
use panzk_zkvm::solana_squared::step::{
    self, Auth, Batch, Moves, Root, StepLeg, Transaction, ZERO, short, wide,
};
use panzk_zkvm::verifier_machine::Descriptor;
use serde_json::{Value, json};

use panzk_zkvm::solana_squared::evidence::Proof;
use crate::config::{NetworkManifest, decode_hex_exact};
use crate::core::installed;

/// The verifiers of the account's six shapes, and of the proofs that those check in turn. Nothing changes them once they are loaded, and their digests are made then: a digest reads the whole
/// verifier, and `GET /state` and every edit ask for some.
pub(crate) struct BoundDescriptors {
    pub shapes: [Descriptor; BOUND_SHAPE_NAMES.len()],
    pub shape_digests: [Root; BOUND_SHAPE_NAMES.len()],
    pub cred_digest: Root,
    pub edit_desc: Descriptor,
    pub gate_desc: Descriptor,
    pub cred_desc: Descriptor,
    pub drawings: [Descriptor; 3],
    pub move_desc: Descriptor,
    pub studio_keys: StudioKeys,
}

impl BoundDescriptors {
    pub(crate) fn load(profile: Profile) -> Result<Arc<Self>, String> {
        type Cached = Option<(std::path::PathBuf, Arc<BoundDescriptors>)>;
        static CACHE: [Mutex<Cached>; Profile::ALL.len()] = [const { Mutex::new(None) }; Profile::ALL.len()];
        let dir = crate::core::sem_vm_dir()?;
        let mut guard = CACHE[profile as usize].lock().map_err(|e| format!("bound descriptor lock: {e}"))?;
        if let Some((_, cached)) = guard.as_ref().filter(|(path, _)| path == &dir) {
            return Ok(cached.clone());
        }
        let load = installed;
        let names = profile.shape_names();
        let shapes = [
            load(names[0])?,
            load(names[1])?,
            load(names[2])?,
            load(names[3])?,
            load(names[4])?,
            load(names[5])?,
        ];
        let edit_desc = load("directory_edit_child")?;
        let gate_desc = load("credential_gate_child")?;
        let cred_desc = load("credential")?;
        let move_desc = load("move")?;
        let drawings = [load("agate")?, load("bloom")?, load("weave")?];
        // Decode the deployed guest layouts once, while startup can still
        // report an incompatible build before advertising either Studio act.
        super::studio_bound::move_word_guest()?;
        for kind in 0..3 {
            super::studio_bound::drawing_guest(kind)?;
        }
        let studio_keys = StudioKeys([
            drawings[0].digest(), drawings[1].digest(), drawings[2].digest(), move_desc.digest(),
        ]);
        let loaded = Arc::new(Self {
            shape_digests: shapes.each_ref().map(|d| d.digest()),
            cred_digest: cred_desc.digest(),
            shapes,
            edit_desc,
            gate_desc,
            cred_desc,
            drawings,
            move_desc,
            studio_keys,
        });
        *guard = Some((dir, loaded.clone()));
        Ok(loaded)
    }
}

/// Network-specific bound-key configuration derived once at genesis and startup
/// strictly from `NetworkManifest` pins and deployed verifier descriptors (`P3`).
pub struct BoundDirectoryEnv {
    /// Use the direct proof for drained clock edits. Either proof is valid
    /// for the joint key. The ordinary key only takes the general edit.
    pub(crate) direct_clock: bool,
    /// Whether the key's first shape is the joint receiver of seals and clocks, whose seals have a heap of their own.
    joint: bool,
    /// The signatures that an edit may show, where the key takes an edit as one proof.
    direct: Option<usize>,
    pub(crate) descs: Arc<BoundDescriptors>,
    pub pins: Pins,
    pub key: ProvenKey,
    pub dir_authority: Root,
    pub home: [u8; 50],
    pub toprf_key_commit: [u8; 50],
    pub directory_epoch: u64,
    pub lease: od::LeasePolicy,
    pub roster_digest: Root,
}

impl BoundDirectoryEnv {
    /// The directory account of the network's genesis ledger already pins
    /// the exact ordered six descriptors and the configuration. No separate
    /// runtime switch can disagree with it, even after a cold restart.
    pub fn load(m: &NetworkManifest, inst: Root) -> Result<Self, String> {
        let ledger = m.genesis_ledger()?;
        let held = super::held(&ledger).ok_or("no directory account in genesis")?;
        let env = Profile::ALL.into_iter()
            .filter_map(|p| Self::for_genesis(m, inst, p).ok())
            .find(|e| held.vk == wide(&e.key.bound_vk()))
            .ok_or("the genesis directory key is of none of the descriptors that are installed here, or of other pins than the manifest's")?;
        if held.vk != wide(&env.key.bound_vk()) || held.commitment != wide(&env.genesis_frame().commitment()) {
            return Err("genesis directory key or frame disagrees with the installed descriptors and manifest pins".into());
        }
        Ok(env)
    }

    pub(crate) fn for_genesis(m: &NetworkManifest, inst: Root, profile: Profile) -> Result<Self, String> {
        let toprf_key_commit: [u8; 50] = match &m.directory_toprf_key_commit_hex {
            Some(h) if !h.trim().is_empty() => decode_hex_exact("directory_toprf_key_commit_hex", h)?,
            _ => [0u8; 50],
        };
        let lease = match &m.directory_lease {
            Some(l) => {
                if l.treasury == [0; 32]
                    || l.lamports < super::v2::MIN_DIRECTORY_LEASE_LAMPORTS
                    || l.slots == 0
                {
                    return Err(format!(
                        "a directory lease requires a non-zero treasury, price >= {} lamports (L1 exit rent floor), and positive term slots",
                        super::v2::MIN_DIRECTORY_LEASE_LAMPORTS
                    ));
                }
                od::LeasePolicy {
                    treasury: key_of(&l.treasury),
                    price: l.lamports,
                    max_term: l.slots,
                    grace_slots: l.grace_slots,
                }
            }
            None => od::LeasePolicy::DISABLED,
        };
        let roster_digest = match &m.directory_receipt_roster_hex {
            Some(h) if !h.trim().is_empty() => {
                key_of(&decode_hex_exact::<32>("directory_receipt_roster_hex", h)?)
            }
            _ => od::ReceiptRoster::EMPTY.commitment(),
        };
        Self::of(inst, toprf_key_commit, m.directory_epoch, lease, roster_digest, profile)
    }

    fn of(inst: Root, toprf_key_commit: [u8; 50], directory_epoch: u64, lease: od::LeasePolicy, roster_digest: Root, profile: Profile) -> Result<Self, String> {
        let descs = BoundDescriptors::load(profile)?;
        let home = super::v2::home(&super::Names::scope(&inst));
        let dir_authority =
            dir_authority_with_roster_digest(&toprf_key_commit, &home, lease, roster_digest);
        let pins = Pins {
            authority: authority_root(dir_authority, descs.cred_desc.digest()),
            edit: descs.edit_desc.digest(),
            gate: descs.gate_desc.digest(),
            studio: descs.studio_keys.pin(),
        };
        // Construct the registration from the exact descriptors loaded above.
        let key = ProvenKey {
            terms: pins.config(),
            shapes: descs.shapes.iter().map(Descriptor::digest).collect(),
            asset: 0,
        };
        Ok(Self {
            direct_clock: profile != Profile::Ordinary,
            joint: profile != Profile::Ordinary,
            direct: profile.direct().then(|| profile.signatures()),
            descs,
            pins,
            key,
            dir_authority,
            home,
            toprf_key_commit,
            directory_epoch,
            lease,
            roster_digest,
        })
    }

    pub fn genesis_directory(&self) -> od::Directory {
        let mut dir = od::Directory::genesis(self.toprf_key_commit, od::FORCE_WINDOW);
        dir.epoch = self.directory_epoch;
        dir
    }

    pub fn genesis_doors_frame(&self) -> FrameDoors {
        FrameDoors {
            standing: ZERO,
            history: ZERO,
            tags: TagSet::default().root(),
        }
    }

    pub fn frame_for(&self, dir: &od::Directory, meta: &DirectoryMeta, studio: &Studio) -> Frame {
        Frame {
            directory: Frame::directory_leaf(dir, meta.commitment()),
            studio: short(&studio.state().commitment()),
            doors: self.genesis_doors_frame().commitment(),
            config: self.pins.config(),
        }
    }

    pub fn frame(&self, names: &super::Names, studio: &Studio) -> Frame {
        let meta = names.v2.bound_meta();
        self.frame_for(&names.v2.machine, &meta, studio)
    }

    pub fn genesis_frame(&self) -> Frame {
        let dir = self.genesis_directory();
        let meta = DirectoryMeta::of_directory(&dir, 0, ZERO, ZERO);
        self.frame_for(&dir, &meta, &super::studio())
    }

    pub fn genesis_account(&self) -> (Root, Account) {
        (
            super::account(),
            step::account(&self.key.bound_vk(), &self.genesis_frame().commitment()),
        )
    }

    /// Opened bound `Frame` + `DirectoryMeta` + `Pins` for light clients (`names-wasm`)
    /// to verify directly against the L1-certified `VkAccount.commitment`.
    pub fn frame_json(&self, names: &super::Names, studio: &Studio) -> Value {
        let hex32 = |r: &Root| hex::encode(&wide(r)[..32]);
        let meta = names.v2.bound_meta();
        let frame = self.frame(names, studio);
        json!({
            "directory": hex32(&frame.directory),
            "meta": hex32(&meta.commitment()),
            "studio": hex32(&frame.studio),
            "doors": hex32(&frame.doors),
            "config": hex32(&frame.config),
            "authority": hex32(&self.pins.authority),
            "dirAuthority": hex32(&self.dir_authority),
            "credShape": hex32(&self.descs.cred_digest),
            "editPin": hex32(&self.pins.edit),
            "gatePin": hex32(&self.pins.gate),
            "studioPin": hex32(&self.pins.studio),
            "mailRoot": hex32(&meta.mail_root),
            "v2Chain": hex32(&meta.v2_chain),
            "liveCount": meta.live_count.to_string(),
            "nextFree": meta.next_free.to_string(),
            "metaSlot": meta.meta_slot.to_string(),
            "mailCount": meta.mail_count.to_string(),
            "graceSlots": self.lease.grace_slots.to_string(),
            "treasury": hex32(&self.lease.treasury),
            "lamports": self.lease.price.to_string(),
            "slots": self.lease.max_term.to_string(),
            "roster": hex32(&self.roster_digest),
        })
    }
}

/// Check what [`BoundDirectoryEnv::frame_json`] says against `state`, the commitment of the directory's account: `directory` is the digest of the directory's state, and `committee` the
/// commitment of its TOPRF committee.
pub(crate) fn opened(v: &Value, scope: &[u8; 32], directory: &[u8; 50], committee: &[u8; 50], state: &[u8; 50]) -> Result<(), String> {
    let root = |k: &str| -> Result<Root, String> { Ok(key_of(&decode_hex_exact::<32>(k, v[k].as_str().ok_or_else(|| format!("missing {k}"))?)?)) };
    let number = |k: &str| -> Result<u64, String> { v[k].as_str().and_then(|n| n.parse().ok()).ok_or_else(|| format!("missing {k}")) };
    let lease = od::LeasePolicy { treasury: root("treasury")?, price: number("lamports")?, max_term: number("slots")?, grace_slots: number("graceSlots")? };
    let of = dir_authority_with_roster_digest(committee, &super::v2::home(scope), lease, root("roster")?);
    let pins = Pins { authority: authority_root(of, root("credShape")?), edit: root("editPin")?, gate: root("gatePin")?, studio: root("studioPin")? };
    let frame = Frame { directory: step::h(short(directory), root("meta")?), studio: root("studio")?, doors: root("doors")?, config: pins.config() };
    if wide(&frame.commitment()) != *state {
        return Err("another directory than the settled account's".into());
    }
    Ok(())
}

/// One `DirectoryEdit` transition already appended to the batch's `StepBook` tape
/// (and VM-verified via `execute_edit_child`), awaiting deferred proving in `prove_span`.
#[derive(Clone)]
pub(crate) struct PendingBoundEdit {
    pub claim_idx: usize,
    pub binding: Binding,
    pub before_frame: Frame,
    pub after_frame: Frame,
    pub before_meta: DirectoryMeta,
    pub after_meta: DirectoryMeta,
    pub replay: Arc<Replay>,
    pub witness: Box<EditWitness>,
}

/// Deterministic salt for an unpaid single-leg bound directory transition
/// (`AdvanceClock`, `ScopedSecret`, `ScopedPublic`, unpaid `Update`, or `SealBatch`).
pub(crate) fn unpaid_salt(seq: u64, nonce: u64, slot: u64, kind: u64) -> Root {
    [seq, super::SALT, nonce, (slot << 8) | (kind & 0xff)]
}

/// Verify a newly appended `DirectoryEdit` claim against `Candidate::directory` and
/// execute the 20-region `DirectoryEditChild` VM (`execute_edit_child`) so both
/// proposers and committee members catch any invalid witness immediately.
/// Also enforces `P2`: the directory leg MUST carry `Moves::lamports(0)`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn prepare_edit(
    env: &BoundDirectoryEnv,
    inst: &Root,
    claim_idx: usize,
    claim: &Claim,
    before_frame: Frame,
    after_frame: Frame,
    before_meta: DirectoryMeta,
    after_meta: DirectoryMeta,
    replay: Replay,
    witness: EditWitness,
    run_vm: bool,
) -> Result<PendingBoundEdit, String> {
    let Claim::Leg { key, vk, before, commitment, moves, .. } = claim else {
        return Err("expected a leg claim for bound directory edit".into());
    };
    // P2: directory leg must bear 0 lamports and 0 sub-asset.
    if *key != super::account()
        || *vk != env.key.bound_vk()
        || *before != before_frame.commitment()
        || *commitment != after_frame.commitment()
        || *moves != Moves::lamports(0)
    {
        return Err("bound directory edit claim violates key, frame, or zero-move invariant".into());
    }
    let place = panzk_zkvm::solana_squared::step::closing::Place::of(inst, claim)
        .ok_or("missing bound directory claim place")?;
    let binding = Binding {
        instance: place.inst,
        tx: place.tx,
        account: place.key,
        nonce: place.nonce,
        slot: place.slot,
    };
    let cand = Candidate::directory(
        env.pins,
        binding,
        before_frame,
        [before_meta.commitment(), after_meta.commitment()],
        &replay,
    )
    .map_err(|e| format!("bound directory_edit candidate: {e:?}"))?;
    if cand.after() != after_frame {
        return Err("bound directory_edit post-frame disagrees with candidate".into());
    }
    if run_vm {
        let exec = execute_edit_child(
            env.pins,
            env.dir_authority,
            env.descs.cred_digest,
            binding,
            before_frame,
            after_frame,
            &before_meta,
            &after_meta,
            &replay,
            &witness,
        )
        .map_err(|e| format!("directory_edit_child VM refused edit: {e:?}"))?;
        let room = env.direct.map_or_else(edit_child_room, name_child_room);
        if !SemTileCounts::of(&exec).fits(&room) {
            return Err("more signatures than the directory's key has room for: a name shows its owner's and those of a threshold of seats".into());
        }
    }
    Ok(PendingBoundEdit {
        claim_idx,
        binding,
        before_frame,
        after_frame,
        before_meta,
        after_meta,
        replay: Arc::new(replay),
        witness: Box::new(witness),
    })
}

/// Build the VM-verified [`Proof::Directory`] (`DirectoryWork`) for one `PendingBoundEdit`
/// so batch assembly stays fast and `prove_span` proves `DirectoryEditChild` -> `directory_edit`
/// (`ProgramCall`, lane 18) off the actor thread.
pub(crate) fn show_pending_edit(
    env: &BoundDirectoryEnv,
    inst: &Root,
    claim: &Claim,
    pending: &PendingBoundEdit,
) -> Result<Proof, String> {
    let cand = Candidate::directory(
        env.pins,
        pending.binding,
        pending.before_frame,
        [
            pending.before_meta.commitment(),
            pending.after_meta.commitment(),
        ],
        &pending.replay,
    )
    .map_err(|e| format!("bound directory_edit candidate: {e:?}"))?;
    let (child_pre, child_post, child_arena) = build_edit_child_arena(
        env.pins,
        env.dir_authority,
        env.descs.cred_digest,
        pending.binding,
        pending.before_frame,
        pending.after_frame,
        &pending.before_meta,
        &pending.after_meta,
        &pending.replay,
        &pending.witness,
    )
    .map_err(|e| format!("build directory_edit_child arena: {e:?}"))?;
    let shapes = env.descs.shape_digests;
    let work = cand
        .edit_work(shapes, &env.descs.edit_desc, child_pre, child_post, child_arena)
        .map_err(|e| format!("bound directory_edit work: {e:?}"))?;
    let work = if env.direct_clock { work.prefer_direct_clock() } else { work };
    let work = if env.direct.is_some() { work.direct()? } else { work };
    work.check(inst, claim)
        .map_err(|e| format!("bound directory_edit work check: {e}"))?;
    Ok(Proof::Directory(Box::new(work)))
}

/// Append the closing `DirectorySeal` (`Action::SealBatch(slot)`, shape 0) transition to
/// `batch` and (when `prove == true`) attach its VM-verified [`Proof::Directory`] (`DirectoryWork`)
/// for lane 18 of the closing book (`prove_span`).
#[allow(clippy::too_many_arguments)]
pub(crate) fn append_directory_seal(
    env: &BoundDirectoryEnv,
    before_dir: &od::Directory,
    meta: &DirectoryMeta,
    studio: &Studio,
    batch: &mut Batch,
    proofs: &mut Vec<Option<Proof>>,
    seq: u64,
    slot: u64,
    prove: bool,
) -> Result<(), String> {
    let key = super::account();
    let held = super::held(batch.ledger()).ok_or("missing bound shared directory account")?;
    if held.vk != wide(&env.key.bound_vk()) {
        return Err("shared directory account is not keyed with the deployed boundKey".into());
    }
    let before_frame = env.frame_for(before_dir, meta, studio);
    if held.commitment != wide(&before_frame.commitment()) {
        return Err("shared directory account commitment disagrees with bound frame".into());
    }
    let action = od::Action::SealBatch(slot);
    let replay = Replay::new(before_dir, &od::NotarylessJudge::new(env.home), &action)?;
    let salt = unpaid_salt(seq, held.nonce, slot, 0);
    let binding = Binding::for_batch(batch, key, salt)
        .map_err(|e| format!("bound directory_seal binding: {e:?}"))?;
    let m = meta.commitment();
    let cand = Candidate::directory(env.pins, binding, before_frame, [m, m], &replay)
        .map_err(|e| format!("bound directory_seal candidate: {e:?}"))?;
    let after = cand.after();
    batch
        .transaction(&Transaction {
            salt,
            legs: vec![StepLeg {
                key,
                commitment: after.commitment(),
                moves: Moves::lamports(0),
                auth: Auth::Claimed,
            }],
            ..Transaction::default()
        })
        .map_err(|e| format!("bound directory_seal transaction: {e:?}"))?;
    if prove {
        let claim = batch.claims().last().ok_or("missing directory_seal claim")?;
        let shapes = env.descs.shape_digests;
        let work = cand
            .seal_work(shapes)
            .and_then(|w| if env.joint { w.joint_seal() } else { Ok(w) })
            .map_err(|e| format!("bound directory_seal work: {e:?}"))?;
        work.check(batch.instance(), claim)
            .map_err(|e| format!("bound directory_seal work check: {e}"))?;
        proofs.push(Some(Proof::Directory(Box::new(work))));
    } else {
        proofs.push(None);
    }
    Ok(())
}

/// The directory of a network that has no committee of its own, for tests of what needs no manifest.
#[cfg(test)]
pub(crate) fn test_env(inst: Root) -> BoundDirectoryEnv {
    test_env_for(inst, Profile::Ordinary)
}

#[cfg(test)]
pub(crate) fn test_env_for(inst: Root, profile: Profile) -> BoundDirectoryEnv {
    BoundDirectoryEnv::of(inst, [0; 50], 0, od::LeasePolicy::DISABLED, od::ReceiptRoster::EMPTY.commitment(), profile).unwrap()
}
