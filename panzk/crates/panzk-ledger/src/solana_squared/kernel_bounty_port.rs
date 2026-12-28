// SPDX-License-Identifier: AGPL-3.0-or-later
//! Host side of the bound lane-18 SemVM books (`BOOKS`) for `(SLBC, SLRN)` kernel bounty accounts
//! (`PanZk.Zkvm.KernelBountyLeg`).
//!
//! Each account's `ProvenKey` pins the descriptors of its four books ([`BOOKS`])
//! and `terms = short(&KernelTerms::digest())` with `asset = 0`. The account commitment matches
//! `KernelContract::commitment_at_weight` bit-for-bit, with `floor = None` (zero `Claim::Floor`).

use std::collections::HashSet;

use dsig_slab::word_ops::ShiftOp;

use super::{KernelContract, KernelMove, KernelPayout, KernelTerms};
use crate::bushel_host::digest50;
use crate::sem_vm::{SemExecution, SemOutcome, SemTileCounts, SemVmProgram, StateAbi, TableOpening};
use crate::solana_squared::bounty_hunter::{
    Circuit, Def, Form, KernelInput, Kind, Mul, Order, Pass, Row, check_measured, decode_passes,
};
use crate::solana_squared::evidence::VkDesc;
use crate::solana_squared::step::claims::{Claim, key_of, vk_of};
use crate::solana_squared::step::closing::{Place, ProgramCall, ProvenKey, ProvenLeg};
use crate::solana_squared::step::last_wire::{LastOpening, LastWireProof};
use crate::solana_squared::step::{LIMIT, Moves, Root, home_of, short, tx_of};
use crate::verifier_machine::Descriptor;
use dsig_solana_wire::ledger_run::{Crossing, owed};

pub const BOOKS: [&str; 4] = ["ssq_kernel_fund", "ssq_kernel_improve", "ssq_kernel_pay", "ssq_kernel_refund"];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Entry {
    Fund = 0,
    Improve = 1,
    /// The owner takes principal out.
    Pay = 2,
    /// The sponsor takes back what no prize can reach.
    Refund = 3,
}

impl Entry {
    pub fn index(self) -> usize {
        self as usize
    }

    pub fn name(self) -> &'static str {
        BOOKS[self.index()]
    }
}

/// Bound lane-18 `ProvenKey` for a kernel bounty account with `terms`.
pub fn proven_key(shapes: Vec<Root>, terms: &KernelTerms) -> ProvenKey {
    ProvenKey { shapes, terms: short(&terms.digest()), asset: 0 }
}

/// The ledger account that the ed25519 signer `pk` makes with the commitment `first`.
pub fn signer_home(pk: &[u8; 32], first: &Root) -> Root {
    home_of(&vk_of(&VkDesc::Signer(*pk)), None, first, 0)
}

/// Exact TurboShake12 sponge activations for a framed buffer of `byte_len` bytes (`floor(L/136) + 1`).
fn sponge_activations(byte_len: usize) -> usize {
    byte_len / 136 + 1
}

struct KernelShapeCounts {
    frame_bytes: usize,
    words: usize,
    n_pub: usize,
    n_rows: usize,
    n_muls: usize,
    n_in: usize,
    n_defs: usize,
}

fn kernel_shape_counts(slbc: &[u8], slrn: &[u8]) -> Result<KernelShapeCounts, String> {
    if slbc.len() < 32 || slrn.len() < 16 {
        return Err("truncated kernel buffer".into());
    }
    if &slbc[0..4] != b"SLBC" || read_u32(slbc, 4)? != 1 {
        return Err("unsupported SLBC version for lane-18 kernel bounty".into());
    }
    let words = read_u32(slbc, 8)? as usize;
    let n_pub = read_u32(slbc, 12)? as usize;
    let n_rows = read_u32(slbc, 16)? as usize;
    let n_muls = read_u32(slbc, 20)? as usize;
    let n_tables = read_u32(slbc, 24)?;
    let n_reads = read_u32(slbc, 28)?;
    if n_tables != 0 || n_reads != 0 {
        return Err("lane-18 kernel bounty requires table-free circuits (n_tables == 0, n_reads == 0)".into());
    }
    let _ = slbc_offsets(slbc)?;
    let def_off = slrn_def_offsets(slrn)?;
    let n_defs = def_off.len().saturating_sub(1);
    let n_in = read_u32(slrn, 8)? as usize;
    let frame_bytes = slbc.len().checked_add(slrn.len()).and_then(|n| n.checked_add(48)).ok_or("kernel frame overflow")?;
    Ok(KernelShapeCounts { frame_bytes, words, n_pub, n_rows, n_muls, n_in, n_defs })
}

/// Check that a `(SLBC, SLRN)` pair fits the lane-18 `KernelBountyLeg` format (`n_tables == 0`,
/// `n_reads == 0`, direct `Row`/`Carry`/`Sum`/`Mul` defs) and conservative per-side activation
/// budgets for `ssq_kernel_improve`'s fixed room (reserving the 202-byte terms frame and optional
/// 75-byte signer frame). `lane18_pair_compatible` enforces the exact old+new aggregate budgets
/// during improvement, and `Transition::room` remains authoritative.
pub fn lane18_compatible(slbc: &[u8], slrn: &[u8]) -> Result<(), String> {
    let s = kernel_shape_counts(slbc, slrn)?;
    let c = s.n_rows + s.n_muls;
    if sponge_activations(s.frame_bytes) > 30
        || 3 * s.n_pub + 2 * c + 2 * s.n_defs + s.n_in + 2 * s.words + 12 > 384
        || s.n_defs + 2 * c + 5 > 192
    {
        return Err("kernel exceeds lane-18 fixed room bounds".into());
    }
    Ok(())
}

/// Exact aggregate old+new activation-budget precheck against `ssq_kernel_improve`'s fixed room
/// (`sponge12 <= 64`, `linearLoop <= 384`, `constraintLoop <= 192`).
pub(crate) fn lane18_pair_compatible(
    old_slbc: &[u8],
    old_slrn: &[u8],
    new_slbc: &[u8],
    new_slrn: &[u8],
    payout: KernelPayout,
) -> Result<(), String> {
    let old = kernel_shape_counts(old_slbc, old_slrn)?;
    let new = kernel_shape_counts(new_slbc, new_slrn)?;
    let signer_acts = usize::from(matches!(payout, KernelPayout::Here(_)));
    let total_sponge = sponge_activations(202)
        + sponge_activations(old.frame_bytes)
        + sponge_activations(new.frame_bytes)
        + signer_acts;
    let old_c = old.n_rows + old.n_muls;
    let new_c = new.n_rows + new.n_muls;
    let total_linear = 3 * old.n_pub
        + old_c
        + new_c
        + old.n_defs
        + new.n_defs
        + new.n_in
        + old.words
        + new.words
        + 12;
    let total_constraint = new.n_defs + old_c + new_c + 5;
    if total_sponge > 64 || total_linear > 384 || total_constraint > 192 {
        return Err("kernel pair exceeds lane-18 fixed room bounds".into());
    }
    Ok(())
}

/// Ledger key (`home_of` with `floor = None`) of a bound kernel bounty account opened on `first`.
pub fn address(vk: Root, terms: &KernelTerms, first: &KernelContract) -> Result<Root, String> {
    if !terms.fits() {
        return Err("invalid kernel bounty terms".into());
    }
    first.direct(terms)?;
    lane18_compatible(&first.slbc, &first.slrn)?;
    Ok(home_of(&vk, None, &short(&first.commitment(terms)?), 0))
}

#[derive(Clone)]
pub struct Transition {
    entry: Entry,
    vk: Root,
    terms: KernelTerms,
    place: Place,
    pre: Root,
    post: Root,
    gain: i64,
    after: KernelContract,
    tape: Vec<u64>,
}

impl Transition {
    pub fn entry(&self) -> Entry {
        self.entry
    }

    pub fn after(&self) -> &KernelContract {
        &self.after
    }

    pub fn gain(&self) -> i64 {
        self.gain
    }

    pub fn claim(&self) -> Claim {
        let Place { tx, key, nonce, slot, .. } = self.place;
        Claim::Leg {
            tx,
            key,
            nonce,
            slot,
            vk: self.vk,
            before: self.pre,
            commitment: self.post,
            moves: Moves::lamports(self.gain),
        }
    }

    /// Build a `ssq_kernel_fund` lane-18 transition.
    pub fn fund(
        vk: Root,
        terms: KernelTerms,
        before: &KernelContract,
        principal: u64,
        bounty: u64,
        place: Place,
    ) -> Result<Self, String> {
        if !terms.fits() {
            return Err("invalid kernel bounty terms".into());
        }
        let current = KernelInput::new(&before.slbc, &before.slrn);
        let weight = u64::try_from(current.weight(&terms.weights)?).map_err(|_| "kernel weight overflow")?;
        let (after, gain_i128, _, post_d) =
            before.after_with_commitment(&terms, &KernelMove::Fund { principal, bounty })?;
        let gain = i64::try_from(gain_i128).ok().filter(|n| n.unsigned_abs() < LIMIT).ok_or("an amount")?;
        if before.principal >= LIMIT
            || before.bounty >= LIMIT
            || principal >= LIMIT
            || bounty >= LIMIT
            || after.principal >= LIMIT
            || after.bounty >= LIMIT
        {
            return Err("an amount".into());
        }
        let inner = short(&digest50(b"solana-squared.kernel/v1", &[&before.slbc, &before.slrn]));
        let pre = short(&before.commitment_at_weight(u128::from(weight)));
        let post = short(&post_d);
        let mut tape = Vec::with_capacity(72);
        tape.extend(place.outs());
        tape.extend(inner);
        tape.extend([weight, before.principal, before.bounty, principal, bounty, 0]);
        debug_assert_eq!(tape.len(), 24);
        push_bytes_le(&mut tape, &terms_frame(&terms));
        pad_guard(&mut tape);
        Ok(Self { entry: Entry::Fund, vk, terms, place, pre, post, gain, after, tape })
    }

    /// Build a `ssq_kernel_pay` ([`Entry::Pay`]) or `ssq_kernel_refund` ([`Entry::Refund`]) transition: `lamports` leave above to
    /// `to`. The transaction touches the account and then the signer account of the owner or of the sponsor, whose leg carries the
    /// signature; the book requires that account to be there and looks at no signature. `first` is the commitment it was made with.
    #[allow(clippy::too_many_arguments)]
    pub fn release(
        entry: Entry,
        vk: Root,
        terms: KernelTerms,
        before: &KernelContract,
        lamports: u64,
        to: Root,
        first: Root,
        salt: Root,
        inst: Root,
        key: Root,
        nonce: u64,
        slot: u64,
    ) -> Result<Self, String> {
        if !terms.fits() {
            return Err("invalid kernel bounty terms".into());
        }
        let (holder, action) = match entry {
            Entry::Pay => (terms.owner, KernelMove::Pay { lamports }),
            Entry::Refund => (terms.sponsor, KernelMove::Refund { lamports }),
            Entry::Fund | Entry::Improve => return Err("not a release".into()),
        };
        let weight = u64::try_from(before.weight(&terms)?).map_err(|_| "kernel weight overflow")?;
        let (after, gain, _, post) = before.after_with_commitment(&terms, &action)?;
        if lamports == 0 || [before.principal, before.bounty, lamports].iter().any(|n| *n >= LIMIT) {
            return Err("an amount".into());
        }
        let gain = i64::try_from(gain).map_err(|_| "an amount")?;
        let exits = [Crossing::value(to, lamports)];
        let tx = tx_of(&salt, &exits, [key, signer_home(&holder, &first)].into_iter());
        let place = Place { inst, key, nonce, slot, tx };
        let mut tape = Vec::with_capacity(118);
        tape.extend(place.outs());
        tape.extend(short(&digest50(b"solana-squared.kernel/v1", &[&before.slbc, &before.slrn])));
        tape.extend([weight, before.principal, before.bounty, lamports]);
        tape.extend(salt);
        tape.extend(owed(&exits));
        tape.resize(32, 0);
        push_bytes_le(&mut tape, &terms_frame(&terms));
        tape.resize(76, 0);
        push_bytes_le(&mut tape, &signer_frame(&holder));
        tape.resize(96, 0);
        tape.extend(first);
        pad_guard(&mut tape);
        let pre = short(&before.commitment_at_weight(u128::from(weight)));
        Ok(Self { entry, vk, terms, place, pre, post: short(&post), gain, after, tape })
    }

    /// Build a `ssq_kernel_improve` transition deriving the canonical `tx` from `(salt, payout, finder, prize)`.
    #[allow(clippy::too_many_arguments)]
    pub fn improve_at(
        vk: Root,
        terms: KernelTerms,
        before: &KernelContract,
        new_slbc: Vec<u8>,
        new_slrn: Vec<u8>,
        certificate: &[u8],
        finder: [u8; 32],
        salt: Root,
        payout: KernelPayout,
        inst: Root,
        key: Root,
        nonce: u64,
        slot: u64,
    ) -> Result<Self, String> {
        let old_w = before.weight(&terms)?;
        let new_w = KernelInput::new(&new_slbc, &new_slrn).weight(&terms.weights)?;
        if new_w >= old_w {
            return Err("no improvement: it is no cheaper".into());
        }
        let prize = (u128::from(terms.reward).saturating_mul(old_w - new_w))
            .min(u128::from(before.bounty)) as u64;
        let tx = match payout {
            KernelPayout::Above => {
                let exits = if prize > 0 { vec![Crossing::value(key_of(&finder), prize)] } else { vec![] };
                tx_of(&salt, &exits, std::iter::once(key))
            }
            KernelPayout::Here(to) => tx_of(&salt, &[], [key, to].into_iter()),
        };
        let place = Place { inst, key, nonce, slot, tx };
        Self::improve(vk, terms, before, new_slbc, new_slrn, certificate, finder, salt, payout, place)
    }

    /// Build a `ssq_kernel_improve` lane-18 transition from an `SLPASS01` improvement certificate.
    #[allow(clippy::too_many_arguments)]
    pub fn improve(
        vk: Root,
        terms: KernelTerms,
        before: &KernelContract,
        new_slbc: Vec<u8>,
        new_slrn: Vec<u8>,
        certificate: &[u8],
        finder: [u8; 32],
        salt: Root,
        payout: KernelPayout,
        place: Place,
    ) -> Result<Self, String> {
        if !terms.fits() {
            return Err("invalid kernel bounty terms".into());
        }
        let given = usize::try_from(terms.given).map_err(|_| "more given words than a kernel has")?;
        let current = KernelInput::new(&before.slbc, &before.slrn);
        let report = check_measured(&current, (&new_slbc, &new_slrn), certificate, &finder, &terms.weights, given)
            .map_err(|e| format!("no improvement: {e:?}"))?;
        let [old_w_u128, new_w_u128] = report.weights;
        let old_w = u64::try_from(old_w_u128).map_err(|_| "old kernel weight overflow")?;
        let new_w = u64::try_from(new_w_u128).map_err(|_| "new kernel weight overflow")?;
        let [old_defs, new_defs] = report.definitions;
        if old_defs as u64 > terms.max_steps || new_defs > old_defs || new_defs as u64 > terms.max_steps {
            return Err("an order of more definitions than the kernel in force has, or than the terms allow".into());
        }
        lane18_compatible(&new_slbc, &new_slrn)?;
        lane18_pair_compatible(&before.slbc, &before.slrn, &new_slbc, &new_slrn, payout)?;
        if report.new_nodes > terms.max_nodes {
            return Err("a kernel of more nodes than the terms allow".into());
        }
        let old_c = Circuit::decode(&before.slbc).map_err(|e| format!("old slbc: {e:?}"))?;
        let new_c = Circuit::decode(&new_slbc).map_err(|e| format!("new slbc: {e:?}"))?;
        let passes = decode_passes(&certificate[104..]).map_err(|e| format!("passes: {e:?}"))?;
        let witness = build_pass_witness(&old_c, &new_c, &passes)?;
        Self::improve_with(vk, terms, before, new_slbc, new_slrn, [old_w, new_w], &witness, finder, salt, payout, place)
    }

    /// The transition whose tape carries the tables `witness`, for kernels of the weights `[old_w, new_w]`.
    /// [`Self::improve`] makes the tables from passes that the host has replayed. Nothing here asks whether
    /// they are of any passes: that is the book's to refuse, and a test hands it tables that are of none.
    #[allow(clippy::too_many_arguments)]
    fn improve_with(
        vk: Root,
        terms: KernelTerms,
        before: &KernelContract,
        new_slbc: Vec<u8>,
        new_slrn: Vec<u8>,
        [old_w, new_w]: [u64; 2],
        witness: &PassWitness,
        finder: [u8; 32],
        salt: Root,
        payout: KernelPayout,
        place: Place,
    ) -> Result<Self, String> {
        if new_w >= old_w {
            return Err("no improvement: it is no cheaper".into());
        }
        if before.principal >= LIMIT || before.bounty >= LIMIT {
            return Err("an amount".into());
        }
        let prize = (u128::from(terms.reward).saturating_mul(u128::from(old_w - new_w)))
            .min(u128::from(before.bounty)) as u64;
        if prize >= LIMIT {
            return Err("an amount".into());
        }
        let after = KernelContract {
            slbc: new_slbc,
            slrn: new_slrn,
            principal: before.principal,
            bounty: before.bounty - prize,
        };
        let gain = -i64::try_from(prize).map_err(|_| "an amount")?;
        let pre = short(&before.commitment_at_weight(u128::from(old_w)));
        let post = short(&after.commitment_at_weight(u128::from(new_w)));

        // Verify expected transaction digest matches `place.tx`.
        let (payout_kind, to_acc, expected_tx) = match payout {
            KernelPayout::Above => {
                let exits = if prize > 0 { vec![Crossing::value(key_of(&finder), prize)] } else { vec![] };
                (0u64, [0u64; 4], tx_of(&salt, &exits, std::iter::once(place.key)))
            }
            KernelPayout::Here(to) => {
                let allowed = to == key_of(&finder) || to == signer_home(&finder, &[0; 4]);
                if !allowed {
                    return Err("the improvement payout account is not the finder's".into());
                }
                (1u64, to, tx_of(&salt, &[], [place.key, to].into_iter()))
            }
        };
        if expected_tx != place.tx {
            return Err("the improvement transaction does not credit the finder".into());
        }

        // Parse circuits and orders for the offsets and the tables beside the witness.
        let old_c = Circuit::decode(&before.slbc).map_err(|e| format!("old slbc: {e:?}"))?;
        let new_c = Circuit::decode(&after.slbc).map_err(|e| format!("new slbc: {e:?}"))?;
        let old_o = Order::decode(&before.slrn).map_err(|e| format!("old slrn: {e:?}"))?;
        let new_o = Order::decode(&after.slrn).map_err(|e| format!("new slrn: {e:?}"))?;
        if old_c.cost().shout_lookups != 0 || new_c.cost().shout_lookups != 0 {
            return Err("lane-18 kernel bounty book requires table-free circuits".into());
        }
        // Offsets in raw SLBC / SLRN bytes.
        let (old_row_off, old_mul_off) = slbc_offsets(&before.slbc)?;
        let (new_row_off, new_mul_off) = slbc_offsets(&after.slbc)?;
        let new_def_off = slrn_def_offsets(&after.slrn)?;

        // Map each `new_o.inputs[k].1` to an index in `old_o.inputs`.
        let new_in_map: Vec<u64> = new_o
            .inputs
            .iter()
            .map(|(_, at)| {
                old_o
                    .inputs
                    .iter()
                    .position(|(_, old_at)| old_at == at)
                    .map(|i| i as u64)
                    .ok_or_else(|| "new input missing from old order".to_string())
            })
            .collect::<Result<_, _>>()?;

        // Topological `(birth, producer)` table for `run_ok(new_c, new_o)`.
        let birth = build_birth_table(&new_c, &new_o)?;

        // Assemble tape matching `KernelBountyLeg.improveEntry` word-for-word.
        let mut tape = vec![0u64; 104];
        tape[0..14].copy_from_slice(&place.outs());
        tape[14..18].copy_from_slice(&salt);
        tape[18..22].copy_from_slice(&key_of(&finder));
        tape[22..26].copy_from_slice(&to_acc);
        tape[26] = before.principal;
        tape[27] = before.bounty;
        tape[28] = payout_kind;
        // Words 29, 30, 31 (`old_frame_w`, `new_frame_w`, `tables_w`) patched below.
        write_bytes_le_at(&mut tape, 32, &terms_frame(&terms));
        // Words 58..76 remain 0 (18 guard words after the 202-byte terms frame).
        if payout_kind == 1 {
            write_bytes_le_at(&mut tape, 76, &signer_frame(&finder));
        }
        // Words 86..104 remain 0 (18 guard words after the 75-byte signer frame).

        let old_frame_w = tape.len() as u64;
        push_bytes_le(&mut tape, &kernel_frame(&before.slbc, &before.slrn));
        tape.resize(tape.len() + 18, 0);

        let new_frame_w = tape.len() as u64;
        push_bytes_le(&mut tape, &kernel_frame(&after.slbc, &after.slrn));
        tape.resize(tape.len() + 18, 0);

        let old_row_off_w = push_words(&mut tape, &old_row_off);
        let old_mul_off_w = push_words(&mut tape, &old_mul_off);
        let new_row_off_w = push_words(&mut tape, &new_row_off);
        let new_mul_off_w = push_words(&mut tape, &new_mul_off);
        let new_def_off_w = push_words(&mut tape, &new_def_off);
        let new_in_map_w = push_words(&mut tape, &new_in_map);
        let birth_w = push_words(&mut tape, &birth);
        let word_info_w = push_words(&mut tape, &witness.word_info);
        let old_row_tag_w = push_words(&mut tape, &witness.old_row_tag);
        let old_mul_tag_w = push_words(&mut tape, &witness.old_mul_tag);
        let new_back_w = push_words(&mut tape, &witness.new_row_back);
        let new_mul_back_w = push_words(&mut tape, &witness.new_mul_back);
        debug_assert_eq!(new_mul_back_w, new_back_w + 2 * new_c.rows.len() as u64);
        let dead_def_w = push_words(&mut tape, &witness.dead_def);
        let factors_w = push_words(&mut tape, &witness.factors);

        let old_slbc_byte = old_frame_w * 8 + 40;
        let new_slbc_byte = new_frame_w * 8 + 40;
        let old_slrn_byte = old_slbc_byte + before.slbc.len() as u64 + 8;
        let old_in_byte = old_slrn_byte + 12;
        let old_in_pair_w = push_words(&mut tape, &[old_in_byte, old_o.inputs.len() as u64]);

        let meta_w = push_words(
            &mut tape,
            &[
                old_slbc_byte,
                new_slbc_byte,
                old_row_off_w,
                old_mul_off_w,
                new_row_off_w,
                new_mul_off_w,
                word_info_w,
                old_row_tag_w,
                old_mul_tag_w,
                new_back_w,
                new_mul_back_w,
                factors_w,
                old_c.rows.len() as u64,
                old_c.muls.len() as u64,
                new_c.rows.len() as u64,
                new_c.muls.len() as u64,
                witness.n_factors,
                old_c.words as u64,
                dead_def_w,
            ],
        );
        let extra_w = push_words(&mut tape, &[dead_def_w, witness.n_factors, factors_w, meta_w, old_in_pair_w]);
        let tables_w = push_words(
            &mut tape,
            &[
                before.slbc.len() as u64,
                before.slrn.len() as u64,
                after.slbc.len() as u64,
                after.slrn.len() as u64,
                old_row_off_w,
                old_mul_off_w,
                new_row_off_w,
                new_mul_off_w,
                new_def_off_w,
                new_in_map_w,
                birth_w,
                word_info_w,
                old_row_tag_w,
                old_mul_tag_w,
                new_back_w,
                extra_w,
            ],
        );

        tape[29] = old_frame_w;
        tape[30] = new_frame_w;
        tape[31] = tables_w;
        pad_guard(&mut tape);

        Ok(Self { entry: Entry::Improve, vk, terms, place, pre, post, gain, after, tape })
    }

    pub fn execute(&self, book: &SemVmProgram) -> Result<SemExecution, String> {
        if book.state_abi() != Some(StateAbi { nargs: 4, nouts: 17 }) {
            return Err("expected a bound kernel bounty book".into());
        }
        let terms_root = short(&self.terms.digest());
        let e = book
            .execute_with_args(0, 0, 0, &terms_root, 1 << 24, self.pre, self.tape.clone())
            .map_err(|e| format!("kernel bounty execution: {e:?}"))?;
        let s = &e.statement;
        let expected_outs_head = [0u64, self.gain as u64, 0u64];
        if s.outcome != SemOutcome::Ok
            || s.pre_root != self.pre
            || s.settled_root != self.post
            || s.args != terms_root
            || s.outs.len() != 17
            || s.outs[..3] != expected_outs_head
            || s.outs[3..] != self.place.outs()
        {
            return Err(format!(
                "kernel bounty book and host disagree: outcome={:?} pre_ok={} post_ok={} args_ok={} counts={:?} outs={:?}",
                s.outcome,
                s.pre_root == self.pre,
                s.settled_root == self.post,
                s.args == terms_root,
                SemTileCounts::of(&e),
                s.outs,
            ));
        }
        Ok(e)
    }

    fn bounds(&self) -> (SemTileCounts, LastOpening) {
        const IMPROVE_OPENING: LastOpening = LastOpening::paths(TableOpening {
            log_inv_rate: 6,
            final_vars: 7,
            grinding: 24,
            first_fold: 6,
            fold: 5,
        });
        match self.entry {
            Entry::Fund => (
                SemTileCounts { activations: vec![1, 4, 4], arena_words: 1024, hash_ops: 64 },
                LastOpening::ROOM,
            ),
            Entry::Improve => (
                SemTileCounts {
                    activations: vec![1, 64, 64, 1536, 384, 192, 4],
                    arena_words: 16384,
                    hash_ops: 128,
                },
                IMPROVE_OPENING,
            ),
            Entry::Pay | Entry::Refund => (
                SemTileCounts { activations: vec![1, 4, 4], arena_words: 1024, hash_ops: 64 },
                LastOpening::ROOM,
            ),
        }
    }

    pub fn room(&self, book: &SemVmProgram, exec: &SemExecution) -> Result<(SemTileCounts, LastOpening), String> {
        let (mut room, opening) = self.bounds();
        let actual = SemTileCounts::of(exec);
        if !actual.fits(&room) {
            return Err(format!("kernel bounty exceeds room: {actual:?} vs {room:?}"));
        }
        loop {
            let shape = book.shape_in_room(&room);
            let layout = book.build_plain_layout(&shape).map_err(|e| format!("kernel bounty layout: {e:?}"))?;
            if layout.committed_vars() >= 6 + opening.shape.first_fold + opening.shape.final_vars {
                return Ok((room, opening));
            }
            room.hash_ops = room.hash_ops.checked_mul(2).ok_or("kernel bounty room overflow")?;
        }
    }

    pub fn record(&self, book: &'static SemVmProgram, seed: [u8; 32]) -> Result<LastWireProof, String> {
        let exec = self.execute(book)?;
        let (room, opening) = self.room(book, &exec)?;
        let proof = LastWireProof::of(book, exec, opening, &room, seed)
            .map_err(|e| format!("kernel bounty proof: {e:?}"))?;
        proof.verify().map_err(|e| format!("kernel bounty verification: {e:?}"))?;
        Ok(proof)
    }

    pub fn prove_book(
        &self,
        book: &'static SemVmProgram,
        key: &ProvenKey,
        shape: &Descriptor,
        claim: &Claim,
        seed: [u8; 32],
    ) -> Result<ProvenLeg, String> {
        if key.asset != 0
            || key.terms != short(&self.terms.digest())
            || self.vk != key.bound_vk()
            || self.claim() != *claim
            || !key.shapes.contains(&shape.digest())
        {
            return Err("another kernel bounty leg".into());
        }
        let proof = self.record(book, seed)?;
        let leg = ProvenLeg { proof, key: key.clone(), shape: shape.clone() };
        let encoded = leg.node_bytes().map_err(|e| format!("kernel bounty wire: {e:?}"))?;
        ProgramCall::from_node_bytes(&encoded)?.check_node(&self.place.inst, claim)?;
        Ok(leg)
    }
}

// ---------------------------------------------------------------------------------------------
// Frame builders & tape helpers
// ---------------------------------------------------------------------------------------------

fn framed_preimage(label: &[u8], parts: &[&[u8]]) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend((label.len() as u64).to_le_bytes());
    out.extend(label);
    for p in parts {
        out.extend((p.len() as u64).to_le_bytes());
        out.extend(*p);
    }
    out
}

fn terms_frame(t: &KernelTerms) -> Vec<u8> {
    let w = t.weights;
    let n = [t.reward, t.given, w.mul, w.and, w.shifted, w.shout, t.max_steps, t.max_nodes, t.number]
        .map(u64::to_le_bytes)
        .concat();
    let frame = framed_preimage(b"solana-squared.vk.kernel-bounty/v1", &[&t.owner, &t.sponsor, &n]);
    debug_assert_eq!(frame.len(), 202);
    frame
}

fn kernel_frame(slbc: &[u8], slrn: &[u8]) -> Vec<u8> {
    framed_preimage(b"solana-squared.kernel/v1", &[slbc, slrn])
}

fn signer_frame(pk: &[u8; 32]) -> Vec<u8> {
    let frame = framed_preimage(b"solana-squared.vk.signer/v1", &[pk]);
    debug_assert_eq!(frame.len(), 75);
    frame
}

fn push_bytes_le(tape: &mut Vec<u64>, data: &[u8]) {
    for chunk in data.chunks(8) {
        let mut b = [0u8; 8];
        b[..chunk.len()].copy_from_slice(chunk);
        tape.push(u64::from_le_bytes(b));
    }
}

fn write_bytes_le_at(tape: &mut [u64], word_off: usize, data: &[u8]) {
    for (k, chunk) in data.chunks(8).enumerate() {
        let mut b = [0u8; 8];
        b[..chunk.len()].copy_from_slice(chunk);
        tape[word_off + k] = u64::from_le_bytes(b);
    }
}

fn push_words(tape: &mut Vec<u64>, words: &[u64]) -> u64 {
    let at = tape.len() as u64;
    tape.extend_from_slice(words);
    at
}

fn pad_guard(tape: &mut Vec<u64>) {
    tape.resize(tape.len().next_multiple_of(2) + 18, 0);
}

// ---------------------------------------------------------------------------------------------
// SLBC / SLRN offset scanners & witness builders
// ---------------------------------------------------------------------------------------------

fn read_u32(bytes: &[u8], off: usize) -> Result<u32, String> {
    let chunk: [u8; 4] = bytes.get(off..off + 4).ok_or("truncated buffer")?.try_into().unwrap();
    Ok(u32::from_le_bytes(chunk))
}

fn skip_form(bytes: &[u8], mut off: usize) -> Result<usize, String> {
    let nt = read_u32(bytes, off + 8)? as usize;
    off += 12;
    for _ in 0..nt {
        let tag = *bytes.get(off + 4).ok_or("truncated term")?;
        off += if tag == 0x80 { 10 } else { 6 };
    }
    Ok(off)
}

fn slbc_offsets(slbc: &[u8]) -> Result<(Vec<u64>, Vec<u64>), String> {
    let n_pub = read_u32(slbc, 12)? as usize;
    let n_rows = read_u32(slbc, 16)? as usize;
    let n_muls = read_u32(slbc, 20)? as usize;
    let mut off = 32 + 4 * n_pub;
    let mut row_off = Vec::with_capacity(n_rows + 1);
    for _ in 0..n_rows {
        row_off.push(off as u64);
        for _ in 0..3 {
            off = skip_form(slbc, off)?;
        }
    }
    row_off.push(off as u64);
    let mut mul_off = Vec::with_capacity(n_muls + 1);
    for _ in 0..n_muls {
        mul_off.push(off as u64);
        for _ in 0..4 {
            off = skip_form(slbc, off)?;
        }
    }
    mul_off.push(off as u64);
    if off != slbc.len() {
        return Err("slbc has trailing bytes or tables".into());
    }
    Ok((row_off, mul_off))
}

fn slrn_def_offsets(slrn: &[u8]) -> Result<Vec<u64>, String> {
    let n_in = read_u32(slrn, 8)? as usize;
    let mut off = 12 + 8 * n_in;
    let n_defs = read_u32(slrn, off)? as usize;
    off += 4;
    let mut def_off = Vec::with_capacity(n_defs + 1);
    for _ in 0..n_defs {
        def_off.push(off as u64);
        let dk = read_u32(slrn, off)?;
        off += match dk {
            0 | 2 | 12 => 12,
            5 => 16,
            _ => return Err("unsupported SLRN def kind for lane-18 kernel bounty".into()),
        };
    }
    def_off.push(off as u64);
    if off != slrn.len() {
        return Err("slrn has trailing bytes".into());
    }
    Ok(def_off)
}

fn build_birth_table(c: &Circuit, o: &Order) -> Result<Vec<u64>, String> {
    let w_new = c.words as usize;
    let mut birth = vec![None::<(u64, u64)>; w_new];
    for (idx, (w, _)) in o.inputs.iter().enumerate() {
        let slot = birth.get_mut(*w as usize).ok_or("input word out of range")?;
        if slot.is_none() {
            *slot = Some((0, idx as u64));
        }
    }
    for (step, d) in o.defs.iter().enumerate() {
        let b = (step + 1) as u64;
        match *d {
            Def::Word { x, .. } => {
                let slot = birth.get_mut(x as usize).ok_or("def word out of range")?;
                if slot.is_none() {
                    *slot = Some((b, 0));
                }
            }
            Def::Mul { row } => {
                let m = c.muls.get(row as usize).ok_or("mul out of range")?;
                let lo = bare_word(&m.0[2]).ok_or("non-bare mul lo")?;
                let hi = bare_word(&m.0[3]).ok_or("non-bare mul hi")?;
                for w in [lo, hi] {
                    let slot = birth.get_mut(w as usize).ok_or("mul output out of range")?;
                    if slot.is_none() {
                        *slot = Some((b, 0));
                    }
                }
            }
            _ => return Err("unsupported SLRN def kind for lane-18 kernel bounty".into()),
        }
    }
    let mut out = Vec::with_capacity(2 * w_new);
    for entry in birth {
        let (b, p) = entry.ok_or("unreached word in new SLRN")?;
        out.push(b);
        out.push(p);
    }
    Ok(out)
}

fn bare_word(f: &Form) -> Option<u32> {
    match f.terms.as_slice() {
        [(w, ShiftOp::Id)] if f.k == 0 => Some(*w),
        _ => None,
    }
}

fn kind_id(k: Kind) -> u64 {
    match k {
        Kind::Row => 0,
        Kind::Carry => 1,
        Kind::Sum => 2,
    }
}

struct PassWitness {
    word_info: Vec<u64>,
    old_row_tag: Vec<u64>,
    old_mul_tag: Vec<u64>,
    new_row_back: Vec<u64>,
    new_mul_back: Vec<u64>,
    dead_def: Vec<u64>,
    factors: Vec<u64>,
    n_factors: u64,
}

#[derive(Clone, Copy)]
enum Origin {
    Old(usize),
    Factor(usize),
}

struct FactorRec {
    m_idx: usize,
    n_idx: usize,
    sum_idx: usize,
    nr_idx: usize,
    nm_idx: usize,
    fw: u32,
    aw: u32,
    bw: u32,
    lo1: u32,
    hi1: u32,
    lo2: u32,
    hi2: u32,
    xw: u32,
    swap_m: u64,
    swap_n: u64,
    swap_s: u64,
}

fn rename_form(f: &mut Form, to: &[Option<u32>]) -> Result<(), String> {
    for (w, _) in &mut f.terms {
        *w = to[*w as usize].ok_or("compacted word still referenced")?;
    }
    Ok(())
}

fn build_pass_witness(old_c: &Circuit, new_c: &Circuit, passes: &[Pass]) -> Result<PassWitness, String> {
    let w_old = old_c.words as usize;
    let n_old_rows = old_c.rows.len();
    let n_old_muls = old_c.muls.len();

    let mut cur_public: Vec<u32> = old_c.public.clone();
    let mut cur_to_old: Vec<usize> = (0..w_old).collect();
    let mut cur_rows: Vec<(Row, Origin)> =
        old_c.rows.iter().cloned().enumerate().map(|(i, r)| (r, Origin::Old(i))).collect();
    let mut cur_muls: Vec<(Mul, Origin)> =
        old_c.muls.iter().cloned().enumerate().map(|(i, m)| (m, Origin::Old(i))).collect();

    let mut dead_rank = vec![0u64; w_old];
    let mut dead_def = vec![0u64; 2 * w_old];
    let mut factor_priv = vec![0u64; w_old];
    let mut old_row_tag = vec![u64::MAX; 3 * n_old_rows];
    let mut old_mul_tag = vec![u64::MAX; 3 * n_old_muls];
    let mut factors: Vec<FactorRec> = Vec::new();
    let mut next_rank = 0u64;

    for p in passes {
        match p {
            Pass::Dead { x, kind, row } => {
                let pos = cur_rows
                    .iter()
                    .position(|(r, _)| r == row)
                    .ok_or("dead row not found")?;
                let (_, Origin::Old(old_i)) = cur_rows.remove(pos) else {
                    return Err("dead pass on synthetic factor row unsupported".into());
                };
                if cur_rows.iter().any(|(r, _)| r == row) {
                    return Err("duplicate dead rows unsupported".into());
                }
                let old_x = cur_to_old[*x as usize];
                next_rank += 1;
                dead_rank[old_x] = next_rank;
                dead_def[2 * old_x] = 0;
                dead_def[2 * old_x + 1] = old_i as u64;
                old_row_tag[3 * old_i] = 1;
                old_row_tag[3 * old_i + 1] = old_x as u64;
                old_row_tag[3 * old_i + 2] = kind_id(*kind);
            }
            Pass::DeadMul { lo, hi, mul } => {
                let pos = cur_muls
                    .iter()
                    .position(|(m, _)| m == mul)
                    .ok_or("dead mul not found")?;
                let (_, Origin::Old(old_i)) = cur_muls.remove(pos) else {
                    return Err("dead mul on synthetic factor mul unsupported".into());
                };
                if cur_muls.iter().any(|(m, _)| m == mul) {
                    return Err("duplicate dead muls unsupported".into());
                }
                let old_lo = cur_to_old[*lo as usize];
                let old_hi = cur_to_old[*hi as usize];
                next_rank += 1;
                for old_w in [old_lo, old_hi] {
                    dead_rank[old_w] = next_rank;
                    dead_def[2 * old_w] = 1;
                    dead_def[2 * old_w + 1] = old_i as u64;
                }
                old_mul_tag[3 * old_i] = 1;
                old_mul_tag[3 * old_i + 1] = old_lo as u64;
                old_mul_tag[3 * old_i + 2] = old_hi as u64;
            }
            Pass::Factor { c, a, b, lo1, hi1, lo2, hi2, x, m, n, sum, one } => {
                let fw_cur = bare_word(c).ok_or("factor common operand must be a bare word")?;
                let aw_cur = bare_word(a).ok_or("factor left operand must be a bare word")?;
                let bw_cur = bare_word(b).ok_or("factor right operand must be a bare word")?;
                let m_pos = cur_muls.iter().position(|(x, _)| x == m).ok_or("factor m not found")?;
                let (_, Origin::Old(m_idx)) = cur_muls[m_pos] else {
                    return Err("chained factor passes unsupported".into());
                };
                let n_pos = cur_muls.iter().position(|(x, _)| x == n).ok_or("factor n not found")?;
                let (_, Origin::Old(n_idx)) = cur_muls[n_pos] else {
                    return Err("chained factor passes unsupported".into());
                };
                let s_pos = cur_rows.iter().position(|(x, _)| x == sum).ok_or("factor sum not found")?;
                let (_, Origin::Old(sum_idx)) = cur_rows[s_pos] else {
                    return Err("chained factor sum unsupported".into());
                };
                let k = factors.len();
                let swap_m = if bare_word(&m.0[0]) == Some(aw_cur) && bare_word(&m.0[1]) == Some(fw_cur) { 1 } else { 0 };
                let swap_n = if bare_word(&n.0[0]) == Some(bw_cur) && bare_word(&n.0[1]) == Some(fw_cur) { 1 } else { 0 };
                let swap_s = if sum.0[1].terms.iter().any(|(w, _)| *w == *lo1) { 0 } else { 1 };
                let old_fw = cur_to_old[fw_cur as usize] as u32;
                let old_aw = cur_to_old[aw_cur as usize] as u32;
                let old_bw = cur_to_old[bw_cur as usize] as u32;
                let old_lo1 = cur_to_old[*lo1 as usize] as u32;
                let old_hi1 = cur_to_old[*hi1 as usize] as u32;
                let old_lo2 = cur_to_old[*lo2 as usize] as u32;
                let old_hi2 = cur_to_old[*hi2 as usize] as u32;
                let old_x = cur_to_old[*x as usize] as u32;
                for u in [old_lo1, old_hi1, old_lo2, old_hi2] {
                    factor_priv[u as usize] = (k + 1) as u64;
                }
                old_mul_tag[3 * m_idx] = 2;
                old_mul_tag[3 * m_idx + 1] = k as u64;
                old_mul_tag[3 * m_idx + 2] = 0;
                old_mul_tag[3 * n_idx] = 3;
                old_mul_tag[3 * n_idx + 1] = k as u64;
                old_mul_tag[3 * n_idx + 2] = 0;
                old_row_tag[3 * sum_idx] = 2;
                old_row_tag[3 * sum_idx + 1] = k as u64;
                old_row_tag[3 * sum_idx + 2] = 0;

                let mut kept_rows = Vec::with_capacity(cur_rows.len());
                kept_rows.push((one.clone(), Origin::Factor(k)));
                for item in cur_rows {
                    if &item.0 != sum {
                        kept_rows.push(item);
                    }
                }
                cur_rows = kept_rows;

                let new_mul = Mul([
                    Form { k: 0, terms: vec![(fw_cur, ShiftOp::Id)] },
                    Form { k: 0, terms: vec![(*lo1, ShiftOp::Id)] },
                    Form { k: 0, terms: vec![(*x, ShiftOp::Id)] },
                    Form { k: 0, terms: vec![(*hi1, ShiftOp::Id)] },
                ]);
                let mut kept_muls = Vec::with_capacity(cur_muls.len().saturating_sub(1));
                kept_muls.push((new_mul, Origin::Factor(k)));
                for item in cur_muls {
                    if &item.0 != m && &item.0 != n {
                        kept_muls.push(item);
                    }
                }
                cur_muls = kept_muls;

                factors.push(FactorRec {
                    m_idx,
                    n_idx,
                    sum_idx,
                    nr_idx: 0,
                    nm_idx: 0,
                    fw: old_fw,
                    aw: old_aw,
                    bw: old_bw,
                    lo1: old_lo1,
                    hi1: old_hi1,
                    lo2: old_lo2,
                    hi2: old_hi2,
                    xw: old_x,
                    swap_m,
                    swap_n,
                    swap_s,
                });
            }
            Pass::Subst(facts) if facts.is_empty() => {
                let cur_w = cur_to_old.len();
                let mut used = vec![false; cur_w];
                for &p in &cur_public {
                    used[p as usize] = true;
                }
                for (r, _) in &cur_rows {
                    for f in &r.0 {
                        for (w, _) in &f.terms {
                            used[*w as usize] = true;
                        }
                    }
                }
                for (m, _) in &cur_muls {
                    for f in &m.0 {
                        for (w, _) in &f.terms {
                            used[*w as usize] = true;
                        }
                    }
                }
                if !used.iter().all(|u| *u) {
                    let mut next = 0u32;
                    let mut to = vec![None; cur_w];
                    let mut next_to_old = Vec::new();
                    for u in 0..cur_w {
                        if used[u] {
                            to[u] = Some(next);
                            next_to_old.push(cur_to_old[u]);
                            next += 1;
                        }
                    }
                    for p in &mut cur_public {
                        *p = to[*p as usize].ok_or("compacted public word")?;
                    }
                    for (r, _) in &mut cur_rows {
                        for f in &mut r.0 {
                            rename_form(f, &to)?;
                        }
                    }
                    for (m, _) in &mut cur_muls {
                        for f in &mut m.0 {
                            rename_form(f, &to)?;
                        }
                    }
                    cur_to_old = next_to_old;
                }
            }
            _ => return Err(format!("unsupported pass kind for lane-18 kernel bounty book: {p:?}")),
        }
    }

    let mut live = vec![false; w_old];
    let mut remap = vec![0u64; w_old];
    for (new_w, &old_u) in cur_to_old.iter().enumerate() {
        live[old_u] = true;
        remap[old_u] = new_w as u64;
    }

    if cur_rows.len() != new_c.rows.len() || cur_muls.len() != new_c.muls.len() {
        return Err("kept constraint count disagrees with new SLBC (duplicate/idle row drop unsupported)".into());
    }

    let mut new_row_back = vec![0u64; 2 * new_c.rows.len()];
    for (dst, (_, origin)) in cur_rows.iter().enumerate() {
        match *origin {
            Origin::Old(old_i) => {
                old_row_tag[3 * old_i] = 0;
                old_row_tag[3 * old_i + 1] = dst as u64;
                old_row_tag[3 * old_i + 2] = 0;
                new_row_back[2 * dst] = 0;
                new_row_back[2 * dst + 1] = old_i as u64;
            }
            Origin::Factor(k) => {
                factors[k].nr_idx = dst;
                new_row_back[2 * dst] = 1;
                new_row_back[2 * dst + 1] = k as u64;
            }
        }
    }

    let mut new_mul_back = vec![0u64; 2 * new_c.muls.len()];
    for (dst, (_, origin)) in cur_muls.iter().enumerate() {
        match *origin {
            Origin::Old(old_i) => {
                old_mul_tag[3 * old_i] = 0;
                old_mul_tag[3 * old_i + 1] = dst as u64;
                old_mul_tag[3 * old_i + 2] = 0;
                new_mul_back[2 * dst] = 0;
                new_mul_back[2 * dst + 1] = old_i as u64;
            }
            Origin::Factor(k) => {
                factors[k].nm_idx = dst;
                new_mul_back[2 * dst] = 1;
                new_mul_back[2 * dst + 1] = k as u64;
            }
        }
    }

    // Verify every old row and mul got tagged.
    if old_row_tag.contains(&u64::MAX) || old_mul_tag.contains(&u64::MAX) {
        return Err("untagged old constraint in lane-18 witness builder".into());
    }

    let mut word_info = Vec::with_capacity(4 * w_old);
    for u in 0..w_old {
        word_info.push(u64::from(live[u]));
        word_info.push(remap[u]);
        word_info.push(dead_rank[u]);
        word_info.push(factor_priv[u]);
    }

    let mut factors_flat = Vec::with_capacity(16 * factors.len());
    for f in &factors {
        factors_flat.extend([
            f.m_idx as u64,
            f.n_idx as u64,
            f.sum_idx as u64,
            f.nr_idx as u64,
            f.nm_idx as u64,
            f.fw as u64,
            f.aw as u64,
            f.bw as u64,
            f.lo1 as u64,
            f.hi1 as u64,
            f.lo2 as u64,
            f.hi2 as u64,
            f.xw as u64,
            f.swap_m,
            f.swap_n,
            f.swap_s,
        ]);
    }

    // Verify distinct dead_rank words are consistent with live=false.
    let dead_set: HashSet<usize> = (0..w_old).filter(|&u| dead_rank[u] > 0).collect();
    if dead_set.iter().any(|&u| live[u]) {
        return Err("dead word marked live".into());
    }

    Ok(PassWitness {
        word_info,
        old_row_tag,
        old_mul_tag,
        new_row_back,
        new_mul_back,
        dead_def,
        factors: factors_flat,
        n_factors: factors.len() as u64,
    })
}

#[cfg(test)]
#[path = "kernel_bounty_port_tests.rs"]
mod tests;
