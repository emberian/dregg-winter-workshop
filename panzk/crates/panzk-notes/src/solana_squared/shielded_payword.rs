// SPDX-License-Identifier: AGPL-3.0-or-later
//! `DRGPAYW/v1` Shielded PayWord Streaming Tabs in `DRGPOOL5`, single-source over Lean
//! `PanZk.Pool.Pool5PayWord.pool5PayWordSettleCircuit 12 16` (`PoolBanked.pool5PayWordBanked 12 16`).
//!
//! End-to-end flow:
//! 1. **Open**: spend 1 or 2 standard `DRGPOOL5` notes into a `DRGPAYW/v1` channel note
//!    (`app_tag = payWordAppTag != [0; 32]`, `owner_root = payWordNoteOwnerRoot`) plus immediate
//!    shielded change via `payword_open_notes_from_total` and standard `Pool5Spend`.
//! 2. **Stream (`O(1)` hash/tick, 0 ZK proofs)**: stream `1..=16` direct macro-ticks OR
//!    `max_ticks * sub_ticks_per_macro` (e.g. `16 * 1,000 = 16,000` sub-cent `DTIK0001` ticks)
//!    via [`PayWordStreamPayer`] / [`PayWordStreamVerifier`], collapsing into one `108 B`
//!    `DVCH0001` voucher for the highest completed macro-tick `k <= max_ticks <= 16`.
//! 3. **Close or Unilateral Expiry Refund**: prove [`PayWordSettling`] under the Lean-emitted
//!    banked circuit `pool5_payword_banked_d12_s16` into [`PayWordSettlement`] (`Proven::Here`,
//!    `Proven::OnL1`, or `Proven::Machine` for `ClosingBook` lane 18 `Shown::Bound`), enforcing
//!    settler authentication, `H^k(tick_k) == pay_root`, overflow-free `paid + refund = deposit`,
//!    1-note-1-nullifier uniqueness, and `current_slot >= expiry_slot` for refunds.
//!
//! The browser wallet's `prover.wasm` (`dreggference/web/wallet-ext/prover-wasm`) includes this file.

use std::sync::OnceLock;

use dreggference_wire::pool5::{DrgPool5Note, POOL5_QUAD_DEPTH, SparsePool5Tree};
use dreggference_wire::pool5_banked::{
    BankedCircuit, bank_map, banked_sbf_vk, banked_slbc, prove_banked_sbf,
};
use dreggference_wire::pool5_payword::{
    POOL5_PAYWORD_DEFAULT_MAX_STEPS, Pool5PayWordChannelTerms, Pool5PayWordError,
    Pool5PayWordSettlePublic, Pool5PayWordSettleWitness, payword_chain_ts12, payword_step_ts12,
};
use dreggference_wire::pool_spend::{QuadStep, quad_path_root};
use dreggference_wire::tab_voucher::{TabTickFrame, TabTickVoucher};
use dsig_binfield::{BinZkProfile, Destination};
use dsig_field::keccak::turboshake256;
use dsig_field::laps::Laps;
use dsig_field::rng::XofRng;
use dsig_slab::slab_circuit::{LoadedSlabCircuit, prove_slab_circuit};
use zeroize::{Zeroize, Zeroizing};

use crate::checked;

use super::shielded_note::{Hash, PROFILES, bytes, hash32, words};
use super::shielded_spend::{Proven, tier};

/// Domain-separated binding for a `DRGPAYW/v1` shielded PayWord settlement or refund in `scope`.
pub fn payword_binding(scope: &Hash) -> Hash {
    hash32(b"solana-squared.shielded-payword/v1", &[scope])
}

/// Lean `PoolBanked.pool5PayWordBanked 12 16`: `pool5PayWordSettleCircuit 12 16` with its Keccak
/// calls in one chunked bank (`dreggference-wire/artifacts/pool5_payword_banked_d12_s16.slbc.gz`).
pub fn payword_circuit() -> &'static LoadedSlabCircuit {
    static C: OnceLock<LoadedSlabCircuit> = OnceLock::new();
    C.get_or_init(|| {
        let slbc = banked_slbc(BankedCircuit::PayWord, POOL5_QUAD_DEPTH)
            .expect("the PayWord circuit is emitted at depth 12");
        let mut laps = Laps::start("payword");
        let circuit =
            LoadedSlabCircuit::from_slbc_bytes(slbc).expect("the PayWord circuit loads");
        laps.lap("the circuit read");
        circuit
    })
}

/// The banked `Pool5PayWord` key as the Solana SBF verifier seals it, and its 32-byte digest.
pub fn l1_payword_key() -> (&'static [u8], [u8; 32]) {
    banked_sbf_vk(BankedCircuit::PayWord, POOL5_QUAD_DEPTH)
        .expect("the PayWord circuit lowers to the verifier on Solana")
}

/// Build the three `DRGPOOL5` output notes that open a `DRGPAYW/v1` streaming channel from a
/// standard spend (`Op::Renew` / `Pool5Spend`):
/// - output 0: funded channel note (`app_tag = terms.app_tag()`, `owner_root = terms.note_owner_root(chan_secret)`);
/// - output 1: immediate shielded standard change note (`total_in - deposit_amt`);
/// - output 2: empty standard padding note.
#[allow(clippy::too_many_arguments)]
pub fn payword_open_notes_from_total(
    asset_id: Hash,
    total_in: u64,
    deposit_amt: u64,
    terms: &Pool5PayWordChannelTerms,
    chan_secret: &Hash,
    salt_in: [u8; 24],
    (change_owner, change_salt): (Hash, [u8; 24]),
) -> Option<[DrgPool5Note; 3]> {
    let needed = terms.registered_amount().ok()?;
    if deposit_amt < needed || deposit_amt == 0 {
        return None;
    }
    let left = total_in.checked_sub(deposit_amt)?;
    if terms.app_tag() == [0u8; 32] {
        return None;
    }
    let channel = terms.channel_note(asset_id, deposit_amt, chan_secret, salt_in);
    let mut zero_salt = change_salt;
    zero_salt[0] ^= 1;
    Some([
        channel,
        DrgPool5Note::standard(asset_id, left, change_owner, change_salt),
        DrgPool5Note::standard(asset_id, 0, change_owner, zero_salt),
    ])
}

// --- High-frequency off-chain O(1) hash-tick streaming (1..=16 macro-ticks x sub-ticks) ---

const SUB_DOMAIN_TAG: &[u8] = b"DRGPW/SUBDOM/1";
const SUB_SEED_TAG: &[u8] = b"DRGPW/SUBSEED/1";

fn sub_tshake32(tag: &[u8], parts: &[&[u8]]) -> Hash {
    let mut buf = [0u8; 135];
    let mut p = 0usize;
    buf[..tag.len()].copy_from_slice(tag);
    p += tag.len();
    for part in parts {
        buf[p..p + part.len()].copy_from_slice(part);
        p += part.len();
    }
    let mut out = [0u8; 32];
    turboshake256(&buf[..p], 0x1F, &mut out);
    out
}

fn sub_domain(chan_domain: &Hash, macro_idx: u32) -> Hash {
    sub_tshake32(SUB_DOMAIN_TAG, &[chan_domain, &macro_idx.to_le_bytes()])
}

fn sub_seed(chan_domain: &Hash, macro_idx: u32, macro_preimage: &Hash) -> Hash {
    sub_tshake32(
        SUB_SEED_TAG,
        &[chan_domain, &macro_idx.to_le_bytes(), macro_preimage],
    )
}

/// Public opening metadata for a streaming `DRGPAYW/v1` tab: the channel terms plus one sub-chain
/// root per macro-tick (`sub_ticks_per_macro == 1` has `sub_roots.is_empty()` and streams canonical
/// `108 B` `DTIK0001` frames directly against `terms.pay_root`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PayWordStreamOpening {
    pub terms: Pool5PayWordChannelTerms,
    pub pool_scope: Hash,
    pub sub_ticks_per_macro: u32,
    /// When `sub_ticks_per_macro > 1`, `sub_roots[m - 1]` is `H_{sub_dom(m)}^{sub_ticks}(sub_seed(m))`
    /// for macro-step `m in 1..=max_ticks`.
    pub sub_roots: Vec<Hash>,
}

impl PayWordStreamOpening {
    /// Total micro-ticks streamable over this tab (`max_ticks * sub_ticks_per_macro`).
    pub fn total_ticks(&self) -> Option<u64> {
        self.terms.max_ticks.checked_mul(u64::from(self.sub_ticks_per_macro))
    }
}

/// Payer-side `O(1)` hash-tick streamer supporting both direct `1..=16` macro-ticks and
/// `10,000+` sub-cent micro-ticks with zero per-tick ZK proofs.
pub struct PayWordStreamPayer {
    opening: PayWordStreamOpening,
    chan_domain: Hash,
    app_tag: Hash,
    /// Macro preimages `macro_chain[m]` for `m in 0..=max_ticks` (`macro_chain[0] = pay_root`,
    /// `macro_chain[max_ticks] = pay_seed`).
    macro_chain: Vec<Hash>,
    /// Active micro-chain for `active_macro` (`1..=max_ticks`), computed lazily per macro-step.
    active_macro: u32,
    active_sub_chain: Vec<Hash>,
    next_tick: u64,
}

impl Drop for PayWordStreamPayer {
    fn drop(&mut self) {
        for h in &mut self.macro_chain {
            h.zeroize();
        }
        for h in &mut self.active_sub_chain {
            h.zeroize();
        }
    }
}

impl PayWordStreamPayer {
    /// Open a streaming tab under the registered depth-12 `s=16` settlement circuit.
    /// Set `sub_ticks_per_macro = 1` for direct macro-ticks, or e.g. `1_000` with `max_ticks = 16`
    /// to stream `16,000` sub-cent ticks in `O(1)` hash/tick with zero ZK proofs.
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        pay_seed: Hash,
        pool_scope: Hash,
        max_ticks: u64,
        sub_ticks_per_macro: u32,
        unit_price: u64,
        expiry_slot: u64,
        payee_owner_root: Hash,
        payer_refund_owner_root: Hash,
    ) -> Result<Self, Pool5PayWordError> {
        if sub_ticks_per_macro == 0 || sub_ticks_per_macro > 100_000 {
            return Err(Pool5PayWordError::InvalidTerms);
        }
        let terms = Pool5PayWordChannelTerms::open_registered(
            &pay_seed,
            max_ticks,
            unit_price,
            expiry_slot,
            payee_owner_root,
            payer_refund_owner_root,
        )?;
        let chan_domain = terms.chan_domain();
        let app_tag = terms.app_tag();
        let n = max_ticks as usize;
        let mut macro_chain = vec![[0u8; 32]; n + 1];
        macro_chain[n] = pay_seed;
        for i in (0..n).rev() {
            macro_chain[i] = payword_step_ts12(&chan_domain, &macro_chain[i + 1]);
        }
        debug_assert_eq!(macro_chain[0], terms.pay_root);
        let mut sub_roots = Vec::new();
        if sub_ticks_per_macro > 1 {
            sub_roots.reserve(n);
            for m in 1..=n {
                let sdom = sub_domain(&chan_domain, m as u32);
                let sseed = sub_seed(&chan_domain, m as u32, &macro_chain[m]);
                sub_roots.push(payword_chain_ts12(&sdom, &sseed, sub_ticks_per_macro));
            }
        }
        let opening = PayWordStreamOpening {
            terms,
            pool_scope,
            sub_ticks_per_macro,
            sub_roots,
        };
        Ok(Self {
            opening,
            chan_domain,
            app_tag,
            macro_chain,
            active_macro: 0,
            active_sub_chain: Vec::new(),
            next_tick: 1,
        })
    }

    pub fn opening(&self) -> &PayWordStreamOpening {
        &self.opening
    }

    pub fn terms(&self) -> &Pool5PayWordChannelTerms {
        &self.opening.terms
    }

    fn ensure_sub_chain(&mut self, m: u32) {
        if self.active_macro == m {
            return;
        }
        for h in &mut self.active_sub_chain {
            h.zeroize();
        }
        let s = self.opening.sub_ticks_per_macro as usize;
        let sdom = sub_domain(&self.chan_domain, m);
        let sseed = sub_seed(&self.chan_domain, m, &self.macro_chain[m as usize]);
        self.active_sub_chain.resize(s + 1, [0u8; 32]);
        self.active_sub_chain[s] = sseed;
        for i in (0..s).rev() {
            self.active_sub_chain[i] = payword_step_ts12(&sdom, &self.active_sub_chain[i + 1]);
        }
        self.active_macro = m;
    }

    /// Emit tick `tick` (`next_tick <= tick <= max_ticks * sub_ticks_per_macro`) as a canonical
    /// `108 B` `DTIK0001` frame. At every macro boundary (`tick % sub_ticks_per_macro == 0`), the
    /// frame reveals the settleable `DRGPW12` macro preimage directly!
    pub fn issue_tick(&mut self, tick: u64) -> Result<TabTickFrame, Pool5PayWordError> {
        let total = self.opening.total_ticks().ok_or(Pool5PayWordError::Overflow)?;
        if tick == 0 || tick > total || tick > u64::from(u32::MAX) {
            return Err(Pool5PayWordError::TickExceedsMax);
        }
        if tick < self.next_tick {
            return Err(dreggference_wire::tab_voucher::TabVoucherError::StaleOrReplayTick.into());
        }
        let stride = u64::from(self.opening.sub_ticks_per_macro);
        let preimage = if stride == 1 || tick % stride == 0 {
            let m = (tick / stride) as usize;
            self.macro_chain[m]
        } else {
            let m = ((tick - 1) / stride + 1) as u32;
            let s = (tick % stride) as usize;
            self.ensure_sub_chain(m);
            self.active_sub_chain[s]
        };
        self.next_tick = tick.saturating_add(1);
        Ok(TabTickFrame {
            tab_id: self.app_tag,
            allowance_id: self.opening.pool_scope,
            tick: tick as u32,
            preimage,
        })
    }
}

/// Payee-side `O(1)` hash-tick verifier for streaming `DRGPAYW/v1` tabs, tracking both the latest
/// verified micro-tick and the highest cryptographically settleable macro-tick `DVCH0001` voucher.
#[derive(Clone, Debug)]
pub struct PayWordStreamVerifier {
    opening: PayWordStreamOpening,
    chan_domain: Hash,
    app_tag: Hash,
    max_step_ticks: u32,
    highest_tick: u64,
    highest_macro: u32,
    highest_macro_preimage: Hash,
    cur_sub_macro: u32,
    cur_sub_tick: u32,
    cur_sub_preimage: Hash,
}

impl PayWordStreamVerifier {
    pub fn new(
        opening: PayWordStreamOpening,
        max_step_ticks: u32,
    ) -> Result<Self, Pool5PayWordError> {
        let _ = opening.terms.registered_amount()?;
        if opening.sub_ticks_per_macro == 0 || max_step_ticks == 0 {
            return Err(Pool5PayWordError::InvalidTerms);
        }
        if opening.sub_ticks_per_macro > 1
            && opening.sub_roots.len() != opening.terms.max_ticks as usize
        {
            return Err(Pool5PayWordError::InvalidTerms);
        }
        let chan_domain = opening.terms.chan_domain();
        let app_tag = opening.terms.app_tag();
        let pay_root = opening.terms.pay_root;
        Ok(Self {
            opening,
            chan_domain,
            app_tag,
            max_step_ticks,
            highest_tick: 0,
            highest_macro: 0,
            highest_macro_preimage: pay_root,
            cur_sub_macro: 0,
            cur_sub_tick: 0,
            cur_sub_preimage: [0u8; 32],
        })
    }

    /// Verify one `108 B` `DTIK0001` wire frame in `O(delta)` `TurboSHAKE256` calls.
    pub fn verify_wire_tick(&mut self, wire: &[u8]) -> Result<u64, Pool5PayWordError> {
        let frame = TabTickFrame::from_wire_bytes(wire)?;
        self.verify_frame(&frame)
    }

    /// Verify a decoded `DTIK0001` frame in `O(delta)` `TurboSHAKE256` calls.
    pub fn verify_frame(&mut self, frame: &TabTickFrame) -> Result<u64, Pool5PayWordError> {
        use dreggference_wire::tab_voucher::TabVoucherError;
        if frame.tab_id != self.app_tag {
            return Err(TabVoucherError::TabIdMismatch.into());
        }
        if frame.allowance_id != self.opening.pool_scope {
            return Err(TabVoucherError::AllowanceIdMismatch.into());
        }
        let total = self.opening.total_ticks().ok_or(Pool5PayWordError::Overflow)?;
        let tick = u64::from(frame.tick);
        if tick == 0 || tick > total {
            return Err(Pool5PayWordError::TickExceedsMax);
        }
        if tick <= self.highest_tick {
            return Err(TabVoucherError::StaleOrReplayTick.into());
        }
        let delta = tick - self.highest_tick;
        if delta > u64::from(self.max_step_ticks) {
            return Err(TabVoucherError::TickStepTooLarge.into());
        }
        let stride = u64::from(self.opening.sub_ticks_per_macro);
        if stride == 1 || tick % stride == 0 {
            let target_macro = (tick / stride) as u32;
            if target_macro <= self.highest_macro {
                return Err(TabVoucherError::StaleOrReplayTick.into());
            }
            let macro_delta = target_macro - self.highest_macro;
            let reached = payword_chain_ts12(&self.chan_domain, &frame.preimage, macro_delta);
            if reached != self.highest_macro_preimage {
                return Err(Pool5PayWordError::InvalidTickPreimage);
            }
            if stride > 1 {
                // Verify the macro preimage also binds the completed sub-chain root.
                let sdom = sub_domain(&self.chan_domain, target_macro);
                let sseed = sub_seed(&self.chan_domain, target_macro, &frame.preimage);
                let expected = self.opening.sub_roots[(target_macro - 1) as usize];
                if self.cur_sub_macro == target_macro && self.cur_sub_tick > 0 {
                    let rem = self.opening.sub_ticks_per_macro - self.cur_sub_tick;
                    if payword_chain_ts12(&sdom, &sseed, rem) != self.cur_sub_preimage {
                        return Err(Pool5PayWordError::InvalidTickPreimage);
                    }
                } else if payword_chain_ts12(&sdom, &sseed, self.opening.sub_ticks_per_macro) != expected {
                    return Err(Pool5PayWordError::InvalidTickPreimage);
                }
            }
            self.highest_macro = target_macro;
            self.highest_macro_preimage = frame.preimage;
            self.cur_sub_macro = target_macro;
            self.cur_sub_tick = 0;
            self.cur_sub_preimage = [0u8; 32];
        } else {
            let m = ((tick - 1) / stride + 1) as u32;
            let s = (tick % stride) as u32;
            let sdom = sub_domain(&self.chan_domain, m);
            let (prev_s, prev_h) = if self.cur_sub_macro == m && self.cur_sub_tick > 0 {
                (self.cur_sub_tick, self.cur_sub_preimage)
            } else {
                (0, self.opening.sub_roots[(m - 1) as usize])
            };
            if s <= prev_s {
                return Err(TabVoucherError::StaleOrReplayTick.into());
            }
            let reached = payword_chain_ts12(&sdom, &frame.preimage, s - prev_s);
            if reached != prev_h {
                return Err(Pool5PayWordError::InvalidTickPreimage);
            }
            self.cur_sub_macro = m;
            self.cur_sub_tick = s;
            self.cur_sub_preimage = frame.preimage;
        }
        self.highest_tick = tick;
        Ok(delta)
    }

    pub fn highest_tick(&self) -> u64 {
        self.highest_tick
    }

    pub fn highest_macro_tick(&self) -> u32 {
        self.highest_macro
    }

    /// Snapshot the highest settleable macro-tick `DVCH0001` voucher for `Pool5PayWord` ZK settlement.
    pub fn settlement_voucher(&self) -> TabTickVoucher {
        TabTickVoucher {
            tab_id: self.app_tag,
            allowance_id: self.opening.pool_scope,
            tick: self.highest_macro,
            preimage: self.highest_macro_preimage,
        }
    }
}

// --- Zero-Knowledge PayWord Settlement & Unilateral Expiry Refund ---

/// A `DRGPAYW/v1` PayWord settlement or post-expiry refund as a receiver sees it: leaks zero
/// payer/payee identities, asset IDs, tick counts, unit prices, or amounts.
#[derive(Clone, Debug)]
pub struct PayWordSettlement {
    pub anchor: Hash,
    pub nullifier: Hash,
    pub payee_proceeds_cm: Hash,
    pub payer_refund_cm: Hash,
    pub expiry_slot: u64,
    pub settle_mode: u64,
    pub proof: Proven,
}

impl PayWordSettlement {
    /// Fixed wire header: `anchor(32) || nf(32) || payee_cm(32) || refund_cm(32) || expiry(8) || mode(8) = 144 B`.
    pub const HEAD_BYTES: usize = 32 * 4 + 16;

    pub fn to_bytes(&self) -> Vec<u8> {
        let proof = self.proof.to_bytes();
        let mut out = Vec::with_capacity(Self::HEAD_BYTES + proof.len());
        out.extend_from_slice(&self.anchor);
        out.extend_from_slice(&self.nullifier);
        out.extend_from_slice(&self.payee_proceeds_cm);
        out.extend_from_slice(&self.payer_refund_cm);
        out.extend_from_slice(&self.expiry_slot.to_le_bytes());
        out.extend_from_slice(&self.settle_mode.to_le_bytes());
        out.extend_from_slice(&proof);
        out
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let (head, proof) = b.split_first_chunk::<{ Self::HEAD_BYTES }>()?;
        let at = |i: usize| <Hash>::try_from(&head[32 * i..32 * i + 32]).expect("32 bytes");
        let expiry_slot = u64::from_le_bytes(head[128..136].try_into().expect("8 bytes"));
        let settle_mode = u64::from_le_bytes(head[136..144].try_into().expect("8 bytes"));
        Some(PayWordSettlement {
            anchor: at(0),
            nullifier: at(1),
            payee_proceeds_cm: at(2),
            payer_refund_cm: at(3),
            expiry_slot,
            settle_mode,
            proof: Proven::from_bytes(proof)?,
        })
    }

    /// Reconstruct the canonical `26`-word `Pool5PayWordSettlePublic` statement.
    pub fn statement(&self, scope: &Hash, binding: &Hash) -> Pool5PayWordSettlePublic {
        Pool5PayWordSettlePublic {
            pool_root: self.anchor,
            pool_scope: *scope,
            nf: self.nullifier,
            payee_proceeds_cm: self.payee_proceeds_cm,
            payer_refund_cm: self.payer_refund_cm,
            expiry_slot: self.expiry_slot,
            settle_mode: self.settle_mode,
            binding: *binding,
        }
    }

    pub fn words(&self, scope: &Hash, binding: &Hash) -> [u64; 26] {
        self.statement(scope, binding).public_words()
    }

    /// Non-zero output note commitments minted into the `DRGPOOL5` tree (payee proceeds first,
    /// then payer refund if positive).
    pub fn output_commitments(&self) -> Vec<Hash> {
        let mut out = Vec::with_capacity(2);
        if self.payee_proceeds_cm != [0u8; 32] {
            out.push(self.payee_proceeds_cm);
        }
        if self.payer_refund_cm != [0u8; 32] {
            out.push(self.payer_refund_cm);
        }
        out
    }

    /// Verify both the slot/mode invariants (`checkPayWordHost`) and the Lean-emitted
    /// `pool5_payword_banked_d12_s16` proof (`Here` or `OnL1`).
    pub fn check_at(
        &self,
        scope: &Hash,
        binding: &Hash,
        current_slot: u64,
        profile: BinZkProfile,
        l1: bool,
    ) -> Result<(), String> {
        let st = self.statement(scope, binding);
        st.check_onchain_invariants(current_slot)
            .map_err(|e| format!("a PayWord settlement violates slot or mode invariants: {e:?}"))?;
        let words = st.public_words();
        let mut laps = Laps::start("payword");
        let res = match (&self.proof, l1) {
            (Proven::Here(p), false) => checked::slab(payword_circuit(), &words, binding, profile, p)
                .map_err(|e| format!("a PayWord settlement: {e}")),
            (p @ Proven::OnL1(_), true) => p
                .check_l1(l1_payword_key(), &words, profile)
                .map_err(|e| format!("a PayWord settlement: {e}")),
            _ => Err("a PayWord settlement proof in another form than the account's key asks for".into()),
        };
        laps.lap("the proof checked as a receiver does");
        res
    }

    /// Verify a `Proven::Machine` recursive hiding child for `ClosingBook` lane 18 (`Shown::Bound`).
    pub fn check_machine_at(
        &self,
        scope: &Hash,
        binding: &Hash,
        current_slot: u64,
    ) -> Result<(), String> {
        let st = self.statement(scope, binding);
        st.check_onchain_invariants(current_slot)
            .map_err(|e| format!("a PayWord settlement violates slot or mode invariants: {e:?}"))?;
        let Proven::Machine(p) = &self.proof else {
            return Err("expected a recursive PayWord proof".into());
        };
        dsig_slab::slab_circuit::machine::record(payword_circuit(), &st.public_words(), binding, p)
            .map(|_| ())
            .map_err(|e| format!("recursive PayWord proof: {e:?}"))
    }
}

/// Complete witness material needed to prove a `DRGPAYW/v1` channel settlement (`k > 0`) or
/// post-expiry refund (`k = 0`) at depth 12 (`s = 16`).
#[derive(Clone, Debug)]
pub struct PayWordSettling {
    pub scope: Hash,
    pub binding: Hash,
    pub root: Hash,
    pub asset_id: Hash,
    pub deposit_amt: u64,
    pub salt_in: [u8; 24],
    pub at: u32,
    pub path: Vec<QuadStep>,
    pub chan_secret: Hash,
    pub terms: Pool5PayWordChannelTerms,
    pub k: u64,
    pub tick_preimage: Hash,
    pub payee_salt: [u8; 24],
    pub auth_sk: Hash,
    pub auth_guard: Hash,
}

impl PayWordSettling {
    /// Construct a validated settlement/refund witness anchored in `tree`.
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        scope: Hash,
        binding: Hash,
        asset_id: Hash,
        deposit_amt: u64,
        salt_in: [u8; 24],
        at: u32,
        tree: &SparsePool5Tree,
        chan_secret: Hash,
        terms: Pool5PayWordChannelTerms,
        k: u64,
        tick_preimage: Hash,
        payee_salt: [u8; 24],
        auth_sk: Hash,
        auth_guard: Hash,
    ) -> Result<Self, String> {
        let (path, root) = tree.opening(at).ok_or("channel leaf is not in the tree")?;
        let note_in = terms.channel_note(asset_id, deposit_amt, &chan_secret, salt_in);
        if quad_path_root(&note_in.commitment(), &path) != root {
            return Err("channel note commitment does not match tree leaf".into());
        }
        Ok(Self {
            scope,
            binding,
            root,
            asset_id,
            deposit_amt,
            salt_in,
            at,
            path,
            chan_secret,
            terms,
            k,
            tick_preimage,
            payee_salt,
            auth_sk,
            auth_guard,
        })
    }

    pub fn wipe(&mut self) {
        self.chan_secret.zeroize();
        self.tick_preimage.zeroize();
        self.auth_sk.zeroize();
        self.auth_guard.zeroize();
        self.salt_in.zeroize();
        self.payee_salt.zeroize();
    }

    fn wire_witness(&self) -> Pool5PayWordSettleWitness {
        Pool5PayWordSettleWitness {
            depth: POOL5_QUAD_DEPTH,
            max_steps: POOL5_PAYWORD_DEFAULT_MAX_STEPS,
            pool_root: self.root,
            pool_scope: self.scope,
            asset_id: self.asset_id,
            deposit_amt: self.deposit_amt,
            salt_in: self.salt_in,
            leaf_idx: u64::from(self.at),
            chan_secret: self.chan_secret,
            terms: self.terms,
            path: self.path.clone(),
            k: self.k,
            tick_preimage: self.tick_preimage,
            payee_salt: self.payee_salt,
            auth_sk: self.auth_sk,
            auth_guardian_policy_root: self.auth_guard,
            binding: self.binding,
        }
    }

    /// Prove for off-chain/committee receivers (`Proven::Here`).
    pub fn prove(&self, profile: BinZkProfile, seed: Hash) -> Result<PayWordSettlement, String> {
        self.prove_for(profile, seed, false)
    }

    /// Prove for off-chain (`l1 = false`) or banked SBF verifier (`l1 = true`).
    pub fn prove_for(
        &self,
        profile: BinZkProfile,
        seed: Hash,
        l1: bool,
    ) -> Result<PayWordSettlement, String> {
        self.prove_kind(seed, Some((profile, l1)))
    }

    /// Prove as a recursive `Common128` `TransparentMachine` hiding child (`Proven::Machine`)
    /// for `ClosingBook` lane 18 (`Shown::Bound`).
    pub fn prove_machine(&self, seed: Hash) -> Result<PayWordSettlement, String> {
        self.prove_kind(seed, None)
    }

    fn prove_kind(
        &self,
        seed: Hash,
        legacy: Option<(BinZkProfile, bool)>,
    ) -> Result<PayWordSettlement, String> {
        let mut laps = Laps::start("payword");
        let wit = self.wire_witness();
        let (st, flat) = wit.build_statement_and_trace().map_err(|e| format!("{e:?}"))?;
        let flat = Zeroizing::new(flat);
        laps.lap("the statement and witness");
        let mut rng = XofRng::bound(
            seed,
            b"solana-squared/shielded-payword/v1",
            &[&self.binding, &self.root, &st.nf],
            &[&words(&self.auth_sk), &words(&self.chan_secret)],
        );
        if let Some((profile, true)) = legacy {
            let entropy = bytes(&std::array::from_fn(|_| rng.next_u64()));
            let pub_raw = st.public_words();
            let pub_words: Vec<(u16, u64)> = (0..).zip(pub_raw.iter().copied()).collect();
            let proved = prove_banked_sbf(
                BankedCircuit::PayWord,
                POOL5_QUAD_DEPTH,
                &[&flat],
                &[&pub_words],
                tier(profile),
                &entropy,
            )
            .ok_or("a PayWord settlement that does not prove")?;
            return Ok(PayWordSettlement {
                anchor: st.pool_root,
                nullifier: st.nf,
                payee_proceeds_cm: st.payee_proceeds_cm,
                payer_refund_cm: st.payer_refund_cm,
                expiry_slot: st.expiry_slot,
                settle_mode: st.settle_mode,
                proof: Proven::OnL1(proved.proof_bytes),
            });
        }
        let trace = bank_map(BankedCircuit::PayWord, POOL5_QUAD_DEPTH)
            .and_then(|m| m.bank(&flat))
            .ok_or("the PayWord banked trace")?;
        drop(flat);
        laps.lap("the witness in banked form");
        let trace = Zeroizing::new(trace);
        let pub_raw = st.public_words();
        let proof = if let Some((profile, _)) = legacy {
            prove_slab_circuit(
                payword_circuit(),
                &pub_raw,
                &trace,
                &self.binding,
                profile,
                Destination::Offchain,
                &mut rng,
            )
            .map(Proven::Here)
        } else {
            let mut coins = XofRng::bound(
                seed,
                b"solana-squared/recursive-payword/v1",
                &[&self.binding, &st.nf],
                &[&trace],
            );
            dsig_slab::slab_circuit::machine::prove(
                payword_circuit(),
                &pub_raw,
                &trace,
                &self.binding,
                &mut coins,
            )
            .map(Proven::Machine)
        }
        .map_err(|e| format!("a PayWord settlement: {e:?}"))?;
        laps.lap("the proof");
        Ok(PayWordSettlement {
            anchor: st.pool_root,
            nullifier: st.nf,
            payee_proceeds_cm: st.payee_proceeds_cm,
            payer_refund_cm: st.payer_refund_cm,
            expiry_slot: st.expiry_slot,
            settle_mode: st.settle_mode,
            proof,
        })
    }
}

/// Binary proving job handed from `wallet.wasm` to `prover.wasm` (`SSQPWST1`).
/// Zeroizes secrets when dropped.
#[derive(Clone, Debug)]
pub struct PayWordJob {
    pub profile: BinZkProfile,
    pub on_l1: bool,
    pub seed: Hash,
    pub current_slot: u64,
    pub settling: PayWordSettling,
}

impl PayWordJob {
    pub const TAG: &'static [u8; 8] = b"SSQPWST1";

    pub fn wipe(&mut self) {
        self.seed.zeroize();
        self.settling.wipe();
    }

    pub fn to_bytes(&self) -> Option<Zeroizing<Vec<u8>>> {
        let s = &self.settling;
        if s.path.len() != POOL5_QUAD_DEPTH {
            return None;
        }
        let prof_idx = PROFILES.iter().position(|p| *p == self.profile)? as u8;
        let flags = prof_idx | ((self.on_l1 as u8) << 7);
        let mut b = Zeroizing::new(Vec::with_capacity(2048));
        b.extend_from_slice(Self::TAG);
        b.push(flags);
        b.extend_from_slice(&self.seed);
        b.extend_from_slice(&self.current_slot.to_le_bytes());
        for h in [
            &s.scope,
            &s.binding,
            &s.root,
            &s.asset_id,
            &s.chan_secret,
            &s.terms.pay_root,
            &s.terms.payee_owner_root,
            &s.terms.payer_refund_owner_root,
            &s.tick_preimage,
            &s.auth_sk,
            &s.auth_guard,
        ] {
            b.extend_from_slice(h);
        }
        b.extend_from_slice(&s.deposit_amt.to_le_bytes());
        b.extend_from_slice(&s.salt_in);
        b.extend_from_slice(&s.at.to_le_bytes());
        b.extend_from_slice(&s.terms.max_ticks.to_le_bytes());
        b.extend_from_slice(&s.terms.unit_price.to_le_bytes());
        b.extend_from_slice(&s.terms.expiry_slot.to_le_bytes());
        b.extend_from_slice(&s.k.to_le_bytes());
        b.extend_from_slice(&s.payee_salt);
        for step in &s.path {
            b.extend_from_slice(step.siblings.as_flattened());
        }
        Some(b)
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        struct R<'a>(&'a [u8]);
        impl R<'_> {
            fn take<const N: usize>(&mut self) -> Option<[u8; N]> {
                let (a, rest) = self.0.split_first_chunk::<N>()?;
                self.0 = rest;
                Some(*a)
            }
        }
        let mut r = R(b.strip_prefix(Self::TAG)?);
        let flags = r.take::<1>()?[0];
        let on_l1 = (flags & 0x80) != 0;
        let profile = *PROFILES.get((flags & 0x7f) as usize)?;
        let seed = r.take::<32>()?;
        let current_slot = u64::from_le_bytes(r.take::<8>()?);
        let scope = r.take::<32>()?;
        let binding = r.take::<32>()?;
        let root = r.take::<32>()?;
        let asset_id = r.take::<32>()?;
        let chan_secret = r.take::<32>()?;
        let pay_root = r.take::<32>()?;
        let payee_owner_root = r.take::<32>()?;
        let payer_refund_owner_root = r.take::<32>()?;
        let tick_preimage = r.take::<32>()?;
        let auth_sk = r.take::<32>()?;
        let auth_guard = r.take::<32>()?;
        let deposit_amt = u64::from_le_bytes(r.take::<8>()?);
        let salt_in = r.take::<24>()?;
        let at = u32::from_le_bytes(r.take::<4>()?);
        let max_ticks = u64::from_le_bytes(r.take::<8>()?);
        let unit_price = u64::from_le_bytes(r.take::<8>()?);
        let expiry_slot = u64::from_le_bytes(r.take::<8>()?);
        let k = u64::from_le_bytes(r.take::<8>()?);
        let payee_salt = r.take::<24>()?;
        let mut path = Vec::with_capacity(POOL5_QUAD_DEPTH);
        for l in 0..POOL5_QUAD_DEPTH {
            let pos = ((at >> (2 * l)) & 3) as u8;
            path.push(QuadStep {
                position: pos,
                siblings: [r.take::<32>()?, r.take::<32>()?, r.take::<32>()?],
            });
        }
        if !r.0.is_empty() {
            return None;
        }
        let terms = Pool5PayWordChannelTerms {
            pay_root,
            max_ticks,
            unit_price,
            expiry_slot,
            payee_owner_root,
            payer_refund_owner_root,
        };
        Some(PayWordJob {
            profile,
            on_l1,
            seed,
            current_slot,
            settling: PayWordSettling {
                scope,
                binding,
                root,
                asset_id,
                deposit_amt,
                salt_in,
                at,
                path,
                chan_secret,
                terms,
                k,
                tick_preimage,
                payee_salt,
                auth_sk,
                auth_guard,
            },
        })
    }
}

pub use dreggference_wire::pool5_payword::{
    PAYWORD_SETTLE_MODE_REFUND as MODE_REFUND, PAYWORD_SETTLE_MODE_TICKS as MODE_TICKS,
    POOL5_PAYWORD_DEFAULT_MAX_STEPS as MAX_STEPS,
};

#[cfg(test)]
mod tests {
    use super::*;
    use dreggference_wire::pool5_payword::{PAYWORD_SETTLE_MODE_REFUND, PAYWORD_SETTLE_MODE_TICKS};
    use super::super::shielded_note::{Owned, Spending, note_asset, owner_of, renew_binding};

    #[test]
    fn payword_streaming_16000_ticks_open_settle_refund_and_negative_refusals() {
        let scope = [0x11u8; 32];
        let asset_id = note_asset(0);
        let payer_sk = [0x21u8; 32];
        let payer_guard = [0x22u8; 32];
        let payee_sk = [0x31u8; 32];
        let payee_guard = [0x32u8; 32];
        let payer_owner = owner_of(&payer_sk, &payer_guard);
        let payee_owner = owner_of(&payee_sk, &payee_guard);
        let chan_secret = [0x44u8; 32];
        let pay_seed = [0x55u8; 32];
        let expiry_slot = 1_000u64;

        // 1. Open a 16-macro x 1,000-sub-tick = 16,000 sub-cent tick tab from a standard DRGPOOL5 note
        let mut payer = PayWordStreamPayer::new(
            pay_seed,
            scope,
            16,
            1_000,
            10_000,
            expiry_slot,
            payee_owner,
            payer_owner,
        )
        .unwrap();
        assert_eq!(payer.opening().total_ticks(), Some(16_000));
        let terms = *payer.terms();
        let salt_in = [0x66u8; 24];
        let open_notes = payword_open_notes_from_total(
            asset_id,
            500_000,
            160_000,
            &terms,
            &chan_secret,
            salt_in,
            (payer_owner, [0x67u8; 24]),
        )
        .unwrap();
        assert_eq!(open_notes[0].amount, 160_000);
        assert_eq!(open_notes[0].app_tag, terms.app_tag());
        assert_eq!(open_notes[1].amount, 340_000);
        assert!(open_notes[1].is_standard());

        // Verify the opening spend itself builds a valid Pool5Spend witness
        let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
        let funded = Owned {
            key: payer_sk,
            guard: payer_guard,
            note: DrgPool5Note::standard(asset_id, 500_000, payer_owner, [0x60u8; 24]),
        };
        let (funded_at, _) = tree.insert(funded.note.commitment()).unwrap();
        let _open_spend = Spending::new(
            scope,
            renew_binding(&scope),
            &funded,
            funded_at,
            &tree,
            open_notes,
            0,
        )
        .unwrap();

        // Insert channel note into the DRGPOOL5 tree
        let (chan_at, _) = tree.insert(open_notes[0].commitment()).unwrap();

        // 2. Stream 10,500 sub-cent ticks off-chain with ZERO ZK proofs!
        let mut verifier = PayWordStreamVerifier::new(payer.opening().clone(), 16).unwrap();
        for t in 1..=10_500u64 {
            let frame = payer.issue_tick(t).unwrap();
            let wire = frame.to_wire_bytes();
            assert_eq!(wire.len(), 108);
            assert_eq!(verifier.verify_wire_tick(&wire).unwrap(), 1);
        }
        assert_eq!(verifier.highest_tick(), 10_500);
        assert_eq!(verifier.highest_macro_tick(), 10);

        // Forged tick preimage is refused immediately
        let mut bad_frame = payer.issue_tick(10_501).unwrap();
        bad_frame.preimage[0] ^= 0xFF;
        assert!(verifier.verify_frame(&bad_frame).is_err());

        // 3. Prove merchant settlement (k = 10 of 16 macro-ticks -> paid 100_000, refund 60_000)
        let voucher = verifier.settlement_voucher();
        assert_eq!(voucher.tick, 10);
        let binding = payword_binding(&scope);
        let settling = PayWordSettling::new(
            scope,
            binding,
            asset_id,
            160_000,
            salt_in,
            chan_at,
            &tree,
            chan_secret,
            terms,
            u64::from(voucher.tick),
            voucher.preimage,
            [0x77u8; 24],
            payee_sk,
            payee_guard,
        )
        .unwrap();

        // Job wire roundtrip
        let job = PayWordJob {
            profile: BinZkProfile::Everyday80,
            on_l1: false,
            seed: [0x81u8; 32],
            current_slot: 500,
            settling: settling.clone(),
        };
        let raw_job = job.to_bytes().unwrap();
        let dec_job = PayWordJob::from_bytes(&raw_job).unwrap();
        assert_eq!(dec_job.settling.k, 10);

        // Off-chain proof + wire roundtrip + verification
        let settled = settling.prove(BinZkProfile::Everyday80, [0x81u8; 32]).unwrap();
        let decoded = PayWordSettlement::from_bytes(&settled.to_bytes()).unwrap();
        decoded
            .check_at(&scope, &binding, 500, BinZkProfile::Everyday80, false)
            .unwrap();
        assert_eq!(decoded.settle_mode, PAYWORD_SETTLE_MODE_TICKS);
        assert_eq!(
            decoded.payee_proceeds_cm,
            terms.payee_proceeds_note(asset_id, 100_000, [0x77u8; 24]).commitment()
        );
        assert_eq!(
            decoded.payer_refund_cm,
            terms.payer_refund_note(asset_id, 60_000, salt_in).commitment()
        );
        // Payer can recover refund note without any voucher/memo!
        assert_eq!(
            terms.recover_refund(&open_notes[0], &decoded.payer_refund_cm).map(|(k, n)| (k, n.amount)),
            Some((10, 60_000))
        );

        // Negative: forged tick index fails witness synthesis
        let mut forged = settling.clone();
        forged.k = 11;
        assert!(forged.prove(BinZkProfile::Everyday80, [0x82u8; 32]).is_err());

        // 4. Unilateral expiry refund (k = 0): refused before expiry, accepted at/after expiry
        let refund_wit = PayWordSettling::new(
            scope,
            binding,
            asset_id,
            160_000,
            salt_in,
            chan_at,
            &tree,
            chan_secret,
            terms,
            0,
            terms.pay_root,
            [0u8; 24],
            payer_sk,
            payer_guard,
        )
        .unwrap();
        let refunded = refund_wit.prove(BinZkProfile::Everyday80, [0x83u8; 32]).unwrap();
        assert_eq!(refunded.settle_mode, PAYWORD_SETTLE_MODE_REFUND);
        assert_eq!(refunded.nullifier, settled.nullifier, "1-note-1-nullifier law");
        assert!(
            refunded
                .check_at(&scope, &binding, expiry_slot - 1, BinZkProfile::Everyday80, false)
                .is_err(),
            "premature refund before expiry_slot must be refused"
        );
        refunded
            .check_at(&scope, &binding, expiry_slot, BinZkProfile::Everyday80, false)
            .unwrap();
    }

    #[test]
    fn payword_circuit_supports_recursive_transparent_machine() {
        let shape = dsig_slab::slab_circuit::machine::shape(payword_circuit(), 32)
            .expect("pool5_payword_banked_d12_s16 fits TransparentMachine");
        assert!(!shape.bank.is_empty());
    }
}
