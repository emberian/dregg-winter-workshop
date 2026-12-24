// SPDX-License-Identifier: AGPL-3.0-or-later
//! Slot receipts for consecutive slots from one process: a prover that keeps what does not change
//! from slot to slot, and a receiver that carries each slot's bank hash and last blockhash into the
//! next.
//!
//! [`WarmSlotProver`] lays out the epoch and certificate circuits and proves the epoch's key table
//! once, keeps the Ed25519 batch layouts by signature count, and (through `dsig_sidecar::field`'s
//! per-process cache) builds each elliptic-curve FFT domain the first time a proof needs it. With
//! `--features vulkan` and `use_gpu` its proofs run on one shared Vulkan service. Every receipt it
//! writes holds the same epoch proof.
//!
//! [`WarmChainReceiver`] receives receipts of consecutive slots with [`Receiver`], conservation
//! sections included, and takes the parent bank hash and last blockhash of slot `s + 1` from slot
//! `s`'s verified [`Statement`]. A receipt it refuses leaves it where it was. It verifies the epoch
//! proof again with every slot.

use core::marker::PhantomData;
use std::collections::BTreeMap;
use std::path::Path;
use std::time::Instant;

use dsig_binfield::pcs_plan::Destination;
use dsig_field::rng::XofRng;
use dsig_sidecar::bls12381::witness::pairing_copy;
use dsig_sidecar::bls12381::{BlsCertificate, BlsEpoch, cert_copies, parse_witnesses};
use dsig_sidecar::ed25519;
use dsig_sidecar::fields::{Fp25519, FpBls381};
use dsig_sidecar::sidecar::{Sidecar, SidecarProof, TableState};
use dsig_slab::slab_circuit::{
    CommittedSlabTable, LoadedSlabCircuit, prove_slab_circuit_transparent,
    prove_slab_circuit_transparent_with_table,
};

use super::account_proof::{
    AccountInfoProof, AccountInfoSnapshot, BankOpenStructure, BankTable, LightClientSlotAnchor,
};
#[cfg(feature = "lean-native")]
use super::partial_zk::PartialVerifyStats;
use super::partial_zk::{BlockData, HeldAccounts, PartialExecProof, ProvedBlock, extract_conservation, parse_sbnk_v2_changes};
#[cfg(feature = "lean-native")]
use super::{Bytes, Held, ReceiveMs, Received, Receiver, Statement};
use super::{
    BankRecords, CONTEXT, Capture, Level, SlotProofs, SlotReceipt, batch_layouts, hash_to_g2,
};

#[cfg(feature = "vulkan")]
fn shared_gpu_client() -> Result<&'static dsig_slab::gpu::GpuClient, String> {
    static CLIENT: std::sync::OnceLock<Result<dsig_slab::gpu::GpuClient, String>> =
        std::sync::OnceLock::new();
    CLIENT
        .get_or_init(|| {
            dsig_slab::gpu::GpuService::start()
                .map(|svc| svc.detach())
                .map_err(|e| format!("Vulkan GPU service init failed: {e:?}"))
        })
        .as_ref()
        .map_err(Clone::clone)
}

fn run_sidecar_scope<R>(use_gpu: bool, f: impl FnOnce() -> R) -> Result<R, String> {
    if !use_gpu {
        #[cfg(feature = "vulkan")]
        dsig_slab::gpu::set_gpu_policy(dsig_slab::gpu::GpuPolicy::Off);
        return Ok(f());
    }
    #[cfg(feature = "vulkan")]
    {
        let gpu = shared_gpu_client()?;
        Ok(dsig_slab::gpu::dsig_vulkan::service::with_sidecar_service(gpu, f))
    }
    #[cfg(not(feature = "vulkan"))]
    {
        Err("--gpu requires building panzk-zkvm with --features vulkan".into())
    }
}

fn run_slab_scope<R>(use_gpu: bool, f: impl FnOnce() -> R) -> Result<R, String> {
    if !use_gpu {
        #[cfg(feature = "vulkan")]
        dsig_slab::gpu::set_gpu_policy(dsig_slab::gpu::GpuPolicy::Off);
        return Ok(f());
    }
    #[cfg(feature = "vulkan")]
    {
        let gpu = shared_gpu_client()?;
        let (r, _) = dsig_slab::gpu::try_with_gpu(gpu, f)
            .map_err(|e| format!("Vulkan slab scope failed: {e:?}"))?;
        Ok(r)
    }
    #[cfg(not(feature = "vulkan"))]
    {
        Err("--gpu requires building panzk-zkvm with --features vulkan".into())
    }
}

/// Breakdown of warm per-slot proving time in milliseconds.
#[derive(Clone, Copy, Debug, Default)]
pub struct WarmSlotProveMs {
    pub cert_witness: f64,
    pub cert_prove: f64,
    pub ed25519_witness: f64,
    pub ed25519_prove: f64,
    pub bank_witness: f64,
    pub bank_prove: f64,
    pub partial_zk_extract: f64,
    pub partial_zk_prove: f64,
}

impl WarmSlotProveMs {
    pub fn base_total(&self) -> f64 {
        self.cert_witness
            + self.cert_prove
            + self.ed25519_witness
            + self.ed25519_prove
            + self.bank_witness
            + self.bank_prove
    }

    pub fn total(&self) -> f64 {
        self.base_total() + self.partial_zk_extract + self.partial_zk_prove
    }
}

/// Output of proving one slot in [`WarmSlotProver`].
pub struct ProvedStreamSlot<L: Level> {
    pub slot: u64,
    pub carrier: u64,
    pub receipt: SlotReceipt<L>,
    pub receipt_bytes: Vec<u8>,
    pub prove_ms: WarmSlotProveMs,
    pub covered_accounts: usize,
    pub covered_steps: usize,
    pub bank_circuit: LoadedSlabCircuit,
    pub retained_bank_table: Option<CommittedSlabTable>,
}

/// Persistent warm-domain prover for consecutive mainnet slots of an epoch at security level `L`.
pub struct WarmSlotProver<L: Level> {
    pub epoch_num: u64,
    pub ranks: usize,
    pub use_gpu: bool,
    pub epoch: BlsEpoch,
    pub cert: BlsCertificate,
    pub key_copies: Vec<Vec<FpBls381>>,
    pub epoch_proof: SidecarProof<L::Bls>,
    pub epoch_table: TableState<L::Bls>,
    /// Milliseconds of [`Self::initialize`]: reading and laying out, then the epoch proof.
    pub warmup_layout_ms: f64,
    pub warmup_epoch_prove_ms: f64,
    /// The mints and lookup tables the receiver of the next receipt holds, which sections may read.
    pub accounts: HeldAccounts,
    batch_cache: BTreeMap<usize, Vec<Sidecar<Fp25519>>>,
    level: PhantomData<L>,
}

impl<L: Level> WarmSlotProver<L> {
    /// The prover of `first_capture`'s epoch: layouts, `first_capture`'s Ed25519 batch layouts, and
    /// the epoch's key table proved. The first slot still builds the Ed25519 FFT domain.
    pub fn initialize(
        first_capture: &Capture,
        use_gpu: bool,
        rng: &mut XofRng,
    ) -> Result<Self, String> {
        let e = |err: dsig_sidecar::sidecar::SidecarError| format!("{err:?}");
        // The stream's steps are written together, so the first answers for the format of all.
        #[cfg(feature = "lean-native")]
        {
            let bank = first_capture.bank()?;
            super::written_by_this_lean(first_capture.slot, 0, &bank.shape, &bank.slcl)?;
        }
        let t_lay = Instant::now();
        let ranks = first_capture.ranks()?;
        let epoch_num = first_capture.slot / 432_000;
        let epoch = BlsEpoch::new::<L::Bls>(ranks, L::PROFILE, Destination::Offchain).map_err(e)?;
        let cert =
            BlsCertificate::new::<L::Bls>(ranks, L::PROFILE, Destination::Offchain).map_err(e)?;
        let wit_path = first_capture.root.join(format!(
            "dsig-v2/crates/dsig-sidecar/circuits/alpenglow_keys_{epoch_num}.wit"
        ));
        let wit =
            std::fs::read(&wit_path).map_err(|err| format!("{}: {err}", wit_path.display()))?;
        let key_copies = parse_witnesses(&wit, epoch.keys.circuit.in_size).map_err(e)?;

        let mut batch_cache = BTreeMap::new();
        let wire_path = first_capture
            .root
            .join(format!("consensus/solcap/mainnet/block-{}.wire", first_capture.slot));
        if let Ok(wire_bytes) = std::fs::read(&wire_path)
            && let Some(sigs) = ed25519::wire_signatures(&wire_bytes)
        {
            batch_cache.insert(sigs.len(), batch_layouts::<L>(sigs.len())?);
        }
        let warmup_layout_ms = t_lay.elapsed().as_secs_f64() * 1e3;

        let t_ep = Instant::now();
        let (_, epoch_proof, epoch_table) =
            run_sidecar_scope(use_gpu, || epoch.prove::<L::Bls>(&key_copies, rng))?.map_err(e)?;
        let warmup_epoch_prove_ms = t_ep.elapsed().as_secs_f64() * 1e3;

        Ok(Self {
            epoch_num,
            ranks,
            use_gpu,
            epoch,
            cert,
            key_copies,
            epoch_proof,
            epoch_table,
            warmup_layout_ms,
            warmup_epoch_prove_ms,
            accounts: HeldAccounts::default(),
            batch_cache,
            level: PhantomData,
        })
    }

    /// The receipt of `capture`'s slot. With the slot's account changes (`sbnk_path`, an `SBNK` v2
    /// file) it carries a conservation section, when the slot has a step to cover; with
    /// `retain_table_for_rpc` the result keeps the committed bank step table for account proofs.
    pub fn prove_slot(
        &mut self,
        capture: &Capture,
        sbnk_path: Option<&Path>,
        retain_table_for_rpc: bool,
        rng: &mut XofRng,
    ) -> Result<ProvedStreamSlot<L>, String> {
        if capture.slot / 432_000 != self.epoch_num {
            return Err(format!(
                "slot {} belongs to epoch {}, warm prover holds epoch {}",
                capture.slot,
                capture.slot / 432_000,
                self.epoch_num
            ));
        }
        let e = |err: dsig_sidecar::sidecar::SidecarError| format!("{err:?}");
        let mut ms = WarmSlotProveMs::default();

        let fast_cert = capture.certificate(capture.carrier, self.ranks)?;
        if fast_cert.slot != capture.slot {
            return Err(format!(
                "carrier {} certifies slot {}, expected {}",
                capture.carrier, fast_cert.slot, capture.slot
            ));
        }
        let shared = capture.shared(&fast_cert, |_, _| ())?;
        let wire_path = capture
            .root
            .join(format!("consensus/solcap/mainnet/block-{}.wire", capture.slot));
        let wire_bytes =
            std::fs::read(&wire_path).map_err(|err| format!("{}: {err}", wire_path.display()))?;
        let all_sigs = ed25519::wire_signatures(&wire_bytes)
            .ok_or("wire is not SVMWIRE1 transactions with signers and signatures")?;

        if !self.batch_cache.contains_key(&all_sigs.len()) {
            let l = batch_layouts::<L>(all_sigs.len())?;
            self.batch_cache.insert(all_sigs.len(), l);
        }

        // 1. Alpenglow BLS fast-finalization certificate proof (against warm `self.epoch_table`)
        let t = Instant::now();
        let (copies, end) = cert_copies(&self.key_copies, &fast_cert.bits);
        let cert_h = hash_to_g2(&fast_cert.payload());
        let pairing = pairing_copy(&fast_cert.sig, &cert_h, &[end[1], end[2]])
            .ok_or("certificate signature does not decode")?;
        ms.cert_witness = t.elapsed().as_secs_f64() * 1e3;

        let t = Instant::now();
        let use_gpu = self.use_gpu;
        let (_, cert_proof) = run_sidecar_scope(use_gpu, || {
            self.cert
                .prove::<L::Bls>(&self.epoch_table, &copies, &pairing, rng)
        })?
        .map_err(e)?;
        ms.cert_prove = t.elapsed().as_secs_f64() * 1e3;

        // 2. Batched Ed25519 transaction signature proofs
        let layouts = &self.batch_cache[&all_sigs.len()];
        let mut sig_proofs = Vec::with_capacity(layouts.len());
        let mut start = 0usize;
        for sc in layouts {
            let k = sc.n;
            let t = Instant::now();
            let wit_copies: Vec<Vec<Fp25519>> = all_sigs[start..start + k]
                .iter()
                .map(|(key, sig, msg)| ed25519::witness(key, sig, msg))
                .collect();
            ms.ed25519_witness += t.elapsed().as_secs_f64() * 1e3;

            let t = Instant::now();
            let (_, sp) =
                run_sidecar_scope(use_gpu, || sc.prove::<L::Ed>(&wit_copies, rng))?.map_err(e)?;
            ms.ed25519_prove += t.elapsed().as_secs_f64() * 1e3;
            sig_proofs.push(sp);
            start += k;
        }

        // 3. BankOpen BLAKE3 tree-opening + LtHash + bank_hash proof
        let bank_in = capture.bank()?;
        let bank_circuit =
            LoadedSlabCircuit::from_slcl_bytes(&bank_in.slcl).map_err(|err| format!("{err:?}"))?;
        let t = Instant::now();
        let bank_witness = bank_circuit
            .run(&bank_in.slrn, &bank_in.values)
            .map_err(|err| format!("{err:?}"))?;
        let pub_io: Vec<u64> = bank_circuit
            .pub_io_words()
            .iter()
            .map(|&i| bank_witness[i])
            .collect();
        ms.bank_witness = t.elapsed().as_secs_f64() * 1e3;

        let need_table = sbnk_path.is_some() || retain_table_for_rpc;
        let t = Instant::now();
        let (bank_proof, mut maybe_table) = if need_table {
            let (bp, tbl) = run_slab_scope(use_gpu, || {
                prove_slab_circuit_transparent_with_table(
                    &bank_circuit,
                    &pub_io,
                    &bank_witness,
                    CONTEXT,
                    L::BANK,
                    Destination::Offchain,
                    rng,
                )
            })?
            .map_err(|err| format!("{err:?}"))?;
            (bp, Some(tbl))
        } else {
            let bp = run_slab_scope(use_gpu, || {
                prove_slab_circuit_transparent(
                    &bank_circuit,
                    &pub_io,
                    &bank_witness,
                    CONTEXT,
                    L::BANK,
                    Destination::Offchain,
                    rng,
                )
            })?
            .map_err(|err| format!("{err:?}"))?;
            (bp, None)
        };
        ms.bank_prove = t.elapsed().as_secs_f64() * 1e3;

        // 4. Optional Partial-Execution ZK Conservation proof (`PARTZK01`)
        let (mut covered_accounts, mut covered_steps) = (0usize, 0usize);
        let partial_proof = if let Some(sp) = sbnk_path {
            let t = Instant::now();
            let sbnk_bytes =
                std::fs::read(sp).map_err(|err| format!("{}: {err}", sp.display()))?;
            let accounts = parse_sbnk_v2_changes(&sbnk_bytes)?;
            let changes = BankRecords::changes(&bank_in.shape)?;
            let block = BlockData { items: &all_sigs, accounts: &accounts, changes: &changes, words: &bank_witness };
            let section = extract_conservation(&[block], capture.slot, &self.accounts)?;
            ms.partial_zk_extract = t.elapsed().as_secs_f64() * 1e3;
            if section.blocks.is_empty() {
                None
            } else {
                covered_accounts = section.blocks[0].accounts.len();
                covered_steps = section.blocks[0].steps.len();
                let table = maybe_table.as_ref().expect("table retained");
                let block = ProvedBlock { items: &all_sigs, changes: &changes, table };
                let t = Instant::now();
                let held = &self.accounts;
                let pp = run_slab_scope(use_gpu, || PartialExecProof::prove::<L>(section, &[block], capture.slot, held, rng))??;
                ms.partial_zk_prove = t.elapsed().as_secs_f64() * 1e3;
                Some(pp)
            }
        } else {
            None
        };

        if !retain_table_for_rpc {
            maybe_table = None;
        }

        self.accounts.learn(capture.slot, partial_proof.as_ref().map_or(&[], |p| &p.seen));
        let receipt = SlotReceipt {
            shared,
            shape: bank_in.shape,
            proofs: SlotProofs {
                epoch: self.epoch_proof.clone(),
                cert: cert_proof,
                sigs: sig_proofs,
                bank: bank_proof,
            },
            partial: partial_proof,
        };
        let batch_refs: Vec<&Sidecar<Fp25519>> = layouts.iter().collect();
        let receipt_bytes = receipt.to_bytes(&self.epoch, &self.cert, &batch_refs);

        Ok(ProvedStreamSlot {
            slot: capture.slot,
            carrier: capture.carrier,
            receipt,
            receipt_bytes,
            prove_ms: ms,
            covered_accounts,
            covered_steps,
            bank_circuit,
            retained_bank_table: maybe_table,
        })
    }
}

/// The [`AccountInfoProof`] of `target_pubkey` after a slot proved with its table kept, from the
/// slot's `SBNK` v2 file (`None`: the first token account among the changed ones, else the first
/// account), and the anchor a client that received the slot's receipt holds.
pub fn build_rpc_account_proof_from_slot<L: Level>(
    proved: &ProvedStreamSlot<L>,
    sbnk_bytes: &[u8],
    target_pubkey: Option<[u8; 32]>,
    rng: &mut XofRng,
) -> Result<(LightClientSlotAnchor, AccountInfoProof), String> {
    let table = proved
        .retained_bank_table
        .as_ref()
        .ok_or("ProvedStreamSlot did not retain its committed BankOpen table")?;
    let structure = BankOpenStructure::from_circuit(&proved.bank_circuit)?;
    let changes = parse_sbnk_v2_changes(sbnk_bytes)?;

    let live_posts: Vec<AccountInfoSnapshot> = changes.into_iter().filter_map(|(_, _, new_opt)| new_opt).collect();
    if live_posts.len() != structure.after_count {
        return Err(format!(
            "SBNK live post count {} != BankOpen after_count {}",
            live_posts.len(),
            structure.after_count
        ));
    }

    let snapshot = match target_pubkey {
        Some(pk) => live_posts
            .into_iter()
            .find(|a| a.pubkey == pk)
            .ok_or("requested pubkey is not in this slot's added records")?,
        None => {
            live_posts
                .iter()
                .find(|a| {
                    a.owner == super::partial_zk::TOKEN_2022_PROGRAM_ID
                        || a.owner == super::partial_zk::SPL_TOKEN_PROGRAM_ID
                })
                .cloned()
                .unwrap_or_else(|| live_posts[0].clone())
        }
    };

    // The records are in the order of the step's forms, not of the addresses: the account's is the one
    // whose head begins with its address, a byte a word.
    let w_off = table.words_word_offset;
    let words = table.table.words();
    let after_index = (0..structure.after_count)
        .find(|&k| {
            let head = w_off + structure.after_base + super::account_proof::BANK_RECORD_WORDS * k;
            words[head..head + 32].iter().zip(&snapshot.pubkey).all(|(&w, &b)| w == b as u64)
        })
        .ok_or("the bank step has no added record of that address")?;

    // Derive bank_hash from the last 8 pub_io words (big-endian u32s)
    let pub_io: Vec<u64> = proved
        .bank_circuit
        .pub_io_words()
        .iter()
        .map(|&i| table.table.words()[w_off + i])
        .collect();
    let mut bank_hash = [0u8; 32];
    for (j, &word) in pub_io[pub_io.len() - 8..].iter().enumerate() {
        bank_hash[4 * j..4 * (j + 1)].copy_from_slice(&(word as u32).to_be_bytes());
    }

    let anchor = LightClientSlotAnchor {
        slot: proved.slot,
        bank_hash,
        bank: BankTable::of_committed(table),
        target: L::BANK,
        bit_vars: table.table.params().bit_vars,
        words_word_offset: table.words_word_offset,
        after_base: structure.after_base,
        after_count: structure.after_count,
    };
    let proof =
        AccountInfoProof::prove(proved.slot, &structure, table, after_index, snapshot, rng)?;
    Ok((anchor, proof))
}

/// The receiver of consecutive slots' receipts: it starts from a checkpoint and holds the last
/// verified slot's bank hash and last blockhash.
#[cfg(feature = "lean-native")]
pub struct WarmChainReceiver<L: Level> {
    pub held: Held,
    /// The mints and lookup tables it holds: those it starts with, and those of the sections it received.
    pub accounts: HeldAccounts,
    pub ranks: usize,
    pub verified_slots: Vec<u64>,
    level: PhantomData<L>,
}

#[cfg(feature = "lean-native")]
impl<L: Level> WarmChainReceiver<L> {
    pub fn new(initial_held: Held, ranks: usize) -> Self {
        Self {
            held: initial_held,
            accounts: HeldAccounts::default(),
            ranks,
            verified_slots: Vec::new(),
            level: PhantomData,
        }
    }

    /// Verify the next slot's `receipt_bytes`, enforcing consecutive slot
    /// progression and advancing `self.held.parent` and `self.held.parent_last` to the verified
    /// `Statement`'s `(bank, last)`.
    pub fn receive_next_slot(
        &mut self,
        expected_slot: u64,
        receipt_bytes: &[u8],
    ) -> Result<(Statement, ReceiveMs, Bytes, Option<PartialVerifyStats>, LightClientSlotAnchor), String>
    {
        if let Some(&prev_slot) = self.verified_slots.last()
            && expected_slot != prev_slot + 1
        {
            return Err(format!(
                "non-consecutive slot {expected_slot} after {prev_slot}"
            ));
        }
        let mut rx = Receiver::<L>::new(self.held.clone(), self.ranks)?;
        rx.accounts = self.accounts.clone();
        let Received { statement: st, ms, bytes, partial: partial_stats, seen, bank_circuit, bank_table } =
            rx.receive_bytes_with_partial(receipt_bytes)?;
        if st.slot != expected_slot {
            return Err(format!(
                "verified statement slot {} != expected slot {expected_slot}",
                st.slot
            ));
        }
        let anchor = LightClientSlotAnchor::from_verified_slot(
            st.slot,
            st.bank,
            bank_table,
            L::BANK,
            &bank_circuit,
        )?;

        self.held.parent = st.bank;
        self.held.parent_last = st.last;
        self.accounts.learn(st.slot, &seen);
        self.verified_slots.push(st.slot);

        Ok((st, ms, bytes, partial_stats, anchor))
    }
}
