// SPDX-License-Identifier: AGPL-3.0-or-later
//! The wallet's prover. `wallet.wasm` makes a job when the user has approved it; this module makes the proof, on the same device, with
//! the engine's own prover, and checks it as a receiver does before anybody gets it. A job is one of
//!
//! * a [`Job`]: a spend of a shielded note (`panzk_zkvm::solana_squared::shielded_spend`);
//! * a recursive Common128 spend (`SSQZKU11` or `SSQZKU12` followed by the corresponding spend job after its ninth byte);
//! * a flow order with its admission (SSQFLOW2), or a cleared order's owner payout (SSQSELF1);
//! * a standard credential presentation (SSQVCJ01 for a trade, SSQVCJ02 for a scoped action);
//! * a [`Presenting`]: what a credential shows at a venue, and nothing else of it (`solana_squared::credentials`);
//! * a [`GatedSpend`]: a spend with what a venue asks beside it, which is a credential and that the note is innocent;
//! * a [`ClaimJob`]: a set of a market of claims, and spends of its notes (`solana_squared::partition_split`);
//! * [`HeldNotes`]: that notes which are held are innocent, for one reader, without saying which notes.
//!
//! The module is apart from the wallet's because it is large: it is loaded when a job is approved, and dropped after it. It imports
//! four calls of a GPU, which take numbers and give numbers (`dreggference/web/webgpu-prover`), so it has no way to send what it is
//! given anywhere; and those calls get only what a proof's verifier has too (`device::WebGpu::PUBLIC`).

// The order builders and the inbox reader have no use for a signing key.
#[cfg(feature = "spends")]
#[path = "../../wallet-wasm/src/json.rs"]
pub mod json;
#[cfg(feature = "spends")]
#[path = "../../wallet-wasm/src/interchain.rs"]
pub mod interchain;

#[cfg(feature = "spends")]
use zeroize::Zeroize;

// What the engine's files take from their crate.
#[cfg(feature = "spends")]
#[path = "../../../../../panzk/crates/panzk-notes/src/solana_squared/shielded_note.rs"]
#[allow(dead_code)]
pub mod shielded_note;
#[cfg(feature = "spends")]
#[path = "../../../../../panzk/crates/panzk-notes/src/solana_squared/shielded_spend.rs"]
#[allow(dead_code)]
pub mod shielded_spend;
#[cfg(feature = "spends")]
#[path = "../../../../../panzk/crates/panzk-notes/src/solana_squared/shielded_consolidate.rs"]
#[allow(dead_code)]
pub mod shielded_consolidate;
#[cfg(feature = "spends")]
#[path = "../../../../../panzk/crates/panzk-sequencing/src/solana_squared/flow_keeper.rs"]
#[allow(dead_code)]
pub mod flow_keeper;
#[cfg(feature = "spends")]
#[path = "../../../../../panzk/crates/panzk-sequencing/src/solana_squared/flow_curve.rs"]
#[allow(dead_code)]
pub mod flow_curve;
#[cfg(feature = "spends")]
#[path = "../../../../../panzk/crates/panzk-sequencing/src/solana_squared/tape.rs"]
#[allow(dead_code)]
mod tape;
#[cfg(feature = "spends")]
#[path = "../../../../../panzk/crates/panzk-notes/src/solana_squared/flow_settle.rs"]
#[allow(dead_code)]
pub mod flow_settle;
#[cfg(feature = "spends")]
#[path = "../../../../../panzk/crates/panzk-notes/src/solana_squared/flow_admit.rs"]
#[allow(dead_code)]
pub mod flow_admit;
#[cfg(feature = "spends")]
#[path = "../../../../../panzk/crates/panzk-tibe/src/solana_squared/lattice_tibe.rs"]
#[allow(dead_code)]
pub mod lattice_tibe;
#[cfg(feature = "spends")]
#[path = "../../../../../panzk/crates/panzk-sequencing/src/solana_squared/slot_encrypt.rs"]
#[allow(dead_code, unused_imports)]
pub mod slot_encrypt;

/// What a market of claims comes to, as a function of the states of ledgers and chains.
#[cfg(feature = "spends")]
#[path = "../../../../../panzk/crates/panzk-contracts/src/solana_squared/market_rule.rs"]
#[allow(dead_code)]
pub mod market_rule;
/// Programs over the claims of several markets.
#[cfg(feature = "spends")]
#[path = "../../../../../panzk/crates/panzk-ledger/src/solana_squared/portfolio.rs"]
#[allow(dead_code)]
pub mod portfolio;
#[cfg(feature = "spends")]
#[path = "../../../../../panzk/crates/panzk-ledger/src/solana_squared/partition_key.rs"]
#[allow(dead_code)]
pub mod partition_key;
#[cfg(feature = "spends")]
#[path = "../../../../../panzk/crates/panzk-ledger/src/solana_squared/partition_split.rs"]
#[allow(dead_code)]
pub mod partition_split;
#[cfg(all(feature = "spends", target_arch = "wasm32"))]
mod split_bytes;

// A frozen replay is public and runs only on demand. It shares the node's
// row decoder and ledger without putting them in the signing module.
#[cfg(feature = "spends")]
#[path = "../../wallet-wasm/src/frozen_reader.rs"]
mod frozen_reader;
#[cfg(feature = "spends")]
use frozen_reader::{bump, net};

#[cfg(target_arch = "wasm32")]
#[path = "../../../webgpu-prover/wasm/src/device.rs"]
pub mod device;

#[cfg(feature = "spends")]
pub mod credentials;
#[cfg(feature = "credentials")]
#[path = "../../../../../panzk/crates/panzk-vm/src/standard_vc.rs"]
#[allow(dead_code)]
pub mod standard_vc;
#[cfg(feature = "credentials")]
mod vc_job;
#[cfg(feature = "credentials")]
mod descriptor;
#[cfg(feature = "spends")]
#[path = "../../../../../panzk/crates/panzk-vm/src/pool5_joinsplit_poi.rs"]
#[allow(dead_code)]
pub mod pool5_joinsplit_poi;
#[path = "../../../../../panzk/crates/panzk-vm/src/tab.rs"]
#[allow(dead_code)]
pub mod tab;
#[allow(dead_code)]
pub mod uniform_blind_vc;
#[path = "../../../../../panzk/crates/panzk-vm/src/wire.rs"]
#[allow(dead_code)]
pub mod wire;

pub type Digest = [u8; 50];
#[cfg(feature = "spends")]
type Key = Digest;
#[cfg(feature = "spends")]
type Asset = u64;
#[cfg(feature = "spends")]
const NATIVE: Asset = 0;

#[cfg(feature = "spends")]
mod step {
    pub type Root = [u64; 4];
}

mod bushel_host {
    pub use dsig_field::keccak::digest50_framed as digest50;
}

/// `panzk_zkvm::checked`, by which a node checks a proof once for as long as it runs. An instance of this module makes one answer and is gone, so it remembers nothing.
#[cfg(feature = "spends")]
mod checked {
    use dsig_binfield::{BinZkProfile, Destination};
    use dsig_slab::slab_circuit::{LoadedSlabCircuit, SlabCircuitProof, verify_slab_circuit};

    type Check = Box<dyn FnOnce() -> Result<(), String> + Send>;

    pub fn key(_: &str, _: &[&[u8]]) {}

    pub fn once(_: (), check: impl FnOnce() -> Result<(), String>, _later: impl FnOnce() -> Check) -> Result<(), String> {
        check()
    }

    pub fn slab(circuit: &LoadedSlabCircuit, public: &[u64], binding: &[u8], profile: BinZkProfile, proof: &SlabCircuitProof) -> Result<(), String> {
        verify_slab_circuit(circuit, public, binding, profile, Destination::Offchain, proof).map_err(|e| format!("{e:?}"))
    }
}

#[cfg(feature = "spends")]
use credentials::{
    Admission, Credential, CredentialPolicy, GatedSpend, HeldCheck, HeldNotes, Innocence, Presentation, Presenting, Sets, admission_for_spend,
    UNLINKABLE_TRADE_SCOPE, present, present_machine, trees,
};
#[cfg(feature = "spends")]
use credentials::{context, door, no_grants};
#[cfg(feature = "spends")]
use partition_key::ClaimJob;
#[cfg(feature = "spends")]
use shielded_note::{ConsolidateJob, Hash, Job, wide_circuit};
#[cfg(feature = "spends")]
use shielded_spend::{l1_spend_key, spend_circuit};
#[cfg(feature = "spends")]
use shielded_consolidate::consolidate_circuit_for;
#[cfg(feature = "spends")]
use uniform_blind_vc::UniformBlindVcCircuit;
#[cfg(feature = "spends")]
use uniform_blind_vc::{IssuerFreshnessPolicy, VerificationPolicy};

/// The seed of one of the engine's proofs. The randomness came with the job, from the browser: this module has no source of its own.
#[cfg(feature = "spends")]
fn fresh_zk_seed(domain: &[u8], entropy: Hash) -> Result<Hash, std::io::Error> {
    if entropy == [0; 32] {
        return Err(std::io::Error::other("a job without randomness"));
    }
    Ok(bushel_host::digest50(b"solana2-prover/seed/v1", &[domain, &entropy])[..32].try_into().expect("32 bytes"))
}

// The crates below link a source of randomness for provers this module does not call.
#[cfg(target_arch = "wasm32")]
getrandom_02::register_custom_getrandom!(no_randomness);
#[cfg(target_arch = "wasm32")]
fn no_randomness(_: &mut [u8]) -> Result<(), getrandom_02::Error> {
    Err(getrandom_02::Error::UNSUPPORTED)
}

/// Prove `job`: the bytes of a spend ([`shielded_spend::Spend`]) or of an [`Admission`]; for a [`GatedSpend`] the spend and the admission,
/// and for [`HeldNotes`] an [`Innocence`] of each, every one after its length in four bytes.
pub fn prove(job: &[u8]) -> Result<Vec<u8>, String> {
    #[cfg(feature = "spends")]
    let bad = |_| "Not a job this prover knows.";
    match job.first_chunk::<8>() {
        #[cfg(feature = "spends")]
        Some(b"SSQZKU11" | b"SSQZKU12") => prove_machine_spend(job),
        #[cfg(feature = "spends")]
        Some(interchain::TAG) => interchain::answer(&job[8..]),
        #[cfg(feature = "spends")]
        // A v1 job lacks the ladder and asset pair needed to prove admission.
        Some(flow_keeper::FLOW_SPEND_JOB) => Err("Approve the order again to include its admission proof.".into()),
        #[cfg(feature = "spends")]
        Some(flow_keeper::FLOW_ADMIT_SPEND_JOB) => prove_flow_admit(&job[8..]),
        #[cfg(feature = "spends")]
        Some(flow_keeper::FLOW_SELF_SETTLE_JOB) => prove_flow_self_settle(&job[8..]),
        #[cfg(feature = "spends")]
        Some(lattice_tibe::PROVER_SEAL_JOB_TAG) => lattice_tibe::TibeSealJob::from_payload(&job[8..])?.execute(),
        #[cfg(feature = "spends")]
        Some(L1_WINDOW_TICKET_JOB) => seal_l1_window_ticket_job(&job[8..]),
        #[cfg(feature = "spends")]
        Some(b"SSQZODA1") => frozen_reader::replay_job(job),
        #[cfg(feature = "credentials")]
        Some(vc_job::TAG) => vc_job::answer(&job[8..], true),
        #[cfg(feature = "credentials")]
        Some(vc_job::SCOPED) => vc_job::answer(&job[8..], false),
        #[cfg(feature = "spends")]
        Some(Presenting::TAG | Presenting::MACHINE_TAG) => prove_presentation(Presenting::from_bytes(job).map_err(bad)?),
        #[cfg(feature = "spends")]
        Some(GatedSpend::TAG) => prove_gated(GatedSpend::from_bytes(job).map_err(bad)?),
        #[cfg(feature = "spends")]
        Some(ClaimJob::TAG) => prove_claims(ClaimJob::from_bytes(job).ok_or("Not a job this prover knows.")?),
        #[cfg(feature = "spends")]
        Some(HeldNotes::TAG) => prove_held(HeldNotes::from_bytes(job).map_err(bad)?),
        #[cfg(feature = "spends")]
        Some(ConsolidateJob::TAG) => {
            let mut job = ConsolidateJob::from_bytes(job).ok_or("Not a consolidation to prove.")?;
            let proved = prove_consolidate(&job);
            wipe_consolidate(&mut job);
            proved
        }
        #[cfg(feature = "spends")]
        _ => {
            let mut job = Job::from_bytes(job).ok_or("Not a spend to prove.")?;
            let proved = prove_spend(&job);
            wipe(&mut job);
            proved
        }
        #[cfg(not(feature = "spends"))]
        _ => Err("Not a job this prover knows.".into()),
    }
}

#[cfg(feature = "spends")]
fn prove_flow_admit(bytes: &[u8]) -> Result<Vec<u8>, String> {
    use flow_admit::{AdmitStatement, prove_flow_admission};
    use flow_admit::verify_flow_admission;
    use flow_curve::{FlowEpochKey, encrypt_flow_limit_order};
    use flow_curve::verify_flow_order_ntt_relation;
    use flow_keeper::{FlowLadder, KeeperFillCap};
    let mut r = wire::WireReader::new(bytes).map_err(|e| e.to_string())?;
    let money: Hash = r.arr().map_err(|e| e.to_string())?;
    let goods: Hash = r.arr().map_err(|e| e.to_string())?;
    let ladder = FlowLadder {
        base: r.u64().map_err(|e| e.to_string())?,
        step: r.u64().map_err(|e| e.to_string())?,
        size: r.u64().map_err(|e| e.to_string())?,
    };
    let most = r.u64().map_err(|e| e.to_string())?;
    let until = r.u64().map_err(|e| e.to_string())?;
    let seed = zeroize::Zeroizing::new(r.arr().map_err(|e| e.to_string())?);
    if *seed == [0; 32] { return Err("Missing flow encryption randomness.".into()); }
    let error = |e| format!("Invalid flow order: {e:?}");
    let cap = KeeperFillCap::from_bytes(r.take(KeeperFillCap::WIRE_BYTES).map_err(|e| e.to_string())?).map_err(error)?;
    let key = FlowEpochKey::from_bytes(r.blob(1 << 20).map_err(|e| e.to_string())?).map_err(error)?;
    let inner = r.blob(wire::MAX_WIRE_BYTES).map_err(|e| e.to_string())?;
    r.end().map_err(|e| e.to_string())?;

    let st = AdmitStatement { venue: cap.venue_id, money, goods, ladder, most };
    let prove_admit = |job: &Job| -> Result<Vec<u8>, String> {
        let s = &job.spending;
        let escrow = s.made[0];
        if escrow != cap.escrow(&money, &goods) || cap.collateral_per_lot == 0 || s.out != 0 {
            return Err("The first output does not fund the approved escrow.".into());
        }
        let (ct, witness) = encrypt_flow_limit_order(&key, cap.venue_id, cap.spec, cap.collateral_per_lot, escrow, cap.to, &seed).map_err(error)?;
        verify_flow_order_ntt_relation(&key, &ct, &witness).map_err(error)?;
        let ct_bytes = ct.to_bytes();
        if shielded_note::flow_order_crowd_from_binding(&s.scope, &cap.venue_id, until, &ct_bytes, &s.binding).is_none() {
            return Err("The spend does not bind the approved ciphertext and expiry.".into());
        }
        if job.circuit != wide_circuit(&shielded_note::SPEND_KEY_SBF) && cap.fee_note(&escrow) != Some(s.made[2]) {
            return Err("The spend does not fund the approved clearing fee.".into());
        }
        let admit_seed = fresh_zk_seed(b"flow-admit", job.seed).map_err(|e| e.to_string())?;
        let admit = prove_flow_admission(&st, &cap, &key, &ct, &witness.r_o[..], job.profile, admit_seed)?;
        verify_flow_admission(&st, &ct.escrow_note_cm, &key, &ct, &admit, job.profile)?;
        Ok(admit.to_bytes())
    };
    if inner.starts_with(GatedSpend::TAG) {
        let mut gated = GatedSpend::from_bytes(inner).map_err(|e| e.to_string())?;
        let admit = match prove_admit(&gated.spend) {
            Ok(a) => a,
            Err(e) => {
                wipe(&mut gated.spend);
                forget(&mut gated.credential);
                return Err(e);
            }
        };
        let gated_bytes = prove_gated(gated)?;
        // `prove_gated` returns framed `[spend, admission]`; append `admit` as the 3rd framed item.
        let mut out = gated_bytes;
        out.extend_from_slice(&(admit.len() as u32).to_le_bytes());
        out.extend_from_slice(&admit);
        Ok(out)
    } else {
        let mut job = Job::from_bytes(inner).ok_or("Invalid flow spend job.")?;
        let res = (|| {
            let admit = prove_admit(&job)?;
            let spend = prove_spend(&job)?;
            Ok(framed(&[spend, admit]))
        })();
        wipe(&mut job);
        res
    }
}

/// Job tag for sealing a timed forced L1 kind-3 entry (`seal_window_log2 in 1..=8`) using
/// [`slot_encrypt::seal_l1_window_ticket`] without adding any lattice sealing bloat to `wallet.wasm`.
#[cfg(feature = "spends")]
pub const L1_WINDOW_TICKET_JOB: &[u8; 8] = b"SSQL1WT1";

/// Encode a canonical `SSQL1WT1` window-ticket sealing job for [`prove`].
#[cfg(feature = "spends")]
pub fn encode_l1_window_ticket_job(
    vault: &Hash,
    entry_header: &[u8; slot_encrypt::L1_ENTRY_HEADER_BYTES],
    window: u64,
    raw_seed: &[u8; slot_encrypt::GGM_TAPE_BYTES],
    keys: &slot_encrypt::L1WindowKeys,
    columns: &[slot_encrypt::SingleUseTicketColumn],
    plaintext: &[u8],
) -> Vec<u8> {
    let mut w = wire::WireWriter::new();
    w.raw(L1_WINDOW_TICKET_JOB);
    w.raw(vault);
    w.raw(entry_header);
    w.u64(window);
    w.raw(raw_seed);
    w.raw(&keys.seed);
    w.u64(keys.epoch);
    w.u32(keys.threshold);
    w.raw(&[keys.tickets_log2, keys.slabs_log2]);
    w.u32(keys.first_slab);
    w.u32(keys.roots.len() as u32);
    for root in &keys.roots {
        w.raw(root);
    }
    w.u32(columns.len() as u32);
    for c in columns {
        w.u32(c.member as u32);
        w.u32(c.slab_id);
        w.u32(c.ticket_j);
        w.blob(&c.u_bytes);
        w.u32(c.path.len() as u32);
        for h in &c.path {
            w.raw(h);
        }
    }
    w.blob(plaintext);
    w.finish()
}

#[cfg(feature = "spends")]
fn seal_l1_window_ticket_job(bytes: &[u8]) -> Result<Vec<u8>, String> {
    use slot_encrypt::{L1_ENTRY_HEADER_BYTES, L1WindowEpoch, L1WindowKeys, SingleUseTicketColumn, seal_l1_window_ticket};
    let mut r = wire::WireReader::new(bytes).map_err(|e| e.to_string())?;
    let vault: Hash = r.arr().map_err(|e| e.to_string())?;
    let entry_header: [u8; L1_ENTRY_HEADER_BYTES] = r.arr().map_err(|e| e.to_string())?;
    let window = r.u64().map_err(|e| e.to_string())?;
    let mut raw_seed = zeroize::Zeroizing::new(r.arr::<32>().map_err(|e| e.to_string())?);
    if *raw_seed == [0; 32] {
        return Err("Missing window ticket sealing randomness.".into());
    }
    let seed: Hash = r.arr().map_err(|e| e.to_string())?;
    let epoch = r.u64().map_err(|e| e.to_string())?;
    let threshold = r.u32().map_err(|e| e.to_string())?;
    let [tickets_log2, slabs_log2] = r.arr::<2>().map_err(|e| e.to_string())?;
    let first_slab = r.u32().map_err(|e| e.to_string())?;
    let n_roots = r.u32().map_err(|e| e.to_string())? as usize;
    if !(4..=2048).contains(&n_roots) {
        return Err("Invalid window key root count.".into());
    }
    let mut roots = Vec::with_capacity(n_roots);
    for _ in 0..n_roots {
        roots.push(r.arr::<32>().map_err(|e| e.to_string())?);
    }
    let n_cols = r.u32().map_err(|e| e.to_string())? as usize;
    if n_cols > n_roots {
        return Err("Too many window ticket columns.".into());
    }
    let mut columns = Vec::with_capacity(n_cols);
    for _ in 0..n_cols {
        let member = r.u32().map_err(|e| e.to_string())? as usize;
        let slab_id = r.u32().map_err(|e| e.to_string())?;
        let ticket_j = r.u32().map_err(|e| e.to_string())?;
        let u_bytes = r.blob(65_536).map_err(|e| e.to_string())?.to_vec();
        let n_path = r.u32().map_err(|e| e.to_string())? as usize;
        if n_path > 32 {
            return Err("Invalid window column Merkle path length.".into());
        }
        let mut path = Vec::with_capacity(n_path);
        for _ in 0..n_path {
            path.push(r.arr::<32>().map_err(|e| e.to_string())?);
        }
        columns.push(SingleUseTicketColumn { member, slab_id, ticket_j, u_bytes, path });
    }
    let plaintext = r.blob(dsig_solana_wire::bridge_vault::MAX_INBOX_V3_PAYLOAD).map_err(|e| e.to_string())?;
    r.end().map_err(|e| e.to_string())?;

    let keys = L1WindowKeys { seed, epoch, threshold, tickets_log2, slabs_log2, first_slab, roots };
    let w_epoch = L1WindowEpoch::new(keys).map_err(|e| format!("Invalid window epoch keys: {e:?}"))?;
    let ticket = w_epoch.ticket(window, &columns).map_err(|e| format!("Invalid window ticket columns: {e:?}"))?;
    let (payload, mut tape) = seal_l1_window_ticket(&ticket, &vault, &entry_header, plaintext, &raw_seed)
        .map_err(|e| format!("seal_l1_window_ticket failed: {e:?}"))?;
    tape.zeroize();
    raw_seed.zeroize();
    if payload.len() > dsig_solana_wire::bridge_vault::MAX_INBOX_V3_PAYLOAD {
        return Err("Sealed window ticket exceeds max L1 inbox payload.".into());
    }
    Ok(payload)
}

#[cfg(feature = "spends")]
fn prove_flow_self_settle(bytes: &[u8]) -> Result<Vec<u8>, String> {
    use flow_keeper::{FlowClear, KeeperFillCap};
    use flow_settle::SelfTerms;
    let mut r = wire::WireReader::new(bytes).map_err(|e| e.to_string())?;
    let [prof_idx] = r.arr::<1>().map_err(|e| e.to_string())?;
    let on_l1 = prof_idx & 0x80 != 0;
    let profile = *shielded_note::PROFILES.get((prof_idx & 0x7f) as usize).ok_or("Unknown proof profile.")?;
    let seed = zeroize::Zeroizing::new(r.arr::<32>().map_err(|e| e.to_string())?);
    if *seed == [0; 32] { return Err("Missing self-settlement randomness.".into()); }
    let scope: Hash = r.arr().map_err(|e| e.to_string())?;
    let money: Hash = r.arr().map_err(|e| e.to_string())?;
    let goods: Hash = r.arr().map_err(|e| e.to_string())?;
    let clear_bytes: [u8; 33] = r.arr().map_err(|e| e.to_string())?;
    let clear = FlowClear::from_bytes(&clear_bytes).ok_or("Invalid clearing parameters.")?;
    let cap = KeeperFillCap::from_bytes(r.take(KeeperFillCap::WIRE_BYTES).map_err(|e| e.to_string())?)
        .map_err(|e| format!("Invalid self-settlement capability: {e:?}"))?;
    r.end().map_err(|e| e.to_string())?;

    let terms = SelfTerms { venue: cap.venue_id, money, goods, clear };
    let binding = shielded_note::flow_self_settle_binding(&scope);
    let (settled, amounts, proof) = terms.prove_for(&cap, &binding, profile, *seed, on_l1)?;
    terms.check_for(&settled, &binding, profile, &proof, on_l1)?;
    Ok(framed(&[
        settled[0].to_vec(),
        settled[1].to_vec(),
        settled[2].to_vec(),
        amounts[0].to_vec(),
        amounts[1].to_vec(),
        proof.to_bytes(),
    ]))
}

#[cfg(feature = "spends")]
fn wipe(job: &mut Job) {
    job.seed.zeroize();
    job.spending.owned.key.zeroize();
    if let Some(sec) = &mut job.spending.second {
        sec.owned.key.zeroize();
    }
}

#[cfg(feature = "spends")]
fn wipe_consolidate(job: &mut ConsolidateJob) {
    job.seed.zeroize();
    job.consolidating.sk_spend.zeroize();
}

#[cfg(feature = "spends")]
fn prove_consolidate(job: &ConsolidateJob) -> Result<Vec<u8>, String> {
    use dreggference_wire::pool5::ConsolidateWidth;
    // Pre-upgrade SSQCONS1 jobs explicitly name the eight-slot key, even for
    // a smaller batch. Check the requested pin against the actual key below.
    let width = if job.circuit == shielded_note::CONSOLIDATE_CIRCUIT {
        ConsolidateWidth::Eight
    } else {
        ConsolidateWidth::for_inputs(job.consolidating.inputs.len())
            .ok_or("The consolidation has an invalid input count.")?
    };
    if *consolidate_circuit_for(width).digest50() != job.circuit {
        return Err("The account's notes are consolidated by another circuit than this prover's.".into());
    }
    let c = &job.consolidating;
    let proved = c.prove_for_width(job.profile, job.seed, width).and_then(|p| {
        p.check(&c.scope, &c.binding, job.profile)?;
        Ok(p.to_bytes())
    });
    proved.map_err(|e| format!("The consolidation was not proved: {e}"))
}

#[cfg(feature = "spends")]
fn forget(c: &mut Credential) {
    c.blind.zeroize();
    c.attrs.zeroize();
}

/// Wire format: `SSQZKU11 || SSQSPND1[9..]` or `SSQZKU12 || SSQSPND2[9..]`.
/// The first byte after the 8-byte tag is seed[0]. There is no profile byte.
/// Reuse the bounded spend parser with an internal placeholder profile.
#[cfg(feature = "spends")]
fn prove_machine_spend(raw: &[u8]) -> Result<Vec<u8>, String> {
    if raw.len() > 4096 { return Err("Oversized spend job.".into()); }
    let prefix = if raw[7] == b'1' { b"SSQSPND1\0" } else { b"SSQSPND2\0" };
    let bytes = zeroize::Zeroizing::new([prefix.as_slice(), &raw[8..]].concat());
    let mut job = Job::from_bytes(&bytes).ok_or("Not a recursive spend job.")?;
    let result = (|| {
        if *spend_circuit().digest50() != job.circuit || job.seed == [0; 32] {
            return Err("Wrong spend circuit or missing randomness.".into());
        }
        let s = &job.spending;
        let p = s.prove_machine(job.seed)?;
        p.check_machine(&s.scope, (&s.owned.note.asset_id, s.out), &s.binding)?;
        Ok(p.to_bytes())
    })();
    wipe(&mut job);
    result
}

#[cfg(feature = "spends")]
fn prove_spend(job: &Job) -> Result<Vec<u8>, String> {
    // The circuit's digest says which form the account's key asks for: one that each receiver checks, or one that a program on Solana does.
    let l1 = job.circuit == wide_circuit(&l1_spend_key().1);
    if !l1 && *spend_circuit().digest50() != job.circuit {
        return Err("The account's notes are spent by another circuit than this prover's.".into());
    }
    let s = &job.spending;
    let proved = s.prove_for(job.profile, job.seed, l1).and_then(|p| {
        p.check_of(&s.scope, (&s.owned.note.asset_id, s.out), &s.binding, job.profile, l1)?;
        Ok(p.to_bytes())
    });
    proved.map_err(|e| format!("The spend was not proved: {e}"))
}

/// The bytes of `a`, checking the proof before returning.
#[cfg(feature = "spends")]
fn checked(a: &Admission, policy: &CredentialPolicy, scope: &Hash, subject: &Hash) -> Result<Vec<u8>, String> {
    {
        let presentation = a.presentation.uniform_blind().ok_or("This prover makes presentations of the venue's own issuer's credentials alone.")?;
        let att = &presentation.issuer_attestation;
        let asked = VerificationPolicy {
            expected_issuer_vk: &policy.issuer,
            freshness: IssuerFreshnessPolicy::ExactCredRoot { expected_cred_root: att.cred_root, min_issuer_epoch: att.issuer_epoch },
            expected_cap_root_digest: &door(&policy.venue).cap.cap_id(),
            expected_reg_root: &no_grants(),
            current_slot: 0,
            context: &context(policy, scope, subject),
            expected_profile: policy.profile,
        };
        let circuit = UniformBlindVcCircuit::load().map_err(|e| format!("{e:?}"))?;
        circuit.verify_at_context(presentation, &asked).map_err(|e| format!("The credential's proof does not hold: {e:?}"))?;
    }
    a.to_bytes()
}

#[cfg(feature = "spends")]
fn prove_presentation(mut p: Presenting) -> Result<Vec<u8>, String> {
    let answer = if let Some(binding) = p.bound_binding {
        let made = present_machine(&p.policy, &p.credential, &p.scope, &p.subject, &binding, None, p.entropy);
        made.and_then(|presentation| {
            let att = &presentation.issuer_attestation;
            let asked = VerificationPolicy {
                expected_issuer_vk: &p.policy.issuer,
                freshness: IssuerFreshnessPolicy::ExactCredRoot { expected_cred_root: att.cred_root, min_issuer_epoch: att.issuer_epoch },
                expected_cap_root_digest: &door(&p.policy.venue).cap.cap_id(),
                expected_reg_root: &no_grants(),
                current_slot: 0,
                context: &context(&p.policy, &p.scope, &p.subject),
                expected_profile: dsig_binfield::BinZkProfile::Common128,
            };
            let circuit = UniformBlindVcCircuit::load().map_err(|e| format!("{e:?}"))?;
            circuit.verify_machine_at_context(&presentation, &asked, &binding)
                .map_err(|e| format!("The credential's proof does not hold: {e:?}"))?;
            Admission { presentation: Presentation::UniformBlindMachine(presentation), innocence: None }.to_bytes()
        })
    } else {
        let made = present(&p.policy, &p.credential, &p.scope, &p.subject, None, p.entropy);
        made.and_then(|presentation| checked(&Admission { presentation: Presentation::UniformBlind(presentation), innocence: None }, &p.policy, &p.scope, &p.subject))
    };
    p.entropy.zeroize();
    forget(&mut p.credential);
    answer
}

/// Items, each after its length.
#[cfg(feature = "spends")]
fn framed(items: &[Vec<u8>]) -> Vec<u8> {
    let mut out = Vec::with_capacity(items.iter().map(|b| 4 + b.len()).sum());
    for b in items {
        out.extend_from_slice(&(b.len() as u32).to_le_bytes());
        out.extend_from_slice(b);
    }
    out
}

#[cfg(feature = "spends")]
fn prove_gated(mut g: GatedSpend) -> Result<Vec<u8>, String> {
    let answer = (|| {
        let (policy, s, seed) = (&g.policy, &g.spend.spending, g.spend.seed);
        let sets = g.sets.as_ref().map(trees).transpose()?;
        let era = g.credential.attestation.issuer_epoch;
        let a = admission_for_spend(policy, &g.credential, era, s, seed, sets.as_ref().map(|(c, b)| (c, b)), seed)?;
        let admission = checked(&a, policy, &UNLINKABLE_TRADE_SCOPE, &s.nullifier())?;
        if let (Some(i), Some((clean, bad))) = (&a.innocence, &sets) {
            let roots = Sets { clean_root: clean.root(), bad_gap_root: bad.root() };
            i.check_held(clean.depth(), &roots, &s.scope, &s.root, &a.presentation.outputs().1, policy.profile).map_err(|e| e.to_string())?;
        }
        Ok(framed(&[prove_spend(&g.spend)?, admission]))
    })();
    wipe(&mut g.spend);
    forget(&mut g.credential);
    answer
}

/// The split's proof, if there is a split, and then each spend.
#[cfg(feature = "spends")]
fn prove_claims(mut j: ClaimJob) -> Result<Vec<u8>, String> {
    let split = |s: &partition_key::Splitting| {
        let cms: Vec<Hash> = s.notes.iter().map(|n| n.commitment()).collect();
        let proof = s.prove(j.profile, j.seed)?;
        partition_split::check(&s.scope, &s.of, &cms, &proof, j.profile)?;
        Ok::<Vec<u8>, String>(proof.to_bytes())
    };
    let answer = (|| {
        let first = j.split.as_ref().map(split).transpose()?;
        let spends = j.spends.iter().map(prove_spend).collect::<Result<Vec<_>, _>>()?;
        Ok(framed(&first.into_iter().chain(spends).collect::<Vec<_>>()))
    })();
    j.seed.zeroize();
    j.spends.iter_mut().for_each(wipe);
    answer
}

#[cfg(feature = "spends")]
fn prove_held(mut h: HeldNotes) -> Result<Vec<u8>, String> {
    let answer = (|| {
        let prove_one = |n: &Job, clean: &pool5_joinsplit_poi::CleanAssociationTree, bad: &pool5_joinsplit_poi::BadDepositGapTree| {
            let s = &n.spending;
            let roots = Sets { clean_root: clean.root(), bad_gap_root: bad.root() };
            let i = Innocence::prove(s, n.seed, clean, bad, &h.memo, n.profile, n.seed)?;
            let name = i.check_held(clean.depth(), &roots, &s.scope, &s.root, &h.memo, n.profile).map_err(|e| e.to_string())?;
            if name != s.nullifier() { return Err("The proof is of another note.".to_string()); }
            Ok::<Vec<u8>, String>(i.to_bytes())
        };
        let mut out = Vec::with_capacity(h.notes.len() + h.opened.len());
        if !h.notes.is_empty() || h.opened.is_empty() {
            let (clean, bad) = trees(&h.sets)?;
            for n in &h.notes {
                out.push(prove_one(n, &clean, &bad)?);
            }
        }
        for n in &h.opened {
            let single = credentials::SetLists {
                depth: 2,
                clean: vec![(u64::from(n.spending.at), n.spending.owned.note.commitment())],
                bad: vec![],
            };
            let (clean, bad) = trees(&single)?;
            out.push(prove_one(n, &clean, &bad)?);
        }
        Ok(framed(&out))
    })();
    h.notes.iter_mut().chain(&mut h.opened).for_each(wipe);
    answer
}

/// Whether the innocence of a held note is what its reader asked for ([`HeldCheck`]).
#[cfg(feature = "spends")]
pub fn check(asked: &[u8]) -> Result<(), String> {
    let c = HeldCheck::from_bytes(asked).map_err(|_| "Not something this module checks.")?;
    let i = Innocence::from_bytes(&c.innocence).ok_or("Not a proof that a note is innocent.")?;
    let name = i.check_held(c.depth, &c.sets, &c.scope, &c.anchor, &c.memo, c.profile).map_err(|e| e.to_string())?;
    if name == c.name { Ok(()) } else { Err("The proof is of a note with another name.".into()) }
}

#[cfg(not(feature = "spends"))]
pub fn check(_asked: &[u8]) -> Result<(), String> {
    Err("This prover module does not check held-note proofs.".into())
}

/// Warm static circuit descriptors, Solana verification keys, and worker threads before user interaction.
pub fn prewarm() {
    dsig_binfield::gf256_rank::prewarm();
    #[cfg(feature = "spends")]
    {
        let c = spend_circuit();
        let _ = l1_spend_key();
        let _ = dreggference_wire::pool5_banked::bank_map(
            dreggference_wire::pool5_banked::BankedCircuit::Spend,
            dreggference_wire::pool5::POOL5_QUAD_DEPTH,
        );
        let _ = UniformBlindVcCircuit::load();
        let _ = c.digest50();
    }
    #[cfg(feature = "credentials")]
    {
        let _ = standard_vc::StandardVcCircuit::prewarm(standard_vc::Format::Mdl, true);
        let _ = standard_vc::StandardVcCircuit::prewarm(standard_vc::Format::SdJwt, true);
        dsig_sidecar::p256::P256Linked::prewarm(dsig_sidecar::CircleP256Profile::Everyday80);
    }
    let workers = dsig_field::par::threads().max(1);
    dsig_field::par::for_each_worker(workers, |_| {});
}

#[cfg(target_arch = "wasm32")]
mod zeroize_alloc {
    use core::mem::MaybeUninit;
    use std::alloc::{GlobalAlloc, Layout, System};

    /// Zeroizing global allocator for warm `prover.wasm` instances: every freed or reallocated heap
    /// buffer (witness tables, Merkle paths, FFT scratch, traces) is wiped via `zeroize` over
    /// `[MaybeUninit<u8>]` (sound for uninitialized capacity and struct padding) before returning to
    /// `System`, while static `OnceLock` circuit/key caches stay warm in memory.
    ///
    /// Note: uses the default `GlobalAlloc::realloc`, which allocates, copies, and calls `self.dealloc`
    /// so moved/shrunk blocks are always wiped too.
    struct ZeroizingSystem;

    // SAFETY: delegates allocation to `System` while wiping freed memory via `MaybeUninit<u8>`.
    unsafe impl GlobalAlloc for ZeroizingSystem {
        unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
            unsafe { System.alloc(layout) }
        }

        unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
            unsafe { System.alloc_zeroed(layout) }
        }

        unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
            if !ptr.is_null() && layout.size() > 0 {
                // SAFETY: caller exclusively owns `ptr..ptr+layout.size()`; `MaybeUninit<u8>`
                // permits uninitialized spare capacity and padding bytes.
                let slice = unsafe { core::slice::from_raw_parts_mut(ptr.cast::<MaybeUninit<u8>>(), layout.size()) };
                zeroize::Zeroize::zeroize(slice);
            }
            unsafe { System.dealloc(ptr, layout) };
        }
    }

    #[global_allocator]
    static ALLOC: ZeroizingSystem = ZeroizingSystem;
}

#[cfg(target_arch = "wasm32")]
mod exports {
    /// Room for the `n` bytes of a job.
    #[unsafe(no_mangle)]
    extern "C" fn ssq_alloc(n: usize) -> *mut u8 {
        Box::into_raw(vec![0u8; n].into_boxed_slice()).cast()
    }

    /// Zeroize and release an `n`-byte slice allocated by this module ([`ssq_prove`] / [`ssq_check`]).
    #[unsafe(no_mangle)]
    extern "C" fn ssq_free(p: *mut u8, n: usize) {
        if p.is_null() {
            return;
        }
        // SAFETY: `p` and `n` come from `Box::into_raw` on a `Box<[u8]>` returned by this module.
        let mut buf = unsafe { Box::from_raw(std::ptr::slice_from_raw_parts_mut(p, n)) };
        zeroize::Zeroize::zeroize(&mut buf);
    }

    /// Warm static circuits, keys, and worker threads ahead of user interaction.
    #[unsafe(no_mangle)]
    extern "C" fn ssq_prewarm() {
        super::prewarm();
    }

    fn answered(p: *mut u8, n: usize, of: impl FnOnce(&[u8]) -> Result<Vec<u8>, String>) -> u64 {
        // SAFETY: `p` is of `ssq_alloc(n)` and is given once; the caller is this module's loader.
        let mut job = unsafe { Box::from_raw(std::ptr::slice_from_raw_parts_mut(p, n)) };
        let answer = of(&job);
        zeroize::Zeroize::zeroize(&mut job);
        let b = match answer {
            Ok(b) => [&[0][..], &b].concat(),
            Err(e) => [&[1][..], e.as_bytes()].concat(),
        }
        .into_boxed_slice();
        let n = b.len() as u64;
        (Box::into_raw(b).cast::<u8>() as u64) << 32 | n
    }

    /// Prove the job at `p`, which is wiped: `address << 32 | length` of an answer, which is a byte, zero for a proof, and then what
    /// was proved ([`super::prove`]) or why nothing was.
    #[unsafe(no_mangle)]
    extern "C" fn ssq_prove(p: *mut u8, n: usize) -> u64 {
        let out = answered(p, n, |b| super::device::public_on_gpu(|| super::prove(b)));
        super::device::set_gpu_active(false);
        out
    }

    /// [`super::check`], answered as [`ssq_prove`] is: a byte, zero when the proof holds, and then nothing or why it does not.
    #[unsafe(no_mangle)]
    extern "C" fn ssq_check(p: *mut u8, n: usize) -> u64 {
        answered(p, n, |b| super::check(b).map(|()| Vec::new()))
    }
}
