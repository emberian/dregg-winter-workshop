// SPDX-License-Identifier: AGPL-3.0-or-later
//! The wallet's prover. `wallet.wasm` makes a job when the user has approved it; this module makes the proof, on the same device, with
//! the engine's own prover, and checks it as a receiver does before anybody gets it. A job is one of
//!
//! * a [`Job`]: a spend of a shielded note (`panzk_zkvm::solana_squared::shielded_spend`);
//! * a [`Presenting`]: what a credential shows at a venue, and nothing else of it (`solana_squared::credentials`);
//! * a [`GatedSpend`]: a spend with what a venue asks beside it, which is a credential and that the note is innocent;
//! * a [`ClaimJob`]: a set of a market of claims, and spends of its notes (`solana_squared::partition_split`);
//! * [`HeldNotes`]: that notes which are held are innocent, for one reader, without saying which notes.
//!
//! The module is apart from the wallet's because it is large: it is loaded when a job is approved, and dropped after it. It imports
//! four calls of a GPU, which take numbers and give numbers (`dreggference/web/webgpu-prover`), so it has no way to send what it is
//! given anywhere; and those calls get only what a proof's verifier has too (`device::WebGpu::PUBLIC`).

use zeroize::Zeroize;

// What the engine's files take from their crate.
#[path = "../../../../../panzk/crates/panzk-zkvm/src/solana_squared/shielded_note.rs"]
#[allow(dead_code)]
pub mod shielded_note;
#[path = "../../../../../panzk/crates/panzk-zkvm/src/solana_squared/shielded_spend.rs"]
#[allow(dead_code)]
pub mod shielded_spend;
#[path = "../../../../../panzk/crates/panzk-zkvm/src/solana_squared/shielded_consolidate.rs"]
#[allow(dead_code)]
pub mod shielded_consolidate;

/// What a market of claims comes to, as a function of the states of ledgers and chains.
#[path = "../../../../../panzk/crates/panzk-zkvm/src/solana_squared/market_rule.rs"]
#[allow(dead_code)]
pub mod market_rule;
/// Programs over the claims of several markets.
#[path = "../../../../../panzk/crates/panzk-zkvm/src/solana_squared/portfolio.rs"]
#[allow(dead_code)]
pub mod portfolio;
#[path = "../../../../../panzk/crates/panzk-zkvm/src/solana_squared/partition_key.rs"]
#[allow(dead_code)]
pub mod partition_key;
#[path = "../../../../../panzk/crates/panzk-zkvm/src/solana_squared/partition_split.rs"]
#[allow(dead_code)]
pub mod partition_split;

#[cfg(target_arch = "wasm32")]
#[path = "../../../webgpu-prover/wasm/src/device.rs"]
pub mod device;

pub mod credentials;
#[path = "../../../../../panzk/crates/panzk-zkvm/src/pool5_joinsplit_poi.rs"]
#[allow(dead_code)]
pub mod pool5_joinsplit_poi;
#[path = "../../../../../panzk/crates/panzk-zkvm/src/tab.rs"]
#[allow(dead_code)]
pub mod tab;
#[allow(dead_code)]
pub mod uniform_blind_vc;
#[path = "../../../../../panzk/crates/panzk-zkvm/src/wire.rs"]
#[allow(dead_code)]
mod wire;

pub type Digest = [u8; 50];
type Key = Digest;
type Asset = u64;
const NATIVE: Asset = 0;

mod step {
    pub type Root = [u64; 4];
}

mod bushel_host {
    pub use dsig_field::keccak::digest50_framed as digest50;
}

/// `panzk_zkvm::checked`, by which a node checks a proof once for as long as it runs. An instance of this module makes one answer and is gone, so it remembers nothing.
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

use credentials::{
    Admission, Credential, CredentialPolicy, GatedSpend, HeldCheck, HeldNotes, Innocence, Presentation, Presenting, Sets, admission_for_spend, context, door, door_scope,
    no_grants, present, trees,
};
use partition_key::ClaimJob;
use shielded_note::{ConsolidateJob, Hash, Job, wide_circuit};
use shielded_spend::{l1_spend_key, spend_circuit};
use shielded_consolidate::consolidate_circuit;
use uniform_blind_vc::{IssuerFreshnessPolicy, UniformBlindVcCircuit, VerificationPolicy};

/// The seed of one of the engine's proofs. The randomness came with the job, from the browser: this module has no source of its own.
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
    let bad = |_| "Not a job this prover knows.";
    match job.first_chunk::<8>() {
        Some(Presenting::TAG) => prove_presentation(Presenting::from_bytes(job).map_err(bad)?),
        Some(GatedSpend::TAG) => prove_gated(GatedSpend::from_bytes(job).map_err(bad)?),
        Some(ClaimJob::TAG) => prove_claims(ClaimJob::from_bytes(job).ok_or("Not a job this prover knows.")?),
        Some(HeldNotes::TAG) => prove_held(HeldNotes::from_bytes(job).map_err(bad)?),
        Some(ConsolidateJob::TAG) => {
            let mut job = ConsolidateJob::from_bytes(job).ok_or("Not a consolidation to prove.")?;
            let proved = prove_consolidate(&job);
            wipe_consolidate(&mut job);
            proved
        }
        _ => {
            let mut job = Job::from_bytes(job).ok_or("Not a spend to prove.")?;
            let proved = prove_spend(&job);
            wipe(&mut job);
            proved
        }
    }
}

fn wipe(job: &mut Job) {
    job.seed.zeroize();
    job.spending.owned.key.zeroize();
    if let Some(sec) = &mut job.spending.second {
        sec.owned.key.zeroize();
    }
}

fn wipe_consolidate(job: &mut ConsolidateJob) {
    job.seed.zeroize();
    job.consolidating.sk_spend.zeroize();
}

fn prove_consolidate(job: &ConsolidateJob) -> Result<Vec<u8>, String> {
    if *consolidate_circuit().digest50() != job.circuit {
        return Err("The account's notes are consolidated by another circuit than this prover's.".into());
    }
    let c = &job.consolidating;
    let proved = c.prove(job.profile, job.seed).and_then(|p| {
        p.check(&c.scope, &c.binding, job.profile)?;
        Ok(p.to_bytes())
    });
    proved.map_err(|e| format!("The consolidation was not proved: {e}"))
}

fn forget(c: &mut Credential) {
    c.blind.zeroize();
    c.attrs.zeroize();
}

fn prove_spend(job: &Job) -> Result<Vec<u8>, String> {
    // The circuit's digest says which form the account's key asks for: one that each receiver checks, or one that a program on Solana does.
    let l1 = job.circuit == wide_circuit(&l1_spend_key().1);
    if !l1 && *spend_circuit().digest50() != job.circuit {
        return Err("The account's notes are spent by another circuit than this prover's.".into());
    }
    let s = &job.spending;
    let proved = s.prove_for(job.profile, job.seed, l1).and_then(|p| p.check_of(&s.scope, (&s.owned.note.asset_id, s.out), &s.binding, job.profile, l1).map(|()| p.to_bytes()));
    proved.map_err(|e| format!("The spend was not proved: {e}"))
}

/// The bytes of `a`, once the credential's proof and signatures hold at the venue for `scope` and `subject`.
fn checked(a: &Admission, policy: &CredentialPolicy, scope: &Hash, subject: &Hash) -> Result<Vec<u8>, String> {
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
    a.to_bytes()
}

fn prove_presentation(mut p: Presenting) -> Result<Vec<u8>, String> {
    let made = present(&p.policy, &p.credential, &p.scope, &p.subject, None, p.entropy);
    let answer = made.and_then(|presentation| checked(&Admission { presentation: Presentation::UniformBlind(presentation), innocence: None }, &p.policy, &p.scope, &p.subject));
    p.entropy.zeroize();
    forget(&mut p.credential);
    answer
}

/// Items, each after its length.
fn framed(items: &[Vec<u8>]) -> Vec<u8> {
    items.iter().flat_map(|b| [&(b.len() as u32).to_le_bytes()[..], b].concat()).collect()
}

fn prove_gated(mut g: GatedSpend) -> Result<Vec<u8>, String> {
    let answer = (|| {
        let (policy, s, seed) = (&g.policy, &g.spend.spending, g.spend.seed);
        let sets = g.sets.as_ref().map(trees).transpose()?;
        let era = g.credential.attestation.issuer_epoch;
        let a = admission_for_spend(policy, &g.credential, era, s, seed, sets.as_ref().map(|(c, b)| (c, b)), seed)?;
        let admission = checked(&a, policy, &door_scope(policy, era), &s.nullifier())?;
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
fn prove_claims(mut j: ClaimJob) -> Result<Vec<u8>, String> {
    let split = |s: &partition_key::Splitting| {
        let cms: Vec<Hash> = s.notes.iter().map(|n| n.commitment()).collect();
        let proof = s.prove(j.profile, j.seed)?;
        partition_split::check(&s.scope, &s.of, &cms, &proof, j.profile).map(|()| proof.to_bytes())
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

fn prove_held(mut h: HeldNotes) -> Result<Vec<u8>, String> {
    let answer = (|| {
        let (clean, bad) = trees(&h.sets)?;
        let roots = Sets { clean_root: clean.root(), bad_gap_root: bad.root() };
        let one = |n: &Job| {
            let s = &n.spending;
            let i = Innocence::prove(s, n.seed, &clean, &bad, &h.memo, n.profile, n.seed)?;
            let name = i.check_held(clean.depth(), &roots, &s.scope, &s.root, &h.memo, n.profile).map_err(|e| e.to_string())?;
            if name != s.nullifier() { Err("The proof is of another note.".to_string()) } else { Ok(i.to_bytes()) }
        };
        Ok(framed(&h.notes.iter().map(one).collect::<Result<Vec<_>, _>>()?))
    })();
    h.notes.iter_mut().for_each(wipe);
    answer
}

/// Whether the innocence of a held note is what its reader asked for ([`HeldCheck`]).
pub fn check(asked: &[u8]) -> Result<(), String> {
    let c = HeldCheck::from_bytes(asked).map_err(|_| "Not something this module checks.")?;
    let i = Innocence::from_bytes(&c.innocence).ok_or("Not a proof that a note is innocent.")?;
    let name = i.check_held(c.depth, &c.sets, &c.scope, &c.anchor, &c.memo, c.profile).map_err(|e| e.to_string())?;
    if name == c.name { Ok(()) } else { Err("The proof is of a note with another name.".into()) }
}

/// Warm static circuit descriptors, Solana verification keys, and worker threads before user interaction.
pub fn prewarm() {
    let c = spend_circuit();
    let _ = l1_spend_key();
    let _ = dreggference_wire::pool5_banked::bank_map(
        dreggference_wire::pool5_banked::BankedCircuit::Spend,
        dreggference_wire::pool5::POOL5_QUAD_DEPTH,
    );
    let _ = UniformBlindVcCircuit::load();
    let workers = dsig_field::par::threads().max(1);
    dsig_field::par::for_each_worker(workers, |_| {});
    let _ = c.digest50();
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
