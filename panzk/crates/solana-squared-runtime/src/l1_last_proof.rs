// SPDX-License-Identifier: AGPL-3.0-or-later
//! A batch settled by a last proof: the statement and the proof are written to L1, the program of the last proof checks them in several calls, and the vault's program
//! makes a check of what it says (`dsig_solana_wire::semvm::last_proof`), from which the batch settles as from any other.
//!
//! The work is in three accounts at addresses that the payer and the vault determine: the statement and proof, the state of the other program, and the check.
//! The transaction that makes the check closes the first two, so a settlement that stopped has either those or the check.
//!
//! Every node can prove for the verifier beside the custody vault. The Rust vault's own instruction for taking a last proof
//! requires its separate `last-proof` feature. The key pinned by the vault names the circuit that the verifier checks.

use panzk_zkvm::sem_vm::SemTileCounts;
use panzk_zkvm::solana_squared::step::{
    closed::{custody::{Custody, custody_book}, custody_room},
    last_wire::{LastOpening, LastWireProof},
};
use dsig_lastproof::circuit::Circuit;
use dsig_lastproof::prover::Plan;
use dsig_lastproof::wired;
use dsig_solana_wire::semvm::last_proof::{self, CHECKED, P_ID, P_MARKS, P_STATEMENT, PROOF_CLOSE, PROOF_OPEN, PROOF_WHOLE, PROOF_WRITE, S_DIGEST, S_NAME, S_OPENER, S_PROOF, TAKE};
use sha2::{Digest as _, Sha256};
use solana_system_interface::instruction::{allocate_with_seed, assign_with_seed, transfer};

use super::settling::{Call, Settling, words};
use super::*;

/// The calls of the other program: the first of its check, and the one that closes. The state of a check that is not done says which call is next.
const FIRST: u8 = 0;
const CLOSE: u8 = 2;

/// Who makes last proofs of one circuit, and the program on L1 that checks them. The circuit key is shared by the CPU and Vulkan paths,
/// and by the copies of a prover.
#[derive(Clone)]
pub struct LastProver {
    key: Arc<wired::Key>,
    program: Address,
    gpu: bool,
    /// Bytes of that program's state account.
    state: usize,
}

/// A statement with its last proof, as [`L1Action::SettleLastProof`] has it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LastProof {
    pub program: Address,
    pub circuit: Address,
    pub state: usize,
    /// The statement's words, then the proof.
    pub bytes: Vec<u8>,
}

impl LastProver {
    /// Of the plan and the rows in the files Lean writes them to (`wired-<k>.plan`, `lastproof.rows`), for the program at `program`.
    pub fn new(plan: &str, rows: &[u8], program: Address) -> Result<Self, String> {
        Self::with_gpu(plan, rows, program, false)
    }

    /// On the Vulkan device if `gpu`, which is the node's own setting (`RoleConfig::gpu`, or `--gpu`): the proof's bytes are the same either way.
    pub fn with_gpu(plan: &str, rows: &[u8], program: Address, gpu: bool) -> Result<Self, String> {
        if gpu && !cfg!(feature = "vulkan") {
            return Err("GPU last proofs need the vulkan feature".into());
        }
        let circuit = Circuit::read(rows)?;
        // The third line says in how many calls the check is made, and what its state takes.
        let state = plan.lines().nth(2).and_then(|l| l.split(' ').nth(3)?.parse().ok()).ok_or("a plan whose check is in one call and not in several")?;
        Ok(LastProver { key: Arc::new(wired::Key::new(Plan::read(plan).ok_or("not a plan")?, circuit)?), program, state, gpu })
    }

    /// The prover of the same circuit for another program or device, under the key that is already made.
    pub(crate) fn with(&self, program: Address, gpu: bool) -> Result<Self, String> {
        if gpu && !cfg!(feature = "vulkan") {
            return Err("GPU last proofs need the vulkan feature".into());
        }
        Ok(LastProver { program, gpu, ..self.clone() })
    }

    #[cfg(test)]
    pub(crate) fn shares_key(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.key, &other.key)
    }

    /// The name of the circuit, which a vault is opened with and the program writes into its receipts.
    pub fn circuit_name(&self) -> Address {
        self.key.name
    }

    /// The exact program and circuit that a custody vault must have registered.
    pub(super) fn settle_key(&self) -> vault::SettleKeyV3 {
        (self.program, self.key.name)
    }

    /// Whether this prover runs on the Vulkan GPU.
    pub fn uses_gpu(&self) -> bool {
        self.gpu
    }

    /// That the device this prover works on opens here. A prover on the CPU asks for none.
    pub fn device_opens(&self) -> Result<(), String> {
        #[cfg(feature = "vulkan")]
        if self.gpu {
            return dsig_slab::gpu::Device::open_lastproof().map(drop).map_err(|e| format!("opening last-proof GPU: {e}"));
        }
        Ok(())
    }

    /// The commitment to the circuit, which the program is written for.
    pub fn commitment(&self) -> Vec<u8> {
        self.key.cap()
    }

    /// Prove that the circuit's rows hold on `streams`, which has a batch's statement.
    pub fn prove(&self, streams: &[Vec<u64>]) -> Result<LastProof, String> {
        let (table, statement) = self.key.circuit.fill(streams)?;
        let proof = if self.gpu {
            #[cfg(feature = "vulkan")]
            {
                // A Vulkan device belongs to one thread. Keep the reusable key
                // independent of it, just as for the other prover workers.
                use dsig_slab::gpu::Device;
                thread_local!(static DEVICE: std::cell::OnceCell<Device> = const { std::cell::OnceCell::new() });
                DEVICE.with(|cell| {
                    if cell.get().is_none() {
                        let dev = Device::open_lastproof().map_err(|e| format!("opening last-proof GPU: {e}"))?;
                        eprintln!("[last-proof] Vulkan GPU device opened: {}", dev.info().name);
                        cell.set(dev).map_err(|_| "last-proof GPU already initialized".to_string())?;
                    }
                    wired::prove_gpu(cell.get().unwrap(), &self.key, &table, &statement).map_err(|e| format!("GPU last proof: {e}"))
                })?
            }
            #[cfg(not(feature = "vulkan"))]
            return Err("GPU last proofs need the vulkan feature".into());
        } else {
            wired::prove(&self.key, &table, &statement)
        };
        let bytes = [wired::statement_bytes(&statement), proof].concat();
        Ok(LastProof { program: self.program, circuit: self.key.name, state: self.state, bytes })
    }
}

impl clean::Programs {
    /// Execute once and pad only to a registered, locally installed prover's room.
    /// Each local key comes from the plan and rows, never from the batch sender.
    /// A span has its own book and enters via its verified receipt.
    pub fn prove_custody(
        &self,
        batch: &Custody,
        provers: &[(custody_room::Room, &LastProver)],
        entropy: [u8; 32],
    ) -> Result<LastProof, String> {
        self.validate_batch_keys()?;
        let available: Vec<_> = provers.iter().copied().filter(|(_, prover)| {
            self.batch_keys().any(|k| k == (prover.program, prover.key.name))
        }).collect();
        let rooms: Vec<_> = available.iter().map(|(room, _)| *room).collect();
        let run = batch.run().map_err(|e| format!("custody run: {e:?}"))?;
        let i = custody_room::select(&SemTileCounts::of(&run), &rooms)
            .map_err(|e| format!("custody room sizing: {e:?}"))?.ok_or("no registered custody prover fits this batch")?;
        let (room, prover) = available[i];
        let counts = room.counts().map_err(|e| format!("custody room: {e:?}"))?;
        let wire = LastWireProof::of(custody_book(), run, LastOpening::ROOM, &counts, entropy)
            .map_err(|e| format!("custody wire: {e:?}"))?;
        let streams = wire.streams().map_err(|e| format!("custody streams: {e:?}"))?;
        let result = prover.prove(&streams)?;
        if !result.bytes.starts_with(&batch.statement().to_bytes()) {
            return Err("custody proof says a different statement".into());
        }
        Ok(result)
    }
}

impl LastProof {
    fn statement(&self) -> Result<[u64; machine::STATEMENT_WORDS], String> {
        let b = self.bytes.get(..8 * machine::STATEMENT_WORDS).ok_or("a last proof without its statement")?;
        Ok(words(b).try_into().expect("32 words"))
    }

    /// The key of the check it makes, which a vault that settles by it names: its manifest's `room` is `<room>:<this in hex>`.
    pub fn key(&self) -> Result<[u8; 32], String> {
        Ok(last_proof::key(&HostKeccak256, &self.program, &self.circuit, &self.statement()?))
    }

    fn program(&self) -> Pubkey {
        Pubkey::new_from_array(self.program)
    }

}

/// The accounts of the work.
pub(super) struct At {
    proof: (Pubkey, String),
    state: (Pubkey, String),
    check: (Pubkey, String),
}

/// What is in them now, those that are there.
pub(super) struct Held {
    proof: Option<Vec<u8>>,
    state: Option<Vec<u8>>,
    check: Option<Vec<u8>>,
}

impl Held {
    pub fn any(&self) -> bool {
        self.proof.is_some() || self.state.is_some() || self.check.is_some()
    }
}

impl<R: L1Rpc> Settling<'_, R> {
    fn last_at(&self, p: &LastProof) -> Result<At, String> {
        let (me, seed) = (self.l1.payer()?.pubkey(), hex::encode(&self.l1.vault_address[..15]) + "lp");
        let at = |program: &Pubkey| Pubkey::create_with_seed(&me, &seed, program).map_err(|e| format!("the address of a last proof: {e:?}"));
        Ok(At { proof: (at(&self.l1.program())?, seed.clone()), state: (at(&p.program())?, seed.clone()), check: self.l1.check_address()? })
    }

    pub(super) fn last_held(&self, p: &LastProof) -> Result<Held, String> {
        let (at, ours) = (self.last_at(p)?, self.l1.program_id);
        let mut found = self.l1.rpc.accounts(&[at.proof.0, at.state.0, at.check.0])?.into_iter();
        let mut of = |owner: Address| found.next().flatten().filter(|a| a.owner == owner).map(|a| a.data);
        Ok(Held { proof: of(ours), state: of(p.program), check: of(ours) })
    }

    /// Whether what is there is the work of this proof for this batch, as far as it went.
    pub(super) fn last_fits(&self, p: &LastProof) -> Result<bool, String> {
        let (at, held, h) = (self.last_at(p)?, self.last_held(p)?, self.h);
        if let Some(check) = &held.check {
            let mut w = words(check);
            if w.len() != last_proof::CHECK_WORDS || held.proof.is_some() || held.state.is_some() {
                return Ok(false);
            }
            let of_this = machine::bytes(&w[machine::c::KEY..machine::c::PHASE]) == p.key()? && w[machine::c::LEN..][..machine::STATEMENT_WORDS] == p.statement()?;
            let b = settle::batch(&mut w).ok_or("a check shorter than its layout")?;
            return Ok(of_this && (b.told().is_none() || (settle::digest(&b.vault), b.seq) == (h.instance, h.seq)));
        }
        let Some(proof) = &held.proof else { return Ok(false) };
        if proof.len() != P_STATEMENT + p.bytes.len() || proof[P_ID..P_MARKS] != pieces::id(&p.bytes) {
            return Ok(false);
        }
        let Some(state) = &held.state else { return Ok(true) };
        let me = self.l1.payer()?.pubkey();
        Ok(state.len() == p.state
            && proof[P_STATEMENT..] == p.bytes[..]
            && u64_at(state, 0)? != FIRST as u64
            && state[S_NAME..S_PROOF] == p.circuit
            && state[S_PROOF..S_DIGEST] == *at.proof.0.as_ref()
            && state[S_DIGEST..S_OPENER] == Sha256::digest(&p.bytes)[..]
            && state[S_OPENER..last_proof::S_STATEMENT] == *me.as_ref())
    }

    /// The instructions that make an account of `space` bytes for `program`, at an address of the payer's, who pays what its rent lacks.
    fn made(&self, (at, seed): &(Pubkey, String), space: usize, program: &Pubkey) -> Result<Vec<Instruction>, String> {
        let me = self.l1.payer()?.pubkey();
        let missing = self.l1.rpc.rent_exempt_minimum(space)?.saturating_sub(self.l1.balance(&at.to_bytes())?);
        Ok(vec![transfer(&me, at, missing), allocate_with_seed(at, &me, seed, space as u64, program), assign_with_seed(at, &me, seed, program)])
    }

    fn closed(&self, p: &LastProof, at: &At, held: &Held) -> Result<Vec<Instruction>, String> {
        let (l1, payer) = (self.l1, self.l1.payer()?);
        let mut out = Vec::new();
        if held.state.is_some() {
            let accounts = vec![AccountMeta::new_readonly(payer.pubkey(), true), rw(at.state.0), rw(payer.pubkey())];
            out.push(Instruction { program_id: p.program(), accounts, data: vec![CLOSE] });
        }
        if held.proof.is_some() {
            out.push(l1.ix(vec![signer(payer), rw(at.proof.0)], vec![PROOF_CLOSE]));
        }
        Ok(out)
    }

    /// Close whatever of the three accounts is there.
    pub(super) fn last_clear(&mut self, p: &LastProof) -> Result<bool, String> {
        let (at, held, payer) = (self.last_at(p)?, self.last_held(p)?, self.l1.payer()?);
        let mut all = self.closed(p, &at, &held)?;
        if held.check.is_some() {
            all.push(self.l1.ix(vec![signer(payer), rw(at.check.0)], vec![vault::CHECK_CLOSE]));
        }
        self.sent(&all, &[payer], CALL_UNITS)
    }

    /// Make the account of the statement and proof.
    pub(super) fn last_make(&mut self, p: &LastProof) -> Result<bool, String> {
        let (at, l1, payer) = (self.last_at(p)?, self.l1, self.l1.payer()?);
        let mut all = self.made(&at.proof, P_STATEMENT + p.bytes.len(), &l1.program())?;
        all.push(l1.ix(vec![signer(payer), rw(at.proof.0)], [&[PROOF_OPEN][..], &pieces::id(&p.bytes)].concat()));
        self.sent_all(&[Call::new(all, CALL_UNITS)], false)
    }

    /// Write what is not there, have it checked, and make a check of it. Each waits for a block to have the one before: a call that ran without it is refused,
    /// and the next attempt goes on from what is there.
    pub(super) fn last(&mut self, p: &LastProof) -> Result<bool, String> {
        let (at, l1, payer) = (self.last_at(p)?, self.l1, self.l1.payer()?);
        if self.now(&at.check.0, 8)?.is_some() {
            return Ok(true);
        }
        let head = self.now(&at.proof.0, P_STATEMENT)?.ok_or("the proof's account is gone")?;
        let pieces = self.upload(at.proof.0, PROOF_WRITE, pieces::id(&p.bytes), &words(&head[P_MARKS..]), &p.bytes)?;
        if !self.sent_all(&pieces, false)? {
            return Ok(false);
        }
        let call = |part: u8, more: Vec<AccountMeta>| Instruction {
            program_id: p.program(),
            accounts: [vec![ro(at.proof.0), rw(at.state.0)], more].concat(),
            data: vec![part],
        };
        let mut next = self.now(&at.state.0, 8)?.map_or(Ok(FIRST as u64), |s| u64_at(&s, 0))?;
        if next == FIRST as u64 {
            let mut first = self.made(&at.state, p.state, &p.program())?;
            // The other program does not see which pieces are there.
            first.push(l1.ix(vec![ro(at.proof.0)], vec![PROOF_WHOLE]));
            first.push(call(FIRST, vec![AccountMeta::new_readonly(payer.pubkey(), true)]));
            if !self.sent_all(&[Call::new(first, HEAVY_UNITS)], false)? {
                return Ok(false);
            }
        }
        loop {
            next = u64_at(&self.now(&at.state.0, 8)?.ok_or("the state of the last proof's check is gone")?, 0)?;
            if next == CHECKED {
                break;
            }
            let part = u8::try_from(next).map_err(|_| "the state of the last proof's check names no call")?;
            if !self.sent_all(&[Call::new(vec![call(part, vec![])], HEAVY_UNITS)], false)? {
                return Ok(false);
            }
        }
        let mut taken = self.made(&at.check, 8 * last_proof::CHECK_WORDS, &l1.program())?;
        taken.push(l1.ix(vec![signer(payer), ro(at.state.0), rw(at.check.0)], vec![TAKE]));
        taken.extend(self.closed(p, &at, &Held { proof: Some(vec![]), state: Some(vec![]), check: None })?);
        self.sent_all(&[Call::new(taken, CALL_UNITS)], false)
    }
}

/// Run once per process for peak RSS. The same signed one-payment fixture is used
/// for every room. Include staging and the receipt refund in the transport totals.
#[cfg(all(test, feature = "litesvm-backend"))]
#[test]
#[ignore = "requires CUSTODY_ROOM and CUSTODY_DIR with the emitted rows and verifier"]
fn one_payment_in_a_custody_room() {
    use crate::cli::{KeygenOptions, generate_cluster_configs};
    use std::time::Instant;

    let name = std::env::var("CUSTODY_ROOM").unwrap();
    let dir = std::path::PathBuf::from(std::env::var_os("CUSTODY_DIR").unwrap());
    let (_, room) = custody_room::ROOMS.into_iter().find(|(n, _)| *n == name).unwrap();
    let batch = custody_room::MICRO.full().unwrap();
    // A private shape directory has the emitter's raw name. Installation adds an underscore.
    let installed = dir.join("last_proof.rows");
    let rows = std::fs::read(if installed.exists() { installed } else { dir.join("lastproof.rows") }).unwrap();
    let k = Circuit::read(&rows).unwrap().k;
    let base = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../dsig-v2/crates/dsig-lastproof/artifacts");
    let plan = std::fs::read_to_string(base.join(format!("wired-{k}.plan"))).unwrap();
    let tmp = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions {
        custody: true, pool: false, max_rounds: 1, max_seqs: 2, ticket_bits: 0, tickets: 0, relays: Some(0),
        // This is the ledger's room, independent of the custody circuit bound below.
        execution: L1ExecutionKind::in_room(format!("open:{}", hex::encode([7; 32]))),
        ..KeygenOptions::new(tmp.path().join("net"))
    }).unwrap();
    let mut m = made.manifest;
    let p = m.custody.as_mut().unwrap();
    let program = [0xb5; 32];
    let clock = Instant::now();
    let prover = LastProver::new(&plan, &rows, program).unwrap();
    room.counts().unwrap(); // Charge calibration to setup, once per installed shape.
    let setup = clock.elapsed();
    (p.batch_circuit, p.escape_circuit) = ([0xa1; 32], [0xe3; 32]);
    p.batch_verifiers = vec![(program, prover.key.name)];
    let clock = Instant::now();
    let proof = p.prove_custody(&batch, &[(room, &prover)], [5; 32]).unwrap();
    eprintln!("room={name} k={k} setup={setup:?} proving={:?} bytes_with_statement={} state={}",
        clock.elapsed(), proof.bytes.len(), proof.state);
    assert_eq!((proof.program, proof.circuit), (program, prover.key.name));
    assert_eq!(proof.bytes[..256], batch.statement().to_bytes());
    drop(prover);

    let rpc = Arc::new(LiteSvmRpc::new(&program, &std::fs::read(dir.join("last_proof.so")).unwrap()).unwrap());
    let payer = Arc::new(load_solana_keypair(made.keys_dir.join("payer.key")).unwrap());
    rpc.airdrop(&payer.pubkey().to_bytes(), 5_000_000_000).unwrap();
    let mut client = VaultClient::new(rpc, &m, Some(payer), None).unwrap();
    // The fixture's vault, fixed across processes. Exercise the verifier up to
    // its checked receipt, without initializing or advancing a different vault.
    client.vault_address = batch.statement().instance_id;
    assert!(client.verify_batch_with(&proof.bytes, proof.state, (program, [0xa1; 32])).unwrap_err().contains("unapproved"));
    let receipt = client.verify_batch_with(&proof.bytes, proof.state, (proof.program, proof.circuit)).unwrap();
    let account = client.account(&receipt.into()).unwrap().unwrap();
    assert_eq!(account.owner, program);
    assert_eq!(account.data[8..40], proof.circuit);
    assert_eq!(account.data[136..448], proof.bytes[..312]);
    client.close_receipt(receipt).unwrap();
    let spent = client.rpc.spent(&program);
    let units: u64 = spent.iter().map(|tx| tx.units).sum();
    let bytes: usize = spent.iter().map(|tx| tx.bytes).sum();
    let calls: Vec<_> = spent.iter().flat_map(|tx| tx.ops.iter()).filter(|(op, _)| *op < 250).collect();
    eprintln!("room={name} transactions={} wire_bytes={bytes} cu={units} calls={calls:?}", spent.len());
}
