// SPDX-License-Identifier: AGPL-3.0-or-later
//! L1 in this process, for the `solana_squared` program: the vault program `solana_squared_sbf.so` in LiteSVM, with a funded
//! payer, a bonded operator and a committee of four of which one may be corrupt (quorum three).
//!
//! The program, its accounts and its compute limits are the ones a cluster has. Two things are not: the operator and committee keys are fixed, and the
//! Ed25519 precompile is a builtin here that costs one unit, since LiteSVM's own needs OpenSSL.

use dsig_solana_wire::ledger_run::Crossing;
use dsig_solana_wire::samasika::{self, Block, Preconf, Tip};
use dsig_solana_wire::bridge_vault::{self as l1, Handoff, Header, cert_message, two_thirds_rule};
use dsig_solana_wire::keccak::{HostKeccak256 as H, Keccak256Oracle as _};
use dsig_solana_wire::semvm::{machine, pieces, settle};
use dsig_solana_wire::wire;
use ed25519_dalek::{Signer as _, SigningKey};
use litesvm::{LiteSVM, types::TransactionResult};
use solana_account::Account as SvmAccount;
use solana_address::Address as Pubkey;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::{VersionedMessage, v1};
use solana_program_runtime::solana_sbpf::program::BuiltinFunctionDefinition;
use solana_signer::Signer as _;
use solana_transaction::versioned::VersionedTransaction;

use super::batch::{Place, claim_data};
use super::evidence::{Address, Exit, StepChain};
use super::step::l1::{L1Proof, Opening1, Programs, ROOMS};
use super::step::{Batch, Ledger};
use super::operator::{Certificate, signed_by};
use super::{Deposit, Digest, solana_key};
use crate::solana_slot::partial_zk::SPL_TOKEN_PROGRAM_ID as TOKEN;

mod claims;

/// Prove an actual batch in one of the emitted Step rooms. The key depends on the room
/// and opening, so the first proof can supply the execution identity before opening L1.
pub fn prove_step(artifacts: &std::path::Path, name: &str, batch: Batch) -> Result<(L1Proof, Programs, Ledger), String> {
    let programs = Programs::read(&artifacts.join("sem_vm/solana_squared_l1"), name)?;
    let room = ROOMS.iter().find(|r| r.0 == name).ok_or("unknown Step room")?.1.counts().map_err(|e| format!("{e:?}"))?;
    let seed = crate::fresh_zk_seed(b"solana-squared/devnet/v1", [0; 32]).map_err(|e| format!("{e}"))?;
    let (proof, after) = batch.prove_l1(Opening1::COMMON, &room, seed).map_err(|e| format!("{e:?}"))?;
    Ok((proof, programs, after))
}

const PROGRAM: Pubkey = Pubkey::new_from_array([97; 32]);
const ED25519: Pubkey = Pubkey::from_str_const("Ed25519SigVerify111111111111111111111111111");
const SYSVAR_INSTRUCTIONS: Pubkey = Pubkey::from_str_const("Sysvar1nstructions1111111111111111111111111");
/// The `$DREGG` mint, and token accounts: the vault's bond, the operator's, the finder's.
const DREGG: Pubkey = Pubkey::new_from_array([0xD9; 32]);
const BOND_ACCOUNT: Pubkey = Pubkey::new_from_array([0xB0; 32]);
const OPERATOR_TOKENS: Pubkey = Pubkey::new_from_array([0xB1; 32]);
const FINDER_TOKENS: Pubkey = Pubkey::new_from_array([0xB2; 32]);
/// `$DREGG` there is, and what the operator bonds of it.
const SUPPLY: u64 = 5_000;
pub const BOND: u64 = 1_000;
/// Slots the operator has to settle the next batch.
pub const LEASE_SLOTS: u64 = 100;
const UNBOND_SLOTS: u64 = 50;
const WIND_SLOTS: u64 = 1_000;
/// Slots a deposit may wait while batches settle.
pub const WINDOW: u64 = 100_000;
/// Bytes of a proof or a key in one transaction, and the units a call that checks may use.
const CHUNK: usize = pieces::PIECE;
const CRANK: u32 = 1_350_000;

fn ed25519_precompile(d: &[u8]) -> Option<()> {
    let n = *d.first()? as usize;
    for i in 0..n {
        let o = d.get(2 + 14 * i..16 + 14 * i)?;
        let at = |k: usize| u16::from_le_bytes([o[2 * k], o[2 * k + 1]]) as usize;
        if [1, 3, 6].iter().any(|&k| at(k) != 0xffff) {
            return None;
        }
        let key: Address = d.get(at(2)..at(2) + 32)?.try_into().ok()?;
        let signature: [u8; 64] = d.get(at(0)..at(0) + 64)?.try_into().ok()?;
        signed_by(&key, d.get(at(4)..at(4) + at(5))?, &signature).then_some(())?;
    }
    Some(())
}

solana_program_runtime::declare_process_instruction!(Ed25519Precompile, 1, |invoke_context| {
    let data = invoke_context.transaction_context.get_current_instruction_context()?.get_instruction_data().to_vec();
    ed25519_precompile(&data).ok_or(solana_program_runtime::__private::InstructionError::Custom(2))
});

/// Give `svm` the Ed25519 precompile, at its address.
pub fn add_ed25519(svm: &mut LiteSVM) {
    svm.add_builtin(ED25519, Ed25519Precompile::register);
}

/// The precompile's instruction for signatures on messages.
fn ed25519_ix(signed: &[(Address, [u8; 64], Vec<u8>)]) -> Instruction {
    let mut data = vec![signed.len() as u8, 0];
    let mut at = 2 + 14 * signed.len();
    for (_, _, m) in signed {
        for v in [at, 0xffff, at + 64, 0xffff, at + 96, m.len(), 0xffff] {
            data.extend((v as u16).to_le_bytes());
        }
        at += 96 + m.len();
    }
    signed.iter().for_each(|(k, s, m)| data.extend([&s[..], k, m].concat()));
    Instruction { program_id: ED25519, accounts: vec![], data }
}

fn rw(k: Pubkey) -> AccountMeta {
    AccountMeta::new(k, false)
}

fn ro(k: Pubkey) -> AccountMeta {
    AccountMeta::new_readonly(k, false)
}

/// The compute units a transaction used, or the program's error.
fn units(r: TransactionResult) -> Result<u64, String> {
    r.map(|m| m.compute_units_consumed).map_err(|e| format!("{:?}", e.err))
}

fn token_bytes(mint: &Pubkey, owner: &Pubkey, amount: u64) -> Vec<u8> {
    let mut d = vec![0; 165];
    d[..32].copy_from_slice(mint.as_ref());
    d[32..64].copy_from_slice(owner.as_ref());
    d[64..72].copy_from_slice(&amount.to_le_bytes());
    d[108] = 1;
    d
}

/// Why an operator is slashed.
pub enum Slash {
    /// Two blocks for one slot, with the operator's signatures.
    TwoBlocks([(Block, [u8; 64]); 2]),
    /// Two promises that cannot both be kept.
    Equivocation([(Preconf, [u8; 64]); 2]),
    /// One promise, where L1 settled another batch.
    BrokenPreconf((Preconf, [u8; 64])),
}

/// `$DREGG` in the mint's supply, the operator's bond, and the finder's account.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Dregg {
    pub supply: u64,
    pub bonded: u64,
    pub finder: u64,
}

/// What checking a proof on L1 took.
#[derive(Clone, Copy, Debug, Default)]
pub struct Spent {
    pub calls: usize,
    pub units: u64,
    pub most: u64,
}

impl Spent {
    fn add(&mut self, units: u64) {
        *self = Spent { calls: self.calls + 1, units: self.units + units, most: self.most.max(units) };
    }
}

pub struct Devnet {
    svm: LiteSVM,
    payer: Keypair,
    operator: Keypair,
    vault: Pubkey,
    committee: Vec<SigningKey>,
    roster: Handoff,
}

impl Devnet {
    /// The address the vault will have, which is the instance's identity.
    pub fn vault_address() -> Address {
        let authority = Keypair::new_from_array([41; 32]).pubkey();
        Pubkey::find_program_address(&[l1::VAULT_SEED, authority.as_ref(), &[7; 32]], &PROGRAM).0.to_bytes()
    }

    /// The digest a vault knows a sealed key by, which its step ledger's name has in it.
    pub fn key_digest(key: &[u64]) -> [u8; 32] {
        H.keccak256(&sealed(key))
    }

    /// Pin this vault's Step instance and the digest of its batch verifier, as CHECK_SETTLE does.
    pub fn open_step(so: &[u8], of: &StepChain, genesis: &Ledger, key: &[u64]) -> Result<Self, String> {
        if of.id != solana_key(&Self::vault_address()) {
            return Err("the ledger belongs to another vault".into());
        }
        let execution = settle::name(&H, &of.instance(), &Self::key_digest(key));
        Self::open(so, &genesis.commitment(), execution)
    }

    /// Open a proof-settled vault and bond the operator. The program rejects the old zero execution ID.
    pub fn open(so: &[u8], genesis: &Digest, execution: [u8; 32]) -> Result<Self, String> {
        // What mainnet has. A program with a syscall that is not active there does not load, as on a cluster.
        let mut svm = LiteSVM::new().with_mainnet_features().with_builtins();
        svm.add_program(PROGRAM, so).map_err(|e| format!("the vault program: {e:?}"))?;
        add_ed25519(&mut svm);
        let [payer, operator] = [41, 42].map(|n| Keypair::new_from_array([n; 32]));
        for k in [&payer, &operator] {
            units(svm.airdrop(&k.pubkey(), 100_000_000_000_000))?;
        }
        let vault = Pubkey::new_from_array(Self::vault_address());
        let mut mint = vec![0; 82];
        mint[36..44].copy_from_slice(&SUPPLY.to_le_bytes());
        (mint[44], mint[45]) = (6, 1);
        let tokens = [
            (DREGG, mint),
            (BOND_ACCOUNT, token_bytes(&DREGG, &vault, 0)),
            (OPERATOR_TOKENS, token_bytes(&DREGG, &operator.pubkey(), SUPPLY)),
            (FINDER_TOKENS, token_bytes(&DREGG, &Pubkey::new_from_array([0xFD; 32]), 0)),
        ];
        for (k, data) in tokens {
            let account = SvmAccount { lamports: 10_000_000, data, owner: Pubkey::new_from_array(TOKEN), executable: false, rent_epoch: u64::MAX };
            svm.set_account(k, account).map_err(|e| format!("{e:?}"))?;
        }
        let committee: Vec<SigningKey> = (100..104).map(|n| SigningKey::from_bytes(&[n; 32])).collect();
        let members: Vec<Address> = committee.iter().map(|k| k.verifying_key().to_bytes()).collect();
        let roster = Handoff {
            instance: vault.to_bytes(),
            epoch: 0,
            prev_entry: [0; 32],
            prev_closing_batch: [0; 32],
            members_root: l1::members_root(&H, members.as_flattened()),
            committee_size: 4,
            fault_bound: 1,
            quorum: two_thirds_rule(4, 1),
        };
        let mut l = Devnet { svm, payer, operator, vault, committee, roster };
        let numbers = [LEASE_SLOTS, UNBOND_SLOTS, BOND, WIND_SLOTS].map(u64::to_le_bytes).concat();
        let data = [&[l1::OPEN][..], &[7; 32], DREGG.as_ref(), genesis, &roster.body(), &numbers, &execution, &WINDOW.to_le_bytes(), &l1::Mempool::default().to_bytes(), &[0; 8], &1u64.to_le_bytes(), &1u64.to_le_bytes()].concat();
        let accounts = vec![AccountMeta::new(l.payer.pubkey(), true), rw(vault), ro(BOND_ACCOUNT), ro(Pubkey::default())];
        l.send(&[ix(accounts, data)], false, 400_000)?;
        let data = [&[l1::STAKER_BOND][..], &BOND.to_le_bytes(), &[0x5E; 32], l.operator.pubkey().as_ref()].concat();
        let op = AccountMeta::new(l.operator.pubkey(), true);
        let token = ro(Pubkey::new_from_array(TOKEN));
        let mut accounts = vec![op, rw(vault), rw(l.staker()), rw(l.staker()), rw(l.staker()), rw(OPERATOR_TOKENS), ro(OPERATOR_TOKENS), rw(BOND_ACCOUNT), token, ro(Pubkey::default())];
        accounts.extend(l.pages(0));
        l.send(&[ix(accounts, data)], true, 400_000)?;
        Ok(l)
    }

    /// The roster a light client trusts.
    pub fn roster(&self) -> &Handoff {
        &self.roster
    }

    pub fn operator_key(&self) -> SigningKey {
        SigningKey::from_bytes(self.operator.secret_bytes())
    }

    /// One transaction, paid by the payer, or by the operator: the units it used.
    fn send(&mut self, instructions: &[Instruction], operator: bool, limit: u32) -> Result<u64, String> {
        self.svm.expire_blockhash();
        let by = if operator { &self.operator } else { &self.payer };
        let tx = signed_tx(&self.svm, instructions, &[by], limit)?;
        units(self.svm.send_transaction(tx))
    }

    fn vault_data(&self) -> Vec<u8> {
        self.svm.get_account(&self.vault).expect("the vault").data
    }

    fn vault_u64(&self, at: usize) -> u64 {
        u64::from_le_bytes(self.vault_data()[at..at + 8].try_into().expect("8 bytes"))
    }

    /// The commitment of the state the vault holds.
    pub fn state(&self) -> Digest {
        self.vault_data()[l1::V_STATE..l1::V_STATE + 50].try_into().expect("50 bytes")
    }

    /// Compare the queue cursor as well as the root and sequence across a refused settlement.
    pub fn frontier(&self) -> (u64, u64, Digest) {
        (self.seq(), self.inbox(), self.state())
    }

    /// The number of the next batch, and of the first deposit no batch has taken in.
    pub fn seq(&self) -> u64 {
        self.vault_u64(l1::V_SEQ)
    }

    pub fn inbox(&self) -> u64 {
        self.vault_u64(l1::V_INBOX)
    }

    pub fn lamports(&self, k: &Address) -> u64 {
        self.svm.get_balance(&Pubkey::new_from_array(*k)).unwrap_or(0)
    }

    pub fn airdrop(&mut self, k: &Address, n: u64) -> Result<(), String> {
        units(self.svm.airdrop(&Pubkey::new_from_array(*k), n)).map(|_| ())
    }

    pub fn dregg(&self) -> Dregg {
        let at = |k: &Pubkey, at: usize| {
            u64::from_le_bytes(self.svm.get_account(k).expect("a token account").data[at..at + 8].try_into().expect("8 bytes"))
        };
        Dregg { supply: at(&DREGG, 36), bonded: at(&BOND_ACCOUNT, 64), finder: at(&FINDER_TOKENS, 64) }
    }

    pub fn warp(&mut self, slots: u64) {
        let now = self.now();
        self.svm.warp_to_slot(now + slots);
    }

    /// The operator's account as a staker.
    fn staker(&self) -> Pubkey {
        Pubkey::find_program_address(&[samasika::STAKER_SEED, self.vault.as_ref(), self.operator.pubkey().as_ref()], &PROGRAM).0
    }

    /// The accounts of the table above a place.
    fn pages(&self, place: u32) -> [AccountMeta; samasika::PAGES] {
        std::array::from_fn(|l| {
            let n = samasika::page_of(place, l).to_le_bytes();
            rw(Pubkey::find_program_address(&[samasika::PAGE_SEED, self.vault.as_ref(), &[l as u8], &n], &PROGRAM).0)
        })
    }

    fn record(&self, seed: &[u8; 8], n: u64) -> Pubkey {
        Pubkey::find_program_address(&[seed, self.vault.as_ref(), &n.to_le_bytes()], &PROGRAM).0
    }

    pub fn deposit(&mut self, amount: u64, to: &Address) -> Result<u64, String> {
        let data = [&[l1::DEPOSIT][..], &amount.to_le_bytes(), &solana_key(to)].concat();
        let record = self.record(l1::DEPOSIT_SEED, self.vault_u64(l1::V_DEPOSITS));
        let accounts = vec![AccountMeta::new(self.payer.pubkey(), true), rw(self.vault), rw(record), ro(Pubkey::default())];
        self.send(&[ix(accounts, data)], false, 400_000)
    }

    /// The deposits recorded and not taken in, read from L1's accounts.
    pub fn queue(&self) -> Vec<Deposit> {
        (self.inbox()..self.vault_u64(l1::V_DEPOSITS))
            .map(|i| {
                Deposit::of_record(&self.svm.get_account(&self.record(l1::DEPOSIT_SEED, i)).expect("a deposit's record").data)
            })
            .collect()
    }

    pub fn place(&self) -> Place {
        let v = self.vault_data();
        let at = |at: usize| v[at..at + 32].try_into().expect("32 bytes");
        Place { instance: self.vault.to_bytes(), epoch: self.roster.epoch, seq: self.seq(), inbox_chain: at(l1::V_INBOX_CHAIN), tip: self.next_tip(), trail: at(l1::V_LAST_BATCH) }
    }

    fn now(&self) -> u64 {
        self.svm.get_sysvar::<solana_clock::Clock>().slot
    }

    /// The tip with one block more, in this slot or the next one there is.
    fn next_tip(&self) -> Tip {
        let was = samasika::tip(&self.vault_data());
        was.block((self.now() - self.vault_u64(l1::V_GENESIS)).max(was.slot + 1)).expect("a later slot")
    }

    /// The signatures of the members `who` on a header.
    pub fn certificate(&self, h: &Header, who: &[usize]) -> Certificate {
        let m = cert_message(&h.digest(&H));
        Certificate {
            members: self.committee.iter().map(|k| k.verifying_key().to_bytes()).collect(),
            stakes: vec![],
            signatures: who.iter().map(|&i| (i as u32, self.committee[i].sign(&m).to_bytes())).collect(),
        }
    }

    /// Settle a batch, by the operator or by the payer, in the slot of its last block or later. `None` sends the obsolete certificate-only request for refusal tests.
    pub fn settle(&mut self, h: &Header, cert: &Certificate, operator: bool, check: Option<Address>) -> Result<u64, String> {
        self.warp((self.vault_u64(l1::V_GENESIS) + h.tip.slot).saturating_sub(self.now()));
        let by = if operator { self.operator.pubkey() } else { self.payer.pubkey() };
        let data = [&[l1::SETTLE][..], &h.to_bytes(), &[0], cert.members.as_flattened()].concat();
        let last = if h.inbox == 0 { Pubkey::default() } else { self.record(l1::DEPOSIT_SEED, h.inbox - 1) };
        let batch = self.record(l1::BATCH_SEED, h.seq);
        let mut accounts =
            vec![AccountMeta::new(by, true), rw(self.vault), rw(batch), ro(last), ro(self.record(l1::DEPOSIT_SEED, h.inbox)), ro(SYSVAR_INSTRUCTIONS), ro(Pubkey::default())];
        accounts.extend(check.map(|k| ro(Pubkey::new_from_array(k))));
        let m = cert_message(&h.digest(&H));
        let sigs = cert.signatures.iter().map(|(i, s)| (cert.members[*i as usize], *s, m.to_vec())).collect::<Vec<_>>();
        self.send(&[ed25519_ix(&sigs), ix(accounts, data)], operator, 400_000)
    }

    /// Pay exit `i` of a settled batch to its recipient, or to the batch's settler.
    pub fn claim(&mut self, h: &Header, exits: &[Exit], i: usize) -> Result<u64, String> {
        let data = [&[l1::CLAIM][..], &claim_data(&h.instance, h.seq, exits, i)].concat();
        let record = self.record(l1::BATCH_SEED, h.seq);
        let batch = self.svm.get_account(&record).ok_or("the batch is not settled")?;
        let to = l1::paid_to(batch.data.as_slice().try_into().map_err(|_| "a batch's record")?, &exits[i].recipient);
        let paid = Pubkey::new_from_array(batch.data[l1::B_PAYER..l1::B_LEFT].try_into().expect("32 bytes"));
        let accounts = vec![rw(self.vault), rw(record), rw(Pubkey::new_from_array(to)), rw(paid)];
        self.send(&[ix(accounts, data)], false, 400_000)
    }

    /// Claim an ordinary payment. Return the recipient's balance increase and the units used.
    pub fn claim_payment(&mut self, h: &Header, exits: &[Exit], i: usize) -> Result<(u64, u64), String> {
        let e = exits.get(i).ok_or("no such exit")?;
        let had = self.lamports(&e.recipient);
        let units = self.claim(h, exits, i)?;
        let paid = self.lamports(&e.recipient).checked_sub(had).ok_or("the recipient lost lamports")?;
        if paid != e.amount {
            return Err("the exit paid the wrong amount".into());
        }
        Ok((paid, units))
    }

    /// Take the operator's bond: 90% burnt, 10% to the finder.
    pub fn slash(&mut self, why: &Slash) -> Result<u64, String> {
        let said: Vec<(Vec<u8>, [u8; 64])> = match why {
            Slash::TwoBlocks(said) => said.iter().map(|(b, s)| (b.to_bytes().to_vec(), *s)).collect(),
            Slash::Equivocation(said) => said.iter().map(|(p, s)| (p.to_bytes().to_vec(), *s)).collect(),
            Slash::BrokenPreconf((p, s)) => vec![(p.to_bytes().to_vec(), *s)],
        };
        let by = self.operator.pubkey().to_bytes();
        let evidence = ed25519_ix(&said.into_iter().map(|(m, s)| (by, s, m)).collect::<Vec<_>>());
        let mut accounts = vec![rw(self.vault), rw(self.staker()), rw(self.staker()), rw(BOND_ACCOUNT), rw(DREGG), rw(FINDER_TOKENS), ro(Pubkey::new_from_array(TOKEN)), ro(SYSVAR_INSTRUCTIONS)];
        accounts.extend(self.pages(0));
        self.send(&[evidence, ix(accounts, vec![l1::STAKER_SLASH, 0])], false, 400_000)
    }

    // --- A batch's proof on L1 ---

    /// Upload only once per immutable verifier and book. Every proof still has its own check.
    pub fn check_proof(&mut self, proof: &L1Proof, programs: &Programs) -> Result<(Address, Spent), String> {
        let key = proof.key(programs).map_err(|e| format!("{e:?}"))?;
        let words = proof.words().map_err(|e| format!("{e:?}"))?;
        let (sealed, _) = self.seal(&key)?;
        let (book, _) = self.seal(&programs.book)?;
        self.check(&key, &sealed, &book, &words)
    }

    /// Seal the key, or the rows of circuits, `words`: its account, and the transactions that took.
    pub fn seal(&mut self, words: &[u64]) -> Result<(Address, usize), String> {
        let payload = sealed(words);
        let (payer, salt) = (AccountMeta::new(self.payer.pubkey(), true), H.keccak256(&payload));
        let account = Pubkey::find_program_address(&[wire::VK_SEED, self.payer.pubkey().as_ref(), &salt], &PROGRAM).0;
        if let Some(a) = self.svm.get_account(&account) {
            if a.owner == PROGRAM && a.data.get(wire::VK_PHASE) == Some(&wire::PHASE_FROZEN)
                && a.data[wire::VK_DIGEST..wire::VK_PHASE] == salt
                && a.data.get(wire::VK_HEADER_BYTES..wire::VK_HEADER_BYTES + payload.len()) == Some(payload.as_slice())
            {
                return Ok((account.to_bytes(), 0));
            }
            return Err("the sealed account does not hold this frozen key".into());
        }
        let data = [&[wire::OP_INIT_VK][..], &salt, &(payload.len() as u32).to_le_bytes()].concat();
        self.send(&[ix(vec![payer.clone(), rw(account), ro(Pubkey::default())], data)], false, 400_000)?;
        for (i, chunk) in payload.chunks(CHUNK).enumerate() {
            let data = [&[wire::OP_WRITE_VK][..], &((i * CHUNK) as u32).to_le_bytes(), chunk].concat();
            self.send(&[ix(vec![payer.clone(), rw(account)], data)], false, 400_000)?;
        }
        self.send(&[ix(vec![payer, rw(account)], vec![wire::OP_FREEZE_VK])], false, 1_400_000)?;
        Ok((account.to_bytes(), payload.len().div_ceil(CHUNK) + 2))
    }

    /// Each check or claims script can still be needed beside the next one.
    fn open_account(&mut self, space: usize, limit: u32, open: impl FnOnce(AccountMeta, Pubkey) -> Instruction) -> Result<(Pubkey, u64), String> {
        let new = Keypair::new();
        let lamports = self.svm.minimum_balance_for_rent_exemption(space);
        let data = [&0u32.to_le_bytes()[..], &lamports.to_le_bytes(), &(space as u64).to_le_bytes(), PROGRAM.as_ref()].concat();
        let payer = AccountMeta::new(self.payer.pubkey(), true);
        let make = Instruction { program_id: Pubkey::default(), accounts: vec![payer.clone(), AccountMeta::new(new.pubkey(), true)], data };
        self.svm.expire_blockhash();
        let tx = signed_tx(&self.svm, &[make, open(payer, new.pubkey())], &[&self.payer, &new], limit)?;
        Ok((new.pubkey(), units(self.svm.send_transaction(tx))?))
    }

    /// Write the proof and check it under the sealed key and book, call by call.
    pub fn check(&mut self, words: &[u64], account: &Address, book: &Address, proof: &[u64]) -> Result<(Address, Spent), String> {
        let (key, book) = (Pubkey::new_from_array(*account), Pubkey::new_from_array(*book));
        let space = 8 * (machine::state_words(words).ok_or("not a key")? + proof.len());
        let bytes = machine::bytes(proof).get(8 * machine::written_from(words)..).ok_or("a proof shorter than its header")?;
        let id = pieces::id(bytes);
        let (check, opened) = self.open_account(space, 100_000, |payer, new| {
            ix(vec![payer, ro(key), rw(new)], [&[l1::CHECK_OPEN][..], &id].concat())
        })?;
        let mut spent = Spent::default();
        spent.add(opened);
        let payer = AccountMeta::new(self.payer.pubkey(), true);
        let mut rest = bytes.chunks(pieces::PIECE).enumerate();
        for nth in 0u32.. {
            let d = self.svm.get_account(&check).ok_or("the check's account")?.data;
            if u64::from_le_bytes(d[8 * machine::c::PHASE..][..8].try_into().expect("8 bytes")) == machine::DONE {
                return Ok((check.to_bytes(), spent));
            }
            let more = rest.next();
            let write = more.map(|(i, c)| {
                let data = [&[l1::CHECK_WRITE][..], &id, &(i as u32).to_le_bytes(), c].concat();
                ix(vec![payer.clone(), rw(check)], data)
            });
            let data = [&[l1::CHECK_CRANK][..], &CRANK.to_le_bytes(), &nth.to_le_bytes()].concat();
            let crank = ix(vec![payer.clone(), ro(key), ro(book), rw(check)], data);
            spent.add(self.send(&write.into_iter().chain([crank]).collect::<Vec<_>>(), false, CRANK)?);
        }
        Err("a check that does not end".into())
    }

    /// Tell a finished check what its batch took in and paid, and that it is the vault's next.
    pub fn tell(&mut self, check: &Address, deposits: &[Crossing], exits: &[Crossing], keys: &[[u8; 32]]) -> Result<u64, String> {
        Ok(self.flows(check, deposits, exits)? + self.settle_check(check, keys, None)?)
    }

    /// The first flow call selects the vault and sequence, even for a batch with no flows.
    pub fn flows(&mut self, check: &Address, deposits: &[Crossing], exits: &[Crossing]) -> Result<u64, String> {
        let accounts = vec![AccountMeta::new(self.payer.pubkey(), true), ro(self.vault), rw(Pubkey::new_from_array(*check))];
        let mut spent = 0;
        for (kind, list) in [(settle::DEPOSIT, deposits), (settle::EXIT, exits)] {
            for part in list.chunks(12) {
                let data = [vec![l1::CHECK_FLOWS, kind], part.iter().flat_map(Crossing::to_bytes).collect()].concat();
                spent += self.send(&[ix(accounts.clone(), data)], false, CRANK)?;
            }
        }
        if deposits.is_empty() && exits.is_empty() {
            spent = self.send(&[ix(accounts, vec![l1::CHECK_FLOWS, settle::DEPOSIT])], false, CRANK)?;
        }
        Ok(spent)
    }

    /// Bind the check to this vault, the pinned keys and any claims established on L1.
    pub fn settle_check(&mut self, check: &Address, keys: &[[u8; 32]], claims: Option<Address>) -> Result<u64, String> {
        let mut accounts = vec![AccountMeta::new(self.payer.pubkey(), true), ro(self.vault), rw(Pubkey::new_from_array(*check))];
        accounts.extend(claims.map(|k| ro(Pubkey::new_from_array(k))));
        let data = [&[l1::CHECK_SETTLE][..], keys.as_flattened()].concat();
        self.send(&[ix(accounts, data)], false, 400_000)
    }
}

fn ix(accounts: Vec<AccountMeta>, data: Vec<u8>) -> Instruction {
    Instruction { program_id: PROGRAM, accounts, data }
}

fn sealed(key: &[u64]) -> Vec<u8> {
    [&[0xFF; 4][..], machine::bytes(key)].concat()
}

fn signed_tx(svm: &LiteSVM, instructions: &[Instruction], by: &[&Keypair], limit: u32) -> Result<VersionedTransaction, String> {
    let config = v1::TransactionConfig::empty().with_compute_unit_limit(limit).with_loaded_accounts_data_size_limit(64 << 20);
    let m = v1::Message::try_compile_with_config(&by[0].pubkey(), instructions, svm.latest_blockhash(), config).map_err(|e| format!("{e:?}"))?;
    VersionedTransaction::try_new(VersionedMessage::V1(m), by).map_err(|e| format!("{e:?}"))
}
