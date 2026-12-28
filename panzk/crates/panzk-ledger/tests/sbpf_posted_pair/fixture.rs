// SPDX-License-Identifier: AGPL-3.0-or-later
//! Local V3 queue and ledger inputs for one paid message, shared with the book rehearsal.

use dsig_binfield::BinZkProfile;
use dsig_solana_wire::{
    bridge_vault::{self as vault, InboxRecordV3},
    claim_run::{TOKEN, dg},
    crossing::marked,
    ledger_run::bytes,
};
use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction as Ix};
use solana_keypair::Keypair;
use solana_message::{VersionedMessage, v1};
use solana_signer::Signer;
use solana_transaction::versioned::VersionedTransaction;
use panzk_ledger::{
    sbpf_instructions::posted::{InboxLink, PostedPair},
    sbpf_zk_exec::cpi::{Program, Programs, RENT, Reserved},
    solana_slot::account_proof::AccountInfoSnapshot as Image,
    solana_squared::{
        evidence::{self, Aside, Chain, Instruction, Marks},
        solana_key,
        step::{Batch, Ledger, sbpf_evidence_book::opening},
    },
};

pub const PROGRAM: [u8; 32] = [0xc0; 32];
pub const COUNTER: [u8; 32] = [0xc1; 32];
pub const BALANCE: u64 = 5_000_000;
pub const CREDIT: u64 = 10_000;
const NAMESPACE: [u8; 32] = [0x42; 32];
const VAULT_PROGRAM: Address = Address::new_from_array([0x51; 32]);
const VAULT_ELF: &[u8] = include_bytes!("../../../../../dsig-v2/crates/crossing-counter-sbf/artifacts/vault_node.so");
const ELF: &[u8] = include_bytes!("../../../../../dsig-v2/crates/crossing-counter-sbf/artifacts/crossing_counter.so");

#[derive(Clone)]
pub struct Case {
    pub chain: Chain,
    pub message: Vec<u8>,
    pub before: [Image; 2],
    pub aside: Aside,
    pub record: InboxRecordV3,
    pub link: InboxLink,
}

impl Case {
    pub fn new(second: u8) -> Self {
        let wallet = Keypair::new_from_array([0x61; 32]);
        let payer = wallet.pubkey().to_bytes();
        let (address, bump) = Address::find_program_address(&[vault::VAULT_SEED, &payer, &NAMESPACE], &VAULT_PROGRAM);
        let chain = Chain {
            id: solana_key(address.as_array()), assets: Default::default(), bridged: Default::default(),
            profile: BinZkProfile::Common128,
            programs: Programs {
                deployed: vec![(PROGRAM, Program::from_elf(ELF).unwrap())],
                token: TOKEN, rent: RENT, reserved: Reserved::runtime(),
            },
        };
        let image = |pubkey, owner, data| Image { pubkey, owner, data, lamports: BALANCE, executable: false };
        let before = [image(payer, [0; 32], vec![]), image(COUNTER, PROGRAM, vec![0; 40])];
        let aside = Aside::from(Marks::from([(COUNTER, 1)]));
        // The second call uses the message-wide writable privilege and repeats the counter.
        let init = Instruction {
            program: PROGRAM, accounts: vec![(COUNTER, false, true), (payer, true, false)], data: vec![0],
        };
        let add = Instruction {
            program: PROGRAM,
            accounts: vec![(COUNTER, false, false), (payer, true, false), (COUNTER, false, false)],
            data: vec![second],
        };
        let message = evidence::message(&chain, 101, &payer, &[init, add]);
        let setup = Self::funded(&chain, &before);
        let (record, link) = enqueue(&wallet, address, bump, setup.ledger(), &message);
        Self { chain, message, before, aside, record, link }
    }

    pub fn pair(&self) -> Result<PostedPair<'_>, String> {
        PostedPair::new(&self.chain, self.link, &self.record, &self.message, &self.before, &self.aside)
    }

    pub fn batch(&self) -> Batch {
        Self::funded(&self.chain, &self.before)
    }

    fn funded(chain: &Chain, before: &[Image; 2]) -> Batch {
        let instance = opening(chain).unwrap().instance();
        let mut setup = Batch::new(instance, &Ledger::default());
        let payer = dg(&before[0].pubkey);
        setup.arrive(dg(&COUNTER), BALANCE, payer, marked(1, &PROGRAM, &before[1].data)).unwrap();
        setup.deposit(payer, BALANCE - CREDIT).unwrap();
        setup.tick();
        Batch::new(instance, setup.ledger())
    }
}

// Local snapshot of a live, already opted-in custody vault after the funding
// batch. Run the emitted enqueue handler. Read the commitment from the vault
// separately from the message and header in the newly created record PDA.
fn enqueue(wallet: &Keypair, address: Address, bump: u8, ledger: &Ledger, message: &[u8]) -> (InboxRecordV3, InboxLink) {
    let mut svm = LiteSVM::new().with_mainnet_features().with_builtins();
    svm.add_program(VAULT_PROGRAM, VAULT_ELF).unwrap();
    let payer = wallet.pubkey().to_bytes();
    svm.airdrop(&wallet.pubkey(), 1_000_000_000).unwrap();
    let prior = vault::VaultV3 {
        authority: payer, namespace: NAMESPACE, decider_program: [0xd0; 32], trampoline_program: [0xd1; 32],
        vk_hash: [1; 32], escape_vk_hash: [2; 32], committee_root: [0; 32], epoch_enc_key_hash: [0; 32],
        state_root: bytes(&ledger.root()), epoch: 0, batch_seq: 1, inbox_seq: ledger.inbox, inbox_chain: [0x25; 32],
        consumed_seq: ledger.inbox, last_l1_ref_slot: 1, last_settle_slot: 1, lag_slots: 50,
        allow_forced_public_tx: true, force_window: 100, wind_slots: 300, sol_reserve: ledger.vault,
        bump, frozen: false, last_inbox_progress_slot: 1, forced_fee: 0, seal_window_log2: 0,
    };
    let balance = svm.minimum_balance_for_rent_exemption(vault::VAULT_V3_LEN) + prior.sol_reserve;
    svm.set_account(address, Account {
        lamports: balance, data: prior.to_bytes().to_vec(), owner: VAULT_PROGRAM, executable: false, rent_epoch: u64::MAX,
    }).unwrap();
    svm.warp_to_slot(4);
    let entry = Address::find_program_address(&[
        vault::INBOX_V3_SEED, address.as_ref(), &prior.inbox_seq.to_le_bytes(),
    ], &VAULT_PROGRAM).0;
    let accounts = vault::enqueue_sol_v3_accounts(payer, address.to_bytes(), entry.to_bytes(), [0; 32]);
    let post = Ix {
        program_id: VAULT_PROGRAM,
        accounts: accounts.map(|m| AccountMeta {
            pubkey: m.pubkey.into(), is_signer: m.is_signer, is_writable: m.is_writable,
        }).into(),
        data: vault::encode_enqueue_v3(&[0; 32], CREDIT, &[0x33; 32], &payer, vault::INBOX_KIND_FORCED_PUBLIC_TX, 0, message),
    };
    let config = v1::TransactionConfig::empty().with_compute_unit_limit(1_400_000).with_loaded_accounts_data_size_limit(64 << 20);
    let m = v1::Message::try_compile_with_config(&wallet.pubkey(), &[post], svm.latest_blockhash(), config).unwrap();
    svm.send_transaction(VersionedTransaction::try_new(VersionedMessage::V1(m), &[wallet]).unwrap()).unwrap();
    let vault_account = svm.get_account(&address).unwrap();
    let record_account = svm.get_account(&entry).unwrap();
    assert_eq!(vault_account.owner, VAULT_PROGRAM);
    assert_eq!(record_account.owner, VAULT_PROGRAM);
    let next = vault::VaultV3::from_bytes(&vault_account.data).unwrap();
    let (record, payload) = InboxRecordV3::from_account_bytes(&record_account.data).unwrap();
    assert_eq!(payload, message);
    assert_eq!((record.seq, record.posted_slot, record.amount), (2, 4, CREDIT));
    assert_eq!(next.inbox_seq, prior.inbox_seq + 1);
    assert_eq!(vault_account.lamports, balance + CREDIT);
    assert_eq!(next.sol_reserve, prior.sol_reserve + CREDIT);
    let link = InboxLink { vault: address.to_bytes(), prev: prior.inbox_chain, next: next.inbox_chain, l1_ref_slot: 9 };
    (record, link)
}
