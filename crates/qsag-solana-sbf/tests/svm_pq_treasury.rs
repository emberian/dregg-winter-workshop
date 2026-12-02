//! End-to-end SBF execution. Run cargo-build-sbf before this test, or set QSAG_TREASURY_SO.
#[allow(dead_code)]
#[path = "../src/wire.rs"]
mod wire;
use litesvm::{
    LiteSVM,
    types::{TransactionMetadata, TransactionResult},
};
use qsag_accel::CpuReferenceBackend;
use qsag_core::{belt_latch::BeltLatchFixedState, poseidon2_mpc::HEM_JORTS_PK_BYTES};
use qsag_fts::{FrontierDpTable, FrontierFtsProfile, FrontierFtsSigningKey, FsWalFtsEpochLatch};
use qsag_quorum::hem_quorum::HemDynamicShamirQuorum;
use solana_address::Address;
use solana_compute_budget_interface::ComputeBudgetInstruction;
use solana_instruction::{AccountMeta, Instruction};
use solana_instruction_error::InstructionError;
use solana_keypair::Keypair;
use solana_signer::Signer;
use solana_transaction::Transaction;
use solana_transaction_error::TransactionError;
use std::{path::PathBuf, sync::OnceLock};
use wire::*;

const LIMIT: u32 = 1_400_000;
const GENESIS: [u8; 32] = [17; 32];
const PROGRAM: Address = Address::new_from_array([91; 32]);
const SYSTEM: Address = Address::new_from_array([0; 32]);
const AMOUNTS: [u64; 2] = [12_000_000, 23_000_000];

fn payer() -> Keypair {
    Keypair::new_from_array([23; 32])
}
fn vault() -> Address {
    Address::find_program_address(&[VAULT_SEED, payer().pubkey().as_ref(), &GENESIS], &PROGRAM).0
}
fn recipient(index: usize) -> Address {
    Address::new_from_array([80 + index as u8; 32])
}

struct Fixture {
    committee: [u8; HEM_JORTS_PK_BYTES],
    spends: Vec<Vec<u8>>,
}
fn fixture() -> &'static Fixture {
    static FIXTURE: OnceLock<Fixture> = OnceLock::new();
    FIXTURE.get_or_init(|| {
        let vault = vault();
        let domain = migration_domain(&GENESIS, PROGRAM.as_array(), vault.as_array());
        let mut quorum = HemDynamicShamirQuorum::stage([42; 32], 2, 3, 2).unwrap();
        let committee = quorum.public_key().to_bytes();
        let profile = FrontierFtsProfile::Compact1122;
        let table = FrontierDpTable::build(profile);
        let journals = tempfile::tempdir().unwrap();
        let spends = AMOUNTS
            .iter()
            .enumerate()
            .map(|(i, amount)| {
                let mut key = FrontierFtsSigningKey::keygen(
                    profile,
                    [1 + i as u8; 32],
                    [11 + i as u8; 32],
                    [4; 32],
                    true,
                    &CpuReferenceBackend::new(),
                );
                let wal = FsWalFtsEpochLatch::create(
                    journals.path().join(i.to_string()),
                    key.wal_key(),
                    [37; 32],
                )
                .unwrap();
                key = key.attach_wal(Box::new(wal)).unwrap();
                let mut bytes = amount.to_le_bytes().to_vec();
                bytes.extend(key.pk.pk_seed);
                bytes.extend(&key.pk.root);
                let msg = spend_digest(
                    &domain,
                    vault.as_array(),
                    &committee,
                    recipient(i).as_array(),
                    i as u32,
                    bytes.as_slice().try_into().unwrap(),
                );
                let signers = [i, i + 1];
                let (leaf, jorts) = quorum.sign_quorum(&signers, &[0, 1, 2], &msg).unwrap();
                assert_eq!(leaf, i as u64);
                bytes.extend(jorts.to_bytes());
                bytes.extend(key.sign(&table, &msg, &[93; 32]).unwrap().to_bytes(profile));
                assert_eq!(bytes.len(), PAYLOAD_BYTES);
                bytes
            })
            .collect();
        Fixture { committee, spends }
    })
}

fn rw(key: Address) -> AccountMeta {
    AccountMeta::new(key, false)
}
fn ro(key: Address) -> AccountMeta {
    AccountMeta::new_readonly(key, false)
}

#[derive(Default)]
struct Bench {
    cu: Vec<u64>,
    fees: u64,
    packets: Vec<usize>,
}
impl Bench {
    fn report(&self, name: &str) {
        println!(
            "{name:<18} {:3} tx  {:9} CU total  {:7}..{:7} CU/tx  {:6} lamports  {}..{} B/tx",
            self.cu.len(),
            self.cu.iter().sum::<u64>(),
            self.cu.iter().min().unwrap(),
            self.cu.iter().max().unwrap(),
            self.fees,
            self.packets.iter().min().unwrap(),
            self.packets.iter().max().unwrap()
        );
    }
}
struct Treasury {
    svm: LiteSVM,
    writer: Keypair,
    stage: Address,
    bench: Bench,
}

impl Treasury {
    fn new(committee: &[u8; HEM_JORTS_PK_BYTES]) -> Self {
        Self::with_funding(committee, 100_000_000)
    }

    fn with_funding(committee: &[u8; HEM_JORTS_PK_BYTES], funding: u64) -> Self {
        let mut svm = LiteSVM::new();
        let path = std::env::var_os("QSAG_TREASURY_SO")
            .map(PathBuf::from)
            .unwrap_or_else(|| {
                PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("target/deploy/qsag_solana_sbf.so")
            });
        svm.add_program_from_file(PROGRAM, &path)
            .unwrap_or_else(|e| panic!("load {}: {e}", path.display()));
        let writer = payer();
        let stage = stage_for(writer.pubkey());
        svm.airdrop(&writer.pubkey(), 2_000_000_000).unwrap();
        let mut t = Self {
            svm,
            writer,
            stage,
            bench: Bench::default(),
        };
        let mut init = vec![INIT_PQ_TREASURY];
        init.extend(GENESIS);
        init.extend(committee);
        t.send(vec![t.signer(), rw(vault()), ro(SYSTEM)], init)
            .unwrap();
        t.bench.report("init treasury");
        t.bench = Bench::default();
        // An ordinary system transfer funds the new program-owned PDA.
        t.svm.airdrop(&vault(), funding).unwrap();
        t
    }
    fn signer(&self) -> AccountMeta {
        AccountMeta::new(self.writer.pubkey(), true)
    }
    fn send(&mut self, accounts: Vec<AccountMeta>, data: Vec<u8>) -> TransactionResult {
        let budget = ComputeBudgetInstruction::set_compute_unit_limit(LIMIT);
        let ix = Instruction {
            program_id: PROGRAM,
            accounts,
            data,
        };
        self.svm.expire_blockhash();
        let tx = Transaction::new_signed_with_payer(
            &[budget, ix],
            Some(&self.writer.pubkey()),
            &[&self.writer],
            self.svm.latest_blockhash(),
        );
        let packet = wincode::serialize(&tx).unwrap().len();
        assert!(packet <= 1232, "{packet} B transaction");
        let res = self.svm.send_transaction(tx);
        if let Ok(meta) = &res {
            assert!(meta.compute_units_consumed <= u64::from(LIMIT));
            self.bench.cu.push(meta.compute_units_consumed);
            self.bench.fees += meta.fee;
            self.bench.packets.push(packet);
        }
        res
    }
    fn open(&mut self, to: Address) {
        let mut ix = vec![OPEN_PQ_STAGE];
        ix.extend(to.as_ref());
        self.send(
            vec![self.signer(), ro(vault()), rw(self.stage), ro(SYSTEM)],
            ix,
        )
        .unwrap();
    }
    fn append(&mut self, offset: usize, chunk: &[u8]) -> TransactionResult {
        let mut ix = vec![STAGE_PQ_PAYLOAD_CHUNK];
        ix.extend((offset as u16).to_le_bytes());
        ix.extend(chunk);
        self.send(vec![self.signer(), rw(self.stage)], ix)
    }
    fn upload(&mut self, to: Address, payload: &[u8]) {
        self.open(to);
        for (i, chunk) in payload.chunks(MAX_CHUNK).enumerate() {
            self.append(i * MAX_CHUNK, chunk).unwrap();
        }
        assert_eq!(self.phase(), JORTS_INIT);
    }
    fn phase(&self) -> u8 {
        self.svm.get_account(&self.stage).unwrap().data[PHASE]
    }
    fn step(&mut self, to: Address) -> TransactionResult {
        let vault_meta = if self.phase() == SETTLE {
            rw(vault())
        } else {
            ro(vault())
        };
        let recipient_meta = if self.phase() == SETTLE {
            rw(to)
        } else {
            ro(to)
        };
        self.send(
            vec![
                vault_meta,
                rw(self.stage),
                recipient_meta,
                rw(self.writer.pubkey()),
            ],
            vec![VERIFY_AND_AUTHORIZE_SPEND, 32],
        )
    }
    fn advance_to(
        &mut self,
        to: Address,
        phase: u8,
    ) -> Result<(), litesvm::types::FailedTransactionMetadata> {
        for _ in 0..300 {
            if self.phase() == phase {
                return Ok(());
            }
            self.step(to)?;
        }
        panic!("phase {phase} not reached");
    }
    fn next_leaf(&self) -> u64 {
        let v = self.svm.get_account(&vault()).unwrap().data;
        let n = u16::from_le_bytes(v[LATCH_LEN..LATCH].try_into().unwrap()) as usize;
        BeltLatchFixedState::decode_exact(&v[LATCH..LATCH + n])
            .unwrap()
            .next_epoch
    }
    fn balance(&self, addr: Address) -> u64 {
        self.svm.get_balance(&addr).unwrap_or(0)
    }
    fn cancel(&mut self) -> TransactionMetadata {
        self.send(vec![self.signer(), rw(self.stage)], vec![CLOSE_PQ_STAGE])
            .unwrap()
    }
}
fn stage_for(writer: Address) -> Address {
    Address::find_program_address(&[STAGE_SEED, vault().as_ref(), writer.as_ref()], &PROGRAM).0
}
fn custom(e: litesvm::types::FailedTransactionMetadata, code: u32) {
    assert_eq!(
        e.err,
        TransactionError::InstructionError(1, InstructionError::Custom(code)),
        "{e:?}"
    );
}

#[test]
fn two_consecutive_reusable_spends() {
    let f = fixture();
    let mut t = Treasury::new(&f.committee);
    for (i, &amount) in AMOUNTS.iter().enumerate() {
        let to = recipient(i);
        let initial_vault = t.balance(vault());
        let initial_writer = t.balance(t.writer.pubkey());
        let mut total = Bench::default();
        t.upload(to, &f.spends[i]);
        let rent = t.balance(t.stage);
        assert_eq!(rent, t.svm.minimum_balance_for_rent_exemption(STAGE_BYTES));
        println!(
            "staging rent {rent}, treasury rent {}",
            t.svm.minimum_balance_for_rent_exemption(VAULT_BYTES)
        );
        for (label, next) in [
            ("open + append", JORTS_INIT),
            ("Jorts init", JORTS_STEP),
            ("Jorts steps", COMPACT_INIT),
            ("Compact init", COMPACT_STEP),
            ("Compact steps", SETTLE),
        ] {
            t.advance_to(to, next).unwrap();
            t.bench.report(label);
            total.cu.append(&mut t.bench.cu);
            total.packets.append(&mut t.bench.packets);
            total.fees += std::mem::take(&mut t.bench.fees);
        }
        assert_eq!(t.balance(vault()), initial_vault);
        assert_eq!(t.balance(to), 0);
        assert_eq!(t.next_leaf(), i as u64);
        t.step(to).unwrap();
        t.bench.report("settle and close");
        total.cu.append(&mut t.bench.cu);
        total.packets.append(&mut t.bench.packets);
        total.fees += std::mem::take(&mut t.bench.fees);
        total.report(&format!("spend {i}"));
        assert_eq!(t.next_leaf(), i as u64 + 1);
        assert_eq!(t.balance(vault()), initial_vault - amount);
        assert_eq!(t.balance(to), amount);
        assert!(t.svm.get_account(&t.stage).is_none());
        assert_eq!(t.balance(t.writer.pubkey()), initial_writer - total.fees);
    }
}

#[test]
fn rejects_reused_beltlatch_leaf_index() {
    let f = fixture();
    let mut t = Treasury::new(&f.committee);
    let to = recipient(0);
    t.upload(to, &f.spends[0]);
    t.advance_to(to, SETTLE).unwrap();
    // A second relayer verifies the same authentic approval before the first relayer settles.
    let other = Keypair::new_from_array([77; 32]);
    t.svm.airdrop(&other.pubkey(), 100_000_000).unwrap();
    let first = std::mem::replace(&mut t.writer, other);
    t.stage = stage_for(t.writer.pubkey());
    t.upload(to, &f.spends[0]);
    t.advance_to(to, SETTLE).unwrap();
    t.step(to).unwrap();
    let paid = t.balance(vault());
    t.writer = first;
    t.stage = stage_for(t.writer.pubkey());
    custom(t.step(to).unwrap_err(), ERR_LEAF);
    assert_eq!(t.phase(), SETTLE);
    t.cancel();
    t.upload(to, &f.spends[0]);
    custom(t.step(to).unwrap_err(), ERR_LEAF);
    assert_eq!(t.balance(vault()), paid);
    assert_eq!(t.balance(to), AMOUNTS[0]);
    assert_eq!(t.next_leaf(), 1);
}

#[test]
fn rejects_flipped_compact1122_signature_byte() {
    let f = fixture();
    let mut t = Treasury::new(&f.committee);
    let start = t.balance(vault());
    let mut bad = f.spends[0].clone();
    *bad.last_mut().unwrap() ^= 1;
    t.upload(recipient(0), &bad);
    custom(t.advance_to(recipient(0), SETTLE).unwrap_err(), ERR_COMPACT);
    assert_eq!(t.phase(), COMPACT_STEP);
    assert_eq!(t.next_leaf(), 0);
    assert_eq!(t.balance(vault()), start);
    assert_eq!(t.balance(recipient(0)), 0);
}

#[test]
fn rejects_wrong_quorum_root_or_spend_message() {
    let f = fixture();
    for wrong_root in [true, false] {
        let mut pk = f.committee;
        let mut bytes = f.spends[0].clone();
        if wrong_root {
            pk[33] ^= 1;
        } else {
            bytes[0] ^= 1;
        }
        let mut t = Treasury::new(&pk);
        let start = t.balance(vault());
        t.upload(recipient(0), &bytes);
        custom(t.advance_to(recipient(0), SETTLE).unwrap_err(), ERR_JORTS);
        assert_eq!(t.next_leaf(), 0);
        assert_eq!(t.balance(vault()), start);
        assert_eq!(t.balance(recipient(0)), 0);
    }
}

#[test]
fn rejects_post_freeze_staging_buffer_mutation() {
    let f = fixture();
    let mut t = Treasury::new(&f.committee);
    t.upload(recipient(0), &f.spends[0]);
    t.step(recipient(0)).unwrap();
    let before = t.svm.get_account(&t.stage).unwrap();
    custom(t.append(0, &[0xff]).unwrap_err(), ERR_FROZEN);
    assert_eq!(t.svm.get_account(&t.stage).unwrap(), before);
    let balance = t.balance(t.writer.pubkey());
    let fee = t.cancel().fee;
    assert_eq!(
        t.balance(t.writer.pubkey()),
        balance + before.lamports - fee
    );
    assert!(t.svm.get_account(&t.stage).is_none());
    assert_eq!(t.next_leaf(), 0);
}

#[test]
fn settlement_checks_accounts_and_preserves_vault_rent() {
    let f = fixture();
    let amount = AMOUNTS[0];
    let mut t = Treasury::with_funding(&f.committee, amount - 1);
    let to = recipient(0);
    t.upload(to, &f.spends[0]);
    t.advance_to(to, SETTLE).unwrap();
    let stage = t.svm.get_account(&t.stage).unwrap();
    let vault_before = t.svm.get_account(&vault()).unwrap();
    let writer = t.writer.pubkey();
    for (dest, refund) in [(recipient(1), writer), (to, recipient(1))] {
        let err = t
            .send(
                vec![rw(vault()), rw(t.stage), rw(dest), rw(refund)],
                vec![VERIFY_AND_AUTHORIZE_SPEND, 32],
            )
            .unwrap_err();
        assert_eq!(
            err.err,
            TransactionError::InstructionError(1, InstructionError::InvalidAccountData)
        );
    }
    assert_eq!(
        t.step(to).unwrap_err().err,
        TransactionError::InstructionError(1, InstructionError::InsufficientFunds)
    );
    assert_eq!(t.svm.get_account(&vault()).unwrap(), vault_before);
    assert_eq!(t.svm.get_account(&t.stage).unwrap(), stage);
    t.svm.airdrop(&vault(), 1).unwrap();
    t.step(to).unwrap();
    assert_eq!(t.balance(to), amount);
    assert_eq!(
        t.balance(vault()),
        t.svm.minimum_balance_for_rent_exemption(VAULT_BYTES)
    );
    assert_eq!(t.next_leaf(), 1);
}

#[test]
fn rejects_invalid_jorts_authentication_path() {
    let f = fixture();
    let mut t = Treasury::new(&f.committee);
    let to = recipient(0);
    let mut bytes = f.spends[0].clone();
    bytes[COMPACT - 32] ^= 1;
    t.upload(to, &bytes);
    t.step(to).unwrap();
    custom(t.advance_to(to, COMPACT_INIT).unwrap_err(), ERR_JORTS);
    assert_eq!(t.phase(), JORTS_STEP);
    assert_eq!(t.next_leaf(), 0);
    assert_eq!(t.balance(to), 0);
}
