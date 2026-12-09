//! End-to-end LiteSVM (Agave 4.3.2) SBF execution & tamper suite for `qsag-solana-sbf`.
//! Run `cargo-build-sbf -- --locked --ignore-rust-version` before this test, or set `QSAG_TREASURY_SO`.
#[allow(dead_code)]
#[path = "../src/wire.rs"]
mod wire;

use litesvm::{
    LiteSVM,
    types::{FailedTransactionMetadata, TransactionMetadata, TransactionResult},
};
use qsag_core::{
    belt_latch::{BeltLatchFixedState, MemoryWal},
    jorts_keccak::{
        EV80_N, HostKeccak256, JortsKeccakProfile, JortsKeccakRssSigner, JortsKeccakShamirQuorum,
        STD128_N, WotsGuardStd128Key, jorts_keccak_keygen_mpc,
    },
    keccak_mpc::run_dealerless_rss_dkg_2of3,
    preprocessing::PartyPrivateRng,
    rss256::Rss256Engine,
};
use solana_account::Account;
use solana_address::Address;
use solana_address_lookup_table_interface::{
    program as lookup_table_program,
    state::{AddressLookupTable, LookupTableMeta},
};
use solana_instruction::{AccountMeta, Instruction};
use solana_instruction_error::InstructionError;
use solana_keypair::Keypair;
use solana_message::{AddressLookupTableAccount, VersionedMessage, v0};
use solana_signer::Signer;
use solana_transaction::{Transaction, versioned::VersionedTransaction};
use solana_transaction_error::TransactionError;
use std::{borrow::Cow, path::PathBuf};
use wire::*;

const PROGRAM: Address = Address::new_from_array([91; 32]);
const SYSTEM: Address = Address::new_from_array([0; 32]);
const AMOUNTS: [u64; 2] = [12_000_000, 23_000_000];

fn payer() -> Keypair {
    Keypair::new_from_array([23; 32])
}

fn vault_for(genesis: &[u8; 32]) -> Address {
    Address::find_program_address(&[VAULT_SEED, payer().pubkey().as_ref(), genesis], &PROGRAM).0
}

fn stage_for(vault: Address, writer: Address) -> Address {
    Address::find_program_address(&[STAGE_SEED, vault.as_ref(), writer.as_ref()], &PROGRAM).0
}

fn recipient(index: usize) -> Address {
    Address::new_from_array([80 + index as u8; 32])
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
            "{name:<26} {:2} tx  {:7} CU total  {:6}..{:6} CU/tx  {:6} lamports  {}..{} B/tx",
            self.cu.len(),
            self.cu.iter().sum::<u64>(),
            self.cu.iter().min().copied().unwrap_or(0),
            self.cu.iter().max().copied().unwrap_or(0),
            self.fees,
            self.packets.iter().min().copied().unwrap_or(0),
            self.packets.iter().max().copied().unwrap_or(0)
        );
    }

    fn total_cu(&self) -> u64 {
        self.cu.iter().sum()
    }
}

struct Treasury {
    svm: LiteSVM,
    writer: Keypair,
    genesis: [u8; 32],
    vault: Address,
    stage: Address,
    bench: Bench,
}

impl Treasury {
    fn new(genesis: [u8; 32], profile: u8, pk_bytes: &[u8], funding: u64) -> Self {
        let mut svm = LiteSVM::new();
        let path = std::env::var_os("QSAG_TREASURY_SO")
            .map(PathBuf::from)
            .unwrap_or_else(|| {
                PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("target/deploy/qsag_solana_sbf.so")
            });
        svm.add_program_from_file(PROGRAM, &path)
            .unwrap_or_else(|e| panic!("load {}: {e}", path.display()));
        let writer = payer();
        let vault = vault_for(&genesis);
        let stage = stage_for(vault, writer.pubkey());
        svm.airdrop(&writer.pubkey(), 2_000_000_000).unwrap();
        let mut t = Self {
            svm,
            writer,
            genesis,
            vault,
            stage,
            bench: Bench::default(),
        };
        let mut init = vec![INIT_PQ_TREASURY];
        init.extend(genesis);
        init.push(profile);
        init.extend(pk_bytes);
        t.send(vec![t.signer(), rw(vault), ro(SYSTEM)], init)
            .unwrap();
        t.bench.report("init treasury");
        t.bench = Bench::default();
        t.svm.airdrop(&vault, funding).unwrap();
        t
    }

    fn signer(&self) -> AccountMeta {
        AccountMeta::new(self.writer.pubkey(), true)
    }

    /// Sends a transaction with Solana's default per-instruction 200,000 CU budget.
    fn send_ixs(&mut self, ixs: &[Instruction]) -> TransactionResult {
        self.svm.expire_blockhash();
        let tx = Transaction::new_signed_with_payer(
            ixs,
            Some(&self.writer.pubkey()),
            &[&self.writer],
            self.svm.latest_blockhash(),
        );
        let packet = wincode::serialize(&tx).unwrap().len();
        assert!(packet <= 1232, "{packet} B transaction exceeds 1,232 B MTU");
        let res = self.svm.send_transaction(tx);
        if let Ok(meta) = &res {
            self.bench.cu.push(meta.compute_units_consumed);
            self.bench.fees += meta.fee;
            self.bench.packets.push(packet);
        }
        res
    }

    /// Sends the same atomic instruction list as a v0 transaction when its PQ signature and
    /// account list exceed legacy MTU. Every lookup address is active from slot zero.
    fn send_ixs_with_alt(&mut self, ixs: &[Instruction]) -> TransactionResult {
        let mut addresses = Vec::new();
        for address in ixs.iter().flat_map(|ix| {
            std::iter::once(&ix.program_id).chain(ix.accounts.iter().map(|meta| &meta.pubkey))
        }) {
            if !addresses.contains(address) {
                addresses.push(*address);
            }
        }
        let table_key = Address::new_unique();
        let table = AddressLookupTable {
            meta: LookupTableMeta {
                last_extended_slot_start_index: u8::try_from(addresses.len()).unwrap(),
                ..LookupTableMeta::default()
            },
            addresses: Cow::Owned(addresses.clone()),
        };
        self.svm
            .set_account(
                table_key,
                Account {
                    lamports: 1,
                    data: table.serialize_for_tests().unwrap(),
                    owner: lookup_table_program::id(),
                    executable: false,
                    ..Account::default()
                },
            )
            .unwrap();
        self.svm.expire_blockhash();
        let message = v0::Message::try_compile(
            &self.writer.pubkey(),
            ixs,
            &[AddressLookupTableAccount { key: table_key, addresses }],
            self.svm.latest_blockhash(),
        )
        .unwrap();
        let tx = VersionedTransaction::try_new(VersionedMessage::V0(message), &[&self.writer]).unwrap();
        let packet = wincode::serialize(&tx).unwrap().len();
        assert!(packet <= 1232, "{packet} B v0 transaction exceeds 1,232 B MTU");
        let res = self.svm.send_transaction(tx);
        if let Ok(meta) = &res {
            self.bench.cu.push(meta.compute_units_consumed);
            self.bench.fees += meta.fee;
            self.bench.packets.push(packet);
        }
        res
    }

    fn send(&mut self, accounts: Vec<AccountMeta>, data: Vec<u8>) -> TransactionResult {
        self.send_ixs(&[Instruction {
            program_id: PROGRAM,
            accounts,
            data,
        }])
    }

    fn spend_atomic_1tx(&mut self, to: Address, amount: u64, sig: &[u8]) -> TransactionResult {
        let mut ix = Vec::with_capacity(1 + 8 + sig.len());
        ix.push(SPEND_ATOMIC_1TX);
        ix.extend(amount.to_le_bytes());
        ix.extend(sig);
        self.send(vec![rw(self.vault), rw(to)], ix)
    }

    fn pool_spend_ix(
        &self,
        to: Address,
        pool_id: &[u8; 32],
        id_leaf: &[u8; 32],
        amount: u64,
        sig: &[u8],
    ) -> Instruction {
        let mut data = Vec::with_capacity(1 + POOL_BINDING_BYTES + 8 + sig.len());
        data.push(SPEND_ATOMIC_1TX_POOL);
        data.extend_from_slice(pool_id);
        data.extend_from_slice(id_leaf);
        data.extend_from_slice(&amount.to_le_bytes());
        data.extend_from_slice(sig);
        Instruction {
            program_id: PROGRAM,
            accounts: vec![
                rw(self.vault),
                rw(to),
                ro(pinocchio::sysvars::instructions::INSTRUCTIONS_ID),
            ],
            data,
        }
    }

    fn open(&mut self, to: Address) {
        let mut ix = vec![OPEN_PQ_STAGE];
        ix.extend(to.as_ref());
        self.send(
            vec![self.signer(), ro(self.vault), rw(self.stage), ro(SYSTEM)],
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
        assert_eq!(self.stage_phase(), FROZEN);
    }

    fn settle_std128(&mut self, to: Address) -> TransactionResult {
        self.send(
            vec![
                rw(self.vault),
                rw(self.stage),
                rw(to),
                rw(self.writer.pubkey()),
            ],
            vec![VERIFY_AND_SETTLE_STD128],
        )
    }

    fn cancel(&mut self) -> TransactionMetadata {
        self.send(vec![self.signer(), rw(self.stage)], vec![CLOSE_PQ_STAGE])
            .unwrap()
    }

    fn stage_phase(&self) -> u8 {
        self.svm.get_account(&self.stage).unwrap().data[STAGE_PHASE]
    }

    fn next_leaf(&self) -> u64 {
        let v = self.svm.get_account(&self.vault).unwrap().data;
        let n = u16::from_le_bytes(v[LATCH_LEN..LATCH].try_into().unwrap()) as usize;
        BeltLatchFixedState::decode_exact(&v[LATCH..LATCH + n])
            .unwrap()
            .next_epoch
    }

    fn balance(&self, addr: Address) -> u64 {
        self.svm.get_balance(&addr).unwrap_or(0)
    }

    fn domain(&self) -> [u8; 32] {
        migration_domain(&self.genesis, PROGRAM.as_array(), self.vault.as_array())
    }
}

fn custom(e: FailedTransactionMetadata, code: u32) {
    assert_eq!(
        e.err,
        TransactionError::InstructionError(0, InstructionError::Custom(code)),
        "{e:?}"
    );
}

fn make_rss_engine(tag: u8) -> Rss256Engine {
    let sid = [tag; 32];
    let mut rngs: [PartyPrivateRng; 3] = core::array::from_fn(|p| {
        PartyPrivateRng::from_seed([tag ^ ((p as u8) << 4); 32], b"solana-sbf")
    });
    let (keys, _) = run_dealerless_rss_dkg_2of3(sid, 32, &mut rngs).unwrap();
    Rss256Engine::new(sid, keys, rngs).unwrap()
}

fn build_std128_payload(
    domain: &[u8; 32],
    vault: Address,
    pk_seed: &[u8; STD128_N],
    pk_root: &[u8; STD128_N],
    to: Address,
    amount: u64,
    leaf: u32,
    guard_seed: [u8; 32],
    sign_jorts: impl FnOnce(&[u8; 32]) -> Vec<u8>,
) -> Vec<u8> {
    let mut guard = WotsGuardStd128Key::keygen(guard_seed, [0xA0 ^ (leaf as u8); 32]);
    let g_seed: [u8; STD128_N] = guard.pk.pk_seed.as_slice().try_into().unwrap();
    let g_root: [u8; STD128_N] = guard.pk.pk_root.as_slice().try_into().unwrap();
    let digest = spend_digest_std128(
        domain,
        vault.as_array(),
        pk_seed,
        pk_root,
        to.as_array(),
        amount,
        leaf,
        &g_seed,
        &g_root,
    );
    let jorts_raw = sign_jorts(&digest);
    let guard_raw = guard
        .sign_once(&digest, [0x55 ^ (leaf as u8); 32])
        .unwrap()
        .to_bytes();
    let mut payload = Vec::with_capacity(PAYLOAD_BYTES);
    payload.extend(amount.to_le_bytes());
    payload.extend(g_seed);
    payload.extend(g_root);
    payload.extend(jorts_raw);
    payload.extend(guard_raw);
    assert_eq!(payload.len(), PAYLOAD_BYTES);
    payload
}

#[test]
fn everyday80_1tx_two_consecutive_reusable_spends_rss256_mode3b() {
    let genesis = [17u8; 32];
    let mut engine = make_rss_engine(0x31);
    let key = jorts_keccak_keygen_mpc(&mut engine, JortsKeccakProfile::Ev80_1TX, 2).unwrap();
    let pk_bytes = key.pk.to_bytes();
    let pk_seed = key.pk.pk_seed.clone();
    let pk_root = key.pk.pk_root.clone();
    let wals = [MemoryWal::new(), MemoryWal::new(), MemoryWal::new()];
    let mut signer = JortsKeccakRssSigner::new(key, wals, engine.keys()).unwrap();
    // Pre-stage leaves 0..2 in Mode 3B rolling window (zero online MPC gates!).
    signer.stage_window(&mut engine, 0, 2).unwrap();

    let mut t = Treasury::new(genesis, VAULT_PROFILE_EV80_1TX, &pk_bytes, 100_000_000);
    let domain = t.domain();
    println!(
        "Ev80-1TX vault rent {} (0 staging PDA, 0 staging rent!)",
        t.svm.minimum_balance_for_rent_exemption(VAULT_BYTES)
    );

    for (i, &amount) in AMOUNTS.iter().enumerate() {
        let to = recipient(i);
        let initial_vault = t.balance(t.vault);
        let initial_writer = t.balance(t.writer.pubkey());
        let digest = spend_digest_1tx(
            &domain,
            t.vault.as_array(),
            VAULT_PROFILE_EV80_1TX,
            &pk_seed,
            &pk_root,
            to.as_array(),
            amount,
            i as u32,
        );
        let sig = signer.sign_mode3b(&mut engine, i as u64, &digest).unwrap();
        let raw = sig.to_bytes();
        t.bench = Bench::default();
        t.spend_atomic_1tx(to, amount, &raw).unwrap();
        t.bench.report(&format!("Ev80-1TX RSS spend {i}"));
        assert_eq!(t.bench.cu.len(), 1);
        assert!(
            t.bench.total_cu() < 95_000,
            "Ev80-1TX exceeded 95k CU: {}",
            t.bench.total_cu()
        );
        assert!(t.bench.packets[0] <= 1232);
        assert_eq!(t.bench.fees, 5_000);
        assert_eq!(t.next_leaf(), i as u64 + 1);
        assert_eq!(t.balance(t.vault), initial_vault - amount);
        assert_eq!(t.balance(to), amount);
        assert_eq!(t.balance(t.writer.pubkey()), initial_writer - 5_000);
    }
}

#[test]
fn pool_spend_requires_exact_trailing_deposit_and_never_burns_leaf_alone() {
    let genesis = [18u8; 32];
    let mut q =
        JortsKeccakShamirQuorum::stage(JortsKeccakProfile::Ev80_1TX, [44; 32], 2, 3, 2).unwrap();
    let pk_bytes = q.public_key().to_bytes();
    let pk_seed = q.public_key().pk_seed.clone();
    let pk_root = q.public_key().pk_root.clone();
    let amount = AMOUNTS[0];
    let pool_id = [0x33u8; 32];
    let id_leaf = [0x44u8; 32];
    let to = recipient(9);
    let mut t = Treasury::new(genesis, VAULT_PROFILE_EV80_1TX, &pk_bytes, 100_000_000);
    let domain = t.domain();
    let mut binding = [0u8; POOL_BINDING_BYTES];
    binding[..32].copy_from_slice(&pool_id);
    binding[32..].copy_from_slice(&id_leaf);
    let digest = pool_spend_digest_1tx_with(
        &HostKeccak256,
        &domain,
        t.vault.as_array(),
        VAULT_PROFILE_EV80_1TX,
        &pk_seed,
        &pk_root,
        &binding,
        to.as_array(),
        amount,
        0,
    );
    let (leaf, sig) = q.sign_quorum(&[0, 1], &[0, 1, 2], &digest).unwrap();
    assert_eq!(leaf, 0);
    let spend = t.pool_spend_ix(to, &pool_id, &id_leaf, amount, &sig.to_bytes());
    let initial_vault = t.balance(t.vault);

    // The mempool-copy attack: even with the instructions sysvar present, a standalone authentic
    // spend has no following deposit and must fail before consuming its one-time leaf.
    custom(t.send_ixs(&[spend.clone()]).unwrap_err(), ERR_POOL_DEPOSIT);

    let sysvar = pinocchio::sysvars::instructions::INSTRUCTIONS_ID;
    let pool = Address::find_program_address(&[b"anonpool", &pool_id], &SYSTEM).0;
    let mut deposit_data = vec![18, 1];
    deposit_data.extend_from_slice(&id_leaf);
    let matching = Instruction {
        program_id: SYSTEM,
        accounts: vec![rw(pool), rw(to), ro(t.vault), ro(PROGRAM), ro(sysvar)],
        data: deposit_data,
    };

    // A trailing instruction for another leaf is still the spend's fault (instruction 0), not the
    // trailing program's. This proves the payload binding is checked rather than merely its presence.
    let mut wrong_leaf = matching.clone();
    wrong_leaf.data[2] ^= 1;
    custom(
        t.send_ixs_with_alt(&[spend.clone(), wrong_leaf]).unwrap_err(),
        ERR_POOL_DEPOSIT,
    );

    // Positive control for the forward guard: the exact matching instruction reaches instruction
    // 1 (the system program rejects its test-only payload). The whole tx then rolls back the leaf
    // latch and lamport transfer after QSAG has accepted the authentic spend. Production uses the
    // pool program that owns its vault; using its system owner here isolates QSAG's half.
    let reached_next = t.send_ixs_with_alt(&[spend, matching]).unwrap_err();
    assert!(
        matches!(&reached_next.err, TransactionError::InstructionError(1, _)),
        "exact matching deposit must get past QSAG: {reached_next:?}"
    );
    assert_eq!(t.next_leaf(), 0);
    assert_eq!(t.balance(t.vault), initial_vault);
    assert_eq!(t.balance(to), 0);
}

#[test]
fn everyday80_1tx_3of4_quorum_and_cat1_1tx_consecutive_spends() {
    // 1. Everyday80-1TX with 3-of-4 rotating signer subsets `[0,1,2]` then `[1,2,3]`.
    let genesis = [19u8; 32];
    let mut q34 =
        JortsKeccakShamirQuorum::stage(JortsKeccakProfile::Ev80_1TX, [42; 32], 3, 4, 2).unwrap();
    let pk_bytes = q34.public_key().to_bytes();
    let pk_seed = q34.public_key().pk_seed.clone();
    let pk_root = q34.public_key().pk_root.clone();
    let mut t = Treasury::new(genesis, VAULT_PROFILE_EV80_1TX, &pk_bytes, 100_000_000);
    let domain = t.domain();
    for (i, (&amount, signers)) in AMOUNTS.iter().zip([[0, 1, 2], [1, 2, 3]]).enumerate() {
        let to = recipient(i);
        let digest = spend_digest_1tx(
            &domain,
            t.vault.as_array(),
            VAULT_PROFILE_EV80_1TX,
            &pk_seed,
            &pk_root,
            to.as_array(),
            amount,
            i as u32,
        );
        let (leaf, sig) = q34.sign_quorum(&signers, &[0, 1, 2, 3], &digest).unwrap();
        assert_eq!(leaf, i as u64);
        t.bench = Bench::default();
        t.spend_atomic_1tx(to, amount, &sig.to_bytes()).unwrap();
        t.bench.report(&format!("Ev80-1TX 3-of-4 spend {i}"));
        assert_eq!(t.bench.cu.len(), 1);
        assert!(t.bench.total_cu() < 95_000);
        assert_eq!(t.next_leaf(), i as u64 + 1);
        assert_eq!(t.balance(to), amount);
    }

    // 2. Ultra-compact Cat1-1TX (`n=16, w=16, v=32, T=240, h=10`, 696 B sig).
    let genesis_c1 = [21u8; 32];
    let mut qc1 =
        JortsKeccakShamirQuorum::stage(JortsKeccakProfile::Cat1_1TX, [43; 32], 2, 3, 2).unwrap();
    let pk_c1 = qc1.public_key().to_bytes();
    let seed_c1 = qc1.public_key().pk_seed.clone();
    let root_c1 = qc1.public_key().pk_root.clone();
    let mut tc1 = Treasury::new(genesis_c1, VAULT_PROFILE_CAT1_1TX, &pk_c1, 100_000_000);
    let dom_c1 = tc1.domain();
    for (i, (&amount, signers)) in AMOUNTS.iter().zip([[0, 1], [1, 2]]).enumerate() {
        let to = recipient(i);
        let digest = spend_digest_1tx(
            &dom_c1,
            tc1.vault.as_array(),
            VAULT_PROFILE_CAT1_1TX,
            &seed_c1,
            &root_c1,
            to.as_array(),
            amount,
            i as u32,
        );
        let (leaf, sig) = qc1.sign_quorum(&signers, &[0, 1, 2], &digest).unwrap();
        assert_eq!(leaf, i as u64);
        tc1.bench = Bench::default();
        tc1.spend_atomic_1tx(to, amount, &sig.to_bytes()).unwrap();
        tc1.bench.report(&format!("Cat1-1TX 2-of-3 spend {i}"));
        assert_eq!(tc1.bench.cu.len(), 1);
        assert!(tc1.bench.total_cu() < 75_000);
        assert_eq!(tc1.next_leaf(), i as u64 + 1);
        assert_eq!(tc1.balance(to), amount);
    }
}

#[test]
fn standard128_dual_auth_two_consecutive_reusable_spends() {
    let genesis = [29u8; 32];
    let mut q =
        JortsKeccakShamirQuorum::stage(JortsKeccakProfile::Std128Jorts, [99; 32], 3, 4, 2).unwrap();
    let pk_bytes = q.public_key().to_bytes();
    let pk_seed: [u8; STD128_N] = q.public_key().pk_seed.as_slice().try_into().unwrap();
    let pk_root: [u8; STD128_N] = q.public_key().pk_root.as_slice().try_into().unwrap();
    let mut t = Treasury::new(genesis, VAULT_PROFILE_STD128, &pk_bytes, 100_000_000);
    let domain = t.domain();

    for (i, (&amount, signers)) in AMOUNTS.iter().zip([[0, 1, 2], [1, 2, 3]]).enumerate() {
        let to = recipient(i);
        let initial_vault = t.balance(t.vault);
        let initial_writer = t.balance(t.writer.pubkey());
        let payload = build_std128_payload(
            &domain,
            t.vault,
            &pk_seed,
            &pk_root,
            to,
            amount,
            i as u32,
            [70 + i as u8; 32],
            |digest| {
                let (leaf, sig) = q.sign_quorum(&signers, &[0, 1, 2, 3], digest).unwrap();
                assert_eq!(leaf, i as u64);
                sig.to_bytes()
            },
        );

        let mut total = Bench::default();
        t.bench = Bench::default();
        t.upload(to, &payload);
        let stage_rent = t.balance(t.stage);
        assert_eq!(
            stage_rent,
            t.svm.minimum_balance_for_rent_exemption(STAGE_BYTES)
        );
        println!(
            "Std128 stage rent {stage_rent} ({STAGE_BYTES} B), vault rent {} ({VAULT_BYTES} B)",
            t.svm.minimum_balance_for_rent_exemption(VAULT_BYTES)
        );
        t.bench.report(&format!("Std128 open+5chunks {i}"));
        assert_eq!(t.bench.cu.len(), 6);
        total.cu.append(&mut t.bench.cu);
        total.packets.append(&mut t.bench.packets);
        total.fees += std::mem::take(&mut t.bench.fees);

        // Single atomic verify + settle + close transaction (< 200k default CU budget!).
        t.settle_std128(to).unwrap();
        t.bench.report(&format!("Std128 verify+settle {i}"));
        assert_eq!(t.bench.cu.len(), 1);
        assert!(
            t.bench.total_cu() < 195_000,
            "Std128 verify+settle exceeded 195k CU: {}",
            t.bench.total_cu()
        );
        total.cu.append(&mut t.bench.cu);
        total.packets.append(&mut t.bench.packets);
        total.fees += std::mem::take(&mut t.bench.fees);
        total.report(&format!("Std128 TOTAL spend {i}"));

        assert_eq!(total.cu.len(), 7);
        assert_eq!(total.fees, 35_000);
        assert_eq!(t.next_leaf(), i as u64 + 1);
        assert_eq!(t.balance(t.vault), initial_vault - amount);
        assert_eq!(t.balance(to), amount);
        assert!(t.svm.get_account(&t.stage).is_none());
        assert_eq!(t.balance(t.writer.pubkey()), initial_writer - total.fees);
    }
}

#[test]
fn rejects_ev80_tamper_wrong_recipient_replay_and_rent_underflow() {
    let genesis = [33u8; 32];
    let mut q =
        JortsKeccakShamirQuorum::stage(JortsKeccakProfile::Ev80_1TX, [51; 32], 2, 3, 2).unwrap();
    let pk_bytes = q.public_key().to_bytes();
    let pk_seed = q.public_key().pk_seed.clone();
    let pk_root = q.public_key().pk_root.clone();
    let amount = AMOUNTS[0];
    let mut t = Treasury::new(genesis, VAULT_PROFILE_EV80_1TX, &pk_bytes, amount - 1);
    let domain = t.domain();
    let to = recipient(0);
    let digest = spend_digest_1tx(
        &domain,
        t.vault.as_array(),
        VAULT_PROFILE_EV80_1TX,
        &pk_seed,
        &pk_root,
        to.as_array(),
        amount,
        0,
    );
    let (_, sig) = q.sign_quorum(&[0, 1], &[0, 1, 2], &digest).unwrap();
    let raw = sig.to_bytes();

    // 1. Vault rent preservation: 1 lamport short fails with InsufficientFunds.
    assert_eq!(
        t.spend_atomic_1tx(to, amount, &raw).unwrap_err().err,
        TransactionError::InstructionError(0, InstructionError::InsufficientFunds)
    );
    t.svm.airdrop(&t.vault, 1).unwrap();

    // 2. Tampered chain byte rejected with ERR_JORTS.
    let mut bad_chain = raw.clone();
    bad_chain[8 + EV80_N] ^= 1;
    custom(
        t.spend_atomic_1tx(to, amount, &bad_chain).unwrap_err(),
        ERR_JORTS,
    );

    // 3. Tampered Merkle authentication path rejected with ERR_JORTS.
    let mut bad_auth = raw.clone();
    *bad_auth.last_mut().unwrap() ^= 1;
    custom(
        t.spend_atomic_1tx(to, amount, &bad_auth).unwrap_err(),
        ERR_JORTS,
    );

    // 4. Wrong recipient rejected with ERR_JORTS.
    custom(
        t.spend_atomic_1tx(recipient(1), amount, &raw).unwrap_err(),
        ERR_JORTS,
    );

    // 5. Wrong amount rejected with ERR_JORTS.
    custom(
        t.spend_atomic_1tx(to, amount - 1, &raw).unwrap_err(),
        ERR_JORTS,
    );
    assert_eq!(t.next_leaf(), 0);
    assert_eq!(t.balance(to), 0);

    // 6. Authentic spend succeeds atomically.
    t.spend_atomic_1tx(to, amount, &raw).unwrap();
    assert_eq!(t.next_leaf(), 1);
    assert_eq!(t.balance(to), amount);
    assert_eq!(
        t.balance(t.vault),
        t.svm.minimum_balance_for_rent_exemption(VAULT_BYTES)
    );

    // 7. Replaying the spent leaf fails immediately with ERR_LEAF.
    t.svm.airdrop(&t.vault, amount).unwrap();
    custom(t.spend_atomic_1tx(to, amount, &raw).unwrap_err(), ERR_LEAF);
    assert_eq!(t.next_leaf(), 1);
    assert_eq!(t.balance(to), amount);
}

#[test]
fn rejects_std128_unfrozen_mutation_tampered_jorts_tampered_guard_wrong_accounts_and_replay() {
    let genesis = [37u8; 32];
    let mut q =
        JortsKeccakShamirQuorum::stage(JortsKeccakProfile::Std128Jorts, [61; 32], 2, 3, 2).unwrap();
    let pk_bytes = q.public_key().to_bytes();
    let pk_seed: [u8; STD128_N] = q.public_key().pk_seed.as_slice().try_into().unwrap();
    let pk_root: [u8; STD128_N] = q.public_key().pk_root.as_slice().try_into().unwrap();
    let mut t = Treasury::new(genesis, VAULT_PROFILE_STD128, &pk_bytes, 100_000_000);
    let domain = t.domain();
    let to = recipient(0);
    let amount = AMOUNTS[0];
    let payload = build_std128_payload(
        &domain,
        t.vault,
        &pk_seed,
        &pk_root,
        to,
        amount,
        0,
        [81; 32],
        |digest| q.sign_quorum(&[0, 1], &[0, 1, 2], digest).unwrap().1.to_bytes(),
    );

    // 1. Premature settle on un-frozen WRITING stage fails with ERR_NOT_FROZEN.
    t.open(to);
    t.append(0, &payload[..MAX_CHUNK]).unwrap();
    assert_eq!(t.stage_phase(), WRITING);
    custom(t.settle_std128(to).unwrap_err(), ERR_NOT_FROZEN);
    t.cancel();

    // 2. Flipped WOTS+C-Guard byte fails with ERR_GUARD (after Jorts passes!).
    let mut bad_guard = payload.clone();
    *bad_guard.last_mut().unwrap() ^= 1;
    t.upload(to, &bad_guard);
    custom(t.settle_std128(to).unwrap_err(), ERR_GUARD);
    // Post-freeze mutation rejected with ERR_FROZEN.
    custom(t.append(0, &[0xff]).unwrap_err(), ERR_FROZEN);
    let stage_lamports = t.balance(t.stage);
    let bal_before = t.balance(t.writer.pubkey());
    let fee = t.cancel().fee;
    assert_eq!(
        t.balance(t.writer.pubkey()),
        bal_before + stage_lamports - fee
    );
    assert!(t.svm.get_account(&t.stage).is_none());

    // 3. Flipped Jorts byte fails with ERR_JORTS.
    let mut bad_jorts = payload.clone();
    bad_jorts[STD128_GUARD_OFF - 1] ^= 1;
    t.upload(to, &bad_jorts);
    custom(t.settle_std128(to).unwrap_err(), ERR_JORTS);
    t.cancel();

    // 4. Wrong recipient or refund account rejected with InvalidAccountData.
    t.upload(to, &payload);
    for (dest, refund) in [(recipient(1), t.writer.pubkey()), (to, recipient(1))] {
        let err = t
            .send(
                vec![rw(t.vault), rw(t.stage), rw(dest), rw(refund)],
                vec![VERIFY_AND_SETTLE_STD128],
            )
            .unwrap_err();
        assert_eq!(
            err.err,
            TransactionError::InstructionError(0, InstructionError::InvalidAccountData)
        );
    }

    // 5. Two competing relayers stage the exact same authentic leaf 0; only the first settles!
    let other = Keypair::new_from_array([77; 32]);
    t.svm.airdrop(&other.pubkey(), 100_000_000).unwrap();
    let first = std::mem::replace(&mut t.writer, other);
    t.stage = stage_for(t.vault, t.writer.pubkey());
    t.upload(to, &payload);
    t.settle_std128(to).unwrap();
    assert_eq!(t.next_leaf(), 1);
    assert_eq!(t.balance(to), amount);

    // First relayer's already-frozen stage now fails with ERR_LEAF and refunds on cancel.
    t.writer = first;
    t.stage = stage_for(t.vault, t.writer.pubkey());
    custom(t.settle_std128(to).unwrap_err(), ERR_LEAF);
    t.cancel();
    assert_eq!(t.next_leaf(), 1);
    assert_eq!(t.balance(to), amount);
}
