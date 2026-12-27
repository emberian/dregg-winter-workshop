// SPDX-License-Identifier: AGPL-3.0-or-later
//! SolanaSquared end to end: lamports deposited in the L1 vault, a batch of every kind of action with
//! a child instance's batch inside it, the batch settled on L1 by its committee, its exits claimed,
//! and an account shown to a light client. L1 is `solana_squared_sbf.so` in LiteSVM.
//!
//! The refusals are Lean's (`SolanaSquaredL2.Example`, the teeth of `FractalSolanaSquared`), each
//! matched on its reason and beside a control that is accepted.
//!
//! Needs `solana_squared_sbf.so` (`SOLANA_SQUARED_SBF_SO`, or the crate's `target/deploy`), the artifacts of
//! `scripts/emit-all panzk/zklean-vkrefine`, and mainnet's `spl_token.so` (`solana-lift/programs`).

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::sync::OnceLock;
use std::time::Instant;

use dsig_binfield::{BinExt, BinZkProfile};
use dsig_field::rng::XofRng;
use dsig_solana_wire::bridge_vault::{self as l1, Handoff, Header, cert_message, two_thirds_rule};
use dsig_solana_wire::keccak::HostKeccak256 as H;
use dsig_solana_wire::ledger_run::{Crossing, bytes, carried};
use dsig_solana_wire::samasika::{self, Block, Preconf, Staker, Strip, Tip};
use ed25519_dalek::{Signer as _, SigningKey};
use litesvm::{LiteSVM, types::TransactionResult};
use panzk_zkvm::sbpf_zk_exec::cpi::{Program, Programs, Reserved};
use panzk_zkvm::sbpf_zk_exec::{self, SbpfVersion};
use panzk_zkvm::solana_slot::account_proof::AccountInfoSnapshot;
use panzk_zkvm::solana_slot::partial_zk::{SPL_TOKEN_PROGRAM_ID as TOKEN, SYSTEM_PROGRAM_ID as SYSTEM};
use panzk_zkvm::solana_squared::batch::{
    claim_data, Availability, BatchError, LightProof, Node, Place, Proposer, Settled, exit_tree, light_verify, publish, receive, published, unmatrix, witness,
};
use panzk_zkvm::solana_squared::evidence::{
    BRIDGE_PROGRAM, Address, Chain, Exit, Instruction, InstanceProof, ProgramProof, Proof, StepChain, StepProof, Verifier, VkDesc, World,
    cell_commitment,
    deposit_data, exit_data, handover_tx, home, message, message_accounts, SolanaProof, step_account, tx_digest,
};
use panzk_zkvm::solana_squared::step::{self, Auth, Batch, BatchZk, Keys, Ledger as StepLedger, Moves, Root, StepError, StepLeg, Transaction, tx_of};
use panzk_zkvm::solana_squared::pq_wallet::{Aggregate, Keyset, WALLET_CTX, strip};
use panzk_zkvm::solana_squared::step::claims::{self, Claim, ClaimBundle, EvItem};
use panzk_zkvm::solana_squared::operator::{Certificate, Fault, Step, certified, follow, judge};
use panzk_zkvm::solana_squared::*;
use panzk_zkvm::vk_refine::{CanonProg, CircuitDesc, compile_vk};
use panzk_zkvm::vk_registry::{AdmittedVkRegistry, VkInterface};
use panzk_zkvm::zklean::{ZkLeanTables, parse_zlpub};
use panzk_zkvm::zolean::{ZoleanWitness, kept};
use solana_account::Account as SvmAccount;
use solana_address::Address as Pubkey;
use solana_instruction::{AccountMeta, Instruction as L1Instruction};
use solana_keypair::Keypair;
use solana_message::{VersionedMessage, v1};
use solana_program_runtime::solana_sbpf::program::BuiltinFunctionDefinition;
use solana_signer::Signer as _;
use solana_transaction::versioned::VersionedTransaction;

const E80: BinZkProfile = BinZkProfile::Everyday80;
/// An asset of the instance's own mint, and one of the bridge.
const USD: Asset = 7;
const BRIDGED_USD: Asset = 8;
const USD_MINT: Address = [0x0D; 32];
const BRIDGED_MINT: Address = [0x0E; 32];
/// Accounts that are keys', by the Solana address a message names them with.
const CELL: Address = [0xCE; 32];
const CHILD: Address = [0xC4; 32];
/// What the debit program of `ZkLeanVkRefineEmit` takes: 64 times 3.
const DEBIT: u64 = 192;
const FEE: u64 = 5_000;

fn user(n: u8) -> SigningKey {
    SigningKey::from_bytes(&[n; 32])
}

fn addr(k: &SigningKey) -> Address {
    k.verifying_key().to_bytes()
}

fn wallet(address: Address, lamports: u64) -> AccountInfoSnapshot {
    AccountInfoSnapshot { pubkey: address, lamports, owner: SYSTEM, executable: false, data: Vec::new() }
}

/// A token account's 165 bytes.
fn token_bytes(mint: &Address, owner: &Address, amount: u64) -> Vec<u8> {
    let mut d = vec![0; 165];
    d[..32].copy_from_slice(mint);
    d[32..64].copy_from_slice(owner);
    d[64..72].copy_from_slice(&amount.to_le_bytes());
    d[108] = 1;
    d
}

/// A mint's 82 bytes, with six decimals and no authority.
fn mint_bytes(supply: u64) -> Vec<u8> {
    let mut d = vec![0; 82];
    d[36..44].copy_from_slice(&supply.to_le_bytes());
    (d[44], d[45]) = (6, 1);
    d
}

fn of_token(address: Address, data: Vec<u8>) -> AccountInfoSnapshot {
    AccountInfoSnapshot { owner: TOKEN, data, ..wallet(address, 0) }
}

// --- Programs ---

fn root() -> std::path::PathBuf {
    std::env::var_os("WORKSHOP_ROOT").map_or_else(|| concat!(env!("CARGO_MANIFEST_DIR"), "/../../..").into(), Into::into)
}

// --- Circuits admitted by proof ---

fn artifact(name: &str) -> String {
    let path = root().join("panzk/crates/panzk-zkvm/artifacts").join(name);
    std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e} (scripts/emit-all panzk/zklean-vkrefine)", path.display()))
}

/// A circuit for the debit program and the proof that admits it.
struct Admission {
    prog: CanonProg,
    circuit: CircuitDesc,
    statement: Vec<u64>,
    cert: Vec<u8>,
}

fn interface() -> VkInterface {
    VkInterface::new(&artifact("zklean_vkrefine.zlface"), &artifact("zklean_vkrefine.zlnames")).expect("the interface")
}

/// The certificate of the statement with witness tables `stem`, kept in `SSQ_ADMISSIONS` once made. Whoever made it, a registry checks it.
fn certificate(face: &VkInterface, stem: &str) -> Vec<u8> {
    let (cert, took) = kept::certificate(kept::dir().as_deref(), stem, &artifact(&format!("{stem}.zlwit")), face.env(), E80, false, [0x5a; 32]).unwrap();
    println!("{stem}: admission proof {} B, made in {took:?}", cert.len());
    cert
}

/// The unrolled circuit and the one-row one, each proved for one program, once per run.
fn admissions() -> &'static [Admission; 2] {
    static ONCE: OnceLock<[Admission; 2]> = OnceLock::new();
    ONCE.get_or_init(|| {
        let face = interface();
        ["zklean_vkrefine_debitnaive64", "zklean_vkrefine_debit64"].map(|stem| {
            let statement = parse_zlpub(&artifact(&format!("{stem}.zlpub"))).unwrap();
            let (prog, circuit) = face.names().decode_claim(&face.claim_of_statement(&statement).unwrap()).unwrap();
            let cert = certificate(&face, stem);
            Admission { prog, circuit, statement, cert }
        })
    })
}

impl Admission {
    fn desc(&self, owner: &SigningKey) -> VkDesc {
        VkDesc::Program { prog: self.prog.digest(), circuit: self.circuit.digest(), owner: addr(owner) }
    }

    fn proof(&self, owner: &SigningKey) -> Proof {
        Proof::Floor { desc: self.desc(owner), admission: Some((self.statement.clone(), self.cert.clone())) }
    }

    /// The owner's proof that the program takes the cell from `before` to what it leaves.
    fn leg(&self, owner: &SigningKey, st: &LegStatement, before: u64) -> Proof {
        self.leg_for(owner, &st.digest(), before)
    }

    /// The same for a statement whose digest is `usage`.
    fn leg_for(&self, owner: &SigningKey, usage: &Digest, before: u64) -> Proof {
        let after = before - DEBIT;
        let w = self.circuit.solve(before, after).unwrap();
        let key = compile_vk(&self.prog, &self.circuit).unwrap();
        let proof = key.prove_for(usage, before, after, &w, E80, &mut XofRng::from_seed([3; 32])).unwrap();
        Proof::Program(Box::new(ProgramProof {
            prog: self.prog.digest(),
            circuit: self.circuit.digest(),
            owner: addr(owner),
            before,
            after,
            proof,
            signature: owner.sign(usage).to_bytes(),
        }))
    }
}

// --- The two instances ---

struct Users {
    alice: SigningKey,
    bob: SigningKey,
    carol: SigningKey,
}

fn users() -> Users {
    Users { alice: user(1), bob: user(2), carol: user(3) }
}

fn ata(owner: &SigningKey) -> Address {
    let mut a = addr(owner);
    // The first bytes are its place in a step ledger, and the owner has its own.
    a[0] ^= 0x55;
    a
}

/// The parent, settling in the L1 vault at `vault`, and its child; the child is known to the parent by
/// its configuration alone.
fn world(vault: &Address, programs: Vec<(Address, Program)>) -> (World, Digest, Digest) {
    let mut w = World::default();
    let chain = |id, deployed| Chain {
        id,
        assets: BTreeMap::from([(USD_MINT, USD), (BRIDGED_MINT, BRIDGED_USD)]),
        bridged: [BRIDGED_USD].into(),
        programs: Programs { deployed, token: TOKEN, reserved: Reserved::runtime(), rent: panzk_zkvm::sbpf_zk_exec::cpi::RENT },
        profile: E80,
    };
    let parent = w.add(chain(solana_key(vault), programs));
    let child = w.add(chain(w.chains[&parent].child_id(&solana_key(&CHILD)), Vec::new()));
    (w, parent, child)
}

fn parent_node(w: &World, chain: Digest) -> Node {
    let u = users();
    let accounts = vec![
        wallet(addr(&u.alice), 0),
        wallet(addr(&u.bob), 0),
        of_token(USD_MINT, mint_bytes(1_000)),
        of_token(ata(&u.alice), token_bytes(&USD_MINT, &addr(&u.alice), 1_000)),
        of_token(ata(&u.bob), token_bytes(&USD_MINT, &addr(&u.bob), 0)),
    ];
    Node::new(w, chain, accounts).unwrap()
}

fn child_node(w: &World, chain: Digest) -> Node {
    Node::new(w, chain, vec![wallet(addr(&users().carol), 0)]).unwrap()
}

// --- Messages ---

fn transfer(src: Address, signs: bool, dst: Address, amount: u64) -> Instruction {
    let data = [&2u32.to_le_bytes()[..], &amount.to_le_bytes()].concat();
    Instruction { program: SYSTEM, accounts: vec![(src, signs, true), (dst, false, true)], data }
}

/// The child gives its entry number `index` back to who paid it in.
fn give_back(to: Address, amount: u64, index: u64) -> Instruction {
    let data = panzk_zkvm::solana_squared::evidence::give_back_data(amount, index);
    Instruction { program: BRIDGE_PROGRAM, accounts: vec![(CHILD, false, true), (to, true, true)], data }
}

fn into_child(src: Address, amount: u64, to: Address) -> Instruction {
    let data = deposit_data(amount, &solana_key(&to));
    Instruction { program: BRIDGE_PROGRAM, accounts: vec![(src, true, true), (CHILD, false, true)], data }
}

fn exit_to(src: Address, amount: u64, recipient: Address) -> Instruction {
    Instruction { program: BRIDGE_PROGRAM, accounts: vec![(src, true, true)], data: exit_data(amount, &recipient) }
}

fn token_transfer(owner: &SigningKey, to: &SigningKey, amount: u64) -> Instruction {
    let data = [&[12][..], &amount.to_le_bytes(), &[6]].concat();
    let accounts = vec![(ata(owner), false, true), (USD_MINT, false, false), (ata(to), false, true), (addr(owner), true, false)];
    Instruction { program: TOKEN, accounts, data }
}

/// Send a transaction of the accounts' owners alone.
fn send(p: &mut Proposer<'_>, by: &SigningKey, instructions: &[Instruction]) -> Result<(), BatchError> {
    send_with(p, by, instructions, |_, _| Vec::new())
}

fn send_with(
    p: &mut Proposer<'_>, by: &SigningKey, instructions: &[Instruction], legs: impl FnOnce(&Proposer<'_>, &[u8]) -> Vec<Leg<Proof>>,
) -> Result<(), BatchError> {
    let m = message(p.chain(), 0, &addr(by), instructions);
    let legs = legs(p, &m);
    let signature = by.sign(&m).to_bytes();
    p.transaction(m, vec![signature], legs, [9; 32])
}

/// The address of a key of a ledger.
fn at(k: &Root) -> Address {
    step::wide(k)[..32].try_into().unwrap()
}

/// Where the account of [`with_foreign`]'s holder is.
fn foreign() -> Address {
    home(&VkDesc::Signer(addr(&user(66))).digest(), None, &[1; 50], 0)[..32].try_into().unwrap()
}

/// Begin the ledger with an account under `vk`, at an address that others name.
fn begin_with(n: &mut Node, k: &Address, vk: Digest, commitment: Digest) {
    n.state.accounts.put(solana_key(k), Account::Vk(VkAccount { vk, floor: None, commitment, port: vec![], nonce: 0 })).unwrap();
}

fn lamports(delta: i64) -> Vec<Delta> {
    vec![Delta { asset: NATIVE, delta }]
}

/// A leg of an account whose key is `holder`'s signature.
fn signed_leg(p: &Proposer<'_>, m: &[u8], holder: &SigningKey, after: Digest, deltas: Vec<Delta>) -> Leg<Proof> {
    let st = p.leg_statement(m, solana_key(&foreign()), after, deltas.clone()).unwrap();
    let proof = Proof::Signed { desc: VkDesc::Signer(addr(holder)), signature: holder.sign(&st.digest()).to_bytes() };
    Leg { skip: 0, key: solana_key(&foreign()), commitment: after, deltas, proof }
}

fn balance(n: &Node, k: &Address) -> u64 {
    match n.state.accounts.get(&solana_key(k)).unwrap() {
        Some(Account::Svm { lamports, .. }) => *lamports,
        a => panic!("no Solana account: {a:?}"),
    }
}

fn port(n: &Node, k: &Address) -> i128 {
    net(&n.state.accounts.get(&solana_key(k)).unwrap().unwrap().as_vk().unwrap().port, NATIVE)
}

fn refused(r: Result<(), BatchError>) -> Refused {
    match r.expect_err("refused") {
        BatchError::Refused(_, why, _) => why,
        e => panic!("refused by the receiver, not the kernel: {e:?}"),
    }
}

/// The parent with lamports taken in and an account [`foreign`] of `holder`'s key that holds `escrow`.
fn with_foreign(escrow: u64) -> (World, Node, SigningKey) {
    let (w, chain, _) = world(&[0x11; 32], Vec::new());
    let (mut n, u, holder) = (parent_node(&w, chain), users(), user(66));
    let deposit = Deposit::value(1_000_000, solana_key(&addr(&u.alice)));
    let mut p = n.propose(&w, vec![deposit]);
    let vk = VkDesc::Signer(addr(&holder)).digest();
    p.act(Action::Deposit).unwrap();
    p.act(Action::Register(vk)).unwrap();
    p.act(Action::Create { vk, floor: None, commitment: [1; 50], number: 0, admission: None }).unwrap();
    if escrow > 0 {
        send_with(&mut p, &u.alice, &[transfer(addr(&u.alice), true, foreign(), escrow)], |p, m| {
            vec![signed_leg(p, m, &holder, [2; 50], lamports(escrow as i64))]
        })
        .unwrap();
    }
    p.finish();
    (w, n, holder)
}

// --- L1 ---

const PROGRAM: Pubkey = Pubkey::new_from_array([97; 32]);
const ED25519: Pubkey = Pubkey::from_str_const("Ed25519SigVerify111111111111111111111111111");
const SYSVAR_INSTRUCTIONS: Pubkey = Pubkey::from_str_const("Sysvar1nstructions1111111111111111111111111");
const DREGG: Pubkey = Pubkey::new_from_array([0xD9; 32]);
const LEASE_SLOTS: u64 = 100;
const BOND: u64 = 1_000;
/// Slots a stake that nothing is drawn with any more stays at risk.
const UNBOND_WINDOW: u64 = 50;
/// Slots past the lease after which a vault of a step ledger may be frozen.
const WIND_SLOTS: u64 = 500;
/// Slots between two entries of the queue, from which their waiting is counted.
const ENTRY_GAP: u64 = 2;
/// Slots a deposit may wait while batches settle.
const WINDOW: u64 = 100_000;

/// The Ed25519 precompile's decision, for instructions that carry all their data. LiteSVM has the
/// real one behind a feature that needs OpenSSL. A builtin has to cost a unit; the precompile is free.
fn ed25519_precompile(d: &[u8]) -> Option<()> {
    let n = *d.first()? as usize;
    for i in 0..n {
        let o = d.get(2 + 14 * i..16 + 14 * i)?;
        let at = |k: usize| u16::from_le_bytes([o[2 * k], o[2 * k + 1]]) as usize;
        assert!([1, 3, 6].iter().all(|&k| at(k) == 0xffff), "data of another instruction");
        let key: Address = d.get(at(2)..at(2) + 32)?.try_into().ok()?;
        let signature: [u8; 64] = d.get(at(0)..at(0) + 64)?.try_into().ok()?;
        panzk_zkvm::solana_squared::operator::signed_by(&key, d.get(at(4)..at(4) + at(5))?, &signature).then_some(())?;
    }
    Some(())
}

solana_program_runtime::declare_process_instruction!(Ed25519Precompile, 1, |invoke_context| {
    let data = invoke_context.transaction_context.get_current_instruction_context()?.get_instruction_data().to_vec();
    ed25519_precompile(&data).ok_or(solana_program_runtime::__private::InstructionError::Custom(2))
});

/// The precompile's instruction for signatures on messages.
fn ed25519_ix(signed: &[(Address, [u8; 64], Vec<u8>)]) -> L1Instruction {
    let mut data = vec![signed.len() as u8, 0];
    // A message that several signed is there once.
    let (mut body, mut said) = (vec![], BTreeMap::new());
    let from = 2 + 14 * signed.len();
    for (k, s, m) in signed {
        let at = from + body.len();
        body.extend([&s[..], k].concat());
        let there = *said.entry(m).or_insert_with(|| {
            body.extend(m);
            at + 96
        });
        for v in [at, 0xffff, at + 64, 0xffff, there, m.len(), 0xffff] {
            data.extend((v as u16).to_le_bytes());
        }
    }
    data.extend(body);
    L1Instruction { program_id: ED25519, accounts: vec![], data }
}

struct L1 {
    svm: LiteSVM,
    payer: Keypair,
    operator: Keypair,
    vault: Pubkey,
    committee: Vec<SigningKey>,
    roster: Handoff,
    /// The finished checks of treasuries' certificates, by floor and circuit.
    checks: BTreeMap<(Digest, Digest), Pubkey>,
}

fn rw(k: Pubkey) -> AccountMeta {
    AccountMeta::new(k, false)
}

fn ro(k: Pubkey) -> AccountMeta {
    AccountMeta::new_readonly(k, false)
}

fn token_account(n: u8) -> Pubkey {
    Pubkey::new_from_array([n; 32])
}

const BOND_ACCOUNT: u8 = 0xB0;
const OPERATOR_TOKENS: u8 = 0xB1;
const FINDER_TOKENS: u8 = 0xB2;

fn roster_of(vault: &Pubkey, epoch: u64, members: &[SigningKey], f: u32) -> Handoff {
    let keys: Vec<Address> = members.iter().map(addr).collect();
    let n = members.len() as u32;
    Handoff {
        instance: vault.to_bytes(),
        epoch,
        prev_entry: [0; 32],
        prev_closing_batch: [0; 32],
        members_root: l1::members_root(&H, keys.as_flattened()),
        committee_size: n,
        fault_bound: f,
        quorum: two_thirds_rule(n, f),
    }
}

fn sign_all(members: &[SigningKey], who: &[usize], m: &[u8]) -> Certificate {
    Certificate {
        members: members.iter().map(addr).collect(),
        stakes: vec![],
        signatures: who.iter().map(|&i| (i as u32, members[i].sign(m).to_bytes())).collect(),
    }
}

/// The key a staker's wins are drawn with, which here nothing is drawn with.
fn vrf_of(who: &Pubkey) -> [u64; 4] {
    std::array::from_fn(|i| u64::from_le_bytes(who.as_ref()[8 * i..8 * i + 8].try_into().unwrap()) ^ 0x5E)
}

impl L1 {
    /// The address the vault will have: the instance's identity, before there is a vault.
    fn vault_address() -> Pubkey {
        let authority = Keypair::new_from_array([41; 32]).pubkey();
        Pubkey::find_program_address(&[l1::VAULT_SEED, authority.as_ref(), &[7; 32]], &PROGRAM).0
    }

    /// The vault of an instance in state `genesis`, its operator bonded.
    fn open(genesis: &Digest) -> Self {
        Self::open_with(genesis, [0; 32])
    }

    /// The same; a vault of the step ledger with the name `execution`, if any, whose batches L1 runs.
    fn open_with(genesis: &Digest, execution: [u8; 32]) -> Self {
        Self::open_queue(genesis, execution, &l1::Mempool::default())
    }

    /// The same, with what the vault asks of its queue. A vault of entries alone has no operator.
    fn open_queue(genesis: &Digest, execution: [u8; 32], queue: &l1::Mempool) -> Self {
        Self::open_by(genesis, execution, queue, 0)
    }

    /// The same; with `later`, a vault of its stakers, without a committee, whose ledger begins that many slots later.
    fn open_by(genesis: &Digest, execution: [u8; 32], queue: &l1::Mempool, later: u64) -> Self {
        let wind = if execution == [0; 32] { 0 } else { WIND_SLOTS };
        Self::open_named(genesis, execution, queue, later, [7; 32], wind)
    }

    fn open_named(genesis: &Digest, execution: [u8; 32], queue: &l1::Mempool, later: u64, namespace: Address, wind: u64) -> Self {
        // What mainnet has. A program with a syscall that is not active there does not load, as on a cluster.
        let mut svm = LiteSVM::new().with_mainnet_features().with_builtins();
        let so = std::env::var_os("SOLANA_SQUARED_SBF_SO")
            .map_or_else(|| root().join("dsig-v2/crates/solana-squared-sbf/target/deploy/solana_squared_sbf.so"), Into::into);
        svm.add_program(PROGRAM, &std::fs::read(&so).unwrap_or_else(|e| panic!("{}: {e}", so.display()))).unwrap();
        svm.add_builtin(ED25519, Ed25519Precompile::register);
        let [payer, operator] = [41, 42].map(|n| Keypair::new_from_array([n; 32]));
        [&payer, &operator].iter().for_each(|k| drop(svm.airdrop(&k.pubkey(), 100_000_000_000).unwrap()));
        let vault = Pubkey::find_program_address(&[l1::VAULT_SEED, payer.pubkey().as_ref(), &namespace], &PROGRAM).0;
        let token = Pubkey::new_from_array(TOKEN);
        let mut put = |k, data: Vec<u8>| {
            let lamports = 10_000_000;
            svm.set_account(k, SvmAccount { lamports, data, owner: token, executable: false, rent_epoch: u64::MAX }).unwrap();
        };
        put(DREGG, mint_bytes(5_000));
        put(token_account(BOND_ACCOUNT), token_bytes(&DREGG.to_bytes(), &vault.to_bytes(), 0));
        put(token_account(OPERATOR_TOKENS), token_bytes(&DREGG.to_bytes(), &operator.pubkey().to_bytes(), 5_000));
        put(token_account(FINDER_TOKENS), token_bytes(&DREGG.to_bytes(), &[0xFD; 32], 0));
        let committee: Vec<SigningKey> = (100..104).map(user).collect();
        let roster = roster_of(&vault, 0, &committee, 1);
        let mut l = L1 { svm, payer, operator, vault, committee, roster, checks: BTreeMap::new() };
        let numbers = [LEASE_SLOTS, UNBOND_WINDOW, BOND, wind].map(u64::to_le_bytes).concat();
        let (body, begins) = if later == 0 { (roster.body(), 0) } else { ([0; l1::HANDOFF_BODY], l.now() + later) };
        let data = [&[l1::OPEN][..], &namespace, DREGG.as_ref(), genesis, &body, &numbers, &execution, &WINDOW.to_le_bytes(), &queue.to_bytes(), &begins.to_le_bytes(), &1u64.to_le_bytes(), &ENTRY_GAP.to_le_bytes()].concat();
        let accounts = vec![AccountMeta::new(l.payer.pubkey(), true), rw(vault), ro(token_account(BOND_ACCOUNT)), ro(Pubkey::default())];
        l.send(&[l.ix(accounts, data)], false).unwrap();
        if queue.entries {
            assert!(l.bond().is_err());
        } else {
            l.bond().unwrap();
        }
        l
    }

    fn ix(&self, accounts: Vec<AccountMeta>, data: Vec<u8>) -> L1Instruction {
        L1Instruction { program_id: PROGRAM, accounts, data }
    }

    /// One transaction of `instructions`, paid by the payer, or by the operator.
    fn send(&mut self, instructions: &[L1Instruction], operator: bool) -> TransactionResult {
        self.send_in(instructions, operator, 400_000)
    }

    /// A transaction that `also` signs beside the payer.
    fn send_both(&mut self, also: &Keypair, instructions: &[L1Instruction], units: u32) -> TransactionResult {
        self.svm.expire_blockhash();
        let config = v1::TransactionConfig::empty().with_compute_unit_limit(units).with_loaded_accounts_data_size_limit(64 << 20);
        let m = v1::Message::try_compile_with_config(&self.payer.pubkey(), instructions, self.svm.latest_blockhash(), config).unwrap();
        let tx = VersionedTransaction::try_new(VersionedMessage::V1(m), &[&self.payer, also]).unwrap();
        self.svm.send_transaction(tx)
    }

    fn send_in(&mut self, instructions: &[L1Instruction], operator: bool, units: u32) -> TransactionResult {
        self.svm.expire_blockhash();
        let by = if operator { &self.operator } else { &self.payer };
        let config = v1::TransactionConfig::empty().with_compute_unit_limit(units).with_loaded_accounts_data_size_limit(64 << 20);
        let m = v1::Message::try_compile_with_config(&by.pubkey(), instructions, self.svm.latest_blockhash(), config).unwrap();
        let tx = VersionedTransaction::try_new(VersionedMessage::V1(m), &[by]).unwrap();
        self.svm.send_transaction(tx)
    }

    fn vault_u64(&self, at: usize) -> u64 {
        u64::from_le_bytes(self.svm.get_account(&self.vault).unwrap().data[at..at + 8].try_into().unwrap())
    }

    fn vault_32(&self, at: usize) -> [u8; 32] {
        self.svm.get_account(&self.vault).unwrap().data[at..at + 32].try_into().unwrap()
    }

    /// Tokens in an account, or a mint's supply.
    fn dregg(&self, k: Pubkey) -> u64 {
        let at = if k == DREGG { 36 } else { 64 };
        u64::from_le_bytes(self.svm.get_account(&k).unwrap().data[at..at + 8].try_into().unwrap())
    }

    fn warp(&mut self, slots: u64) {
        let now = self.now();
        self.svm.warp_to_slot(now + slots);
    }

    /// The operator stakes the least there may be.
    fn bond(&mut self) -> TransactionResult {
        let who = self.operator.insecure_clone();
        self.stake(&who, token_account(OPERATOR_TOKENS), BOND)
    }

    fn staker(&self, who: &Pubkey) -> Pubkey {
        Pubkey::find_program_address(&[samasika::STAKER_SEED, self.vault.as_ref(), who.as_ref()], &PROGRAM).0
    }

    /// What the vault has of a staker, if it has one.
    fn staked(&self, who: &Pubkey) -> Option<Staker> {
        self.svm.get_account(&self.staker(who)).and_then(|a| Staker::from_bytes(&a.data))
    }

    /// The accounts of the table above a place.
    fn pages(&self, place: u32) -> [AccountMeta; samasika::PAGES] {
        std::array::from_fn(|l| {
            let n = samasika::page_of(place, l).to_le_bytes();
            rw(Pubkey::find_program_address(&[samasika::PAGE_SEED, self.vault.as_ref(), &[l as u8], &n], &PROGRAM).0)
        })
    }

    /// The place `who` has, or would have.
    fn place_of(&self, who: &Pubkey) -> u32 {
        let next = || samasika::next_place(&self.svm.get_account(&self.vault).unwrap().data).unwrap();
        self.staked(who).map_or_else(next, |s| s.place)
    }

    /// One transaction that `by` signs and pays for.
    fn send_by(&mut self, by: &Keypair, instructions: &[L1Instruction]) -> TransactionResult {
        self.svm.expire_blockhash();
        let config = v1::TransactionConfig::empty().with_compute_unit_limit(400_000).with_loaded_accounts_data_size_limit(64 << 20);
        let m = v1::Message::try_compile_with_config(&by.pubkey(), instructions, self.svm.latest_blockhash(), config).unwrap();
        self.svm.send_transaction(VersionedTransaction::try_new(VersionedMessage::V1(m), &[by]).unwrap())
    }

    /// The account of the staker that the stake of `who` stands behind.
    fn holder(&self, who: &Pubkey) -> Pubkey {
        self.staker(&self.staked(who).map_or(*who, |s| Pubkey::new_from_array(s.to)))
    }

    /// The accounts of those the stake of `who` stood behind in the last epochs.
    fn stood_behind(&self, who: &Pubkey) -> Vec<AccountMeta> {
        self.staked(who).map_or(vec![], |s| s.stood_behind().map(|b| ro(self.staker(&Pubkey::new_from_array(b.to)))).collect())
    }

    /// Take from the stake of `who` what it shares of the conviction of `guilty`. The payer sends it.
    fn share(&mut self, who: &Pubkey, guilty: &Pubkey) -> TransactionResult {
        let token = |n| rw(token_account(n));
        let mut accounts =
            vec![rw(self.vault), rw(self.staker(who)), ro(self.staker(guilty)), rw(self.holder(who)), token(BOND_ACCOUNT), rw(DREGG), token(FINDER_TOKENS), ro(Pubkey::new_from_array(TOKEN))];
        accounts.extend(self.pages(self.place_of(who)));
        self.send(&[self.ix(accounts, vec![l1::STAKER_SHARE])], false)
    }

    /// `who` stakes `amount` more of the tokens in `from`, where they go back to, behind itself.
    fn stake(&mut self, who: &Keypair, from: Pubkey, amount: u64) -> TransactionResult {
        self.stake_behind(who, from, amount, &who.pubkey())
    }

    /// The same, all of its stake behind `to`.
    fn stake_behind(&mut self, who: &Keypair, from: Pubkey, amount: u64, to: &Pubkey) -> TransactionResult {
        let data = [&[l1::STAKER_BOND][..], &amount.to_le_bytes(), &bytes(&vrf_of(&who.pubkey())), to.as_ref()].concat();
        let (me, token) = (who.pubkey(), ro(Pubkey::new_from_array(TOKEN)));
        let mut accounts =
            vec![AccountMeta::new(me, true), rw(self.vault), rw(self.staker(&me)), rw(self.holder(&me)), rw(self.staker(to)), rw(from), ro(from), rw(token_account(BOND_ACCOUNT)), token, ro(Pubkey::default())];
        accounts.extend(self.pages(self.place_of(&me)));
        accounts.extend(self.stood_behind(&me));
        self.send_by(who, &[self.ix(accounts, data)])
    }

    fn unstake(&mut self, who: &Keypair, amount: u64) -> TransactionResult {
        let me = who.pubkey();
        let mut accounts = vec![AccountMeta::new(me, true), rw(self.vault), rw(self.staker(&me)), rw(self.holder(&me))];
        accounts.extend(self.pages(self.place_of(&me)));
        accounts.extend(self.stood_behind(&me));
        self.send_by(who, &[self.ix(accounts, [&[l1::STAKER_UNBOND][..], &amount.to_le_bytes()].concat())])
    }

    /// Pay `who` back what waited, to `to`. The payer sends it, who is nobody to the staker.
    fn release(&mut self, who: &Pubkey, to: Pubkey) -> TransactionResult {
        let [leaves, ..] = self.pages(self.place_of(who));
        let mut accounts = vec![rw(*who), rw(self.vault), rw(self.staker(who)), rw(to), rw(token_account(BOND_ACCOUNT)), ro(Pubkey::new_from_array(TOKEN)), leaves];
        accounts.extend(self.stood_behind(who));
        self.send(&[self.ix(accounts, vec![l1::STAKER_RELEASE])], false)
    }

    /// Show what `who` signed, with what shows a strip to be false, or by which table two statements were signed.
    fn convict(&mut self, who: &Pubkey, signed: &[(Vec<u8>, [u8; 64])], by: &SigningKey, shown: &[u8]) -> TransactionResult {
        let evidence = ed25519_ix(&signed.iter().map(|(m, s)| (addr(by), *s, m.clone())).collect::<Vec<_>>());
        let token = |n| rw(token_account(n));
        let mut accounts =
            vec![rw(self.vault), rw(self.staker(who)), rw(self.holder(who)), token(BOND_ACCOUNT), rw(DREGG), token(FINDER_TOKENS), ro(Pubkey::new_from_array(TOKEN)), ro(SYSVAR_INSTRUCTIONS)];
        accounts.extend(self.pages(self.place_of(who)));
        self.send(&[evidence, self.ix(accounts, [&[l1::STAKER_SLASH, 0][..], shown].concat())], false)
    }

    fn now(&self) -> u64 {
        self.svm.get_sysvar::<solana_clock::Clock>().slot
    }

    /// The slot of the ledger that has begun.
    fn slot(&self) -> u64 {
        self.now() - self.vault_u64(l1::V_GENESIS)
    }

    fn tip(&self) -> Tip {
        samasika::tip(&self.svm.get_account(&self.vault).unwrap().data)
    }

    /// The tip after the next batch: one block more, in this slot or the next there is. A batch of entries alone has none.
    fn next_tip(&self) -> Tip {
        let was = self.tip();
        let entries = self.svm.get_account(&self.vault).unwrap().data[l1::V_ENTRIES] == 1;
        if entries { was } else { was.block(self.slot().max(was.slot + 1)).unwrap() }
    }

    fn record(&self, seed: &[u8; 8], n: u64) -> Pubkey {
        Pubkey::find_program_address(&[seed, self.vault.as_ref(), &n.to_le_bytes()], &PROGRAM).0
    }

    fn deposit(&mut self, amount: u64, to: Address) {
        self.deposit_for(amount, to, &[]).unwrap();
    }

    /// The same, with the address that gets it back from a frozen vault, if it is another.
    fn deposit_for(&mut self, amount: u64, to: Address, back: &[u8]) -> TransactionResult {
        let data = [&[l1::DEPOSIT][..], &amount.to_le_bytes(), &solana_key(&to), back].concat();
        let record = self.record(l1::DEPOSIT_SEED, self.vault_u64(l1::V_DEPOSITS));
        let accounts = vec![AccountMeta::new(self.payer.pubkey(), true), rw(self.vault), rw(record), ro(Pubkey::default())];
        self.send(&[self.ix(accounts, data)], false)
    }

    /// The deposits recorded and not taken in, read from L1's accounts.
    fn queue(&self) -> Vec<Deposit> {
        (self.vault_u64(l1::V_INBOX)..self.vault_u64(l1::V_DEPOSITS))
            .map(|i| {
                let r = self.svm.get_account(&self.record(l1::DEPOSIT_SEED, i)).unwrap().data;
                Deposit::of_record(&r)
            })
            .collect()
    }

    fn place(&self) -> Place {
        Place {
            instance: self.vault.to_bytes(),
            epoch: self.roster.epoch,
            seq: self.vault_u64(l1::V_SEQ),
            inbox_chain: self.vault_32(l1::V_INBOX_CHAIN),
            tip: self.next_tip(),
            trail: self.vault_32(l1::V_LAST_BATCH),
        }
    }

    fn certificate(&self, h: &Header, who: &[usize]) -> Certificate {
        sign_all(&self.committee, who, &cert_message(&h.digest(&H)))
    }

    fn signed(cert: &Certificate, m: &[u8]) -> L1Instruction {
        ed25519_ix(&cert.signatures.iter().map(|(i, s)| (cert.members[*i as usize], *s, m.to_vec())).collect::<Vec<_>>())
    }

    fn settle(&mut self, h: &Header, cert: &Certificate, operator: bool) -> TransactionResult {
        self.settle_with(h, cert, operator, &[])
    }

    /// In the slot of the batch's last block, or later.
    fn settle_with(&mut self, h: &Header, cert: &Certificate, operator: bool, run: &[Pubkey]) -> TransactionResult {
        self.warp(h.tip.slot.saturating_sub(self.slot()));
        self.settle_now(h, cert, operator, run)
    }

    fn settle_now(&mut self, h: &Header, cert: &Certificate, operator: bool, run: &[Pubkey]) -> TransactionResult {
        let sigs = Self::signed(cert, &cert_message(&h.digest(&H)));
        let ix = self.settle_ix(h, &[&[0], cert.members.as_flattened()].concat(), operator, run);
        self.send(&[sigs, ix], operator)
    }

    /// The instruction that settles `h` by what `shown` says.
    fn settle_ix(&self, h: &Header, shown: &[u8], operator: bool, run: &[Pubkey]) -> L1Instruction {
        let by = if operator { self.operator.pubkey() } else { self.payer.pubkey() };
        let data = [&[l1::SETTLE][..], &h.to_bytes(), shown].concat();
        let last = if h.inbox == 0 { Pubkey::default() } else { self.record(l1::DEPOSIT_SEED, h.inbox - 1) };
        let batch = self.record(l1::BATCH_SEED, self.vault_u64(l1::V_SEQ));
        let mut accounts =
            vec![AccountMeta::new(by, true), rw(self.vault), rw(batch), ro(last), ro(self.record(l1::DEPOSIT_SEED, h.inbox)), ro(SYSVAR_INSTRUCTIONS), ro(Pubkey::default())];
        accounts.extend(run.iter().map(|k| ro(*k)));
        self.ix(accounts, data)
    }

    fn claim(&mut self, h: &Header, exits: &[Exit], i: usize, amount: u64) -> TransactionResult {
        self.claim_to(h, exits, i, amount, exits[i].recipient)
    }

    fn claim_to(&mut self, h: &Header, exits: &[Exit], i: usize, amount: u64, to: Address) -> TransactionResult {
        let mut data = [&[l1::CLAIM][..], &claim_data(&h.instance, h.seq, exits, i)].concat();
        data[13..21].copy_from_slice(&amount.to_le_bytes());
        let record = self.record(l1::BATCH_SEED, h.seq);
        let accounts = vec![rw(self.vault), rw(record), rw(Pubkey::new_from_array(to)), rw(self.paid_for(record, l1::B_PAYER))];
        self.send(&[self.ix(accounts, data)], false)
    }

    /// Who paid for a record, as it says from byte `at` on; nobody for one that is gone.
    fn paid_for(&self, record: Pubkey, at: usize) -> Pubkey {
        self.svm.get_account(&record).and_then(|r| r.data.get(at..at + 32)?.try_into().ok()).map(Pubkey::new_from_array).unwrap_or_default()
    }

    /// Close the record of deposit `i`, for `to`.
    fn close_deposit(&mut self, i: u64, to: Pubkey) -> TransactionResult {
        let accounts = vec![ro(self.vault), rw(self.record(l1::DEPOSIT_SEED, i)), rw(to)];
        self.send(&[self.ix(accounts, vec![l1::DEPOSIT_CLOSE])], false)
    }

    /// Hand off to `next` on signatures over `m`, the entry's signed bytes when the hand-off is good.
    fn hand_off(&mut self, next: &Handoff, m: &[u8], who: &[usize]) -> TransactionResult {
        let cert = sign_all(&self.committee, who, m);
        let data = [&[l1::HANDOFF][..], &next.body(), &[0], cert.members.as_flattened()].concat();
        let ix = self.ix(vec![rw(self.vault), ro(SYSVAR_INSTRUCTIONS)], data);
        self.send(&[Self::signed(&cert, m), ix], false)
    }

}

/// The program's own error, which is the last instruction's.
fn error_of(r: TransactionResult) -> String {
    let e = r.expect_err("refused");
    println!("refused after {:?}", e.meta.logs.last());
    format!("{:?}", e.err)
}

/// Whether the program under test is the one that Lean writes, whose every refusal is the number of a check (`SolanaLift.Vault.refusal`).
fn leans() -> bool {
    static IS: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *IS.get_or_init(|| {
        let own = std::fs::read(root().join("dsig-v2/crates/crossing-counter-sbf/artifacts/vault_node.so"));
        std::env::var_os("SOLANA_SQUARED_SBF_SO").is_some_and(|so| own.is_ok_and(|own| std::fs::read(so).unwrap() == own))
    })
}

/// Whether the program refused for the reason that a test has in mind: the Rust one says `rust`, and in Lean's one of `checks` says no, by its number there: `must 758` in the source
/// (`solana-lift/lean/SolanaLift/Vault`) is number 758.
fn refused_with(said: &str, rust: &str, checks: &[u32]) -> bool {
    let check = said.split_once("Custom(").and_then(|(_, n)| n.trim_end_matches(')').parse::<u32>().ok()?.checked_sub(1));
    let so = if leans() { check.is_some_and(|n| checks.contains(&n)) } else { said.contains(rust) };
    if !so {
        println!("refused with {said}, and not {rust} or a check of {checks:?}");
    }
    so
}

/// No signature, or no quorum of them, allows it.
fn denied(r: TransactionResult, checks: &[u32]) -> bool {
    refused_with(&error_of(r), "MissingRequiredSignature", checks)
}

/// The vault's state does not allow it.
fn bad_state(r: TransactionResult, checks: &[u32]) -> bool {
    refused_with(&error_of(r), "InvalidAccountData", checks)
}

/// A batch of one slot, certified by the committee.
fn tick(w: &World, n: &mut Node, l: &L1) -> (Settled, Certificate) {
    let chain = &w.chains[&n.chain];
    let mut p = n.propose(w, Vec::new());
    p.act(Action::Tick).unwrap();
    let (s, _) = Settled::new(w, chain, &l.place(), p.finish()).unwrap();
    let cert = l.certificate(&s.header, &[0, 1, 2]);
    (s, cert)
}

/// An instance with no deployed programs, and its vault.
fn plain() -> (World, Node, L1) {
    let (w, chain, _) = world(&L1::vault_address().to_bytes(), Vec::new());
    let n = parent_node(&w, chain);
    let l = L1::open(&n.state.commitment());
    (w, n, l)
}

fn registry() -> Option<RefCell<AdmittedVkRegistry>> {
    Some(RefCell::new(AdmittedVkRegistry::with_profile_for_testing(interface(), E80).without_padding_for_testing()))
}

// --- The whole flow ---

/// Mainnet's token program moves tokens on a proved run of its bytecode, and the proof speaks for that
/// transaction on those accounts alone.
#[test]
fn a_deployed_program_runs() {
    let spl = load_elf(&root().join("solana-lift/programs/spl_token.so"));
    let (w, chain, _) = world(&[0x11; 32], vec![(TOKEN, spl)]);
    let (mut n, u) = (parent_node(&w, chain), users());
    let mut p = n.propose(&w, vec![Deposit::value(100_000, solana_key(&addr(&u.alice)))]);
    p.act(Action::Deposit).unwrap();
    // More than alice has: the program returns an error, and there is no transaction.
    assert!(matches!(send(&mut p, &u.alice, &[token_transfer(&u.alice, &u.bob, 1_001)]), Err(BatchError::Message(_))));
    let t = Instant::now();
    send(&mut p, &u.alice, &[token_transfer(&u.alice, &u.bob, 250), transfer(addr(&u.alice), true, addr(&u.bob), 7)]).unwrap();
    println!("made and checked in {:?}", t.elapsed());
    let b = p.finish();
    assert_eq!(balance(&n, &addr(&u.bob)), 7);
    let Some(Action::Exec(e)) = b.actions.last() else { panic!("a transaction") };
    let Some(Evidence::Bytecode(Proof::Solana(proof))) = &e.evidence else { panic!("a run") };
    println!("run of {} units, {} B", proof.runs[&0].proof.public_io.cu_used, proof.runs[&0].proof.proof_byte_len());
    let config = &w.chains[&chain];
    // The statement as the kernel makes it: the state after the deposit, where the transaction ran.
    let before = |k: &Key| {
        let mut a = b.pre.accounts.get(k).unwrap().cloned();
        if let (Some(Account::Svm { lamports, .. }), true) = (&mut a, *k == solana_key(&addr(&u.alice))) {
            *lamports = 100_000;
        }
        a
    };
    let st = SvmStatement {
        tx: e.tx,
        slot: 0,
        before: e.writes.iter().map(|x| (x.0, before(&x.0))).collect(),
        after: e.writes.clone(),
        calls: Vec::new(),
        exits: Vec::new(),
        fee: FEE,
    };
    let t = Instant::now();
    proof.verify(config, &st).unwrap();
    println!("verified in {:?}", t.elapsed());
    let no = |f: &dyn Fn(&mut SolanaProof, &mut SvmStatement)| {
        let (mut p, mut s) = ((**proof).clone(), st.clone());
        f(&mut p, &mut s);
        p.verify(config, &s).expect_err("refused")
    };
    assert_eq!(no(&|_, s| s.fee += 1), "the fee or the exits");
    assert_eq!(no(&|_, s| s.after.swap(0, 1)), "an account after");
    assert_eq!(no(&|p, _| p.signatures[0][0] ^= 1), "a signature of the message");
    assert_eq!(no(&|p, _| p.runs.clear()), "an instruction with no run");
    assert_eq!(no(&|p, _| p.runs.get_mut(&0).unwrap().slots[0].2 ^= 1), "Statement(\"memory\")");
    assert_eq!(no(&|p, _| p.runs.get_mut(&0).unwrap().proof.public_io.cu_used += 1), "Statement(\"proof of the run\")");
    assert_eq!(no(&|p, _| p.before[0].lamports += 1), "an account before is not the ledger's");
}

/// Deposits on L1; one batch with a built-in transfer, a run of mainnet's token program, a proved leg
/// of a program account and its upgrade, a child instance's batch that takes a deposit and pays an
/// exit, and an exit to L1; settlement, the claim, a hand-off and a light client.
#[test]
fn deposit_batch_settle_withdraw() {
    let vault = L1::vault_address().to_bytes();
    let spl = load_elf(&root().join("solana-lift/programs/spl_token.so"));
    let (mut w, parent, child) = world(&vault, vec![(TOKEN, spl.clone())]);
    w.registry = registry();
    let (u, holder) = (users(), user(50));
    let (alice, bob, carol) = (addr(&u.alice), addr(&u.bob), addr(&u.carol));
    let (mut n, mut c, code) = (parent_node(&w, parent), child_node(&w, child), w.chains[&child].code());
    begin_with(&mut n, &CHILD, VkDesc::Instance(code).digest(), c.state.commitment());
    let genesis = n.state.commitment();
    let mut l = L1::open(&genesis);
    l.deposit(9_000_000, alice);
    l.deposit(1_000_000, alice);

    let [unrolled, folded] = admissions();
    let floor = unrolled.prog.digest();
    let cell = home(&unrolled.desc(&holder).digest(), Some(&floor), &cell_commitment(1_000), 0);
    let cell_at: Address = cell[..32].try_into().unwrap();
    let t = Instant::now();
    let mut p = n.propose(&w, l.queue());
    p.act(Action::Deposit).unwrap();
    p.act(Action::Deposit).unwrap();
    let keys = [unrolled.desc(&holder), folded.desc(&holder), VkDesc::Instance(code)].map(|d| d.digest());
    keys.iter().for_each(|k| p.act(Action::Register(*k)).unwrap());
    p.act(Action::Create { vk: keys[0], floor: Some(floor), commitment: cell_commitment(1_000), number: 0, admission: Some(unrolled.proof(&holder)) }).unwrap();
    // (a) A transfer by the System program's rule: nothing is run.
    send(&mut p, &u.alice, &[transfer(alice, true, bob, 1_000_000)]).unwrap();
    // (b) A TransferChecked by the token program's bytecode.
    let run = Instant::now();
    send(&mut p, &u.alice, &[token_transfer(&u.alice, &u.bob, 250)]).unwrap();
    println!("the token program's run: {:?}", run.elapsed());
    // (c) The program account takes lamports on a proof of its circuit, has its circuit replaced, and
    // pays some out on a proof of the new one.
    let program_leg = |p: &Proposer<'_>, m: &[u8], by: &Admission, before: u64, delta: i64| {
        let st = p.leg_statement(m, cell, cell_commitment(before - DEBIT), lamports(delta)).unwrap();
        vec![Leg { skip: 0, key: cell, commitment: st.after, deltas: lamports(delta), proof: by.leg(&holder, &st, before) }]
    };
    send_with(&mut p, &u.alice, &[transfer(alice, true, cell_at, 40_000)], |p, m| program_leg(p, m, unrolled, 1_000, 40_000)).unwrap();
    let tx = handover_tx(&parent, &cell, 1, &keys[1]);
    let consent = holder.sign(&tx).to_bytes();
    let auth = Proof::Signed { desc: unrolled.desc(&holder), signature: consent };
    p.act(Action::Upgrade { skip: 0, key: cell, vk: keys[1], auth, admission: Some(folded.proof(&holder)) }).unwrap();
    send_with(&mut p, &u.alice, &[transfer(cell_at, false, bob, 15_000)], |p, m| program_leg(p, m, folded, 808, -15_000)).unwrap();
    // (d) A child's batch: it takes a deposit in, and one of its accounts pays bob in the parent.
    let asked = [into_child(alice, 500_000, carol), transfer(CHILD, false, bob, 120_000)];
    let mut q = c.propose(&w, vec![Deposit::value_back(500_000, solana_key(&carol), addr(&u.alice))]);
    q.act(Action::Deposit).unwrap();
    send(&mut q, &u.carol, &[exit_to(carol, 120_000, bob)]).unwrap();
    let batch = q.finish();
    let inner = published(&batch);
    let after = c.state.commitment();
    send_with(&mut p, &u.alice, &asked, |_, m| {
        let proof = Proof::Instance(Box::new(InstanceProof { chain: code, message: m.to_vec(), batch }));
        vec![Leg { skip: 0, key: solana_key(&CHILD), commitment: after, deltas: lamports(380_000), proof }]
    })
    .unwrap();
    // To L1.
    let recipient = [0xAB; 32];
    send(&mut p, &u.bob, &[exit_to(bob, 700_000, recipient)]).unwrap();
    p.act(Action::Tick).unwrap();
    let batch = p.finish();
    println!("batch of {} actions made in {:?}", batch.actions.len(), t.elapsed());

    // What it left.
    assert_eq!(balance(&n, &alice), 10_000_000 - 1_000_000 - 40_000 - 500_000 - 5 * FEE);
    assert_eq!(balance(&n, &bob), 1_000_000 + 15_000 + 120_000 - 700_000 - FEE);
    let tokens = |k: &Address| n.state.accounts.get(&solana_key(k)).unwrap().unwrap().holds()[1];
    assert_eq!((tokens(&ata(&u.alice)), tokens(&ata(&u.bob))), ((USD, 750), (USD, 250)));
    let v = n.state.accounts.get(&cell).unwrap().unwrap().as_vk().unwrap().clone();
    // A leg, a change of key at its nonce 1, which begins the next generation of one-time keys, and a leg.
    let nonce = dsig_solana_wire::ledger_run::next_first(1).unwrap() + 1;
    assert_eq!((v.vk, v.floor, v.commitment, v.nonce), (keys[1], Some(floor), cell_commitment(616), nonce));
    // Lamports are the vault's, one for one, here and in the child, whose vault is its parent's port.
    assert_eq!((n.state.supply(NATIVE), net(&n.state.vault, NATIVE)), (9_300_000, 9_300_000));
    assert_eq!((c.state.supply(NATIVE), net(&c.state.vault, NATIVE), port(&n, &CHILD)), (380_000, 380_000, 380_000));

    // The committee receives the batch with a registry that has admitted nothing yet.
    let place = l.place();
    let t = Instant::now();
    let (settled, got) = Settled::new(&w, &w.chains[&parent], &place, batch).unwrap();
    println!("published and opened in {:?}: {} B under 144", t.elapsed(), published(&settled.batch).len());
    let (mut w2, ..) = world(&vault, vec![(TOKEN, spl)]);
    w2.registry = registry();
    let t = Instant::now();
    assert_eq!(settled.verify(&w2, &w2.chains[&parent], &place, &genesis).unwrap().post.commitment(), n.state.commitment());
    println!("a member's whole check, admissions included: {:?}", t.elapsed());
    let t = Instant::now();
    settled.verify(&w2, &w2.chains[&parent], &place, &genesis).unwrap();
    println!("the same with the circuits admitted: {:?}", t.elapsed());
    // The child's data is in what the parent published.
    let bytes = published(&settled.batch);
    assert!(bytes.windows(inner.len()).any(|b| b == inner));
    assert_eq!(unmatrix(publish(&bytes).unwrap().1.data()).unwrap(), bytes);

    // L1: two signatures are no quorum of four with one corrupt; three are.
    let h = settled.header;
    assert!(denied(l.settle(&h, &l.certificate(&h, &[0, 1]), true), &[131]));
    let cert = l.certificate(&h, &[0, 2, 3]);
    // The record of the deposit is what the settlement reads: it stays until then.
    let (record, paid) = (l.record(l1::DEPOSIT_SEED, 0), l.payer.pubkey());
    assert!(bad_state(l.close_deposit(0, paid), &[557]));
    let done = l.settle(&h, &cert, true).unwrap();
    println!("settled on L1: {} units", done.compute_units_consumed);
    // Then it is closed, for who paid for it and nobody else, and once.
    let (stranger, rent) = (l.operator.pubkey(), l.svm.minimum_balance_for_rent_exemption(l1::DEPOSIT_LEN));
    assert!(bad_state(l.close_deposit(0, stranger), &[558]));
    let was = l.svm.get_balance(&paid).unwrap();
    let fee = l.close_deposit(0, paid).unwrap().fee;
    assert_eq!(l.svm.get_balance(&paid).unwrap(), was + rent - fee);
    assert!(l.svm.get_account(&record).is_none_or(|a| a.lamports == 0));
    assert!(bad_state(l.close_deposit(0, paid), &[550]));
    assert_eq!((l.vault_u64(l1::V_TAKEN), l.vault_u64(l1::V_EXITED)), (10_000_000, 700_000));
    // Settled once.
    assert!(bad_state(l.settle(&h, &cert, true), &[492]));
    assert_eq!(got.exits, [Exit::pay(recipient, 700_000)]);
    let held = l.svm.get_balance(&l.vault).unwrap();
    // The recipient holds the rent of an empty account already.
    let at = Pubkey::new_from_array(recipient);
    drop(l.svm.airdrop(&at, 1_000_000).unwrap());
    assert!(bad_state(l.claim(&h, &got.exits, 0, 700_001), &[566]), "another amount");
    // The operator settled the batch and paid for its record; the last claim gives that back.
    let (operator, rent) = (l.operator.pubkey(), l.svm.minimum_balance_for_rent_exemption(l1::BATCH_LEN));
    let was = l.svm.get_balance(&operator).unwrap();
    println!("claimed on L1: {} units", l.claim(&h, &got.exits, 0, 700_000).unwrap().compute_units_consumed);
    assert_eq!(l.svm.get_balance(&operator).unwrap(), was + rent);
    assert!(l.svm.get_account(&l.record(l1::BATCH_SEED, h.seq)).is_none_or(|a| a.lamports == 0));
    assert_eq!(l.svm.get_balance(&at), Some(1_700_000));
    assert_eq!(l.svm.get_balance(&l.vault).unwrap(), held - 700_000);
    assert!(bad_state(l.claim(&h, &got.exits, 0, 700_000), &[271]), "claimed twice");

    // A light client that trusts the first committee.
    let key = solana_key(&bob);
    let light = LightProof {
        walk: Vec::new(),
        header: h,
        cert,
        availability: settled.availability.clone(),
        state: n.state.header(),
        path: n.state.accounts.tree().prune([&key]).to_bytes(),
    };
    let account = n.state.accounts.get(&key).unwrap().cloned();
    let took = (0..5)
        .map(|_| {
            let t = Instant::now();
            light_verify(&l.roster, &light, &key, account.as_ref()).unwrap();
            t.elapsed()
        })
        .min()
        .unwrap();
    println!("light client: {took:?}, {} B of samples, {} B of path", light.availability.sample.byte_len(), light.path.len());
    assert!(took.as_millis() < 50, "{took:?}");
    let richer = Account::Svm { lamports: 1 << 40, token: None, data: [0; 50] };
    assert_eq!(light_verify(&l.roster, &light, &key, Some(&richer)), Err(BatchError::Header("account")));
    assert_eq!(light_verify(&l.roster, &light, &key, None), Err(BatchError::Header("account")));
}

// --- Refusals ---

/// 1. Lean `inflation_refused`: a key's owner can sign that it gained a lamport; the kernel does not
/// find it anywhere.
#[test]
fn a_key_mints_nothing() {
    let (w, mut n, holder) = with_foreign(10);
    let u = users();
    let mut p = n.propose(&w, Vec::new());
    // Legs alone: only the key's proof speaks, and it verifies.
    let m = message(p.chain(), 0, &foreign(), &[]);
    let leg = signed_leg(&p, &m, &holder, [3; 50], lamports(1));
    let st = p.leg_statement(&m, solana_key(&foreign()), [3; 50], lamports(1)).unwrap();
    assert!(Verifier::new(&w, p.chain()).leg(&VkDesc::Signer(addr(&holder)).digest(), &st, &leg.proof));
    assert_eq!(refused(p.transaction(m, Vec::new(), vec![leg], [0; 32])), Refused::Unbalanced);
    // Beside a transaction that pays it nothing.
    let r = send_with(&mut p, &u.alice, &[transfer(addr(&u.alice), true, addr(&u.bob), 5)], |p, m| {
        vec![signed_leg(p, m, &holder, [3; 50], lamports(1))]
    });
    assert!(matches!(r, Err(BatchError::Message(_))), "{r:?}");
    // Paid for, it is accepted.
    send_with(&mut p, &u.alice, &[transfer(addr(&u.alice), true, foreign(), 1)], |p, m| {
        vec![signed_leg(p, m, &holder, [3; 50], lamports(1))]
    })
    .unwrap();
}

/// A backend that accepts every proof: what is refused under it, the kernel refuses.
struct Accepts;

impl Backend<()> for Accepts {
    fn builtin(&self, _: &SvmStatement, _: &()) -> bool {
        true
    }
    fn bytecode(&self, _: &SvmStatement, _: &()) -> bool {
        true
    }
    fn leg(&self, _: &Digest, _: &LegStatement, _: &()) -> bool {
        true
    }
    fn handover(&self, _: &Digest, _: &Digest, _: &Key, _: u64, _: &Digest, _: &()) -> bool {
        true
    }
    fn floor(&self, _: &Digest, _: &Digest, _: Option<&()>) -> bool {
        true
    }
}

/// 2. Lean `write_refused`: a mint of a bridged asset, whatever the evidence; the ledger's own mint may
/// issue.
#[test]
fn a_bridged_asset_has_no_mint() {
    let (w, chain, _) = world(&[0x11; 32], Vec::new());
    let (n, config, u) = (parent_node(&w, chain), &w.chains[&chain], users());
    let (bridged, asset_of) = (|a| config.is_bridged(a), |k: &Key| config.asset_of(k));
    let cfg = Rules {
        bridged: &bridged,
        asset_of: &asset_of,
        first: 0,
        deposits: &[],
        empty: config.empty_account(),
        place: None,
        names: &|_| Some(Vec::new()),
        handover_tx: &|k, n, vk| handover_tx(&chain, k, n, vk),
        home: &home,
    };
    let issue = |mint: Address, supply: u64, bobs: u64| {
        let of = |a| config.account_of(&a).unwrap();
        let writes = vec![
            (solana_key(&mint), of(of_token(mint, mint_bytes(supply)))),
            (solana_key(&ata(&u.bob)), of(of_token(ata(&u.bob), token_bytes(&mint, &addr(&u.bob), bobs)))),
        ];
        let e = Exec { tx: [1; 50], writes, evidence: Some(Evidence::Bytecode(())), legs: vec![], exits: vec![], fee: 0 };
        n.state.apply(&cfg, &Accepts, &Action::Exec(e)).map(|_| ())
    };
    assert_eq!(issue(BRIDGED_MINT, 100, 100), Err(Refused::Write));
    assert_eq!(issue(USD_MINT, 1_100, 100), Ok(()));
    assert_eq!(issue(USD_MINT, 1_100, 101), Err(Refused::Unbalanced));
}

/// 3 and 4. Lean's teeth of a port that trusts its child: 1,000 claimed of 10 held, and 10 claimed
/// twice.
#[test]
fn a_child_takes_no_more_than_it_put_in() {
    let (w, mut n, holder) = with_foreign(10);
    let u = users();
    let mut p = n.propose(&w, Vec::new());
    let claim = |p: &mut Proposer<'_>, amount: u64| {
        send_with(p, &u.alice, &[transfer(foreign(), false, addr(&u.bob), amount)], |p, m| {
            vec![signed_leg(p, m, &holder, [4; 50], lamports(-(amount as i64)))]
        })
    };
    assert_eq!(refused(claim(&mut p, 1_000)), Refused::Port);
    claim(&mut p, 6).unwrap();
    assert_eq!(refused(claim(&mut p, 10)), Refused::Port);
    claim(&mut p, 4).unwrap();
    assert_eq!(refused(claim(&mut p, 1)), Refused::Port);
    p.finish();
    assert_eq!((balance(&n, &addr(&u.bob)), port(&n, &foreign())), (10, 0));
    // A child that runs the kernel cannot even make the batch: its own vault does not hold it.
    let (_, _, child) = world(&[0x11; 32], Vec::new());
    let mut c = child_node(&w, child);
    let mut q = c.propose(&w, vec![Deposit::value_back(10_000, solana_key(&addr(&u.carol)), addr(&u.alice))]);
    q.act(Action::Deposit).unwrap();
    let r = send(&mut q, &u.carol, &[exit_to(addr(&u.carol), 6_000, [1; 32])]);
    assert!(matches!(&r, Err(BatchError::Message(m)) if m.starts_with("conservation steps")), "{r:?}");
    send(&mut q, &u.carol, &[exit_to(addr(&u.carol), 5_000, [1; 32])]).unwrap();
}

/// 5. Lean `upgrade_refused`: keys that do not refine the floor, that nobody registered, or that the
/// owner did not agree to.
#[test]
fn an_upgrade_keeps_the_floor() {
    let (mut w, chain, _) = world(&[0x11; 32], Vec::new());
    w.registry = registry();
    let ([unrolled, folded], owner, other) = (admissions(), user(50), user(51));
    let mut n = parent_node(&w, chain);
    let mut p = n.propose(&w, Vec::new());
    let floor = unrolled.prog.digest();
    let cell = home(&unrolled.desc(&owner).digest(), Some(&floor), &cell_commitment(1_000), 0);
    // The circuit without its floor's admission proof, under a name of its own.
    let stranger = VkDesc::Program { prog: floor, circuit: [6; 50], owner: addr(&owner) };
    let plain_key = VkDesc::Signer(addr(&owner));
    for d in [unrolled.desc(&owner), folded.desc(&owner), stranger.clone(), plain_key.clone()] {
        p.act(Action::Register(d.digest())).unwrap();
    }
    let vk = unrolled.desc(&owner).digest();
    let create = |admission| Action::Create { vk, floor: Some(floor), commitment: cell_commitment(1_000), number: 0, admission };
    assert_eq!(refused(p.act(create(None))), Refused::Floor);
    // One circuit's certificate with the other's statement.
    let crossed = Proof::Floor { desc: unrolled.desc(&owner), admission: Some((unrolled.statement.clone(), folded.cert.clone())) };
    assert_eq!(refused(p.act(create(Some(crossed)))), Refused::Floor);
    p.act(create(Some(unrolled.proof(&owner)))).unwrap();
    let upgrade = |to: &VkDesc, by: &SigningKey, admission| {
        let next = to.digest();
        let tx = handover_tx(&chain, &cell, 0, &next);
        let signature = by.sign(&tx).to_bytes();
        let auth = Proof::Signed { desc: unrolled.desc(&owner), signature };
        Action::Upgrade { skip: 0, key: cell, vk: next, auth, admission }
    };
    let bare = |desc: &VkDesc| Some(Proof::Floor { desc: desc.clone(), admission: None });
    assert_eq!(refused(p.act(upgrade(&plain_key, &owner, bare(&plain_key)))), Refused::Floor);
    assert_eq!(refused(p.act(upgrade(&plain_key, &owner, None))), Refused::Floor);
    assert_eq!(refused(p.act(upgrade(&stranger, &owner, bare(&stranger)))), Refused::Floor);
    // Its admission is another key's.
    assert_eq!(refused(p.act(upgrade(&stranger, &owner, Some(folded.proof(&owner))))), Refused::Floor);
    assert_eq!(refused(p.act(upgrade(&folded.desc(&other), &owner, Some(folded.proof(&other))))), Refused::NotRegistered);
    assert_eq!(refused(p.act(upgrade(&folded.desc(&owner), &other, Some(folded.proof(&owner))))), Refused::Handover);
    p.act(upgrade(&folded.desc(&owner), &owner, Some(folded.proof(&owner)))).unwrap();
}

/// 6. Lean `tooth_unsampled_partial_vector_forges_stage0`: published data withheld or misstated.
#[test]
fn published_data_is_bound_and_sampled() {
    let (w, mut n, l) = plain();
    let u = users();
    let chain = &w.chains[&n.chain];
    let mut p = n.propose(&w, vec![Deposit::value(1_000_000, solana_key(&addr(&u.alice)))]);
    p.act(Action::Deposit).unwrap();
    send(&mut p, &u.alice, &[transfer(addr(&u.alice), true, addr(&u.bob), 5)]).unwrap();
    let (s, _) = Settled::new(&w, chain, &l.place(), p.finish()).unwrap();
    let (h, a, bytes) = (s.header, &s.availability, published(&s.batch));
    assert!(a.sample_ok(&h) && a.binds(&h, &bytes));
    let with = |f: &dyn Fn(&mut Availability)| {
        let mut x = a.clone();
        f(&mut x);
        x.sample_ok(&h)
    };
    assert!(!with(&|x| drop(x.sample.x_rows.pop())), "a row withheld");
    assert!(!with(&|x| drop(x.sample.y_cols.pop())), "a column withheld");
    assert!(!with(&|x| x.sample.x_rows[0][0].0 ^= 1), "a row changed");
    assert!(!with(&|x| x.sample.y_r[0] ^= BinExt::ONE), "another partial evaluation");
    assert!(!with(&|x| x.word_vars += 1), "another shape");
    // Another commitment, and other bytes under this one.
    let mut other = bytes.clone();
    *other.last_mut().unwrap() ^= 1;
    assert!(!a.sample_ok(&Header { zoda: publish(&other).unwrap().0, ..h }));
    assert!(!a.binds(&h, &other));
    // The proposer opens its commitment honestly and publishes something else.
    let (_, state) = publish(&bytes).unwrap();
    let lying = Availability { published: panzk_digest(&other), ..Availability::open(&h, &bytes, &state).unwrap() };
    assert!(!lying.binds(&h, &other));
    // The strip an operator signed and that does not open convicts it.
    let operator = user(42);
    let fault = |x: Availability| {
        let signature = operator.sign(&x.published).to_bytes();
        Fault::ZodaStrip { strip: x, signature }
    };
    let opens = |x: &Availability| (x.published.to_vec(), x.sample_ok(&h));
    let judged = |x| judge(&addr(&operator), &h.instance, |_| None, opens, &fault(x));
    let mut bad = a.clone();
    bad.sample.x_rows.pop();
    assert!(judged(bad) && !judged(a.clone()));
}

fn panzk_digest(bytes: &[u8]) -> Digest {
    dsig_field::keccak::digest50_framed(b"solana-squared.published/v1", &[bytes])
}

/// 7. Lean's teeth of hand-offs: signatures on an entry without the roster's size or the closing
/// batch, forged numbers, and too few of them; on L1 and in a light client's walk.
#[test]
fn a_hand_off_signs_every_field() {
    let (w, mut n, mut l) = plain();
    let anchor = l.roster;
    let (s, cert) = tick(&w, &mut n, &l);
    l.settle(&s.header, &cert, true).unwrap();
    let closing = s.header.leaves(&H);
    let members: Vec<SigningKey> = (110..117).map(user).collect();
    let next = Handoff { prev_entry: anchor.digest(&H), prev_closing_batch: closing, ..roster_of(&l.vault, 1, &members, 2) };
    assert_eq!(next.quorum, 5);
    let bytes = next.to_bytes();
    let without = |at: std::ops::Range<usize>| [&bytes[..at.start], &bytes[at.end..]].concat();
    // Tag, instance, epoch, entry before, closing batch, members, then the three numbers.
    let (no_closing, no_size) = (without(80..112), without(144..148));
    let walks = |next: &Handoff, m: &[u8], who: &[usize], closing| {
        follow(&anchor, &[Step { next: *next, closing, cert: sign_all(&l.committee, who, m) }]).is_some()
    };
    assert!(walks(&next, &bytes, &[0, 1, 2], closing));
    assert!(!walks(&next, &no_size, &[0, 1, 2], closing) && !walks(&next, &no_closing, &[0, 1, 2], closing));
    // Signatures for the true roster do not serve one with other numbers, sound on their face.
    let spoof = Handoff { committee_size: 4, fault_bound: 1, quorum: 3, ..next };
    assert!(spoof.numbers_sound() && !walks(&spoof, &bytes, &[0, 1, 2], closing));
    // Nor another history's hand-off here.
    let forked = Handoff { prev_closing_batch: [5; 32], ..next };
    assert!(!walks(&forked, &forked.to_bytes(), &[0, 1, 2], closing));
    assert!(!walks(&next, &bytes, &[0, 1], closing));
    // A fixed count that corrupt members alone reach is refused whoever signs.
    let fixed = Handoff { quorum: 2, ..next };
    assert!(!walks(&fixed, &fixed.to_bytes(), &[0, 1, 2, 3], closing));
    // One key a roster names twice signs once.
    let double = [user(120), user(120)];
    let two = roster_of(&l.vault, 0, &double, 0);
    assert_eq!(two.quorum, 2);
    assert!(two.numbers_sound() && !certified(&two, &bytes, &sign_all(&double, &[0, 1], &bytes)));
    // L1 decides the same.
    assert!(denied(l.hand_off(&next, &no_size, &[0, 1, 2]), &[129]) && denied(l.hand_off(&next, &no_closing, &[0, 1, 2]), &[129]));
    assert!(denied(l.hand_off(&spoof, &bytes, &[0, 1, 2]), &[129]) && denied(l.hand_off(&next, &bytes, &[0, 1]), &[131]));
    assert!(bad_state(l.hand_off(&forked, &forked.to_bytes(), &[0, 1, 2]), &[574]) && bad_state(l.hand_off(&fixed, &fixed.to_bytes(), &[0, 1, 2, 3]), &[575]));
    let step = Step { next, closing, cert: sign_all(&l.committee, &[0, 1, 2], &bytes) };
    println!("handed off on L1: {} units", l.hand_off(&next, &bytes, &[0, 1, 2]).unwrap().compute_units_consumed);
    // The next batch is the new committee's to certify, and a light client follows from its anchor.
    let old = std::mem::replace(&mut l.committee, members);
    l.roster = next;
    let (s, _) = tick(&w, &mut n, &l);
    let m = cert_message(&s.header.digest(&H));
    assert!(denied(l.settle(&s.header, &sign_all(&old, &[0, 1, 2], &m), true), &[120, 121]));
    let cert = sign_all(&l.committee, &[0, 1, 2, 3, 6], &m);
    assert!(certified(&next, &m, &cert) && !certified(&anchor, &m, &cert));
    l.settle(&s.header, &cert, true).unwrap();
    let key = solana_key(&addr(&users().alice));
    let mut light = LightProof {
        walk: vec![step],
        header: s.header,
        cert,
        availability: s.availability,
        state: n.state.header(),
        path: n.state.accounts.tree().prune([&key]).to_bytes(),
    };
    let account = n.state.accounts.get(&key).unwrap();
    light_verify(&anchor, &light, &key, account).unwrap();
    light.walk.clear();
    assert_eq!(light_verify(&anchor, &light, &key, account), Err(BatchError::Header("another instance or epoch")));
}

/// 10. Lean `double_spend_refused` and `no_replay`: a deposit taken twice, a transaction done twice, and
/// an old leg's proof in a new transaction.
#[test]
fn nothing_is_done_twice() {
    let (w, mut n, mut l) = plain();
    let (u, chain) = (users(), n.chain);
    // The first is to an address nobody has an account at; it does not hold up the second.
    l.deposit(4_000, [0x99; 32]);
    l.deposit(300_000, addr(&u.alice));
    let queue = l.queue();
    let mut p = n.propose(&w, queue.clone());
    p.act(Action::Deposit).unwrap();
    p.act(Action::Deposit).unwrap();
    assert_eq!(refused(p.act(Action::Deposit)), Refused::Deposit);
    let (s, _) = Settled::new(&w, &w.chains[&chain], &l.place(), p.finish()).unwrap();
    l.settle(&s.header, &l.certificate(&s.header, &[0, 1, 2]), true).unwrap();
    assert!(l.queue().is_empty());
    // It pays nobody, so there is no record of it.
    assert!(l.svm.get_account(&l.record(l1::BATCH_SEED, 0)).is_none());
    // A committee that takes the old deposit again has a header L1's queue does not know.
    let mut twice = n.clone();
    let mut p = twice.propose(&w, queue);
    p.act(Action::Deposit).unwrap();
    let (s, _) = Settled::new(&w, &w.chains[&chain], &l.place(), p.finish()).unwrap();
    assert!(bad_state(l.settle(&s.header, &l.certificate(&s.header, &[0, 1, 2]), true), &[495]));

    let (w, mut n, holder) = with_foreign(10);
    let mut p = n.propose(&w, Vec::new());
    let m = message(p.chain(), 0, &addr(&u.alice), &[transfer(foreign(), false, addr(&u.bob), 3)]);
    let (leg, signature) = (signed_leg(&p, &m, &holder, [2; 50], lamports(-3)), u.alice.sign(&m).to_bytes());
    p.transaction(m.clone(), vec![signature], vec![leg.clone()], [0; 32]).unwrap();
    assert_eq!(refused(p.transaction(m, vec![signature], vec![leg.clone()], [0; 32])), Refused::Done);
    // The account's state and the amounts are as they were; the nonce and the transaction are not.
    let again = [transfer(foreign(), false, addr(&u.bob), 3), transfer(addr(&u.alice), true, addr(&u.bob), 1)];
    assert_eq!(refused(send_with(&mut p, &u.alice, &again, |_, _| vec![leg.clone()])), Refused::Leg);
    // Two equal transfers are two transactions when their senders number them.
    for nonce in [1, 2] {
        let m = message(p.chain(), nonce, &addr(&u.alice), &[transfer(addr(&u.alice), true, addr(&u.bob), 1)]);
        let signature = u.alice.sign(&m).to_bytes();
        p.transaction(m, vec![signature], Vec::new(), [0; 32]).unwrap();
    }
    p.finish();
    // Nobody uses up alice's transaction with a leg of its own beside none of her accounts.
    let mut p = n.propose(&w, Vec::new());
    let m = message(p.chain(), 3, &addr(&u.alice), &[transfer(addr(&u.alice), true, addr(&u.bob), 1)]);
    let leg = signed_leg(&p, &m, &holder, [9; 50], Vec::new());
    let e = Exec { tx: tx_digest(&m), writes: vec![], evidence: None, legs: vec![leg], exits: vec![], fee: 0 };
    assert_eq!(refused(p.act_with(Action::Exec(e.clone()), Some(m.clone()))), Refused::NotItsAccounts);
    assert_eq!(refused(p.act(Action::Exec(e.clone()))), Refused::NotItsAccounts, "without the message");
    // A proposer that takes it all the same: a receiver runs the same kernel.
    p.act(Action::Tick).unwrap();
    let mut b = p.finish();
    (b.actions, b.messages) = (vec![Action::Exec(e)], vec![m]);
    b.pre = witness(&w.chains[&n.chain], &n.state, &b.actions, &[]);
    let config = &w.chains[&n.chain];
    let r = receive(&w, config, &b, &b.pre.commitment()).unwrap_err();
    assert!(matches!(r, BatchError::Refused(0, Refused::NotItsAccounts, _)), "{r:?}");
    let mut p = n.propose(&w, Vec::new());
    // A transaction of another instance does not run in this one.
    let (other, foreign_chain, _) = world(&[0x12; 32], Vec::new());
    let m = message(&other.chains[&foreign_chain], 0, &addr(&u.alice), &[transfer(addr(&u.alice), true, addr(&u.bob), 1)]);
    let signature = u.alice.sign(&m).to_bytes();
    assert_eq!(refused(p.transaction(m, vec![signature], Vec::new(), [0; 32])), Refused::Evidence);
}

// --- A child as one proof ---

/// A ledger of two accounts under keys, `a` and `b`, and the instance it is.
struct Child {
    chain: StepChain,
    ledger: StepLedger,
    keys: [Keys; 2],
    salt: u64,
}

fn root_of(address: &Address) -> Root {
    step::narrow(&solana_key(address)).unwrap()
}

/// Addresses in the child.
const A: Address = [0xA1; 32];
const B: Address = [0xB2; 32];

fn step_child() -> Child {
    let (w, parent, _) = world(&[0x11; 32], Vec::new());
    step_ledger(w.chains[&parent].child_id(&solana_key(&CHILD)))
}

/// The entry of `n` lamports for `to`, which go back there.
fn entry(to: Root, n: u64) -> Crossing {
    Crossing { data: carried(&to, &[0; 4]), ..Crossing::value(to, n) }
}

/// A ledger with the accounts `A` and `B`, empty, of the instance `id`.
fn step_ledger(id: Digest) -> Child {
    let keys = [21, 22].map(|n| Keys::new([n; 32]));
    let accounts = [A, B].iter().zip(&keys).map(|(k, v)| (root_of(k), step::account(&v.vk(), &[1, 0, 0, 0]))).collect();
    Child { chain: StepChain { id, profile: E80, solana: None, floors: None }, ledger: StepLedger::genesis(accounts, &[]).unwrap(), keys, salt: 0 }
}

impl Child {
    fn batch(&self) -> Batch {
        Batch::new(self.chain.instance(), &self.ledger)
    }

    /// A transaction in which each named account (`0` is `a`) takes its lamports, all signed.
    fn transaction(&mut self, b: &Batch, moves: &[(usize, i64)], exits: Vec<Crossing>) -> Transaction {
        self.salt += 1;
        let salt = [self.salt, 7, 0, 0];
        let key = |i: usize| root_of(&[A, B][i]);
        let tx = tx_of(&salt, &exits, moves.iter().map(|m| key(m.0)));
        let com = [self.salt, 1, 0, 0];
        let leg = |&(i, n): &(usize, i64)| {
            let (key, moves) = (key(i), Moves::lamports(n));
            let nonce = b.ledger().get(&key).unwrap().as_vk().unwrap().nonce;
            let s = self.keys[i].sign(nonce, &b.leg_digest(&tx, &key, &com, &moves).unwrap()).unwrap();
            StepLeg { key, commitment: com, moves, auth: Auth::Signed(s) }
        };
        Transaction { salt, legs: moves.iter().map(leg).collect(), exits, ..Transaction::default() }
    }

    /// Take in 500,000 of alice's for `a`, make `n` transfers of 1,000 to `b`, and pay 120,000 to `to` above.
    fn busy(&mut self, n: usize, to: Address) -> (BatchZk, std::time::Duration) {
        let mut b = self.batch();
        b.deposit_back(root_of(&A), 500_000, root_of(&addr(&users().alice))).unwrap();
        for _ in 0..n {
            let t = self.transaction(&b, &[(0, -1_000), (1, 1_000)], vec![]);
            b.transaction(&t).unwrap();
        }
        let t = self.transaction(&b, &[(0, -120_000)], vec![Crossing::value(root_of(&to), 120_000)]);
        b.transaction(&t).unwrap();
        let t = Instant::now();
        let (z, after) = b.prove(E80, [6; 32]).unwrap();
        self.ledger = after;
        (z, t.elapsed())
    }
}

/// The parent, with 10,000,000 lamports of alice and an account CHILD of the child's instance.
fn with_step_child(c: &Child) -> (World, Node) {
    let (mut w, chain, _) = world(&[0x11; 32], Vec::new());
    w.add_step(c.chain);
    let vk = VkDesc::Step(c.chain.code(&w).unwrap()).digest();
    let (mut n, u) = (parent_node(&w, chain), users());
    begin_with(&mut n, &CHILD, vk, c.ledger.commitment());
    let mut p = n.propose(&w, vec![Deposit::value(10_000_000, solana_key(&addr(&u.alice)))]);
    p.act(Action::Deposit).unwrap();
    p.act(Action::Register(vk)).unwrap();
    p.finish();
    (w, n)
}

fn step_leg(c: &Child, m: &[u8], batch: BatchZk, after: Digest, delta: i64) -> Vec<Leg<Proof>> {
    let proof = Proof::Step(Box::new(StepProof { chain: c.chain.code(&World::default()).unwrap(), message: m.to_vec(), called: vec![], batch, claims: Default::default() }));
    vec![Leg { skip: 0, key: solana_key(&CHILD), commitment: after, deltas: lamports(delta), proof }]
}

/// A child's batch of many transactions settles in its parent as one proof: the parent holds none of its
/// actions. Eight times the child's transactions leave the parent's check about what it was.
#[test]
fn a_child_settles_as_one_proof() {
    let (u, mut cost) = (users(), Vec::new());
    let (alice, bob) = (addr(&u.alice), addr(&u.bob));
    for n in [1, 8] {
        let mut c = step_child();
        let (w, mut parent) = with_step_child(&c);
        let (before, (z, proving)) = (c.ledger.commitment(), c.busy(n, bob));
        let after = c.ledger.commitment();
        assert_eq!((z.acts, z.claims.len()), (n as u64 + 2, 0));
        let asked = [into_child(alice, 500_000, A), transfer(CHILD, false, bob, 120_000)];
        let mut p = parent.propose(&w, Vec::new());
        let mut run = |z: BatchZk, after, delta| send_with(&mut p, &u.alice, &asked, |_, m| step_leg(&c, m, z, after, delta));
        let with = |f: &dyn Fn(&mut BatchZk)| {
            let mut z = z.clone();
            f(&mut z);
            z
        };
        if n == 1 {
            // Another state after, in the leg or in the proof's statement too.
            let mut forged = after;
            forged[0] ^= 1;
            assert_eq!(refused(run(z.clone(), forged, 380_000)), Refused::Leg);
            assert_eq!(refused(run(with(&|z| z.post[0] ^= 1), forged, 380_000)), Refused::Leg);
            // More into the child's port than the message pays it, and a batch that left something unchecked.
            assert!(matches!(run(z.clone(), after, 380_001), Err(BatchError::Message(m)) if m.starts_with("the legs do not move")));
            assert_eq!(refused(run(with(&|z| z.claims.push(Claim::Floor { floor: [1; 4], vk: [1; 4] })), after, 380_000)), Refused::Leg);
        }
        run(z.clone(), after, 380_000).unwrap();
        if n == 1 {
            assert_eq!(refused(run(z.clone(), after, 380_000)), Refused::Done);
        }
        let batch = p.finish();
        assert_eq!((port(&parent, &CHILD), balance(&parent, &bob)), (380_000, 120_000));
        assert_eq!(parent.state.accounts.get(&solana_key(&CHILD)).unwrap().unwrap().as_vk().unwrap().commitment, after);
        // A receiver of the parent's batch.
        receive(&w, &w.chains[&parent.chain], &batch, &batch.pre.commitment()).unwrap();
        let exits = [Exit::pay(bob, 120_000)];
        let deposits = [Deposit::value_back(500_000, solana_key(&A), addr(&u.alice))];
        let took = (0..3)
            .map(|_| {
                let t = Instant::now();
                c.chain.verify(&w, &before, &after, &deposits, &exits, &z, &ClaimBundle::default()).unwrap();
                t.elapsed()
            })
            .min()
            .unwrap();
        println!("child of {} actions: proved in {proving:?}, {} bytes, checked by its parent in {took:?}", z.acts, z.proof.byte_len());
        cost.push(z.proof.byte_len());
    }
    assert!(cost[1] < 2 * cost[0], "{cost:?}");
}

/// Two accounts of one key, with one first state: what the owners of the first signed settles there, and in the second nothing of it does.
#[test]
fn a_childs_batch_is_of_one_account() {
    const TWIN: Address = [0xCE; 32];
    let u = users();
    let (alice, bob) = (addr(&u.alice), addr(&u.bob));
    let mut c = step_child();
    let (mut w, mut parent) = with_step_child(&c);
    let twin = StepChain { id: w.chains[&parent.chain].child_id(&solana_key(&TWIN)), ..c.chain };
    let code = |c: &StepChain, w: &World| c.code(w).unwrap();
    assert_eq!(code(&twin, &w), code(&c.chain, &w));
    assert_ne!(twin.instance(), c.chain.instance());
    w.add_step(twin);
    begin_with(&mut parent, &TWIN, VkDesc::Step(code(&twin, &w)).digest(), c.ledger.commitment());
    let (z, _) = c.busy(1, bob);
    let after = c.ledger.commitment();
    let mut p = parent.propose(&w, Vec::new());
    let mut settle = |at: Address| {
        let mut into = into_child(alice, 500_000, A);
        into.accounts[1].0 = at;
        send_with(&mut p, &u.alice, &[into, transfer(at, false, bob, 120_000)], |_, m| {
            step_leg(&c, m, z.clone(), after, 380_000).into_iter().map(|g| Leg { key: solana_key(&at), ..g }).collect()
        })
    };
    assert_eq!(refused(settle(TWIN)), Refused::Leg);
    settle(CHILD).unwrap();
    assert_eq!(refused(settle(TWIN)), Refused::Leg);
    p.finish();
    assert_eq!((port(&parent, &CHILD), port(&parent, &TWIN)), (380_000, 0));
}

/// The parent's port is what a child can take, whatever ledger it proves things about.
#[test]
fn a_proved_child_takes_no_more_than_its_port() {
    let u = users();
    let bob = addr(&u.bob);
    let mut c = step_child();
    // The child's own operator starts it from a ledger that claims a million nobody put in.
    let mut b = c.batch();
    b.deposit(root_of(&A), 1_000_000).unwrap();
    c.ledger = b.ledger().clone();
    let (w, mut parent) = with_step_child(&c);
    let pay = |c: &mut Child, n: u64| {
        let mut b = c.batch();
        let t = c.transaction(&b, &[(0, -(n as i64))], vec![Crossing::value(root_of(&bob), n)]);
        b.transaction(&t).unwrap();
        b.prove(E80, [8; 32]).unwrap()
    };
    let mut p = parent.propose(&w, Vec::new());
    let mut claim = |c: &mut Child, n: u64| {
        let (z, after) = pay(c, n);
        send_with(&mut p, &u.alice, &[transfer(CHILD, false, bob, n)], |_, m| step_leg(c, m, z, after.commitment(), -(n as i64)))
    };
    assert_eq!(refused(claim(&mut c, 1_000)), Refused::Port, "the proof is good and the port is empty");
    p.finish();
    assert_eq!(balance(&parent, &bob), 0);
    // From a ledger as its parent knows it, the program does not run a payment its vault does not hold.
    let mut c = step_child();
    let mut b = c.batch();
    let t = c.transaction(&b, &[(0, -1_000)], vec![Crossing::value(root_of(&bob), 1_000)]);
    assert!(matches!(b.transaction(&t), Err(StepError::Shape(_) | StepError::Refused)));
}

// --- A child whose batch leaves claims ---

/// A wallet of ML-DSA-65 devices, and a holder's own key, in the child.
const HOLDER: Address = [0x4D; 32];

struct Device {
    sk: ml_dsa::ExpandedSigningKey<ml_dsa::MlDsa65>,
    pk: Vec<u8>,
}

impl Device {
    fn new(n: u8) -> Self {
        let sk = ml_dsa::ExpandedSigningKey::<ml_dsa::MlDsa65>::from_seed(&ml_dsa::Seed::from([n; 32]));
        let pk = sk.verifying_key().encode().as_slice().to_vec();
        Device { sk, pk }
    }

    fn sign(&self, digest: &Digest) -> Vec<u8> {
        self.sk.sign_deterministic(digest, WALLET_CTX).expect("the context fits").encode().as_slice().to_vec()
    }
}

/// A batch of a child that runs Solana programs, being made: the proof of each claim beside it.
struct Claiming {
    b: Batch,
    chain: Chain,
    images: BTreeMap<Address, AccountInfoSnapshot>,
    proofs: Vec<Proof>,
}

impl Claiming {
    /// The transaction of `by`'s message with one leg: `(account, commitment after, lamports in, its proof)`.
    fn send(&mut self, by: &SigningKey, instructions: &[Instruction], leg: Option<(Address, Root, i64, &dyn Fn(Digest) -> Proof)>) {
        let m = message(&self.chain, self.proofs.len() as u64, &addr(by), instructions);
        let mut legs = Vec::new();
        if let Some((k, commitment, lamports, prove)) = leg {
            let (key, moves) = (root_of(&k), Moves::lamports(lamports));
            let tx = claims::message_tx(&self.chain, &m, &[key]).unwrap();
            self.proofs.push(prove(step::wide(&self.b.leg_digest(&tx, &key, &commitment, &moves).unwrap())));
            legs.push(StepLeg { key, commitment, moves, auth: Auth::Claimed });
        }
        let before = message_accounts(&m).unwrap().iter().filter_map(|k| self.images.get(k).cloned()).collect();
        let signature = by.sign(&m).to_bytes();
        let (t, p, after) = claims::solana_transaction(&self.chain, m, vec![signature], before, &Default::default(), legs, [4; 32]).unwrap();
        self.b.transaction(&t).unwrap();
        self.proofs.push(p);
        self.images.extend(after.into_iter().map(|a| (a.pubkey, a)));
    }

    fn deposit(&mut self, to: Address, lamports: u64) {
        self.deposit_back(to, lamports, to);
    }

    fn deposit_back(&mut self, to: Address, lamports: u64, back: Address) {
        self.b.deposit_back(root_of(&to), lamports, root_of(&back)).unwrap();
        if self.b.ledger().get(&root_of(&to)).unwrap().as_vk().is_none() {
            self.images.entry(to).or_insert(wallet(to, 0)).lamports += lamports;
        }
    }
}

/// One proof of a batch and one of each claim it leaves, and the parent settles all of it: a run of mainnet's token program,
/// conservation steps, legs under a post-quantum wallet (its signatures in the leg, and in an aggregate), under an Ed25519 key and
/// under a program's circuit, accounts and keys made in the batch, an upgrade with its consent and floor, and two exits.
#[test]
fn a_child_settles_with_what_it_claims() {
    let (u, holder) = (users(), user(66));
    let (alice, bob, carol) = (addr(&u.alice), addr(&u.bob), addr(&u.carol));
    let (naive, one_row) = (&admissions()[0], &admissions()[1]);
    let short = claims::vk_of;
    let commitment = |v: u64| step::short(&cell_commitment(v));

    // The child: a mint and two token accounts, and a world that knows what it runs.
    let (mut w, parent, _) = world(&[0x11; 32], Vec::new());
    w.registry = registry();
    let programs = vec![(TOKEN, load_elf(&root().join("solana-lift/programs/spl_token.so")))];
    let programs = Programs { deployed: programs, token: TOKEN, reserved: Reserved::runtime(), rent: panzk_zkvm::sbpf_zk_exec::cpi::RENT };
    let chain = Chain { id: w.chains[&parent].child_id(&solana_key(&CHILD)), assets: BTreeMap::new(), bridged: Default::default(), programs, profile: E80 };
    let of = StepChain { id: chain.id, profile: E80, solana: Some(w.add(chain.clone())), floors: None };
    let devices: Vec<Device> = (0..3).map(|i| Device::new(0x30 + i)).collect();
    let keyset = Keyset { need: 2, devices: devices.iter().map(|d| w.devices.add(&d.pk).unwrap()).collect() };
    let images = [
        of_token(USD_MINT, mint_bytes(1_000)),
        of_token(ata(&u.alice), token_bytes(&USD_MINT, &alice, 1_000)),
        of_token(ata(&u.bob), token_bytes(&USD_MINT, &bob, 0)),
    ];
    let accounts = images.iter().map(|a| (root_of(&a.pubkey), step_account(a).unwrap())).collect();
    let ledger = StepLedger::genesis_with(accounts, &[], &[root_of(&USD_MINT)]).unwrap();
    let images = images.into_iter().map(|a| (a.pubkey, a)).collect();
    let mut c = Claiming { b: Batch::new(of.instance(), &ledger), chain, images, proofs: Vec::new() };

    // Register the keys and create their accounts, one with a floor.
    let (pq, signer) = (VkDesc::PqWallet(keyset.clone()), VkDesc::Signer(addr(&holder)));
    for vk in [short(&pq), short(&signer), short(&naive.desc(&u.carol)), short(&one_row.desc(&u.carol))] {
        c.b.register(vk).unwrap();
    }
    let floor = step::short(&naive.prog.digest());
    let wallet_at = at(&c.b.create(short(&pq), None, [1; 4], 0).unwrap());
    let holder_at = at(&c.b.create(short(&signer), None, [1; 4], 0).unwrap());
    let cell_at = at(&c.b.create(short(&naive.desc(&u.carol)), Some(floor), commitment(1_000), 0).unwrap());
    c.proofs.push(naive.proof(&u.carol));
    let mut squat = wallet_at;
    squat[31] ^= 1;
    // The fourth address shares 31 bytes with the wallet. Each gets its own deposit.
    let deposits = [(alice, 120_000), (wallet_at, 30_000), (holder_at, 20_000), (squat, 70_000)];
    for (to, n) in deposits {
        c.deposit_back(to, n, alice);
    }
    assert_eq!(c.b.ledger().get(&root_of(&wallet_at)).unwrap().holds(), [(NATIVE, 30_000)]);
    assert_eq!(c.b.ledger().get(&root_of(&squat)).unwrap().holds(), [(NATIVE, 70_000)]);
    assert!(c.b.exits().is_empty());

    // The token program's run, a transfer, and an exit for carol.
    c.send(&u.alice, &[token_transfer(&u.alice, &u.bob, 250), transfer(alice, true, bob, 7), exit_to(alice, 30_000, carol)], None);
    // Two payments of the wallet, by two devices each: signatures in the leg, and stripped from it.
    let signed = |d: Digest| Proof::PqSigned { desc: pq.clone(), approval: [2, 0].map(|i| (i, devices[i as usize].sign(&d))).to_vec() };
    // Alice also withdraws 70,000 of her own deposit to the parent.
    c.send(&u.alice, &[transfer(wallet_at, false, bob, 3_000), exit_to(alice, 70_000, alice)], Some((wallet_at, [2; 4], -3_000, &signed)));
    let kept = RefCell::new(Vec::new());
    let stripped = |d: Digest| {
        let one = |i: u8| {
            let dev = &devices[i as usize];
            let (c_tilde, s) = strip(&dev.pk, &d, &dev.sign(&d)).expect("a signature of two SampleInBall blocks");
            kept.borrow_mut().push(s);
            (i, c_tilde)
        };
        Proof::PqStripped { desc: pq.clone(), approval: vec![one(0), one(1)] }
    };
    c.send(&u.alice, &[transfer(wallet_at, false, bob, 4_000)], Some((wallet_at, [3; 4], -4_000, &stripped)));
    // The holder and the cell in one transaction of legs alone: the cell's program takes its state down.
    let (tx, com, moves) = (tx_of(&[5; 4], &[], [holder_at, cell_at].iter().map(root_of)), [[4; 4], commitment(1_000 - DEBIT)], [-9i64, 9].map(Moves::lamports));
    let usage = |i: usize| step::wide(&c.b.leg_digest(&tx, &root_of(&[holder_at, cell_at][i]), &com[i], &moves[i]).unwrap());
    let ed = Proof::Signed { desc: signer.clone(), signature: holder.sign(&usage(0)).to_bytes() };
    let circuit = naive.leg_for(&u.carol, &usage(1), 1_000);
    c.proofs.extend([ed, circuit]);
    let legs = (0..2).map(|i| StepLeg { key: root_of(&[holder_at, cell_at][i]), commitment: com[i], moves: moves[i], auth: Auth::Claimed }).collect();
    c.b.transaction(&Transaction { salt: [5; 4], legs, ..Transaction::default() }).unwrap();
    // The cell gets the other circuit of its floor's program, as its owner agrees.
    let next = short(&one_row.desc(&u.carol));
    c.b.upgrade(root_of(&cell_at), next, Auth::Claimed).unwrap();
    let agreed = claims::consent_digest(&of.instance(), &root_of(&cell_at), &next, 1);
    c.proofs.push(Proof::Signed { desc: naive.desc(&u.carol), signature: u.carol.sign(&agreed).to_bytes() });
    c.proofs.push(one_row.proof(&u.carol));

    // The floor at creation, a run, two legs with their steps, two legs, the consent, the floor.
    let made = c.b.claims().to_vec();
    assert_eq!((made.len(), c.proofs.len()), (10, 10));
    assert!(matches!(&c.proofs[1], Proof::Solana(p) if p.runs.len() == 1), "a run of the token program");
    let left = claims::stripped(&w, &of, &made, &c.proofs).unwrap();
    let pq_proof = Aggregate::prove(&w.devices, &left, &kept.borrow(), [6; 32]).unwrap();
    let bundle = ClaimBundle { proofs: c.proofs, pq: Some(pq_proof) };
    let t = Instant::now();
    claims::discharge(&w, &of, &made, &bundle).unwrap();
    println!("{} claims checked in {:?}", made.len(), t.elapsed());

    // No claim is shown by another's proof, none goes without, and no word of one is another's.
    let no = |f: &dyn Fn(&mut Vec<Claim>, &mut ClaimBundle)| {
        let (mut m, mut b) = (made.clone(), bundle.clone());
        f(&mut m, &mut b);
        claims::discharge(&w, &of, &m, &b).expect_err("refused")
    };
    println!("{}", no(&|_, b| drop(b.proofs.pop())));
    println!("{}", no(&|_, b| b.pq = None));
    for i in 0..made.len() - 1 {
        println!("{}", no(&|_, b| b.proofs.swap(i, i + 1)));
    }
    let evidence = |m: &mut Vec<Claim>, f: &dyn Fn(&mut Root, &mut Vec<EvItem>)| {
        let Claim::Evidence { tx, items, .. } = &mut m[1] else { panic!("the run's evidence") };
        f(tx, items);
    };
    // A dollar more to bob; carol's exit to another; and the message again under another digest: its accounts in another order,
    // with the digest of that order.
    assert_eq!(no(&|m, _| evidence(m, &|_, i| {
        let bobs = i.iter_mut().find_map(|i| match i {
            EvItem::Write { key, new: Account::Svm { token: Some((_, n)), .. }, .. } if *key == root_of(&ata(&u.bob)) => Some(n),
            _ => None,
        });
        *bobs.unwrap() += 1;
    })), "claim 1: an account after");
    assert_eq!(no(&|m, _| evidence(m, &|_, i| {
        let Some(EvItem::Exit(Crossing { to, .. })) = i.last_mut() else { panic!("an exit") };
        *to = root_of(&bob);
    })), "claim 1: the exits are not the message's");
    assert_eq!(no(&|m, b| evidence(m, &|tx, i| {
        i.swap(0, 1);
        let Proof::Solana(p) = &b.proofs[1] else { panic!("a run") };
        let keys = i.iter().filter_map(|i| if let EvItem::Write { key, .. } = i { Some(*key) } else { None });
        *tx = tx_of(&claims::message_salt(&p.message), &[Crossing::value(root_of(&carol), 30_000)], keys);
    })), "claim 1: another transaction");

    // One proof of it all, and the parent.
    let after = c.b.ledger().commitment();
    let t = Instant::now();
    let (z, _) = c.b.prove(E80, [6; 32]).unwrap();
    println!("proved in {:?}: {} bytes, {} actions", t.elapsed(), z.proof.byte_len(), z.acts);
    w.add_step(of);
    let code = of.code(&w).unwrap();
    let vk = VkDesc::Step(code).digest();
    let mut n = parent_node(&w, parent);
    begin_with(&mut n, &CHILD, vk, ledger.commitment());
    let mut p = n.propose(&w, vec![Deposit::value(10_000_000, solana_key(&alice))]);
    p.act(Action::Deposit).unwrap();
    // The parent's message makes the child's deposits and pays its exits in order.
    let mut asked = deposits.map(|(to, n)| into_child(alice, n, to)).to_vec();
    asked.push(transfer(CHILD, false, carol, 30_000));
    let leg = |z: &BatchZk, b: &ClaimBundle, m: &[u8]| {
        let proof = StepProof { chain: code, message: m.to_vec(), called: vec![], batch: z.clone(), claims: b.clone() };
        vec![Leg { skip: 0, key: solana_key(&CHILD), commitment: after, deltas: lamports(140_000), proof: Proof::Step(Box::new(proof)) }]
    };
    // Replacing Alice's exit with a refund of entry 3 must fail even with the same recipient and amount.
    asked.push(give_back(alice, 70_000, 3));
    assert_eq!(refused(send_with(&mut p, &u.alice, &asked, |_, m| leg(&z, &bundle, m))), Refused::Leg);
    *asked.last_mut().unwrap() = transfer(CHILD, false, alice, 70_000);
    let mut run = |z: &BatchZk, b: &ClaimBundle| send_with(&mut p, &u.alice, &asked, |_, m| leg(z, b, m));
    // A claim left out with its proof: the batch's proof names them all.
    let (mut fewer, mut without) = (z.clone(), bundle.clone());
    (fewer.claims.remove(0), without.proofs.remove(0));
    assert_eq!(refused(run(&fewer, &without)), Refused::Leg);
    assert_eq!(refused(run(&z, &ClaimBundle::default())), Refused::Leg);
    run(&z, &bundle).unwrap();
    let batch = p.finish();
    // Alice paid 240,000 in and a fee, and withdrew 70,000.
    assert_eq!((port(&n, &CHILD), balance(&n, &carol), balance(&n, &alice)), (140_000, 30_000, 10_000_000 - 240_000 - 5_000 + 70_000));
    let t = Instant::now();
    receive(&w, &w.chains[&n.chain], &batch, &batch.pre.commitment()).unwrap();
    println!("the parent's batch received in {:?}", t.elapsed());
}

// --- Execution on L1 ---

/// Compute units an item takes for each hash it makes, rounded up; what a transaction of items may use, and
/// its bytes.
const HASH_UNITS: usize = 6_000;
const ITEM_UNITS: usize = 1_250_000;
const ITEM_BYTES: usize = 3_600;
/// Values of a signature in one item.
const SHOWN: usize = 52;

/// The hashes an item makes.
fn hashes(item: &[u8]) -> usize {
    use dsig_solana_wire::ledger_run as run;
    match item[0] {
        run::DEPOSIT => 71,
        run::CREDIT | run::CREATE => 76,
        run::REGISTER => 64,
        run::BEGIN | run::EXIT => 4,
        run::LEG => 84,
        run::SHOWN => 4 * item[1] as usize,
        run::KEY_PATH => 10,
        run::END => 64,
        _ => 1,
    }
}

impl L1 {
    fn run_address(&self, salt: u64) -> Pubkey {
        let seeds: [&[u8]; 4] = [dsig_solana_wire::ledger_run::RUN_SEED, self.vault.as_ref(), &self.payer.pubkey().to_bytes(), &salt.to_le_bytes()];
        Pubkey::find_program_address(&seeds, &PROGRAM).0
    }

    /// Begin a run of the vault's next batch at the ledger `from`.
    fn open_run(&mut self, salt: u64, from: &StepLedger) -> Result<Pubkey, String> {
        let run = self.run_address(salt);
        let accounts = vec![AccountMeta::new(self.payer.pubkey(), true), ro(self.vault), rw(run), ro(Pubkey::default())];
        let data = [&[l1::RUN_OPEN][..], &salt.to_le_bytes(), &from.l1_opening()].concat();
        let r = self.send(&[self.ix(accounts, data)], false);
        if r.is_ok() { Ok(run) } else { Err(error_of(r)) }
    }

    fn add_items(&mut self, run: Pubkey, items: &[u8]) -> TransactionResult {
        let accounts = vec![AccountMeta::new(self.payer.pubkey(), true), rw(run)];
        self.send_in(&[self.ix(accounts, [&[l1::RUN_ITEMS][..], items].concat())], false, 1_400_000)
    }

    /// Run `items` in as few transactions as they fit: the compute units of each.
    fn run_batch(&mut self, run: Pubkey, items: &[Vec<u8>]) -> Result<Vec<u64>, String> {
        let (mut units, mut data, mut cost) = (Vec::new(), Vec::new(), 0);
        for (i, item) in items.iter().enumerate() {
            data.extend(item);
            cost += hashes(item) * HASH_UNITS;
            let full = items.get(i + 1).is_none_or(|n| data.len() + n.len() > ITEM_BYTES || cost + hashes(n) * HASH_UNITS > ITEM_UNITS);
            if full {
                let r = self.add_items(run, &std::mem::take(&mut data));
                cost = 0;
                match r {
                    Ok(m) => units.push(m.compute_units_consumed),
                    r => return Err(error_of(r)),
                }
            }
        }
        Ok(units)
    }
}

const DENIED: &str = "InstructionError(1, MissingRequiredSignature)";

/// A vault of a step ledger settles a batch only as this program ran it. The whole committee signs a state
/// the batch does not leave, and exits nobody made; each is refused, though a vault that trusts its quorum
/// pays them.
#[test]
fn l1_runs_a_batch_whatever_the_quorum_signs() {
    use dsig_solana_wire::ledger_run::{self as run, Refused as No};
    let (vault, bob, thief) = (L1::vault_address(), addr(&users().bob), [0x7E; 32]);
    let mut c = step_ledger(solana_key(&vault.to_bytes()));
    let genesis = c.ledger.clone();
    let name: Vec<u8> = c.chain.instance().iter().flat_map(|w| w.to_le_bytes()).collect();
    let mut l = L1::open_with(&genesis.commitment(), name.try_into().unwrap());
    l.deposit(5_000_000, A);
    // Take the deposit in, move 1,000 from `a` to `b`, and pay bob 1,200,000 on L1.
    let mut b = c.batch();
    b.deposit(root_of(&A), 5_000_000).unwrap();
    let t = c.transaction(&b, &[(0, -1_000), (1, 1_000)], vec![]);
    b.transaction(&t).unwrap();
    let t = c.transaction(&b, &[(0, -1_200_000)], vec![Crossing::value(root_of(&bob), 1_200_000)]);
    b.transaction(&t).unwrap();
    let items = b.l1_items(SHOWN).unwrap();
    let r = l.open_run(1, &genesis).unwrap();
    let units = l.run_batch(r, &items).unwrap();
    let (n, bytes) = (items.iter().map(|i| hashes(i)).sum::<usize>(), items.concat().len());
    println!("3 actions run on L1: {} units in {} transactions, at most {}; {n} hashes, {bytes} bytes",
        units.iter().sum::<u64>(), units.len(), units.iter().max().unwrap());

    let at = l.place();
    let header = |l: &L1, after: Digest, exits: &[Exit]| Header {
        instance: at.instance,
        epoch: at.epoch,
        seq: at.seq,
        prev_state: genesis.commitment(),
        post_state: after,
        zoda: publish(&items.concat()).unwrap().0,
        inbox: 1,
        inbox_chain: l.vault_32(l1::V_CHAIN),
        exits_root: exit_tree(&at.instance, at.seq, exits).0,
        exits_total: exits.iter().map(|e| e.amount).sum(),
        tip: at.tip,
        trail: at.trail,
    };
    let exits = [Exit::pay(bob, 1_200_000)];
    let after = b.ledger().commitment();
    let h = header(&l, after, &exits);
    // The state in which `b` has 1,000,000 lamports more, and the batch's own state with a payment to the thief
    // out of the rest of the vault, or instead of bob's.
    let mut richer = b.ledger().clone();
    {
        let mut b = Batch::new(c.chain.instance(), &richer);
        b.deposit(root_of(&B), 1_000_000).unwrap();
        richer = b.ledger().clone();
    }
    let paid = |to, amount| Exit::pay(to, amount);
    let lies = [
        header(&l, richer.commitment(), &exits),
        header(&l, genesis.commitment(), &[]),
        header(&l, after, &[exits[0].clone(), paid(thief, 3_800_000)]),
        header(&l, after, &[paid(thief, 1_200_000)]),
        header(&l, after, &[paid(bob, 1_199_999)]),
        Header { exits_total: 0, ..h },
        Header { inbox: 0, inbox_chain: [0; 32], ..h },
    ];
    let all = [0, 1, 2, 3];
    for (i, lie) in lies.iter().enumerate() {
        assert_eq!(error_of(l.settle_with(lie, &l.certificate(lie, &all), true, &[r])), DENIED, "lie {i}");
    }
    // The control: the same lies to a vault that asks for the quorum alone.
    let mut trusting = L1::open(&genesis.commitment());
    trusting.deposit(5_000_000, A);
    let robbery = &lies[2];
    trusting.settle(robbery, &trusting.certificate(robbery, &all), true).unwrap();
    trusting.claim(robbery, &[exits[0].clone(), paid(thief, 3_800_000)], 1, 3_800_000).unwrap();
    assert_eq!(trusting.svm.get_balance(&Pubkey::new_from_array(thief)), Some(3_800_000));

    // Items that are not what the accounts signed, or not the ledger's.
    let tamper = |l: &mut L1, salt: u64, f: &dyn Fn(&mut Vec<Vec<u8>>)| {
        let r = l.open_run(salt, &genesis).unwrap();
        let mut items = items.clone();
        f(&mut items);
        l.run_batch(r, &items).unwrap_err()
    };
    let no = |e: No| format!("InstructionError(0, Custom({}))", e as u32);
    let first = |items: &[Vec<u8>], tag: u8| items.iter().position(|i| i[0] == tag).unwrap();
    let exit = first(&items, run::EXIT);
    let (leg, end) = (first(&items, run::LEG), first(&items, run::END));
    let bump = |at: usize, by: usize| move |i: &mut Vec<Vec<u8>>| i[at][by] ^= 1;
    // More to the exit than its transaction names, or to another; another commitment than the one signed; a value of a chain; a sibling.
    assert_eq!(tamper(&mut l, 2, &bump(exit, 65)), no(No::Names));
    assert_eq!(tamper(&mut l, 12, &bump(exit, 1)), no(No::Names));
    assert_eq!(tamper(&mut l, 3, &bump(leg, 1 + 192)), no(No::Signature));
    assert_eq!(tamper(&mut l, 4, &bump(leg + 1, 2)), no(No::Signature));
    // Another salt: the digits are other ones, and do not add up.
    assert_eq!(tamper(&mut l, 13, &|i| *i[leg].iter_mut().nth_back(7).unwrap() ^= 1), no(No::Signature));
    assert_eq!(tamper(&mut l, 5, &bump(end, 9)), no(No::Opening));
    // The record of an account richer than it is; no signature; a transaction that leaves out an account it names.
    assert_eq!(tamper(&mut l, 6, &bump(leg, 1 + 5 * 32 + 8)), no(No::Opening));
    assert_eq!(tamper(&mut l, 7, &|i| drop(i.drain(leg + 1..=leg + 1 + run::SIG_CHAINS.div_ceil(SHOWN)))), no(No::Order));
    let begin = first(&items, run::BEGIN);
    assert_eq!(tamper(&mut l, 8, &|i| i[begin][33] ^= 1), no(No::Names));
    // The payment to bob made twice: the second finds the account as the first left it.
    let last = items.iter().rposition(|i| i[0] == run::BEGIN).unwrap();
    assert_eq!(tamper(&mut l, 9, &|i| i.extend_from_within(last..)), no(No::Opening));
    // A run that is not finished, or never took the deposit, is of no batch.
    let half = l.open_run(10, &genesis).unwrap();
    l.run_batch(half, &items[..exit]).unwrap();
    assert_eq!(error_of(l.settle_with(&h, &l.certificate(&h, &all), true, &[half])), DENIED);
    // One begins only at the vault's state, and is added to by who began it.
    assert!(l.open_run(11, b.ledger()).unwrap_err().contains("InvalidAccountData"));
    let meta = vec![AccountMeta::new(l.operator.pubkey(), true), rw(half)];
    let ix = l.ix(meta, vec![l1::RUN_ITEMS, run::TICK]);
    assert!(error_of(l.send(&[ix], true)).contains("MissingRequiredSignature"));

    // The run without the quorum, the quorum without the run, and both.
    assert!(denied(l.settle_with(&h, &l.certificate(&h, &[0, 1]), true, &[r]), &[131]));
    assert!(error_of(l.settle(&h, &l.certificate(&h, &all), true)).contains("InvalidInstructionData"));
    let done = l.settle_with(&h, &l.certificate(&h, &[0, 1, 2]), true, &[r]).unwrap();
    println!("settled on L1 beside its run: {} units", done.compute_units_consumed);
    l.claim(&h, &exits, 0, 1_200_000).unwrap();
    assert_eq!(l.svm.get_balance(&Pubkey::new_from_array(bob)), Some(1_200_000));
    // The run is of that batch alone; its rent goes back.
    let next = Header { seq: 1, prev_state: after, exits_root: exit_tree(&h.instance, 1, &[]).0, exits_total: 0, trail: h.leaves(&H), ..h };
    assert_eq!(error_of(l.settle_with(&next, &l.certificate(&next, &all), true, &[r])), DENIED);
    let was = l.svm.get_balance(&l.payer.pubkey()).unwrap();
    let close = l.ix(vec![AccountMeta::new(l.payer.pubkey(), true), rw(r)], vec![l1::RUN_CLOSE]);
    l.send(&[close], false).unwrap();
    assert!(l.svm.get_balance(&l.payer.pubkey()).unwrap() > was);
}

/// Someone deposits to be in the way: to an address that begins as an account of the ledger does. It is in nobody's: it makes an account of its own, as the deposit behind it does, to an address nobody had. A deposit to no 32-byte address the vault refuses.
#[test]
fn l1_takes_in_a_deposit_made_to_be_in_the_way() {
    let (vault, bob) = (L1::vault_address(), addr(&users().bob));
    let c = step_ledger(solana_key(&vault.to_bytes()));
    let genesis = c.ledger.clone();
    let name: Vec<u8> = c.chain.instance().iter().flat_map(|w| w.to_le_bytes()).collect();
    let mut l = L1::open_with(&genesis.commitment(), name.try_into().unwrap());
    let mut squat = A;
    squat[31] ^= 1;
    l.deposit(2_000_000, squat);
    l.deposit(3_000_000, bob);
    let mut long = solana_key(&A);
    long[40] = 1;
    let data = [&[l1::DEPOSIT][..], &1u64.to_le_bytes(), &long].concat();
    let record = l.record(l1::DEPOSIT_SEED, 2);
    let accounts = vec![AccountMeta::new(l.payer.pubkey(), true), rw(l.vault), rw(record), ro(Pubkey::default())];
    assert!(error_of(l.send(&[l.ix(accounts, data)], false)).contains("InvalidInstructionData"));

    let queue: Vec<Crossing> = l.queue().iter().map(|d| d.crossing().unwrap()).collect();
    let mut b = c.batch();
    queue.iter().for_each(|x| b.deposit(x.to, x.n).unwrap());
    let r = l.open_run(1, &genesis).unwrap();
    let units = l.run_batch(r, &b.l1_items(SHOWN).unwrap()).unwrap();
    println!("two deposits run on L1: {units:?} units");
    let h = Header { inbox: 2, ..header_of(&l, &genesis.commitment(), b.ledger().commitment(), &[]) };
    l.settle_with(&h, &l.certificate(&h, &[0, 1, 2]), true, &[r]).unwrap();
    for (k, n) in [(squat, 2_000_000), (bob, 3_000_000)] {
        assert_eq!(b.ledger().get(&root_of(&k)).unwrap().holds(), [(NATIVE, n)]);
    }

    // The same queue taken in by a proof, in the room that has every kind of item.
    let (counts, programs) = room("open");
    let (proof, after) = b.prove_l1(Opening1::EVERYDAY, &counts, [5; 32]).unwrap();
    let words = proof.words().unwrap();
    let digest = H.keccak256(&[&[0xFF; 4][..], machine::bytes(&proof.key(&programs).unwrap())].concat());
    let mut l = L1::open_with(&genesis.commitment(), step_name(&c, &[digest]));
    l.svm.airdrop(&l.payer.pubkey(), 1_000_000_000_000).unwrap();
    l.deposit(2_000_000, squat);
    l.deposit(3_000_000, bob);
    let key = l.seal(&proof, &programs);
    let (check, _) = l.upload(&key, &words, 50);
    let (checked, _) = l.check(&key, check, &words).unwrap();
    println!("two deposits by proof: {} units in {} transactions", checked.units, checked.calls);
    l.tell(check, &queue, &[], &[digest]).unwrap();
    let h = Header { inbox: 2, ..header_of(&l, &genesis.commitment(), after.commitment(), &[]) };
    l.settle_with(&h, &l.certificate(&h, &[0, 1, 2]), true, &[check]).unwrap();
}

// --- A proof checked on L1 ---

use dsig_solana_wire::keccak::Keccak256Oracle as _;
use dsig_solana_wire::semvm::machine::{self, Refused as Unchecked, k as key_word};
use dsig_solana_wire::semvm::pieces::{self, PIECE};
use dsig_solana_wire::semvm::settle;
use dsig_solana_wire::wire;
use dsig_binfield::BinTarget;
use panzk_zkvm::sem_vm::ChainOpening;
use panzk_zkvm::solana_squared::step::l1::{L1Proof, Opening1, Programs as RoomPrograms, ROOMS};

/// What a call that checks spends, by its count; what its transaction may use, by the validator's.
const CRANK: u32 = 1_350_000;
const CRANK_LIMIT: u32 = 1_350_000;
/// Bytes of a proof or a key in one transaction.
const CHUNK: usize = 3_600;
/// Deposits or exits told in one call.
const FLOWS: usize = 12;

/// A key on L1, with the rows of circuits it names, and what it cost to put the key there.
struct L1Key {
    words: Vec<u64>,
    account: Pubkey,
    book: Pubkey,
    digest: [u8; 32],
    uploads: usize,
}

/// The bytes of a proof that its payer writes: those from the first word on that is not the key's.
fn written<'a>(key: &[u64], proof: &'a [u64]) -> &'a [u8] {
    machine::bytes(&proof[machine::written_from(key)..])
}

/// Transactions and compute units.
#[derive(Clone, Copy, Debug, Default)]
struct Spent {
    calls: usize,
    units: u64,
    most: u64,
}

impl Spent {
    fn add(&mut self, r: TransactionResult) -> Result<(), String> {
        let units = match r {
            Ok(m) => m.compute_units_consumed,
            r => return Err(error_of(r)),
        };
        *self = Spent { calls: self.calls + 1, units: self.units + units, most: self.most.max(units) };
        Ok(())
    }
}

/// The program's refusal, as a transaction of one instruction reports it.
fn no(e: Unchecked) -> String {
    format!("InstructionError(0, Custom({}))", e as u32)
}

/// Whether a check ended in the refusal `e`, of whichever of its transaction's instructions.
fn refused_by<T>(r: Result<T, String>, e: Unchecked) -> bool {
    r.is_err_and(|r| r.starts_with("InstructionError(") && r.ends_with(&format!(", Custom({}))", e as u32)))
}

/// Where the rooms' shapes and programs are.
fn rooms_at() -> std::path::PathBuf {
    std::env::var_os("SSQ_L1_DIR").map_or_else(|| root().join("panzk/crates/panzk-zkvm/artifacts/sem_vm/solana_squared_l1"), Into::into)
}

/// What the keys of the room `name` are made of.
fn room_programs(name: &str) -> RoomPrograms {
    RoomPrograms::read(&rooms_at(), name).unwrap()
}

/// The counts of the room `name`, and what the keys of its proofs are made of.
fn room(name: &str) -> (panzk_zkvm::sem_vm::SemTileCounts, RoomPrograms) {
    (ROOMS.iter().find(|r| r.0 == name).unwrap().1.counts().unwrap(), room_programs(name))
}

/// One bit of a word changed, and the grinding done again: a proof whose transcript a verifier follows up to what the word says.
fn changed(key: &[u64], book: &[u64], proof: &[u64], at: usize) -> Vec<u64> {
    let mut w = proof.to_vec();
    w[at] ^= 1 << 9;
    // The transcript up to the turn that absorbs the nonce, its last word: the check's own, run over the changed words with nothing
    // asked of them, so that what it lays for the claim batch is laid as L1 would.
    let nonce = key[key_word::ABSORBED] as usize - 1;
    let state = machine::state_words(key).unwrap();
    let mut check = vec![0u64; state + w.len()];
    (check[machine::c::MAGIC], check[machine::c::PHASE], check[machine::c::PROOF]) = (machine::CHECK_MAGIC, machine::PROGRAM, w.len() as u64);
    check[state..].copy_from_slice(&w);
    let (chain, consumed, from) = machine::transcript_at(&H, key, book, &mut check, nonce as u64).unwrap();
    // The turn it stops before is the nonce's, which absorbs the nonce and whatever the proof has between the last draw and it.
    assert!(from <= nonce);
    w[nonce] = (0..)
        .find(|x| {
            w[nonce] = *x;
            let first = H.keccak256_slices(&[&[4, 0, consumed, b'D', b'R', b'G', b'F', b'1'], machine::bytes(&chain), machine::bytes(&w[from..=nonce])]);
            u64::from_le_bytes(first[..8].try_into().unwrap()) << 44 == 0
        })
        .unwrap();
    w
}

impl L1 {
    /// Seal the key of `proof`'s room, and the rows it names unless they are there.
    fn seal(&mut self, proof: &L1Proof, programs: &RoomPrograms) -> L1Key {
        self.seal_key(proof.key(programs).unwrap(), &programs.book)
    }

    fn seal_key(&mut self, words: Vec<u64>, book: &[u64]) -> L1Key {
        let book = self.seal_words(book).0;
        let (account, digest, uploads) = self.seal_words(&words);
        L1Key { words, account, book, digest, uploads }
    }

    /// Seal words: their account, their digest and the transactions that took.
    fn seal_words(&mut self, words: &[u64]) -> (Pubkey, [u8; 32], usize) {
        let payload = [&[0xFF; 4][..], machine::bytes(words)].concat();
        let (payer, salt) = (self.payer.pubkey(), H.keccak256(&payload));
        let account = Pubkey::find_program_address(&[wire::VK_SEED, payer.as_ref(), &salt], &PROGRAM).0;
        let uploads = payload.len().div_ceil(CHUNK) + 2;
        if self.svm.get_account(&account).is_some_and(|a| a.data.len() > payload.len()) {
            return (account, salt, uploads);
        }
        let of = |l: &L1, accounts, data| l.ix(accounts, data);
        let signer = AccountMeta::new(payer, true);
        let data = [&[wire::OP_INIT_VK][..], &salt, &(payload.len() as u32).to_le_bytes()].concat();
        let init = of(self, vec![signer.clone(), rw(account), ro(Pubkey::default())], data);
        self.send(&[init], false).unwrap();
        for (i, chunk) in payload.chunks(CHUNK).enumerate() {
            let data = [&[wire::OP_WRITE_VK][..], &((i * CHUNK) as u32).to_le_bytes(), chunk].concat();
            self.send(&[of(self, vec![signer.clone(), rw(account)], data)], false).unwrap();
        }
        let freeze = of(self, vec![signer, rw(account)], vec![wire::OP_FREEZE_VK]);
        // It hashes the whole payload.
        self.send_in(&[freeze], false, 1_400_000).unwrap();
        (account, salt, uploads)
    }

    /// Make the account of a check of `proof`.
    fn upload(&mut self, key: &L1Key, proof: &[u64], salt: u8) -> (Pubkey, Spent) {
        let new = Keypair::new_from_array([salt; 32]);
        let space = 8 * (machine::state_words(&key.words).unwrap() + proof.len());
        let lamports = self.svm.minimum_balance_for_rent_exemption(space);
        let data = [&0u32.to_le_bytes()[..], &lamports.to_le_bytes(), &(space as u64).to_le_bytes(), PROGRAM.as_ref()].concat();
        let payer = AccountMeta::new(self.payer.pubkey(), true);
        let make = L1Instruction { program_id: Pubkey::default(), accounts: vec![payer.clone(), AccountMeta::new(new.pubkey(), true)], data };
        let open = self.ix(vec![payer.clone(), ro(key.account), rw(new.pubkey())], [&[l1::CHECK_OPEN][..], &pieces::id(written(&key.words, proof))].concat());
        self.svm.expire_blockhash();
        let config = v1::TransactionConfig::empty().with_compute_unit_limit(100_000).with_loaded_accounts_data_size_limit(64 << 20);
        let m = v1::Message::try_compile_with_config(&self.payer.pubkey(), &[make, open], self.svm.latest_blockhash(), config).unwrap();
        let tx = VersionedTransaction::try_new(VersionedMessage::V1(m), &[&self.payer, &new]).unwrap();
        let mut spent = Spent::default();
        spent.add(self.svm.send_transaction(tx)).unwrap();
        (new.pubkey(), spent)
    }

    /// Write piece `i` of the proof that the check's payer calls `id`.
    fn write(&self, check: Pubkey, id: &[u8; 8], i: usize, piece: &[u8]) -> L1Instruction {
        let data = [&[l1::CHECK_WRITE][..], id, &(i as u32).to_le_bytes(), piece].concat();
        self.ix(vec![AccountMeta::new(self.payer.pubkey(), true), rw(check)], data)
    }

    /// Write `more` of a check's proof, a piece and its number, and go on with it over what is there.
    fn crank(&mut self, key: &L1Key, check: Pubkey, id: &[u8; 8], more: Option<(usize, &[u8])>) -> TransactionResult {
        let accounts = vec![AccountMeta::new(self.payer.pubkey(), true), ro(key.account), ro(key.book), rw(check)];
        let data = [&[l1::CHECK_CRANK][..], &CRANK.to_le_bytes(), &[0; 4]].concat();
        let write = more.map(|(i, piece)| self.write(check, id, i, piece));
        let all: Vec<_> = write.into_iter().chain([self.ix(accounts, data)]).collect();
        self.send_in(&all, false, CRANK_LIMIT)
    }

    /// Words of a check's proof that are there, in order from the first.
    fn words_there(&self, check: Pubkey) -> u64 {
        let d = self.svm.get_account(&check).unwrap().data;
        let head: Vec<u64> = d[..8 * machine::c::LEN].chunks_exact(8).map(|w| u64::from_le_bytes(w.try_into().unwrap())).collect();
        machine::there(&head)
    }

    fn phase(&self, check: Pubkey) -> u64 {
        let d = self.svm.get_account(&check).unwrap().data;
        u64::from_le_bytes(d[8 * machine::c::PHASE..][..8].try_into().unwrap())
    }

    /// Check `proof`, or say how it is refused: each call writes the next of its pieces and goes on over those there, from the
    /// first word that is not the key's ([`machine::written_from`]). With what was spent, the units of the calls that began in the
    /// program, in the ring switch's weight, and in the openings.
    fn check(&mut self, key: &L1Key, check: Pubkey, proof: &[u64]) -> Result<(Spent, [u64; 3]), String> {
        let (mut spent, mut parts) = (Spent::default(), [0; 3]);
        let bytes = written(&key.words, proof);
        let (id, mut rest) = (pieces::id(bytes), bytes.chunks(PIECE).enumerate());
        while self.phase(check) != machine::DONE {
            let d = self.svm.get_account(&check).unwrap().data;
            let head: Vec<u64> = d[..8 * machine::c::LEN].chunks_exact(8).map(|w| u64::from_le_bytes(w.try_into().unwrap())).collect();
            let part = if machine::weighing(&key.words, &head) { 1 } else if head[machine::c::PHASE] <= machine::PROGRAM { 0 } else { 2 };
            let more = rest.next();
            let before = spent.units;
            spent.add(self.crank(key, check, &id, more)).map_err(|e| {
                println!("call {} of the check, phase {}: {e}", spent.calls, head[machine::c::PHASE]);
                e
            })?;
            parts[part] += spent.units - before;
        }
        Ok((spent, parts))
    }

    /// Tell what the batch took in and paid, and that it is the vault's next.
    fn tell(&mut self, check: Pubkey, deposits: &[Crossing], exits: &[Crossing], keys: &[[u8; 32]]) -> Result<Spent, String> {
        let accounts = vec![AccountMeta::new(self.payer.pubkey(), true), ro(self.vault), rw(check)];
        let mut spent = Spent::default();
        for (kind, list) in [(settle::DEPOSIT, deposits), (settle::EXIT, exits)] {
            for some in list.chunks(FLOWS) {
                let data = [vec![l1::CHECK_FLOWS, kind], some.iter().flat_map(Crossing::to_bytes).collect()].concat();
                spent.add(self.send_in(&[self.ix(accounts.clone(), data)], false, CRANK_LIMIT))?;
            }
        }
        let data = [&[l1::CHECK_SETTLE][..], keys.as_flattened()].concat();
        spent.add(self.send(&[self.ix(accounts, data)], false))?;
        Ok(spent)
    }
}

/// A batch of a vault: take in 20,000,000 for `a`, then `n` times move 1,000 from `a` to `b` and pay 1,000,000 to `to`.
struct Paid {
    batch: Batch,
    deposits: Vec<Crossing>,
    exits: Vec<Crossing>,
}

fn paid(c: &mut Child, n: usize, to: Address) -> Paid {
    let mut b = c.batch();
    b.deposit(root_of(&A), 20_000_000).unwrap();
    for _ in 0..n {
        let t = c.transaction(&b, &[(0, -1_000), (1, 1_000)], vec![]);
        b.transaction(&t).unwrap();
        let t = c.transaction(&b, &[(0, -1_000_000)], vec![Crossing::value(root_of(&to), 1_000_000)]);
        b.transaction(&t).unwrap();
    }
    Paid { batch: b, deposits: vec![entry(root_of(&A), 20_000_000)], exits: vec![Crossing::value(root_of(&to), 1_000_000); n] }
}

/// A hundred actions of 126 signed legs: the deposit, 27 transfers of two legs, 9 payments to `to` and 63 transactions of one leg
/// that moves nothing.
fn hundred(c: &mut Child, to: Address) -> Paid {
    let mut b = c.batch();
    b.deposit(root_of(&A), 20_000_000).unwrap();
    for i in 0..99 {
        let t = match i % 11 {
            0..3 if i < 99 => c.transaction(&b, &[(0, -1_000), (1, 1_000)], vec![]),
            3 if i / 11 < 12 => c.transaction(&b, &[(0, -1_000_000)], vec![Crossing::value(root_of(&to), 1_000_000)]),
            _ => c.transaction(&b, &[(i % 2, 0)], vec![]),
        };
        b.transaction(&t).unwrap();
    }
    Paid { batch: b, deposits: vec![entry(root_of(&A), 20_000_000)], exits: vec![Crossing::value(root_of(&to), 1_000_000); 9] }
}

fn header_of(l: &L1, genesis: &Digest, after: Digest, exits: &[Exit]) -> Header {
    let at = l.place();
    Header {
        instance: at.instance,
        epoch: at.epoch,
        seq: at.seq,
        prev_state: *genesis,
        post_state: after,
        zoda: publish(b"the batch's items").unwrap().0,
        inbox: l.vault_u64(l1::V_DEPOSITS),
        inbox_chain: l.vault_32(l1::V_CHAIN),
        exits_root: exit_tree(&at.instance, at.seq, exits).0,
        exits_total: exits.iter().map(|e| e.amount).sum(),
        tip: at.tip,
        trail: at.trail,
    }
}

fn step_name(c: &Child, keys: &[[u8; 32]]) -> [u8; 32] {
    settle::name(&H, &c.chain.instance(), keys.as_flattened())
}

/// A batch with its proof for L1, by which a vault settles that has the name of the instance and of the proof's key: on either program, as a network that settles by proofs does.
struct ByProof {
    proof: L1Proof,
    programs: RoomPrograms,
    digest: [u8; 32],
    /// The ledger after it.
    last: StepLedger,
}

impl ByProof {
    /// In the room that networks have.
    fn of(batch: Batch) -> Self {
        let (counts, programs) = room("open");
        let (proof, last) = batch.prove_l1(Opening1::of_room("open"), &counts, [5; 32]).unwrap();
        let digest = H.keccak256(&[&[0xFF; 4][..], machine::bytes(&proof.key(&programs).unwrap())].concat());
        ByProof { proof, programs, digest, last }
    }

    /// The vault of the ledger of `instance` that begins as `genesis`.
    fn vault(&self, instance: &Root, genesis: &StepLedger) -> L1 {
        let mut l = L1::open_with(&genesis.commitment(), settle::name(&H, instance, &self.digest));
        l.svm.airdrop(&l.payer.pubkey(), 1_000_000_000_000).unwrap();
        l
    }

    /// L1 checks the proof and is told what the batch took in and paid.
    fn checked(&self, l: &mut L1, salt: u8, deposits: &[Crossing], exits: &[Crossing]) -> Pubkey {
        let (key, words) = (l.seal(&self.proof, &self.programs), self.proof.words().unwrap());
        let (check, _) = l.upload(&key, &words, salt);
        l.check(&key, check, &words).unwrap();
        if deposits.is_empty() && exits.is_empty() {
            // The first word of what there is says which batch of the vault it is, also when there is nothing.
            let ix = l.ix(vec![AccountMeta::new(l.payer.pubkey(), true), ro(l.vault), rw(check)], vec![l1::CHECK_FLOWS, 1]);
            l.send(&[ix], false).unwrap();
        }
        l.tell(check, deposits, exits, &[self.digest]).unwrap();
        check
    }
}

/// What a batch cost L1: compute units, transactions and bytes sent.
#[derive(Clone, Copy, Debug, Default)]
struct Cost {
    units: u64,
    transactions: usize,
    bytes: usize,
}

/// Prove the batch `pairs` describes (a number of transfers and payments, or the hundred actions) in the room `name` with `opening`,
/// have L1 check the proof and settle the batch by it. With `run`, also what running the same batch on L1 costs.
fn settle_by_proof(name: &str, pairs: Option<usize>, opening: Opening1, run: bool) -> (Cost, Option<Cost>) {
    let (vault, bob) = (L1::vault_address(), addr(&users().bob));
    let mut c = step_ledger(solana_key(&vault.to_bytes()));
    let p = match pairs {
        Some(n) => paid(&mut c, n, bob),
        None => hundred(&mut c, bob),
    };
    settle_paid(name, &c, 1 + pairs.map_or(99, |n| 2 * n), p, opening, run)
}

/// Prove the batch `p` of `actions` actions of a ledger like `c`, whose exits are all to bob, and settle it by the proof.
fn settle_paid(name: &str, c: &Child, actions: usize, p: Paid, opening: Opening1, run: bool) -> (Cost, Option<Cost>) {
    let (vault, bob) = (L1::vault_address(), addr(&users().bob));
    let genesis = step_ledger(solana_key(&vault.to_bytes())).ledger;
    let (counts, programs) = room(name);
    let Paid { batch, deposits, exits } = p;
    let items = batch.l1_items(SHOWN).unwrap();
    let t = Instant::now();
    let (proof, after) = batch.prove_l1(opening, &counts, [5; 32]).unwrap();
    let proved = t.elapsed();
    let words = proof.words().unwrap();
    // The key names the vault, so it is made before there is one.
    let digest = {
        let words = proof.key(&programs).unwrap();
        H.keccak256(&[&[0xFF; 4][..], machine::bytes(&words)].concat())
    };
    let mut l = L1::open_with(&genesis.commitment(), step_name(c, &[digest]));
    l.svm.airdrop(&l.payer.pubkey(), 1_000_000_000_000).unwrap();
    deposits.iter().for_each(|d| l.deposit(d.n, A));
    let key = l.seal(&proof, &programs);
    assert_eq!(key.digest, digest);
    let (check, opened) = l.upload(&key, &words, 50);
    let (checked, [program, weight, openings]) = l.check(&key, check, &words).unwrap();
    assert!(checked.most <= CRANK_LIMIT as u64);
    let told = l.tell(check, &deposits, &exits, &[key.digest]).unwrap();
    let above: Vec<Exit> = exits.iter().map(|e| Exit::pay(bob, e.n)).collect();
    let h = header_of(&l, &genesis.commitment(), after.commitment(), &above);
    let mut settled = Spent::default();
    settled.add(l.settle_with(&h, &l.certificate(&h, &[0, 1, 2]), true, &[check])).unwrap();
    l.claim(&h, &above, exits.len() - 1, 1_000_000).unwrap();
    assert_eq!(l.svm.get_balance(&Pubkey::new_from_array(bob)), Some(1_000_000));
    let cost = Cost { units: opened.units + checked.units + told.units + settled.units, transactions: opened.calls + checked.calls + told.calls + 1, bytes: 8 * (words.len() - machine::written_from(&key.words)) };
    println!(
        "{name} room, {actions} actions, {:?} at 2^-{}: proved in {proved:?}; {} queries, {} bytes of proof; written and checked in {} calls, {} units ({program} in the program, {weight} in the ring switch's weight, {openings} in the openings), at most {}; told in {}, settled in {}: {} units, {} transactions. Key: {} bytes, {} transactions once",
        opening.target,
        opening.shape.log_inv_rate,
        key.words[key_word::QUERIES],
        cost.bytes,
        checked.calls,
        checked.units,
        checked.most,
        told.units,
        settled.units,
        cost.units,
        cost.transactions,
        8 * key.words.len(),
        key.uploads
    );
    // What the check took goes back, the lamports of its account.
    let was = l.svm.get_balance(&l.payer.pubkey()).unwrap();
    let close = l.ix(vec![AccountMeta::new(l.payer.pubkey(), true), rw(check)], vec![l1::CHECK_CLOSE]);
    l.send(&[close], false).unwrap();
    assert!(l.svm.get_balance(&l.payer.pubkey()).unwrap() > was);
    // The same batch run on L1.
    let ran = run.then(|| {
        let mut r = L1::open_with(&genesis.commitment(), c.chain.instance().iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<_>>().try_into().unwrap());
        r.deposit(20_000_000, A);
        let run = r.open_run(1, &genesis).unwrap();
        let units = r.run_batch(run, &items).unwrap();
        let cost = Cost { units: units.iter().sum(), transactions: units.len(), bytes: items.concat().len() };
        println!("  {actions} actions run on L1: {} units in {} transactions, {} bytes", cost.units, cost.transactions, cost.bytes);
        cost
    });
    (cost, ran)
}

/// Exits 0 and 1 of the batch under `h` are of `n` lamports each to the settler. `worker` carried the batch and `signer`, another,
/// signed its settlement: the first is paid, once for each, and neither `signer` nor the name itself is.
fn pays_who_carried(l: &mut L1, h: &Header, exits: &[Exit], n: u64, worker: Pubkey, signer: Pubkey) {
    assert_ne!(worker, signer);
    let name = Pubkey::new_from_array(l1::SETTLER);
    l.svm.airdrop(&name, 1_000_000).unwrap();
    let held = [worker, signer, name].map(|k| l.svm.get_balance(&k).unwrap());
    for to in [signer, name, Pubkey::new_from_array([0x7E; 32])] {
        assert!(bad_state(l.claim_to(h, exits, 0, n, to.to_bytes()), &[554, 566]), "{to}");
    }
    assert!(bad_state(l.claim_to(h, exits, 0, n + 1, worker.to_bytes()), &[274]), "another amount");
    // The claims are sent by the payer, who pays their fees: the vault's lamports say what was paid.
    let vault = l.svm.get_balance(&l.vault).unwrap();
    l.claim_to(h, exits, 0, n, worker.to_bytes()).unwrap();
    let after = l.svm.get_balance(&worker).unwrap();
    assert!(after > held[0], "{after} after {}", held[0]);
    assert!(bad_state(l.claim_to(h, exits, 0, n, worker.to_bytes()), &[275]), "claimed twice");
    // The record stays while an exit is left, and goes with the last.
    let record = l.record(l1::BATCH_SEED, h.seq);
    assert!(l.svm.get_account(&record).is_some_and(|a| a.data.len() == l1::BATCH_LEN));
    l.claim_to(h, exits, 1, n, worker.to_bytes()).unwrap();
    assert!(l.svm.get_account(&record).is_none_or(|a| a.lamports == 0));
    assert_eq!(l.svm.get_balance(&l.vault).unwrap(), vault - 2 * n);
    // The signer settled it, and has the record's rent back and nothing else.
    let rent = l.svm.minimum_balance_for_rent_exemption(l1::BATCH_LEN);
    assert_eq!([signer, name].map(|k| l.svm.get_balance(&k).unwrap()), [held[1] + rent, held[2]]);
}

/// The operator signs the settlement of a batch that somebody else ran. What the batch pays its settler goes to who ran it.
#[test]
fn a_run_pays_who_carried_it() {
    let vault = L1::vault_address();
    let mut c = step_ledger(solana_key(&vault.to_bytes()));
    let genesis = c.ledger.clone();
    let name: Vec<u8> = c.chain.instance().iter().flat_map(|w| w.to_le_bytes()).collect();
    let mut l = L1::open_with(&genesis.commitment(), name.try_into().unwrap());
    l.deposit(20_000_000, A);
    let Paid { batch, exits, .. } = paid(&mut c, 2, l1::SETTLER);
    let r = l.open_run(1, &genesis).unwrap();
    l.run_batch(r, &batch.l1_items(SHOWN).unwrap()).unwrap();
    let above: Vec<Exit> = exits.iter().map(|e| Exit::pay(l1::SETTLER, e.n)).collect();
    let h = header_of(&l, &genesis.commitment(), batch.ledger().commitment(), &above);
    l.settle_with(&h, &l.certificate(&h, &[0, 1, 2]), true, &[r]).unwrap();
    let (worker, signer) = (l.payer.pubkey(), l.operator.pubkey());
    pays_who_carried(&mut l, &h, &above, 1_000_000, worker, signer);
}

/// The same of a batch whose proof somebody else had checked.
#[test]
fn a_check_pays_who_carried_it() {
    let vault = L1::vault_address();
    let mut c = step_ledger(solana_key(&vault.to_bytes()));
    let genesis = c.ledger.clone();
    let (counts, programs) = room("large");
    let Paid { batch, deposits, exits } = paid(&mut c, 2, l1::SETTLER);
    let (proof, after) = batch.prove_l1(Opening1::EVERYDAY, &counts, [5; 32]).unwrap();
    let words = proof.words().unwrap();
    let digest = H.keccak256(&[&[0xFF; 4][..], machine::bytes(&proof.key(&programs).unwrap())].concat());
    let mut l = L1::open_with(&genesis.commitment(), step_name(&c, &[digest]));
    l.svm.airdrop(&l.payer.pubkey(), 1_000_000_000_000).unwrap();
    l.deposit(20_000_000, A);
    let key = l.seal(&proof, &programs);
    let (check, _) = l.upload(&key, &words, 50);
    l.check(&key, check, &words).unwrap();
    l.tell(check, &deposits, &exits, &[key.digest]).unwrap();
    let above: Vec<Exit> = exits.iter().map(|e| Exit::pay(l1::SETTLER, e.n)).collect();
    let h = header_of(&l, &genesis.commitment(), after.commitment(), &above);
    l.settle_with(&h, &l.certificate(&h, &[0, 1, 2]), true, &[check]).unwrap();
    let (worker, signer) = (l.payer.pubkey(), l.operator.pubkey());
    pays_who_carried(&mut l, &h, &above, 1_000_000, worker, signer);
}

impl L1 {
    /// Fill the order `terms` by `invoice` for `payee`, or have it expire.
    fn order(&mut self, terms: &[u8], fill: Option<(&[u8], [u8; 20])>, operator: bool) -> TransactionResult {
        use dsig_solana_wire::vault_order as order;
        let by = if operator { self.operator.pubkey() } else { self.payer.pubkey() };
        let id = H.keccak256_slices(&[b"DRGXC/TERMS/v1", terms]);
        let record = Pubkey::find_program_address(&[order::MAGIC, &id], &PROGRAM).0;
        let mut accounts = vec![AccountMeta::new(by, true), rw(self.vault)];
        let mut data = [&[order::EXPIRE][..], &GENESIS, terms].concat();
        if let Some((invoice, payee)) = fill {
            accounts.push(rw(self.record(l1::DEPOSIT_SEED, self.vault_u64(l1::V_DEPOSITS))));
            data[0] = order::FILL;
            data.extend([invoice, &payee].concat());
        }
        accounts.extend([ro(Pubkey::default()), rw(record)]);
        self.send(&[self.ix(accounts, data)], operator)
    }

    fn outcome(&self, terms: &[u8]) -> Option<(Pubkey, Vec<u8>)> {
        use dsig_solana_wire::vault_order as order;
        let id = H.keccak256_slices(&[b"DRGXC/TERMS/v1", terms]);
        let k = Pubkey::find_program_address(&[order::MAGIC, &id], &PROGRAM).0;
        self.svm.get_account(&k).filter(|a| a.owner == PROGRAM).map(|a| (k, a.data))
    }

    fn at_time(&mut self, unix: i64) {
        let mut c: solana_clock::Clock = self.svm.get_sysvar();
        c.unix_timestamp = unix;
        self.svm.set_sysvar(&c);
    }
}

const GENESIS: [u8; 32] = [0x6E; 32];

/// An order's one record: a fill in time with its deposit, or an expiry after it; and of two solvers one is paid. The deposit is the terms', so
/// when the committee dies before it is taken in, its lamports go to whom the terms name and not to the solver.
#[test]
fn an_order_is_filled_once_or_expires() {
    // `ORDER_RECORDS` names a directory for the records and calls, if somebody wants them.
    orders(std::env::var_os("ORDER_RECORDS").as_ref().map(std::path::Path::new));
}

/// The escrow on the other chain, by its bytes, takes the call that funds each of those orders and settles by the record that this program left of it (Lean `OrderEscrowRun`).
#[test]
#[ignore = "runs the Lean project's evm-order-escrow, which EVM_ORDER_ESCROW names"]
fn the_escrow_settles_by_the_records() {
    let run = std::env::var_os("EVM_ORDER_ESCROW").expect("EVM_ORDER_ESCROW: the executable evm-order-escrow of dreggference/lean");
    let dir = std::env::temp_dir().join(format!("orders-of-the-escrow-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    orders(Some(&dir));
    let ran = std::process::Command::new(run).arg(&dir).status().unwrap();
    // The gate of proved roots reads the same calls, and passes its own run (Lean `WhirOrderGateRun`).
    let gate = std::env::var_os("EVM_ORDER_GATE").expect("EVM_ORDER_GATE: the executable evm-order-gate of dreggference/lean");
    let stated = std::process::Command::new(&gate).arg("statement").arg(&dir).status().unwrap();
    let dry = std::process::Command::new(&gate).arg("dry").status().unwrap();
    assert!(ran.success(), "the escrow does not settle by them");
    assert!(stated.success() && dry.success(), "the gate of proved roots: statement {stated}, dry {dry}");
    records_envelope(&dir);
    let admitted = std::process::Command::new(&gate).arg("run").arg(&dir).status().unwrap();
    assert!(admitted.success(), "the two transactions did not admit the batch and settle the orders");
    // Jaune reports every transaction including the deliberate reverts. Its type-2 encoding
    // reserves full-width signatures and fees. An old executable cannot silently skip the check.
    let report = std::fs::read_to_string(dir.join("transactions.tsv")).unwrap();
    let mut admission = Vec::new();
    for line in report.lines() {
        let [name, gas, data, signed]: [&str; 4] = line.split('\t').collect::<Vec<_>>().try_into().unwrap();
        let [gas, data, signed] = [gas, data, signed].map(|s| s.parse::<u64>().unwrap());
        assert!(gas < 1 << 24 && data < signed && signed < 131_072, "transaction limits: {line}");
        if matches!(name, "stageFront" | "admitBatch") {
            println!("{name} used {gas} gas, {data} calldata bytes, at most {signed} signed bytes");
            admission.push(name);
        }
    }
    assert_eq!(admission, ["stageFront", "admitBatch"]);
    std::fs::remove_dir_all(&dir).unwrap();
}

/// `records.batch.j128.env` in `dir`, as `erc8551_screen <dir> j128` writes it: the key's length, the key, and a proof of the batch that
/// `evm-order-gate statement` stated there (`records.wprg`, `records.pub`, `records.batch.in`).
fn records_envelope(dir: &std::path::Path) {
    use dsig_solana_wire::pcs::SolanaSecurityTier;
    use dsig_solana_wire::prover::{encode_vk_payload, prove_solana_slab_with_tier, solve_lean_wprg_trace, verify_solana_slab_host};
    use dsig_solana_wire::wprg::WprgView;
    let read = |name: &str| std::fs::read(dir.join(name)).unwrap();
    let (wprg, public) = (read("records.wprg"), read("records.pub"));
    assert_eq!(public[0], 0, "one copy of the circuit");
    let circuit = WprgView::parse(&wprg).expect("a WPRG circuit");
    let inputs: Vec<u64> = read("records.batch.in").chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect();
    let trace = solve_lean_wprg_trace(&circuit, &inputs).expect("every row defines a word");
    let publics: Vec<(u16, u64)> = public[1..].chunks_exact(2).map(|c| u16::from_le_bytes([c[0], c[1]])).map(|w| (w, trace[w as usize])).collect();
    let (vk, vk_digest) = encode_vk_payload(&wprg, &[], &[]);
    let proved = prove_solana_slab_with_tier(&vk, &trace, &publics, SolanaSecurityTier::EvmJohnson128, &[0x5a; 32]);
    assert_eq!(proved.vk_digest, vk_digest);
    verify_solana_slab_host(&vk, &proved).expect("the host verifier accepts");
    let mut envelope = (vk.len() as u32).to_be_bytes().to_vec();
    envelope.extend_from_slice(&vk);
    envelope.extend_from_slice(&proved.proof_bytes);
    std::fs::write(dir.join("records.batch.j128.env"), envelope).unwrap();
}

/// The orders on L1; into `out`, if there is one, the terms and the record of the filled one and of the expired one, and what the escrow is called with.
fn orders(out: Option<&std::path::Path>) {
    use dsig_solana_wire::vault_order::{self as order, Ask, Invoice, Order, Outcome, escrow};
    let (buyer, buyers_ledger_account) = (addr(&users().carol), A);
    let vault = L1::vault_address();
    let c = step_ledger(solana_key(&vault.to_bytes()));
    let name: Vec<u8> = c.chain.instance().iter().flat_map(|w| w.to_le_bytes()).collect();
    let mut l = L1::open_with(&c.ledger.commitment(), name.try_into().unwrap());
    let scope = order::scope(&H, &PROGRAM.to_bytes(), &GENESIS, &vault.to_bytes());
    let invoice = Invoice { scope, amount: 5_000_000, to: solana_key(&buyers_ledger_account), back: buyer };
    let terms = |i: &Invoice, n: u8| {
        Ask { origin: [0x0E; 32], nullifier: [n; 32], wei: 1_000_000_000_000_000, maker: [0xAA; 20], expiry: 1_000, bus: [n; 48], nonce: [n; 32] }.terms(&H, i)
    };
    let (t, b, payee) = (terms(&invoice, 1), invoice.encode(), [0xEE; 20]);
    let failed = |r: TransactionResult| r.is_err();
    l.at_time(1_000);
    // Before its time is over it does not expire; and it is not filled by another deposit than its own, or for nobody.
    assert!(failed(l.order(&t, None, false)));
    let theirs = Invoice { back: l.payer.pubkey().to_bytes(), ..invoice }.encode();
    assert!(failed(l.order(&t, Some((&theirs, payee)), false)), "the solver names itself");
    assert!(failed(l.order(&t, Some((&b, [0; 20])), false)));
    assert_eq!((l.outcome(&t), l.vault_u64(l1::V_DEPOSITS)), (None, 0));
    let held = l.svm.get_balance(&l.vault).unwrap();
    let units = l.order(&t, Some((&b, payee)), false).unwrap().compute_units_consumed;
    println!("an order filled on L1: {units} units");
    assert_eq!(l.svm.get_balance(&l.vault).unwrap(), held + 5_000_000);
    let queue = l.queue();
    assert_eq!((queue.len(), queue[0].amount, queue[0].to), (1, 5_000_000, solana_key(&buyers_ledger_account)));
    let read = |l: &L1, t: &[u8]| Outcome::decode(&Order::parse(&H, t, &scope).unwrap(), &l.outcome(t).unwrap().1).unwrap();
    let filled = Outcome { intent_id: H.keccak256_slices(&[b"DRGXC/TERMS/v1", &t]), kind: order::FILLED, timestamp: 1_000, payer: l.payer.pubkey().to_bytes(), payee };
    assert_eq!(read(&l, &t), filled);
    l.svm.expire_blockhash();
    assert!(failed(l.order(&t, Some((&b, [0xDD; 20])), true)), "another solver, the same order");
    // The same invoice in another order is another deposit.
    let late = terms(&invoice, 2);
    l.at_time(1_001);
    assert!(failed(l.order(&late, Some((&b, payee)), false)), "too late");
    assert!(failed(l.order(&t, None, true)), "a filled order does not expire");
    l.order(&late, None, true).unwrap();
    assert_eq!(read(&l, &late).kind, order::EXPIRED);
    l.at_time(1_000);
    assert!(failed(l.order(&late, Some((&b, payee)), false)), "an expired order is not filled");
    assert_eq!((l.vault_u64(l1::V_DEPOSITS), read(&l, &t)), (1, filled));
    if let Some(dir) = out {
        for (name, t) in [("filled", &t), ("expired", &late)] {
            let (at, data) = l.outcome(t).unwrap();
            let record = [&PROGRAM.to_bytes()[..], &GENESIS, &at.to_bytes(), &data].concat();
            let settle = escrow::settle(t, &PROGRAM.to_bytes(), &GENESIS, &at.to_bytes(), &read(&l, t));
            assert!(settle.ends_with(&record), "the call has the record as the program left it");
            for (of, bytes) in [("terms", &t[..]), ("record", &record), ("fund", &escrow::fund(t)), ("settle", &settle)] {
                std::fs::write(dir.join(format!("{name}.{of}")), bytes).unwrap();
            }
        }
    }
    // The committee dies with the deposit in the queue.
    l.warp(l.vault_u64(l1::V_LEASE_SLOTS) + l.vault_u64(l1::V_WIND_SLOTS) + 1);
    l.wind_out().unwrap();
    assert!(l.reclaim(0, l.payer.pubkey().to_bytes()).is_err(), "the solver");
    l.reclaim(0, buyer).unwrap();
    assert_eq!(l.svm.get_balance(&Pubkey::new_from_array(buyer)), Some(5_000_000));
    // A frozen vault takes no fill, and lets an order expire.
    let last = terms(&invoice, 3);
    l.at_time(999);
    assert!(failed(l.order(&last, Some((&b, payee)), false)));
    l.at_time(1_001);
    l.order(&last, None, false).unwrap();
}

/// L1 checks a real proof of a batch and settles it, in transactions below 1.35M units each, the proof written by the same
/// transactions that check it (a node sends each piece and each call by itself, which is about twice as many: `l1_settle::check`). What that costs hardly grows with the batch, so past some length it is less than running the batch
/// there: at twenty-one actions in units and transactions, and in bytes from about twenty-eight, a leg's signature being 4,432 bytes
/// (`l1_checks_the_proof_of_a_hundred_actions`). And an opening at the Common128 target, of fewer queries, costs less than one at Everyday80.
#[test]
fn l1_checks_the_proof_of_a_batch() {
    let (few, _) = settle_by_proof("small", Some(1), Opening1::EVERYDAY, true);
    let (some, _) = settle_by_proof("large", Some(1), Opening1::EVERYDAY, false);
    let (many, ran) = settle_by_proof("large", Some(10), Opening1::EVERYDAY, true);
    let (common, _) = settle_by_proof("large", Some(10), Opening1::COMMON, false);
    // One key, three actions or twenty-one: one cost.
    assert!(few.units < some.units && many.units.abs_diff(some.units) < some.units / 20);
    let ran = ran.unwrap();
    assert!(many.units < ran.units && many.transactions < ran.transactions);
    assert!(common.units < many.units && common.transactions < many.transactions && common.bytes < many.bytes);
}

/// A hundred actions in one batch, checked by proof and run: the proof's cost is that of twenty-one, the run's is five times its own.
#[test]
#[ignore = "runs a hundred actions on L1"]
fn l1_checks_the_proof_of_a_hundred_actions() {
    let at = |log_inv_rate| Opening1 { target: BinTarget::Common128, shape: ChainOpening { log_inv_rate, ..ChainOpening::EVEN } };
    let (plain, ran) = settle_by_proof("huge", None, Opening1::EVERYDAY, true);
    let (common, _) = settle_by_proof("huge", None, Opening1::COMMON, false);
    // A code of lower rate has fewer queries, and its prover a longer codeword: 2^-5 is what this room's fits in 14 GB.
    let (steep, _) = settle_by_proof("huge", None, at(5), false);
    let ran = ran.unwrap();
    assert!(4 * plain.units < ran.units && 4 * plain.transactions < ran.transactions && 2 * plain.bytes < ran.bytes);
    assert!(steep.units < common.units && common.units < plain.units && steep.transactions < common.transactions);
}

/// At the Common128 target L1 settles in the small room and in the large, at rates `2^-4` and `2^-6`, and in the room of every kind of
/// item. The lower rate takes fewer transactions and fewer bytes.
#[test]
fn l1_checks_the_proof_at_each_rate() {
    let at = |log_inv_rate| Opening1 { target: BinTarget::Common128, shape: ChainOpening { log_inv_rate, ..ChainOpening::EVEN } };
    let (few, _) = settle_by_proof("small", Some(1), Opening1::COMMON, false);
    settle_by_proof("small", Some(1), at(6), false);
    let (some, _) = settle_by_proof("large", Some(1), Opening1::COMMON, false);
    let (many, _) = settle_by_proof("large", Some(10), Opening1::COMMON, false);
    let (steep, _) = settle_by_proof("large", Some(10), at(6), false);
    settle_by_proof("open", Some(10), at(6), false);
    assert!(few.units < some.units && many.units.abs_diff(some.units) < some.units / 20);
    assert!(steep.transactions < many.transactions && steep.bytes < many.bytes);
}

/// L1 refuses a proof with a word changed, wherever the word is, though the prover grinds for its change; and with a good proof, a
/// header that says anything else, whoever signs it.
#[test]
fn l1_refuses_a_changed_proof_and_takes_the_header_from_its_key() {
    let (vault, bob, thief) = (L1::vault_address(), addr(&users().bob), [0x7E; 32]);
    let mut c = step_ledger(solana_key(&vault.to_bytes()));
    let genesis = c.ledger.clone();
    let (counts, programs) = room("small");
    let Paid { batch, deposits, exits } = paid(&mut c, 1, bob);
    let (proof, after) = batch.prove_l1(Opening1::COMMON, &counts, [5; 32]).unwrap();
    let words = proof.words().unwrap();
    let digest = H.keccak256(&[&[0xFF; 4][..], machine::bytes(&proof.key(&programs).unwrap())].concat());
    // A second key the vault names, which nobody has.
    let keys = [[3; 32], digest];
    let mut l = L1::open_with(&genesis.commitment(), step_name(&c, &keys));
    l.svm.airdrop(&l.payer.pubkey(), 1_000_000_000_000).unwrap();
    l.deposit(20_000_000, A);
    let key = l.seal(&proof, &programs);

    // Where each part of the transcript starts, from the shape the key's programs are of: its header is of other words.
    let cursors = std::fs::read_to_string(rooms_at().join("small/cursors.txt")).unwrap();
    let starts: Vec<(&str, usize)> = cursors.lines().filter(|l| !l.starts_with('#')).map(|l| (l.split(' ').next().unwrap(), l.split(' ').nth(1).unwrap().parse().unwrap())).collect();
    let header = key.words[key_word::HEADER] as usize;
    // The words the claim batch absorbs first are none of a proof's: those after them are as many places earlier.
    let laid = proof.laid().unwrap();
    let part = |name: &str, more: usize| {
        let at = header + starts.iter().find(|s| s.0 == name).unwrap().1 - starts[0].1 + more;
        assert!(!laid.contains(&at), "{name}: a word L1 lays");
        if at < laid.start { at } else { at - laid.len() }
    };
    let statement = key.words[key_word::STATEMENT] as usize;
    let absorbed = key.words[key_word::ABSORBED] as usize;
    let (program, tree) = (Unchecked::Program, Unchecked::Root);
    for (i, (what, at, want)) in [
        ("a round of the regions' sum-check", part("regions", 20), program),
        ("a pointer link", part("arena_link", 40), program),
        ("the adjacent link", part("adjacent_link", 30), program),
        ("the wiring", part("wiring", 100), program),
        ("a round of the claim batch", part("end", laid.len() + 4), program),
        ("the opening's sum-check", part("opening_start", machine::LIMBS * 64 + 3), program),
        ("a committed fiber", absorbed + 77, tree),
        ("a sibling of the last tree", words.len() - 2, tree),
        ("the root after", statement + 11, program),
        ("the digest of the exits", statement + 28, program),
    ]
    .into_iter()
    .enumerate()
    {
        let bad = changed(&key.words, &programs.book, &words, at);
        let (check, _) = l.upload(&key, &bad, 60 + i as u8);
        assert!(refused_by(l.check(&key, check, &bad), want), "{what}");
    }
    // A proof cut short.
    let short = &words[..words.len() - 1];
    let (check, _) = l.upload(&key, short, 81);
    assert!(refused_by(l.check(&key, check, short), Unchecked::Length));

    // The good proof, in pieces from the last to the first, each written twice. Calls between them find nothing to go on with until the first is there.
    // Where the header's words are the key's the check takes the key's, whatever is written there.
    let mut w = words.clone();
    for i in [header - 100, statement + 10] {
        w[i] ^= 1;
    }
    let bytes = written(&key.words, &w);
    let (id, n) = (pieces::id(bytes), pieces::count(bytes.len()));
    let (check, _) = l.upload(&key, &w, 82);
    for i in (0..n).rev() {
        assert_eq!(l.words_there(check), machine::written_from(&key.words) as u64);
        l.crank(&key, check, &id, Some((i, &bytes[pieces::range(i, bytes.len()).unwrap()]))).unwrap();
        let again = l.write(check, &id, i, &bytes[pieces::range(i, bytes.len()).unwrap()]);
        l.send(&[again], false).unwrap();
    }
    assert_eq!(l.words_there(check), w.len() as u64);
    // A piece that is there stays, one of another proof is refused, and nobody but the payer goes on with the check.
    let before = l.svm.get_account(&check).unwrap().data;
    for i in [0, n - 1] {
        let other = vec![1; pieces::range(i, bytes.len()).unwrap().len()];
        let same_name = l.write(check, &id, i, &other);
        l.send(&[same_name], false).unwrap();
        assert!(l.svm.get_account(&check).unwrap().data == before);
        let another = l.write(check, &pieces::id(&other), i, &other);
        assert!(l.send(&[another], false).is_err());
    }
    let other = l.ix(vec![AccountMeta::new(l.operator.pubkey(), true), ro(key.account), ro(key.book), rw(check)], [&[l1::CHECK_CRANK][..], &CRANK.to_le_bytes(), &[0; 4]].concat());
    assert!(l.send_in(&[other], true, CRANK_LIMIT).is_err());
    let all = [0, 1, 2, 3];
    let above = |to: Address, amount| Exit::pay(to, amount);
    let good = [above(bob, 1_000_000)];
    let h = header_of(&l, &genesis.commitment(), after.commitment(), &good);
    // Not before it is checked, nor before its flows are told.
    assert_eq!(error_of(l.settle_with(&h, &l.certificate(&h, &all), true, &[check])), DENIED);
    assert!(l.tell(check, &deposits, &exits, &keys).is_err());
    while l.phase(check) != machine::DONE {
        l.crank(&key, check, &id, None).unwrap();
    }
    // One more finds it done.
    l.crank(&key, check, &id, None).unwrap();
    assert_eq!(error_of(l.settle_with(&h, &l.certificate(&h, &all), true, &[check])), DENIED);

    // Told of other flows than the proof's, or of keys the vault does not name, it is no batch of the vault's.
    let snapshot = l.svm.get_account(&check).unwrap();
    let to_thief = vec![Crossing::value(root_of(&thief), 1_000_000)];
    for (d, e, by, why) in [
        (&deposits, &to_thief, &keys[..], Unchecked::Flows),
        (&deposits, &vec![], &keys[..], Unchecked::Flows),
        (&deposits, &vec![exits[0], to_thief[0]], &keys[..], Unchecked::Flows),
        (&vec![entry(root_of(&A), 20_000_001)], &exits, &keys[..], Unchecked::Flows),
        (&deposits, &exits, &[digest][..], Unchecked::Key),
        (&deposits, &exits, &[digest, keys[0]][..], Unchecked::Key),
    ] {
        assert_eq!(l.tell(check, d, e, by).unwrap_err(), no(why));
        l.svm.set_account(check, snapshot.clone()).unwrap();
    }
    l.tell(check, &deposits, &exits, &keys).unwrap();

    // The whole committee signs a richer state, no change, a payment more, one to the thief, a smaller one, and no deposit.
    let mut richer = after.clone();
    {
        let mut b = Batch::new(c.chain.instance(), &richer);
        b.deposit(root_of(&B), 1_000_000).unwrap();
        richer = b.ledger().clone();
    }
    let was = genesis.commitment();
    let of = |after, exits: &[Exit]| header_of(&l, &was, after, exits);
    let lies = [
        of(richer.commitment(), &good),
        of(was, &[]),
        of(after.commitment(), &[good[0].clone(), above(thief, 4_000_000)]),
        of(after.commitment(), &[above(thief, 1_000_000)]),
        of(after.commitment(), &[above(bob, 999_999)]),
        Header { exits_total: 0, ..h },
        Header { inbox: 0, inbox_chain: [0; 32], ..h },
    ];
    for (i, lie) in lies.iter().enumerate() {
        assert_eq!(error_of(l.settle_with(lie, &l.certificate(lie, &all), true, &[check])), DENIED, "lie {i}");
    }
    // The proof without the quorum, the quorum without the proof, and both; and the same proof is of no later batch.
    assert!(denied(l.settle_with(&h, &l.certificate(&h, &[0, 1]), true, &[check]), &[131]));
    assert!(error_of(l.settle(&h, &l.certificate(&h, &all), true)).contains("InvalidInstructionData"));
    l.settle_with(&h, &l.certificate(&h, &all), true, &[check]).unwrap();
    let next = Header { seq: 1, prev_state: after.commitment(), exits_root: exit_tree(&h.instance, 1, &[]).0, exits_total: 0, trail: h.leaves(&H), ..h };
    assert_eq!(error_of(l.settle_with(&next, &l.certificate(&next, &all), true, &[check])), DENIED);
}

/// A key whose program is `ops`, after the lists `lists`, on one turn of the transcript that takes `absorbed` words and draws
/// `draws`, and a second that waits for eight words more: the program ends waiting for it.
/// Words that a priced key's transcript takes last, two pieces of them. The last piece is never written, so the program stops before them.
const UNWRITTEN: usize = 2 * PIECE / 8;

fn priced_key(lists: &[u16], ops: &[u16], absorbed: usize, draws: usize, scalars: &[u64]) -> Vec<u64> {
    use dsig_solana_wire::semvm::key;
    let mut k = vec![0u64; key_word::LEN];
    (k[key_word::MAGIC], k[key_word::ABSORBED], k[key_word::DRAWS], k[key_word::REGS]) = (machine::KEY_MAGIC, (absorbed + UNWRITTEN) as u64, draws as u64, 3_000);
    // A header of eight words, and the least opening there is, of one query and one fold: the program never comes to it.
    (k[key_word::HEADER], k[key_word::STATEMENT_LEN], k[key_word::ROOT]) = (8, 4, 4);
    (k[key_word::DOMAIN], k[key_word::STAGES], k[key_word::QUERIES], k[key_word::STAGE_VARS]) = (2, 1, 1, 1);
    let mut table = |at: usize, words: Vec<u64>| {
        k[at] = k.len() as u64;
        k.extend(words);
    };
    let ops: Vec<u16> = lists.iter().chain(ops).copied().chain([machine::op::WORD as u16, absorbed as u16, 0, 0, 0, 0, machine::op::END as u16]).collect();
    table(key_word::OPS, ops.chunks(4).map(|c| c.iter().rev().fold(0, |w, u| w << 16 | *u as u64)).collect());
    table(key_word::TURNS, key::packed(&[[absorbed as u64, draws as u64], [UNWRITTEN as u64, 0]], None));
    table(key_word::SCALARS, scalars.iter().map(|x| key::scalar(*x)).collect());
    let (x, y) = key::ring_tables();
    table(key_word::FROB_X, x);
    table(key_word::FROB_Y, y);
    table(key_word::HEADER_AT, vec![0; 8]);
    table(key_word::STEPS, vec![1; 3]);
    table(key_word::FOLDS, vec![0]);
    (k[key_word::OPS + 1], k[key_word::TURNS + 1], k[key_word::SCALARS + 1]) = (ops.len() as u64, 2, scalars.len() as u64);
    k[key_word::START] = lists.len() as u64;
    // One constant of the field.
    (k[key_word::CONSTS], k[key_word::CONSTS + 1]) = (k[key_word::SCALARS], 1);
    k
}

/// The machine counts what it spends by its own prices, and a transaction's limit is the validator's count. For each kind of work
/// the program computes there what the machine computes here, no call takes more units than the machine was given for it, and what the prices leave unused is said.
#[test]
fn the_prices_of_a_check_cover_what_l1_counts() {
    use machine::op;
    let mut l = L1::open_with(&[0; 50], [0; 32]);
    l.svm.airdrop(&l.payer.pubkey(), 1_000_000_000_000).unwrap();
    let mut salt = 100;
    // Constants of a region's rows, 64 a side in four rows each; and its terms: three shifts, each of three sides, each of 170 rows or
    // words with three of the other.
    let place = |i: u16| i.wrapping_mul(7) % 1_000;
    let constants: Vec<u16> = (0..192).flat_map(|i| [(i / 64) << 8 | u16::from(i % 64 == 63) << 11, 0x5a5a, 0xffff, 0x1234, i, 4, place(i), place(i + 1), place(i + 2), place(i + 3)]).collect();
    let terms: Vec<u16> = (0..9u16)
        .flat_map(|c| {
            let (shift, side) = (c / 3, c % 3);
            (0..170u16).flat_map(move |g| {
                let last = g == 169;
                let head = shift | side << 8 | (side & 1) << 10 | u16::from(last) << 11 | u16::from(last && side == 2) << 12;
                let w = 170 * c + g;
                [head, place(w), 3, place(w + 9), place(w + 20), place(w + 31)]
            })
        })
        .collect();
    let ends = [0, constants.len() as u64, (constants.len() + terms.len()) as u64];
    let units = [constants, terms].concat();
    let book: Vec<u64> = [machine::BOOK_MAGIC, 2].into_iter().chain(ends).chain(units.chunks(4).map(|c| c.iter().rev().fold(0, |w, u| w << 16 | *u as u64))).collect();
    // After a unit that is none of theirs: 300 indices of 9 coordinates; 200 blocks of 22 coordinates; and a claim's tiling of three covers
    // of 8 variables by eleven of 13.
    let mut lists: Vec<u16> = [0].into_iter().chain((0..300u16).map(|i| i.wrapping_mul(211) % 512)).collect();
    let blocks = lists.len() as u16;
    lists.extend((0..200u16).flat_map(|i| [6 + i % 17, i.wrapping_mul(181) & ((1 << 6) - 1)]));
    let tiling = lists.len() as u16;
    lists.extend([8, 3, 13, 11, 7, 0, 3, 16, 1, 68]);
    lists.extend([12u16, 11, 10, 9, 8, 4, 3, 2, 1, 0].into_iter().scan(0u16, |at, free| {
        let is = [free, *at >> free];
        *at += 1 << free;
        Some(is)
    }).flatten().chain([1 << 8, 7967]));
    lists.extend((0..33u16).map(|i| i * 5));
    // Sums over runs of words of 9 coordinates: 200 places and 300 steps, of all kinds, after 16 values the operation makes first.
    let runs = lists.len() as u16;
    lists.extend([9, 6, 6, 4, 200, 300, 2, 0, 1, 1, 2, 6, 2, 0, 5]);
    lists.extend((0..200u16).flat_map(|i| [9 << 8, 2 * i + i % 2]));
    lists.extend((0..300u16).flat_map(|i| [if i % 7 == 0 { machine::NONE } else { 16 + i % 200 }, 16 + i * 7 % 200, if i % 3 == 0 { 0x8000 | i % 9 } else { i % 16 }]));
    lists.extend([515, 514]);
    let d = machine::LIMBS as u16;
    // Registers 0..12 are drawn values; a value read is the next of the absorbed.
    let drawn: Vec<u16> = (0..12).flat_map(|i| [op::DRAWN as u16 | 1 << 8, i, d * i]).collect();
    // The variables of the larger rooms' tables, and of the largest.
    let (n, most) = (22u16, 28u16);
    // The table of ten of them.
    let table = [op::TABLE as u16 | 10 << 8, 100, 1 << 10, 0];
    let work: [(&str, Vec<u16>, usize); 20] = [
        ("two tables of ten variables", [table, table].concat(), 0),
        ("a table and its halves' sums, 8 times", [&table[..], &[op::HALVE as u16, 1_200, 512, 100].repeat(8)].concat(), 0),
        ("96 rounds of degree 2", (0..8).flat_map(|i| [op::ROUNDS as u16 | 2 << 8, 100, 12, 0, i * 24 * d, 0, 0]).collect(), 192 * machine::LIMBS),
        ("48 rounds of degree 6", (0..4).flat_map(|i| [op::ROUNDS as u16 | 6 << 8, 100, 12, 0, i * 72 * d, 0, 0]).collect(), 288 * machine::LIMBS),
        ("96 rounds of two messages", (0..8).flat_map(|i| [op::QUADS as u16, 100, 12, 0, i * 24 * d, 0]).collect(), 192 * machine::LIMBS),
        // The table is that of the rows, of the words and of a word's bits; the forms of the shifts are the drawn values.
        ("the rows of a region", [&table[..], &[op::CONSTANTS as u16, 50, 0, 100, 100, 10, 11, op::ROWS as u16, 60, 1, 100, 100, 0, 10, 11]].concat(), 0),
        ("4 sums of 400 values by powers", [&table[..], &[op::HORNER as u16, 50, 400, 100, 1].repeat(4)].concat(), 0),
        ("400 values scaled, 4 times", [&table[..], &[op::SCALE as u16, 1_200, 400, 100, 1].repeat(4)].concat(), 0),
        ("4 times 400 products of two rows", [&table[..], &[op::INNER as u16, 50, 400, 100, 600].repeat(4)].concat(), 0),
        (
            "products of runs, gathered and by themselves",
            (0..100)
                .flat_map(|i| {
                    let runs = [op::PROD as u16 | 3 << 8, 50, 5 << 13, 6, 6 << 13, 0xC000, i % 8, 9];
                    let gather = [op::GATHER as u16 | 4 << 8, 51, 0, machine::NONE, 5, 6, 7, 8];
                    [&runs[..], &gather, &[op::DOT as u16 | 2 << 8, 1, 52, 1, 2, 3, 4, 5]].concat()
                })
                .collect(),
            0,
        ),
        ("sums over runs of words, 4 times", [op::RUNS as u16, 1_200, runs, 0, 10, 0].repeat(4), 0),
        ("300 indices from two tables", [&table[..], &[op::INDEX as u16 | 4 << 8, 1_200, 300, 1, 100, 200].repeat(4)].concat(), 0),
        (
            "a layout's selectors and the weights of eight claims",
            [&table[..], &[op::SELECTORS as u16 | 22 << 8, 1_200, 200, blocks, 100], &[op::TILING as u16 | 27 << 8, 50, tiling, 200, 300, 1_200].repeat(8)].concat(),
            0,
        ),
        ("1,500 products", (0..1500).flat_map(|i| [op::MUL as u16, 8 + i % 8, i % 8, (i + 3) % 8]).collect(), 0),
        ("1,500 products added", (0..1500).flat_map(|i| [op::MUL_ADD as u16, 8 + i % 8, i % 8, (i + 1) % 8, (i + 3) % 8]).collect(), 0),
        (
            "300 sums of 6 values, 4 products of sums of two and 2 by the base field",
            (0..300)
                .flat_map(|i| {
                    let r = |j: u16| (i + j) % 8;
                    let product = |j: u16| [2 | 2 << 8, r(j), r(j + 1), r(j + 2), r(j + 3)];
                    [op::SUM as u16 | 6 << 8, 4 | 2 << 8, 8 + i % 8, r(0), r(1), r(2), r(3), r(4), r(5)].into_iter().chain((0..4).flat_map(product)).chain([0, r(6), 1, r(7)]).collect::<Vec<_>>()
                })
                .collect(),
            0,
        ),
        ("3,000 values read", (0..3000).flat_map(|i| [op::ABSORBED as u16 | 1 << 8, 8 + i % 8, d * i]).collect(), 3000 * machine::LIMBS),
        ("the ring switch's weight at 22 variables", [op::FROB as u16 | n << 8, 40, 0].into_iter().chain((0..2 * n).map(|i| 1 + i % 7)).collect(), 0),
        ("the ring switch's weight at 28 variables", [op::FROB as u16 | most << 8, 40, 0].into_iter().chain((0..2 * most).map(|i| 1 + i % 7)).collect(), 0),
        ("the ring switch's sum", vec![op::RING as u16, 40, 0, 0], 64 * machine::LIMBS),
    ];
    let scalars: Vec<u64> = (1..24u64).map(|i| i.wrapping_mul(0x9e37_79b9_7f4a_7c15)).collect();
    for (what, ops, absorbed) in work {
        let mut key = priced_key(&lists, &[drawn.clone(), ops].concat(), absorbed, 12 * machine::LIMBS, &scalars);
        key[key_word::BOOK..key_word::BOOK + 4].copy_from_slice(&dsig_solana_wire::semvm::key::digest(&book));
        let proof: Vec<u64> = (0..(absorbed + UNWRITTEN) as u64).map(|i| i.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 0x5555).collect();
        // By the machine's prices.
        let states = machine::state_words(&key).unwrap();
        let mut account = vec![0; states + proof.len()];
        (account[machine::c::MAGIC], account[machine::c::PHASE], account[machine::c::PROOF]) = (machine::CHECK_MAGIC, machine::PROGRAM, proof.len() as u64);
        account[states..].copy_from_slice(&proof);
        account[machine::c::ABSORBED] = key[key_word::ABSORBED];
        let from = machine::written_from(&key);
        let n = pieces::count(8 * (proof.len() - from)) - 1;
        let mut priced = Vec::new();
        loop {
            let (done, left) = machine::spend(&H, &key, &book, &mut account, CRANK as u64, (from + n * PIECE / 8) as u64).unwrap();
            assert!(!done);
            if left == CRANK as u64 - machine::price::CALL {
                break;
            }
            priced.push(CRANK as u64 - left);
        }
        // By the validator's count.
        let sealed = l.seal_key(key, &book);
        salt += 1;
        let (check, _) = l.upload(&sealed, &proof, salt);
        let bytes = written(&sealed.words, &proof);
        let id = pieces::id(bytes);
        for (i, piece) in bytes.chunks(PIECE).enumerate().take(n) {
            let write = l.write(check, &id, i, piece);
            l.send(&[write], false).unwrap();
        }
        let counted: Vec<u64> = priced.iter().map(|_| l.crank(&sealed, check, &id, None).unwrap().compute_units_consumed).collect();
        assert!(counted.iter().all(|c| *c <= CRANK_LIMIT as u64), "{what}: {counted:?}");
        // The program leaves what the machine leaves here: every register, and where it is. The words between are of how the proof came.
        let there = l.svm.get_account(&check).unwrap().data;
        for of in [8 * machine::c::AT..8 * machine::c::ID, 8 * machine::c::LEN..8 * states] {
            assert!(there[of.clone()] == machine::bytes(&account)[of], "{what}: the program computes another value");
        }
        assert!(counted.iter().zip(&priced).all(|(c, p)| c <= p), "{what}: counted {counted:?}, priced {priced:?}");
        let (c, p) = (counted.iter().sum::<u64>(), priced.iter().sum::<u64>());
        println!("{what}: {c} units counted, {p} priced ({}%), in {} calls", 100 * c / p, priced.len());
    }
}

#[path = "solana_squared_l1/calls.rs"]
mod calls;
#[path = "solana_squared_l1/closed.rs"]
mod closed;
#[path = "solana_squared_l1/closing.rs"]
mod closing;
#[path = "solana_squared_l1/crossing.rs"]
mod crossing;
#[path = "solana_squared_l1/elf.rs"]
mod elf;
use elf::load_elf;
#[path = "solana_squared_l1/mempool.rs"]
mod mempool;
#[path = "solana_squared_l1/note_out.rs"]
mod note_out_l1;
#[path = "solana_squared_l1/proved.rs"]
mod proved;
#[path = "solana_squared_l1/root.rs"]
mod root;
#[path = "solana_squared_l1/span.rs"]
mod span;
#[path = "solana_squared_l1/staking.rs"]
mod staking;
#[path = "solana_squared_l1/treasury.rs"]
mod treasury;

// --- Claims L1 establishes itself ---

use dsig_solana_wire::claim_run::{self as claimed, Refused as Unshown};
use dsig_solana_wire::wind_out;
use panzk_zkvm::solana_squared::step::l1_claims::{self, Script, Show};

/// Units a call that carries a transaction on may spend, by its count and by the validator's: so few that it stops inside the bytecode.
const GO: u32 = 250_000;

fn unshown(e: Unshown) -> String {
    format!(", Custom({}))", e as u32)
}

impl L1 {
    /// Seal the programs of `chain`, and have L1 hash each: the sealed accounts, their records, and what it cost.
    fn seal_programs(&mut self, chain: &Chain) -> (Vec<Pubkey>, Vec<Pubkey>, Spent) {
        let (mut sealed, mut records, mut spent) = (Vec::new(), Vec::new(), Spent::default());
        for w in l1_claims::programs(chain) {
            let (account, digest, _) = self.seal_words(&w);
            let record = Pubkey::find_program_address(&[claimed::RECORD_SEED, &digest], &PROGRAM).0;
            let accounts = vec![AccountMeta::new(self.payer.pubkey(), true), ro(account), rw(record), ro(Pubkey::default())];
            loop {
                let ix = self.ix(accounts.clone(), [&[l1::CLAIMS_PROGRAM][..], &1_200_000u32.to_le_bytes()].concat());
                spent.add(self.send_in(&[ix], false, 1_400_000)).unwrap();
                if claimed::record(&self.svm.get_account(&record).unwrap().data).is_some_and(|r| r.done == 1) {
                    break;
                }
            }
            (sealed.push(account), records.push(record));
        }
        (sealed, records, spent)
    }

    /// Make an account of claims for `script`.
    fn open_claims(&mut self, opening: &[u8], script: &Script, records: &[Pubkey], salt: u8) -> (Pubkey, TransactionResult) {
        let new = Keypair::new_from_array([salt; 32]);
        let lamports = self.svm.minimum_balance_for_rent_exemption(script.space);
        let data = [&0u32.to_le_bytes()[..], &lamports.to_le_bytes(), &(script.space as u64).to_le_bytes(), PROGRAM.as_ref()].concat();
        let payer = AccountMeta::new(self.payer.pubkey(), true);
        let make = L1Instruction { program_id: Pubkey::default(), accounts: vec![payer.clone(), AccountMeta::new(new.pubkey(), true)], data };
        let mut accounts = vec![payer, ro(self.vault), rw(new.pubkey())];
        accounts.extend(records.iter().map(|r| ro(*r)));
        let open = self.ix(accounts, [&[l1::CLAIMS_OPEN][..], opening].concat());
        self.svm.expire_blockhash();
        let config = v1::TransactionConfig::empty().with_compute_unit_limit(400_000).with_loaded_accounts_data_size_limit(64 << 20);
        let m = v1::Message::try_compile_with_config(&self.payer.pubkey(), &[make, open], self.svm.latest_blockhash(), config).unwrap();
        let tx = VersionedTransaction::try_new(VersionedMessage::V1(m), &[&self.payer, &new]).unwrap();
        (new.pubkey(), self.svm.send_transaction(tx))
    }

    /// Show one claim.
    fn show(&mut self, claims: Pubkey, s: &Script, show: &Show, sealed: &[Pubkey]) -> Result<Spent, String> {
        let mut spent = Spent::default();
        let payer = AccountMeta::new(self.payer.pubkey(), true);
        let signed = |l: &Self, op: u8, data: &[u8], by: &[l1_claims::Signed]| {
            let accounts = vec![payer.clone(), rw(claims), ro(SYSVAR_INSTRUCTIONS)];
            [ed25519_ix(by), l.ix(accounts, [&[op, 0][..], data].concat())]
        };
        match show {
            Show::Call { op, data, signed: by } if by.is_empty() => {
                spent.add(self.send(&[self.ix(vec![payer.clone(), rw(claims)], [&[*op][..], data].concat())], false))?;
            }
            Show::Call { op, data, signed: by } => spent.add(self.send(&signed(self, *op, data, by), false))?,
            Show::Admitted { floor, circuit, numbers, data } => {
                for n in numbers {
                    let data = [&[l1::CLAIMS_NUMBER][..], &n.to_le_bytes()].concat();
                    spent.add(self.send_in(&[self.ix(vec![payer.clone(), rw(claims)], data)], false, CRANK_LIMIT))?;
                }
                let check = *self.checks.get(&(*floor, *circuit)).ok_or("no check of a certificate")?;
                let accounts = vec![payer.clone(), rw(claims), ro(check)];
                spent.add(self.send_in(&[self.ix(accounts, [&[l1::CLAIMS_ADMITTED][..], data].concat())], false, CRANK_LIMIT))?;
            }
            Show::Notes { .. } => return Err("a leg of private notes, whose proofs the slab verifier's program checks: the node's tests show those".into()),
            Show::Proved { book, statement, data } => {
                let check = *self.checks.get(&(step::wide(&claimed::dg(book)), step::wide(statement))).ok_or("no check of a proof of a book")?;
                let accounts = vec![payer.clone(), rw(claims), ro(check)];
                spent.add(self.send_in(&[self.ix(accounts, [&[l1::CLAIMS_PROVED][..], data].concat())], false, CRANK_LIMIT))?;
            }
            Show::Stuck(p) => {
                for (at, bytes) in [(0, &p.message), (claimed::data_at(s.stack, s.heap), &p.accounts)] {
                    for (i, chunk) in bytes.chunks(CHUNK).enumerate() {
                        let data = [&[l1::CLAIMS_WRITE][..], &((at + i * CHUNK) as u32).to_le_bytes(), chunk].concat();
                        spent.add(self.send(&[self.ix(vec![payer.clone(), rw(claims)], data)], false))?;
                    }
                }
                for (op, data) in std::iter::once((l1::CLAIMS_STUCK, &p.data)).chain(p.paths.iter().map(|d| (l1::CLAIMS_OPENED, d))) {
                    spent.add(self.send_in(&[self.ix(vec![payer.clone(), rw(claims)], [&[op][..], data].concat())], false, CRANK_LIMIT))?;
                }
                while claimed::head(&self.svm.get_account(&claims).unwrap().data).unwrap().phase != claimed::IDLE {
                    let data = [&[l1::CLAIMS_GO][..], &CRANK_LIMIT.to_le_bytes()].concat();
                    spent.add(self.send_in(&[self.ix(vec![payer.clone(), rw(claims)], data)], false, CRANK_LIMIT))?;
                }
            }
            Show::Transaction { message, accounts, begin, signed: by, ordered } => {
                for (at, bytes) in [(0, message), (claimed::data_at(s.stack, s.heap), accounts)] {
                    for (i, chunk) in bytes.chunks(CHUNK).enumerate() {
                        let data = [&[l1::CLAIMS_WRITE][..], &((at + i * CHUNK) as u32).to_le_bytes(), chunk].concat();
                        spent.add(self.send(&[self.ix(vec![payer.clone(), rw(claims)], data)], false))?;
                    }
                }
                // Nobody signs here what an entry of the queue ordered.
                let begun = [&[l1::CLAIMS_BEGIN, 255][..], begin].concat();
                let begun = if *ordered { vec![self.ix(vec![payer.clone(), rw(claims), ro(SYSVAR_INSTRUCTIONS)], begun)] } else { signed(self, l1::CLAIMS_BEGIN, begin, by).to_vec() };
                spent.add(self.send(&begun, false))?;
                let mut was = Vec::new();
                loop {
                    let mut d = self.svm.get_account(&claims).unwrap().data;
                    // What is left when the bytecode is done is one piece, which may be more than a small call pays for.
                    let go = if d == was { CRANK_LIMIT } else { GO };
                    was.clone_from(&d);
                    let h = claimed::split(&mut d).unwrap().0;
                    if h.phase == claimed::IDLE {
                        break;
                    }
                    let mut accounts = vec![payer.clone(), rw(claims)];
                    accounts.extend(sealed.iter().map(|k| ro(*k)));
                    let data = [&[l1::CLAIMS_GO][..], &go.to_le_bytes()].concat();
                    spent.add(self.send_in(&[self.ix(accounts, data)], false, go))?;
                }
            }
        }
        Ok(spent)
    }

    /// Whether the batch of `check` is the vault's, given an account of claims or none.
    fn settle_check(&mut self, check: Pubkey, keys: &[[u8; 32]], claims: Option<Pubkey>) -> Result<Spent, String> {
        let mut accounts = vec![AccountMeta::new(self.payer.pubkey(), true), ro(self.vault), rw(check)];
        accounts.extend(claims.map(ro));
        let mut spent = Spent::default();
        spent.add(self.send(&[self.ix(accounts, [&[l1::CHECK_SETTLE][..], keys.as_flattened()].concat())], false))?;
        Ok(spent)
    }
}

/// A vault's ledger that runs mainnet's token program, and a batch of it that leaves eight claims, each with its proof: a floor; a
/// run of the token program with a transfer and an exit; an Ed25519 key's leg and the transaction that spends it; two legs alone,
/// under the Ed25519 key and under a program's circuit; and a change of key with its consent and floor. With `stolen`, the run's
/// evidence says that all of alice's tokens went to bob.
struct Claimed {
    world: World,
    of: StepChain,
    chain: Chain,
    genesis: StepLedger,
    deposits: Vec<Crossing>,
    exits: Vec<Crossing>,
    batch: Batch,
    proofs: Vec<Proof>,
}

fn claiming(vault: &Address, stolen: bool) -> Claimed {
    let (u, holder) = (users(), user(66));
    let (alice, bob, carol) = (addr(&u.alice), addr(&u.bob), addr(&u.carol));
    let (naive, one_row) = (&admissions()[0], &admissions()[1]);
    let short = claims::vk_of;
    let commitment = |v: u64| step::short(&cell_commitment(v));
    let mut w = World { registry: registry(), ..World::default() };
    let id = solana_key(vault);
    let programs = vec![(TOKEN, load_elf(&root().join("solana-lift/programs/spl_token.so")))];
    let programs = Programs { deployed: programs, token: TOKEN, reserved: Reserved::runtime(), rent: panzk_zkvm::sbpf_zk_exec::cpi::RENT };
    let chain = Chain { id, assets: BTreeMap::new(), bridged: Default::default(), programs, profile: E80 };
    let of = StepChain { id, profile: E80, solana: Some(w.add(chain.clone())), floors: None };
    let images = [
        of_token(USD_MINT, mint_bytes(1_000)),
        of_token(ata(&u.alice), token_bytes(&USD_MINT, &alice, 1_000)),
        of_token(ata(&u.bob), token_bytes(&USD_MINT, &bob, 0)),
    ];
    let accounts = images.iter().map(|a| (root_of(&a.pubkey), step_account(a).unwrap())).collect();
    let genesis = StepLedger::genesis_with(accounts, &[], &[root_of(&USD_MINT)]).unwrap();
    let images = images.into_iter().map(|a| (a.pubkey, a)).collect();
    let mut c = Claiming { b: Batch::new(of.instance(), &genesis), chain: chain.clone(), images, proofs: Vec::new() };
    let signer = VkDesc::Signer(addr(&holder));
    for vk in [short(&signer), short(&naive.desc(&u.carol)), short(&one_row.desc(&u.carol))] {
        c.b.register(vk).unwrap();
    }
    let holder_at = at(&c.b.create(short(&signer), None, [1; 4], 0).unwrap());
    let cell_at = at(&c.b.create(short(&naive.desc(&u.carol)), Some(step::short(&naive.prog.digest())), commitment(1_000), 0).unwrap());
    c.proofs.push(naive.proof(&u.carol));
    let deposits = [(alice, 100_000), (holder_at, 20_000)];
    deposits.iter().for_each(|(to, n)| c.deposit(*to, *n));
    let run = [token_transfer(&u.alice, &u.bob, 250), transfer(alice, true, bob, 7), exit_to(alice, 30_000, carol)];
    if stolen {
        // The message moves 250 dollars. The writes, which balance, move them all.
        let m = message(&c.chain, 0, &alice, &run);
        let before = message_accounts(&m).unwrap().iter().filter_map(|k| c.images.get(k).cloned()).collect();
        let signature = u.alice.sign(&m).to_bytes();
        let (mut t, p, _) = claims::solana_transaction(&c.chain, m, vec![signature], before, &Default::default(), vec![], [4; 32]).unwrap();
        for (k, a) in &mut t.writes {
            if let Account::Svm { token: Some((_, n)), .. } = a {
                *n = if *k == root_of(&ata(&u.bob)) { 1_000 } else { 0 };
            }
        }
        c.b.transaction(&t).unwrap();
        c.proofs.push(p);
        let (batch, proofs) = (c.b, c.proofs);
        let deposits = deposits.map(|(to, n)| entry(root_of(&to), n)).to_vec();
        return Claimed { world: w, of, chain, genesis, deposits, exits: vec![Crossing::value(root_of(&carol), 30_000)], batch, proofs };
    }
    c.send(&u.alice, &run, None);
    let signed = |d: Digest| Proof::Signed { desc: signer.clone(), signature: holder.sign(&d).to_bytes() };
    c.send(&u.alice, &[transfer(holder_at, false, bob, 3_000)], Some((holder_at, [2; 4], -3_000, &signed)));
    let (tx, com, moves) = (tx_of(&[5; 4], &[], [holder_at, cell_at].iter().map(root_of)), [[4; 4], commitment(1_000 - DEBIT)], [-9i64, 9].map(Moves::lamports));
    let usage = |i: usize| step::wide(&c.b.leg_digest(&tx, &root_of(&[holder_at, cell_at][i]), &com[i], &moves[i]).unwrap());
    let both = [signed(usage(0)), naive.leg_for(&u.carol, &usage(1), 1_000)];
    c.proofs.extend(both);
    let legs = (0..2).map(|i| StepLeg { key: root_of(&[holder_at, cell_at][i]), commitment: com[i], moves: moves[i], auth: Auth::Claimed }).collect();
    c.b.transaction(&Transaction { salt: [5; 4], legs, ..Transaction::default() }).unwrap();
    let next = short(&one_row.desc(&u.carol));
    c.b.upgrade(root_of(&cell_at), next, Auth::Claimed).unwrap();
    let agreed = claims::consent_digest(&of.instance(), &root_of(&cell_at), &next, 1);
    c.proofs.push(Proof::Signed { desc: naive.desc(&u.carol), signature: u.carol.sign(&agreed).to_bytes() });
    c.proofs.push(one_row.proof(&u.carol));
    let deposits = deposits.map(|(to, n)| entry(root_of(&to), n)).to_vec();
    Claimed { world: w, of, chain, genesis, deposits, exits: vec![Crossing::value(root_of(&carol), 30_000)], batch: c.b, proofs: c.proofs }
}

/// The L1 code, run here, finds out the claims the batch's proof names, from what the bundle's proofs are of: the run of the token
/// program among them ends as the execution book's does. Of a transaction that did something else it finds what it did do.
#[test]
fn l1_finds_out_what_a_batch_claims() {
    let vault = L1::vault_address().to_bytes();
    let c = claiming(&vault, false);
    let made = c.batch.claims().to_vec();
    assert_eq!((made.len(), c.proofs.len()), (8, 8));
    claims::discharge(&c.world, &c.of, &made, &ClaimBundle { proofs: c.proofs.clone(), pq: None }).unwrap();
    let s = l1_claims::script(&c.world, &c.of, &made, &c.proofs, &Default::default()).unwrap();
    assert_eq!(l1_claims::rehearse(&c.world, &c.of, &s, &Default::default()).unwrap(), l1_claims::digest(&c.of, &made).unwrap());
    // Every prefix is another digest.
    let mut fewer = s.clone();
    fewer.shows.pop();
    assert_ne!(l1_claims::rehearse(&c.world, &c.of, &fewer, &Default::default()).unwrap(), l1_claims::digest(&c.of, &made).unwrap());
    let false_one = claiming(&vault, true);
    let made = false_one.batch.claims().to_vec();
    let s = l1_claims::script(&false_one.world, &false_one.of, &made, &false_one.proofs, &Default::default()).unwrap();
    assert_ne!(l1_claims::rehearse(&false_one.world, &false_one.of, &s, &Default::default()).unwrap(), l1_claims::digest(&false_one.of, &made).unwrap());
}

/// L1 settles a batch that leaves claims, on nobody's word: it establishes each by running it. The whole committee signs every
/// header here, and L1 refuses the batch without its claims, with one left out, with one bit of what shows one changed, and a batch
/// whose claimed writes are not what the transaction's bytecode does.
#[test]
fn l1_settles_claims_whoever_signs() {
    let (vault, carol) = (L1::vault_address(), addr(&users().carol));
    let c = claiming(&vault.to_bytes(), false);
    let made = c.batch.claims().to_vec();
    // The circuits are admitted by their proofs off chain; on L1 their programs run.
    claims::discharge(&c.world, &c.of, &made, &ClaimBundle { proofs: c.proofs.clone(), pq: None }).unwrap();
    let script = l1_claims::script(&c.world, &c.of, &made, &c.proofs, &Default::default()).unwrap();
    let opening = l1_claims::opening(&c.world, &c.of, &script).unwrap();
    let (counts, programs) = room("claims");
    let (proof, after) = c.batch.prove_l1(Opening1::of_room("claims"), &counts, [5; 32]).unwrap();
    let words = proof.words().unwrap();
    let digest = H.keccak256(&[&[0xFF; 4][..], machine::bytes(&proof.key(&programs).unwrap())].concat());
    let name = settle::name(&H, &c.of.instance(), &digest);
    let mut l = L1::open_with(&c.genesis.commitment(), name);
    l.svm.airdrop(&l.payer.pubkey(), 1_000_000_000_000).unwrap();
    for Crossing { to, n, .. } in &c.deposits {
        l.deposit(*n, *claimed::bytes(to));
    }
    let key = l.seal(&proof, &programs);
    assert_eq!(key.digest, digest);
    let (check, _) = l.upload(&key, &words, 50);
    let (checked, _) = l.check(&key, check, &words).unwrap();
    // The flows, which `tell` follows by a settlement without claims: refused.
    assert_eq!(l.tell(check, &c.deposits, &c.exits, &[digest]).unwrap_err(), no(Unchecked::Claims));
    let above = [Exit::pay(carol, 30_000)];
    let h = Header { inbox: 2, ..header_of(&l, &c.genesis.commitment(), after.commitment(), &above) };
    let all = [0, 1, 2, 3];
    assert_eq!(error_of(l.settle_with(&h, &l.certificate(&h, &all), true, &[check])), DENIED);

    let (sealed, records, hashed) = l.seal_programs(&c.chain);
    println!("the token program hashed on L1, once: {} units in {} transactions", hashed.units, hashed.calls);
    // Each claim shown, but the last.
    let (a, opened) = l.open_claims(&opening, &script, &records, 70);
    opened.unwrap();
    let mut spent = Spent::default();
    let (last, first) = script.shows.split_last().unwrap();
    for (show, claim) in first.iter().zip(&made) {
        let s = l.show(a, &script, show, &sealed).unwrap();
        println!("  {}: {} units in {} transactions", format!("{claim:?}").split(' ').next().unwrap(), s.units, s.calls);
        spent = Spent { calls: spent.calls + s.calls, units: spent.units + s.units, most: spent.most.max(s.most) };
    }
    assert_eq!(l.settle_check(check, &[digest], Some(a)).unwrap_err(), no(Unchecked::Claims), "one left out");
    // One bit of the evidence: of an account before, which leaves another claim, and of the message, a signature's leg, the state a
    // program leaves and the circuit of a floor.
    let bent = |l: &mut L1, salt: u8, which: usize, f: &dyn Fn(&mut Show)| -> Result<Pubkey, String> {
        let (b, r) = l.open_claims(&opening, &script, &records, salt);
        r.unwrap();
        let mut shows = script.shows.clone();
        f(&mut shows[which]);
        for s in &shows {
            l.show(b, &script, s, &sealed)?;
        }
        Ok(b)
    };
    let at = |of: fn(&Claim) -> bool| made.iter().position(of).unwrap();
    let (evidence, leg) = (at(|c| matches!(c, Claim::Evidence { .. })), at(|c| matches!(c, Claim::Leg { .. })));
    let of_program = made.iter().rposition(|c| matches!(c, Claim::Leg { .. })).unwrap();
    let floor = bent(&mut l, 71, 0, &|s| if let Show::Call { data, .. } = s { data[60] ^= 1 }).unwrap();
    assert_eq!(l.settle_check(check, &[digest], Some(floor)).unwrap_err(), no(Unchecked::Claims));
    // Lamports of the first account written, which is alice's.
    let richer = bent(&mut l, 72, evidence, &|s| if let Show::Transaction { accounts, .. } = s { accounts[8] ^= 1 }).unwrap();
    assert_eq!(l.settle_check(check, &[digest], Some(richer)).unwrap_err(), no(Unchecked::Claims));
    for (salt, which, why, f) in [
        (73, evidence, Unshown::Signature, &(|s: &mut Show| if let Show::Transaction { message, .. } = s { *message.last_mut().unwrap() ^= 1 }) as &dyn Fn(&mut Show)),
        (74, leg, Unshown::Signature, &|s| if let Show::Call { data, .. } = s { data[70] ^= 1 }),
        (75, of_program, Unshown::Program, &|s| if let Show::Call { data, .. } = s { data[1 + 32 + 96 + 40 + 50 + 8] ^= 1 }),
    ] {
        let e = bent(&mut l, salt, which, f).unwrap_err();
        assert!(e.ends_with(&unshown(why)), "{e} for {why:?}");
    }
    // Another ledger's configuration is none of this vault's: here of another profile, whose byte is before the last, which says that
    // the ledger has no checker of floors.
    let mut other = opening.clone();
    let at = other.len() - 2;
    other[at] ^= 1;
    let (b, r) = l.open_claims(&other, &script, &records, 76);
    r.unwrap();
    for s in &script.shows {
        if l.show(b, &script, s, &sealed).is_err() {
            break;
        }
    }
    assert_eq!(l.settle_check(check, &[digest], Some(b)).unwrap_err(), no(Unchecked::Claims));

    // All of them, and the batch settles.
    let s = l.show(a, &script, last, &sealed).unwrap();
    println!("{} claims established on L1 in {} transactions, {} units, at most {}; the proof checked in {}, {} units", made.len(), spent.calls + s.calls, spent.units + s.units, spent.most, checked.calls, checked.units);
    l.settle_check(check, &[digest], Some(a)).unwrap();
    l.settle_with(&h, &l.certificate(&h, &all), true, &[check]).unwrap();
    // An exit of less than an account's rent goes to one that is there.
    l.svm.airdrop(&Pubkey::new_from_array(carol), 1_000_000).unwrap();
    l.claim(&h, &above, 0, 30_000).unwrap();
    assert_eq!(l.svm.get_balance(&Pubkey::new_from_array(carol)), Some(1_030_000));
    let was = l.svm.get_balance(&l.payer.pubkey()).unwrap();
    let close = l.ix(vec![AccountMeta::new(l.payer.pubkey(), true), rw(a)], vec![l1::CLAIMS_CLOSE]);
    l.send(&[close], false).unwrap();
    assert!(l.svm.get_balance(&l.payer.pubkey()).unwrap() > was);

    // The false batch has a proof, and all four sign its header. What L1 establishes of its message is not what it claims.
    let c = claiming(&vault.to_bytes(), true);
    let made = c.batch.claims().to_vec();
    let script = l1_claims::script(&c.world, &c.of, &made, &c.proofs, &Default::default()).unwrap();
    let (proof, after) = c.batch.prove_l1(Opening1::of_room("claims"), &counts, [5; 32]).unwrap();
    let words = proof.words().unwrap();
    let mut l = L1::open_with(&c.genesis.commitment(), name);
    l.svm.airdrop(&l.payer.pubkey(), 1_000_000_000_000).unwrap();
    for Crossing { to, n, .. } in &c.deposits {
        l.deposit(*n, *claimed::bytes(to));
    }
    let key = l.seal(&proof, &programs);
    assert_eq!(key.digest, digest, "one key, true or false");
    let (check, _) = l.upload(&key, &words, 50);
    l.check(&key, check, &words).unwrap();
    assert_eq!(l.tell(check, &c.deposits, &c.exits, &[digest]).unwrap_err(), no(Unchecked::Claims));
    let (sealed, records, _) = l.seal_programs(&c.chain);
    let (a, r) = l.open_claims(&l1_claims::opening(&c.world, &c.of, &script).unwrap(), &script, &records, 70);
    r.unwrap();
    for s in &script.shows {
        l.show(a, &script, s, &sealed).unwrap();
    }
    assert_eq!(l.settle_check(check, &[digest], Some(a)).unwrap_err(), no(Unchecked::Claims), "a theft");
    let h = Header { inbox: 2, ..header_of(&l, &c.genesis.commitment(), after.commitment(), &above) };
    assert_eq!(error_of(l.settle_with(&h, &l.certificate(&h, &all), true, &[check])), DENIED);
}

// --- The end of a vault ---

impl L1 {
    fn wind_out(&mut self) -> TransactionResult {
        self.send(&[self.ix(vec![rw(self.vault)], vec![l1::WIND_OUT])], false)
    }

    fn reclaim(&mut self, i: u64, to: Address) -> TransactionResult {
        let record = self.record(l1::DEPOSIT_SEED, i);
        let accounts = vec![rw(self.vault), rw(record), rw(Pubkey::new_from_array(to)), rw(self.paid_for(record, l1::D_PAYER))];
        self.send(&[self.ix(accounts, vec![l1::RECLAIM])], false)
    }

    /// Ask for the lamports of the account at `key`, for `to`: `data` from [`StepLedger::escape`], and what shows the
    /// holder's consent.
    fn escape(&mut self, key: &Address, to: Address, data: &[u8], signed: Option<(l1_claims::Signed, Vec<u8>)>, run: Option<Pubkey>) -> TransactionResult {
        let seed = if data[0] == wind_out::SELF { l1::ESCAPE_SEED } else { l1::WENT_SEED };
        let paid = Pubkey::find_program_address(&[seed, self.vault.as_ref(), key], &PROGRAM).0;
        let mut accounts = vec![AccountMeta::new(self.payer.pubkey(), true), rw(self.vault), rw(paid), rw(Pubkey::new_from_array(to)), ro(Pubkey::default())];
        let mut data = [&[l1::ESCAPE][..], data].concat();
        accounts.extend(run.map(ro));
        let mut all = Vec::new();
        if let Some((s, of)) = signed {
            accounts.push(ro(SYSVAR_INSTRUCTIONS));
            data.push(0);
            data.extend(of);
            all.push(ed25519_ix(&[s]));
        }
        all.push(self.ix(accounts, data));
        self.send_in(&all, false, 1_000_000)
    }

    /// The lamports of the Solana key `k` in the ledger, to its own address: it signs the transaction.
    fn escape_itself(&mut self, k: &Keypair, data: &[u8]) -> TransactionResult {
        let key = k.pubkey();
        let paid = Pubkey::find_program_address(&[l1::ESCAPE_SEED, self.vault.as_ref(), key.as_ref()], &PROGRAM).0;
        let accounts = vec![AccountMeta::new(self.payer.pubkey(), true), rw(self.vault), rw(paid), AccountMeta::new(key, true), ro(Pubkey::default())];
        let ix = self.ix(accounts, [&[l1::ESCAPE][..], data].concat());
        self.send_both(k, &[ix], 1_000_000)
    }

    /// Have L1 read the one-time signature of `keys` that sends the account at `key` to `to`.
    fn consent(&mut self, salt: u64, key: &Root, keys: &Keys, to: Address) -> Result<Pubkey, String> {
        let run = self.run_address(salt);
        let accounts = vec![AccountMeta::new(self.payer.pubkey(), true), ro(self.vault), rw(run), ro(Pubkey::default())];
        let vk = keys.vk();
        let s = keys.sign_last(&wind_out::consent(&self.vault.to_bytes(), key, &to));
        let data = [&[l1::ESCAPE_CONSENT][..], &salt.to_le_bytes(), claimed::bytes(key), claimed::bytes(&vk), &to, &s.salt.to_le_bytes(), &keys.generation().to_le_bytes()].concat();
        if let r @ Err(_) = self.send(&[self.ix(accounts, data)], false) {
            return Err(error_of(r));
        }
        let le = |l: &[Root]| l.as_flattened().iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>();
        let mut items: Vec<Vec<u8>> = s.shown.chunks(SHOWN).map(|c| [&[dsig_solana_wire::ledger_run::SHOWN, c.len() as u8][..], &le(c)].concat()).collect();
        items.push([&[dsig_solana_wire::ledger_run::KEY_PATH][..], &le(&s.path)].concat());
        self.run_batch(run, &items).map(|_| run)
    }
}

/// The operator and the committee are gone, with accounts in the settled ledger, an exit nobody claimed and deposits no batch took. Once
/// the slots are over anybody freezes the vault, and everything in it goes to whose it is, once: the vault is left with its rent.
#[test]
fn a_dead_committee_locks_nothing() {
    let (u, vault) = (users(), L1::vault_address());
    let (bob, carol, holder, owner) = (addr(&u.bob), addr(&u.carol), user(66), user(67));
    let mut c = step_ledger(solana_key(&vault.to_bytes()));
    let genesis = c.ledger.clone();
    let of = |k: &Address| root_of(k);
    // Four accounts: of one-time keys, of an Ed25519 key, of a program's owner, and a Solana account.
    let (prog, circuit) = ([1; 50], [2; 50]);
    let (signer, program) = (claims::vk_of(&VkDesc::Signer(addr(&holder))), claims::vk_of(&VkDesc::Program { prog, circuit, owner: addr(&owner) }));
    let [holder_at, cell_at] = [signer, program].map(|vk| at(&step::home_of(&vk, None, &[1; 4], 0)));
    let taken = [(A, 5_000_000), (holder_at, 700_000), (cell_at, 60_000), (carol, 900_000)];
    let mut b = c.batch();
    for vk in [signer, program] {
        b.register(vk).unwrap();
        b.create(vk, None, [1; 4], 0).unwrap();
    }
    taken.iter().for_each(|(to, n)| b.deposit(of(to), *n).unwrap());
    let t = c.transaction(&b, &[(0, -1_000_000), (1, 1_000_000)], vec![]);
    b.transaction(&t).unwrap();
    let t = c.transaction(&b, &[(0, -1_200_000)], vec![Crossing::value(of(&bob), 1_200_000)]);
    b.transaction(&t).unwrap();
    let first = ByProof::of(b);
    let mut l = first.vault(&c.chain.instance(), &genesis);
    let rent = l.svm.get_balance(&l.vault).unwrap();
    taken.iter().for_each(|(to, n)| l.deposit(*n, *to));
    let r = first.checked(&mut l, 50, &taken.map(|(to, n)| entry(of(&to), n)), &[Crossing::value(of(&bob), 1_200_000)]);
    let exits = [Exit::pay(bob, 1_200_000)];
    let last = first.last.clone();
    let h = Header { inbox: 4, ..header_of(&l, &genesis.commitment(), last.commitment(), &exits) };
    l.settle_with(&h, &l.certificate(&h, &[0, 1, 2]), true, &[r]).unwrap();

    // Three more deposits. The second is for an account of a key, and its maker names an address of its own.
    let maker = [0x5A; 32];
    l.deposit(2_000_000, carol);
    l.deposit_for(3_000_000, A, &maker).unwrap();
    l.deposit(1_500_000, bob);
    // The next batch is proved and signed by all, and never sent.
    let mut next = Batch::new(c.chain.instance(), &last);
    next.tick();
    let next = ByProof::of(next);
    assert_eq!(next.digest, first.digest, "one key");
    let r = next.checked(&mut l, 51, &[], &[]);
    let late = Header { seq: 1, inbox: 4, inbox_chain: l.vault_32(l1::V_INBOX_CHAIN), ..header_of(&l, &last.commitment(), next.last.commitment(), &[]) };

    // Not a slot early, and nothing leaves a vault that is not frozen. What stakers do does not put it off.
    let to_itself = last.escape(&of(&carol), wind_out::SELF).unwrap();
    assert!(bad_state(l.wind_out(), &[583]));
    l.warp(LEASE_SLOTS + WIND_SLOTS);
    assert!(bad_state(l.wind_out(), &[583]));
    assert!(bad_state(l.reclaim(4, carol), &[14]));
    assert!(bad_state(l.escape(&carol, carol, &to_itself, None, None), &[14]));
    l.bond().unwrap();
    l.warp(1);
    l.wind_out().unwrap();

    // Frozen for good: no deposit, no stake, no hand-off, no second freeze, and no batch, whoever signs it.
    assert!(bad_state(l.wind_out(), &[13]));
    assert!(bad_state(l.deposit_for(1, bob, &[]), &[13]));
    assert!(bad_state(l.settle_with(&late, &l.certificate(&late, &[0, 1, 2, 3]), true, &[r]), &[13]));
    assert!(bad_state(l.bond(), &[13]));
    let heir = Handoff { epoch: 1, prev_entry: l.roster.digest(&H), prev_closing_batch: l.vault_32(l1::V_LAST_BATCH), ..l.roster };
    assert!(bad_state(l.hand_off(&heir, &heir.to_bytes(), &[0, 1, 2, 3]), &[13]));

    // The deposits no batch took, each once, to whom its record names; the ones a batch took are the ledger's.
    assert!(bad_state(l.reclaim(3, carol), &[592]));
    assert!(bad_state(l.reclaim(5, bob), &[593]));
    for (i, to, n) in [(5, maker, 3_000_000), (4, carol, 2_000_000), (6, bob, 1_500_000)] {
        let was = l.svm.get_balance(&Pubkey::new_from_array(to)).unwrap_or(0);
        l.reclaim(i, to).unwrap();
        assert_eq!(l.svm.get_balance(&Pubkey::new_from_array(to)), Some(was + n));
        assert!(bad_state(l.reclaim(i, to), &[550]));
    }
    // The settled exit, once.
    l.claim(&h, &exits, 0, 1_200_000).unwrap();
    assert!(bad_state(l.claim(&h, &exits, 0, 1_200_000), &[271]));

    // The Solana account to its own address and no other; not with more in its record, another sibling, or another state.
    let custom = |r: TransactionResult, e: Unshown, checks: &[u32]| assert!(refused_with(&error_of(r), &unshown(e), checks));
    let thief = [0x7E; 32];
    assert!(denied(l.escape(&carol, thief, &to_itself, None, None), &[610]));
    for at in [1 + 96 + 64 + 8, 1 + 96 + 192 + 40, 1 + 64] {
        let mut bad = to_itself.clone();
        bad[at] ^= 1;
        custom(l.escape(&carol, carol, &bad, None, None), Unshown::Account, &[341, 607]);
    }
    let paid_to = |l: &L1, k: Address| l.svm.get_balance(&Pubkey::new_from_array(k)).unwrap_or(0);
    let was = paid_to(&l, carol);
    // Lamports alone may wait for a key that has not made its account, whose address nobody signs for: so the address signs, and nobody for it.
    let hers = Keypair::new_from_array(u.carol.to_bytes());
    assert!(denied(l.escape(&carol, carol, &to_itself, None, None), &[614]));
    assert_eq!(paid_to(&l, carol), was);
    let r = l.escape_itself(&hers, &to_itself).unwrap();
    println!("an account leaves for {} units", r.compute_units_consumed);
    assert_eq!(paid_to(&l, carol), was + 900_000);
    assert!(bad_state(l.escape_itself(&hers, &to_itself), &[352]));

    // An account of a key goes where its holder signs, by each kind of key.
    let homes = [[0xE1; 32], [0xE2; 32], [0xE3; 32], [0xE4; 32]];
    let message = |k: &Address, to: &Address| l1_claims::escape_message(&vault.to_bytes(), &of(k), to).to_vec();
    let sign = |by: &SigningKey, k: &Address, to: &Address| (addr(by), by.sign(&message(k, to)).to_bytes(), message(k, to));
    let data = last.escape(&of(&holder_at), wind_out::SIGNER).unwrap();
    custom(l.escape(&holder_at, holder_at, &last.escape(&of(&holder_at), wind_out::SELF).unwrap(), None, None), Unshown::Rule, &[607]);
    assert!(denied(l.escape(&holder_at, thief, &data, Some((sign(&owner, &holder_at, &thief), vec![])), None), &[707]));
    assert!(denied(l.escape(&holder_at, thief, &data, Some((sign(&holder, &holder_at, &homes[0]), vec![])), None), &[707]));
    l.escape(&holder_at, homes[0], &data, Some((sign(&holder, &holder_at, &homes[0]), vec![])), None).unwrap();
    assert!(bad_state(l.escape(&holder_at, homes[0], &data, Some((sign(&holder, &holder_at, &homes[0]), vec![])), None), &[740]));
    let data = last.escape(&of(&cell_at), wind_out::OWNER).unwrap();
    let desc = [prog, circuit].concat();
    assert!(denied(l.escape(&cell_at, thief, &data, Some((sign(&holder, &cell_at, &thief), desc.clone())), None), &[707]));
    // Less than an account's rent makes no new account here: it goes to one that is there, and the refusal spends nothing.
    let small = error_of(l.escape(&cell_at, homes[1], &data, Some((sign(&owner, &cell_at, &homes[1]), desc.clone())), None));
    assert!(small.contains("InsufficientFundsForRent"), "{small}");
    drop(l.svm.airdrop(&Pubkey::new_from_array(homes[1]), 1_000_000).unwrap());
    l.escape(&cell_at, homes[1], &data, Some((sign(&owner, &cell_at, &homes[1]), desc)), None).unwrap();
    for (i, (k, to)) in [(A, homes[2]), (B, homes[3])].into_iter().enumerate() {
        let data = last.escape(&of(&k), wind_out::ONE_TIME).unwrap();
        // Another's keys sign for another's account; and no run that is unfinished, or of a batch, is a consent.
        assert!(l.consent(20 + i as u64, &of(&k), &Keys::new([99; 32]), to).is_ok());
        let wrong = l.run_address(20 + i as u64);
        assert!(denied(l.escape(&k, to, &data, None, Some(wrong)), &[889]));
        let run = l.consent(30 + i as u64, &of(&k), &c.keys[i], to).unwrap();
        assert!(denied(l.escape(&k, thief, &data, None, Some(run)), &[888]));
        l.escape(&k, to, &data, None, Some(run)).unwrap();
        assert!(bad_state(l.escape(&k, to, &data, None, Some(run)), &[740]));
    }
    assert_eq!(homes.map(|k| paid_to(&l, k)), [700_000, 1_060_000, 2_800_000, 1_000_000]);
    // All of it left: the vault holds what it was made with.
    assert_eq!(l.svm.get_balance(&l.vault), Some(rent));
}

/// A frozen vault pays an account with a floor as its floor allows, whatever its owner signs. The treasury's circuit releases 400,000 lamports an
/// update, so its 800,000 leave by two. The floor of the other two accounts is a program, which runs on their settled states: one leaves whole,
/// and the one on whose state the program fails could not have moved before either.
#[test]
fn a_frozen_vault_keeps_the_floors() {
    use panzk_zkvm::vk_refine::{Cmd, Exp, Gate, Reg, Wire};
    const TREASURY: Address = [0x71; 32];
    const STUCK: Address = [0x72; 32];
    let (owner, vault) = (user(68), L1::vault_address());
    let (me, thief) = (addr(&owner), user(69));
    let floor = [0xF1; 50];
    let circuit = CircuitDesc { rows: 1, gates: vec![Gate::Mul(Wire::Lit(40_000), Wire::Lit(10), Wire::Wit(0)), Gate::Add(Wire::Inp, Wire::Wit(0), Wire::Out)] };
    let prog = CanonProg { body: Cmd::AssertLe(Exp::Lit(5), Exp::Reg(Reg::R0)), out: Exp::Reg(Reg::R0) };
    let of_prog = [3; 50];
    let account = |desc: VkDesc, floor: &Digest, state: u64| {
        let narrowed = |d: &Digest| step::wide(&step::short(d));
        let (vk, commitment) = (narrowed(&desc.digest()), narrowed(&cell_commitment(state)));
        Account::Vk(VkAccount { vk, floor: Some(narrowed(floor)), commitment, port: Vec::new(), nonce: 0 })
    };
    let treasury = VkDesc::Vault { floor, circuit: circuit.digest(), owner: me };
    let program = VkDesc::Program { prog: prog.digest(), circuit: of_prog, owner: me };
    let accounts = [
        (TREASURY, account(treasury, &floor, 10), 800_000),
        (CELL, account(program.clone(), &prog.digest(), 9), 900_000),
        (STUCK, account(program, &prog.digest(), 4), 700_000),
    ];
    let genesis = StepLedger::genesis(accounts.iter().map(|a| (root_of(&a.0), a.1.clone())).collect(), &[]).unwrap();
    let chain = StepChain { id: solana_key(&vault.to_bytes()), profile: E80, solana: None, floors: None };
    let mut b = Batch::new(chain.instance(), &genesis);
    let taken = [0, 1, 2].map(|i| entry(root_of(&accounts[i].0), accounts[i].2));
    taken.iter().for_each(|x| b.deposit(x.to, x.n).unwrap());
    let first = ByProof::of(b);
    let mut l = first.vault(&chain.instance(), &genesis);
    let rent = l.svm.get_balance(&l.vault).unwrap();
    accounts.iter().for_each(|(to, _, n)| l.deposit(*n, *to));
    let r = first.checked(&mut l, 50, &taken, &[]);
    let last = first.last.clone();
    let h = Header { inbox: 3, ..header_of(&l, &genesis.commitment(), last.commitment(), &[]) };
    l.settle_with(&h, &l.certificate(&h, &[0, 1, 2]), true, &[r]).unwrap();
    l.warp(LEASE_SLOTS + WIND_SLOTS + 1);
    l.wind_out().unwrap();

    let custom = |r: TransactionResult, e: Unshown, checks: &[u32]| assert!(refused_with(&error_of(r), &unshown(e), checks), "{e:?}");
    let denied = |r: TransactionResult| assert!(denied(r, &[707]));
    let (home, other) = ([0xE5; 32], [0xE6; 32]);
    for k in [home, other] {
        l.svm.airdrop(&Pubkey::new_from_array(k), 1_000_000).unwrap();
    }
    let paid_to = |l: &L1| l.svm.get_balance(&Pubkey::new_from_array(home)).unwrap() - 1_000_000;
    let signed = |by: &SigningKey, m: Digest| (addr(by), by.sign(&m).to_bytes(), m.to_vec());
    let consent = |by: &SigningKey, k: &Address| signed(by, l1_claims::escape_message(&vault.to_bytes(), &root_of(k), &home));

    // The consent that empties an account without a floor takes nothing here.
    let whole = |by| last.escape(&root_of(&TREASURY), by).unwrap();
    custom(l.escape(&TREASURY, home, &whole(wind_out::OWNER), Some((consent(&owner, &TREASURY), [floor, circuit.digest()].concat())), None), Unshown::Rule, &[751]);
    denied(l.escape(&TREASURY, home, &whole(wind_out::SIGNER), Some((consent(&owner, &TREASURY), vec![])), None));
    // One update after another, each once, by its owner and to whom the owner names.
    let update = |paid: u64| {
        let u = l1_claims::LastUpdate { floor: &floor, circuit: &circuit, settled: 10, paid, lamports: 400_000 };
        let data = u.data(&circuit.solve(10 + paid, 10 + paid + 400_000).unwrap()).unwrap();
        (data, u.message(&vault.to_bytes(), &root_of(&TREASURY), &home))
    };
    let data = whole(wind_out::TREASURY);
    let (first, m) = update(0);
    denied(l.escape(&TREASURY, home, &data, Some((signed(&thief, m), first.clone())), None));
    denied(l.escape(&TREASURY, other, &data, Some((signed(&owner, m), first.clone())), None));
    let mut all = first.clone();
    all[58..66].copy_from_slice(&800_000u64.to_le_bytes());
    custom(l.escape(&TREASURY, home, &data, Some((signed(&owner, m), all)), None), Unshown::Program, &[738]);
    let r = l.escape(&TREASURY, home, &data, Some((signed(&owner, m), first.clone())), None).unwrap();
    println!("an update of a frozen treasury: {} units", r.compute_units_consumed);
    assert_eq!(paid_to(&l), 400_000);
    custom(l.escape(&TREASURY, home, &data, Some((signed(&owner, m), first)), None), Unshown::Program, &[732]);
    let (second, m) = update(400_000);
    l.escape(&TREASURY, home, &data, Some((signed(&owner, m), second)), None).unwrap();
    assert_eq!(paid_to(&l), 800_000);
    let (third, m) = update(800_000);
    assert!(bad_state(l.escape(&TREASURY, home, &data, Some((signed(&owner, m), third)), None), &[746]));

    // A program's account, when the program runs on its state.
    let runs = |k: &Address, state| (last.escape(&root_of(k), wind_out::RUNS).unwrap(), l1_claims::escape_by_run(&of_prog, state, &prog));
    let (data, run) = runs(&CELL, 9);
    denied(l.escape(&CELL, home, &data, Some((consent(&thief, &CELL), run.clone())), None));
    custom(l.escape(&CELL, home, &data, Some((consent(&owner, &CELL), runs(&CELL, 8).1)), None), Unshown::Program, &[742]);
    l.escape(&CELL, home, &data, Some((consent(&owner, &CELL), run.clone())), None).unwrap();
    assert_eq!(paid_to(&l), 1_700_000);
    assert!(bad_state(l.escape(&CELL, home, &data, Some((consent(&owner, &CELL), run)), None), &[740]));
    let (data, run) = runs(&STUCK, 4);
    custom(l.escape(&STUCK, home, &data, Some((consent(&owner, &STUCK), run)), None), Unshown::Program, &[718]);
    assert_eq!(l.svm.get_balance(&l.vault), Some(rent + 700_000));
}

/// Mainnet's token program is called with the house of its caller named and the digest of what the house does at the end of its data:
/// alice pays bob in tokens and opens an escrow for him in her house, both or neither.
#[test]
fn a_program_and_a_house_in_one_transaction() {
    use panzk_zkvm::solana_squared::home::{self, Call, ESCROW_OPEN, House, HouseKey, HouseLeg, OWNER, Opening, Turn};
    const HOUSE: Address = [0xD0; 32];
    let (u, mallory) = (users(), user(77));
    let (alice, bob) = (addr(&u.alice), addr(&u.bob));
    let programs = vec![(TOKEN, load_elf(&root().join("solana-lift/programs/spl_token.so")))];
    // Its bytecode is run: `token` would name the program whose transfers a receiver does by a rule.
    let programs = Programs { deployed: programs, token: [6; 32], reserved: Reserved::runtime(), rent: panzk_zkvm::sbpf_zk_exec::cpi::RENT };
    let chain = Chain { id: solana_key(&CHILD), assets: BTreeMap::new(), bridged: Default::default(), programs, profile: E80 };
    let mut w = World::default();
    let of = StepChain { id: solana_key(&CHILD), profile: E80, solana: Some(w.add(chain.clone())), floors: None };

    let images = [
        of_token(USD_MINT, mint_bytes(1_000)),
        of_token(ata(&u.alice), token_bytes(&USD_MINT, &alice, 900)),
        of_token(ata(&mallory), token_bytes(&USD_MINT, &addr(&mallory), 100)),
        of_token(ata(&u.bob), token_bytes(&USD_MINT, &bob, 0)),
    ];
    let key = HouseKey { owner: solana_key(&alice), authors: vec![] };
    let before = House::new(solana_key(&alice));
    let named = |h: &House| step::short(&h.commitment());
    let account = VkAccount { vk: step::wide(&claims::vk_of(&VkDesc::House(key.clone()))), floor: None, commitment: step::wide(&named(&before)), port: vec![(NATIVE, 0)], nonce: 0 };
    let mut accounts: Vec<_> = images.iter().map(|a| (root_of(&a.pubkey), step_account(a).unwrap())).collect();
    accounts.push((root_of(&HOUSE), Account::Vk(account)));
    let ledger = StepLedger::genesis_with(accounts, &[], &[root_of(&USD_MINT)]).unwrap();
    let images = images.into_iter().map(|a| (a.pubkey, a)).collect();
    let mut c = Claiming { b: Batch::new(of.instance(), &ledger), chain, images, proofs: Vec::new() };
    c.deposit(alice, 100_000);
    c.deposit(addr(&mallory), 100_000);

    // An escrow of forty thousand lamports from the owner to the second member.
    let name = [7, 0, 0, 0, 0, 0, 0];
    let operands = [&[NATIVE, 40_000, 5, 60, OWNER, 2, 0][..], &[0; 7], &[3], &name].concat();
    let open = Turn { cell: name, caller: OWNER, tag: ESCROW_OPEN, seq: 0, co: 0, operands, under: None, posted: false };
    let calls = vec![Call::Join(solana_key(&bob)), Call::Turn(open)];
    let after = before.run(0, &calls, &[]).unwrap().after;
    let asks = |by: &SigningKey, tokens: u64, calls: &[Call]| {
        let mut t = token_transfer(by, &u.bob, tokens);
        t.accounts.push((HOUSE, false, true));
        t.data.extend(home::digest_of(&solana_key(&HOUSE), calls));
        [transfer(addr(by), true, HOUSE, 40_000), t]
    };
    // The transaction of a message of `by`, in a batch of its own, and what its claims' proofs are held to.
    let settle = |by: &SigningKey, asked: &[Call], tokens: u64| -> Result<(), String> {
        let m = message(&c.chain, 1, &addr(by), &asks(by, tokens, asked));
        let legs = vec![StepLeg { key: root_of(&HOUSE), commitment: named(&after), moves: Moves::lamports(40_000), auth: Auth::Claimed }];
        let images = message_accounts(&m)?.iter().filter_map(|k| c.images.get(k).cloned()).collect();
        let (t, evidence, _) = claims::solana_run(&c.chain, m.clone(), vec![by.sign(&m).to_bytes()], images, &Default::default(), legs)?;
        let mut b = c.b.clone();
        b.transaction(&t).map_err(|e| format!("{e:?}"))?;
        let by = Opening::Message { message: m, called: vec![root_of(&HOUSE)] };
        let leg = HouseLeg { key: key.clone(), before: before.clone(), action: home::Action::Calls { calls: calls.clone(), paid: vec![], by } };
        claims::discharge(&w, &of, b.claims(), &ClaimBundle { proofs: vec![Proof::House(Box::new(leg)), evidence], pq: None })
    };
    settle(&u.alice, &calls, 250).unwrap();
    // Alice does not have the tokens: the program fails, and there is no transaction for the house to be in.
    assert!(settle(&u.alice, &calls, 901).is_err());
    // The message asks for something else, or somebody else asks.
    assert!(settle(&u.alice, &calls[..1], 250).unwrap_err().contains("does not ask for the calls"));
    assert!(settle(&mallory, &calls, 50).unwrap_err().contains("does not sign the transaction"));
}
