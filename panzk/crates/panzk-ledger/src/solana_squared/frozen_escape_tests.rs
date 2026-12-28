// SPDX-License-Identifier: AGPL-3.0-or-later
#[path = "frozen_escape_rights_tests.rs"]
mod rights;
use super::super::flow_curve::FlowOrderSpec;
use super::super::flow_keeper::{FlowLadder, FlowPayee, GRAINS};
use super::super::shielded_amm::Opening;
use super::super::shielded_note::{ShieldedKey, WayOut};
use super::super::step::{short, wide};
use super::*;
use dreggference_wire::pool5::{DrgPool5Note, POOL5_QUAD_ZERO_HASHES};
use dreggference_wire::pool_spend::quad_path_root;
use dsig_slab::slab_circuit::LoadedSlabCircuit;
use dsig_solana_wire::bridge_vault as v;
use dsig_solana_wire::ledger_run::{ZERO, chain_from};
use dsig_solana_wire::places::{EMPTY, digit, lone, place};
use dsig_solana_wire::wire;
use dsig_solana_wire::wprg::VkView;
use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::{VersionedMessage, v1};
use solana_signer::Signer as _;
use solana_transaction::versioned::VersionedTransaction;

const INST: Root = [21, 22, 23, 24];
const NOTES: Root = [5, 6, 7, 8];
const POOL: Root = [4; 4];
const TOKEN: u64 = 7;
const VERIFIER: Address = Address::new_from_array([98; 32]);
const PROGRAM: Address = Address::new_from_array([0x5E; 32]);
const VAULT_PROGRAM: Address = Address::new_from_array([0x51; 32]);
const DECIDER: [u8; 32] = [0xD0; 32];
const BOB: Hash = [0xB0; 32];
const EVE: Hash = [0xE0; 32];
const LADDER: FlowLadder = FlowLadder { base: 1_000, step: 100, size: 4_096 };

fn key() -> ShieldedKey {
    let out = Some(WayOut::by(VERIFIER.to_bytes(), 1));
    ShieldedKey { asset: TOKEN, pool: wide(&POOL), slack: [1 << 12; 2], floor: 1_000, epoch_slots: 2, out }
}

fn secret(n: u8) -> (Hash, Hash) {
    ([n; 32], [n ^ 0xFF; 32])
}

fn owned(n: u8, amount: u64) -> Owned {
    let (key, guard) = secret(n);
    Owned { note: DrgPool5Note::standard(note_asset(NATIVE), amount, owner_of(&key, &guard), [n; 24]), key, guard }
}

/// An order whose money goes to the owner of `secret(n)` and its goods to that of `secret(n + 1)`.
fn order(n: u8, side: FlowSide, lot_qty: u64, limit_tick: u8) -> KeeperFillCap {
    let collateral_per_lot = LADDER.collateral(side, limit_tick).unwrap();
    let of = |n: u8| { let (k, g) = secret(n); owner_of(&k, &g) };
    KeeperFillCap {
        venue_id: bytes(&POOL),
        spec: FlowOrderSpec { side, lot_qty, limit_tick },
        collateral_per_lot,
        amount: lot_qty * collateral_per_lot + 5,
        owner: of(n + 2),
        salt: [n; 24],
        to: FlowPayee { money_owner: of(n), goods_owner: of(n + 1), salt: [n ^ 0x42; 24] },
    }
}

fn market() -> Market {
    Market { venue: bytes(&POOL), money: note_asset(NATIVE), goods: note_asset(TOKEN) }
}

fn escrow(cap: &KeeperFillCap) -> Hash {
    cap.escrow(&note_asset(NATIVE), &note_asset(TOKEN)).commitment()
}

fn circuit(of: &(&[u8], &[u8])) -> LoadedSlabCircuit {
    LoadedSlabCircuit::from_slbc_bytes(of.0).unwrap()
}

/// The tape of a note's way out is a witness of the circuit Lean wrote, by the compiled Lean check, wherever the note is in the tree; and no other nullifier, amount, root, asset or key is.
#[test]
fn a_notes_trace_is_one_by_the_lean_check() {
    let notes: Vec<_> = (1..=6).map(|n| owned(n, 1_000 * u64::from(n))).collect();
    let s = Shielded::new(key(), INST, NOTES, 0).shield(notes.iter().map(|o| o.note).collect(), 0, Opening { exits: vec![], keys: vec![] }, 1).unwrap().after;
    let (c, scope) = (circuit(&NOTE), s.scope());
    for o in &notes {
        let (at, path, root) = s.placed_note(&o.note.commitment()).unwrap();
        let nf = pool5_nullifier(&o.key, &o.note.commitment(), at.into(), &scope);
        let trace = |o: &Owned, nf: &Hash, root: &Hash| note_trace(o, at.into(), &path, root, &scope, nf, &[9; 32]);
        let holds = |(public, full): (Vec<u64>, Zeroizing<Vec<u64>>)| c.lean_check(&public, &kept(&NOTE, &full));
        assert!(holds(trace(o, &nf, &root)));
        assert!(!holds(trace(o, &[3; 32], &root)) && !holds(trace(o, &nf, &[3; 32])));
        // More than the note has, another asset, a tag's note, and somebody without the key.
        let other = |f: &dyn Fn(&mut Owned)| { let mut x = *o; f(&mut x); holds(trace(&x, &nf, &root)) };
        assert!(!other(&|x| x.note.amount += 1) && !other(&|x| x.note.asset_id[0] ^= 1) && !other(&|x| x.key[0] ^= 1) && !other(&|x| x.guard[0] ^= 1) && !other(&|x| x.note.salt[0] ^= 1));
        // Another place in the tree gives the note another nullifier: it is not one that the circuit takes.
        let moved = pool5_nullifier(&o.key, &o.note.commitment(), u64::from(at) + 1, &scope);
        assert!(!holds(note_trace(o, u64::from(at) + 1, &path, &root, &scope, &moved, &[9; 32])));
    }
}

/// The path of a note at the left of a tree of depth 12 when that has grown to depth 20, and the root it leads to: the tree is the first of its new row at each level, and the rest is empty.
fn grown(path: &[QuadStep], cm: &Hash) -> (Vec<QuadStep>, Hash) {
    let more = (path.len()..POOL5_QUAD_MAX_DEPTH).map(|l| QuadStep { position: 0, siblings: [POOL5_QUAD_ZERO_HASHES[l]; 3] });
    let path: Vec<_> = path.iter().cloned().chain(more).collect();
    let root = quad_path_root(cm, &path);
    (path, root)
}

/// The circuit for a tree that grew is Lean's as well: the tape of a path of depth 20 is a witness of it, at the first place and at the last that the tree has. It is not one under the root of depth 12 of the same
/// notes, nor for a place outside of the tree; and neither circuit reads a path of another length.
#[test]
fn a_note_of_a_grown_tree_is_one_by_the_lean_check() {
    let o = owned(1, 1_500_000);
    let s = Shielded::new(key(), INST, NOTES, 0).shield(vec![o.note], 0, Opening { exits: vec![], keys: vec![] }, 1).unwrap().after;
    let (c, scope, cm) = (circuit(&WIDE_NOTE), s.scope(), o.note.commitment());
    let (at, path, small) = s.placed_note(&cm).unwrap();
    let (path, root) = grown(&path, &cm);
    let holds = |at: u64, path: &[QuadStep], root: &Hash| {
        let nf = pool5_nullifier(&o.key, &cm, at, &scope);
        let (public, full) = note_trace(&o, at, path, root, &scope, &nf, &[9; 32]);
        c.lean_check(&public, &kept(&WIDE_NOTE, &full))
    };
    assert!(holds(at.into(), &path, &root));
    assert!(!holds(at.into(), &path, &small), "the root of depth 12");
    // The last place: the rightmost child on every level.
    let last = (1u64 << (2 * POOL5_QUAD_MAX_DEPTH)) - 1;
    let right: Vec<_> = (0..POOL5_QUAD_MAX_DEPTH).map(|l| QuadStep { position: 3, siblings: [[l as u8 + 1; 32]; 3] }).collect();
    let far = quad_path_root(&cm, &right);
    assert!(holds(last, &right, &far));
    assert!(!holds(last + 1, &right, &far) && !holds(last - 1, &right, &far) && !holds(last & 0xFF_FFFF, &right, &far), "another place, or its low bits");
    // The proof says which circuit it is of; what no circuit reads is refused where it is made.
    let prove = |path: &[QuadStep], root: &Hash| prove_note(&o, at.into(), path, root, &scope, &[9; 32], 1, [7; 32]);
    assert_eq!(prove(&path, &root).unwrap().1.vk_digest, wide_note_key().1);
    assert_eq!(prove(&path[..POOL5_QUAD_DEPTH], &small).unwrap().1.vk_digest, note_key().1);
    for n in [0, POOL5_QUAD_DEPTH - 1, POOL5_QUAD_DEPTH + 1, POOL5_QUAD_MAX_DEPTH - 1] {
        assert!(prove(&path[..n], &quad_path_root(&cm, &path[..n])).is_err(), "a path of {n}");
    }
}

/// The same of a leg of an order, bought or sold, filled whole, in part or not at all; and nobody has the key of a leg by its opening.
#[test]
fn a_legs_trace_is_one_by_the_lean_check() {
    let (c, m) = (circuit(&LEG), market());
    let clear = FlowClear::new(&LADDER, 60, 100, GRAINS).unwrap();
    let mut owed = Vec::new();
    for (n, side, tick) in [(10, FlowSide::Buy, 70), (20, FlowSide::Buy, 60), (30, FlowSide::Buy, 40), (40, FlowSide::Sell, 50), (50, FlowSide::Sell, 60), (60, FlowSide::Sell, 90)] {
        let cap = order(n, side, 3, tick);
        for goods in [false, true] {
            let (k, g) = secret(n + u8::from(goods));
            let holds = |key: &Hash, guard: &Hash, bend: &dyn Fn(&mut Vec<u64>, &mut Vec<u64>)| {
                let (mut public, full) = leg_trace(&m, &clear, &cap, goods, key, guard, &[9; 32]).unwrap();
                let mut w = kept(&LEG, &full).to_vec();
                bend(&mut public, &mut w);
                c.lean_check(&public, &w)
            };
            assert!(holds(&k, &g, &|_, _| ()), "{n} {goods}");
            // The keeper's own key, that of whom the other leg is paid to, and the trader's of the escrow.
            for other in [secret(99), secret(n + u8::from(!goods)), secret(n + 2)] {
                assert!(!holds(&other.0, &other.1, &|_, _| ()), "{n} {goods}");
            }
            // The public words are the first of the trace: a price, a ration, the escrow, which leg, the amount.
            // The ration of the side that the order is not on is nothing to it: the path in the state says which clearing it was.
            let others = if side == FlowSide::Buy { 16 } else { 15 };
            for at in [12, 13, 14, 15, 16, 17, 21, 22] {
                assert_eq!(holds(&k, &g, &|p, w| { p[at] ^= 1; w[at] ^= 1; }), at == others, "{n} {goods}, word {at}");
            }
        }
        owed.push(cap.mint(&clear, &m.money, &m.goods).unwrap().money.amount);
    }
    // At 7,000 a grain: a buyer of three lots at 8,000 that is filled whole has 1,000 a grain back; at the tick itself 156 grains of a lot, and the five over; and a seller is paid.
    assert_eq!(owed, [768 * 1_000 + 5, 468 * 7_000 + 5, 768 * 5_000 + 5, 768 * 7_000, 768 * 7_000, 0]);
}

// --- On Solana ---

type Sent = Result<u64, Option<u32>>;

struct Chain {
    svm: LiteSVM,
    payer: Keypair,
    vault: Address,
    salt: u64,
}

fn signer(k: Address) -> AccountMeta { AccountMeta::new(k, true) }
fn rw(k: Address) -> AccountMeta { AccountMeta::new(k, false) }
fn ro(k: Address) -> AccountMeta { AccountMeta::new_readonly(k, false) }
fn metas<const N: usize>(a: [v::V3AccountMeta; N]) -> Vec<AccountMeta> {
    a.map(|m| AccountMeta { pubkey: m.pubkey.into(), is_signer: m.is_signer, is_writable: m.is_writable }).into()
}

const NAMESPACE: [u8; 32] = [0x77; 32];
const WIND: u64 = 1_000;
const HELD: u64 = 40_000_000;

impl Chain {
    /// A vault whose state is `state`, that pins `pins` for what leaves it when it is frozen, with [`HELD`] lamports of its reserve.
    fn new(state: &Hash, pins: &Pins) -> Self {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..");
        let at = |var: &str, or: &str| std::env::var_os(var).map_or_else(|| root.join(or), Into::into);
        let mut svm = LiteSVM::new().with_mainnet_features().with_builtins();
        for (id, so) in [
            (VAULT_PROGRAM, at("LEAN_VAULT_NODE_SO", "dsig-v2/crates/crossing-counter-sbf/artifacts/vault_node.so")),
            (PROGRAM, at("LEAN_ESCAPE_ITEM_SO", "dsig-v2/crates/crossing-counter-sbf/artifacts/escape_item.so")),
            (VERIFIER, at("DSIG_SOLANA_SBF_SO", "dsig-v2/crates/dsig-solana-sbf/target/deploy/dsig_solana_sbf.so")),
        ] {
            svm.add_program(id, &std::fs::read(&so).unwrap_or_else(|e| panic!("{}: {e}", so.display()))).unwrap();
        }
        let payer = Keypair::new_from_array([41; 32]);
        svm.airdrop(&payer.pubkey(), 1_000_000_000_000).unwrap();
        let vault = Address::find_program_address(&[v::VAULT_SEED, payer.pubkey().as_ref(), &NAMESPACE], &VAULT_PROGRAM).0;
        let mut c = Chain { svm, payer, vault, salt: 0 };
        c.svm.warp_to_slot(100);
        let me = c.me();
        let ix = v::encode_init_vault_v3(
            &NAMESPACE, &DECIDER, &[0xD1; 32], &v::settle_vk_hash_v3(&HostKeccak256, &DECIDER, &[1; 32], vault.as_array()),
            &v::escape_vk_hash_v3(&HostKeccak256, PROGRAM.as_array(), &pins.circuit_id(), vault.as_array()), &[0x55; 32], &[0xEE; 32], state, 50, 100, WIND, 0, 0,
        );
        c.send(VAULT_PROGRAM, metas(v::init_vault_v3_accounts(me.to_bytes(), vault.to_bytes(), [0; 32])), &ix).unwrap();
        let entry = Address::find_program_address(&[v::INBOX_V3_SEED, vault.as_ref(), &0u64.to_le_bytes()], &VAULT_PROGRAM).0;
        let accounts = metas(v::enqueue_sol_v3_accounts(me.to_bytes(), vault.to_bytes(), entry.to_bytes(), [0; 32]));
        c.send(VAULT_PROGRAM, accounts, &v::encode_enqueue_v3(&[0; 32], HELD, me.as_array(), &[7; 32], 0, 0, &[])).unwrap();
        c
    }

    fn me(&self) -> Address { self.payer.pubkey() }
    fn lamports(&self, k: &Hash) -> u64 { self.svm.get_balance(&Address::new_from_array(*k)).unwrap_or(0) }
    fn data(&self, k: &Address) -> Vec<u8> { self.svm.get_account(k).map_or(vec![], |a| a.data) }

    /// The units of one instruction, or the number of the check that refused it: Lean `Stm.refusal` is one more.
    fn send(&mut self, program: Address, accounts: Vec<AccountMeta>, data: &[u8]) -> Sent {
        self.svm.expire_blockhash();
        let ix = Instruction { program_id: program, accounts, data: data.to_vec() };
        let config = v1::TransactionConfig::empty().with_compute_unit_limit(1_400_000).with_loaded_accounts_data_size_limit(64 << 20);
        let m = v1::Message::try_compile_with_config(&self.me(), &[ix], self.svm.latest_blockhash(), config).unwrap();
        self.svm.send_transaction(VersionedTransaction::try_new(VersionedMessage::V1(m), &[&self.payer]).unwrap()).map(|r| r.compute_units_consumed).map_err(|e| {
            let said = format!("{:?}", e.err);
            assert!(!e.meta.logs.join("\n").contains("ccess violation"), "a fault that is no check's: {:?}", e.meta.logs);
            said.split("Custom(").nth(1).and_then(|t| t.split(')').next()?.parse::<u32>().ok()).map(|n| n - 1)
        })
    }

    /// Seal a circuit's key in the verifier program.
    fn seal(&mut self, salt: u8, (payload, digest): &SbfKey) -> Address {
        let (me, salt) = (self.me(), [salt; 32]);
        let at = Address::find_program_address(&[wire::VK_SEED, me.as_ref(), &salt], &VERIFIER).0;
        let both = vec![signer(me), rw(at)];
        self.send(VERIFIER, vec![signer(me), rw(at), ro(Address::default())], &[&[wire::OP_INIT_VK][..], &salt, &(payload.len() as u32).to_le_bytes()].concat()).unwrap();
        for (i, chunk) in payload.chunks(3_000).enumerate() {
            self.send(VERIFIER, both.clone(), &[&[wire::OP_WRITE_VK][..], &(3_000 * i as u32).to_le_bytes(), chunk].concat()).unwrap();
        }
        while self.data(&at)[wire::VK_PHASE] != wire::PHASE_FROZEN {
            self.send(VERIFIER, both.clone(), &[wire::OP_FREEZE_VK]).unwrap();
        }
        assert_eq!(self.data(&at)[wire::VK_DIGEST..wire::VK_PHASE], digest[..]);
        at
    }

    /// Have the verifier program check a proof: the account that its writer shows it by.
    fn check(&mut self, vk: Address, (payload, _): &SbfKey, p: &ProvedSlab) -> Address {
        self.salt += 1;
        let (me, salt, proof) = (self.me(), wide_salt(self.salt), &p.proof_bytes);
        let at = Address::find_program_address(&[wire::STAGE_SEED, me.as_ref(), &salt], &VERIFIER).0;
        let both = vec![signer(me), rw(at)];
        let init = [&[wire::OP_INIT_STAGE][..], &salt, &p.statements_root, &1u16.to_le_bytes(), &[p.security_tier], &(proof.len() as u32).to_le_bytes()].concat();
        self.send(VERIFIER, vec![signer(me), ro(vk), rw(at), ro(Address::default())], &init).unwrap();
        let tail = VkView::parse(payload).unwrap().wprg.scratch_tail_bytes_for_tier(p.security_tier);
        let size = wire::slab_stage_size(p.security_tier, 0, proof.len(), tail).unwrap();
        while self.data(&at).len() < size {
            self.send(VERIFIER, both.clone(), &[wire::OP_WRITE_STAGE, 0, 0, 0, 0]).unwrap();
        }
        for (i, chunk) in proof.chunks(3_000).enumerate() {
            self.send(VERIFIER, both.clone(), &[&[wire::OP_WRITE_STAGE][..], &(3_000 * i as u32).to_le_bytes(), chunk].concat()).unwrap();
        }
        self.send(VERIFIER, vec![signer(me), ro(vk), rw(at)], &[wire::OP_FREEZE_STAGE]).unwrap();
        let crank = [&[wire::OP_VERIFY_CRANK, u8::MAX][..], &(dsig_solana_wire::meter::METER.budget as u32).to_le_bytes()].concat();
        let mut calls = 0;
        while self.data(&at)[wire::STAGE_PHASE] != wire::PHASE_VERIFIED {
            self.send(VERIFIER, vec![ro(vk), rw(at)], &crank).unwrap();
            calls += 1;
            assert!(calls < 256, "a proof that is not checked");
        }
        println!("a proof of {} bytes, checked in {calls} calls", proof.len());
        at
    }

    fn run_at(&self, salt: u64) -> Address {
        Address::find_program_address(&[RUN_SEED, self.me().as_ref(), &salt.to_le_bytes()], &PROGRAM).0
    }

    /// Begin a run and have it read `items`: where it is, or the call that was refused and by which check.
    fn read(&mut self, begun: &[u8], items: &[Vec<u8>]) -> Result<(Address, Vec<u64>), (usize, Option<u32>)> {
        self.salt += 1;
        let (me, run) = (self.me(), self.run_at(self.salt));
        let open = [&[OPEN][..], &self.salt.to_le_bytes(), begun].concat();
        let mut units = vec![self.send(PROGRAM, vec![signer(me), rw(run), ro(Address::default())], &open).map_err(|e| (0, e))?];
        for (i, item) in items.iter().enumerate() {
            let mut accounts = vec![signer(me), rw(run)];
            let data = if item.len() <= 3_000 { [&[ITEMS, 0][..], item].concat() } else {
                let from = Address::new_from_array([0xF7; 32]);
                self.svm.set_account(from, Account { lamports: 1 << 40, data: item.clone(), owner: Address::default(), executable: false, rent_epoch: u64::MAX }).unwrap();
                accounts.push(ro(from));
                [&[ITEMS, 1][..], &0u32.to_le_bytes(), &(item.len() as u32).to_le_bytes()].concat()
            };
            units.push(self.send(PROGRAM, accounts, &data).map_err(|e| (i + 1, e))?);
        }
        Ok((run, units))
    }

    fn certify(&mut self, run: Address, stage: Address) -> Sent {
        let me = self.me();
        self.send(PROGRAM, vec![signer(me), rw(run), ro(VERIFIER), rw(stage)], &[CERTIFY])
    }

    fn escape(&mut self, receipt: Address, item: &Hash, to: &Hash) -> Sent {
        let used = Address::find_program_address(&[b"SSQESCAP", self.vault.as_ref(), item], &VAULT_PROGRAM).0;
        let accounts = metas(v::escape_frozen_sol_v3_accounts(self.me().to_bytes(), self.vault.to_bytes(), receipt.to_bytes(), used.to_bytes(), *to, [0; 32]));
        self.send(VAULT_PROGRAM, accounts, &v::encode_escape_frozen_v3())
    }

    fn close(&mut self, at: Address) -> Sent {
        let me = self.me();
        self.send(PROGRAM, vec![signer(me), rw(at), rw(me)], &[CLOSE])
    }
}

fn wide_salt(n: u64) -> [u8; 32] {
    std::array::from_fn(|i| n.to_le_bytes().get(i).copied().unwrap_or(0))
}

/// A settled state whose one account is `s`, with `port` lamports, and what opens its record. It took in three entries.
fn settled(s: &Shielded, port: u64) -> (Hash, Vec<u8>) {
    let rec = [NOTES, short(&s.key.digest()), [5, 3, 0, 0], ZERO, s.commitment(), [1, port, 0, 0]];
    let accounts = lone(digit(&place(&NOTES), 0), chain_from(ZERO, &rec));
    let a = chain_from(ZERO, &[accounts, [7; 4], [2, 3, 0, 0]]);
    let blocks = [[&[[7; 4], [8; 4], [1, 2, 4, 5]][..], &rec].concat().as_flattened(), &[1], EMPTY.as_flattened()].concat();
    (bytes(&chain_from(ZERO, &[a, [8; 4], [1, 4, 5, 0]])), blocks.iter().flat_map(|w| w.to_le_bytes()).collect())
}

/// A frozen vault, by the programs that Lean writes and the slab verifier. Of a shielded account three owners have notes, one of them spent before the last settlement; one batch cleared a seller's and a
/// buyer's orders, and nobody settled either.
///
/// Ann leaves with her note; the seller and the buyer leave with what the batch owes them, to the lamport; and each once. A spent note, an order that was settled, a proof for somebody else, a clearing that the state
/// has not, a note's receipt under another ledger's name, and a run that has not read all of it are each refused by the check that is meant for them.
#[test]
fn notes_and_cleared_orders_leave_the_frozen_vault() {
    let notes = [owned(1, 1_500_000), owned(2, 3_000_000), owned(3, 700_000)];
    let made = Shielded::new(key(), INST, NOTES, 0).shield(notes.iter().map(|o| o.note).collect(), 0, Opening { exits: vec![], keys: vec![] }, 1).unwrap().after;
    let (ann, cat) = (&notes[0], &notes[2]);
    let leaves: Vec<Hash> = notes.iter().map(|o| o.note.commitment()).collect();
    let spent = made.nullifier(cat).unwrap();
    let clear = FlowClear::new(&LADDER, 60, 100, GRAINS).unwrap();
    let (sell, buy, done) = (order(10, FlowSide::Sell, 2, 50), order(20, FlowSide::Buy, 3, 60), order(30, FlowSide::Sell, 1, 50));
    let bare = Shielded::restore(key(), INST, NOTES, 0, &leaves, made.anchors().to_vec(), &[(spent, 2), ([0x99; 32], 5)], 5).unwrap();
    let s = bare.clone().with_waiting(escrow(&sell), clear).with_waiting(escrow(&buy), clear);
    // Seven more wait, so that the two are at places with others beside them.
    let s = (0..7u8).fold(s, |s, i| s.with_waiting([0x20 * i + 9; 32], clear));
    let (state, record) = settled(&s, HELD);
    let pins = Pins { instance: INST, verifier: VERIFIER.to_bytes(), tier: 1 };
    let mut c = Chain::new(&state, &pins);
    let vault = c.vault.to_bytes();
    let begun = |x: &EscapeItem, p: &Pins| s.escape_begun(x, &vault, &state, 3, p, &record);
    let (note_vk, leg_vk) = (c.seal(1, note_key()), c.seal(2, leg_key()));

    // --- What each makes on its own device ---
    let ann_out = s.escape_note(ann, &BOB, 1, [7; 32]).unwrap();
    let of = |n: u8| secret(n);
    let sell_out = s.escape_leg(&sell, (&of(10).0, &of(10).1), &BOB, 1, [8; 32]).unwrap();
    let buy_out = s.escape_leg(&buy, (&of(20).0, &of(20).1), &BOB, 1, [9; 32]).unwrap();
    assert_eq!((ann_out.amount, sell_out.amount, buy_out.amount), (1_500_000, 512 * 7_000, 468 * 7_000 + 5));
    // A keeper has the opening and not the key; an order that was settled does not wait.
    assert!(s.escape_leg(&sell, (&of(99).0, &of(99).1), &EVE, 1, [8; 32]).is_err());
    assert!(s.escape_leg(&done, (&of(30).0, &of(30).1), &BOB, 1, [8; 32]).is_err());

    let ann_stage = c.check(note_vk, note_key(), &ann_out.proof);
    let (run, units) = c.read(&begun(&ann_out, &pins), &s.escape_items(&ann_out).unwrap()).unwrap();
    println!("a note's run: {units:?} units");
    println!("its receipt: {} units", c.certify(run, ann_stage).unwrap());
    let receipt = c.data(&run);
    assert_eq!(receipt[..v::VERIFIED_RECEIPT_V3_MIN_LEN], ann_out.statement(&vault, &state).to_verified_receipt(&pins.circuit_id(), ann_stage.as_array(), &ann_out.proof.statements_root, c.me().as_array()));
    assert!(receipt[v::VERIFIED_RECEIPT_V3_MIN_LEN..].iter().all(|b| *b == 0));

    // Not before the vault is frozen.
    assert!(c.escape(run, &ann_out.item.id(), &BOB).is_err());
    c.svm.warp_to_slot(100 + WIND + 1);

    // --- A note ---
    let (had, reserve) = (c.lamports(&BOB), v::VaultV3::from_bytes(&c.data(&c.vault.clone())).unwrap().sol_reserve);
    assert!(c.escape(run, &ann_out.item.id(), &EVE).is_err(), "it pays whom the receipt says");
    println!("the vault pays a note: {} units", c.escape(run, &ann_out.item.id(), &BOB).unwrap());
    assert_eq!(c.lamports(&BOB), had + 1_500_000);
    assert_eq!(c.escape(run, &ann_out.item.id(), &BOB), Err(Some(22)), "once");
    c.close(run).unwrap();
    // Again by another run and the proof checked anew: the item is the same.
    let again = c.check(note_vk, note_key(), &ann_out.proof);
    let (run, _) = c.read(&begun(&ann_out, &pins), &s.escape_items(&ann_out).unwrap()).unwrap();
    c.certify(run, again).unwrap();
    assert_eq!(c.escape(run, &ann_out.item.id(), &BOB), Err(Some(22)));

    // --- The legs ---
    let mut paid = 1_500_000;
    for (out, what) in [(&sell_out, "a seller's money"), (&buy_out, "a buyer's rest")] {
        let stage = c.check(leg_vk, leg_key(), &out.proof);
        let items = s.escape_items(out).unwrap();
        // For somebody else the same proof is not of the statement; and a run that has not read the path says nothing.
        let (other, _) = c.read(&begun(&EscapeItem { to: EVE, ..out.clone() }, &pins), &items).unwrap();
        assert_eq!(c.certify(other, stage), Err(Some(1254)));
        let (more, _) = c.read(&begun(&EscapeItem { amount: out.amount + 1, ..out.clone() }, &pins), &items).unwrap();
        assert_eq!(c.certify(more, stage), Err(Some(1254)));
        let (early, _) = c.read(&begun(out, &pins), &items[..1]).unwrap();
        assert_eq!(c.certify(early, stage), Err(Some(1251)));
        let (run, units) = c.read(&begun(out, &pins), &items).unwrap();
        println!("{what}: {units:?} units, the receipt {} units", c.certify(run, stage).unwrap());
        c.escape(run, &out.item.id(), &BOB).unwrap();
        paid += out.amount;
        assert_eq!(c.lamports(&BOB), had + paid, "{what}");
        assert_eq!(c.escape(run, &out.item.id(), &BOB), Err(Some(22)), "{what}, once");
        c.close(run).unwrap();
    }
    assert_eq!(v::VaultV3::from_bytes(&c.data(&c.vault.clone())).unwrap().sol_reserve, reserve - paid);

    // --- What does not leave ---
    // A clearing at a better price than the batch's, and an escrow that does not wait, by the path of one that does.
    let items = s.escape_items(&sell_out).unwrap();
    let Item::Leg { escrow: cm, .. } = sell_out.item else { unreachable!() };
    for item in [Item::Leg { escrow: cm, clear: FlowClear { price: clear.price + 1, ..clear } }, Item::Leg { escrow: escrow(&done), clear }] {
        assert_eq!(c.read(&begun(&EscapeItem { item, ..sell_out.clone() }, &pins), &items).unwrap_err(), (2, Some(1232)));
    }
    // A note's state is not an order's: the run of a leg reads a path and no block.
    assert!(c.read(&begun(&sell_out, &pins), &s.escape_items(&ann_out).unwrap()).is_err());
    // A note that was spent in epoch 2: its nullifier is in that block, whatever is shown for it. And one in the block of the epoch the state was settled in.
    let whole = s.escape_items(&ann_out).unwrap();
    // Every spent nullifier — whether spent in epoch 2 or epoch 5 — is in the one global sorted-gap tree (call 2, check 1042).
    for nullifier in [spent, [0x99; 32]] {
        assert!(s.shown_unspent_of(&[nullifier]).is_err());
        let Item::Note { root, .. } = ann_out.item else { unreachable!() };
        let gone = EscapeItem { item: Item::Note { root, nullifier }, ..ann_out.clone() };
        // What showed it unspent in a state without it, swapped against the real global tree state.
        let others = if nullifier == spent { [([0x99; 32], 5)] } else { [(spent, 2)] };
        let before = Shielded::restore(key(), INST, NOTES, 0, &leaves, made.anchors().to_vec(), &others, 5).unwrap();
        let mut items = before.shown_unspent_of(&[nullifier]).unwrap();
        items[0] = whole[0].clone();
        assert_eq!(c.read(&begun(&gone, &pins), &items).unwrap_err(), (2, Some(1042)));
    }
    // A root that the state does not keep.
    let Item::Note { nullifier, .. } = ann_out.item else { unreachable!() };
    assert_eq!(c.read(&begun(&EscapeItem { item: Item::Note { root: [3; 32], nullifier }, ..ann_out.clone() }, &pins), &whole).unwrap_err(), (1, Some(1032)));
    // Another ledger's instance has other nullifiers, under which a spent note looks unspent. A receipt can be had for it, and this vault did not pin its name.
    let elsewhere = Pins { instance: [1, 2, 3, 4], ..pins };
    let t = Shielded::restore(key(), elsewhere.instance, NOTES, 0, &leaves, made.anchors().to_vec(), &[(spent, 2), ([0x99; 32], 5)], 5).unwrap();
    let t = t.with_waiting(escrow(&sell), clear).with_waiting(escrow(&buy), clear);
    let t = (0..7u8).fold(t, |t, i| t.with_waiting([0x20 * i + 9; 32], clear));
    assert_eq!(t.commitment(), s.commitment());
    let twice = t.escape_note(cat, &BOB, 1, [11; 32]).unwrap();
    let stage = c.check(note_vk, note_key(), &twice.proof);
    assert!(c.read(&begun(&twice, &pins), &t.escape_items(&twice).unwrap()).is_ok_and(|(run, _)| c.certify(run, stage) == Err(Some(1254))), "under the vault's own name the proof is of another scope");
    let (run, _) = c.read(&begun(&twice, &elsewhere), &t.escape_items(&twice).unwrap()).unwrap();
    c.certify(run, stage).unwrap();
    assert_eq!(c.escape(run, &twice.item.id(), &BOB), Err(Some(711)));
    // And another verifier, or another circuit, is another name: the vault takes the programs it pinned.
    assert_ne!(Pins { verifier: [1; 32], ..pins }.circuit_id(), pins.circuit_id());
    assert_ne!(Pins { tier: 2, ..pins }.circuit_id(), pins.circuit_id());
}

/// A frozen vault pays a note out of a tree that grew to depth 20, on a proof of the circuit for that depth; and a note under a root of depth 12 that the state still keeps, on one of the other. The vault
/// is not told which. A receipt under a digest that it did not pin, and a proof under one key for the statement of the other's root, are refused.
#[test]
fn a_note_of_a_grown_tree_leaves_the_frozen_vault_once() {
    let notes = [owned(1, 1_500_000), owned(2, 3_000_000)];
    let made = Shielded::new(key(), INST, NOTES, 0).shield(notes.iter().map(|o| o.note).collect(), 0, Opening { exits: vec![], keys: vec![] }, 1).unwrap().after;
    let leaves: Vec<Hash> = notes.iter().map(|o| o.note.commitment()).collect();
    // The state keeps the root from before the tree grew, and the one after.
    let (at, path, small) = made.placed_note(&leaves[0]).unwrap();
    let (path, root) = grown(&path, &leaves[0]);
    let anchors: Vec<Hash> = made.anchors().iter().copied().chain([root]).collect();
    let s = Shielded::restore(key(), INST, NOTES, 0, &leaves, anchors, &[([0x99; 32], 5)], 5).unwrap();
    let (state, record) = settled(&s, HELD);
    let pins = Pins { instance: INST, verifier: VERIFIER.to_bytes(), tier: 1 };
    let mut c = Chain::new(&state, &pins);
    let vault = c.vault.to_bytes();
    let begun = |x: &EscapeItem| s.escape_begun(x, &vault, &state, 3, &pins, &record);
    let (note_vk, wide_vk) = (c.seal(1, note_key()), c.seal(2, wide_note_key()));

    let bind = binding(&s.scope(), &BOB, notes[0].note.amount);
    let (nullifier, proof) = prove_note(&notes[0], at.into(), &path, &root, &s.scope(), &bind, 1, [7; 32]).unwrap();
    let ann = EscapeItem { item: Item::Note { root, nullifier }, to: BOB, amount: notes[0].note.amount, proof };
    let ben = s.escape_note(&notes[1], &BOB, 1, [8; 32]).unwrap();
    assert_eq!((ann.proof.vk_digest, ben.proof.vk_digest), (wide_note_key().1, note_key().1));
    let (ann_stage, ben_stage) = (c.check(wide_vk, wide_note_key(), &ann.proof), c.check(note_vk, note_key(), &ben.proof));
    c.svm.warp_to_slot(100 + WIND + 1);

    // Ann's note under the root of depth 12: her proof is of the other root's statement.
    let items = s.escape_items(&ann).unwrap();
    let (run, _) = c.read(&begun(&EscapeItem { item: Item::Note { root: small, nullifier }, ..ann.clone() }), &items).unwrap();
    assert_eq!(c.certify(run, ann_stage), Err(Some(1254)));
    // A run under another's circuit than the vault pinned has a name that the vault does not know, and does not take this proof.
    let head = begun(&ann);
    let at_wide = head.windows(32).position(|w| *w == wide_note_key().1).unwrap();
    let mut other = head.clone();
    other[at_wide] ^= 1;
    let (run, _) = c.read(&other, &items).unwrap();
    assert_eq!(c.certify(run, ann_stage), Err(Some(1253)));

    let had = c.lamports(&BOB);
    let mut paid = 0;
    for (out, stage, what) in [(&ann, ann_stage, "of depth 20"), (&ben, ben_stage, "of depth 12")] {
        let (run, units) = c.read(&begun(out), &s.escape_items(out).unwrap()).unwrap();
        println!("a note {what}: {units:?} units, the receipt {} units", c.certify(run, stage).unwrap());
        c.escape(run, &out.item.id(), &BOB).unwrap();
        paid += out.amount;
        assert_eq!(c.lamports(&BOB), had + paid, "{what}");
        assert_eq!(c.escape(run, &out.item.id(), &BOB), Err(Some(22)), "{what}, once");
        c.close(run).unwrap();
    }
    // The nullifier is one for both depths: the note that left at depth 20 does not leave again at depth 12.
    let again = s.escape_note(&notes[0], &BOB, 1, [9; 32]).unwrap();
    assert_eq!(again.item.id(), ann.item.id());
    let stage = c.check(note_vk, note_key(), &again.proof);
    let (run, _) = c.read(&begun(&again), &items).unwrap();
    c.certify(run, stage).unwrap();
    assert_eq!(c.escape(run, &again.item.id(), &BOB), Err(Some(22)));
}

// --- The vault that checks spends itself (`dsig_solana_wire::note_out`) ---

/// That vault knows the circuit of a leg by its digest, which no key names.
#[test]
fn the_vault_that_checks_spends_itself_knows_the_circuit_of_a_leg() {
    assert_eq!(dsig_solana_wire::note_out::LEG_KEY_SBF, leg_key().1, "{:02x?}", leg_key().1);
}

/// It reads the same order out of the same state: its run comes to the statement that the proof is of and to two records by which the order leaves once, and is whole only after the path. No byte of what it is shown can be
/// another.
#[test]
fn a_waiting_order_is_read_by_the_vault_that_checks_spends_itself() {
    use dsig_solana_wire::note_out::{NoteOut, Refused, WAITS, leg_ids, leg_words, statement_root};
    let clear = FlowClear::new(&LADDER, 60, 100, GRAINS).unwrap();
    let (sell, buy) = (order(10, FlowSide::Sell, 2, 50), order(20, FlowSide::Buy, 3, 60));
    let s = Shielded::new(key(), INST, NOTES, 0).with_waiting(escrow(&sell), clear).with_waiting(escrow(&buy), clear);
    let (state, record) = settled(&s, HELD);
    let state: [u8; 50] = std::array::from_fn(|i| state.get(i).copied().unwrap_or(0));
    let vault = [8; 32];
    for (cap, n, amount) in [(&sell, 10, 512 * 7_000), (&buy, 20, 468 * 7_000 + 5)] {
        let cm = escrow(cap);
        let begun = |clear: &FlowClear, amount: u64| [&BOB[..], &amount.to_le_bytes(), &cm, &clear.to_bytes(), &s.key_shown(), &record].concat();
        let open = |b: &[u8]| NoteOut::open_leg(&HostKeccak256, &[1; 32], &vault, &state, 3, &INST, b);
        let mut run = open(&begun(&clear, amount)).unwrap();
        // The statement is that of the trace its owner proves.
        let bind = binding(&s.scope(), &BOB, amount);
        let (k, g) = secret(n);
        let public = leg_trace(&market(), &clear, cap, false, &k, &g, &bind).unwrap().0;
        assert_eq!(public, leg_words(&market().venue, TOKEN, &clear.to_bytes(), &cm, amount, &bind));
        assert_eq!((run.statement, run.vk), (statements_root(&public), dsig_solana_wire::note_out::LEG_KEY_SBF));
        assert_eq!(run.statement, statement_root(&HostKeccak256, &<[u64; 27]>::try_from(public).unwrap()));
        let ids = leg_ids(&HostKeccak256, &cm);
        assert_eq!((run.nfs, ids[0] == ids[1]), (ids, false));
        assert_eq!(ids[0], Item::Leg { escrow: cm, clear }.id());

        let items = s.shown_pending(&cm).unwrap().1;
        assert_eq!(items[1].len(), WAITS);
        run.items(&items[0]).unwrap();
        // Between two calls it is in an account.
        let mut held = [0; dsig_solana_wire::note_out::RUN_LEN];
        run.write(&mut held);
        assert!(!run.whole() && NoteOut::read(&held).as_ref() == Some(&run));
        for at in (0..WAITS).step_by(37).chain([50, WAITS - 1]) {
            let mut other = items[1].clone();
            other[at] ^= 1;
            assert!(run.clone().items(&other).is_err(), "byte {at}");
        }
        let mut done = run.clone();
        done.items(&items[1]).unwrap();
        assert!(done.whole());
        // A clearing that it did not have, and the path of the other order.
        let mut bent = open(&begun(&FlowClear { price: clear.price + 1, ..clear }, amount)).unwrap();
        bent.items(&items[0]).unwrap();
        assert_eq!(bent.items(&items[1]), Err(Refused::Block));
        let other = if n == 10 { escrow(&buy) } else { escrow(&sell) };
        assert_eq!(run.clone().items(&s.shown_pending(&other).unwrap().1[1]), Err(Refused::Block));
        // More than the account's port has.
        assert_eq!(open(&begun(&clear, HELD + 1)).unwrap_err(), Refused::Amount);
    }
}

#[path = "frozen_partition_tests.rs"]
mod partition;
