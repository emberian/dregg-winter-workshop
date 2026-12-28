// SPDX-License-Identifier: AGPL-3.0-or-later
//! A wallet Renew reaches a registered MASP account through the public
//! batch reader. We trust the two starting notes in the restored snapshot.
//! Keygen supplies the Step identity but does not provision MASP accounts.

use super::*;
use dreggference_wire::pool5::{POOL5_QUAD_DEPTH, SparsePool5Tree};
use panzk_zkvm::solana_squared::{shielded_note::{scope, words}, step::account};
use std::process::Command;
use sha2::{Digest as _, Sha256};

const NOTES_ADDRESS: [u8; 32] = [0xc5; 32];
const FIXED: [u8; 32] = [10; 32];

// Commitments to the untouched asset 8 note and the asset 7 input, in order.
// Never take the initial root or authorized verification key from the packet.
fn leaves() -> [Hash; 2] {
    [
        "c97f1f50b9c7fd7db723ba49ec5785f4afd80ccb9e5d2ef40a5cb8d763b982dd",
        "dd1a255de9b597bc5f4eb686225d80d79cad6b26477aadda83394f753e2c2964",
    ].map(|s| decode_hex_exact("initial commitment", s).unwrap())
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Packet {
    version: u32,
    instance: String,
    account: String,
    leaves: [String; 2],
    records: [ShieldedRecordWire; 4],
    spend: String,
    after_root: String,
    circuit: String,
    start: Vec<u64>,
    state: Vec<u64>,
    public: Root,
    digest: Root,
}

impl Packet {
    fn read(path: &Path) -> Self {
        serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap()
    }

    fn action(&self) -> MempoolAction {
        MempoolAction::ShieldedRenew {
            spend_wire_hex: self.spend.clone(),
            kept: self.records[2].clone(),
            rest: self.records[3].clone(),
        }
    }

    fn check(&self, inst: Root, root: Hash) -> Spend {
        assert_eq!(self.version, 1);
        assert_eq!(self.instance, hex::encode(address_of(&inst)));
        assert_eq!(self.account, hex::encode(NOTES_ADDRESS));
        assert_eq!(self.circuit, hex::encode(amm::spend_circuit().digest50()));
        assert_eq!(self.leaves, leaves().map(hex::encode));
        let bytes = hex::decode(&self.spend).unwrap();
        let spend = Spend::from_bytes(&bytes).unwrap();
        assert_eq!(spend.to_bytes(), bytes);
        let hash = hex::encode(Sha256::digest(&bytes));
        assert_eq!(spend.anchor, root);
        let domain = scope(&inst, &key_of(&NOTES_ADDRESS));
        let binding = renew_binding(&domain);
        spend.check_machine(&domain, (&[0; 32], 0), &binding).unwrap();
        let mut expected = spend.words(&domain, 0, &binding);
        expected.extend(words(&binding));
        assert_eq!(self.start, expected);
        expected[37..].fill(0);
        assert_eq!(self.state, expected);
        assert_eq!(self.public, words(&binding));
        for (i, (record, cm)) in self.records.iter().zip(leaves().iter().chain(&spend.made)).enumerate() {
            assert_eq!(record.leaf_index, i as u64);
            assert!(record.sized());
            recorded(Some(record), cm).unwrap();
        }
        eprintln!("verified wallet spend {hash} for {}", self.instance);
        spend
    }
}

// The wallet lives in a separate Cargo workspace. Give it only the public
// configuration. A missing test, skipped case or missing output is fatal.
fn wallet(dir: &Path, m: &NetworkManifest) -> (Packet, Packet) {
    let chain = m.step_chain().unwrap();
    let g = m.genesis_pool.as_ref().unwrap();
    let way = g.way_out().unwrap();
    let pins = json!({
        "pins": {
            "bridge": hex::encode(m.program_id().unwrap()), "vault": hex::encode(m.vault_address().unwrap()),
            "chain": hex::encode(chain.digest()), "instance": hex::encode(address_of(&chain.instance())),
        },
        "account": g.notes_address_hex, "profile": m.profile,
        "exit": { "verifier": hex::encode(way.verifier), "key": hex::encode(way.key),
                  "tier": way.tier.to_string(), "legs": way.legs },
    });
    let path = dir.join("pins.json");
    serde_json::to_writer(std::fs::File::create_new(&path).unwrap(), &pins).unwrap();
    let fixed = dir.join("fixed.json");
    let parent = dir.join("parent.json");
    let status = Command::new(env!("CARGO"))
        .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/../../../dreggference/web/wallet-ext/wallet-wasm"))
        .args(["test", "--offline", "--locked", "--test", "cycle_renew", "--",
               "d12_expanded_base_and_one_step", "--exact", "--nocapture", "--test-threads=1"])
        .env("SSQ_MASP_PARENT_PINS", path)
        .env("SSQ_RENEW_EXPANDED_FIXTURE", &fixed)
        .env("SSQ_RENEW_PARENT_FIXTURE", &parent)
        .status().unwrap();
    assert!(status.success(), "wallet renewal failed: {status}");
    (Packet::read(&parent), Packet::read(&fixed))
}

struct Fixture {
    manifest: NetworkManifest,
    pre: DeskState,
    legacy: Root,
    unregistered: Ledger,
}

impl Fixture {
    fn new(dir: &Path) -> Self {
        let mut m = generate_cluster_configs(&KeygenOptions {
            drawn: Some([81; 32]), pool: false, max_seqs: 4, max_rounds: 1,
            ticket_bits: 0, tickets: 0, relays: Some(0),
            ..KeygenOptions::new(dir.join("network"))
        }).unwrap().manifest;
        let chain = m.step_chain().unwrap();
        let inst = chain.instance();
        assert_ne!(inst, key_of(&FIXED));
        assert!(m.genesis_pool.is_none() && m.genesis_markets.is_none());
        m.genesis_pool = Some(GenesisPoolConfig {
            pool_address_hex: hex::encode([0; 32]), notes_address_hex: hex::encode(NOTES_ADDRESS),
            faucet_pubkey_hex: m.faucet_pubkey_hex.clone(), usd_asset: 7, pool_fee_parts: 30,
            pool_lamports: 0, pool_tokens: 0, faucet_lamports: 0, faucet_tokens: 0,
            shielded_slack: [0; 2], shielded_floor: 1, epoch_slots: 16,
            exit_verifier_hex: hex::encode([0xe5; 32]), exit_tier: 1, shown_to_l1: false,
            flow_epoch_key_hex: None, flow_share_keys_hex: None, zero_leak_clearing: false, proved: None,
        });
        let legacy_pool = PoolEnv::of(&m).unwrap().unwrap();
        let legacy_key = legacy_pool.shielded;
        assert!(!legacy_key.on_l1() && !legacy_key.is_masp());
        let legacy = vk_of(&VkDesc::Shielded(legacy_key));
        let key = ShieldedKey::masp(legacy_key.pool, legacy_key.slack, legacy_key.floor, legacy_key.epoch_slots, legacy_key.out);
        let vk = private_notes::masp_vk(&key).unwrap();
        assert_ne!(vk, legacy);
        assert_ne!(vk, vk_of(&VkDesc::Shielded(key)));
        let notes = key_of(&NOTES_ADDRESS);
        let mut base = m.genesis_ledger().unwrap();
        let pool = Pool { lamports: 0, tokens: 0, fees: 0, withheld: 0 };
        base.begin_with(legacy_pool.pool, account(&vk_of(&VkDesc::FissionedPool(legacy_pool.amm)), &pool.commitment())).unwrap();
        let genesis = |registration, commitment| {
            let mut ledger = base.clone();
            let mut a = account(&registration, &commitment);
            let Account::Vk(v) = &mut a else { unreachable!() };
            v.port.push((NATIVE, 0));
            ledger.begin_with(notes, a).unwrap();
            ledger
        };

        // Separate genesis ledgers. Neither an empty slot nor a legacy
        // registration is permission to convert an account at spend time.
        let empty = Shielded::new(key, inst, notes, 0);
        let old = genesis(legacy, Shielded::new(legacy_key, inst, notes, 0).commitment());
        m.genesis_ledger_hex = hex::encode(old.to_snapshot_bytes());
        assert_eq!(PoolEnv::of(&m).unwrap().unwrap().shielded, legacy_key);
        m.genesis_ledger_hex = hex::encode(genesis(vk, empty.commitment()).to_snapshot_bytes());
        let env = Env::new(&m, None, &dir.join("genesis")).unwrap();
        let p = env.pool.as_ref().unwrap();
        assert_eq!((p.notes, p.shielded), (notes, key));
        let mut pre = DeskState::genesis(&env, &m).unwrap();

        // DeskState::genesis starts empty. Pin the initial public history
        // independently, then restore it against its own committed ledger.
        let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
        for cm in leaves() { tree.insert(cm).unwrap(); }
        let mut anchors = empty.anchors().to_vec();
        anchors.push(tree.root());
        let initial = Shielded::restore(key, inst, notes, 0, &leaves(), anchors, &[], 0).unwrap();
        let unregistered = genesis(legacy, initial.commitment());
        m.genesis_ledger_hex = hex::encode(genesis(vk, initial.commitment()).to_snapshot_bytes());
        assert_eq!(m.step_chain().unwrap(), chain);
        pre.ledger = m.genesis_ledger().unwrap();
        pre.leaves = Arc::new(leaves().to_vec().into());
        pre.notes = Some(Arc::new(initial));
        pre.holds(&env).unwrap();
        assert_eq!(PoolEnv::of(&m).unwrap().unwrap().shielded, key);
        let held = vk_account(&pre.ledger, &notes).unwrap();
        assert_eq!((held.vk, held.nonce), (wide(&vk), 0));
        assert_eq!(held.commitment, wide(&pre.notes.as_ref().unwrap().commitment()));
        Self { manifest: m, pre, legacy, unregistered }
    }

    fn open(&self, dir: &Path, who: &str) -> (Env, DeskState) {
        let env = Env::new(&self.manifest, None, &dir.join(who)).unwrap();
        assert_eq!(env.of, self.manifest.step_chain().unwrap());
        assert_eq!(env.of.instance(), env.inst);
        assert!(env.proved && env.claimless && !env.custody_room && env.room.is_some());
        assert!(self.manifest.execution.program_calls());
        assert_eq!(env.code_below().unwrap().tree, crate::core::tree_keys().unwrap().digest());
        let read = DeskState::from_bytes(&env, &self.pre.to_bytes()).unwrap();
        assert_eq!(read.ledger.root(), self.manifest.genesis_ledger().unwrap().root());
        self.pre.same_side_state(&read, &env).unwrap();
        (env, read)
    }

    fn controls(&self, dir: &Path, own: &Packet, other: &Packet) {
        let (mut env, pre) = self.open(dir, "controls");
        let notes = pre.notes.as_ref().unwrap();
        let spend = own.check(env.inst, notes.note_root());
        other.check(key_of(&FIXED), notes.note_root());
        assert_ne!(own.digest, other.digest);
        let wrong = scope(&env.inst, &key_of(&[0xc6; 32]));
        assert!(spend.check_machine(&wrong, (&[0; 32], 0), &renew_binding(&wrong)).is_err());
        assert!(spend.check_machine(&notes.scope(), (&[0; 32], 1), &renew_binding(&notes.scope())).is_err());

        // Change only the ledger VK under the same pinned environment.
        let mut bad = pre.clone();
        bad.ledger = self.unregistered.clone();
        refuse(&mut env, &bad, own.action(), "the notes account is not registered under this MASP program");

        let mut swapped = own.action();
        let MempoolAction::ShieldedRenew { kept, rest, .. } = &mut swapped else { unreachable!() };
        std::mem::swap(kept, rest);
        refuse(&mut env, &pre, swapped, "the note's change comes without its record");
        // Same two initial leaves and anchor, independently approved in a different scope.
        refuse(&mut env, &pre, other.action(), "recursive spend:");
    }

    fn assemble_both(&self, dir: &Path, packet: &Packet) {
        let (mut producer, pre) = self.open(dir, "producer");
        let (mut member, independent) = self.open(dir, "member");
        let pool = producer.pool.as_ref().unwrap();
        let (notes, key) = (pool.notes, pool.shielded);
        let account = vk_account(&pre.ledger, &notes).unwrap();
        let salt = [account.nonce, RENEW_SALT, 0, 0];
        let slot = pre.ledger.slot + 1;
        let spend = Spend::from_bytes(&hex::decode(&packet.spend).unwrap()).unwrap();
        let expected = pre.notes.as_ref().unwrap().renewed(spend.clone(), salt, slot).unwrap();
        let public = PublicPart {
            slot, inbox: pre.ledger.inbox, prices: [1, 1, 1_000],
            items: vec![packet.action().into()], ..PublicPart::default()
        };
        // The public path runs Draft::read -> tried_with -> Work::act on
        // both machines. No producer success bits or proofs go to the member.
        let action = &public.items[0].action;
        assert_eq!(crate::inclusion::lamport_fee(action), 0);
        let bytes = serde_json::to_vec(&public.items[0]).unwrap().len() as u64;
        let usage = Usage { bytes, bits: trace_bits(4, 0) };
        let mut meter = FeeMeter::default();
        meter.add(&public.prices(), usage).unwrap();
        assert!(meter.data > 0 && meter.proving > 0);

        // The same salt, claim and zero-move leg cannot also fund a fee.
        // Batch::transaction builds a tape. Step enforces conservation.
        let trial = |fee| {
            let mut batch = Batch::new(producer.inst, &pre.ledger);
            batch.tick();
            let update = leg(notes, expected.after.commitment(), 0, (NATIVE, 0), Auth::Claimed);
            batch.transaction(&Transaction { salt, legs: vec![update], fee, ..Transaction::default() }).unwrap();
            batch
        };
        let free = trial(0);
        free.run().unwrap();
        let charged = trial(1);
        assert_eq!(charged.claims(), free.claims());
        assert!(matches!(charged.run(), Err(StepError::Refused)));
        eprintln!("MASP action scope, registration and unfunded fee controls passed");

        let made = assemble(&mut producer, &pre, &public, &[], true).unwrap();
        let result = json!({ "commitment": hex::encode(spend.made[0]) });
        assert_eq!(made.results, [Ok(result)]);
        made.provable(&mut producer, &public).unwrap();
        assert_eq!(made.after.ledger.root(), free.ledger().root());
        eprintln!("MASP action producer passed");
        let read = PublicPart::from_bytes(&public.to_bytes()).unwrap();
        assert_eq!(read.to_bytes(), public.to_bytes());
        let seen = assemble(&mut member, &independent, &read, &[], false).unwrap();
        assert_eq!(made.results, seen.results);
        assert_eq!(made.header, seen.header);
        assert_eq!(made.tape, seen.tape);
        assert_eq!(made.data, seen.data);
        made.after.same_side_state(&seen.after, &member).unwrap();
        assert_eq!(made.after.to_bytes(), seen.after.to_bytes());

        let expected_claim = Claim::Leg {
            tx: tx_of(&salt, &[], std::iter::once(notes)), key: notes,
            before: pre.notes.as_ref().unwrap().commitment(), commitment: expected.after.commitment(),
            moves: Moves::lamports(0), vk: private_notes::masp_vk(&key).unwrap(), nonce: account.nonce, slot,
        };
        assert_eq!(made.tape.inst, producer.inst);
        assert_eq!(made.tape.claims, [expected_claim.clone()]);
        for a in [&made, &seen] {
            assert_eq!(a.meter, meter);
            assert_eq!(fees_collected(&pre, &a.after), 0);
            assert_eq!(a.after.ledger.vault, pre.ledger.vault);
            assert!(a.exits.is_empty() && a.deposits.is_empty());
            let [Proof::Proven(call)] = a.proofs.as_slice() else { panic!("expected only the bound program") };
            call.check_node(&producer.inst, &expected_claim).unwrap();
            let mut wrong = expected_claim.clone();
            if let Claim::Leg { vk, .. } = &mut wrong { *vk = self.legacy; }
            assert!(call.check_node(&producer.inst, &wrong).is_err());
            let held = vk_account(&a.after.ledger, &notes).unwrap();
            assert_eq!(held.vk, account.vk);
            assert_eq!(held.port, account.port);
            assert_eq!(held.nonce, account.nonce + 1);
            assert_eq!(held.commitment, wide(&expected.after.commitment()));
            let archived = a.after.notes.as_ref().unwrap();
            assert_eq!(archived.commitment(), expected.after.commitment());
            assert_eq!(hex::encode(archived.note_root()), packet.after_root);
            assert_eq!(archived.anchors(), expected.after.anchors());
            assert_eq!((archived.archived_note_count(), archived.archived_nullifier_count()), (5, 2));
            assert_eq!(a.after.leaves.iter().copied().collect::<Vec<_>>(), [leaves().as_slice(), &spend.made].concat());
            assert_eq!(a.after.spent.iter().copied().collect::<Vec<_>>(), spend.nullifiers.map(|nf| (nf, key.epoch(slot))));
            assert_eq!(a.after.records.pool, packet.records[2..]);
            assert_eq!(a.after.ledger.commitment(), a.header.post_state);
        }
        let checkpoint = DeskState::from_bytes(&member, &made.after.to_bytes()).unwrap();
        made.after.same_side_state(&checkpoint, &member).unwrap();
        refuse(&mut member, &checkpoint, packet.action(), "spent MASP note or expired anchor");

        let shown = crate::core::taken_in(&made.proofs).collect::<Vec<_>>();
        assert_eq!(shown.len(), 1);
        eprintln!("MASP action member and restart passed. Metered {bytes} bytes, {} bits, zero fee", usage.bits);
        let span = crate::core::prove_span(&made.tape, crate::core::SPAN_ROOM, &shown, false).unwrap();
        span.holds().unwrap();
        assert_eq!((span.statement().pre_root, span.statement().settled_root), (pre.ledger.root(), made.after.ledger.root()));
        assert!(span.claims.is_empty());
        assert_eq!(span.statement().outs[1..5], [0; 4]);
        eprintln!("MASP action closed instance={} root={} ledger={:?}", packet.instance, packet.after_root, made.tape.post);
    }
}

fn refuse(env: &mut Env, pre: &DeskState, action: MempoolAction, reason: &str) {
    let mut draft = Draft::new(env, pre, &[]).unwrap();
    let before = draft.ledger().root();
    let error = draft.offer(env, action.into()).unwrap_err();
    assert!(error.starts_with(reason), "wanted {reason}, got {error}");
    assert_eq!(draft.ledger().root(), before);
    assert!(draft.w.batch.claims().is_empty() && draft.w.proofs.is_empty());
    assert!(draft.w.state.records.pool.is_empty());
    assert!(draft.w.history.added.leaves.is_empty() && draft.w.history.added.spent.is_empty());
    eprintln!("MASP action refused: {reason}");
}

#[test]
#[ignore = "builds the wallet fixture and proves a full MASP closing"]
fn wallet_renewal_closes_on_registered_account() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    let fixture = Fixture::new(dir);
    let (renewal, elsewhere) = wallet(dir, &fixture.manifest);
    fixture.controls(dir, &renewal, &elsewhere);
    fixture.assemble_both(dir, &renewal);
}

#[test]
fn masp_registration_omits_single_asset_escape_pins() {
    let dir = tempfile::tempdir().unwrap();
    let fixture = Fixture::new(dir.path());
    let mut m = fixture.manifest;
    let named = m.cipherclerk_network_json().unwrap();
    let escape = &named["escape"];
    assert_eq!(escape["notesAccount"], hex::encode(NOTES_ADDRESS));
    assert_eq!(escape["direct"], true);
    for field in ["notesKeyShown", "exitVerifier", "exitTier", "poolAsset"] {
        assert_eq!(escape.get(field), Some(&Value::Null), "{field}");
    }

    // Change just the VK. The same quote asset and address now have an
    // ordinary single-asset registration, whose pins must still be readable.
    m.genesis_ledger_hex = hex::encode(fixture.unregistered.to_snapshot_bytes());
    let pool = PoolEnv::of(&m).unwrap().unwrap();
    assert!(!pool.shielded.is_masp());
    let named = m.cipherclerk_network_json().unwrap();
    let old = &named["escape"];
    assert_eq!(old["notesAccount"], escape["notesAccount"]);
    assert_eq!(old["poolAsset"], pool.shielded.asset.to_string());
    let way = pool.shielded.out.unwrap();
    assert_eq!(old["exitVerifier"], hex::encode(way.verifier));
    assert_eq!(old["exitTier"], way.tier);
    let shown = pool.shielded.parts(panzk_zkvm::solana_squared::shielded_note::CIRCUITS.each_ref());
    assert_eq!(old["notesKeyShown"], hex::encode(shown.concat()));
}
