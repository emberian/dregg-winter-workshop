// SPDX-License-Identifier: AGPL-3.0-or-later
//! Four seats, one proof vault, three epochs. The small registered test circuit checks the
//! rotation commitments. The node checks the actual book, leases, input lock and approvals.
use super::*;
use crate::anchor::{AnchorVote, Sealers, SealWire};
use crate::cli::bootstrap_l1_with_verifier;
use crate::config::{L1ExecutionKind, load_secret_32, write_private, write_secret_0600};
use crate::handover::custody::{Epoch, EpochKeys, Local};
use crate::inputs::{self, Inputs, Shows};
use crate::l1::{InMemoryLiteSvmL1, clean::{Kind, Rotation}};
use crate::quorum_seat::{Quorum, SeatKeys, nonce_of};
use crate::seats::{Gift, Offer};
use crate::tickets::{Opening as GivenKeys, SlabJob, Tickets};
use crate::vault_program;
use dsig_solana_wire::{bridge_vault::VERIFIED_RECEIPT_V3_MIN_LEN, field::Ext3, ssqbdec1::Circuit};
use panzk_zkvm::solana_squared::{
    blind_seq::Weights,
    flow_handover::ceremony::{self, Public},
    flow_admit::FlowAdmissionProof,
    flow_curve::{FlowOrderCiphertext, FlowSide},
    flow_share_proof::FlowShareKeys,
    round_layer::{Binding, RoundBook, RoundKeys, RoundSeeds, RoundSetup, open_round_layers},
    slot_encrypt::{GgmTicketMaster, L1_WINDOW_LOG2_DEFAULT, L1WindowEpoch, L1WindowKeys, L1WindowSeatTree, Setup, TicketLease,
        l1_entry_header, l1_window_key_hash, l1_window_of_slot, seal_l1_window_ticket, seal_single_use_ticket, verify_all_ticket_columns},
    step::approval::settlement_word,
};
use sha2::{Digest as _, Sha256};
use std::path::{Path, PathBuf};

const DRAW: Hash = [0x49; 32];
const SIGNERS: [usize; 3] = [0, 1, 3];

// x = 0, 1 or 2, y = x(x+1). Two packed equalities interpolate the four public
// words as 0, first or second. Arithmetic here is in characteristic two.
fn circuit([first, second]: [Hash; 2]) -> Circuit {
    let mut m = [[Ext3::ZERO; 256]; 4];
    let two = Ext3([2, 0, 0]);
    m[0][0] = Ext3::ONE;
    m[1][0] = Ext3::ONE;
    m[2][0] = Ext3::ONE;
    m[2][8] = Ext3::ONE;
    m[0][9] = Ext3::ONE;
    m[1][1] = Ext3::ONE;
    m[2][9] = two;
    for j in 0..2 {
        let g = 2 + j;
        let pack = |h: Hash| {
            let word = |i: usize| u64::from_le_bytes(h[8*i..8*i+8].try_into().unwrap());
            Ext3([word(2*j), word(2*j+1), 0])
        };
        let at = 4 * (2 * (12 + 2*j) + 1);
        m[2][at+g] = Ext3::ONE;
        m[2][at+8+g] = Ext3([0, 1, 0]);
        m[2][g] = pack(first);
        m[2][8+g] = (pack(second) + two * pack(first)) * (two * two + two).inverse();
    }
    Circuit(m)
}

// Use the same previous public, quorum and seat files as Flow's reshare command.
fn advance_flow(env: &Env, epoch: u8, owners: &[SigningKey], old: &Public, seats: &[FlowSeatSecret]) -> (Public, Vec<FlowSeatSecret>) {
    let ops: Vec<_> = owners.iter().enumerate().map(|(i, owner)| {
        ceremony::Operator::new(owner.clone(), [30 + 4*epoch + i as u8; 32])
    }).collect();
    let members = owners.iter().zip(&ops).map(|(owner, op)| {
        ceremony::Member::verify(owner.verifying_key().to_bytes(), &op.registration()).unwrap()
    }).collect();
    let range = env.shares.numbers(epoch.into());
    let plan = ceremony::Plan::new(env.instance, [epoch; 32], range.start, (range.end - range.start) as u32,
        3, members, Some((old, vec![0, 1, 3]))).unwrap();
    let deals: Vec<_> = plan.dealers().iter().map(|&i| {
        plan.reshare(&seats[i as usize], [40 + 4*epoch + i as u8; 32]).unwrap()
    }).collect();
    let transcript = plan.collect(&deals).unwrap();
    let pending: Vec<_> = ops.iter().enumerate().map(|(i, op)| transcript.receive(i as u16, op).unwrap()).collect();
    let receipts: Vec<_> = pending.iter().map(|p| p.receipt().to_vec()).collect();
    let public = transcript.finish(&receipts).unwrap();
    let secrets = pending.into_iter().map(|p| p.activate(&public).unwrap()).collect();
    (public, secrets)
}

/// Sixteen windows are a slab. The keys are of the one that L1's clock begins in and the next.
fn first_slab() -> u32 {
    let clock: solana_clock::Clock = litesvm::LiteSVM::new().get_sysvar();
    (l1_window_of_slot(clock.slot, L1_WINDOW_LOG2_DEFAULT) >> 4) as u32
}

struct Plan {
    keys: EpochKeys,
    windows: L1WindowKeys,
    owners: Vec<SigningKey>,
    locals: Vec<Local>,
    files: Vec<PathBuf>,
    registrations: Vec<crate::wire::HexBytes>,
}

impl Plan {
    fn new(env: &Env, first: &Tickets, dir: &Path, e: u8, owners: Vec<SigningKey>, flow: &Public, shares: Vec<FlowSeatSecret>) -> Self {
        let epoch = u64::from(e);
        let members: Vec<_> = owners.iter().map(|k| k.verifying_key().to_bytes()).collect();
        let roster = Handoff { epoch, members_root: members_root(&HostKeccak256, members.as_flattened()), ..env.roster };
        let start = env.shares.start(epoch);
        let count = (env.shares.start(epoch + 1) - start) as u32;
        let setup = Arc::new(RoundSetup::new(env.instance, epoch, 4, 1, start, count, 1).unwrap());
        let mut files = Vec::new();
        let mut secrets = vec![];
        let mut steps = vec![];
        let mut roots = vec![];
        let mut registrations = vec![];
        let mut seeds = vec![];
        let mut checks = FlowShareKeys { first: start, slots: count, keys: vec![] };
        for (i, s) in shares.into_iter().enumerate() {
            let step = dir.join(format!("committee-{i}.step.key"));
            let master = dir.join(format!("committee-{i}.master.key"));
            let share = dir.join(format!("committee-{i}.flow.key"));
            let mut signer = if e == 0 {
                SeatKeys::open(&step, &env.inst).unwrap()
            } else {
                write_secret_0600(&master, &[80+4*e+i as u8; 32]).unwrap();
                write_private(&share, &s.to_bytes().unwrap()).unwrap();
                SeatKeys::create(&step, &[90+4*e+i as u8; 32], &env.inst).unwrap()
            };
            let secret = load_secret_32(&master).unwrap();
            steps.push(signer.vk(epoch));
            let paths = vec![step, master, share];
            for path in &paths {
                std::fs::hard_link(path, path.with_extension("audit")).unwrap();
            }
            files.extend(paths.clone());
            let mut keys = tickets::Keys::new(i as u32, &BTreeSet::new());
            keys.enter(&roster, &secret);
            let tree = SlabJob::new(first, e.into()).run(&roster, i as u32, &secret).unwrap();
            roots.push(tree.root());
            registrations.push(SlabKeys::sign(&owners[i], &roster, e.into(), i as u32, first.slab.tickets, tree.root()).to_bytes().into());
            keys.put(tree);
            seeds.push(RoundSeeds::generate(setup.clone(), i as u32, &secret));
            checks.keys.push(s.share_prover(start, count).unwrap().key());
            let window = GgmTicketMaster::from_seed(i, epoch, *blake3::keyed_hash(&secret, b"window").as_bytes());
            secrets.push((keys, s, window, paths));
        }
        let rounds = Arc::new(RoundKeys { setup, roots: seeds.iter().enumerate().map(|(i, s)| (i as u32, s.root())).collect() });
        assert_eq!(&checks, flow.checks());
        let keys = EpochKeys {
            committee: Quorum::each(steps, 3).unwrap(),
            members,
            slab: tickets::slab_after(&first.slab, &roster, &[], e.into(), roots),
            rounds,
            flow: flow.key().clone(),
            checks,
        };
        let seed = keys.window_seed();
        let setup = Setup::new_single_use(seed, 4).unwrap();
        let mut windows = L1WindowKeys { seed, epoch, threshold: 3, tickets_log2: 4, slabs_log2: 1, first_slab: first_slab(), roots: vec![] };
        let mut books: Vec<_> = seeds.into_iter().map(|s| RoundBook::new(keys.rounds.clone(), s)).collect();
        for j in 0..4 {
            for i in 0..4 {
                let grant = books[i].seeds.grant(j as u32);
                books[j].receive(i as u32, grant);
            }
        }
        let locals = secrets.into_iter().zip(books).enumerate().map(|(i, ((tickets, flow, master, files), rounds))| {
            let tree = L1WindowSeatTree::build(&setup, &master, 4, windows.first_slab, 1).unwrap();
            windows.roots.push(tree.root());
            Local { member: i as u32, tickets, rounds, flow: vec![flow], master, tree, files }
        }).collect();
        Self { keys, windows, locals, owners, files, registrations }
    }

    fn rotation(&self) -> Rotation {
        Rotation { committee: self.keys.committee.root(), epoch_key_hash: l1_window_key_hash(&self.windows) }
    }

    /// What anybody has of it, without a member's secrets.
    fn epoch(&self, env: &Env, state: &DeskState, first: &Tickets) -> Epoch {
        self.keys.clone().bind(env, state, first, L1WindowEpoch::new(self.windows.clone()).unwrap()).unwrap()
    }

    fn install(&mut self, l: &InMemoryLiteSvmL1, t: &mut Two, seats: &mut [Env], first: &Tickets) {
        let mut locals = std::mem::take(&mut self.locals).into_iter();
        for env in seats.iter_mut().chain([&mut t.member, &mut t.sequencer]) {
            let mut epoch = self.epoch(env, &t.state, first);
            if let Some(local) = locals.next() {
                epoch = epoch.with_local(local).unwrap();
            }
            if self.windows.epoch == 0 {
                env.start_custody(l, epoch, vec![]).unwrap();
            } else {
                assert_eq!(env.stage_custody(epoch).unwrap(), self.rotation());
            }
        }
    }

    fn erased(&self, expected: bool) {
        Self::gone(&self.files, expected);
    }

    fn gone(files: &[PathBuf], expected: bool) {
        for path in files {
            assert_eq!(!path.exists(), expected);
            let bytes = std::fs::read(path.with_extension("audit")).unwrap();
            assert!(!bytes.is_empty());
            assert_eq!(bytes.iter().all(|b| *b == 0), expected);
        }
    }
}

struct OfferProof(FlowOrderCiphertext, FlowAdmissionProof);

fn admitted_offer(env: &Env, seq: u64, side: FlowSide, limit_tick: u8, tag: u8) -> OfferProof {
    use panzk_zkvm::solana_squared::{flow_curve::FlowOrderSpec, flow_keeper::FlowPayee};
    let pool = env.pool.as_ref().unwrap();
    let key = env.custody_flow_at(seq).unwrap();
    let collateral_per_lot = pool.ladder.collateral(side, limit_tick).unwrap();
    let cap = KeeperFillCap {
        venue_id: amm::flow_venue(&pool.shielded),
        spec: FlowOrderSpec { side, lot_qty: 55, limit_tick },
        collateral_per_lot, amount: 55 * collateral_per_lot, owner: [tag; 32], salt: [tag; 24],
        to: FlowPayee { money_owner: [1; 32], goods_owner: [2; 32], salt: [tag + 1; 24] },
    };
    let (order, proof) = crate::demo_seed::admitted_order(pool, key, &cap, env.profile()).unwrap();
    OfferProof(FlowOrderCiphertext::from_bytes(&order).unwrap(),
        FlowAdmissionProof::from_bytes(&hex::decode(proof).unwrap()).unwrap())
}

/// Exercise the installed Flow table separately from the small rotation
/// circuit. One resting bid was encrypted with the predecessor. The offer
/// is new, after restart. Each owner uses only its own current material.
fn cross_after_restart(env: &Env, seats: &mut [Env], seq: u64, previous: &EpochKeys, bid: OfferProof) {
    use panzk_zkvm::solana_squared::{
        flow_curve::{reconstruct_excess_demand, sum_flow_batch},
        shielded_note::scope,
        flow_share_proof::verify_flow_share,
    };
    let key = env.custody_flow_at(seq).unwrap();
    let checks = env.pool.as_ref().unwrap().flow_checks.as_ref().unwrap();
    assert_eq!(seq, checks.first);
    assert!(env.custody_flow_at(seq - 1).is_err());
    let pool = env.pool.as_ref().unwrap();
    let terms = AdmitStatement {
        venue: amm::flow_venue(&pool.shielded), money: amm::note_asset(NATIVE),
        goods: amm::note_asset(pool.shielded.asset), ladder: pool.ladder, most: FLOW_ADMIT_MAX_LOTS,
    };
    let ask = admitted_offer(env, seq, FlowSide::Sell, 50, 80 + seq as u8);
    let mut admitted = amm::AdmittedFlow::new(terms, key);
    for OfferProof(order, proof) in [&bid, &ask] {
        admitted.push(order.escrow_note_cm, order, FlowOrderCrowd::TradeNow, proof, env.profile()).unwrap();
    }
    let sum = sum_flow_batch(&[bid.0, ask.0]);
    let mut rows = vec![];
    for i in SIGNERS {
        let member = &mut seats[i];
        assert_eq!(member.custody_flow_at(seq).unwrap(), key);
        let local = member.custody_local(seq).unwrap();
        assert_eq!(local.member, i as u32);
        for secret in &local.flow {
            let prover = secret.share_prover(seq, checks.slots).unwrap();
            let row = secret.partial_decrypt_in_slot(&prover, &sum, seq).unwrap();
            let proof = secret.prove_share(&prover, &sum, &row).unwrap();
            assert!(verify_flow_share(checks, &sum, &row, &proof));
            assert!(!verify_flow_share(&previous.checks, &sum, &row, &proof));
            rows.push(row);
        }
    }
    assert!(reconstruct_excess_demand(key, &sum, seq, &rows[..2]).is_err());
    assert!(reconstruct_excess_demand(&previous.flow, &sum, seq, &rows).is_err());
    let opened = admitted.open(scope(&env.inst, &pool.notes), seq, &rows).unwrap();
    assert_eq!((opened.seq(), opened.clearing_tick(), opened.matched_lots()), (seq, 50, 55));
}

fn create(tag: u8) -> (Root, Vec<u8>) {
    let owner = SigningKey::from_bytes(&[tag; 32]).verifying_key().to_bytes();
    let vk = vk_of(&VkDesc::Signer(owner));
    let action = MempoolAction::CreateAccount { vk, commitment: PLAIN, number: 0, signer_pubkey_hex: Some(hex::encode(owner)) };
    (home_of(&vk, None, &PLAIN, 0), serde_json::to_vec(&action).unwrap())
}

fn post_window(l: &InMemoryLiteSvmL1, seats: &mut [Env], tag: u8) -> (Root, Vec<u8>) {
    let h = l.head().unwrap();
    let w = h.slot >> 6;
    let keys = L1WindowEpoch::new(seats[0].custody_epoch().unwrap().windows.keys().clone()).unwrap();
    assert_eq!(h.epoch_key_hash, keys.key_hash());
    let columns: Vec<_> = seats.iter_mut().map(|s| {
        let seat = s.custody_local(h.batch).unwrap();
        seat.tree.column(keys.setup(), &seat.master, w).unwrap()
    }).collect();
    let ticket = keys.ticket(w, &columns).unwrap();
    let header = l1_entry_header(&[0; 32], 0, &[1; 32], &[2; 32], 3, 0);
    let (account, plain) = create(tag);
    let (payload, _) = seal_l1_window_ticket(&ticket, &l.vault_address, &header, &plain, &[tag; 32]).unwrap();
    l.enqueue(Kind::EpochEnvelope, [2; 32], 0, Some([1; 32]), &payload, None).unwrap();
    assert_eq!(l.inbox_record(h.total).unwrap().payload, payload);
    (account, plain)
}

fn lock_inputs(plan: &Plan, env: &Env, seq: u64, p: &PublicPart) -> (Inputs, Sealers, SealWire) {
    let tickets = &env.custody_epoch().unwrap().tickets;
    let locked = Inputs::read(env, Some(tickets), seq, &p.inputs()).unwrap();
    let signed = crate::anchor::batch_seal(&env.instance, seq, &p.inputs()).unwrap();
    let sealers = Sealers::new(&plan.keys.members, &Weights { total: 4, of: vec![1; 4], before: vec![] }, None);
    let votes: Vec<_> = SIGNERS.map(|i| AnchorVote::Ed25519 {
        seat: i as u16, voter_pk: plan.keys.members[i], sig: plan.owners[i].sign(&signed.to_bytes()).to_bytes(),
    }).into();
    assert!(sealers.assemble(&signed, &votes[..2]).is_none());
    let seal = sealers.assemble(&signed, &votes).unwrap();
    sealers.check(&seal, &signed).unwrap();
    (locked, sealers, seal)
}

fn open_window(l: &InMemoryLiteSvmL1, t: &mut Two, seats: &mut [Env], index: u64, p: &PublicPart, seal: &SealWire) {
    assert!(seats[0].release_window(l, index, p, seal).err().unwrap().contains("still open"));
    l.warp_slots(64).unwrap();
    let mut wrong = p.clone();
    wrong.slot += 1;
    assert!(seats[0].release_window(l, index, &wrong, seal).is_err());
    let (columns, releases) = seats.iter_mut().map(|s| s.release_window(l, index, p, seal).unwrap()).unzip();
    let mut by = GivenKeys { columns, releases };
    assert!(seats[0].release_window(l, index, p, seal).is_err());
    by.releases.truncate(3);
    let mut short = by.clone();
    short.releases.pop();
    assert!(t.member.open_finalized_window(l, index, &short).is_err());
    for env in [&mut t.sequencer, &mut t.member] {
        env.open_finalized_window(l, index, &by).unwrap();
    }
}

// The three seats release a leased ticket inside their precommit layers only after signing the inputs.
fn open_account(l: &InMemoryLiteSvmL1, t: &mut Two, seats: &mut [Env], plan: &Plan, p: &mut PublicPart) -> Root {
    let seq = t.state.seq;
    let active = t.member.custody_epoch().unwrap();
    let s = &active.keys.slab;
    let at = (s.slab_id, 0);
    let tickets = &active.tickets;
    let owner = SigningKey::from_bytes(&[110 + seq as u8; 32]);
    let pk = owner.verifying_key().to_bytes();
    let signatures = seats.iter_mut().enumerate().map(|(i, env)| {
        let keys = &mut env.custody_local(seq).unwrap().tickets;
        let sig = keys.give_to(tickets, &plan.owners[i], at, pk, || Ok(())).unwrap();
        assert!(keys.give_to(tickets, &plan.owners[i], at, [0; 32], || panic!("double lease")).is_err());
        (i as u32, sig)
    }).collect();
    let lease = TicketLease { owner: pk, signatures };
    assert!(tickets.leased(at, &lease));
    let columns: Vec<_> = seats.iter_mut().map(|env| env.custody_local(seq).unwrap().tickets.column(at).unwrap()).collect();
    let setup = Setup::new_single_use(s.seed, 4).unwrap();
    let u = verify_all_ticket_columns(&setup, s.epoch, at.0, at.1, s.tickets, &s.roots, &columns).unwrap();
    let (account, message) = create(120 + seq as u8);
    let env = seal_single_use_ticket(&setup, s.epoch, at.0, at.1, 3, &u, None, &message, &[130 + seq as u8; 32]).unwrap().0;
    let env = env.owned_by(t.member.instance, lease, |m| owner.sign(m).to_bytes());
    assert!(tickets.owned(&env));
    p.items.push(MempoolAction::SealedGgEnvelope {
        envelope_wire_hex: hex::encode(env.to_bytes()), payer_pubkey_hex: None, fee: 0, fee_signature_hex: None,
    }.into());
    p.open_tickets = vec![tickets::number(at)];
    let mut omitted = p.clone();
    omitted.open_tickets.clear();
    assert!(t.member.check_custody_inputs(seq, &omitted).is_err());
    let (locked, sealers, seal) = lock_inputs(plan, &t.member, seq, p);
    open_window(l, t, seats, p.inbox, p, &seal);
    let tickets = &t.member.custody_epoch().unwrap().tickets;
    let batch = PublicPart::digest(&p.inputs());
    assert!(locked.sum.is_none());
    let mut layers = vec![];
    for i in SIGNERS {
        let seat = seats[i].custody_local(seq).unwrap();
        let releases = seat.tickets.give(tickets, &[at]).unwrap();
        let payload = tickets::encode_releases(&releases);
        let b = Binding { seq, round: 0, seat: i as u32, batch };
        let layer = seat.rounds.layer(&b, &payload).unwrap();
        assert!(seat.rounds.layer(&b, &payload).is_none());
        layers.push((b.seat, layer));
    }
    let by: Vec<_> = layers.iter().map(|(i, layer)| (*i, layer)).collect();
    let rounds = &plan.keys.rounds;
    let mut opened = open_round_layers(rounds, seq, 0, &batch, &by);
    let mut opening = GivenKeys { columns, releases: vec![] };
    for (i, _) in layers {
        let raw = opened.remove(&i).unwrap().unwrap().payload;
        opening.releases.extend(tickets::decode_releases(&raw).unwrap());
    }
    let plaintext = tickets.open(&env, &opening).unwrap().unwrap();
    assert_eq!(plaintext, message);
    let shows = Shows { seal: Some(seal), tickets_hex: vec![hex::encode(opening.to_bytes())] };
    p.opened_ggm_hex = vec![plaintext.into()];
    inputs::check_opened(&t.member, Some(tickets), &sealers, seq, p, &shows).unwrap();
    let mut short = p.clone();
    short.opened_ggm_hex.clear();
    assert!(assemble(&mut t.sequencer, &t.state, &short, &[], false).err().unwrap().contains("unresolved"));
    account
}

#[test]
fn unified_three_epoch_custody_rotation() {
    // The VSS deal and refresh have large fixed-size polynomial temporaries in debug builds.
    std::thread::Builder::new().stack_size(64 << 20).spawn(run_network).unwrap().join().unwrap();
}

fn run_network() {
    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions {
        drawn: Some(DRAW), pool: true, custody: true, max_rounds: 1, max_seqs: 3, first_epoch: Some(2),
        ticket_bits: 0, tickets: 8, relays: Some(0),
        execution: L1ExecutionKind::in_room(format!("open:{}", hex::encode([7; 32]))),
        ..KeygenOptions::new(dir.path().join("net"))
    }).unwrap();
    let mut m = made.manifest;
    let first = Tickets::of(&m).unwrap().unwrap();
    let sequencer = Env::new(&m, None, &made.keys_dir).unwrap();
    let owners: Vec<_> = (0..4).map(|i| load_ed25519_signing_key(made.keys_dir.join(format!("committee-{i}.ed25519.key"))).unwrap()).collect();
    let mut changed = owners.clone();
    changed[3] = SigningKey::from_bytes(&[222; 32]);
    let offer = Offer::sign(&changed[3], &sequencer.instance, "https://entering.example").unwrap();
    let gift = Gift::sign(&owners[3], &sequencer.instance, 2, 3, offer);

    let digest = std::fs::read_to_string(made.keys_dir.with_file_name("flow.digest")).unwrap();
    let pin = crate::config::decode_hex_exact("flow.digest", &digest).unwrap();
    let zero = Public::from_bytes(pin, &std::fs::read(made.keys_dir.with_file_name("flow.public")).unwrap()).unwrap();
    assert_eq!(sequencer.pool.as_ref().unwrap().flow_key.as_ref(), Some(zero.key()));
    assert_eq!(sequencer.pool.as_ref().unwrap().flow_checks.as_ref(), Some(zero.checks()));
    let genesis: Vec<_> = (0..4).map(|i| {
        let bytes = std::fs::read(made.keys_dir.join(format!("committee-{i}.flow.key"))).unwrap();
        let s = FlowSeatSecret::from_bytes(&bytes).unwrap();
        assert!(s.seat == i && s.is_of(zero.key()));
        s
    }).collect();
    let (one, first_shares) = advance_flow(&sequencer, 1, &owners, &zero, &genesis);
    let (two, second_shares) = advance_flow(&sequencer, 2, &changed, &one, &first_shares);
    // The first member's secrets of epoch 1 a second time, in other files: for one that is away for all of that epoch.
    let mut away = Plan::new(&sequencer, &first, &dir.path().join("away"), 1, owners.clone(), &one, first_shares.clone());
    let mut plans = [
        Plan::new(&sequencer, &first, &made.keys_dir, 0, owners.clone(), &zero, genesis),
        Plan::new(&sequencer, &first, &dir.path().join("one"), 1, owners, &one, first_shares),
        Plan::new(&sequencer, &first, &dir.path().join("two"), 2, changed, &two, second_shares),
    ];
    let rotations = plans.each_ref().map(Plan::rotation);
    let circuit = circuit([rotations[1].commitment(), rotations[2].commitment()]);
    let pins = m.custody.as_mut().unwrap();
    pins.batch_circuit = circuit.key_id(|b| Sha256::digest(b).into());
    pins.escape_circuit = [71; 32];
    // Keygen describes standalone forced windows. This vault opens
    // with the coupled preimage from Plan, including the Flow deal.
    // Mixing the two descriptions must fail before startup.
    pins.epoch_key_hash = rotations[0].epoch_key_hash;
    assert!(m.first_windows().is_err());
    m.forced_windows = None;
    // All participants start with the same finalized manifest.
    let mut sequencer = Env::new(&m, None, &made.keys_dir).unwrap();
    sequencer.faucet = Some(load_ed25519_signing_key(made.keys_dir.join("faucet.key")).unwrap());
    let verifier = vault_program::decider_of(None).unwrap().expect("emit solift/decider");
    let l = bootstrap_l1_with_verifier(&m, vault_program::LEAN, &made.keys_dir, Some(&verifier)).unwrap();
    let node = |i: u8| Env::new(&m, None, &dir.path().join(format!("node-{i}"))).unwrap();
    let mut seats: Vec<_> = (0..4).map(node).collect();
    let mut t = Two { state: DeskState::genesis(&sequencer, &m).unwrap(), sequencer, member: node(4), seats: vec![], records: vec![], last: None };
    plans[0].install(&l, &mut t, &mut seats, &first);
    let mut missing = node(40);
    missing.start_custody(&l, plans[0].epoch(&missing, &t.state, &first), vec![]).unwrap();
    let mut behind = node(5);
    behind.start_custody(&l, plans[0].epoch(&behind, &t.state, &first), vec![]).unwrap();
    let mut starts = 6;
    let mut late = None;
    let mut stale: Vec<PublicPart> = vec![];
    let mut opened_accounts = 0;
    for seq in 0..7 {
        let h = l.head().unwrap();
        let e = m.shares().epoch_of(seq) as usize;
        let closing = seq + 1 == m.shares().start(e as u64 + 1);
        let bid = closing.then(|| admitted_offer(&t.member, seq, FlowSide::Buy, 60, seq as u8));
        let leased = closing || seq == m.shares().start(2) + 1;
        let funding = seq == m.shares().start(e as u64);
        eprintln!("custody epoch {e}, batch {seq}, consumed {} of {}", h.consumed, h.total);
        assert_eq!((h.batch, h.epoch, h.committee, h.epoch_key_hash), (seq, e as u64, rotations[e].committee, rotations[e].epoch_key_hash));
        assert_eq!(t.state.seats.members(&t.member, h.epoch), plans[e].keys.members);
        assert_eq!(t.member.pool.as_ref().unwrap().flow_checks.as_ref(), Some(&plans[e].keys.checks));
        let mut forced = late.take();
        if leased {
            assert!(forced.is_none());
            forced = Some(post_window(&l, &mut seats, 150 + seq as u8));
        }
        let mut p = PublicPart { slot: seq+1, inbox: h.consumed, prices: [1,1,1000], ..PublicPart::default() };
        if seq == 0 { p.seats.push(gift.to_bytes().into()); }
        if funding && e < 2 {
            let next = &plans[e+1];
            p.slabs = next.registrations.clone();
            p.step_keys = next.owners.iter().enumerate().map(|(i, k)| {
                let word = crate::quorum_seat::NextKey::sign(k, &t.member.instance, next.windows.epoch, i as u32, &next.keys.committee.members[i].0);
                word.to_bytes().into()
            }).collect();
        }
        if closing {
            plans[e+1].install(&l, &mut t, &mut seats, &first);
            // The successor exists on every machine, but L1 still names
            // the original key. It is too early even after observing L1.
            t.member.observe_custody(&l).unwrap();
            assert_eq!(t.member.custody_flow_at(seq).unwrap(), &plans[e].keys.flow);
            assert!(t.member.custody_flow_at(seq + 1).is_err());
            let mut early = node(50 + e as u8);
            let pending = plans[e+1].epoch(&early, &t.state, &first);
            assert!(early.start_custody(&l, pending, vec![]).is_err());
            let mut epoch = plans[e+1].epoch(&behind, &t.state, &first);
            if e == 0 {
                epoch = epoch.with_local(away.locals.remove(0)).unwrap();
            }
            behind.stage_custody(epoch).unwrap();
            p.rotation = Some(rotations[e+1]);
            assert_eq!(t.member.custody_key_hash(seq), Some(rotations[e+1].epoch_key_hash));
            assert_eq!(t.state.seats.rotation(&t.sequencer, seq).unwrap(), p.rotation);
            assert_eq!(t.state.seats.rotation(&t.member, seq).unwrap(), p.rotation);
            let mut wrong = p.clone();
            wrong.rotation.as_mut().unwrap().epoch_key_hash = h.epoch_key_hash;
            assert!(t.member.check_custody_inputs(seq, &wrong).is_err());
            wrong.rotation = None;
            assert!(t.member.check_custody_inputs(seq, &wrong).is_err());
        }
        if forced.is_none() && h.consumed == h.total {
            l.enqueue(Kind::Deposit, [0x72; 32], 100_000, None, &[], None).unwrap();
        }
        let entries: Vec<_> = (h.consumed..l.head().unwrap().total).map(|i| l.inbox_record(i).unwrap().wire().to_entry().unwrap()).collect();
        p.deposits = entries.iter().map(|r| r.to_bytes().into()).collect();
        if forced.is_some() {
            assert!(assemble(&mut t.member, &t.state, &p, &[], false).err().unwrap().contains("waiting for a finalized inbox opening"));
        }
        if seq == 0 {
            // A private faucet leg cannot be shown to this vault. Keep its refusal separate from the public openings.
            let mut d = Draft::new(&mut t.sequencer, &t.state, &entries).unwrap();
            let action = MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(Trader::new(0).payee().0) };
            let item = d.item(&t.sequencer, action, Some(hex::encode([20; 32]))).unwrap();
            let error = d.offer(&mut t.sequencer, item).unwrap_err();
            assert!(error.contains("an account of notes whose legs its key does not have L1 shown"), "{error}");
        }
        if forced.is_some() && !leased {
            let (_, _, seal) = lock_inputs(&plans[e], &t.member, seq, &p);
            open_window(&l, &mut t, &mut seats, h.consumed, &p, &seal);
        }
        for old in &stale {
            let mut wrong = p.clone();
            wrong.items.push(old.items[0].clone());
            assert!(Inputs::read(&t.member, Some(&t.member.custody_epoch().unwrap().tickets), seq, &wrong.inputs()).err().unwrap().contains("stale"));
        }
        let account = leased.then(|| open_account(&l, &mut t, &mut seats, &plans[e], &mut p));
        let batch = assemble(&mut t.member, &t.state, &p, &[], false).unwrap();
        assert!(batch.results.iter().all(Result::is_ok), "{:?}", batch.results);
        if let Some(key) = account {
            assert_eq!(batch.results.len(), 1);
            assert_eq!(batch.results[0].as_ref().unwrap()["opened"], true);
            assert!(batch.after.ledger.get(&key).is_some());
            opened_accounts += 1;
            if closing { stale.push(p.clone()); }
        }
        if let Some((key, plain)) = forced {
            assert_eq!(batch.script.epoch_openings, [Some(plain)]);
            assert!(batch.after.ledger.get(&key).is_some());
        }
        let frame = t.member.custody_frame(&l, &batch).unwrap();
        let nonce = nonce_of(&m.vault_shares(), seq, 0).unwrap();
        let word = settlement_word(&frame.statement, &panzk_zkvm::solana_squared::batch::data_root(&batch.header.zoda), nonce, &t.member.inst);
        let signatures = SIGNERS.into_iter().map(|i| {
            let mut signer = SeatKeys::open(&plans[e].files[3*i], &t.member.inst).unwrap();
            (i as u32, signer.sign(nonce, &word).unwrap())
        }).collect();
        let approval = plans[e].keys.committee.approval(&signatures, nonce).unwrap();
        approval.check(&h.committee, &word).unwrap();
        if closing { assert!(approval.check(&rotations[e+1].committee, &word).is_err()); }
        let x = Ext3([if closing { e as u64+1 } else { 0 }, 0, 0]);
        let mut witness = [Ext3::ZERO; 32];
        witness[0] = x;
        witness[1] = x*x+x;
        let proof = l.prove_decider_settlement(&frame, &circuit, &witness).unwrap();
        let receipt = l.verify_external(&proof, VERIFIED_RECEIPT_V3_MIN_LEN, false).unwrap();
        crate::l1::clean::check_rotation_instruction(&l, receipt, &frame);
        if closing {
            // A transaction wins the race against the already proved receipt.
            late = Some(post_window(&l, &mut seats, 180 + seq as u8));
            // Whoever signs later signs the same: an entry after the locked prefix keeps no epoch open.
            assert_eq!(t.member.custody_frame(&l, &batch).unwrap().rotation, frame.rotation);
            plans[e].erased(false);
        }
        l.settle_receipt(receipt, &frame).unwrap();
        l.close_receipt(receipt).unwrap();
        let after = l.head().unwrap();
        assert_eq!(after.consumed, batch.header.inbox);
        assert_eq!(after.epoch, h.epoch + u64::from(closing));
        let rotation = rotations[after.epoch as usize];
        assert_eq!((after.committee, after.epoch_key_hash), (rotation.committee, rotation.epoch_key_hash));
        for env in seats.iter_mut().chain([&mut t.sequencer, &mut t.member]) {
            env.observe_custody(&l).unwrap();
            assert_eq!(env.custody_epoch().unwrap().number(), after.epoch);
            assert_eq!(env.draining_until(), closing.then_some(after.total));
            if closing { assert!(env.custody_local(seq).is_none()); }
        }
        if closing {
            assert_eq!(after.total, after.consumed+1);
            plans[e].erased(false);
            if e == 0 {
                // This follower lacked the newly finalized preimage.
                // Keep the old table, refuse fresh locks under either.
                assert!(missing.observe_custody(&l).is_err());
                assert_eq!(missing.custody_epoch().unwrap().number(), 0);
                assert!(missing.custody_flow_at(seq).is_err());
                assert!(missing.custody_flow_at(seq + 1).is_err());
                let next = plans[1].epoch(&missing, &batch.after, &first);
                missing.stage_custody(next).unwrap();
                assert!(missing.custody_flow_at(seq + 1).is_err());
                missing.observe_custody(&l).unwrap();
                assert_eq!(missing.custody_flow_at(seq + 1).unwrap(), &plans[1].keys.flow);
            }
            let mut restarted = node(60 + e as u8);
            let current = plans[e+1].epoch(&restarted, &batch.after, &first);
            restarted.start_custody(&l, current, vec![]).unwrap();
            let next = batch.after.seq;
            assert_eq!(next, seq + 1);
            cross_after_restart(&restarted, &mut seats, next, &plans[e].keys, bid.unwrap());
            // Substituting even a well-shaped set of roots for the right
            // number fails at the input check, before reading any orders.
            let p = PublicPart { flow_items: vec![0,1], ..PublicPart::default() };
            restarted.check_custody_inputs(next, &p).unwrap();
            restarted.pool.as_mut().unwrap().flow_checks.as_mut().unwrap().keys.swap(0, 1);
            assert!(restarted.check_custody_inputs(next, &p).is_err());
        }
        if closing || funding && e > 0 {
            // One that starts again does so in the epoch that L1 is in, and reads what the one before left in the inbox.
            let mut start = |of: &Plan, over: Vec<&Plan>| {
                let mut env = node(starts);
                starts += 1;
                let [now, over] = [vec![of], over].map(|l| l.into_iter().map(|p| p.epoch(&env, &batch.after, &first)).collect::<Vec<_>>());
                env.start_custody(&l, now.into_iter().next().unwrap(), over).map(|()| (env.custody_epoch().unwrap().number(), env.draining_until()))
            };
            let (now, was) = (after.epoch as usize, after.epoch as usize - 1);
            assert_eq!(start(&plans[now], vec![&plans[was]]).unwrap(), (after.epoch, closing.then_some(after.total)));
            assert!(start(&plans[was], vec![]).is_err() && start(&plans[now], vec![&plans[now]]).is_err());
        }
        if funding && e > 0 {
            plans[e-1].erased(true);
            assert!(t.member.open_finalized_window(&l, h.consumed, &GivenKeys {columns: vec![], releases: vec![]}).is_err());
            assert_eq!(again(&mut t.member, &t.state, &batch.script, &batch.header).unwrap().made, batch.after.made);
            let mut changed = batch.script.clone();
            changed.epoch_openings[0] = None;
            assert!(again(&mut t.member, &t.state, &changed, &batch.header).is_err());
        }
        t.records.extend(batch.after.records.pool.clone());
        t.state = batch.after;
    }
    assert_eq!(opened_accounts, 3);
    plans[0].erased(true);
    plans[1].erased(true);
    plans[2].erased(false);
    // It saw no settlement since the first epoch. It goes to the third at once, and has nothing left of the one that it missed.
    Plan::gone(&away.files[..3], false);
    assert_eq!(behind.custody_epoch().unwrap().number(), 0);
    behind.observe_custody(&l).unwrap();
    assert_eq!((behind.custody_epoch().unwrap().number(), behind.draining_until()), (2, None));
    assert_eq!(behind.pool.as_ref().unwrap().flow_checks.as_ref(), Some(&plans[2].keys.checks));
    Plan::gone(&away.files[..3], true);
}

// The producer fixture needs the initial coupled deal only. Use this
// test's normal binding and in-memory vault read at each restart. No
// registration, transition, proof of settlement or member local escapes.
impl crate::cli::GeneratedCluster {
    pub(crate) fn owner_genesis(&self) -> (NetworkManifest, impl Fn(&mut Env) -> Result<(), String>) {
        let mut m = self.manifest.clone();
        let dir = &self.keys_dir;
        let first = Tickets::of(&m).unwrap().unwrap();
        let env = Env::new(&m, None, dir).unwrap();
        let owners = (0..4).map(|i| load_ed25519_signing_key(dir.join(format!("committee-{i}.ed25519.key"))).unwrap()).collect();
        let pin = std::fs::read_to_string(dir.with_file_name("flow.digest")).unwrap();
        let pin = crate::config::decode_hex_exact("flow.digest", &pin).unwrap();
        let zero = Public::from_bytes(pin, &std::fs::read(dir.with_file_name("flow.public")).unwrap()).unwrap();
        let genesis = (0..4).map(|i| {
            FlowSeatSecret::from_bytes(&std::fs::read(dir.join(format!("committee-{i}.flow.key"))).unwrap()).unwrap()
        }).collect();
        let plan = Plan::new(&env, &first, dir, 0, owners, &zero, genesis);
        let pins = m.custody.as_mut().unwrap();
        assert_eq!(pins.batch_circuit, m.execution.keys().unwrap()[0]);
        pins.epoch_key_hash = plan.rotation().epoch_key_hash;
        m.forced_windows = None;
        let l = crate::cli::bootstrap_l1(&m, vault_program::LEAN, dir).unwrap();
        let state = DeskState::genesis(&env, &m).unwrap();
        let keys = plan.keys;
        let windows = plan.windows;
        (m, move |env| {
            let epoch = keys.clone().bind(env, &state, &first, L1WindowEpoch::new(windows.clone()).unwrap())?;
            env.start_custody(&l, epoch, vec![])
        })
    }
}
