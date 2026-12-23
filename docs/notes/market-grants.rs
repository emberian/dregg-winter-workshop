//! Public fixture keys. No broker, external service or transaction.
//! Exercise the actual Keygate channel policy in isolation.
#[rustfmt::skip]
#[allow(dead_code, unused_imports)]
#[path = "../../keygate/crates/keygate-solana-policy/src/channel.rs"]
mod gate;
use dregg_tab::CheckpointedTabPayer;
use dreggference_wire::{
    pool5_payword::{ShieldedPayWordPayer, ShieldedPayWordVerifier},
    protocol::NATIVE_SOL_MINT,
    receipt::sha256,
    tab_escrow::{ClaimPqTabArgs, OpenPqTabArgs, TabEscrow, MIN_CLAIM_GRACE_SLOTS as GRACE},
    tab_voucher::TabTickVerifier,
};
use dsig_mldsa::tab::{
    AllowancePayeeVerifier, AllowancePayer, AllowanceScope, RequestContext, Tab, TabEscrowState,
    TabEscrowTerms, TabSigner, TabTickVoucher, TickVerifyLimits,
};
use ring::signature::{Ed25519KeyPair, KeyPair};
type Word = [u8; 32];

fn public_tab() -> [u8; 108] {
    let worker = [3; 32];
    let owner = Ed25519KeyPair::from_seed_unchecked(&[12; 32]).unwrap();
    let tab = [7; 32];
    let allowance_id = [9; 32];
    let chain_id = gate::tab_chain_id(sha256, &tab, &allowance_id, &[2; 32], &worker, &[5; 32]);
    let (mut payer, pay_root) =
        CheckpointedTabPayer::new(tab, allowance_id, chain_id, 4, [10; 32]).unwrap();
    let args = OpenPqTabArgs {
        nonce: [1; 32],
        allowance_id,
        pay_root,
        max_ticks: 4,
        unit_price: 10,
        expiry_slot: 500,
        claim_grace_slots: GRACE,
        payer_pq_root: [2; 32],
        worker_ed448_id: [5; 32],
        model_id: 1,
        payment_decimals: 9,
    };
    let settle_dom = gate::settle_dom(&[44; 32], &[55; 32]);
    let policy = gate::ChannelPolicy {
        channel_id: tab,
        allowance_id,
        chain_id,
        settle_dom,
        pay_root,
        key_id: [13; 32],
        owner_pubkey: owner.public_key().as_ref().try_into().unwrap(),
        broker_pubkey: [14; 32],
        policy_version: 1,
        expiry_epoch: gate::custody_epoch(100),
        max_ticks: 4,
        unit_price: 10,
        deposit_cap: 40,
        max_fee_per_prompt: 30,
        window_secs: 3600,
        window_fee_cap: 30,
        agent_uid: 1000,
    };
    let signed = gate::SignedChannelPolicy::sign(policy, &owner).unwrap();
    let mut engine = gate::ChannelPolicyEngine::new(signed, Default::default()).unwrap();
    let open = |domain: &Word| {
        engine.policy().authorize_open_pq_tab(
            &worker,
            &args,
            1,
            &NATIVE_SOL_MINT,
            domain,
            gate::custody_epoch(100),
        )
    };
    assert_eq!(open(&settle_dom).unwrap(), 40);
    assert!(open(&[0; 32]).is_err());
    let mut escrow = TabEscrow::opened(sha256, &tab, [1; 32], worker, &args, NATIVE_SOL_MINT, 1, 1);
    let mut action = gate::TabTickRelease {
        tab_id: tab,
        tick: 3,
        delta_ticks: 3,
        cum_fee: 30,
        delta_fee: 30,
        settled_freivalds_ok: false,
    };
    assert!(engine.prepare(action.clone(), 100).is_err());
    action.settled_freivalds_ok = true;
    let prepared = engine.prepare(action, 100).unwrap();
    engine.commit(&prepared).unwrap();
    assert!(engine.commit(&prepared).is_err());
    let next = gate::TabTickRelease {
        tab_id: tab,
        tick: 4,
        delta_ticks: 1,
        cum_fee: 40,
        delta_fee: 10,
        settled_freivalds_ok: true,
    };
    assert!(matches!(
        engine.prepare(next, 101),
        Err(gate::ChannelError::VelocityExceeded { .. })
    ));
    let payment = payer.issue_tick(engine.ledger().last_tick).unwrap();
    let claim = ClaimPqTabArgs {
        tick: payment.tick,
        preimage: payment.preimage,
    };
    let begin = 501 + GRACE;
    escrow.initiate_expiry(begin).unwrap();
    let hash = |b: &[u8; 104]| dregg_tab::keccak256_single_block(b).unwrap();
    assert_eq!(escrow.claim(&claim, hash).unwrap(), 30);
    assert!(escrow.claim(&claim, hash).is_err());
    assert!(escrow.finalize_expiry(begin + GRACE - 1).is_err());
    assert_eq!(escrow.finalize_expiry(begin + GRACE).unwrap(), 10);
    println!("Keygate policy and DRGTAB01: 30 gross, 10 refund, stale prepare and velocity excess refused");
    payment.to_wire_bytes()
}

use panzk_zkvm::bushel_host::{cap_digest, AuthGrant, CapTable, GrantScope};
use dsig_mldsa::tab::Allowance;
use std::{fs, io::Write, path::Path, process::Command};

const OWNER: u64 = 1;
const AGENT: u64 = 2;
const SLOT: u32 = 7;
const OP: u32 = 0;

// Rebuild this fixture's grant turns from a fixed genesis. In a deployment,
// the signed host history must come from an independent authority.
fn directory(allowance: &Allowance, rotate: bool) -> CapTable {
    let via = AuthGrant {
        holder: OWNER,
        ops_mask: 0,
        cap: 0,
        ..AuthGrant::own(AGENT)
    };
    let mut table =
        CapTable::genesis(&[(OWNER, 0, AuthGrant::own(OWNER)), (OWNER, 1, via)]).unwrap();
    let grant = AuthGrant {
        holder: AGENT,
        scope: GrantScope::on(Target::index(71, 42)),
        ops_mask: 1 << OP,
        offset: allowance.budget_offset,
        cap: allowance.cap_amount,
        expiry_era: allowance.scope.era_ttl,
        ..AuthGrant::own(OWNER)
    };
    table.delegate_slot(OWNER, 0, 1, &grant, SLOT).unwrap();
    if rotate {
        assert_eq!(table.revoke_slot(OWNER, 0).unwrap(), 1);
        table.delegate_slot(OWNER, 0, 1, &grant, SLOT).unwrap();
    }
    table
}

// Park a local callback against the generation of the actual Bushel slot.
// The name, operation and model/prefix digests are fixed fixture inputs.
fn resolve(table: &CapTable, name: &str, allowance: &Allowance, era: u64) -> Option<Word> {
    if name != "assistant/infer" {
        return None;
    }
    let grant = table.invoke_via_slot(AGENT, SLOT, (71, 42), OP).ok()?;
    if grant.root != OWNER
        || grant.offset != allowance.budget_offset
        || grant.cap != allowance.cap_amount
        || !grant.caveats.is_empty()
        || era > grant.expiry_era
        || era > allowance.scope.era_ttl
    {
        return None;
    }
    let cap = cap_digest(table.slot(AGENT, SLOT)?);
    Some(sha256(&[
        b"parked-call/v1",
        name.as_bytes(),
        &OP.to_le_bytes(),
        &cap,
        &allowance.tab_id,
        &allowance.allowance_id,
        &allowance.worker_id,
        &allowance.scope.payee_id,
        &[81; 32],
        &[82; 32],
    ]))
}

// The local probe serializes a single writer and uses a fresh private dir.
fn persist(dir: &Path, name: &str, bytes: &[u8]) {
    let temp = dir.join("next");
    let mut file = fs::File::create_new(&temp).unwrap();
    file.write_all(bytes).unwrap();
    file.sync_all().unwrap();
    fs::rename(temp, dir.join(name)).unwrap();
    fs::File::open(dir).unwrap().sync_all().unwrap();
}

fn restored_watch(dir: &Path) {
    let mut book = TabEscrowState::from_wire(&fs::read(dir.join("escrow")).unwrap()).unwrap();
    let v = TabTickVoucher::from_wire_bytes(&fs::read(dir.join("voucher")).unwrap()).unwrap();
    let registered = &book.open_allowance(&v.allowance_id).unwrap().allowance;
    let parked: Word = fs::read(dir.join("parked")).unwrap().try_into().unwrap();
    let active = directory(registered, false);
    let rotated = directory(registered, true);
    // Compare at the same still-valid era to isolate replacement from timeout.
    assert_eq!(
        resolve(&active, "assistant/infer", registered, 2),
        Some(parked)
    );
    assert_ne!(
        resolve(&rotated, "assistant/infer", registered, 2).unwrap(),
        parked
    );
    assert!(resolve(&active, "assistant/infer", registered, 36).is_none());
    assert!(resolve(&active, "assistant/other", registered, 2).is_none());
    // The watcher presents earned evidence even though the old callback is stale.
    assert_eq!(book.settle_payee_voucher(&v).unwrap(), 3);
    book.check_invariants().unwrap();
    persist(dir, "escrow", &book.to_wire());
}

fn replay_delivery(book: TabEscrowState, voucher: &TabTickVoucher, parked: Word) -> TabEscrowState {
    use std::os::unix::fs::DirBuilderExt;
    let dir = std::env::temp_dir().join(format!("dww-grant-{}", std::process::id()));
    fs::DirBuilder::new().mode(0o700).create(&dir).unwrap();
    persist(&dir, "escrow", &book.to_wire());
    persist(&dir, "voucher", &voucher.to_wire_bytes());
    persist(&dir, "parked", &parked);
    drop(book);
    let run = || {
        let status = Command::new(std::env::current_exe().unwrap())
            .arg("--restore-watch")
            .arg(&dir)
            .status()
            .unwrap();
        assert!(status.success());
        fs::read(dir.join("escrow")).unwrap()
    };
    let accepted = run();
    // Lose the first acknowledgement. A second fresh process must preserve the same book.
    assert_eq!(run(), accepted);
    let restored = TabEscrowState::from_wire(&accepted).unwrap();
    assert_eq!(
        restored
            .open_allowance(&voucher.allowance_id)
            .unwrap()
            .highest_claimed_tick,
        3
    );
    for f in ["escrow", "voucher", "parked"] {
        fs::remove_file(dir.join(f)).unwrap();
    }
    fs::remove_dir(dir).unwrap();
    restored
}

fn main() {
    if std::env::args_os().nth(1).as_deref() == Some(std::ffi::OsStr::new("--restore-watch")) {
        restored_watch(Path::new(&std::env::args_os().nth(2).unwrap()));
        return;
    }

    let public = public_tab();
    let mut issuer = TabSigner::mldsa44([1; 32]);
    let terms = TabEscrowTerms {
        principal_vk: issuer.verifier_key(),
        escrow_nonce: [77; 32],
        total_budget: 100,
        slashing_reserve: 0,
        open_era: 0,
        era_expiry: 100,
    };
    let mut book = TabEscrowState::open(&terms).unwrap();
    let mut tab = Tab::new(&terms);
    book.advance_era(1).unwrap();
    let mut grant = |id: u8, max_ticks, ttl| {
        let worker = [id; 32];
        let payee = TabSigner::mldsa44([id + 10; 32]).party_id();
        let scope =
            AllowanceScope::new(payee, b"/model/", &[b"project"], 10, max_ticks, ttl).unwrap();
        let chain = tab.preview_next_payword_domain(&worker, &payee);
        let (mut payer, root) =
            AllowancePayer::new(tab.tab_id(), chain, max_ticks, [id + 20; 32]).unwrap();
        let signed = tab
            .grant_allowance(&mut issuer, worker, scope, 5, root, 1)
            .unwrap();
        payer.bind_allowance(&signed.allowance).unwrap();
        book.register_allowance(&signed).unwrap();
        (payer, signed, tab.clone())
    };
    let (mut a, first, mut stale) = grant(2, 6, 80);
    let (mut b, second, _) = grant(3, 4, 30);
    assert_eq!(book.locked_budget().unwrap(), 100);
    let s = &second.allowance;
    let (payee, id) = (s.scope.payee_id, s.allowance_id);
    assert_eq!(s.budget_offset, 60);
    let mut receiver = AllowancePayeeVerifier::from_registered_allowance(
        &second,
        &payee,
        &book,
        TickVerifyLimits::default(),
    )
    .unwrap();
    let parked = resolve(&directory(s, false), "assistant/infer", s, 2).unwrap();
    let tick = b.issue_tick(3).unwrap();
    let wrong = RequestContext {
        resource: b"/model/gate",
        tool_name: b"sample",
    };
    let right = RequestContext {
        resource: b"/model/gate",
        tool_name: b"project",
    };
    assert!(receiver.verify_tick(&tick, &wrong, 2).is_err());
    assert_eq!(receiver.highest_tick(), 0);
    // Raw identity verification knows the chain and bytes. QSAG also needs the authorized call.
    let mut wire =
        TabTickVerifier::new(s.tab_id, id, s.payword_domain(), s.pay_root, 4, 10, 4).unwrap();
    assert!(wire.verify_wire_tick(&public).is_err());
    assert_eq!(wire.verify_wire_tick(&tick.to_wire_bytes()).unwrap(), 3);
    assert_eq!(receiver.verify_tick(&tick, &right, 2).unwrap(), 3);
    let voucher_bytes = wire.current_voucher().to_wire_bytes();
    assert_eq!(voucher_bytes, receiver.current_voucher().to_wire_bytes());
    let voucher = TabTickVoucher::from_wire_bytes(&voucher_bytes).unwrap();
    // Reclaim initiates only after the grant's service and grace window.
    book.advance_era(36).unwrap();
    assert_eq!(book.initiate_expiry_reclaim(&id).unwrap(), 37);
    let bytes = book.to_wire();
    drop(book);
    let mut book = TabEscrowState::from_wire(&bytes).unwrap();
    // Same checkpoint without delivery: the local receiver's cumulative tick
    // is invisible to escrow until somebody supplies its voucher.
    let mut missed = book.clone();
    missed.advance_era(37).unwrap();
    let lost = missed.finalize_expiry_reclaim(&id).unwrap();
    assert_eq!((lost.payout, lost.slack_reclaimed), (0, 40));
    assert!(missed.settle_payee_voucher(&voucher).is_err());
    assert!(book.finalize_expiry_reclaim(&id).is_err());
    assert_eq!(book.locked_budget().unwrap(), 100);
    let mut sibling = AllowancePayeeVerifier::from_registered_allowance(
        &first,
        &first.allowance.scope.payee_id,
        &book,
        TickVerifyLimits::default(),
    )
    .unwrap();
    assert!(sibling.verify_tick(&tick, &right, 36).is_err());
    assert_eq!(
        sibling
            .verify_tick(&a.next_tick().unwrap(), &right, 36)
            .unwrap(),
        1
    );
    drop(b);
    drop(receiver);
    let mut book = replay_delivery(book, &voucher, parked);
    println!(
        "Re-grant refused the stale callback. Two watcher processes recorded one cumulative claim."
    );
    book.advance_era(37).unwrap();
    let settlement = book.finalize_expiry_reclaim(&id).unwrap();
    assert_eq!((settlement.payout, settlement.slack_reclaimed), (30, 10));
    assert_eq!(book.locked_budget().unwrap(), 60);
    assert!(book.finalize_expiry_reclaim(&id).is_err());
    assert_eq!(
        book.settle_payee_voucher(&sibling.current_voucher())
            .unwrap(),
        1
    );
    // A previously signed interval cannot be allocated again even after reclaim.
    let extra_scope = AllowanceScope::new(payee, b"/model/", &[b"project"], 10, 1, 80).unwrap();
    let overlap = stale
        .grant_allowance(&mut issuer, [9; 32], extra_scope, 5, [21; 32], 37)
        .unwrap();
    assert_eq!(
        book.register_allowance(&overlap),
        Err(dsig_mldsa::TabError::BudgetPartitionOverlap)
    );
    stale.sync_capacity(&book).unwrap();
    assert_eq!(stale.available_budget(), 0);
    book.check_invariants().unwrap();
    println!(
        "QSAG and identity: {} B checkpoint, 30 paid once, 10 released, sibling still holds 60",
        bytes.len()
    );

    let scope = [71; 32];
    let mut payer =
        ShieldedPayWordPayer::new([66; 32], scope, 4, 10, 500, [63; 32], [64; 32]).unwrap();
    let mut verifier = ShieldedPayWordVerifier::new(*payer.terms(), scope, 4).unwrap();
    let shielded = payer.issue_tick(3).unwrap().to_wire_bytes();
    for other in [tick.to_wire_bytes(), public] {
        assert_eq!(other[..8], shielded[..8]);
        assert!(verifier.verify_wire_tick(&other).is_err());
    }
    assert_eq!(verifier.verify_wire_tick(&shielded).unwrap(), 3);
    assert!(verifier.verify_wire_tick(&shielded).is_err());
    println!("Pool5: same 108-byte framing, only native tick accepted");
}
