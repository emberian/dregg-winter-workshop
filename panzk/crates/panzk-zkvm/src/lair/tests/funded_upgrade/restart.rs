//! A single-writer local recovery test. The supervisor pins the latest
//! committed image separately. Only the host, Pool5 ledger and latch are
//! live in this fixture. No general serialization of vat state is implied.
use super::*;
use crate::wire::{MAX_WIRE_BYTES, WireError, WireReader, WireWriter};
use dsig_realcrypto::sha256::sha256;
use std::io::Write;

const HOST: u8 = 0xa1;
const MAGIC: &[u8; 8] = b"PAIDUP01";

#[path = "native_recovery.rs"]
mod native_recovery;

fn binding(home: &Home, bounty: &RatchetBounty) -> Digest50 {
    digest50(
        b"lair.paid-upgrade.binding.v1",
        &[
            home.bushel.host_id(),
            &home.bushel.floor_checker().commitment(),
            &words_bytes(&[home.lair_id, bounty.class_id, bounty.max_new_measure]),
            &bounty.port.bus_commit48,
            &bounty.authorized_turn.statement_digest(),
        ],
    )
}

fn encode(
    home: &Home,
    genesis: &UnifiedPool5CellLedger,
    bounty: &RatchetBounty,
    stage: u8,
    offer: Digest50,
) -> Vec<u8> {
    let host = home.bushel.snapshot_bytes().unwrap();
    let pool = home
        .pool5
        .as_ref()
        .unwrap()
        .checkpoint_bytes(genesis)
        .unwrap();
    let mut w = WireWriter::new();
    w.raw(MAGIC);
    w.u8(stage);
    w.raw(&binding(home, bounty));
    w.raw(&offer);
    w.blob(&host);
    w.blob(&pool);
    w.u64(home.latch.next_seq());
    w.raw(&home.latch.head());
    for entry in home.latch.history() {
        w.raw(&entry.payload_digest);
        w.raw(&entry.signature);
    }
    let bytes = w.finish();
    eprintln!(
        "checkpoint {stage} bytes={} host={} ledger={} signed_entries={}",
        bytes.len(),
        host.len(),
        pool.len(),
        home.latch.next_seq()
    );
    bytes
}

fn restore(
    mut home: Home,
    signer: &MlDsa44VatSigner,
    genesis: &UnifiedPool5CellLedger,
    bounty: &RatchetBounty,
    stage: u8,
    bytes: &[u8],
    expected: [u8; 32],
) -> Result<(Home, Digest50), WireError> {
    let mut d = WireReader::new(bytes)?;
    if sha256(bytes) != expected {
        return Err(WireError::Invalid("checkpoint pin"));
    }
    if d.take(MAGIC.len())? != MAGIC || d.u8()? != stage || d.arr::<50>()? != binding(&home, bounty)
    {
        return Err(WireError::Invalid("wrong role, stage or policy"));
    }
    let offer = d.arr()?;
    let host = d.blob(MAX_WIRE_BYTES)?;
    let ledger = d.blob(MAX_WIRE_BYTES)?;
    let seq = d.u64()?;
    let head = d.arr()?;
    // This scenario has exactly one outbound bounty, no other emissions.
    let paid = stage >= 2;
    if seq != u64::from(paid) {
        return Err(WireError::Invalid("wrong payout count"));
    }
    let mut history = Vec::new();
    if paid {
        history.push(BeltLatchEntry {
            lair_id: home.lair_id,
            seq: 0,
            prev_head: home.latch.head(),
            payload_digest: d.arr()?,
            next_head: head,
            signer_pk: signer.public_key(),
            signature: d.arr()?,
        });
    }
    d.end()?;
    home.latch = BeltLatch::from_signed_history(
        home.lair_id,
        home.latch.head(),
        (seq, head),
        &signer.public_key(),
        history,
    )
    .map_err(WireError::nested)?;
    home.bushel = BushelHost::from_snapshot_bytes(&home.bushel, host).map_err(WireError::nested)?;
    // The trusted outer pin has already authenticated these exact bytes.
    let ledger = UnifiedPool5CellLedger::restore_checkpoint(
        genesis,
        ledger,
        UnifiedPool5CellLedger::checkpoint_digest(ledger),
    )
    .map_err(WireError::Invalid)?;
    if ledger.journal().len() != usize::from(paid) + usize::from(stage >= 4)
        || home.bushel.class_seq(CLASS) != Some(1 + seq)
        || home.bushel.agent_pending_holes(CLASS, 2).map(|h| h.len())
            != Some(3usize.saturating_sub(stage as usize))
    {
        return Err(WireError::Invalid("inconsistent recovery stage"));
    }
    let class = home
        .bushel
        .class(CLASS)
        .ok_or(WireError::Invalid("missing class"))?;
    if class.current_measure != home.bushel.floor_checker().measure_of(&class.vk)
        || class.controller != ADMIN
        || class.ratchet_min_drop != Some(MIN_DROP)
        || class.floor_spec != ZkLeanFloor::upgrade_gate().unwrap().digest
        || class.layout != LAYOUT
    {
        return Err(WireError::Invalid("inconsistent class"));
    }
    if paid {
        let award = &ledger.journal()[0];
        if class.method_table != home.bushel.floor_checker().batch_table()
            || award.cell_id != bounty.port.cell_id
            || award.bus_commit48 != bounty.port.bus_commit48
            || award.spent_nullifiers != bounty.port.in_nullifiers
            || home.latch.history()[0].payload_digest != ratchet_bounty_digest(award)
        {
            return Err(WireError::Invalid("bounty does not match class and latch"));
        }
    }
    home.attach_pool5_ledger(ledger);
    Ok((home, offer))
}

#[test]
#[ignore = "one local phase per fresh process, driven by check-funded-upgrade"]
fn resume() {
    let dir = PathBuf::from(std::env::var_os("DWW_FUNDED_UPGRADE").unwrap());
    let stage = std::env::var("DWW_STAGE").unwrap().parse::<u8>().unwrap();
    run_phase(dir, stage);
}

fn run_phase(dir: PathBuf, stage: u8) {
    assert!((1..=5).contains(&stage));
    let (base, keys, signer) = bare(HOST, Requirement::Lean);
    // Deterministic local fixture, equivalent to an authenticated funded
    // genesis. No earlier journal entry or parked proof is regenerated.
    let (genesis, bounty) = funded(&signer);
    let proposed = base.bushel.floor_checker().batch_table();
    let request = || {
        candidate(
            &bare(HOST, Requirement::Lean).0,
            &keys,
            &proposed,
            bundle(&fs::read(dir.join("upgrade.cert")).unwrap(), None),
        )
    };
    let (mut home, offer) = if stage == 1 {
        let floor = FloorCert::from_bytes(&fs::read(dir.join("genesis.cert")).unwrap()).unwrap();
        let (mut home, _, _) = setup(HOST, Requirement::Lean, &floor);
        home.attach_pool5_ledger(genesis.clone());
        let old = home.bushel.class(CLASS).unwrap().clone();
        let _parked = upgrade_live::park(&mut home.bushel, &keys, &old, &proposed);
        let call = request();
        let refusal = home
            .ratchet_optimize_class(&call, Some(&bounty), &signer)
            .unwrap();
        assert_eq!(
            refusal.submitted.refusal(),
            Some(Refusal::Meta(MetaRefusal::PendingHandler))
        );
        assert!(refusal.bounty.is_none());
        (home, call.message())
    } else {
        let bytes = fs::read(dir.join("input")).unwrap();
        let pin: [u8; 32] = fs::read(dir.join("pin")).unwrap().try_into().unwrap();
        let previous = stage - 1;
        let reload = |policy, data: &[u8], expected| {
            restore(
                bare(HOST, policy).0,
                &signer,
                &genesis,
                &bounty,
                previous,
                data,
                expected,
            )
        };
        assert!(reload(Requirement::Both, &bytes, pin).is_err());
        let mut damaged = bytes.clone();
        *damaged.last_mut().unwrap() ^= 1;
        assert!(matches!(
            reload(Requirement::Lean, &damaged, pin),
            Err(WireError::Invalid("checkpoint pin"))
        ));
        if stage >= 3 {
            // Even a fresh outer digest does not authenticate a bad latch signature.
            assert!(reload(Requirement::Lean, &damaged, sha256(&damaged)).is_err());
            if dir.join("stale").exists() {
                let stale = fs::read(dir.join("stale")).unwrap();
                assert!(matches!(
                    reload(Requirement::Lean, &stale, pin),
                    Err(WireError::Invalid("checkpoint pin"))
                ));
            }
        }
        let (mut home, offer) =
            restore(base, &signer, &genesis, &bounty, previous, &bytes, pin).unwrap();
        assert!(bytes == encode(&home, &genesis, &bounty, previous, offer));
        if stage == 3 {
            // Both the pre-payment ledger and the signed post-payment
            // latch are genuine. Even a new outer pin cannot pair them.
            let paid = home.pool5.replace(genesis.clone()).unwrap();
            let mixed = encode(&home, &genesis, &bounty, previous, offer);
            home.attach_pool5_ledger(paid);
            assert!(matches!(
                reload(Requirement::Lean, &mixed, sha256(&mixed)),
                Err(WireError::Invalid("inconsistent recovery stage"))
            ));
        }
        (home, offer)
    };
    if stage == 2 {
        let live = upgrade_live::Parked::recover_blocked(&home.bushel, &keys, &proposed);
        live.expire_blocker(&mut home.bushel);
        let call = request();
        assert_eq!(offer, call.message());
        let paid = home
            .ratchet_optimize_class(&call, Some(&bounty), &signer)
            .unwrap();
        assert!(paid.submitted.accepted().is_some() && paid.bounty.is_some());
    }
    if stage >= 3 {
        assert!(!dir.join("upgrade.cert").exists() && !dir.join("genesis.cert").exists());
        let ledger = home.pool5.as_mut().unwrap();
        let before = ledger.checkpoint_bytes(&genesis).unwrap();
        assert!(
            ledger
                .settle_cell_port_turn(
                    &bounty.port,
                    &bounty.authorized_turn,
                    &bounty.in_witnesses,
                    &bounty.bus_salt
                )
                .is_err()
        );
        assert_eq!(before, ledger.checkpoint_bytes(&genesis).unwrap());
    }
    if stage == 3 {
        upgrade_live::Parked::recover(&home.bushel, &keys).deliver(&mut home.bushel);
    }
    if stage == 4 {
        let ledger = home.pool5.as_mut().unwrap();
        let reward = ledger.journal()[0].clone();
        spend(ledger, &bounty, &reward);
    }
    if stage == 5 {
        let ledger = home.pool5.as_ref().unwrap();
        assert_eq!(ledger.journal().len(), 2);
        assert_eq!(ledger.pool_supply(7), 25);
        assert_eq!(home.latch.next_seq(), 1);
        assert!(
            ledger
                .journal()
                .iter()
                .all(|r| r.spent_nullifiers.len() == 1
                    && ledger.is_nullifier_spent(&r.spent_nullifiers[0]))
        );
        assert_eq!(home.bushel.tab(CLASS, 3).unwrap().budget, 1000);
        assert!(home.bushel.agent_pending(CLASS, 2).is_none());
        eprintln!("Final recovery: 1 upgrade, 1 bounty, 1 onward spend, no pending calls");
        return;
    }
    let bytes = encode(&home, &genesis, &bounty, stage, offer);
    // Never ask the supervisor to publish a state the next process cannot load.
    let (restored, _) = restore(
        bare(HOST, Requirement::Lean).0,
        &signer,
        &genesis,
        &bounty,
        stage,
        &bytes,
        sha256(&bytes),
    )
    .unwrap();
    assert_eq!(restored.bushel.log_head(), home.bushel.log_head());
    assert_eq!(restored.latch.head(), home.latch.head());
    // The supervisor can retain one immutable evidence object while the
    // reservation and method table evolve. It must reconstruct the exact
    // canonical bytes before the next process checks the independent pin.
    if stage <= 2 {
        let pending = home.bushel.agent_pending_holes(CLASS, 2).unwrap();
        let mut replies = pending
            .keys()
            .filter_map(|id| home.bushel.agent_parked_reply(CLASS, 2, id));
        let evidence = replies.next().unwrap().to_wire_bytes().unwrap();
        assert!(replies.next().is_none());
        fs::write(dir.join("parked"), evidence).unwrap();
    }
    let mut out = fs::File::create_new(dir.join("output")).unwrap();
    out.write_all(&bytes).unwrap();
    out.sync_all().unwrap();
}

#[test]
fn verify_latch_prefix_and_tip() {
    let key = MlDsa44VatSigner::from_seed([41; 32]);
    let genesis = [13; 50];
    let mut latch = BeltLatch::new(HOST.into(), genesis);
    let first = latch.emit(&key, [1; 50]).unwrap();
    let second = latch.emit(&key, [2; 50]).unwrap();
    let tip = (2, second.next_head);
    let recover = |history| {
        BeltLatch::from_signed_history(HOST.into(), genesis, tip, &key.public_key(), history)
    };
    assert!(recover(vec![first.clone()]).is_err());
    assert!(recover(vec![second.clone(), first.clone()]).is_err());
    assert!(recover(vec![first.clone(), first.clone()]).is_err());
    let mut restored = recover(vec![first, second]).unwrap();
    let third = restored.emit(&key, [3; 50]).unwrap();
    assert_eq!(third.prev_head, tip.1);
    assert_eq!(third.seq, 2);
    assert!(third.verify(&key.public_key()));
}
