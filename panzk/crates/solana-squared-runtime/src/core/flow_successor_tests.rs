// SPDX-License-Identifier: AGPL-3.0-or-later
//! Reuse the five operators' actual TCP reshare in flow_prepare_weighted_successors.
//! The test supplies the two missing proof outputs explicitly. No RPC, no
//! network key switch and no claim of a paid or proved trade.

use super::*;
use crate::book::{PublicPart, assemble};
use crate::cli::{CheckedReshare, GeneratedCluster};
use crate::again::Script;
use crate::core::{Certified, Named, NodeCore, flow, wish};
use crate::l1::{BridgeHandoffWire, CertifiedWire};
use crate::wal::{ReplayState, Wal};
use ed25519_dalek::Signer as _;
use panzk_zkvm::solana_squared::flow_curve::FlowBatchAggregate;
use std::fs;
use crate::wire::MempoolAction;

/// Exercise the journey's preflight as a consumer of locally verified
/// history. The advertisement cannot advance this history. None means
/// there is a checked installation still waiting at this exact cut.
fn client_offer<'a>(
    history: &'a History, c: &Common, head: &DeskState,
    transition: Option<&Pending>, ad: &serde_json::Value,
) -> Result<Option<&'a PoolEnv>, String> {
    use flow::SuccessorStatus::*;
    if let Some(p) = transition {
        match p.status(c, head) {
            Waiting if history.current.pin == p.grant.parent && history.policy == p.grant.policy => return Ok(None),
            Active if history.current.pin == p.grant.successor && history.start == p.grant.boundary
                && history.policy == p.grant.policy => {}
            _ => return Err("no verified client transition at this cut".into()),
        }
    }
    let weights = c.weighed_then(head.seq).ok_or("no current voting weights")?;
    let pool = &history.current.pool;
    crate::journey::fresh_flow_offer(pool, head.seq)?;
    let deal = history.live(head.seq, &weights)?;
    let (key, ladder) = crate::journey::pinned_flow_terms(pool, ad)?;
    let pin = history.current.pin;
    let shown = &ad["flow"]["proofWindow"];
    if key != deal.key || ladder != history.policy.ladder || shown["required"] != true
        || shown["first"] != pin.first.to_string() || shown["endExclusive"] != pin.end.to_string()
    {
        return Err("server did not advertise the installed Flow window".into());
    }
    Ok(Some(pool))
}

// Fixture publication only. The running manifest continues to advertise
// genesis, which must be rejected after the transition.
fn advertised(m: &NetworkManifest, next: &Window) -> Result<serde_json::Value, String> {
    let mut ad = m.as_named()?;
    ad["flow"]["epochKey"] = serde_json::json!(hex::encode(Deal::of(&next.pool)?.key.to_bytes()));
    ad["flow"]["proofWindow"] = serde_json::json!({
        "required": true, "first": next.pin.first.to_string(), "endExclusive": next.pin.end.to_string(),
    });
    Ok(ad)
}

// Only the fixture can nominate pins. In particular flow.digest beside a
// downloaded flow.public can never be used as the pin in an installation.
pub(super) fn pin(p: &Public) -> Pin {
    let k = p.checks();
    Pin {
        generation: p.epoch(), first: k.first, end: k.first.checked_add(k.slots.into()).unwrap(),
        public: p.digest(), epoch_ref: k.epoch_ref(p.epoch(), p.key()),
    }
}

pub(super) fn staged(dir: &Path, grant: &Authorized) -> Result<Public, String> {
    use std::io::Read;
    use panzk_zkvm::solana_squared::flow_handover::ceremony::MAX_FRAME;
    let read = |name: &str, limit: usize| -> Result<Vec<u8>, String> {
        let mut bytes = vec![];
        fs::File::open(dir.join(name)).map_err(crate::book::why)?
            .take(limit as u64 + 1).read_to_end(&mut bytes).map_err(crate::book::why)?;
        if bytes.len() > limit { return Err("oversized staged Flow file".into()) }
        Ok(bytes)
    };
    let digest = grant.successor.public;
    let public = Public::from_bytes(digest, &read("flow.public", MAX_FRAME)?).map_err(crate::book::why)?;
    let owners: Vec<_> = grant.policy.owners.iter().zip(&grant.policy.stakes)
        .map(|(id, &stake)| serde_json::json!({"identity": hex::encode(id), "stake": stake})).collect();
    let roster: serde_json::Value = serde_json::from_slice(&read("flow.roster.json", 8192)?).map_err(crate::book::why)?;
    if roster != serde_json::Value::Array(owners) || read("flow.digest", 64)? != hex::encode(digest).as_bytes()
        || read("flow.epoch", MAX_FRAME)? != public.key().to_bytes()
        || read("flow.checks", MAX_FRAME)? != public.checks().to_bytes()
    {
        return Err("Flow files disagree with the authorized deal".into());
    }
    Ok(public)
}

// Three distinct synthetic orders for exercising the already locked share
// primitive and its journal. No admission, debit or payment is inferred.
fn aggregate(old: &Public, venue: Hash, salt: u8) -> (FlowBatchAggregate, Vec<Hash>) {
    use dreggference_wire::pool5::DrgPool5Note;
    use panzk_zkvm::solana_squared::{
        flow_curve::{FlowOrderSpec, FlowSide, encrypt_flow_limit_order, flow_escrow_app_tag, sum_flow_batch},
        flow_keeper::{FlowPayee, flow_terms},
    };
    let orders: Vec<_> = (salt..salt+3).map(|i| {
        let spec = FlowOrderSpec { side: FlowSide::Buy, lot_qty: 55, limit_tick: 60 };
        let payee = FlowPayee { money_owner: [1; 32], goods_owner: [2; 32], salt: [i; 24] };
        let note = DrgPool5Note {
            amount: 55, owner_root: [4; 32], asset_id: [5; 32], salt: [i; 24],
            app_tag: flow_escrow_app_tag(&venue, &flow_terms(&spec, &payee), 1),
        };
        encrypt_flow_limit_order(old.key(), venue, spec, 1, note, payee, &[i; 32]).unwrap().0
    }).collect();
    (sum_flow_batch(&orders), orders.iter().map(|o| o.escrow_note_cm).collect())
}

// Real header construction, stake table and weighted certificates for an
// empty prefix, with synthetic block names. No certificate authorizes Flow.
fn certify(c: &mut Common, made: &GeneratedCluster, policy: &Policy, headers: &[Header]) -> Result<(), String> {
    let mut l1 = wish::synth_l1(c, 0, 8);
    // The producer vault's header is distinct from the manifest handoff.
    l1.roster = BridgeHandoffWire::from_handoff(&policy.vault_header);
    let chain = c.chain.as_mut().unwrap();
    chain.observe(&l1)?;
    let by = chain.weights(0).unwrap();
    c.l1 = Some(l1);
    for header in headers {
        let slot = header.tip.slot;
        let f = c.finals.as_mut().unwrap();
        let named = Named::after(&f.last_certified(), slot, [slot as u8; 32], header.digest(&HostKeccak256)).unwrap();
        let mut signatures = vec![];
        for i in 0..3 {
            let key = load_ed25519_signing_key(made.keys_dir.join(format!("committee-{i}.ed25519.key")))?;
            signatures.push((key.verifying_key().to_bytes(), key.sign(&named.statement.to_bytes()).to_bytes()));
        }
        signatures.sort_by_key(|s| s.0);
        let cert = Certified { named, signatures };
        let single = Certified { signatures: cert.signatures[..1].to_vec(), ..cert.clone() };
        assert!(f.show(single, None, &|_| Some(by.clone())).is_err());
        f.show(cert, None, &|_| Some(by.clone()))?;
    }
    Ok(())
}

// Reassemble from the original data in a separate verifier. The local
// observer and its cache cannot establish the validity of their own inputs.
fn check_candidate(
    m: &NetworkManifest, history: &History, old: &Public, next: &Public, event: &CheckedReshare,
    start: &DeskState, headers: &[Header], scripts: &[Script],
) -> Result<CheckedGrantCandidate, String> {
    let dir = tempfile::tempdir().map_err(crate::book::why)?;
    let mut verifier = crate::book::Env::new(m, None, dir.path())?;
    verifier.pool = Some(history.current.pool.clone());
    CheckedGrantCandidate::check(m, history, old, next, event, &mut verifier, start, headers, scripts)
}

fn refusals(history: &History, g: &Authorized, checked: &CheckedGrantCandidate, headers: &[Header], next: &Public) {
    assert!(history.prepare(None, checked, headers, next).is_err());
    for change in [
        (|g: &mut Authorized| g.parent.epoch_ref[0] ^= 1) as fn(&mut Authorized),
        |g| g.parent.public[0] ^= 1,
        |g| g.successor.epoch_ref[0] ^= 1,
        |g| g.successor.public[0] ^= 1,
        |g| g.successor.first -= 1,
        |g| g.successor.first += 1,
        |g| g.successor.end += 1,
        |g| g.successor.generation += 1,
        |g| g.policy.step[0] ^= 1,
        |g| g.policy.roster.instance[0] ^= 1,
        |g| g.policy.owners.swap(0, 1),
        |g| g.policy.stakes[0] += 1,
        |g| g.policy.windows.each = 16_384,
        |g| g.start.trail[0] ^= 1,
        |g| g.boundary.trail[0] ^= 1,
        |g| g.boundary.next -= 1,
        |g| g.boundary.link[0] ^= 1,
    ] {
        let mut changed = g.clone();
        change(&mut changed);
        assert!(history.prepare(Some(&changed), checked, headers, next).is_err());
    }
    assert!(history.prepare(Some(g), checked, &headers[1..], next).is_err());
    let mut repeated = headers.to_vec();
    repeated[1] = repeated[0];
    assert!(history.prepare(Some(g), checked, &repeated, next).is_err());
    let mut other = headers.to_vec();
    other[0].zoda[0] ^= 1;
    other[1].trail = other[0].leaves(&HostKeccak256);
    assert!(history.prepare(Some(g), checked, &other, next).is_err());
}

fn settled_fixture(c: &Common, cut: Cut, headers: &[Header]) -> L1VaultSnapshot {
    let tip = c.finals.as_ref().unwrap().last_certified();
    L1VaultSnapshot {
        certified: Some(CertifiedWire {
            statement_hex: hex::encode(tip.to_bytes()), table_epoch: certified_with(&tip),
        }),
        deposits_total_count: cut.inbox,
        seq: cut.next, trail: cut.trail, state: cut.state.to_vec(), inbox: cut.inbox, inbox_chain: cut.link,
        settled: headers.iter().map(|h| h.digest(&HostKeccak256)).collect(),
        ..c.l1.clone().unwrap()
    }
}

impl NodeCore {
    pub(crate) fn check_flow_successor_fixture(
        m: &NetworkManifest, old: &Public, new: &Public, owner: u32, dir: &Path,
        made: &GeneratedCluster, old_dir: &Path, event: &CheckedReshare,
    ) -> Result<(), String> {
        let policy = Policy::of(m, &PoolEnv::of(m)?.unwrap())?;
        let cfg = RoleConfig::load(&made.light_client)?;
        let mut node = NodeCore::open(&cfg, m)?;
        let c = &mut node.common;
        use flow::SuccessorStatus::*;
        let archive = tempfile::tempdir().unwrap();
        let mut head = (*c.genesis).clone();
        let mut headers = vec![];
        let mut scripts = vec![];
        for slot in 1..=policy.windows.first {
            let public = PublicPart { slot, inbox: head.ledger.inbox, prices: [1, 1, 1_000], ..Default::default() };
            let batch = assemble(&mut c.env, &head, &public, &[], false)?;
            fs::write(archive.path().join(format!("header-{}", head.seq)), batch.header.to_bytes()).unwrap();
            fs::write(archive.path().join(format!("script-{}", head.seq)), batch.script.to_bytes()).unwrap();
            headers.push(batch.header);
            scripts.push(batch.script);
            head = batch.after;
        }
        certify(c, made, &policy, &headers)?;
        let cut = Cut::at(&head);
        let seq = cut.next;
        let before = seq - 1;
        assert_eq!((seq, m.shares().epoch_of(seq), m.vault_shares().each), (2, 0, 16_384));
        let g = Authorized {
            policy: policy.clone(), parent: pin(old), successor: pin(new), start: policy.genesis, boundary: cut, made: head.made,
        };
        let mut history = History::genesis(m, policy.clone(), g.parent, old)?;
        let weights = c.weighed_then(seq).unwrap();
        assert_eq!(policy.stakes, [30, 25, 20, 15, 10].map(|n| n * 1_000_000_000_000u64));
        assert_eq!(history.current.pool.flow_seating.as_ref().unwrap().seats, [3, 3, 2, 2, 1]);
        assert_eq!(history.current.pool.flow_seating.as_ref().unwrap().threshold, 8);
        assert!(m.two_gear.is_some());
        let role = RoleConfig::load(&made.committee[owner as usize])?;
        let name = format!("keys/committee-{owner}.flow.key");
        let prior = history.current.local(&policy, &role, &old_dir.join(&name))?;
        let (earlier, notes) = aggregate(old, policy.venue, 8);
        let wal_dir = made.keys_dir.with_file_name("share-journal");
        let (mut wal, records) = Wal::open(&wal_dir).map_err(crate::book::why)?;
        let mut said = ReplayState::from_records(&records);
        let (rows, proof) = prior.give_share(&c.flow_at(before, false)?, &mut wal, &mut said,
            before, [1; 32], &earlier, &notes)?;
        history.verify_receipt(before, owner, &earlier, &rows, proof.as_deref())?;
        assert!(proof.is_some() && c.flow_at(seq, false).is_err() && history.live(seq, &weights).is_err());
        let candidate = staged(dir, &g)?;
        let checked = check_candidate(m, &history, old, &candidate, event, &c.genesis, &headers, &scripts)?;
        assert!(checked.claim() == &g);
        {
            let temp = tempfile::tempdir().map_err(crate::book::why)?;
            let mut verifier = crate::book::Env::new(m, None, temp.path())?;
            verifier.pool = Some(history.current.pool.clone());
            authorization::exercise(m, &history, old, &candidate, event, &mut verifier, &c.genesis, &headers, &scripts)?;
        }
        refusals(&history, &g, &checked, &headers, &candidate);
        let mut wrong = g.clone();
        wrong.policy.owners.swap(0, 1);
        assert!(staged(dir, &wrong).is_err());
        let prepare = |h: &History| h.prepare(Some(&g), &checked, &headers, &candidate);
        let mut pending: flow::Pending = prepare(&history)?;
        assert_eq!(pending.status(c, &c.genesis), Staged);
        assert_eq!(pending.status(c, &head), Waiting);
        // A correct announcement alone never advances an expired client.
        let genesis_ad = m.as_named()?;
        let selected = client_offer(&history, c, &c.genesis, None, &genesis_ad)?.unwrap();
        assert_eq!(selected.flow_checks.as_ref(), Some(old.checks()));
        assert!(client_offer(&history, c, &head, None, &genesis_ad).is_err());
        let ad = advertised(m, &pending.window)?;
        fs::write(archive.path().join("advertisement"), serde_json::to_vec(&ad).unwrap()).unwrap();
        assert!(client_offer(&history, c, &head, None, &ad).is_err());
        assert!(client_offer(&history, c, &head, Some(&pending), &ad)?.is_none());
        history.verify_receipt(before, owner, &earlier, &rows, proof.as_deref())?;
        assert!(pending.waits_at(c, &head));
        assert!(queue::Held::new(&pending, c, &c.genesis).is_err());
        let mut held = queue::Held::new(&pending, c, &head)?;
        let request = queue::order(9);
        assert!(held.offer(&pending, c, &head, request.clone())?);
        assert!(!held.offer(&pending, c, &head, request.clone())?);
        assert!(held.release(&pending, c, &head).is_err());
        let mut late = head.clone();
        late.made[0] ^= 1;
        assert!(client_offer(&history, c, &late, Some(&pending), &ad).is_err());
        assert_eq!(pending.status(c, &late), Failed);
        late.made = head.made;
        late.seq += 1;
        assert_eq!(pending.status(c, &late), Failed);
        c.roster.swap(0, 1);
        assert!(!pending.waits_at(c, &head));
        assert!(held.offer(&pending, c, &head, queue::order(10)).is_err());
        c.roster.swap(0, 1);
        assert!(pending.window.local(&policy, &role, &old_dir.join(&name)).is_err());
        let other = (owner as usize + 1) % made.committee.len();
        let other_file = dir.parent().unwrap().join(format!("{other}/keys/committee-{other}.flow.key"));
        let other_role = RoleConfig::load(&made.committee[other])?;
        pending.window.local(&policy, &other_role, &other_file)?;
        assert!(pending.window.local(&policy, &role, &other_file).is_err());
        let spoof = RoleConfig { member_index: Some(other as u32), ..role.clone() };
        assert!(pending.window.local(&policy, &spoof, &other_file).is_err());
        let arriving = pending.window.local(&policy, &role, &dir.join(&name))?;
        // Simulate only the two missing proof outputs. None of the local
        // files, candidate or ledger position can grant this permission.
        let finality = Finalized(g.clone(), checked.commitment());
        // Even the right grant cannot stand in for the settled cut.
        assert!(history.install(&mut pending, Some(&finality), c, &head).is_err());
        let vault = settled_fixture(c, cut, &headers);
        // Preserve the settlement count and vary one authenticated input.
        for change in [
            (|v: &mut L1VaultSnapshot| v.trail[0] ^= 1) as fn(&mut L1VaultSnapshot),
            |v| v.state[0] ^= 1,
            |v| v.execution[0] ^= 1,
            |v| v.roster.bytes_hex.clear(),
            |v| v.tables[0].root[0] ^= 1,
            |v| v.tables[0].left -= 1,
            |v| v.voters[0].weights[0].1 -= 1,
            |v| v.voters[0].key[0] ^= 1,
            |v| {
                let weight = v.voters[0].weights[0];
                v.voters[0].weights.push(weight);
            },
            |v| v.inbox_chain[0] ^= 1,
            |v| v.frozen = true,
            |v| v.certified = None,
            |v| v.certified.as_mut().unwrap().table_epoch += 1,
            |v| v.certified.as_mut().unwrap().statement_hex.clear(),
        ] {
            let mut changed = vault.clone();
            change(&mut changed);
            c.l1 = Some(changed);
            assert!(history.install(&mut pending, Some(&finality), c, &head).is_err());
            assert!(c.flow_at(seq, false).is_err());
        }
        c.l1 = Some(vault.clone());
        assert!(history.install(&mut pending, None, c, &head).is_err());
        assert!(history.install(&mut pending, Some(&Finalized(wrong, checked.commitment())), c, &head).is_err());
        let mut other_commitment = checked.commitment();
        other_commitment[0] ^= 1;
        assert!(history.install(&mut pending, Some(&Finalized(g.clone(), other_commitment)), c, &head).is_err());
        assert!(held.release(&pending, c, &head).is_err());
        // Isolate the intermediate certificate comparison. The last
        // certificate and all boundary state still agree.
        pending.digests[0][0] ^= 1;
        assert!(pending.waits_at(c, &head));
        assert!(history.install(&mut pending, Some(&finality), c, &head).is_err());
        pending.digests[0][0] ^= 1;
        assert!(c.flow_at(seq, false).is_err());
        prior.check(&c.flow_at(before, true)?)?;
        history.install(&mut pending, Some(&finality), c, &head)?;
        assert_eq!(pending.status(c, &head), Active);
        let selected = client_offer(&history, c, &head, Some(&pending), &ad)?.unwrap();
        assert_eq!(selected.flow_key.as_ref(), Some(candidate.key()));
        assert_eq!(selected.flow_checks.as_ref(), Some(candidate.checks()));
        assert!(client_offer(&history, c, &head, Some(&pending), &m.as_named()?).is_err());
        let mut changed = ad.clone();
        changed["flow"]["proofWindow"]["endExclusive"] = serde_json::json!("512");
        assert!(client_offer(&history, c, &head, Some(&pending), &changed).is_err());
        changed = ad.clone();
        changed["flow"]["size"] = serde_json::json!((policy.ladder.size ^ 1).to_string());
        assert!(client_offer(&history, c, &head, Some(&pending), &changed).is_err());
        crate::journey::fresh_flow_offer(selected, g.successor.end - 1)?;
        assert!(crate::journey::fresh_flow_offer(selected, g.successor.end).is_err());
        assert!(!pending.waits_at(c, &head));
        // A later installation with the same endpoints cannot drain the
        // original queue if it commits to a different ceremony or history.
        pending.commitment = other_commitment;
        assert!(held.release(&pending, c, &head).is_err());
        pending.commitment = checked.commitment();
        assert_eq!(held.release(&pending, c, &head)?, vec![request]);
        assert!(held.release(&pending, c, &head)?.is_empty());
        assert!(prepare(&history).is_err());
        assert!(history.live(before, &weights).is_err() && history.live(g.successor.end, &weights).is_err());
        history.live(seq, &weights)?;
        let scaled = Weights {
            total: weights.total / 2, of: weights.of.iter().map(|w| w / 2).collect(),
            before: vec![(weights.total, weights.of.clone())],
        };
        assert!(compatible(history.live(seq, &weights)?.seating, &scaled, false));
        assert!(history.live(seq, &scaled).is_err());
        assert!(crate::inputs::opens_sums_at(&c.env, seq));
        assert!(!crate::inputs::opens_sums_at(&c.env, g.successor.end));
        let current = c.flow_at(seq, false)?;
        arriving.check(&current)?;
        assert!(prior.check(&current).is_err());
        assert!(arriving.give_share(&current, &mut wal, &mut said, seq, [2; 32], &earlier, &notes).is_err());
        let (sum, fresh) = aggregate(old, policy.venue, 16);
        let answer = arriving.give_share(&current, &mut wal, &mut said, seq, [3; 32], &sum, &fresh)?;
        current.verify(owner, seq, &sum, &answer.0, answer.1.as_deref())?;
        assert!(current.verify(owner, before, &earlier, &rows, proof.as_deref()).is_err());
        fs::write(archive.path().join("snapshot"), serde_json::to_vec(&vault).unwrap()).unwrap();
        fs::write(archive.path().join("earlier"), earlier.to_bytes()).unwrap();
        fs::write(archive.path().join("proof"), proof.as_ref().unwrap()).unwrap();
        drop((history, node, wal, prior, arriving, said, candidate, pending, proof, earlier, vault));
        let (old_rows, repeated) = reopen(archive.path(), made, old_dir, dir, owner, &g, &finality, event)?;
        assert_eq!(old_rows, rows);
        assert_eq!(repeated, answer);
        let requests = vec![queue::order(1), queue::order(2)];
        let (pool, back) = Self::with_flow_successor_fixture(m, made, &head, &headers, old, new, dir, requests.clone(), &scripts, event)?;
        assert_eq!(requests, back);
        assert_eq!(pool.flow_checks.as_ref(), Some(new.checks()));
        Ok(())
    }
}

// Only the independent authorization and finality witnesses are resupplied.
// Never deserialize either from a local file. Fixture files supply inputs to
// recheck, including the script of each empty batch and the old receipt proof.
fn reopen(
    archive: &Path, made: &GeneratedCluster, old_dir: &Path, dir: &Path, owner: u32,
    g: &Authorized, finality: &Finalized, event: &CheckedReshare,
) -> Result<(Vec<u8>, (Vec<u8>, Option<Vec<u8>>)), String> {
    let load = |name: &str| fs::read(archive.join(name)).map_err(crate::book::why);
    let cfg = RoleConfig::load(&made.light_client)?;
    let m = NetworkManifest::load(old_dir.join("network.toml"))?;
    let mut node = NodeCore::open(&cfg, &m)?;
    let c = &mut node.common;
    let policy = &g.policy;
    let seq = g.boundary.next;
    let before = seq - 1;
    assert!(c.flow_at(seq, false).is_err());
    let old = Public::from_bytes(g.parent.public, &fs::read(old_dir.join("flow.public")).unwrap())
        .map_err(crate::book::why)?;
    let mut recovered = History::genesis(&m, policy.clone(), g.parent, &old)?;
    let mut head = (*c.genesis).clone();
    let mut headers = vec![];
    let mut scripts = vec![];
    for n in 0..seq {
        let bytes = load(&format!("header-{n}"))?;
        let h = Header::from_bytes(bytes.as_slice().try_into().map_err(|_| "header length")?);
        let script = Script::from_bytes(&load(&format!("script-{n}"))?).ok_or("missing script")?;
        head = crate::book::again(&mut c.env, &head, &script, &h)?;
        headers.push(h);
        scripts.push(script);
    }
    let next = staged(dir, g)?;
    let checked = check_candidate(&m, &recovered, &old, &next, event, &c.genesis, &headers, &scripts)?;
    let mut pending = recovered.prepare(Some(g), &checked, &headers, &next)?;
    assert!(recovered.install(&mut pending, Some(finality), c, &head).is_err());
    c.l1 = Some(serde_json::from_slice(&load("snapshot")?).map_err(crate::book::why)?);
    assert!(recovered.install(&mut pending, None, c, &head).is_err());
    recovered.install(&mut pending, Some(finality), c, &head)?;
    drop(pending);
    let ad = serde_json::from_slice(&load("advertisement")?).map_err(crate::book::why)?;
    assert!(client_offer(&recovered, c, &head, None, &m.as_named()?).is_err());
    let selected = client_offer(&recovered, c, &head, None, &ad)?.unwrap();
    assert_eq!(selected.flow_checks.as_ref().unwrap().first, seq);
    assert!(crate::journey::fresh_flow_offer(selected, g.successor.end).is_err());
    let role = RoleConfig::load(&made.committee[owner as usize])?;
    let holding = recovered.current.local(policy, &role, &dir.join(format!("keys/committee-{owner}.flow.key")))?;
    let (mut wal, records) = Wal::open(made.keys_dir.with_file_name("share-journal")).map_err(crate::book::why)?;
    let mut said = ReplayState::from_records(&records);
    let (digest, rows) = said.flow_share_releases[&(before, policy.venue)].clone();
    assert_eq!(digest, [1; 32]);
    let earlier = FlowBatchAggregate::from_bytes(&load("earlier")?).map_err(crate::book::why)?;
    let proof = load("proof")?;
    let (sum, fresh) = aggregate(&old, policy.venue, 16);
    recovered.verify_receipt(before, owner, &earlier, &rows, Some(&proof))?;
    assert!(recovered.verify_receipt(before, owner, &earlier, &rows, None).is_err());
    assert!(recovered.verify_receipt(before, owner, &sum, &rows, Some(&proof)).is_err());
    assert!(recovered.verify_receipt(seq, owner, &earlier, &rows, Some(&proof)).is_err());
    let weights = c.weighed_then(seq).unwrap();
    holding.check(&recovered.live(seq, &weights)?)?;
    assert!(recovered.live(g.successor.end, &weights).is_err());
    let live = c.flow_at(seq, false)?;
    let repeated = holding.give_share(&live, &mut wal, &mut said, seq, [3; 32], &sum, &fresh)?;
    recovered.verify_receipt(seq, owner, &sum, &repeated.0, repeated.1.as_deref())?;
    // Exactly the same valid proofs must fail under another venue policy.
    recovered.policy.venue[0] ^= 1;
    assert!(recovered.verify_receipt(before, owner, &earlier, &rows, Some(&proof)).is_err());
    assert!(recovered.verify_receipt(seq, owner, &sum, &repeated.0, repeated.1.as_deref()).is_err());
    assert!(holding.give_share(&live, &mut wal, &mut said, seq, [4; 32], &sum, &fresh).is_err());
    assert_eq!(said.flow_share_releases.len(), 2);
    Ok((rows, repeated))
}

#[test]
fn producer_cut_requires_every_logical_header_and_a_successor_number() {
    use dsig_solana_wire::bridge_vault::HEADER_BYTES;
    let roster = Handoff {
        instance: [1; 32], epoch: 0, members_root: [2; 32], committee_size: 5,
        fault_bound: 1, quorum: 4, prev_entry: [0; 32], prev_closing_batch: [0; 32],
    };
    let start = Cut { next: 62, state: [3; 50], trail: [4; 32], inbox: 6, link: [5; 32] };
    let first = Header {
        instance: roster.instance, epoch: 0, seq: start.next, prev_state: start.state,
        post_state: start.state, trail: start.trail, inbox: start.inbox, inbox_chain: start.link,
        ..Header::from_bytes(&[0; HEADER_BYTES])
    };
    let last = Header { seq: 63, trail: first.leaves(&HostKeccak256), ..first };
    let cuts = start.through(&roster, &[first, last]).unwrap();
    assert_eq!(cuts[2].next, 64);
    assert_eq!(cuts[2].trail, last.leaves(&HostKeccak256));
    for bad in [
        Header { seq: 62, ..last },
        Header { seq: 64, ..last },
        Header { epoch: 1, ..last },
        Header { instance: [2; 32], ..last },
        Header { inbox: 5, ..last },
        Header { inbox_chain: [8; 32], ..last },
        Header { trail: first.trail, ..last },
        Header { prev_state: [7; 50], ..last },
    ] {
        assert!(start.through(&roster, &[first, bad]).is_err());
    }
    let end = Cut { next: u64::MAX, ..start };
    let over = Header { seq: u64::MAX, ..first };
    assert!(end.through(&roster, &[over]).is_err());
}

impl NodeCore {
    /// Entry point for the paid-order test. Its caller owns the assembled
    /// prefix and must recheck all the returned orders under the installed
    /// pool. Held stays in memory across the fixture's verifier restart.
    pub(crate) fn with_flow_successor_fixture(
        m: &NetworkManifest, made: &GeneratedCluster, head: &DeskState, headers: &[Header],
        parent: &Public, next: &Public, dir: &Path, orders: Vec<MempoolAction>,
        scripts: &[Script], event: &CheckedReshare,
    ) -> Result<(PoolEnv, Vec<MempoolAction>), String> {
        let tmp = tempfile::tempdir().map_err(crate::book::why)?;
        let cfg = RoleConfig { wal_dir: tmp.path().join("observer"), ..RoleConfig::load(&made.light_client)? };
        let policy = Policy::of(m, &PoolEnv::of(m)?.ok_or("no pool")?)?;
        let g = Authorized {
            start: policy.genesis, policy, parent: pin(parent), successor: pin(next), boundary: Cut::at(head), made: head.made,
        };
        let mut confirmed = None;
        let mut held = None;
        let mut settled = None;
        for restart in [false, true] {
            let mut node = NodeCore::open(&cfg, m)?;
            let c = &mut node.common;
            if restart {
                c.l1 = settled.take();
            } else {
                certify(c, made, &g.policy, headers)?;
            }
            let mut history = History::genesis(m, g.policy.clone(), g.parent, parent)?;
            let staged = staged(dir, &g)?;
            let checked = check_candidate(m, &history, parent, &staged, event, &c.genesis, headers, scripts)?;
            let mut pending = history.prepare(Some(&g), &checked, headers, &staged)?;
            if !restart {
                let mut q = queue::Held::new(&pending, c, head)?;
                for a in &orders {
                    assert!(q.offer(&pending, c, head, a.clone())?);
                    assert!(!q.offer(&pending, c, head, a.clone())?);
                }
                assert!(q.release(&pending, c, head).is_err());
                held = Some(q);
                c.l1 = Some(settled_fixture(c, g.boundary, headers));
                // Supply simulated acceptance once. A restarted observer
                // has to reconstruct the same candidate to use it again.
                confirmed = Some(Finalized(g.clone(), checked.commitment()));
            }
            // A verifier restart does not reconstruct a volatile order
            // queue. Only the still-running caller has the original offers.
            let mut empty = queue::Held::new(&pending, c, head)?;
            assert!(history.install(&mut pending, None, c, head).is_err());
            history.install(&mut pending, confirmed.as_ref(), c, head)?;
            assert!(empty.release(&pending, c, head)?.is_empty());
            if restart {
                let mut q = held.unwrap();
                let released = q.release(&pending, c, head)?;
                assert!(q.release(&pending, c, head)?.is_empty());
                return Ok((history.current.pool, released));
            }
            settled = c.l1.take();
        }
        unreachable!()
    }
}
