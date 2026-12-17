//! Retained D12 claims on the ordered ledger, after proof verification.
//!
//! Real depth-12 PayWord and spend witnesses build the statements; the
//! ledger effect is `apply_verified_payword`, the tail `settle_payword`
//! runs once a proof has been checked. Keys are fixed test keys and the
//! delivery envelopes are synthetic framing, so no proof is verified and
//! nothing is decrypted here.
//!
//! * `retained_claim_*` (one to four ticks): the operator's ML-DSA
//!   signature binds the exact retained effect under the locked
//!   predecessor, the host refuses other successors and unsigned commits,
//!   recovers the terminal after a reopen, refuses changed terms, and
//!   consumes the reservation only through the signed reserved exit.
//! * `two_retained_claims_fill_the_last_leaves`: two signers at 8,183
//!   leaves; a stale candidate is refused, reservations survive reopen, an
//!   unrelated append is blocked, and the reverse-order exits reach exactly
//!   8,192 leaves.
//! * `replacement_capital_*`: a supplier paid from two retained claims
//!   funds a primary and a replacement lease from its change, either after
//!   waiting for the primary's refund, immediately, or with the buyer's
//!   timeout winning the primary's race. Every snapshot conserves 250 units
//!   and every signed claim is recoverable from the ordered host.
use super::super::{ChainDomain, ChainShieldedPool};
use super::{reserved_exit_digest, retain_effect, LocalMarket, RetainTerms};
use super::{RESERVED_EXIT_CONTEXT, RETAIN_CONTEXT as CTX};
use dreggference_node::receipt_pq::ReceiptPqKey;
use dreggference_wire::{
    mldsa44::mldsa44_verify,
    pool5::*,
    pool5_discovery::{frame_v3, TREE_POOL5_L1},
    pool5_joinsplit::pool5_joinsplit_memo_hash,
    pool5_payword::*,
};
use panzk_passkey::prf_custody::NoteDiscoveryEnvelope;
use std::{
    collections::BTreeMap,
    fs,
    os::unix::fs::DirBuilderExt,
    path::{Path, PathBuf},
};

type Word = [u8; 32];
const ZERO: Word = [0; 32];
const ASSET: Word = [9; 32];
const DOMAIN: ChainDomain = ChainDomain::Solana {
    cluster_genesis: [2; 32],
    program_id: [1; 32],
    pool_id: [3; 32],
};

struct TestDir(PathBuf);
impl TestDir {
    fn new(label: &str) -> Self {
        let root = std::env::temp_dir().join(format!(
            "retained-{label}-{}",
            solana_address::Address::new_from_array(super::super::draw_os_bytes().unwrap())
        ));
        fs::DirBuilder::new().mode(0o700).create(&root).unwrap();
        Self(root)
    }
}
impl Drop for TestDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Private terms already agreed by the operator and the host. The signed
/// choice and this context survive separately from the host's checkpoint.
#[derive(Clone, Copy)]
struct Terms {
    base: Word,
    funding: Word,
    index: u32,
    reservation: Word,
    channel: Word,
    reserved: u64,
    due: u64,
    ticks: u32,
}

impl From<Terms> for RetainTerms {
    fn from(t: Terms) -> Self {
        Self {
            base: t.base,
            funding: t.funding,
            index: t.index,
            reservation: t.reservation,
            channel: t.channel,
            asset: ASSET,
            reserved: t.reserved,
            due: t.due,
            ticks: t.ticks,
        }
    }
}

fn key(seed: Word) -> ReceiptPqKey {
    ReceiptPqKey::from_xi(&seed)
}

fn sign(key: &ReceiptPqKey, msg: &[u8], ctx: &[u8]) -> Vec<u8> {
    key.sign_message(msg, ctx).unwrap().to_vec()
}

fn owner(b: u8) -> Word {
    pool5_owner_root(&pool5_pk_prf(&[b; 32]), &ZERO)
}

fn memo(frames: &[Vec<u8>]) -> Word {
    pool5_joinsplit_memo_hash(&frames.iter().map(Vec::as_slice).collect::<Vec<_>>())
}

fn binding(scope: Word, frames: &[Vec<u8>]) -> Word {
    pool5_payword_binding(
        &[1; 32],
        &[3; 32],
        &scope,
        500,
        PAYWORD_SETTLE_MODE_TICKS,
        &[79; 32],
        &[80; 32],
        &memo(frames),
    )
}

fn retain_since(
    before: &ChainShieldedPool,
    after: &ChainShieldedPool,
    t: Terms,
) -> Result<Word, String> {
    after.retained_effect_since(before, t.into())
}

fn claim(
    pool: &mut ChainShieldedPool,
    stmt: &Pool5PayWordSettlePublic,
    envelopes: Vec<Vec<u8>>,
) -> Result<(u32, usize), String> {
    pool.apply_verified_payword(stmt, envelopes).map_err(|e| format!("{e:?}"))
}

/// Synthetic ciphertext bytes for framing only. No opening is inferred from them.
fn frames(refund: bool) -> Vec<Vec<u8>> {
    let n = 1 + usize::from(refund);
    (0..n)
        .map(|i| {
            let env = NoteDiscoveryEnvelope {
                hint_tag: [7; 2],
                kem_ciphertext: [42; 1568],
                mac_tag: [5; 32],
                ciphertext: vec![i as u8 + 7; 512],
            }
            .encode()
            .ok()
            .unwrap();
            if refund {
                frame_v3(&env, TREE_POOL5_L1, i as u8).unwrap()
            } else {
                env
            }
        })
        .collect()
}

fn exit_statement(
    pool: &ChainShieldedPool,
    index: u32,
    receipt: DrgPool5Note,
    sk: Word,
) -> Pool5SpendPublic {
    let mk = |i: u8| DrgPool5Note::standard(ASSET, 0, receipt.owner_root, [i; 24]);
    let path = pool.tree().opening(index).unwrap().0;
    let witness = Pool5SpendWitness {
        depth: 12,
        pool_root: pool.current_root(),
        pool_scope: pool.pool_scope(),
        tx_asset_id: ASSET,
        in_notes: [
            Pool5InputWitness {
                note: receipt,
                is_dummy: false,
                leaf_idx: index.into(),
                sk_spend: sk,
                guardian_policy_root: ZERO,
                path: path.clone(),
            },
            Pool5InputWitness {
                note: mk(176),
                is_dummy: true,
                leaf_idx: index.into(),
                sk_spend: sk,
                guardian_policy_root: ZERO,
                path,
            },
        ],
        out_notes: [mk(177), mk(178), mk(179)],
        pub_out: receipt.amount,
        reveal_pub_asset_when_zero: false,
        binding: pool5_spend_binding(&[1; 32], &[3; 32], &[81; 32], &[82; 32], 0, &ZERO),
    };
    witness.build_statement_and_trace().unwrap().0
}

fn retained_claim(k: u32) -> Result<(), String> {
    let tmp = TestDir::new("claim");
    let dir = tmp.0.join("market");
    let key = key([77; 32]);
    let pk = key.pk().to_vec();
    let mut pool = ChainShieldedPool::new(DOMAIN, POOL5_QUAD_DEPTH).unwrap();
    let mut host = LocalMarket::open(&dir)?;
    let mut payer =
        ShieldedPayWordPayer::new([32; 32], pool.pool_scope(), 4, 2, 500, owner(17), owner(18))
            .unwrap();
    let terms = *payer.terms();
    let mut worker = ShieldedPayWordVerifier::new(terms, pool.pool_scope(), 16).unwrap();
    for tick in 1..=k {
        let bytes = payer.issue_tick(tick).unwrap().to_wire_bytes();
        assert_eq!(worker.verify_wire_tick(&bytes).unwrap(), 1);
    }
    let voucher = worker.current_voucher();
    let reserved = terms.registered_amount().unwrap();
    let due = u64::from(voucher.tick) * terms.unit_price;
    let (salt, secret) = ([10; 24], [11; 32]);
    let funding = terms.channel_note(ASSET, reserved, &secret, salt);
    let (index, _) = pool.deposit_note(funding).unwrap();
    // The claim placement is independent of the funding index and memo
    // position. Keep a second asset throughout the comparison.
    pool.deposit_note(DrgPool5Note::standard([12; 32], 9, owner(19), [14; 24]))
        .unwrap();
    let base = host.commit(pool.clone())?;
    let envelopes = frames(due < reserved);
    let mut wit = Pool5PayWordSettleWitness {
        depth: 12,
        max_steps: POOL5_PAYWORD_DEFAULT_MAX_STEPS,
        pool_root: pool.current_root(),
        pool_scope: pool.pool_scope(),
        asset_id: ASSET,
        deposit_amt: reserved,
        salt_in: salt,
        leaf_idx: index.into(),
        chan_secret: secret,
        terms,
        path: pool.tree().opening(index).unwrap().0,
        k: voucher.tick.into(),
        tick_preimage: voucher.preimage,
        payee_salt: [13; 24],
        auth_sk: [17; 32],
        auth_guardian_policy_root: ZERO,
        binding: binding(pool.pool_scope(), &envelopes),
    };
    let (s, _) = wit.build_statement_and_trace().unwrap();
    s.check_onchain_invariants(450).unwrap();
    assert_eq!(s.settle_mode, PAYWORD_SETTLE_MODE_TICKS);
    assert_eq!(
        s.payee_proceeds_cm,
        terms.payee_proceeds_note(ASSET, due, [13; 24]).commitment()
    );
    let mut outputs = vec![s.payee_proceeds_cm];
    if due < reserved {
        assert_eq!(
            s.payer_refund_cm,
            terms.payer_refund_note(ASSET, reserved - due, salt).commitment()
        );
        outputs.push(s.payer_refund_cm);
    } else {
        assert_eq!(s.payer_refund_cm, ZERO);
    }
    // The buyer's post-expiry alternative burns the same channel.
    let refund_frames = frames(false);
    let refund_witness = Pool5PayWordSettleWitness {
        auth_sk: [18; 32],
        k: 0,
        tick_preimage: terms.pay_root,
        binding: pool5_payword_binding(
            &[1; 32],
            &[3; 32],
            &pool.pool_scope(),
            500,
            PAYWORD_SETTLE_MODE_REFUND,
            &[79; 32],
            &[80; 32],
            &memo(&refund_frames),
        ),
        ..wit.clone()
    };
    let (timeout, _) = refund_witness.build_statement_and_trace().unwrap();
    assert_eq!(timeout.nf, s.nf);
    assert!(timeout.check_onchain_invariants(499).is_err());
    timeout.check_onchain_invariants(500).unwrap();
    s.check_onchain_invariants(500).unwrap();
    let other_witness = Pool5PayWordSettleWitness {
        payee_salt: [99; 24],
        ..wit.clone()
    };
    let (alternative, _) = other_witness.build_statement_and_trace().unwrap();
    assert_eq!(alternative.nf, s.nf);
    assert_ne!(alternative.payee_proceeds_cm, s.payee_proceeds_cm);
    wit.tick_preimage[0] ^= 1;
    assert!(wit.build_statement_and_trace().is_err());
    let t = Terms {
        base,
        funding: funding.commitment(),
        index,
        reservation: [55; 32],
        channel: s.nf,
        reserved,
        due,
        ticks: k,
    };
    let mut tree = pool.tree().clone();
    let first = tree.len();
    for &cm in &outputs {
        tree.insert(cm).unwrap();
    }
    let id = retain_effect(t.into(), pool.pool_scope(), first, tree.root(), &outputs, &envelopes)?;
    let sig = sign(&key, &id, CTX);
    assert!(mldsa44_verify(&pk, &id, CTX, &sig));
    assert!(!mldsa44_verify(&pk, &id, b"market/compact-intent/v1", &sig));

    // Same voucher and total, distinct successor. Its effect does not
    // authenticate with the worker's original retained signature.
    let mut other = pool.clone();
    claim(&mut other, &alternative, envelopes.clone())?;
    assert!(!mldsa44_verify(&pk, &retain_since(&pool, &other, t)?, CTX, &sig));
    let mut candidate = pool.clone();
    assert_eq!(claim(&mut candidate, &s, envelopes.clone())?, (2, outputs.len()));
    assert_eq!(retain_since(&pool, &candidate, t)?, id);
    assert!(candidate.payout_effect_since(&pool, base, s.nf, ASSET, due).is_err());
    assert!(claim(&mut candidate, &s, envelopes.clone()).is_err());
    assert!(claim(&mut candidate, &timeout, refund_frames.clone()).is_err());
    let mut refunded = pool.clone();
    claim(&mut refunded, &timeout, refund_frames)?;
    assert!(claim(&mut refunded, &s, envelopes.clone()).is_err());
    assert!(retain_since(&pool, &refunded, t).is_err());
    for alter in 0..5 {
        let mut bad = candidate.clone();
        match alter {
            0 => {
                bad.spent_nullifiers.insert([21; 32]);
            }
            1 => {
                bad.vault_balances.insert(ASSET, reserved - 1);
            }
            2 => {
                bad.vault_balances.insert([12; 32], 0);
            }
            3 => {
                bad.published_memos.clear();
            }
            _ => {
                bad.payword_refunds
                    .insert(s.nf, if due < reserved { None } else { Some((2, 0)) });
            }
        }
        assert!(retain_since(&pool, &bad, t).is_err());
    }
    let mut bad = candidate.clone();
    bad.published_memos[0][70] ^= 1;
    assert!(!mldsa44_verify(&pk, &retain_since(&pool, &bad, t)?, CTX, &sig));
    if due < reserved {
        bad.published_memos.swap(0, 1);
        assert!(retain_since(&pool, &bad, t).is_err());
    }
    // An immediate withdrawal is a different, three-marker transition.
    // Synthetic verified outputs stand in for the separate withdrawal proof.
    let mut paid = candidate.clone();
    paid.apply_spend_transition(&Pool5SpendPublic {
        pool_root: paid.current_root(),
        pool_scope: paid.pool_scope(),
        nf0: [51; 32],
        nf1: [52; 32],
        cm_out: [[61; 32], [62; 32], [63; 32]],
        pub_asset: ASSET,
        pub_out: due,
        binding: [8; 32],
    })
    .map_err(|e| format!("{e:?}"))?;
    let cash = paid.payout_effect_since(&pool, base, s.nf, ASSET, due)?;
    assert_ne!(cash, id);
    assert!(retain_since(&pool, &paid, t).is_err());
    // Before publishing, the host compares the candidate to the signed
    // operator intent under the identical locked predecessor.
    assert_eq!(host.pin(), Some(t.base));
    let signed = retain_since(host.pool().unwrap(), &candidate, t)?;
    assert!(mldsa44_verify(&pk, &signed, CTX, &sig));
    assert!(candidate.retained_claim_since(&pool, t.channel, due < reserved).is_err());
    assert!(host.commit_retained(other, t.into(), &pk, &sig).is_err());
    assert!(host.commit_retained(candidate.clone(), t.into(), &pk, &[]).is_err());
    assert_eq!(host.pin(), Some(base));
    let terminal = host.commit_retained(candidate.clone(), t.into(), &pk, &sig)?;
    assert_ne!(terminal, candidate.export_ledger()?.1);
    let accepted = host.snapshot(terminal)?;
    assert!(accepted.has_retained(s.nf));
    if k == 1 {
        check_ticket_codec(&accepted, s.nf)?;
    }
    assert_eq!(accepted.retained_claim_since(&pool, s.nf, due < reserved)?, (2, 0));
    assert!(accepted.retained_claim_since(&pool, s.nf, due == reserved).is_err());
    assert_eq!(accepted.retained_effect_since(&pool, t.into())?, id);
    assert_eq!(
        accepted.export_ledger()?.0.len(),
        candidate.export_ledger()?.0.len() + 68
    );
    assert_eq!(&accepted.export_ledger()?.0[..8], b"DRGPLD02");
    let mut missing = accepted.clone();
    missing.retained_exits.clear();
    missing
        .deposit_note(DrgPool5Note::standard(ASSET, 1, owner(98), [88; 24]))
        .unwrap();
    assert!(host.commit(missing).is_err());
    assert_eq!(host.pin(), Some(terminal));
    let mut later = accepted;
    later
        .deposit_note(DrgPool5Note::standard(ASSET, 1, owner(99), [88; 24]))
        .unwrap();
    let tip = host.commit(later)?;
    drop(host);
    let mut host = LocalMarket::open(&dir)?;
    assert_eq!(host.recover_retained(t.into(), &pk, &sig)?, terminal);
    assert!(host.commit_retained(candidate.clone(), t.into(), &pk, &sig).is_err());
    assert_ne!(terminal, tip);
    assert!(retain_since(&pool, &host.snapshot(tip)?, t).is_err());
    assert!(retain_since(&pool, &host.snapshot(terminal)?, Terms { index: index + 1, ..t }).is_err());
    for bad in [
        Terms { base: tip, ..t },
        Terms { ticks: k + 1, ..t },
        Terms { reservation: ZERO, ..t },
        Terms { due: due - 1, ..t },
        Terms { funding: ZERO, ..t },
        Terms { channel: ZERO, ..t },
        Terms { reserved: reserved - 1, ..t },
    ] {
        assert!(host.recover_retained(bad.into(), &pk, &sig).is_err());
    }
    let retained = host.snapshot(terminal)?.export_ledger()?.0.len();
    let immediate = paid.export_ledger()?.0.len();
    assert_eq!(immediate - retained, 92);
    let receipt = terms.payee_proceeds_note(ASSET, due, wit.payee_salt);
    let exit = exit_statement(host.pool().unwrap(), first, receipt, [17; 32]);
    let exit_digest = reserved_exit_digest(tip, s.nf, id, &exit);
    let exit_sig = sign(&key, &exit_digest, RESERVED_EXIT_CONTEXT);
    let changed = Pool5SpendPublic {
        binding: [99; 32],
        ..exit
    };
    assert!(host
        .commit_verified_reserved_exit(tip, s.nf, id, &changed, &pk, &exit_sig)
        .is_err());
    assert!(host.commit_verified_reserved_exit(tip, s.nf, id, &exit, &pk, &sig).is_err());
    assert!(host
        .commit_verified_reserved_exit(terminal, s.nf, id, &exit, &pk, &exit_sig)
        .is_err());
    assert_eq!(host.pin(), Some(tip));
    let paid_pin = host.commit_verified_reserved_exit(tip, s.nf, id, &exit, &pk, &exit_sig)?;
    assert!(host
        .commit_verified_reserved_exit(tip, s.nf, id, &exit, &pk, &exit_sig)
        .is_err());
    drop(host);
    let host = LocalMarket::open(&dir)?;
    assert_eq!(host.pin(), Some(paid_pin));
    assert_eq!(host.recover_retained(t.into(), &pk, &sig)?, terminal);
    let final_pool = host.pool().unwrap();
    assert_eq!(&final_pool.export_ledger()?.0[..8], b"DRGPLD01");
    assert!(!final_pool.has_retained(s.nf));
    assert_eq!(final_pool.vault_balance(&ASSET), reserved + 1 - due);
    assert!(final_pool.is_nullifier_spent(&exit.nf0));
    assert!(final_pool.is_nullifier_spent(&exit.nf1));
    Ok(())
}

/// Both ledger decoders with fresh checksums, so rejection is due to the
/// extension framing and capacity rather than an obsolete pin.
fn check_ticket_codec(pool: &ChainShieldedPool, nf: Word) -> Result<(), String> {
    let (bytes, original) = pool.export_ledger()?;
    let mut zero = bytes.clone();
    let len = bytes.len();
    zero[len - 32..].fill(0);
    let mut unknown = bytes.clone();
    unknown[len - 64..len - 32].fill(99);
    let mut dense = bytes[..len - 68].to_vec();
    dense.extend_from_slice(&0u32.to_le_bytes());
    let mut wrong_version = bytes.clone();
    wrong_version[..8].copy_from_slice(b"DRGPLD01");
    let mut changed = bytes.clone();
    changed[len - 1] ^= 1;
    assert!(ChainShieldedPool::reopen_ledger(&changed, original).is_err());
    for invalid in [&bytes[..len - 1], &zero, &unknown, &dense, &wrong_version] {
        let pin = dreggference_wire::receipt::sha256(&[b"DREGGFI/SOLANA-D12/LEDGER/v1", invalid]);
        assert!(ChainShieldedPool::reopen_ledger(invalid, pin).is_err());
        assert!(pool.committed_spend(invalid, pin, nf).is_err());
    }
    // Spent-set pressure: one reservation consumes two markers even when
    // the leaf budget is ample. Leave exactly three spare.
    let mut saturated = pool.clone();
    while saturated.spent_nullifiers.len() < 16384 - 2 - 3 {
        let mut key = [103; 32];
        key[..4].copy_from_slice(&(saturated.spent_nullifiers.len() as u32).to_le_bytes());
        assert!(saturated.spent_nullifiers.insert(key));
    }
    saturated.check_retain_room(false)?;
    saturated.spent_nullifiers.insert([77; 32]);
    assert!(saturated.check_retain_room(false).is_err());
    assert!(saturated.check_payout_room(false).is_err());
    saturated.spent_nullifiers.extend([[78; 32], [79; 32]]);
    saturated.export_ledger()?;
    saturated.spent_nullifiers.insert([80; 32]);
    assert!(saturated.export_ledger().is_err());
    Ok(())
}

#[test]
fn retained_claim_one_tick() -> Result<(), String> {
    retained_claim(1)
}

#[test]
fn retained_claim_two_ticks() -> Result<(), String> {
    retained_claim(2)
}

#[test]
fn retained_claim_three_ticks() -> Result<(), String> {
    retained_claim(3)
}

#[test]
fn retained_claim_every_tick() -> Result<(), String> {
    retained_claim(4)
}

/// Both wallets first see enough room. The second reissues its approval
/// for the new predecessor and accounts for the first ticket. The last six
/// physical leaves are then consumable only by the two signers.
#[test]
fn two_retained_claims_fill_the_last_leaves() -> Result<(), String> {
    let tmp = TestDir::new("pressure");
    let dir = tmp.0.join("market");
    let mut market = LocalMarket::open(&dir)?;
    let mut pool = ChainShieldedPool::new(DOMAIN, 12).unwrap();
    let mut channels = Vec::new();
    for who in [20u8, 21] {
        let terms =
            Pool5PayWordChannelTerms::open_from_seed(&[who; 32], 4, 2, 500, owner(who), owner(18))
                .unwrap();
        let funding = terms.channel_note(ASSET, 8, &[who + 1; 32], [who; 24]);
        let (index, _) = pool.deposit_note(funding).unwrap();
        channels.push((who, terms, funding, index));
    }
    let deposit = |p: &mut ChainShieldedPool| {
        let mut salt = [0; 24];
        salt[..4].copy_from_slice(&p.tree().len().to_le_bytes());
        p.deposit_note(DrgPool5Note::standard([12; 32], 1, [99; 32], salt))
            .unwrap();
    };
    while pool.tree().len() < 8183 {
        deposit(&mut pool);
    }
    market.commit(pool.clone())?;
    let make = |before: &ChainShieldedPool, id: usize| -> Result<_, String> {
        let (who, terms, funding, index) = channels[id];
        let k = 4 - id as u32;
        let envelopes = frames(k < 4);
        let receipt = terms.payee_proceeds_note(ASSET, 2 * u64::from(k), [who + 3; 24]);
        let witness = Pool5PayWordSettleWitness {
            depth: 12,
            max_steps: 16,
            pool_root: before.current_root(),
            pool_scope: before.pool_scope(),
            asset_id: ASSET,
            deposit_amt: 8,
            salt_in: [who; 24],
            leaf_idx: index.into(),
            chan_secret: [who + 1; 32],
            terms,
            path: before.tree().opening(index).unwrap().0,
            k: k.into(),
            tick_preimage: payword_chain_ts12(&terms.chan_domain(), &[who; 32], 4 - k),
            payee_salt: receipt.salt,
            auth_sk: [who; 32],
            auth_guardian_policy_root: ZERO,
            binding: binding(before.pool_scope(), &envelopes),
        };
        let (stmt, _) = witness.build_statement_and_trace().unwrap();
        stmt.check_onchain_invariants(450).unwrap();
        let t = Terms {
            base: before.export_ledger()?.1,
            funding: funding.commitment(),
            index,
            reservation: [who; 32],
            channel: stmt.nf,
            reserved: 8,
            due: receipt.amount,
            ticks: k,
        };
        let mut after = before.clone();
        let (first, _) = claim(&mut after, &stmt, envelopes)?;
        let effect = after.retained_effect_since(before, t.into())?;
        let key = key([who + 42; 32]);
        let sig = sign(&key, &effect, CTX);
        Ok((after, t, receipt, first, effect, key, sig))
    };
    let mut competing = Some(make(&pool, 1)?);
    let mut tickets = vec![];
    for id in [0, 1] {
        let before = market.pool().unwrap();
        before.check_retain_room(id == 1)?;
        let (after, t, receipt, first, effect, key, sig) = make(before, id)?;
        let terminal = market.commit_retained(after, t.into(), key.pk(), &sig)?;
        tickets.push((t, receipt, first, effect, key, sig, terminal));
        if id == 0 {
            let (stale, old, _, _, _, old_key, old_sig) = competing.take().unwrap();
            assert!(!market.pool().unwrap().is_nullifier_spent(&old.channel));
            assert!(market
                .commit_retained(stale, old.into(), old_key.pk(), &old_sig)
                .is_err());
            assert_eq!(market.pin(), Some(terminal));
            assert_eq!(market.pool().unwrap().tree().len(), 8184);
            // A one-leaf append leaves four free slots after the existing
            // reservation. It admits a full claim but no longer a pair.
            let mut test = market.pool().unwrap().clone();
            deposit(&mut test);
            test.check_retain_room(false)?;
            assert!(test.check_retain_room(true).is_err());
        }
    }
    drop(market);
    let mut market = LocalMarket::open(&dir)?;
    assert_eq!(market.pool().unwrap().tree().len(), 8186);
    assert!(market.pool().unwrap().check_retain_room(false).is_err());
    let (raw, pin) = market.pool().unwrap().export_ledger()?;
    let end = raw.len();
    assert_eq!(&raw[end - 132..end - 128], &2u32.to_le_bytes());
    let mut unsorted = raw.clone();
    unsorted[end - 128..].rotate_left(64);
    let mut duplicate = raw.clone();
    duplicate.copy_within(end - 128..end - 64, end - 64);
    for malformed in [unsorted, duplicate] {
        let fresh =
            dreggference_wire::receipt::sha256(&[b"DREGGFI/SOLANA-D12/LEDGER/v1", &malformed]);
        assert_ne!(fresh, pin);
        assert!(ChainShieldedPool::reopen_ledger(&malformed, fresh).is_err());
    }
    let mut blocked = market.pool().unwrap().clone();
    deposit(&mut blocked);
    assert!(market.commit(blocked).is_err());
    // Consume in reverse order, preserving the other operator's room.
    for id in [1, 0] {
        let (t, receipt, first, effect, key, sig, terminal) = &tickets[id];
        let tip = market.pin().unwrap();
        assert_eq!(market.recover_retained((*t).into(), key.pk(), sig)?, *terminal);
        let stmt = exit_statement(market.pool().unwrap(), *first, *receipt, [channels[id].0; 32]);
        let digest = reserved_exit_digest(tip, t.channel, *effect, &stmt);
        let signed = sign(key, &digest, RESERVED_EXIT_CONTEXT);
        let mut generic = market.pool().unwrap().clone();
        generic.apply_spend_transition(&stmt).unwrap();
        assert!(market.commit(generic).is_err());
        assert!(market
            .commit_verified_reserved_exit(
                tip,
                t.channel,
                *effect,
                &stmt,
                tickets[1 - id].4.pk(),
                &signed
            )
            .is_err());
        market.commit_verified_reserved_exit(tip, t.channel, *effect, &stmt, key.pk(), &signed)?;
        assert!(!market.pool().unwrap().has_retained(t.channel));
        drop(market);
        market = LocalMarket::open(&dir)?;
    }
    let pool = market.pool().unwrap();
    assert_eq!(pool.tree().len(), 8192);
    assert_eq!(pool.vault_balance(&ASSET), 2); // the buyer refund is still private
    assert_eq!(pool.spent_nullifier_count(), 6);
    Ok(())
}

/// Independent inventory of openings, in leaf order including padding.
/// Each spent input must correspond to the actual marker on the ledger.
struct Capital<'a> {
    dir: &'a Path,
    pool: ChainShieldedPool,
    live: BTreeMap<u32, DrgPool5Note>,
    commits: usize,
    receipts: Vec<(Terms, Word, Vec<u8>, Vec<u8>)>,
}

struct Lease {
    index: u32,
    witness: Pool5PayWordSettleWitness,
    payer: u8,
}

fn standard(key: u8, amount: u64, salt: u8) -> DrgPool5Note {
    DrgPool5Note::standard(ASSET, amount, owner(key), [salt; 24])
}

impl Capital<'_> {
    fn publish(&mut self, burns: &[(u32, Word)], outputs: &[DrgPool5Note]) {
        let mut host = LocalMarket::open(self.dir).unwrap();
        if let Some(prev) = host.pool() {
            for &(i, nf) in burns {
                assert!(!prev.is_nullifier_spent(&nf));
                assert!(self.pool.is_nullifier_spent(&nf));
                self.live.remove(&i).unwrap();
            }
        } else {
            assert_eq!(self.commits, 0);
        }
        let first = self.pool.tree().len() - outputs.len() as u32;
        for (j, &note) in outputs.iter().enumerate() {
            assert_eq!(note.asset_id, ASSET);
            assert!(self.live.insert(first + j as u32, note).is_none());
        }
        let pin = host.commit(self.pool.clone()).unwrap();
        drop(host);
        let reopened = LocalMarket::open(self.dir).unwrap();
        assert_eq!(reopened.pin(), Some(pin));
        self.pool = reopened.pool().unwrap().clone();
        for (&i, note) in &self.live {
            assert_eq!(self.pool.leaf_commitment(i.into()), Some(note.commitment()));
        }
        assert_eq!(self.live.values().map(|n| n.amount).sum::<u64>(), 250);
        assert_eq!(self.pool.vault_balance(&ASSET), 250);
        self.commits += 1;
    }

    fn transfer(&mut self, key: u8, inputs: &[u32], payment: DrgPool5Note) -> Result<u32, Pool5Error> {
        assert!((1..=2).contains(&inputs.len()));
        let first = self.pool.tree().len();
        let salt = first as u8;
        let total = inputs.iter().map(|i| self.live[i].amount).sum::<u64>();
        // When underfunded, submit the impossible witness to the actual
        // conservation check. Never reduce the requested payment.
        let change = standard(key, total.saturating_sub(payment.amount), salt + 50);
        let outputs = [payment, change, standard(key, 0, salt + 100)];
        let frames = frames(true);
        let witness = Pool5SpendWitness {
            depth: 12,
            pool_root: self.pool.current_root(),
            pool_scope: self.pool.pool_scope(),
            tx_asset_id: ASSET,
            in_notes: std::array::from_fn(|j| {
                let i = inputs.get(j).copied().unwrap_or(0);
                let dummy = j >= inputs.len();
                Pool5InputWitness {
                    note: if dummy {
                        standard(key, 0, salt + 150)
                    } else {
                        self.live[&i]
                    },
                    is_dummy: dummy,
                    leaf_idx: i.into(),
                    sk_spend: [key; 32],
                    guardian_policy_root: ZERO,
                    path: self.pool.tree().opening(i).unwrap().0,
                }
            }),
            out_notes: outputs,
            pub_out: 0,
            reveal_pub_asset_when_zero: false,
            binding: pool5_spend_binding(&[1; 32], &[3; 32], &ZERO, &ZERO, 0, &memo(&frames)),
        };
        let (stmt, _) = witness.build_statement_and_trace()?;
        let (indices, _) = self.pool.apply_spend_transition(&stmt).unwrap();
        assert_eq!(indices, [first, first + 1, first + 2]);
        for f in frames {
            self.pool.publish_memo(f);
        }
        assert!(self.pool.apply_spend_transition(&stmt).is_err());
        let burns: Vec<_> = inputs.iter().copied().zip([stmt.nf0, stmt.nf1]).collect();
        self.publish(&burns, &outputs);
        Ok(first)
    }

    fn fund(&mut self, from: u8, to: u8, input: u32, cap: u64, ticks: u32) -> Result<Lease, Pool5Error> {
        let id = self.pool.tree().len() as u8;
        let scope = self.pool.pool_scope();
        let mut payer =
            ShieldedPayWordPayer::new([id; 32], scope, cap, 2, 500, owner(to), owner(from)).unwrap();
        let terms = *payer.terms();
        let deposit_amt = terms.registered_amount().unwrap();
        let chan_secret = [id + 1; 32];
        let salt_in = [id; 24];
        let channel = terms.channel_note(ASSET, deposit_amt, &chan_secret, salt_in);
        let index = self.transfer(from, &[input], channel)?;
        let mut worker = ShieldedPayWordVerifier::new(terms, scope, 16).unwrap();
        for i in 1..=ticks {
            let tick = payer.issue_tick(i).unwrap().to_wire_bytes();
            assert_eq!(worker.verify_wire_tick(&tick).unwrap(), 1);
            assert!(worker.verify_wire_tick(&tick).is_err());
        }
        let voucher = worker.current_voucher();
        let witness = Pool5PayWordSettleWitness {
            depth: 12,
            max_steps: POOL5_PAYWORD_DEFAULT_MAX_STEPS,
            pool_root: self.pool.current_root(),
            pool_scope: scope,
            asset_id: ASSET,
            deposit_amt,
            salt_in,
            leaf_idx: index.into(),
            chan_secret,
            terms,
            path: self.pool.tree().opening(index).unwrap().0,
            k: voucher.tick.into(),
            tick_preimage: voucher.preimage,
            payee_salt: [id + 200; 24],
            auth_sk: [to; 32],
            auth_guardian_policy_root: ZERO,
            binding: binding(scope, &frames(u64::from(ticks) < cap)),
        };
        Ok(Lease {
            index,
            witness,
            payer: from,
        })
    }

    /// If the buyer wins the timeout race the worker receives nothing.
    fn settle(&mut self, lease: Lease, timeout_wins: bool) -> u32 {
        let w = lease.witness;
        let terms = w.terms;
        let due = w.k * terms.unit_price;
        let (claimed, _) = w.build_statement_and_trace().unwrap();
        claimed.check_onchain_invariants(450).unwrap();
        claimed.check_onchain_invariants(500).unwrap();
        let refund_frames = frames(false);
        let alt = Pool5PayWordSettleWitness {
            auth_sk: [lease.payer; 32],
            k: 0,
            tick_preimage: terms.pay_root,
            binding: pool5_payword_binding(
                &[1; 32],
                &[3; 32],
                &w.pool_scope,
                500,
                PAYWORD_SETTLE_MODE_REFUND,
                &[79; 32],
                &[80; 32],
                &memo(&refund_frames),
            ),
            ..w.clone()
        };
        let (timeout, _) = alt.build_statement_and_trace().unwrap();
        assert_eq!(timeout.nf, claimed.nf);
        assert!(timeout.check_onchain_invariants(499).is_err());
        timeout.check_onchain_invariants(500).unwrap();

        let before = self.pool.clone();
        let mut after = before.clone();
        let outputs;
        let first = before.tree().len();
        let envelopes = frames(due < w.deposit_amt);
        if timeout_wins {
            outputs = vec![terms.payer_refund_note(ASSET, w.deposit_amt, w.salt_in)];
            assert_eq!(outputs[0].commitment(), timeout.payer_refund_cm);
            claim(&mut after, &timeout, refund_frames).unwrap();
            assert!(claim(&mut after, &claimed, envelopes).is_err());
        } else {
            let mut notes = vec![terms.payee_proceeds_note(ASSET, due, w.payee_salt)];
            if due < w.deposit_amt {
                notes.push(terms.payer_refund_note(ASSET, w.deposit_amt - due, w.salt_in));
            }
            outputs = notes;
            let t = Terms {
                base: before.export_ledger().unwrap().1,
                funding: self.live[&lease.index].commitment(),
                index: lease.index,
                reservation: [lease.index as u8; 32],
                channel: claimed.nf,
                reserved: w.deposit_amt,
                due,
                ticks: w.k as u32,
            };
            let cms: Vec<_> = outputs.iter().map(DrgPool5Note::commitment).collect();
            let mut tree = before.tree().clone();
            for cm in &cms {
                tree.insert(*cm).unwrap();
            }
            let intent =
                retain_effect(t.into(), w.pool_scope, first, tree.root(), &cms, &envelopes).unwrap();
            let key = key(w.auth_sk);
            let sig = sign(&key, &intent, CTX);
            assert_eq!(claim(&mut after, &claimed, envelopes.clone()).unwrap(), (first, outputs.len()));
            assert!(claim(&mut after, &timeout, refund_frames).is_err());
            assert!(claim(&mut after, &claimed, envelopes).is_err());
            assert_eq!(retain_since(&before, &after, t).unwrap(), intent);
            assert!(mldsa44_verify(key.pk(), &intent, CTX, &sig));
            self.receipts
                .push((t, after.export_ledger().unwrap().1, key.pk().to_vec(), sig));
        }
        self.pool = after;
        self.publish(&[(lease.index, claimed.nf)], &outputs);
        first
    }
}

/// The host's accepted successor of `t.base` that burns the channel, if
/// the operator signed exactly that retained effect.
fn recover(host: &LocalMarket, t: Terms, pk: &[u8], sig: &[u8]) -> Result<Word, String> {
    let terminal = host.first_spend(t.channel)?.ok_or("no claim")?;
    if host.predecessor(terminal)? != Some(t.base) {
        return Err("wrong accepted predecessor".into());
    }
    let effect = retain_since(&host.snapshot(t.base)?, &host.snapshot(terminal)?, t)?;
    if !mldsa44_verify(pk, &effect, CTX, sig) {
        return Err("operator did not sign this effect".into());
    }
    Ok(terminal)
}

/// Opening balances after the auction: 140 for the buyer (42) and 110 for
/// an unrelated holder (41). The buyer funds two four-tick leases with
/// worker 43, which pays `price` to supplier 44 from both retained
/// claims. The supplier funds a primary lease with 45 (one tick of five)
/// and, from its change, a replacement lease with 46 (three of three).
fn replacement_capital(price: u64, timeout: bool) {
    let tmp = TestDir::new("capital");
    let dir = tmp.0.join("market");
    let mut trial = Capital {
        dir: &dir,
        pool: ChainShieldedPool::new(DOMAIN, POOL5_QUAD_DEPTH).unwrap(),
        live: BTreeMap::new(),
        commits: 0,
        receipts: vec![],
    };
    let start = [standard(42, 140, 1), standard(41, 110, 2)];
    for n in start {
        trial.pool.deposit_note(n).unwrap();
    }
    trial.publish(&[], &start);
    let a = trial.fund(42, 43, 0, 5, 4).unwrap();
    let change = a.index + 1;
    let a_paid = trial.settle(a, false);
    let b = trial.fund(42, 43, change, 5, 4).unwrap();
    let b_paid = trial.settle(b, false);
    let supplier = trial
        .transfer(43, &[a_paid, b_paid], standard(44, price, 99))
        .unwrap();
    let primary = trial.fund(44, 45, supplier, 5, 1).unwrap();
    let free = primary.index + 1;
    let before = trial.pool.export_ledger().unwrap();
    let replacement = trial.fund(44, 46, free, 3, 3);
    if price == 15 {
        // Five free units cannot fund a six-unit replacement until the
        // primary's refund returns; the refused spend leaves no trace.
        assert!(matches!(replacement, Err(Pool5Error::ConservationViolation)));
        assert_eq!(trial.pool.export_ledger().unwrap(), before);
        let refund = trial.settle(primary, false) + 1;
        let lease = trial.fund(44, 46, refund, 3, 3).unwrap();
        trial.settle(lease, false);
    } else {
        let lease = replacement.unwrap();
        assert_eq!(trial.live[&(lease.index + 1)].amount, 0);
        trial.settle(lease, false);
        trial.settle(primary, timeout);
    }

    let balances = [41, 42, 43, 44, 45, 46].map(|k| {
        trial
            .live
            .values()
            .filter(|n| n.owner_root == owner(k))
            .map(|n| n.amount)
            .sum::<u64>()
    });
    let earned = if timeout { 0 } else { 2 };
    assert_eq!(balances, [110, 124, 16 - price, price - 6 - earned, earned, 6]);
    assert_eq!(trial.pool.vault_balance(&ASSET), 250);
    let host = LocalMarket::open(&dir).unwrap();
    for (t, pin, pk, sig) in &trial.receipts {
        assert_eq!(recover(&host, *t, pk, sig).unwrap(), *pin);
        assert!(recover(&host, Terms { due: t.due + 1, ..*t }, pk, sig).is_err());
    }
}

#[test]
fn replacement_capital_waits_for_the_primary_refund() {
    replacement_capital(15, false);
}

#[test]
fn replacement_capital_funds_the_replacement_at_once() {
    replacement_capital(16, false);
}

#[test]
fn replacement_capital_when_the_buyer_timeout_wins() {
    replacement_capital(16, true);
}
