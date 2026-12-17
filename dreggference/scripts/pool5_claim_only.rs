//! Local post-verification effect differential. See scripts/check-pool5-claim-only.
#![allow(dead_code)]
use dreggference_wire::{
    anon_pool::{CHECKPOINT_INTERVAL, CHECKPOINT_ROOTS_CAP},
    interchain::{evm_pool_scope, layerless_spine_scope, pqtlsn_rail_scope},
    mldsa44::mldsa44_verify,
    pool5::*,
    pool5_discovery::{frame_v3, TREE_POOL5_L1},
    pool5_joinsplit::pool5_joinsplit_memo_hash,
    pool5_payword::*,
};
use ml_dsa::{ExpandedSigningKey, MlDsa44};
use std::{
    collections::{BTreeMap, HashSet},
    io::Read,
    path::Path,
};
type Word = [u8; 32];
const MLKEM1024_CT_BYTES: usize = 1568;
pub enum PasskeyError {
    Rejected {
        coprocessor: &'static str,
        reason: String,
    },
}
#[derive(Debug)]
pub enum DreggFiRouterError {
    InvalidConfig(&'static str),
    TamperDetected(String),
    Pool(Pool5Error),
}
impl From<Pool5Error> for DreggFiRouterError {
    fn from(e: Pool5Error) -> Self {
        Self::Pool(e)
    }
}
fn draw_os_bytes<const N: usize>() -> std::io::Result<[u8; N]> {
    let mut out = [0; N];
    std::fs::File::open("/dev/urandom")?.read_exact(&mut out)?;
    Ok(out)
}
include!(env!("CLAIM_SDK"));
use local_market::LocalMarket;

const ZERO: Word = [0; 32];
const ASSET: Word = [9; 32];
const CTX: &[u8] = local_market::RETAIN_CONTEXT;
const DOMAIN: ChainDomain = ChainDomain::Solana {
    cluster_genesis: [2; 32],
    program_id: [1; 32],
    pool_id: [3; 32],
};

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

// Keep the original helper shape for community_press/check-capital,
// but exercise the production SDK implementation for both comparisons.
impl From<Terms> for local_market::RetainTerms {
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
fn retain_effect(
    t: Terms,
    scope: Word,
    first: u32,
    root: Word,
    outputs: &[Word],
    frames: &[Vec<u8>],
) -> Word {
    local_market::retain_effect(t.into(), scope, first, root, outputs, frames).unwrap()
}

fn retain_since(
    before: &ChainShieldedPool,
    after: &ChainShieldedPool,
    t: Terms,
) -> Result<Word, String> {
    after.retained_effect_since(before, t.into())
}

// Used only by the unreserved in-memory capital model.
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

// Synthetic ciphertext bytes for framing only. No opening is inferred from them.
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

fn run(dir: &Path, k: u32) -> Result<(), String> {
    let key = ExpandedSigningKey::<MlDsa44>::from_seed(&[77; 32].into());
    let pk = key.verifying_key().encode();
    let owner = |b| pool5_owner_root(&pool5_pk_prf(&[b; 32]), &ZERO);
    let mut pool = ChainShieldedPool::new(DOMAIN, POOL5_QUAD_DEPTH).unwrap();
    let mut host = LocalMarket::open(dir)?;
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
    // The actual claim placement is independent of the funding index and
    // memo position. Preserve the second asset throughout the comparison.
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
    let (s, trace) = wit.build_statement_and_trace().unwrap();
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
            terms
                .payer_refund_note(ASSET, reserved - due, salt)
                .commitment()
        );
        outputs.push(s.payer_refund_cm);
    } else {
        assert_eq!(s.payer_refund_cm, ZERO);
    }
    // The buyer's post-expiry alternative shares the same channel burn.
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
    let id = retain_effect(
        t,
        pool.pool_scope(),
        first,
        tree.root(),
        &outputs,
        &envelopes,
    );
    let sig = key.sign_deterministic(&id, CTX).unwrap().encode();
    assert!(mldsa44_verify(&pk, &id, CTX, &sig));
    assert!(!mldsa44_verify(&pk, &id, b"market/compact-intent/v1", &sig));

    // Same voucher and total, distinct successor. Its effect must not
    // authenticate with the worker's original retained signature.
    let mut other = pool.clone();
    other
        .sdk_claim_tail(&alternative, envelopes.clone())
        .unwrap();
    assert!(!mldsa44_verify(
        &pk,
        &retain_since(&pool, &other, t)?,
        CTX,
        &sig
    ));
    let mut candidate = pool.clone();
    assert_eq!(
        candidate.sdk_claim_tail(&s, envelopes.clone()).unwrap(),
        (2, outputs.len())
    );
    assert_eq!(retain_since(&pool, &candidate, t)?, id);
    assert!(candidate
        .payout_effect_since(&pool, base, s.nf, ASSET, due)
        .is_err());
    assert!(candidate.sdk_claim_tail(&s, envelopes.clone()).is_err());
    assert!(candidate
        .sdk_claim_tail(&timeout, refund_frames.clone())
        .is_err());
    let mut refunded = pool.clone();
    refunded.sdk_claim_tail(&timeout, refund_frames).unwrap();
    assert!(refunded.sdk_claim_tail(&s, envelopes.clone()).is_err());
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
    assert!(!mldsa44_verify(
        &pk,
        &retain_since(&pool, &bad, t)?,
        CTX,
        &sig
    ));
    if due < reserved {
        bad.published_memos.swap(0, 1);
        assert!(retain_since(&pool, &bad, t).is_err());
    }
    // Current comparator accepts a different, three-marker transition.
    // Synthetic verified outputs stand in for the separate withdrawal proof.
    let cash_out = |paid: &mut ChainShieldedPool| {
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
        .unwrap();
    };
    let mut paid = candidate.clone();
    cash_out(&mut paid);
    let cash = paid.payout_effect_since(&pool, base, s.nf, ASSET, due)?;
    assert_ne!(cash, id);
    assert!(retain_since(&pool, &paid, t).is_err());
    // Before publishing, compare the candidate to the independently
    // signed operator intent under the identical locked predecessor.
    assert_eq!(host.pin(), Some(t.base));
    let signed = retain_since(host.pool().unwrap(), &candidate, t)?;
    assert!(mldsa44_verify(&pk, &signed, CTX, &sig));
    assert!(candidate
        .retained_claim_since(&pool, t.channel, due < reserved)
        .is_err());
    assert!(host.commit_retained(other, t.into(), &pk, &sig).is_err());
    assert!(host
        .commit_retained(candidate.clone(), t.into(), &pk, &[])
        .is_err());
    assert_eq!(host.pin(), Some(base));
    let terminal = host.commit_retained(candidate.clone(), t.into(), &pk, &sig)?;
    assert_ne!(terminal, candidate.export_ledger()?.1);
    let accepted = host.snapshot(terminal)?;
    assert!(accepted.has_retained(s.nf));
    if k == 1 {
        check_ticket_codec(&accepted, s.nf)?;
    }
    assert_eq!(
        accepted.retained_claim_since(&pool, s.nf, due < reserved)?,
        (2, 0)
    );
    assert!(accepted
        .retained_claim_since(&pool, s.nf, due == reserved)
        .is_err());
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
    let mut host = LocalMarket::open(dir)?;
    assert_eq!(host.recover_retained(t.into(), &pk, &sig)?, terminal);
    assert!(host
        .commit_retained(candidate.clone(), t.into(), &pk, &sig)
        .is_err());
    assert_ne!(terminal, tip);
    assert!(retain_since(&pool, &host.snapshot(tip)?, t).is_err());
    assert!(retain_since(
        &pool,
        &host.snapshot(terminal)?,
        Terms {
            index: index + 1,
            ..t
        }
    )
    .is_err());
    for bad in [
        Terms { base: tip, ..t },
        Terms { ticks: k + 1, ..t },
        Terms {
            reservation: ZERO,
            ..t
        },
        Terms { due: due - 1, ..t },
        Terms { funding: ZERO, ..t },
        Terms { channel: ZERO, ..t },
        Terms {
            reserved: reserved - 1,
            ..t
        },
    ] {
        assert!(host.recover_retained(bad.into(), &pk, &sig).is_err());
    }
    let retained = host.snapshot(terminal)?.export_ledger()?.0.len();
    let immediate = paid.export_ledger()?.0.len();
    assert_eq!(immediate - retained, 92);
    let receipt = terms.payee_proceeds_note(ASSET, due, wit.payee_salt);
    let exit = exit_statement(host.pool().unwrap(), first, receipt, [17; 32]);
    let exit_digest = local_market::reserved_exit_digest(tip, s.nf, id, &exit);
    let exit_sig = key
        .sign_deterministic(&exit_digest, local_market::RESERVED_EXIT_CONTEXT)
        .unwrap()
        .encode();
    let changed = Pool5SpendPublic {
        binding: [99; 32],
        ..exit
    };
    assert!(host
        .commit_verified_reserved_exit(tip, s.nf, id, &changed, &pk, &exit_sig)
        .is_err());
    assert!(host
        .commit_verified_reserved_exit(tip, s.nf, id, &exit, &pk, &sig)
        .is_err());
    assert!(host
        .commit_verified_reserved_exit(terminal, s.nf, id, &exit, &pk, &exit_sig)
        .is_err());
    assert_eq!(host.pin(), Some(tip));
    let paid_pin = host.commit_verified_reserved_exit(tip, s.nf, id, &exit, &pk, &exit_sig)?;
    assert!(host
        .commit_verified_reserved_exit(tip, s.nf, id, &exit, &pk, &exit_sig)
        .is_err());
    drop(host);
    let host = LocalMarket::open(dir)?;
    assert_eq!(host.pin(), Some(paid_pin));
    assert_eq!(host.recover_retained(t.into(), &pk, &sig)?, terminal);
    let final_pool = host.pool().unwrap();
    assert_eq!(&final_pool.export_ledger()?.0[..8], b"DRGPLD01");
    assert!(!final_pool.has_retained(s.nf));
    assert_eq!(final_pool.vault_balance(&ASSET), reserved + 1 - due);
    assert!(final_pool.is_nullifier_spent(&exit.nf0));
    assert!(final_pool.is_nullifier_spent(&exit.nf1));
    println!("ticks={k}, trace={} words, due={due}, refund={}, leaves={}, delivered={} B, reserved={retained} B, withdrawal={immediate} B, signed exit and historical recovery passed",
        trace.len(),reserved-due,outputs.len(),envelopes.iter().map(Vec::len).sum::<usize>());
    Ok(())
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

// Both wallets initially see enough room. The second must reissue its
// approval for the new predecessor and account for the first ticket. The
// last six physical leaves are then consumable only by the two signers.
fn pressure(dir: &Path) -> Result<(), String> {
    let mut market = LocalMarket::open(dir)?;
    let mut pool = ChainShieldedPool::new(DOMAIN, 12).unwrap();
    let mut channels = Vec::new();
    let owner = |b| pool5_owner_root(&pool5_pk_prf(&[b; 32]), &ZERO);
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
        let (first, _) = after.sdk_claim_tail(&stmt, envelopes).unwrap();
        let effect = after.retained_effect_since(before, t.into())?;
        let key = ExpandedSigningKey::<MlDsa44>::from_seed(&[who + 42; 32].into());
        let sig = key.sign_deterministic(&effect, CTX).unwrap().encode();
        Ok((after, t, receipt, first, effect, key, sig))
    };
    let mut competing = Some(make(&pool, 1)?);
    let mut tickets = vec![];
    for id in [0, 1] {
        let before = market.pool().unwrap();
        before.check_retain_room(id == 1)?;
        let (after, t, receipt, first, effect, key, sig) = make(before, id)?;
        let terminal =
            market.commit_retained(after, t.into(), &key.verifying_key().encode(), &sig)?;
        tickets.push((t, receipt, first, effect, key, sig, terminal));
        if id == 0 {
            let (stale, old, _, _, _, old_key, old_sig) = competing.take().unwrap();
            assert!(!market.pool().unwrap().is_nullifier_spent(&old.channel));
            assert!(market
                .commit_retained(
                    stale,
                    old.into(),
                    &old_key.verifying_key().encode(),
                    &old_sig
                )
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
    let mut market = LocalMarket::open(dir)?;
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
        let pk = key.verifying_key().encode();
        assert_eq!(market.recover_retained((*t).into(), &pk, sig)?, *terminal);
        let stmt = exit_statement(
            market.pool().unwrap(),
            *first,
            *receipt,
            [channels[id].0; 32],
        );
        let digest = local_market::reserved_exit_digest(tip, t.channel, *effect, &stmt);
        let signed = key
            .sign_deterministic(&digest, local_market::RESERVED_EXIT_CONTEXT)
            .unwrap()
            .encode();
        let mut generic = market.pool().unwrap().clone();
        generic.apply_spend_transition(&stmt).unwrap();
        assert!(market.commit(generic).is_err());
        assert!(market
            .commit_verified_reserved_exit(
                tip,
                t.channel,
                *effect,
                &stmt,
                &tickets[1 - id].4.verifying_key().encode(),
                &signed
            )
            .is_err());
        market.commit_verified_reserved_exit(tip, t.channel, *effect, &stmt, &pk, &signed)?;
        assert!(!market.pool().unwrap().has_retained(t.channel));
        drop(market);
        market = LocalMarket::open(dir)?;
    }
    let pool = market.pool().unwrap();
    assert_eq!(pool.tree().len(), 8192);
    assert_eq!(pool.vault_balance(&ASSET), 2); // buyer refund is still private
    assert_eq!(pool.spent_nullifier_count(), 6);
    println!("Two signed claims at 8183 leaves, stale candidate refused, both reservations survived reopen, unrelated append blocked, reverse-order exits reached exactly 8192 leaves.");
    Ok(())
}

// Exercise both ledger decoders with fresh checksums, so rejection is
// due to extension framing and capacity rather than an obsolete pin.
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
    // Separate synthetic spent-set pressure. One reservation consumes two
    // markers even if the leaf budget is ample. Leave exactly three spare.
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

fn main() -> Result<(), String> {
    let dir = std::path::PathBuf::from(std::env::args().nth(1).unwrap());
    std::fs::create_dir(&dir).map_err(|e| e.to_string())?;
    pressure(&dir.join("full"))?;
    for k in [1, 2, 3, 4] {
        run(&dir.join(k.to_string()), k)?;
    }
    Ok(())
}
