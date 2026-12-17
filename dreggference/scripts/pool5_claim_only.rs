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
    receipt::sha256,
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
const CTX: &[u8] = b"market/retain-intent/v1";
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

/// A compact wallet can compute this digest from its authenticated funding
/// witness, current append count, verified statement and chosen envelopes.
/// Amounts require an independent opening check before signing.
fn retain_effect(
    t: Terms,
    scope: Word,
    first: u32,
    root: Word,
    outputs: &[Word],
    frames: &[Vec<u8>],
) -> Word {
    sha256(&[
        b"DREGGFI/RETAIN-EFFECT/v1",
        &scope,
        &t.base,
        &t.funding,
        &t.index.to_le_bytes(),
        &t.reservation,
        &t.channel,
        &ASSET,
        &t.ticks.to_le_bytes(),
        &t.reserved.to_le_bytes(),
        &t.due.to_le_bytes(),
        &first.to_le_bytes(),
        &[outputs.len() as u8],
        &outputs[0],
        outputs.get(1).unwrap_or(&ZERO),
        &root,
        &memo(frames),
    ])
}

/// Derive the wallet-visible effect from ordered host checkpoints. Replaying
/// exactly the SDK mutation on the predecessor also checks *all* reserves,
/// untouched fields, frame positions and the private refund-location map.
/// No claim proof or wallet key is present during lost-reply recovery.
fn retain_since(
    before: &ChainShieldedPool,
    after: &ChainShieldedPool,
    t: Terms,
) -> Result<Word, String> {
    if before.chain() != DOMAIN
        || before.export_ledger()?.1 != t.base
        || before.leaf_commitment(t.index.into()) != Some(t.funding)
        || before.is_nullifier_spent(&t.channel)
        || t.channel == ZERO
        || t.due == 0
        || t.due > t.reserved
        || t.ticks == 0
        || before.vault_balance(&ASSET) < t.reserved
    {
        return Err("wrong predecessor or terms".into());
    }
    let first = before.tree().len();
    let n = 1 + usize::from(t.due < t.reserved);
    let outputs = after
        .leaf_commitments
        .get(first as usize..)
        .ok_or("missing leaves")?;
    let frames = after
        .published_memos()
        .get(before.published_memos().len()..)
        .ok_or("missing frames")?;
    if outputs.len() != n || frames.len() != n || outputs.contains(&ZERO) {
        return Err("wrong retained output shape".into());
    }
    let scope = before.pool_scope();
    let stmt = Pool5PayWordSettlePublic {
        pool_scope: scope,
        pool_root: before.current_root(),
        nf: t.channel,
        payee_proceeds_cm: outputs[0],
        payer_refund_cm: *outputs.get(1).unwrap_or(&ZERO),
        expiry_slot: 500,
        settle_mode: PAYWORD_SETTLE_MODE_TICKS,
        binding: binding(scope, frames),
    };
    let mut expected = before.clone();
    expected
        .sdk_claim_tail(&stmt, frames.to_vec())
        .map_err(|_| "invalid channel transition")?;
    if expected.export_ledger()? != after.export_ledger()? {
        return Err("expected an isolated PayWord claim".into());
    }
    Ok(retain_effect(
        t,
        scope,
        first,
        after.current_root(),
        outputs,
        frames,
    ))
}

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
    let terminal = host.commit(candidate.clone())?;
    let mut later = candidate.clone();
    later
        .deposit_note(DrgPool5Note::standard(ASSET, 1, owner(99), [88; 24]))
        .unwrap();
    let tip = host.commit(later)?;
    drop(host);
    let host = LocalMarket::open(dir)?;
    assert_eq!(recover(&host, t, &pk, &sig)?, terminal);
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
        assert!(recover(&host, bad, &pk, &sig).is_err());
    }
    let saved = paid.export_ledger()?.0.len() - candidate.export_ledger()?.0.len();
    assert_eq!(saved, 160);
    if k == 3 {
        // A claim can fit the last two positions in the *local ledger*
        // without leaving room to checkpoint a later three-output exit.
        let mut full = pool.clone();
        for i in 2..8190u64 {
            let mut salt = [0u8; 24];
            salt[..8].copy_from_slice(&i.to_le_bytes());
            full.deposit_note(DrgPool5Note::standard([12; 32], 1, [69; 32], salt))
                .unwrap();
        }
        assert!(full.check_payout_room(true).is_err());
        wit.tick_preimage[0] ^= 1;
        wit.pool_root = full.current_root();
        wit.path = full.tree().opening(index).unwrap().0;
        let (at_capacity, _) = wit.build_statement_and_trace().unwrap();
        assert_eq!(at_capacity.nf, s.nf);
        assert_eq!(
            full.sdk_claim_tail(&at_capacity, envelopes.clone())
                .unwrap(),
            (8190, 2)
        );
        assert_eq!(full.tree().len(), 8192);
        full.export_ledger()?;
        cash_out(&mut full);
        assert!(full.export_ledger().is_err());
        println!("At 8190 prior leaves the retained pair fits. Later withdrawal exceeds the local checkpoint limit.");
    }
    println!("ticks={k}, trace={} words, due={due}, refund={}, leaves={}, delivered={} B, retained={} B, withdrawal={} B, difference={saved} B, historical recovery passed",
        trace.len(),reserved-due,outputs.len(),envelopes.iter().map(Vec::len).sum::<usize>(), candidate.export_ledger()?.0.len(),paid.export_ledger()?.0.len());
    Ok(())
}

fn main() -> Result<(), String> {
    let dir = std::path::PathBuf::from(std::env::args().nth(1).unwrap());
    std::fs::create_dir(&dir).map_err(|e| e.to_string())?;
    for k in [1, 2, 3, 4] {
        run(&dir.join(k.to_string()), k)?;
    }
    Ok(())
}
