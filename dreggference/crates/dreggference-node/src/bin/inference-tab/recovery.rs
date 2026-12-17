//! The public mirror is only a source of candidate openings. Reconstruct
//! each local commitment, authenticate the path against Pool5 on Devnet,
//! then check the spend marker independently. Never send a preimage.
use super::*;
use dreggference_sdk::coreceipt_flash::pool5_nullifier_pda;
use dreggference_wire::{
    anon_pool::PoolNullifierRecord,
    pool5::{pool5_nullifier, DrgPool5Note},
    pool_spend::quad_path_root,
};
use std::{collections::BTreeMap, io::Read, time::Duration};

const PAGE: u32 = 16;
const MAX_BYTES: u64 = 4 << 20;

#[derive(Deserialize)]
struct Step {
    position: u8,
    siblings: [Word; 3],
}

#[derive(Deserialize)]
struct Page {
    pool_scope: Word,
    paths: BTreeMap<u32, [Step; POOL5_QUAD_DEPTH]>,
}

fn find(
    state: &Pool5State<Vec<u8>>,
    candidates: &[DrgPool5Note],
    from: u32,
    until: u32,
    page: Page,
) -> Option<(DrgPool5Note, Opening)> {
    for (index, steps) in page.paths {
        if !(from..until).contains(&index)
            || index >= state.next_leaf_index()
            || steps
                .iter()
                .enumerate()
                .any(|(i, s)| s.position != ((index >> (2 * i)) & 3) as u8)
        {
            continue;
        }
        let path = steps.each_ref().map(|step| QuadStep {
            position: step.position,
            siblings: step.siblings.map(|w| w.0),
        });
        for note in candidates {
            let commitment = note.commitment();
            if state.is_known_root(&quad_path_root(&commitment, &path)) {
                return Some((
                    *note,
                    Opening {
                        version: 1,
                        index: index.into(),
                        commitment: Hex(commitment),
                        siblings: steps.map(|s| s.siblings),
                    },
                ));
            }
        }
    }
    None
}

fn locate(
    pool: &FundingPool,
    rpc: &mut RpcChainClient,
    from: u32,
    candidates: &[DrgPool5Note],
) -> Result<(DrgPool5Note, Opening)> {
    if rpc.verify_not_mainnet()? != GENESIS {
        return Err("wrong genesis".into());
    }
    let state = deposit::state(pool, rpc)?;
    let agent = ureq::AgentBuilder::new()
        .redirects(0)
        .timeout(Duration::from_secs(12))
        .build();
    for start in (from..state.next_leaf_index())
        .step_by(PAGE as usize)
        .take(16)
    {
        let url = format!("https://fi-demo.dregg.pro/v1/sync?after={start}&limit={PAGE}");
        let mut body = Vec::new();
        agent
            .get(&url)
            .call()?
            .into_reader()
            .take(MAX_BYTES + 1)
            .read_to_end(&mut body)?;
        if body.len() as u64 > MAX_BYTES {
            return Err("oversized sync page".into());
        }
        let page: Page = serde_json::from_slice(&body)?;
        if page.pool_scope.0 != pool.scope {
            return Err("wrong sync scope".into());
        }
        if let Some(found) = find(&state, candidates, start, start + PAGE, page) {
            return Ok(found);
        }
    }
    Err("no matching note in these confirmed pages. Recheck after mirror sync or choose a later starting index".into())
}

pub(super) fn refresh(
    dir: &Path,
    pool: &FundingPool,
    rpc: &mut RpcChainClient,
    grant: &mut Grant,
    terms: Terms,
    worker: bool,
) -> Result<()> {
    let r = &grant.request;
    let note = terms.channel_note(
        pool.asset,
        terms.registered_amount().map_err(|_| "bad amount")?,
        &r.channel_secret.0,
        r.channel_salt.0,
    );
    let (_, o) = locate(pool, rpc, grant.opening.index.try_into()?, &[note])?;
    if worker && o.index != grant.opening.index {
        return Err("cannot replace an admitted worker index".into());
    }
    grant.opening = o;
    save(
        dir,
        "grant.json",
        &Zeroizing::new(serde_json::to_vec(&grant)?),
        true,
    )?;
    eprintln!(
        "Stored refreshed opening at index {}. Check funding before use.",
        grant.opening.index
    );
    Ok(())
}

pub(super) fn salt(dir: &Path) -> Result<[u8; 24]> {
    let path = dir.join("payout.salt");
    if !path.try_exists()? {
        let bytes =
            Zeroizing::new(draw_os_bytes::<24>().map_err(|_| "payout entropy unavailable")?);
        save(dir, "payout.salt", &*bytes, false)?;
    }
    Ok(private_bytes(&path)?.as_slice().try_into()?)
}

// Early workers saved only the encrypted delivery. Recover it through
// local custody and the authenticated public proof. The expected append
// position in a one-note envelope is a hint, since other buyers can append.
pub(super) fn worker_delivery(
    dir: &Path,
    pool: &FundingPool,
    key: &FaceIdPrfCustody,
    terms: Terms,
    input_nf: [u8; 32],
    ticks: u8,
) -> Result<DrgPool5Note> {
    use dreggference_sdk::dreggfi_router::{DREGGFI_MEMO_FIXED_LEN, DREGGFI_MEMO_MAGIC};
    use dreggference_wire::{
        pool5::POOL5_NOTE_PREIMAGE_LEN,
        pool5_discovery::{decode_v3_note, v3_envelope, TREE_POOL5_L1},
        pool5_payword::PAYWORD_SETTLE_MODE_TICKS,
    };
    use panzk_passkey::prf_custody::NoteDiscoveryEnvelope;
    let package = SettlementPackage::load(&dir.join("settlement.json"))?;
    let route = package.job.route();
    let stmt = package.job.verified_statement()?;
    if route.program != pool.program.to_bytes()
        || route.pool_id != pool.pool_id
        || route.verifier != pool.verifier.to_bytes()
        || route.vk != VK.parse::<Address>()?.to_bytes()
        || route.recipient != terms.payee_owner_root
        || route.recipient_token.is_some()
        || stmt.pool_scope != pool.scope
        || stmt.nf != input_nf
        || stmt.expiry_slot != terms.expiry_slot
        || stmt.settle_mode != PAYWORD_SETTLE_MODE_TICKS
    {
        return Err("settlement differs from worker grant".into());
    }
    let pair = stmt.payer_refund_cm != [0; 32];
    let wire = match package.envelopes.as_slice() {
        [single] if !pair => single.as_slice(),
        [first, _] if pair => v3_envelope(first, TREE_POOL5_L1, 0).ok_or("invalid worker frame")?,
        _ => return Err("wrong settlement output count".into()),
    };
    let env = NoteDiscoveryEnvelope::decode(wire).map_err(|_| "invalid worker delivery")?;
    let pt = key
        .open_note_discovery(&env)
        .map_err(|_| "worker cannot open delivery")?;
    let note = if pair {
        decode_v3_note(
            &pool.scope,
            TREE_POOL5_L1,
            0,
            &[stmt.payee_proceeds_cm, stmt.payer_refund_cm],
            &pt,
        )
    } else if pt.len() == DREGGFI_MEMO_FIXED_LEN
        && &pt[..8] == DREGGFI_MEMO_MAGIC
        && pt[8..40] == pool.scope
    {
        DrgPool5Note::from_preimage(pt[40..40 + POOL5_NOTE_PREIMAGE_LEN].try_into()?)
    } else {
        None
    }
    .ok_or("bad worker payout preimage")?;
    if note.commitment() != stmt.payee_proceeds_cm
        || note
            != terms.payee_proceeds_note(pool.asset, u64::from(ticks) * terms.unit_price, note.salt)
    {
        return Err("payout differs from earned worker amount".into());
    }
    Ok(note)
}

pub(super) fn marker(
    pool: &FundingPool,
    rpc: &mut RpcChainClient,
    grant: &Grant,
    terms: Terms,
) -> Result<Option<(Address, PoolNullifierRecord)>> {
    let r = &grant.request;
    let input_nf = pool5_nullifier(
        &terms.channel_key(&r.channel_secret.0),
        &r.commitment.0,
        grant.opening.index,
        &pool.scope,
    );
    if rpc.verify_not_mainnet()? != GENESIS {
        return Err("wrong genesis".into());
    }
    let (marker, bump) = pool5_nullifier_pda(&pool.program, &pool.pool_id, &input_nf);
    let Some(account) = rpc.get_account_info(&marker)? else {
        return Ok(None);
    };
    let spent = PoolNullifierRecord::unpack(&account.data).ok_or("invalid channel marker")?;
    if account.owner != pool.program
        || account.executable
        || spent.pool_id != pool.pool_id
        || spent.nullifier != input_nf
        || spent.bump != bump
        || spent.chan_nym != [0; 32]
        || spent.channel_pda != [0; 32]
    {
        return Err("channel marker mismatch".into());
    }
    Ok(Some((marker, spent)))
}

// Return positive outputs only. No matching buyer output can mean an
// exhausted lease, an unsynchronized mirror, or no settlement yet.
pub(super) fn proceeds(
    dir: &Path,
    pool: &FundingPool,
    rpc: &mut RpcChainClient,
    grant: &Grant,
    terms: Terms,
    worker: bool,
    start: Option<u32>,
) -> Result<()> {
    let r = &grant.request;
    let (key, me) = owner(dir)?;
    let (_, spent) = marker(pool, rpc, grant, terms)?.ok_or("channel not yet consumed")?;
    let input_nf = spent.nullifier;
    let notes: Vec<_> = if worker {
        let k = tick(terms, pool.scope, &private_bytes(&dir.join("earned"))?)?;
        if dir.join("payout.salt").try_exists()? {
            let s = private_bytes(&dir.join("payout.salt"))?;
            vec![terms.payee_proceeds_note(
                pool.asset,
                u64::from(k) * terms.unit_price,
                s.as_slice().try_into()?,
            )]
        } else {
            vec![worker_delivery(dir, pool, &key, terms, input_nf, k)?]
        }
    } else {
        (1..=terms.max_ticks)
            .map(|k| terms.payer_refund_note(pool.asset, k * terms.unit_price, r.channel_salt.0))
            .collect()
    };
    let from = start.unwrap_or(0).max(grant.opening.index as u32 + 1);
    let (note, opening) = locate(pool, rpc, from, &notes)?;
    if note.owner_root != me.owner_root {
        return Err("different output owner".into());
    }
    let nf = pool5_nullifier(
        key.sk_spend(),
        &opening.commitment.0,
        opening.index,
        &pool.scope,
    );
    if rpc
        .get_account_info(&pool5_nullifier_pda(&pool.program, &pool.pool_id, &nf).0)?
        .is_some()
    {
        return Err("output already consumed".into());
    }
    if worker && !dir.join("payout.salt").try_exists()? {
        save(dir, "payout.salt", &note.salt, false)?;
    }
    #[derive(Serialize)]
    struct Output {
        note_preimage: Hex<135>,
        opening: Opening,
        scope: Word,
    }
    let index = opening.index;
    let data = Output {
        note_preimage: Hex(note.preimage()),
        opening,
        scope: Hex(pool.scope),
    };
    save(
        dir,
        "proceeds.json",
        &Zeroizing::new(serde_json::to_vec(&data)?),
        true,
    )?;
    println!(
        "Located {} Devnet lamports in a Pool5 note at index {index}. Saved proceeds.json.",
        note.amount
    );
    Ok(())
}

#[test]
fn relocated_output_must_reconstruct_confirmed_root() {
    use dreggference_wire::pool5::{Pool5Params, SparsePool5Tree, POOL5_STATE_LEN};
    let mut state = Pool5State::init(
        vec![0; POOL5_STATE_LEN],
        &Pool5Params {
            pool_id: [1; 32],
            cluster_genesis: [2; 32],
            verifier_program: [3; 32],
            spend_vk_digest: [4; 32],
            coreceipt_fill_vk_digest: [5; 32],
            payword_vk_digest: [6; 32],
            joinsplit_vk_digest: [7; 32],
            association_vk_digest: [8; 32],
            depth: 12,
            bump: 255,
            min_security_tier: 1,
        },
    )
    .unwrap();
    let mut tree = SparsePool5Tree::new(12).unwrap();
    let note = DrgPool5Note::standard([0; 32], 3, [2; 32], [8; 24]);
    for leaf in [[1; 32], [2; 32], note.commitment(), [3; 32]] {
        tree.insert(leaf).unwrap();
        state.insert_leaf(leaf).unwrap();
    }
    let page = |index: u32, corrupt: bool| {
        let steps:Vec<_>=tree.opening(2).unwrap().0.into_iter().map(|mut step|{
            if corrupt {step.siblings[0][7]^=1;}
            serde_json::json!({"position":step.position,"siblings":step.siblings.map(|s|hex(&s))})
        }).collect();
        let json = serde_json::json!({"pool_scope":hex(&[5;32]),"paths":{index.to_string():steps}});
        serde_json::from_slice(&serde_json::to_vec(&json).unwrap()).unwrap()
    };
    assert_eq!(
        find(&state, &[note], 0, 4, page(2, false)).unwrap().1.index,
        2
    );
    assert!(find(&state, &[note], 0, 4, page(2, true)).is_none());
    assert!(find(&state, &[note], 0, 4, page(1, false)).is_none());
}
