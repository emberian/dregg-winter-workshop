//! The relay as association publisher and as submitter of the on-chain association check.
//!
//! A wallet proves both JoinSplit inputs' association statements as one batch for the Solana
//! verifier (`panzk_zkvm::pool5_joinsplit_poi::prove_pool5_association_sbf`). The relay stages
//! that batch and sends `VERIFY_POOL5_ASSOCIATION` (`121`) in the transaction of the JoinSplit's
//! `EXECUTE_POOL5_JOINSPLIT` (`103`). The program decides: it consumes the stage only under the
//! pool's pinned association key, for the pool's scope, the JoinSplit's two links and a root pair
//! the publisher's account holds, and the whole transaction fails otherwise.
//!
//! The publisher is one key, `association_publisher.key` (a `0600` seed in the state directory,
//! named in `config.json` as `association_publisher`). It writes the relay's current clean and
//! bad-deposit roots to its own `[drgpool5_assoc, pool_id, publisher]` account with
//! `PUBLISH_POOL5_ASSOCIATION_ROOTS` (`120`) whenever a JoinSplit is about to name roots the
//! account does not hold yet, and after every sanction with the earlier roots revoked.
use super::*;
use dreggference_sdk::pool5_association::{
    ix_publish_pool5_association_roots, ix_verify_pool5_association, pool5_association_pda,
};
use dreggference_wire::pool5_association::{
    association_statements_root, Pool5AssociationRoots, VerifyAssociationArgs,
};
use panzk_zkvm::pool5_joinsplit_poi::verify_pool5_association_sbf;

/// Compute limit of a JoinSplit transaction that also carries opcode `121`: `103` alone runs
/// under 500,000 units, and `121` adds one verifier CPI that closes a stage and one statements
/// root.
pub(super) const ASSOCIATED_JOINSPLIT_CU: u32 = 700_000;

/// A wallet's association batch for one JoinSplit.
#[derive(Clone, Debug)]
pub(super) struct AssociationEvidence {
    pub depth: usize,
    pub clean_root: [u8; 32],
    pub bad_gap_root: [u8; 32],
    pub proved: ProvedSlab,
}

/// `association` of a relay request: `depth`, `security_tier`, `vk_digest`, `statements_root`,
/// `batch_count`, `clean_assoc_root`, `bad_gap_root`, and `proof_bytes` (base64) unless the proof
/// came in the binary frame.
pub(super) fn parse(body: &Value, binary: Option<&[u8]>) -> Result<Option<AssociationEvidence>, String> {
    let Some(a) = body.get("association") else {
        return Ok(None);
    };
    let h32 = |key: &str| -> Result<[u8; 32], String> {
        a.get(key).and_then(Value::as_str).ok_or(format!("missing association.{key}")).and_then(hex_decode_fixed::<32>)
    };
    let tier = parse_security_tier(a.get("security_tier").and_then(Value::as_str).ok_or("missing association.security_tier")?)?;
    let proof_bytes = match (binary, a.get("proof_bytes").and_then(Value::as_str)) {
        (Some(bytes), None) if a["proof_encoding"] == "binary" => bytes.to_vec(),
        (None, Some(b64)) => BASE64.decode(b64).map_err(|e| e.to_string())?,
        _ => return Err("association proof must come either in the frame or as proof_bytes".into()),
    };
    Ok(Some(AssociationEvidence {
        depth: a.get("depth").and_then(Value::as_u64).ok_or("missing association.depth")? as usize,
        clean_root: h32("clean_assoc_root")?,
        bad_gap_root: h32("bad_gap_root")?,
        proved: ProvedSlab {
            vk_digest: h32("vk_digest")?,
            statements_root: h32("statements_root")?,
            batch_count: a.get("batch_count").and_then(Value::as_u64).ok_or("missing association.batch_count")? as u16,
            security_tier: tier.tag(),
            proof_bytes,
        },
    }))
}

/// The request field `association` of a batch, with its proof as base64.
pub(super) fn evidence_json(depth: usize, clean_root: &[u8; 32], bad_gap_root: &[u8; 32], proved: &ProvedSlab) -> Value {
    json!({
        "depth": depth,
        "security_tier": SolanaSecurityTier::from_tag(proved.security_tier).map(|t| t.name()),
        "vk_digest": hex_encode(&proved.vk_digest),
        "statements_root": hex_encode(&proved.statements_root),
        "batch_count": proved.batch_count,
        "clean_assoc_root": hex_encode(clean_root),
        "bad_gap_root": hex_encode(bad_gap_root),
        "proof_bytes": BASE64.encode(&proved.proof_bytes),
        "proof_encoding": "base64",
    })
}

/// Before paying to stage it, check the batch the way opcode `121` will: the pool's association
/// key at the relay's depth, two members, the relay's current roots of the input tree, the
/// statements root of the JoinSplit's links, and the proof itself at the pool's minimum tier. A
/// batch that passes here can still be refused on chain, and then nothing settles.
pub(super) fn check(
    ctx: &JoinSplitContext,
    stmt: &Pool5JoinSplitPublic,
    evidence: &AssociationEvidence,
) -> Result<(), (u16, Value)> {
    let bad = |e: String| (400, json!({"error": e}));
    let key = Registration::Association.key().1;
    let links = [stmt.poi_link_commit0, stmt.poi_link_commit1];
    if evidence.depth != ctx.poi_depth {
        return Err(bad(format!("association depth {} != poi_depth {}", evidence.depth, ctx.poi_depth)));
    }
    if (evidence.clean_root, evidence.bad_gap_root) != ctx.roots {
        return Err((409, json!({"error": "association roots are not the publisher's current roots; scan again"})));
    }
    if evidence.proved.statements_root
        != association_statements_root(&ctx.pool_scope, &links, &evidence.clean_root, &evidence.bad_gap_root)
    {
        return Err(bad("association statements do not name this JoinSplit's links, the pool scope and the roots".into()));
    }
    verify_pool5_association_sbf(
        evidence.depth, &key, &ctx.pool_scope, &links, &evidence.clean_root, &evidence.bad_gap_root,
        ctx.min_tier, &evidence.proved,
    )
    .map_err(|e| bad(format!("association batch refused: {e:?}")))
}

/// The publisher's key: a `0600` seed created on first use. Its public key is `config.json`'s
/// `association_publisher`.
pub(super) fn load_or_init_publisher(state_dir: &Path) -> Result<Keypair, String> {
    let path = state_dir.join("association_publisher.key");
    let seed = if path.try_exists().map_err(|e| format!("stat {}: {e}", path.display()))? {
        read_secret_keyfile_0600(&path)?
    } else {
        let mut s = Zeroizing::new([0u8; 32]);
        OsRng.fill_bytes(&mut s[..]);
        write_secret_keyfile_0600(&path, &s[..])?;
        s
    };
    Ok(Keypair::new_from_array(*seed))
}

/// The publisher's roots account of the pool, as on chain now (`None` before its first
/// publication).
pub(super) fn published(st: &DaemonState) -> Result<(Address, Option<Pool5AssociationRoots>), String> {
    let program = Address::from_str(&st.cfg.dreggfi_program_id).map_err(|e| e.to_string())?;
    let pool_id = hex_decode_fixed::<32>(&st.cfg.pool_id_hex)?;
    let pda = pool5_association_pda(&program, &pool_id, &st.publisher.pubkey()).0;
    let raw = st.rpc.get_account_data(&pda).map_err(|e| format!("read association roots: {e}"))?;
    let roots = match raw {
        Some(data) => Some(Pool5AssociationRoots::unpack(&data).ok_or("invalid association roots account")?),
        None => None,
    };
    Ok((pda, roots))
}

/// Publish `roots` (opcode `120`) unless the publisher's account already holds them. With
/// `revoke`, the account keeps only this pair: proofs against earlier roots stop verifying, which
/// is how a sanction takes effect on chain. Returns the roots account.
pub(super) fn publish(st: &mut DaemonState, roots: ([u8; 32], [u8; 32]), revoke: bool) -> Result<Address, String> {
    let (pda, current) = published(st)?;
    let held = current.as_ref().is_some_and(|r| r.holds(&roots.0, &roots.1));
    let latest_only = current.as_ref().is_some_and(|r| r.latest() == Some(roots) && r.only_latest());
    if held && (!revoke || latest_only) {
        return Ok(pda);
    }
    let program = Address::from_str(&st.cfg.dreggfi_program_id).map_err(|e| e.to_string())?;
    let pool_id = hex_decode_fixed::<32>(&st.cfg.pool_id_hex)?;
    let pool5 = Address::from_str(&st.cfg.pool5_pda).map_err(|e| e.to_string())?;
    let publisher = st.publisher.insecure_clone();
    let relayer = st.relayer.insecure_clone();
    let ix = ix_publish_pool5_association_roots(
        &program, &publisher.pubkey(), &pool5, &pool_id, &roots.0, &roots.1, revoke,
    );
    st.rpc
        .send_and_confirm(&[ix], &relayer, &[&relayer, &publisher])
        .map_err(|e| format!("publish association roots: {e}"))?;
    Ok(pda)
}

/// `VERIFY_POOL5_ASSOCIATION` for a staged batch, to go in the transaction of the JoinSplit
/// whose links it names.
pub(super) fn verify_ix(
    st: &DaemonState,
    stage: &Address,
    roots_account: &Address,
    stmt: &Pool5JoinSplitPublic,
    evidence: &AssociationEvidence,
) -> Result<Instruction, String> {
    let program = Address::from_str(&st.cfg.dreggfi_program_id).map_err(|e| e.to_string())?;
    let verifier = Address::from_str(&st.cfg.dsig_verifier_program_id).map_err(|e| e.to_string())?;
    let pool5 = Address::from_str(&st.cfg.pool5_pda).map_err(|e| e.to_string())?;
    Ok(ix_verify_pool5_association(
        &program, &st.relayer.pubkey(), stage, &pool5, roots_account, &verifier,
        &VerifyAssociationArgs {
            clean_root: evidence.clean_root,
            bad_gap_root: evidence.bad_gap_root,
            links: [stmt.poi_link_commit0, stmt.poi_link_commit1],
        },
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use dreggference_node::chain::with_priority_fee;
    use dreggference_wire::pool5_joinsplit::ExecutePool5JoinSplitArgs;
    use solana_message::Message;
    use solana_transaction::Transaction;

    /// The settlement transaction with the association check, at its largest: a priority fee, a
    /// compute limit, opcode 121 and an SPL opcode 103 with a public payout, as one legacy
    /// transaction of the relay. It fits Solana's 1,232-byte packet.
    #[test]
    fn joinsplit_with_association_fits_one_legacy_transaction() {
        let program = Address::new_unique();
        let verifier = Address::new_unique();
        let relayer = Keypair::new();
        let pool_id = [7; 32];
        let pool5 = pool5_pda(&program, &pool_id).0;
        let stage = Address::new_unique();
        let roots = pool5_association_pda(&program, &pool_id, &Address::new_unique()).0;
        let stmt = Pool5JoinSplitPublic {
            pool_root: [1; 32], pool_scope: [2; 32], nf0: [3; 32], nf1: [4; 32], cm_out0: [5; 32],
            cm_out1: [6; 32], pub_asset: [8; 32], public_withdraw_amount: 9, relayer_fee: 1,
            relayer_recipient_binding: [10; 32], poi_link_commit0: [11; 32], poi_link_commit1: [12; 32],
        };
        let (recipient_tok, relayer_tok, token_program) = (Address::new_unique(), Address::new_unique(), Address::new_unique());
        let ixs = with_priority_fee(&[
            ix_compute_unit_limit(ASSOCIATED_JOINSPLIT_CU),
            ix_verify_pool5_association(
                &program, &relayer.pubkey(), &Address::new_unique(), &pool5, &roots, &verifier,
                &VerifyAssociationArgs { clean_root: [13; 32], bad_gap_root: [14; 32], links: [[11; 32], [12; 32]] },
            ),
            ix_execute_pool5_joinsplit(
                &program, &relayer.pubkey(), &verifier, &stage, &pool_id, &Address::new_unique(),
                &ExecutePool5JoinSplitArgs::from_public(&stmt, [15; 32], 6),
                Some(JoinSplitSplAccounts { recipient_tok: &recipient_tok, relayer_tok: &relayer_tok, token_program: &token_program }),
            ),
        ], Some(1));
        let message = Message::new(&ixs, Some(&relayer.pubkey()));
        let tx = Transaction::new(&[&relayer], message, solana_hash::Hash::default());
        let size = bincode::serialize(&tx).unwrap().len();
        assert!(size <= 1232, "settlement transaction is {size} bytes");
    }
}
