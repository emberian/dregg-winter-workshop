//! Redeem a previously retained operator note by a separate signed decision.
//! The pinned host supplies its current opening, or the predecessor of the
//! accepted exit after a lost reply. Never generate a new proof for a replay.
use super::{
    close, decode, ensure, retain::Authorization, LocalMarket, Reply, Request, Result, Word, LIMIT,
};
use dreggference_node::paid_service::compact::{prove_opened, tree, RetainedNote};
use dreggference_sdk::dreggfi_router::{
    local_market::{reserved_exit_digest, RESERVED_EXIT_CONTEXT},
    ChainDomain,
};
use dreggference_wire::mldsa44::{mldsa44_verify, MLDSA44_SIG_LEN};
use panzk_passkey_wasm::pool5::WasmPool5Vault;

pub(super) fn fetch(host: &LocalMarket, channel: Word, nf0: Word) -> Result<Vec<u8>> {
    let paid = host.first_spend(channel)?.ok_or("unpaid channel")?;
    let claim = host.snapshot(paid)?;
    let prior = host.snapshot(host.predecessor(paid)?.ok_or("no claim predecessor")?)?;
    if !claim.has_retained(channel) {
        return Err("expected retained claim".into());
    }
    // A signed fetch can obtain a path only for this channel's proceeds.
    let index = prior.tree().len();
    let (base, accepted) = match host.first_spend(nf0)? {
        Some(terminal) => {
            let after = host.snapshot(terminal)?;
            if after.has_retained(channel) {
                return Err("receipt spent outside reserved exit".into());
            }
            (
                host.predecessor(terminal)?.ok_or("no exit predecessor")?,
                Some((terminal, after.current_root())),
            )
        }
        None => (host.pin().ok_or("empty payout host")?, None),
    };
    let pool = host.snapshot(base)?;
    if !pool.has_retained(channel) {
        return Err("reserved exit unavailable".into());
    }
    let path = tree::witness_for_pool(&pool, index)?;
    Ok(bincode::serialize(&Reply::ExitWitness {
        base,
        root: pool.current_root(),
        first: pool.tree().len(),
        path: &path,
        accepted,
    })?)
}

pub(super) fn run(
    auth: &Authorization<'_>,
    call: impl Fn(Request<'_>) -> Result<Vec<u8>>,
) -> Result<Word> {
    if std::env::var_os("DREGG_PAYOUT_PHASE").is_some() {
        return Err("redeem is a separate explicit local wallet authorization".into());
    }
    let saved = close::read(&auth.job.join("retained-note.bin"), 8192)?;
    let Reply::Retained {
        funding,
        index,
        nf,
        reservation,
        receipt,
        note,
    } = decode(&saved)?
    else {
        return Err("missing retained receipt".into());
    };
    auth.paid.check_funding(funding)?;
    auth.intent(receipt.effect, false)?;
    let terms = auth.terms(index, nf, reservation, receipt.base)?;
    let vault = WasmPool5Vault::open(*auth.paid.wallet()?, None)?;
    let payload: RetainedNote = decode(note)?;
    let (mut input, _) = payload.open(&vault, terms, receipt.effect)?;
    let scope = ChainDomain::Solana {
        cluster_genesis: [2; 32],
        program_id: [1; 32],
        pool_id: [3; 32],
    }
    .pool_scope();
    let cm = input.note.commitment();
    let nf0 = vault.compute_nullifier(&cm, input.leaf_idx, &scope);
    let payment = &auth.paid.wire();
    let reply = call(Request::RedeemFetch { payment, nf0 })?;
    let Reply::ExitWitness {
        base,
        root,
        first,
        path,
        accepted,
    } = decode(&reply)?
    else {
        return Err("expected retained path".into());
    };
    let refresh = |out: &[Word]| tree::verify(path, cm, payload.first, first, root, out);
    input.path = refresh(&[])?.0;
    let id = bs58::encode(base).into_string();
    let packet_name = format!("redeem-{id}.bin");
    let sig_name = format!("redeem-{id}.sig");
    let packet = auth.job.join(&packet_name);
    let cached = if packet.try_exists()? || accepted.is_some() {
        Some(close::read(&packet, LIMIT)?)
    } else {
        None
    };
    let (stmt, spend) = prove_opened(
        input,
        &vault,
        scope,
        root,
        super::super::tier(),
        cached.as_deref(),
    )?;
    let expected = refresh(&stmt.cm_out)?.2;
    let digest = reserved_exit_digest(base, nf, receipt.effect, &stmt);
    let key = auth.paid.key();
    let sig_file = auth.job.join(&sig_name);
    if accepted.is_none() {
        ensure(auth.job, &packet_name, &spend)?;
        if !sig_file.try_exists()? {
            let sig = key
                .sign_message(&digest, RESERVED_EXIT_CONTEXT)
                .ok_or("reserved exit signature unavailable")?;
            close::retain(auth.job, &sig_name, &sig)?;
        }
    }
    let signature = close::read(&sig_file, MLDSA44_SIG_LEN)?;
    if !mldsa44_verify(key.pk(), &digest, RESERVED_EXIT_CONTEXT, &signature) {
        return Err("wrong reserved exit approval".into());
    }
    let (terminal, actual) = if let Some(receipt) = accepted {
        receipt
    } else {
        let result = call(Request::RedeemSubmit {
            payment,
            base,
            effect: receipt.effect,
            spend: &spend,
            signature: &signature,
        })?;
        match decode(&result)? {
            Reply::Redeemed { terminal, root } => (terminal, root),
            Reply::Moved => return Err("retained ledger advanced, retry redeem".into()),
            _ => return Err("unexpected reserved exit response".into()),
        }
    };
    if terminal == [0; 32] || terminal == base || actual != expected {
        return Err("reserved exit differs from verified spend".into());
    }
    Ok(terminal)
}
