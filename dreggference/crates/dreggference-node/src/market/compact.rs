//! Compact settlement keeps the private ledger on its ordered host. The
//! wallet checks note-tree effects. Only the host knows the SHA-256 digest
//! of the complete successor, including private maps and spent sets.
use super::super::{codec, tier};
use super::{
    close, decode, descriptor, ensure, operator_claim, LocalMarket, Reply, Request, Result, Word,
    DOMAIN, LIMIT,
};
use dreggference_node::paid_service::compact::{Delivery, FundingWitness};
use dreggference_wire::{
    mldsa44::{mldsa44_verify, MLDSA44_SIG_LEN},
    receipt::sha256,
};
use panzk_passkey_wasm::pool5::WasmPool5Vault;
use serde::{Deserialize, Serialize};
use std::path::Path;

#[derive(Clone, Copy, Serialize, Deserialize)]
pub(super) struct Receipt {
    pub base: Word,
    pub terminal: Word,
    pub effect: Word,
}

// Reconstruct from the ordered transition, so no separate receipt
// store or worker-supplied ledger is needed after the writer dies.
pub(super) fn recover(host: &LocalMarket, terminal: Word, nf: Word, due: u64) -> Result<Receipt> {
    let base = host
        .predecessor(terminal)?
        .ok_or("missing payout predecessor")?;
    let prior = host.snapshot(base)?;
    let settled = host.snapshot(terminal)?;
    let effect = settled.payout_effect_since(&prior, base, nf, super::quote(), due)?;
    Ok(Receipt {
        base,
        terminal,
        effect,
    })
}

struct Intent<'a> {
    job: &'a Path,
    paid: &'a operator_claim::Payment,
    leaf: Word,
    expected: u32,
}
impl Intent<'_> {
    fn check(
        &self,
        nf: Word,
        reservation: Word,
        due: u64,
        base: Word,
        id: Word,
        create: bool,
    ) -> Result<()> {
        let key = self.paid.key();
        let name = format!("compact-intent-{}", bs58::encode(id).into_string());
        let path = self.job.join(&name);
        let message = sha256(&[
            b"market/compact-intent/v1",
            &self.leaf,
            &nf,
            &reservation,
            &self.expected.to_le_bytes(),
            &due.to_le_bytes(),
            &base,
            &id,
        ]);
        if create && !path.try_exists()? {
            let sig = key
                .sign_message(&message, DOMAIN)
                .ok_or("compact intent signing failed")?;
            close::retain(self.job, &name, &sig)?;
        }
        let sig = close::read(&path, MLDSA44_SIG_LEN)?;
        if !mldsa44_verify(key.pk(), &message, DOMAIN, &sig) {
            return Err("spent channel differs from operator candidate".into());
        }
        Ok(())
    }
}

pub(super) fn collect(
    job: &Path,
    paid: &operator_claim::Payment,
    leaf: Word,
    expected: u32,
    retaining: bool,
    call: impl Fn(Request<'_>) -> Result<Vec<u8>>,
) -> Result<Option<Word>> {
    // An operator running from volatile memory must seal the exact intent
    // outside that memory before a request with an irreversible effect.
    let (prepare, submit) = match std::env::var("DREGG_PAYOUT_PHASE").as_deref() {
        Err(std::env::VarError::NotPresent) => (false, false),
        Ok("prepare") => (true, false),
        Ok("submit") => (false, true),
        _ => return Err("expected payout phase prepare or submit".into()),
    };
    let intent = Intent {
        job,
        paid,
        leaf,
        expected,
    };
    let keep = super::retain::Authorization {
        job,
        paid,
        leaf,
        expected,
    };
    let payment = &paid.wire();
    for _ in 0..3 {
        let reply = call(if retaining {
            Request::RetainFetch { payment }
        } else {
            Request::CompactFetch { payment }
        })?;
        if reply.len() > if retaining { 8192 } else { 4300 } {
            return Err("oversized compact payout reply".into());
        }
        let (index, nf, reservation, head, buyer, first, root, witness) = match decode(&reply)? {
            Reply::Compact {
                funding,
                index,
                nf,
                reservation,
                head,
                buyer,
                first,
                root,
                witness,
            } => {
                paid.check_funding(funding)?;
                (index, nf, reservation, head, buyer, first, root, witness)
            }
            Reply::Retained { .. } if retaining => return Ok(Some(keep.finish(&reply, None)?)),
            Reply::CompactSpent {
                funding,
                index,
                nf,
                reservation,
                receipt,
            } if !retaining => {
                paid.check_funding(funding)?;
                let due = paid.check_host(index, nf, reservation)?;
                intent.check(nf, reservation, due, receipt.base, receipt.effect, false)?;
                return Ok(Some(receipt.terminal));
            }
            _ => return Err("unexpected compact payout reply".into()),
        };
        let due = paid.check_host(index, nf, reservation)?;
        let funding = FundingWitness {
            bytes: witness,
            leaf,
            index,
            first,
            root,
        };
        let path = funding.path()?;
        let attempt = job.join(format!(
            "compact-{}-{expected}",
            bs58::encode(head).into_string()
        ));
        let (authority, claim) = operator_claim::prove_compact(
            paid,
            &attempt,
            head,
            index,
            first,
            root,
            path,
            descriptor(buyer)?,
        )?;
        if authority[..32] != head
            || authority[32..64] != nf
            || authority[64..] != due.to_le_bytes()
        {
            return Err("changed worker authority".into());
        }
        let opened = codec::parse(&claim)?;
        let vault = WasmPool5Vault::open(*paid.wallet()?, None)?;
        let delivery = Delivery {
            reserved: paid.reserved()?,
            expiry: paid.expiry(),
            stmt: &opened.stmt,
            proof: &opened.proof,
            envelopes: &opened.envelopes,
            vault: &vault,
            tier: tier(),
        };
        if retaining {
            let terms = keep.terms(index, nf, reservation, head)?;
            let root = funding.retain(&delivery, nf, due)?;
            let cms = [opened.stmt.payee_proceeds_cm, opened.stmt.payer_refund_cm];
            let effect = dreggference_sdk::dreggfi_router::local_market::retain_effect(
                terms,
                opened.stmt.pool_scope,
                first,
                root,
                &cms[..opened.envelopes.len()],
                &opened.envelopes,
            )?;
            let signature = keep.intent(effect, !submit)?;
            if prepare {
                return Ok(None);
            }
            if std::env::var_os("DREGG_CUT_PAYOUT_INTENT").is_some() {
                std::process::exit(76)
            }
            let result = call(Request::RetainSubmit {
                payment,
                base: head,
                effect,
                signature: &signature,
                claim: &claim,
            })?;
            if matches!(decode::<Reply<'_>>(&result)?, Reply::Moved) {
                continue;
            }
            return Ok(Some(keep.finish(&result, Some((head, effect)))?));
        }
        let path = attempt.join("spend.bin");
        let cached = if path.try_exists()? {
            Some(close::read(&path, LIMIT)?)
        } else {
            None
        };
        let (spend, final_root) = funding.withdraw(&delivery, nf, due, cached.as_deref())?;
        ensure(&attempt, "spend.bin", &spend)?;
        let id = dreggference_sdk::dreggfi_router::local_market::payout_effect(
            head,
            final_root,
            nf,
            [spend[..32].try_into()?, spend[32..64].try_into()?],
            super::quote(),
            due,
            &opened.envelopes,
        );
        intent.check(nf, reservation, due, head, id, !submit)?;
        if prepare {
            return Ok(None);
        }
        if std::env::var_os("DREGG_CUT_PAYOUT_INTENT").is_some() {
            std::process::exit(76)
        }
        let result = call(Request::CompactSubmit {
            payment,
            base: head,
            effect: id,
            due,
            claim: &claim,
            spend: &spend,
        })?;
        match decode(&result)? {
            Reply::Moved => continue,
            Reply::CompactAccepted(r) if r.base == head && r.effect == id => {
                return Ok(Some(r.terminal))
            }
            _ => return Err("wrong compact payout confirmation".into()),
        }
    }
    Err("ledger advanced during three compact attempts, retry payout".into())
}
