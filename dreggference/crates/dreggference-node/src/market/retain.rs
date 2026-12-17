//! An opt-in PayWord collection. The operator authenticates the original
//! delivery, signs the exact retained effect and accepts only that effect
//! after a restart. No withdrawal packet or plaintext opening crosses RPC.
use super::{
    close, compact::Receipt, decode, ensure, operator_claim::Payment, LocalMarket, Reply, Result,
    RetainTerms, Word, quote,
};
use dreggference_node::paid_service::compact::RetainedNote;
use dreggference_sdk::dreggfi_router::local_market::RETAIN_CONTEXT;
use dreggference_wire::mldsa44::{mldsa44_verify, MLDSA44_SIG_LEN};
use panzk_passkey_wasm::pool5::WasmPool5Vault;
use std::path::Path;

pub(super) fn recover(
    host: &LocalMarket,
    terminal: Word,
    terms: RetainTerms,
    funding: Word,
) -> Result<Vec<u8>> {
    let prior = host.snapshot(terms.base)?;
    let settled = host.snapshot(terminal)?;
    settled.retained_claim_since(&prior, terms.channel, terms.due < terms.reserved)?;
    let (note, effect) = opening(&prior, &settled, terms)?;
    let receipt = Receipt {
        base: terms.base,
        terminal,
        effect,
    };
    Ok(bincode::serialize(&Reply::Retained {
        funding,
        index: terms.index,
        nf: terms.channel,
        reservation: terms.reservation,
        receipt,
        note: &bincode::serialize(&note)?,
    })?)
}

// Also usable before publication, so the local fixture operator can
// verify its encrypted proceeds before it signs the exact effect.
pub(in crate::market) fn opening(
    prior: &super::Pool,
    settled: &super::Pool,
    terms: RetainTerms,
) -> Result<(RetainedNote, Word)> {
    let effect = settled.retained_effect_since(prior, terms)?;
    let first = prior.tree().len();
    let start = prior.published_memos().len();
    let proceeds = settled
        .leaf_commitment(first.into())
        .ok_or("missing retained proceeds")?;
    let refund = if terms.due < terms.reserved {
        settled
            .leaf_commitment((first + 1).into())
            .ok_or("missing retained refund")?
    } else {
        [0; 32]
    };
    let note = RetainedNote {
        prior_root: prior.current_root(),
        first,
        witness: super::super::compact_tree::witness_for_pool(prior, terms.index)?,
        commitments: [proceeds, refund],
        envelopes: settled.published_memos()[start..].to_vec(),
    };
    Ok((note, effect))
}

pub(super) struct Authorization<'a> {
    pub job: &'a Path,
    pub paid: &'a Payment,
    pub leaf: Word,
    pub expected: u32,
}

impl Authorization<'_> {
    pub fn terms(
        &self,
        index: u32,
        nf: Word,
        reservation: Word,
        base: Word,
    ) -> Result<RetainTerms> {
        Ok(RetainTerms {
            base,
            funding: self.leaf,
            index,
            reservation,
            channel: nf,
            asset: quote(),
            reserved: self.paid.reserved()?,
            due: self.paid.check_host(index, nf, reservation)?,
            ticks: self.expected,
        })
    }

    pub fn intent(&self, effect: Word, create: bool) -> Result<Vec<u8>> {
        let key = self.paid.key();
        let name = format!("retain-intent-{}", bs58::encode(effect).into_string());
        let path = self.job.join(&name);
        if create && !path.try_exists()? {
            let signature = key
                .sign_message(&effect, RETAIN_CONTEXT)
                .ok_or("cannot sign retained payment")?;
            close::retain(self.job, &name, &signature)?;
        }
        let sig = close::read(&path, MLDSA44_SIG_LEN)?;
        if !mldsa44_verify(key.pk(), &effect, RETAIN_CONTEXT, &sig) {
            return Err("spent channel differs from operator candidate".into());
        }
        Ok(sig)
    }

    /// Accept a host confirmation or recover a lost acknowledgement. The
    /// operator needs only the original signed intent in addition to the
    /// funded job, wallet and pinned host. This is a historical receipt.
    pub fn finish(&self, reply: &[u8], expected: Option<(Word, Word)>) -> Result<Word> {
        if reply.len() > 8192 {
            return Err("oversized retained reply".into());
        }
        let Reply::Retained {
            funding,
            index,
            nf,
            reservation,
            receipt,
            note,
        } = decode(reply)?
        else {
            return Err("wrong retained payout confirmation".into());
        };
        self.paid.check_funding(funding)?;
        if expected.is_some_and(|e| e != (receipt.base, receipt.effect))
            || receipt.terminal == [0; 32]
            || receipt.terminal == receipt.base
        {
            return Err("retained confirmation changed".into());
        }
        let terms = self.terms(index, nf, reservation, receipt.base)?;
        self.intent(receipt.effect, false)?;
        let payload: RetainedNote = decode(note)?;
        payload.open(
            &WasmPool5Vault::open(*self.paid.wallet()?, None)?,
            terms,
            receipt.effect,
        )?;
        // Store the signed effect reference and the encrypted opening only.
        // Re-opening with the custody key yields a standard D12 input. A
        // later spend must separately check freshness and get new approval.
        ensure(self.job, "retained-note.bin", reply)?;
        Ok(receipt.terminal)
    }
}
