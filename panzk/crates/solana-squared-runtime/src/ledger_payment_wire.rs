// SPDX-License-Identifier: AGPL-3.0-or-later
//! One request format and signature check for the CLI and the public browser reader.
//! Each supplies the authenticated ledger and instance from its own verification path.
use super::{Ledger, Signature, VkAccount, net, sig_ok};
use dsig_field::keccak::digest50_framed;
use dsig_solana_wire::{
    claim_run::dg,
    ledger_run::{Dg as Root, ZERO, chain_from, compress, update_of, wide},
};
use serde::{Deserialize, Serialize};

const LIMIT: u64 = 1 << 62;
const PLAIN: Root = [1, 0, 0, 0];

pub(super) fn hex_of(k: &Root) -> String {
    hex::encode(&wide(k)[..32])
}

pub(super) const KIND: &str = "solana-squared-ledger-request-v1";

// This order, compact JSON and decimal strings are the v1 salt preimage.
// Even though a step transaction names its participants and exits, it
// doesn't itself commit to the fee, reference or how much each side gets.
#[derive(Serialize, Deserialize, PartialEq)]
#[serde(deny_unknown_fields)]
pub(super) struct Terms {
    pub(super) kind: String,
    pub(super) execution: String,
    pub(super) ledger: String,
    pub(super) instance: String,
    pub(super) payer: String,
    pub(super) payee: String,
    pub(super) lamports: String,
    pub(super) fee: String,
    pub(super) reference: String,
    pub(super) payer_before: String,
    pub(super) payee_before: String,
    pub(super) slot: String,
    pub(super) nonce: String,
}

#[derive(Serialize, Deserialize, PartialEq)]
#[serde(deny_unknown_fields)]
pub(super) struct RequestFile {
    pub(super) terms: Terms,
    pub(super) credit_hex: String,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Answer {
    pub(super) transaction: String,
    pub(super) debit_hex: String,
}

// Transport only. Neither a pin, URL, action nor a receipt assertion belongs
// here. Deserialize directly into the signed types so duplicate fields fail
// before either the CLI or the browser can normalize the file.
const ENVELOPE: &str = "solana-squared-ledger-payment-v1";

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Envelope {
    kind: String,
    pub(super) request: RequestFile,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(super) answer: Option<Answer>,
}

#[derive(Deserialize)]
#[serde(untagged)]
pub(super) enum Document {
    Request(RequestFile),
    Answer(Answer),
    Envelope(Envelope),
}

impl Document {
    pub(super) fn open(self, extra: Option<Self>) -> Result<Envelope, String> {
        let mut file = match self {
            Self::Request(request) => Envelope { kind: ENVELOPE.into(), request, answer: None },
            Self::Envelope(e) if e.kind == ENVELOPE => e,
            Self::Envelope(_) => return Err("unknown ledger payment format".into()),
            Self::Answer(_) => return Err("supply the original request with a separate answer".into()),
        };
        if let Some(other) = extra {
            if file.answer.is_some() {
                return Err("this payment already contains an answer. Use one file".into());
            }
            file.answer = Some(match other {
                Self::Answer(answer) => answer,
                // The payee can also match a returned payment to the exact
                // original they kept, including their own credit signature.
                Self::Envelope(e) if e.kind == ENVELOPE && e.request == file.request => e.answer.ok_or("missing payer's answer")?,
                _ => return Err("the payment does not match the original request".into()),
            });
        }
        Ok(file)
    }
}

impl Envelope {
    pub(super) fn encode(&self) -> Result<String, String> {
        serde_json::to_string_pretty(self).map_err(|e| e.to_string())
    }

    pub(super) fn check(&self, execution: &str, path: &str, instance: &Root, ledger: &Ledger) -> Result<(Transfer, bool), String> {
        let t = transfer(execution, path, instance, &self.request.terms)?;
        let settled = ledger.is_done(&t.tx);
        if !settled {
            t.pending(ledger)?;
        }
        t.verify(ledger, instance, 1, &self.request.credit_hex, settled)?;
        if let Some(answer) = &self.answer {
            if answer.transaction != hex_of(&t.tx) {
                return Err("this answer is for another request".into());
            }
            t.verify(ledger, instance, 0, &answer.debit_hex, settled)?;
        } else if settled {
            return Err("add the payer’s answer to check both signatures and the receipt".into());
        }
        Ok((t, settled))
    }
}

fn decimal(s: &str) -> Result<u64, String> {
    s.parse::<u64>().ok().filter(|n| n.to_string() == s).ok_or_else(|| "expected an unsigned decimal amount or slot".into())
}

pub(super) fn address(s: &str) -> Result<Root, String> {
    let k = dg(&hex::decode(s).ok().filter(|b| b.len() == 32).ok_or("expected a 32-byte address")?);
    if hex_of(&k) != s {
        return Err("expected a canonical hex address".into());
    }
    Ok(k)
}

fn reference(s: &str) -> Result<(), String> {
    if !(1..=80).contains(&s.len()) || s.trim() != s || !s.bytes().all(|b| (b' '..=b'~').contains(&b)) {
        return Err("use a reference of 1 to 80 printable ASCII characters without outer spaces".into());
    }
    Ok(())
}

pub(super) fn amounts(lamports: u64, fee: u64) -> Result<[i64; 2], String> {
    let total = lamports
        .checked_add(fee)
        .filter(|n| *n < LIMIT && lamports != 0)
        .ok_or("the payment must be positive and the debit including the fee must fit the ledger")?;
    Ok([-(total as i64), lamports as i64])
}

pub(super) fn participant<'a>(ledger: &'a Ledger, k: &Root) -> Result<(&'a VkAccount, u64), String> {
    let a = ledger.get(k).ok_or("open both accounts in this child first")?;
    let v = a.as_vk().filter(|v| v.floor.is_none() && v.commitment == wide(&PLAIN)).ok_or("a payment needs two plain key accounts")?;
    Ok((v, u64::try_from(net(&a.holds(), 0)).map_err(|_| "invalid balance")?))
}

pub(super) fn transfer(execution: &str, path: &str, instance: &Root, terms: &Terms) -> Result<Transfer, String> {
    if terms.kind != KIND || terms.execution != execution || terms.ledger != path || terms.instance != hex_of(instance) {
        return Err("request for another child ledger or proof network".into());
    }
    reference(&terms.reference)?;
    address(&terms.nonce)?;
    let keys = [address(&terms.payer)?, address(&terms.payee)?];
    let fee = decimal(&terms.fee)?;
    let moves = amounts(decimal(&terms.lamports)?, fee)?;
    let before = [decimal(&terms.payer_before)?, decimal(&terms.payee_before)?];
    let slot = decimal(&terms.slot)?;
    let encoded = serde_json::to_vec(terms).map_err(|e| e.to_string())?;
    let hash = digest50_framed(KIND.as_bytes(), &[&encoded]);
    let salt = dg(&hash);
    Transfer::new(keys, before, moves, slot, salt, fee)
}

pub(super) struct Transfer {
    pub(super) keys: [Root; 2],
    pub(super) before: [u64; 2],
    pub(super) moves: [i64; 2],
    pub(super) slot: u64,
    pub(super) salt: Root,
    pub(super) tx: Root,
    pub(super) fee: u64,
}

impl Transfer {
    pub(super) fn new(keys: [Root; 2], before: [u64; 2], moves: [i64; 2], slot: u64, salt: Root, fee: u64) -> Result<Self, String> {
        if keys[0] == keys[1] || before[0] >= LIMIT || before[0] < moves[0].unsigned_abs() || before[1].checked_add_signed(moves[1]).is_none_or(|n| n >= LIMIT)
        {
            return Err("use distinct accounts with sufficient funds and room for the payment".into());
        }
        // step::tx_of, no exits, payer first. The integration test runs
        // this transaction through the native step book as well.
        let tx = chain_from(ZERO, &[compress(&salt, &ZERO), keys[0], keys[1]]);
        Ok(Self { keys, before, moves, slot, salt, tx, fee })
    }

    pub(super) fn pending(&self, ledger: &Ledger) -> Result<(), String> {
        if ledger.is_done(&self.tx) {
            return Err("this payment has already settled".into());
        }
        if ledger.slot != self.slot
            || ledger.fees.checked_add(self.fee).is_none_or(|n| n >= LIMIT)
            || [participant(ledger, &self.keys[0])?.1, participant(ledger, &self.keys[1])?.1] != self.before
        {
            return Err("the ledger moved since this request. Ask for a fresh request".into());
        }
        Ok(())
    }

    pub(super) fn verify(&self, ledger: &Ledger, instance: &Root, side: usize, auth: &str, settled: bool) -> Result<(), String> {
        let (now, balance) = participant(ledger, &self.keys[side])?;
        let signature = Signature::from_bytes(&hex::decode(auth).map_err(|_| "invalid signature hex")?).ok_or("invalid payment signature")?;
        let nonce = signature.nonce;
        if settled {
            if nonce.checked_add(1) != Some(now.nonce) || self.before[side].checked_add_signed(self.moves[side]) != Some(balance) {
                return Err("cannot confirm the exact payment effects. An account has a different balance or nonce".into());
            }
        } else if nonce.checked_sub(now.nonce).and_then(|skip| update_of(now.nonce, skip)) != Some(nonce) {
            return Err("the signature is for a stale or unavailable nonce".into());
        }
        let vk = dg(&now.vk);
        if wide(&vk) != now.vk {
            return Err("invalid verification key".into());
        }
        // Claim::Leg for a plain, lamports-only transfer. Both the old
        // and new commitments are fixed. No arbitrary signing payload.
        let moves = [self.moves[side] as u64, 0, 0, 0];
        let message = chain_from(ZERO, &[self.tx, self.keys[side], PLAIN, moves, PLAIN, vk, *instance, [1, nonce, self.slot, 0]]);
        if !sig_ok(&vk, nonce, &message, &signature) {
            return Err("the signature does not authorize this payment".into());
        }
        Ok(())
    }
}
