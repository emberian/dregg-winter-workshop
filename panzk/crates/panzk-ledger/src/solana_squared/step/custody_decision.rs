// SPDX-License-Identifier: AGPL-3.0-or-later
//! Candidate Answer for an already decoded registration. This creates
//! witness data, never permission to mutate a live account. The caller still
//! has to prove the upload opening and the transaction under the bound key.

use super::*;
use super::answered::{DirectoryOpening, advance};
use crate::verifier_machine::Descriptor;
use crate::mldsa44_book::{Refusal44, refusal44};
use crate::solana_squared::oblivious_directory_account::{
    Action, Directory, Judge, Mode, No, NotarylessJudge, ReceiptRoster, Refusal, Registration,
    GLOBAL_REGISTER_CONTEXT, RECEIPT_SIGN_CONTEXT, SPUB_REGISTER_CONTEXT, SSEC_REGISTER_CONTEXT,
};
use crate::solana_squared::step::closing::directory::{
    DirectoryMeta, Frame, Pins, Request, authority_root, dir_authority,
};
use dreggference_wire::mldsa44::{MLDSA44_PK_LEN, MLDSA44_SIG_LEN};

#[derive(Debug)]
pub enum BadCertificate {
    Encoding,
    Locator,
    Primary(Refusal44),
    Seat { index: usize, failure: Refusal44 },
}

#[derive(Debug)]
pub enum Reason {
    WrongAsset,
    WrongAmount,
    LeaseTerm,
    SequenceFull,
    Registration(Refusal),
    Certificate(BadCertificate),
}

/// An invalid locator or receipt must be exhibited. Unsupported proof shapes
/// and missing pinned keys are errors of the prover, never answers.
fn bad_certificate(
    judge: &NotarylessJudge, d: &Directory, r: &Registration, bytes: &[u8],
) -> Option<BadCertificate> {
    use BadCertificate::*;
    let top = d.toprf_key();
    if judge.certifies(top, r, bytes) || r.mode == Mode::WebAttested {
        return None;
    }
    let Some((&mode, rest)) = bytes.split_first() else { return Some(Encoding) };
    let Some((pk, rest)) = rest.split_at_checked(MLDSA44_PK_LEN) else { return Some(Encoding) };
    let Some((sig, extra)) = rest.split_at_checked(MLDSA44_SIG_LEN) else { return Some(Encoding) };
    if mode != r.mode as u8 {
        return Some(Encoding);
    }
    let stmt = r.statement(&judge.home(), top);
    let ctx = match r.mode {
        Mode::ScopedSecret => {
            if !extra.is_empty() { return Some(Encoding); }
            if NotarylessJudge::scoped_secret_key(pk) != r.name_key { return Some(Locator); }
            SSEC_REGISTER_CONTEXT
        }
        Mode::ScopedPublic => {
            let Ok(path) = extra.try_into() else { return Some(Encoding) };
            let pin = oblivious_naming::principal_pin(pk);
            if NotarylessJudge::scoped_public_key(&pin, path) != r.name_key { return Some(Locator); }
            SPUB_REGISTER_CONTEXT
        }
        Mode::GlobalHandle => GLOBAL_REGISTER_CONTEXT,
        Mode::WebAttested => return None,
    };
    if let Some(failure) = refusal44(pk, &stmt, ctx, sig) {
        return Some(Primary(failure));
    }
    if r.mode != Mode::GlobalHandle || !judge.roster().is_valid() {
        return None;
    }
    let roster = judge.roster();
    let Some((mask, digest, replies)) = ReceiptRoster::parse_cert(extra) else { return Some(Encoding) };
    if mask >> roster.keys.len() != 0 || mask.count_ones() < u32::from(roster.threshold)
        || replies.len() != mask.count_ones() as usize * MLDSA44_SIG_LEN
    {
        return Some(Encoding);
    }
    let msg = ReceiptRoster::receipt_message(top, mask, &r.name_key, pk, &digest);
    let named = roster.keys.iter().enumerate().filter(|(i, _)| mask & (1 << i) != 0);
    for ((index, key), reply) in named.zip(replies.chunks_exact(MLDSA44_SIG_LEN)) {
        if let Some(failure) = refusal44(key, &msg, RECEIPT_SIGN_CONTEXT, reply) {
            return Some(Seat { index, failure });
        }
    }
    None
}

/// Header for the non-deployed outer receiver. The descriptor in the
/// request must be the pin compiled into that book. Constructing the
/// header grants no authority to accept the claim.
pub struct Receiver {
    request: Request,
    words: [u64; 20],
}

impl Receiver {
    pub fn request(&self) -> Request {
        self.request
    }

    /// Supply the transparent verifier with the actual child streams.
    /// The outer verifier checks the compiled pin and the full request
    /// again. No native success flag is carried into its arena.
    pub fn arena(&self, descriptor: &Descriptor, proof: &LastWireProof) -> Result<Vec<u64>, StepError> {
        let st = &proof.statement;
        if descriptor.digest() != self.request.descriptor || st.args != self.request.config
            || st.pre_root != self.request.pre || st.settled_root != self.request.post
            || st.outcome != SemOutcome::Ok
        {
            return Err(StepError::Shape("mismatched answer receipt"));
        }
        proof.verify()?;
        let mut arena = self.words.to_vec();
        arena[0] = descriptor.append_main_block(&mut arena, &proof.streams()?)?;
        Ok(arena)
    }
}

pub struct Answer {
    pub directory: Directory,
    pub meta: DirectoryMeta,
    pub frame: Frame,
    pub refusal: Option<Reason>,
    pub exit: Option<ExitV3>,
}

impl Answer {
    pub fn opening(&self) -> DirectoryOpening<'_> {
        DirectoryOpening { directory: &self.directory, meta: self.meta, frame: self.frame }
    }

    /// Build the directory leg for a native escrow. Its salt commits to
    /// the exact inbox prefix. The ledger still needs an authorization for
    /// this claim. A token return belongs to the token crossing lane.
    pub fn transaction(&self) -> Result<Transaction, StepError> {
        let mut tx = Transaction { salt: self.meta.mail_root, ..Transaction::default() };
        let amount = match &self.exit {
            None => 0,
            Some(x) => {
                if x.mint != [0; 32] || x.amount >= LIMIT {
                    return Err(StepError::Shape("not a native answer"));
                }
                let crossing = Crossing::value(key(&x.recipient), x.amount);
                if leaf_of(&crossing) != *x {
                    return Err(StepError::Shape("the exit would pay a different recipient"));
                }
                tx.exits.push(crossing);
                x.amount
            }
        };
        tx.legs.push(StepLeg {
            key: key(&oblivious_naming::ledger::ACCOUNT), commitment: self.frame.commitment(),
            moves: Moves::lamports(-(amount as i64)), auth: Auth::Claimed,
        });
        Ok(tx)
    }

    /// Bind the child to the directory immediately before the leg. The
    /// independently pinned receiver descriptor is never read from a proof.
    /// This is the heap and request of Lean DirectoryAnswer.receiverM.
    pub fn receiver(&self, batch: &Batch, claim: &Claim, pin: Root) -> Result<Receiver, StepError> {
        let tx = self.transaction()?;
        let leg = &tx.legs[0];
        let ledger = batch.ledger();
        let held = ledger.get(&leg.key).and_then(|a| a.as_vk()).ok_or(StepError::Refused)?;
        let pre = narrow(&held.commitment).ok_or(StepError::Refused)?;
        if pin == ZERO || *claim != (Claim::Leg {
            tx: tx.digest(), key: leg.key, commitment: leg.commitment, moves: leg.moves.clone(),
            before: pre, vk: narrow(&held.vk).ok_or(StepError::Refused)?, nonce: held.nonce, slot: ledger.slot,
        }) {
            return Err(StepError::Shape("answer does not match the claimed directory leg"));
        }
        let (to, amount) = tx.exits.first().map_or((ZERO, 0), |x| (x.to, x.n));
        let instance = *batch.instance();
        let at = [held.nonce, ledger.slot, amount, u64::from_le_bytes(*b"SSQANSR1")];
        let request = Request {
            descriptor: pin, config: self.frame.config,
            pre: chain_from(pre, &[instance, tx.salt, to, at]), post: leg.commitment,
        };
        let mut words = [0; 20];
        words[..4].copy_from_slice(&[0, amount, held.nonce, ledger.slot]);
        words[4..].copy_from_slice([leg.commitment, instance, tx.salt, to].as_flattened());
        Ok(Receiver { request, words })
    }

    /// The price, completion slot and receipt keys come from the verified
    /// frame and directory. The item and certificate are the decoded input,
    /// never an asserted verdict. See Lean `DirectoryAnswer.answer`.
    pub fn decoded(
        before: DirectoryOpening<'_>, pins: Pins, credential: Root, judge: &NotarylessJudge,
        record: &InboxRecordV3, item: &Registration, certificate: &[u8],
    ) -> Result<Self, StepError> {
        let d = before.directory;
        let lease = judge.lease_policy();
        let authority = dir_authority(d.toprf_key(), &judge.home(), lease, judge.roster());
        if pins.authority != authority_root(authority, credential) || before.frame.config != pins.config()
            || before.frame.directory != Frame::directory_leaf(d, before.meta.commitment())
            || record.l2_recipient != oblivious_naming::ledger::ACCOUNT
        {
            return Err(StepError::Refused);
        }
        if item.mode == Mode::WebAttested {
            return Err(StepError::Shape("web registration requires the web receiver"));
        }
        let global = item.mode == Mode::GlobalHandle;
        let price = if global { lease.price } else { 0 };
        let mut directory = d.clone();
        let refusal = if record.mint != [0; 32] {
            Some(Reason::WrongAsset)
        } else if record.amount != price {
            Some(Reason::WrongAmount)
        } else {
            let action = Action::Register(item.clone(), certificate.to_vec(), global);
            match directory.step(judge, &action) {
                Ok(None) => None,
                Err(No::LeaseTermOrPay) => Some(Reason::LeaseTerm),
                Err(No::Seq { .. }) => Some(Reason::SequenceFull),
                Err(No::Refused(Refusal::Proof)) => {
                    let witness = bad_certificate(judge, d, item, certificate)
                        .ok_or(StepError::Shape("no witness for a bad certificate"))?;
                    Some(Reason::Certificate(witness))
                }
                Err(No::Refused(why)) => Some(Reason::Registration(why)),
                _ => return Err(StepError::Refused),
            }
        };
        let exit = (record.amount != 0).then(|| ExitV3 {
            mint: record.mint, amount: record.amount,
            decimals: if record.mint == [0; 32] { 0 } else { u64::from(record.decimals) },
            recipient: if refusal.is_some() { record.refund_to } else { bytes(&lease.treasury) },
            call_hash: [0; 32],
        });
        let count = before.meta.mail_count.checked_add(1).ok_or(StepError::Refused)?;
        let root = advance(before.meta.mail_root, std::slice::from_ref(record));
        let meta = DirectoryMeta::of_directory(&directory, count, root, before.meta.v2_chain);
        let frame = Frame { directory: Frame::directory_leaf(&directory, meta.commitment()), ..before.frame };
        Ok(Self { directory, meta, frame, refusal, exit })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::solana_squared::oblivious_directory_account::{LeasePolicy, FORCE_WINDOW, RECEIPT_CERT_MAGIC};
    use dsig_mldsa::fips204::{MlDsaLevel, ml_dsa_keygen_from_seed, ml_dsa_sign_deterministic};

    /// Drive the custody VM with the decoded decision. Only this test
    /// fixture has a signing key. The deployed directory requires its bound
    /// child, so an unshown claim must still fail Closed::new.
    fn settle(before: DirectoryOpening<'_>, r: &InboxRecordV3, answer: &Answer, seed: u8) -> SettleStatementV3 {
        use crate::solana_squared::step::account;
        let dir = key(&r.l2_recipient);
        let signer = Keys::new([seed; 32]);
        let ledger = Ledger::genesis(vec![(dir, account(&signer.vk(), &before.frame.commitment()))], &[]).unwrap();
        let vault = [0x77; 32];
        let instance = opening(&vault, [0x4b; 50]);
        let mut batch = Batch::new(instance.instance(), &ledger);
        batch.deposit_back(dir, r.amount, key(&r.refund_to)).unwrap();
        let mut tx = answer.transaction().unwrap();
        let mut unshown = batch.clone();
        unshown.transaction(&tx).unwrap();
        let claim = &unshown.claims()[0];
        let receiver = answer.receiver(&batch, claim, [1; 4]).unwrap();
        assert_eq!(receiver.request().post, answer.frame.commitment());
        assert_eq!(receiver.words[1], r.amount);
        assert_eq!(receiver.words[16..], tx.exits[0].to);
        assert!(answer.receiver(&batch, claim, ZERO).is_err());
        let mut changed = claim.clone();
        let Claim::Leg { moves, .. } = &mut changed else { unreachable!() };
        *moves = Moves::lamports(0);
        assert!(answer.receiver(&batch, &changed, [1; 4]).is_err());
        assert!(Closed::new(unshown, instance, &[]).is_err());
        let leg = &tx.legs[0];
        let signed = batch.leg_digest(&tx.digest(), &dir, &leg.commitment, &leg.moves).unwrap();
        let mut redirected = tx.clone();
        redirected.exits[0].to = [0x99; 4];
        assert_ne!(signed, batch.leg_digest(&redirected.digest(), &dir, &leg.commitment, &leg.moves).unwrap());
        tx.legs[0].auth = Auth::Signed(signer.sign(0, &signed).unwrap());
        batch.transaction(&tx).unwrap();
        let closed = Closed::new(batch, instance, &[]).unwrap();
        let custody = Custody::new(closed, vault, vec![r.clone()], [0; 32], r.posted_slot).unwrap();
        let arena = custody.answered_arena(&ledger, before, answer.opening()).unwrap();
        super::super::answered::run(&custody, arena).unwrap();
        let s = custody.statement();
        assert_eq!(s.proved_committee_root, [0; 32]);
        assert_eq!(s.exits_sol_total, r.amount);
        let leaf = answer.exit.as_ref().unwrap();
        assert_eq!(s.exits_merkle_root, vault::exit_v3_root(&HostKeccak256, &vault, std::slice::from_ref(leaf)));
        s
    }

    #[test]
    fn a_paid_name_and_a_bad_named_seat_have_different_exits() {
        let make = |byte| ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[byte; 32]);
        let [(p0, s0), (p1, _), (p2, s2), (pk, owner)] = [10, 11, 12, 13].map(make);
        let (home, top, credential) = ([8; 50], [9; 50], [10; 4]);
        let lease = LeasePolicy { treasury: [11; 4], price: 1_000_000, max_term: 99, grace_slots: 3 };
        let roster = ReceiptRoster::new(2, vec![p0, p1, p2]).unwrap();
        let authority = authority_root(dir_authority(&top, &home, lease, &roster), credential);
        let pins = Pins { authority, edit: [12; 4], gate: [13; 4], studio: [14; 4] };
        let judge = NotarylessJudge::with_lease_and_roster(home, lease, roster);
        let d = Directory::genesis(top, FORCE_WINDOW);
        let meta = DirectoryMeta::of_directory(&d, 0, ZERO, ZERO);
        let frame = Frame { directory: Frame::directory_leaf(&d, meta.commitment()), studio: ZERO, doors: ZERO, config: pins.config() };
        let before = DirectoryOpening { directory: &d, meta, frame };
        let reg = Registration {
            name_key: [26; 50], mode: Mode::GlobalHandle, owner_pin: oblivious_naming::principal_pin(&pk),
            ciphertext_digest: [15; 32], blob_digest: [16; 32], lease_expiry: 88, fee_nullifier: [18; 32],
        };
        let primary = ml_dsa_sign_deterministic(&owner, &reg.statement(&home, &top), GLOBAL_REGISTER_CONTEXT).unwrap();
        let (mask, digest) = (5u16, [0x37; 32]);
        let msg = ReceiptRoster::receipt_message(&top, mask, &reg.name_key, &pk, &digest);
        let mut receipt = RECEIPT_CERT_MAGIC.to_vec();
        receipt.extend(mask.to_le_bytes());
        receipt.extend(digest);
        for seat in [&s0, &s2] {
            receipt.extend(ml_dsa_sign_deterministic(seat, &msg, RECEIPT_SIGN_CONTEXT).unwrap());
        }
        let certificate = NotarylessJudge::encode_global_handle_parts(&pk, &primary, &receipt);
        let r = InboxRecordV3 {
            seq: 0, posted_slot: 9, mint: [0; 32], amount: lease.price, refund_to: [27; 32],
            l2_recipient: oblivious_naming::ledger::ACCOUNT, kind: vault::INBOX_KIND_DEPOSIT,
            decimals: 0, payload_hash: [28; 32], chain: [0; 32],
        };
        let answer = |opening, rec: &InboxRecordV3, cert: &[u8]|
            Answer::decoded(opening, pins, credential, &judge, rec, &reg, cert).unwrap();
        let bought = answer(before, &r, &certificate);
        assert!(bought.refusal.is_none());
        assert_eq!(bought.directory.entry(&reg.name_key).unwrap().owner_pin, reg.owner_pin);
        assert_eq!(bought.exit.as_ref().unwrap().recipient, bytes(&lease.treasury));
        assert_eq!(bought.exit.as_ref().unwrap().amount, lease.price);
        assert!(bad_certificate(&judge, &d, &reg, &certificate).is_none());
        let good_settlement = settle(before, &r, &bought, 0x42);
        let replay = answer(bought.opening(), &InboxRecordV3 { seq: 1, ..r.clone() }, &certificate);
        assert!(matches!(replay.refusal, Some(Reason::Registration(Refusal::KeyTaken))));
        assert_eq!(replay.exit.as_ref().unwrap().recipient, r.refund_to);
        assert_eq!(replay.directory.len(), 1);

        let mut wrong = certificate.clone();
        let last = wrong.len() - MLDSA44_SIG_LEN;
        wrong[last] ^= 1;
        let bad = answer(before, &r, &wrong);
        assert!(matches!(bad.refusal, Some(Reason::Certificate(BadCertificate::Seat {
            index: 2, failure: Refusal44::Challenge { .. },
        }))));
        assert_eq!(bad.directory.commitment(), d.commitment());
        let returned = settle(before, &r, &bad, 0x43);
        assert_ne!(good_settlement.exits_merkle_root, returned.exits_merkle_root);
        let refund = bad.exit.unwrap();
        assert_eq!((refund.amount, refund.recipient), (r.amount, r.refund_to));
        let short = answer(before, &InboxRecordV3 { amount: r.amount - 1, ..r.clone() }, &certificate);
        assert!(matches!(short.refusal, Some(Reason::WrongAmount)));
        assert_eq!(short.exit.unwrap().amount, r.amount - 1);
        assert!(Answer::decoded(before, pins, ZERO, &judge, &r, &reg, &certificate).is_err());
    }
}
