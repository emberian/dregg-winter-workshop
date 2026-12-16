//! The private opening stays with the operator. Only an authenticated
//! cumulative payment crosses to the independently funded host.
//! Both parties retain the expected tick separately to detect stale prefixes.
use super::{close, ReservationRequest, Result};
use dreggference_node::{
    bonsai_engine::meter::{WorkerJournal, WorkerMeter},
    receipt_pq::ReceiptPqKey,
};
use dreggference_wire::{
    mldsa44::{mldsa44_verify, MLDSA44_PK_LEN, MLDSA44_SIG_LEN},
    pool5_payword::{Pool5PayWordChannelTerms as Terms, ShieldedPayWordVerifier},
    receipt::sha256,
    tab_voucher::{TabTickFrame, TAB_TICK_WIRE_BYTES},
};
use std::{
    fs::OpenOptions,
    io::{Read, Write},
    os::unix::fs::{MetadataExt, OpenOptionsExt},
    path::Path,
};
use zeroize::Zeroizing;

type Word = [u8; 32];
const OPEN: &str = "claim.opening";
const MAGIC: &[u8; 8] = b"DRGEPAY1";
const DOMAIN: &[u8] = b"dreggference/operator/earned/v1";
const LEN: usize = MAGIC.len() + MLDSA44_PK_LEN + TAB_TICK_WIRE_BYTES + MLDSA44_SIG_LEN;

fn read(path: &Path, max: usize, private: bool) -> Result<Zeroizing<Vec<u8>>> {
    let file = OpenOptions::new()
        .read(true)
        .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
        .open(path)?;
    let meta = file.metadata()?;
    if !meta.is_file()
        || meta.len() > max as u64
        || (private && (meta.nlink() != 1 || meta.mode() & 0o077 != 0))
    {
        return Err("invalid operator payment record".into());
    }
    let mut bytes = Zeroizing::new(Vec::new());
    file.take(max as u64 + 1).read_to_end(&mut bytes)?;
    if bytes.len() as u64 != meta.len() {
        return Err("operator record changed during read".into());
    }
    Ok(bytes)
}

fn immutable(dir: &Path, name: &str, bytes: &[u8]) -> Result<()> {
    let path = dir.join(name);
    if path.try_exists()? {
        if read(&path, bytes.len(), true)?.as_slice() != bytes {
            return Err("conflicting retained operator record".into());
        }
        return Ok(());
    }
    close::retain(dir, name, bytes)
}

/// Call only after admission and buyer authentication, holding operator lock.
pub(super) fn retain(
    job_dir: &Path,
    r: &ReservationRequest,
    secret: &Word,
    salt: &[u8; 24],
) -> Result<()> {
    let mut record = Zeroizing::new(Vec::with_capacity(56 + ReservationRequest::MAX_LEN));
    record.extend_from_slice(secret);
    record.extend_from_slice(salt);
    record.extend_from_slice(&r.to_bytes()?);
    immutable(job_dir, OPEN, &record)
}

fn statement(leaf: Word, reservation: Word, wire: &[u8]) -> Word {
    // DTIK binds the scope and complete terms. The reservation pin additionally
    // commits to the original buyer job, acceptance window, award and provider.
    sha256(&[DOMAIN, MAGIC, &leaf, &reservation, wire])
}

fn encode(
    key: &ReceiptPqKey,
    leaf: Word,
    reservation: Word,
    frame: &TabTickFrame,
) -> Result<Vec<u8>> {
    let wire = frame.to_wire_bytes();
    let signature = key
        .sign_message(&statement(leaf, reservation, &wire), DOMAIN)
        .ok_or("operator payment signature failed")?;
    Ok([MAGIC.as_slice(), key.pk(), &wire, &signature].concat())
}

/// Write the sensitive signed frame on stdout. The worker snapshot is opened
/// in recovery-only mode; no model, buyer files or settlement authority needed.
pub(super) fn export(args: &[String]) -> Result<()> {
    let [_, root, leaf, tick] = args else {
        return Err("usage: --export-payment OPERATOR_DIR BASE58_LEAF EXPECTED_TICK".into());
    };
    let expected = tick.parse::<u32>()?;
    let leaf: Word = bs58::decode(leaf)
        .into_vec()?
        .try_into()
        .map_err(|_| "invalid funded leaf")?;
    let root = Path::new(root);
    let job = root.join("jobs").join(bs58::encode(leaf).into_string());
    let saved = read(&job.join(OPEN), 56 + ReservationRequest::MAX_LEN, true)?;
    let (opening, body) = saved.split_at_checked(56).ok_or("short operator opening")?;
    let secret: &Word = opening[..32].try_into()?;
    let salt = opening[32..].try_into()?;
    let r = ReservationRequest::from_bytes(body)?;
    let t = r.terms;
    t.registered_amount().map_err(|_| "invalid channel terms")?;
    let seed = read(&root.join("operator.key"), 32, true)?;
    let key = ReceiptPqKey::from_xi(seed.as_slice().try_into()?);
    if expected == 0
        || leaf != r.leaf
        || r.operator != key.pk_hash()
        || r.offer.attestation.pk != *key.pk()
    {
        return Err("wrong operator, leaf or payment tick".into());
    }
    let request = r.plan.request;
    let journal = job.join("worker");
    let mut meter = WorkerMeter::open(
        request.scope,
        leaf,
        request.asset,
        t.payee_owner_root,
        t.unit_price,
        t,
        secret,
        salt,
        WorkerJournal::Resume(&journal),
    )
    .map_err(|e| e.to_string())?;
    let frame = super::frontier::recover_for_export(
        &journal,
        &mut meter,
        t.payee_owner_root,
        t.unit_price,
        expected,
    )?;
    drop(meter);
    let envelope = Zeroizing::new(encode(&key, leaf, sha256(&[body]), &frame)?);
    std::io::stdout().lock().write_all(&envelope)?;
    Ok(())
}

pub(super) fn import(
    path: &Path,
    operator_pin: Word,
    scope: Word,
    leaf: Word,
    terms: Terms,
    tick: u32,
    reservation_pin: Word,
) -> Result<TabTickFrame> {
    let bytes = read(path, LEN, false)?;
    if bytes.len() != LEN || !bytes.starts_with(MAGIC) {
        return Err("invalid exported payment framing".into());
    }
    let (pk, rest) = bytes[MAGIC.len()..].split_at(MLDSA44_PK_LEN);
    let (wire, sig) = rest.split_at(TAB_TICK_WIRE_BYTES);
    if sha256(&[pk]) != operator_pin
        || !mldsa44_verify(pk, &statement(leaf, reservation_pin, wire), DOMAIN, sig)
    {
        return Err("exported payment differs from selected operator or reservation".into());
    }
    terms
        .registered_amount()
        .map_err(|_| "invalid funded terms")?;
    let mut verifier = ShieldedPayWordVerifier::new(terms, scope, terms.max_ticks as u32)
        .map_err(|_| "invalid payment terms")?;
    verifier
        .verify_wire_tick(wire)
        .map_err(|_| "payment differs from funded channel")?;
    let frame = TabTickFrame::from_wire_bytes(wire).map_err(|_| "bad cumulative payment")?;
    if frame.tick != tick {
        return Err("exported payment differs from retained tick".into());
    }
    Ok(frame)
}

/// Lock the claim to one payment across retries and proof-root renewals.
/// The exit host retains a digest, never a second copy of the preimage.
pub(super) fn bind_claim(exit: &Path, frame: &TabTickFrame) -> Result<()> {
    immutable(
        exit,
        "payment.pin",
        &sha256(&[DOMAIN, &frame.to_wire_bytes()]),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use dreggference_wire::pool5_payword::ShieldedPayWordPayer;
    use std::fs;

    #[test]
    fn signed_export_still_requires_the_actual_channel_and_payment() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let path = dir.path().join("payment");
        let key = ReceiptPqKey::from_xi(&[91; 32]);
        let operator = key.pk_hash();
        let scope = [3; 32];
        let reservation = [4; 32];
        let mut payer = ShieldedPayWordPayer::new([5; 32], scope, 4, 3, 500, [6; 32], [7; 32])
            .map_err(|e| format!("{e:?}"))?;
        let terms = *payer.terms();
        let leaf = terms
            .channel_note([9; 32], 12, &[8; 32], [10; 24])
            .commitment();
        let first = payer.issue_tick(1).map_err(|e| format!("{e:?}"))?;
        let paid = payer.issue_tick(2).map_err(|e| format!("{e:?}"))?;
        let bytes = encode(&key, leaf, reservation, &paid)?;
        let load = || import(&path, operator, scope, leaf, terms, 2, reservation);
        fs::write(&path, &bytes)?;
        assert!(load()? == paid);
        assert!(import(&path, [22; 32], scope, leaf, terms, 2, reservation).is_err());
        assert!(import(&path, operator, [23; 32], leaf, terms, 2, reservation).is_err());
        assert!(import(&path, operator, scope, [24; 32], terms, 2, reservation).is_err());
        assert!(import(&path, operator, scope, leaf, terms, 2, [25; 32]).is_err());
        assert!(import(
            &path,
            operator,
            scope,
            leaf,
            Terms {
                unit_price: 4,
                ..terms
            },
            2,
            reservation
        )
        .is_err());
        // Even the correct operator cannot authenticate an unearned preimage.
        let mut invalid = paid;
        invalid.preimage[0] ^= 1;
        fs::write(&path, encode(&key, leaf, reservation, &invalid)?)?;
        assert!(load().is_err());
        fs::write(&path, encode(&key, leaf, reservation, &first)?)?;
        assert!(load().is_err());
        fs::write(&path, &bytes[..LEN - 1])?;
        assert!(load().is_err());
        fs::write(&path, [bytes.as_slice(), &[0]].concat())?;
        assert!(load().is_err());
        bind_claim(dir.path(), &paid)?;
        bind_claim(dir.path(), &paid)?;
        assert!(bind_claim(dir.path(), &first).is_err());
        bind_claim(dir.path(), &paid)?;
        Ok(())
    }
}
