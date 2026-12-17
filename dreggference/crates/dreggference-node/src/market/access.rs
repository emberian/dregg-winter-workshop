//! The tender commits to an ephemeral buyer signing key and nonce. A public
//! reservation alone cannot open a second session to recover a pending answer.
//! Keep the key next to the protected buyer head, outside the shared order.
//! Local users with access to that key can exercise the same right.
use super::{
    recovery,
    transport::{recv, send},
    ReservationRequest, Result,
};
use dreggference_node::receipt_pq::ReceiptPqKey;
use dreggference_sdk::dreggfi_router::draw_os_bytes;
use dreggference_wire::{
    mldsa44::{mldsa44_verify, MLDSA44_PK_LEN, MLDSA44_SIG_LEN},
    receipt::sha256,
};
use std::{
    fs::{File, OpenOptions},
    io::{Read, Write},
    os::unix::fs::{MetadataExt, OpenOptionsExt},
    path::{Path, PathBuf},
};
use zeroize::Zeroizing;

type Word = [u8; 32];
const KEY_MAGIC: &[u8; 8] = b"DRGBUY01";
const JOB: &[u8] = b"dreggference/local-buyer/job/v1";
const ACCESS: &[u8] = b"dreggference/local-buyer/access/v1";
const PROOF_SIZE: usize = 32 + MLDSA44_PK_LEN + MLDSA44_SIG_LEN;
const CHALLENGE: u8 = 5;
const PROOF: u8 = 6;
const ACCEPT: u8 = 7;

fn key_path(dir: &Path) -> PathBuf {
    let mut path = recovery::head(dir).into_os_string();
    path.push(".buyer-key");
    PathBuf::from(path)
}

fn job_id(pk_hash: Word, nonce: &Word) -> Word {
    sha256(&[JOB, &pk_hash, nonce])
}

/// A quote needs a stable tender ID even when the buyer declines every bid.
/// Only persist the signing material once the buyer commits to an order.
pub(super) struct PendingKey {
    pub(super) owner: ReceiptPqKey,
    seed: Zeroizing<Word>,
    nonce: Word,
    id: Word,
}

impl PendingKey {
    pub(super) fn new() -> Result<Self> {
        let seed =
            Zeroizing::new(draw_os_bytes::<32>().map_err(|_| "buyer key entropy unavailable")?);
        let mut owner_seed =
            Zeroizing::new(draw_os_bytes::<32>().map_err(|_| "buyer mandate entropy unavailable")?);
        let owner = ReceiptPqKey::from_xi(&owner_seed);
        owner_seed.fill(0);
        let nonce = owner.pk_hash();
        let id = job_id(ReceiptPqKey::from_xi(&seed).pk_hash(), &nonce);
        Ok(Self {
            seed,
            nonce,
            id,
            owner,
        })
    }

    pub(super) fn delegate(&self) -> ReceiptPqKey {
        ReceiptPqKey::from_xi(&self.seed)
    }
    pub(super) fn id(&self) -> Word {
        self.id
    }

    pub(super) fn persist(self, dir: &Path) -> Result<()> {
        let path = key_path(dir);
        let parent = path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        let mut temp = tempfile::NamedTempFile::new_in(parent)?;
        temp.write_all(KEY_MAGIC)?;
        temp.write_all(&self.seed[..])?;
        temp.write_all(&self.nonce)?;
        temp.as_file().sync_all()?;
        temp.persist_noclobber(&path)?;
        File::open(parent)?.sync_all()?;
        Ok(())
    }
}

#[cfg(test)]
pub(super) fn create(dir: &Path) -> Result<Word> {
    let pending = PendingKey::new()?;
    let id = pending.id();
    pending.persist(dir)?;
    Ok(id)
}

pub(super) fn signer(dir: &Path, id: Word) -> Result<(ReceiptPqKey, Word)> {
    let mut file = OpenOptions::new()
        .read(true)
        .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
        .open(key_path(dir))?;
    let meta = file.metadata()?;
    if !meta.is_file() || meta.mode() & 0o077 != 0 || meta.nlink() != 1 || meta.len() != 72 {
        return Err("expected one private buyer key record".into());
    }
    let mut magic = [0; 8];
    file.read_exact(&mut magic)?;
    if &magic != KEY_MAGIC {
        return Err("unknown buyer key record".into());
    }
    let mut seed = Zeroizing::new([0u8; 32]);
    let mut nonce = [0; 32];
    file.read_exact(&mut seed[..])?;
    file.read_exact(&mut nonce)?;
    let key = ReceiptPqKey::from_xi(&seed);
    if job_id(key.pk_hash(), &nonce) != id {
        return Err("buyer key belongs to another order".into());
    }
    Ok((key, nonce))
}

#[cfg(test)]
pub(super) fn check(dir: &Path, id: Word) -> Result<()> {
    signer(dir, id).map(|_| ())
}

// Both participants derive the statement from their checked reservation
// and the operator-authenticated lease transcript, including the buyer nonce.
// The provider contributes only a fresh, fixed-length challenge.
fn statement(r: &ReservationRequest, session: Word, challenge: &Word) -> Result<Word> {
    if challenge == &[0; 32] {
        return Err("empty operator challenge".into());
    }
    let reservation = r.to_bytes()?;
    Ok(sha256(&[
        ACCESS,
        &session,
        challenge,
        &sha256(&[&reservation]),
    ]))
}

pub(super) fn answer(
    dir: &Path,
    r: &ReservationRequest,
    session: Word,
    challenge: &Word,
) -> Result<Vec<u8>> {
    let (key, nonce) = signer(dir, r.plan.request.id)?;
    let digest = statement(r, session, challenge)?;
    let signature = key
        .sign_message(&digest, ACCESS)
        .ok_or("buyer signing failed")?;
    Ok([nonce.as_slice(), key.pk().as_slice(), signature.as_slice()].concat())
}

pub(super) fn verify(
    r: &ReservationRequest,
    session: Word,
    challenge: &Word,
    proof: &[u8],
) -> Result<()> {
    if proof.len() != PROOF_SIZE {
        return Err("invalid buyer proof size".into());
    }
    let (nonce, rest) = proof.split_at(32);
    let (pk, signature) = rest.split_at(MLDSA44_PK_LEN);
    if job_id(sha256(&[pk]), nonce.try_into()?) != r.plan.request.id
        || !mldsa44_verify(pk, &statement(r, session, challenge)?, ACCESS, signature)
    {
        return Err("buyer did not authenticate the selected order".into());
    }
    Ok(())
}

/// Buyer side. Invoke only after verifying the operator's signed response.
pub(super) fn authenticate(
    stream: &mut (impl Read + Write),
    dir: &Path,
    r: &ReservationRequest,
    session: Word,
) -> Result<()> {
    let (tag, raw) = recv(stream, 32)?;
    if tag != CHALLENGE {
        return Err("expected operator challenge".into());
    }
    let challenge: Word = raw
        .try_into()
        .map_err(|_| "wrong operator challenge size")?;
    send(stream, PROOF, &answer(dir, r, session, &challenge)?)?;
    let (tag, _) = recv(stream, 0)?;
    if tag != ACCEPT {
        return Err("buyer authentication not accepted".into());
    }
    Ok(())
}

/// Operator side. Do not accept prompt bytes or expose the worker journal
/// until the holder answers this connection's fresh challenge.
#[cfg(test)]
pub(super) fn authorize(
    stream: &mut (impl Read + Write),
    r: &ReservationRequest,
    session: Word,
) -> Result<()> {
    authorize_then(stream, r, session, || Ok(()))
}

/// The client releases its prompt upon ACCEPT. Only send that frame
/// after both authentication and durable capacity activation succeed.
pub(super) fn authorize_then(
    stream: &mut (impl Read + Write),
    r: &ReservationRequest,
    session: Word,
    activate: impl FnOnce() -> std::result::Result<(), String>,
) -> Result<()> {
    let challenge = draw_os_bytes::<32>().map_err(|_| "operator challenge entropy unavailable")?;
    send(stream, CHALLENGE, &challenge)?;
    let (tag, proof) = recv(stream, PROOF_SIZE)?;
    if tag != PROOF {
        return Err("expected buyer proof".into());
    }
    verify(r, session, &challenge, &proof)?;
    activate()?;
    send(stream, ACCEPT, &[])?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::super::prompt_tests::order;
    use super::*;
    use std::os::unix::net::UnixStream;

    #[test]
    fn declined_quote_leaves_no_key_and_committed_tender_keeps_its_id() {
        let root = tempfile::tempdir().unwrap();
        let dir = root.path().join("job");
        let rejected = PendingKey::new().unwrap();
        let declined_id = rejected.id();
        drop(rejected);
        let chosen = PendingKey::new().unwrap();
        let approved_id = chosen.id();
        assert_ne!(approved_id, declined_id);
        assert!(std::fs::read_dir(root.path()).unwrap().next().is_none());
        assert!(!key_path(&dir).exists());
        chosen.persist(&dir).unwrap();
        check(&dir, approved_id).unwrap();
        assert!(check(&dir, declined_id).is_err());
        assert!(PendingKey::new().unwrap().persist(&dir).is_err());
        check(&dir, approved_id).unwrap();
    }

    #[test]
    fn retained_key_opens_only_its_original_job() {
        let root = tempfile::tempdir().unwrap();
        let a = root.path().join("first");
        let b = root.path().join("second");
        let (alice, _, _, _) = order(&a, [42; 32]);
        let (bob, _, _, _) = order(&b, [44; 32]);
        let session = [1; 32];
        let challenge = [2; 32];
        let proof = answer(&a, &alice, session, &challenge).unwrap();
        verify(&alice, session, &challenge, &proof).unwrap();
        assert!(create(&a).is_err());
        check(&a, alice.plan.request.id).unwrap();
        assert!(check(&b, alice.plan.request.id).is_err());
        assert!(answer(&b, &alice, session, &challenge).is_err());
        assert!(verify(&bob, session, &challenge, &proof).is_err());
        assert!(verify(&alice, [3; 32], &challenge, &proof).is_err());
        assert!(verify(&alice, session, &[4; 32], &proof).is_err());
        let mut changed = alice.clone();
        changed.leaf[0] ^= 1;
        assert!(verify(&changed, session, &challenge, &proof).is_err());
        changed = alice.clone();
        changed.terms.pay_root[0] ^= 1;
        assert!(verify(&changed, session, &challenge, &proof).is_err());
        assert!(verify(&alice, session, &challenge, &proof[1..]).is_err());
        let mut invalid = proof;
        invalid[PROOF_SIZE - 1] ^= 1;
        assert!(verify(&alice, session, &challenge, &invalid).is_err());
    }

    #[test]
    fn authenticated_buyer_waits_for_durable_activation() {
        let root = tempfile::tempdir().unwrap();
        let dir = root.path().join("job");
        let (r, _, _, _) = order(&dir, [42; 32]);
        let session = [5; 32];
        let (mut buyer, mut server) = UnixStream::pair().unwrap();
        let retained = r.clone();
        let peer = std::thread::spawn(move || {
            authorize_then(&mut server, &retained, session, || {
                Err("reservation unavailable".to_string())
            })
            .unwrap_err()
            .to_string()
        });
        assert!(authenticate(&mut buyer, &dir, &r, session).is_err());
        assert_eq!(peer.join().unwrap(), "reservation unavailable");
    }

    #[test]
    fn copied_proof_fails_on_a_fresh_connection_even_with_same_session() {
        let root = tempfile::tempdir().unwrap();
        let dir = root.path().join("job");
        let (r, _, _, _) = order(&dir, [42; 32]);
        let session = [5; 32];
        let mut saved = None;
        for replay in [false, true] {
            let (mut client, mut server) = UnixStream::pair().unwrap();
            let retained = r.clone();
            let peer =
                std::thread::spawn(move || authorize(&mut server, &retained, session).is_ok());
            let (tag, nonce) = recv(&mut client, 32).unwrap();
            assert_eq!(tag, CHALLENGE);
            let proof = saved.get_or_insert_with(|| {
                answer(&dir, &r, session, &nonce.try_into().unwrap()).unwrap()
            });
            send(&mut client, PROOF, proof).unwrap();
            if replay {
                assert!(recv(&mut client, 0).is_err());
            } else {
                assert_eq!(recv(&mut client, 0).unwrap().0, ACCEPT);
            }
            assert_eq!(peer.join().unwrap(), !replay);
        }
    }
}
