//! The operator can prove directly from its retained channel and paid worker,
//! or separately export a signed cumulative payment to the funded host.
//! Both parties retain the expected tick separately to detect stale prefixes.
use super::{close, codec, escrow, LiveLease, ReservationRequest, Result, WorkerPin, quote};
use dreggference_node::{
    bonsai_engine::meter::{WorkerJournal, WorkerMeter},
    receipt_pq::ReceiptPqKey,
};
use dreggference_wire::dregg_id::ed448::Ed448SigningKey;
use dreggference_sdk::dreggfi_router::{ChainShieldedPool, WalletPublicDescriptor};
use dreggference_wire::{
    mldsa44::{mldsa44_verify, MLDSA44_PK_LEN, MLDSA44_SIG_LEN},
    pool5::{pool5_nullifier, POOL5_QUAD_DEPTH},
    pool5_payword::{Pool5PayWordChannelTerms as Terms, ShieldedPayWordVerifier},
    pool_spend::QuadStep,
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

mod encrypted;
pub(super) use encrypted::{encrypted_job, recover_encrypted};

type Word = [u8; 32];
const LEAF_LIMIT: u32 = 1 << (2 * POOL5_QUAD_DEPTH);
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
    let paid = recover(Path::new(root), leaf, expected)?;
    let envelope = Zeroizing::new(encode(&paid.key, leaf, paid.reservation, &paid.frame)?);
    drop(paid);
    std::io::stdout().lock().write_all(&envelope)?;
    Ok(())
}

// Keep the source of the verified payment locked through publication.
// A registered worker has a meter journal. An R1 signer has a per-lease
// voucher mailbox under its exclusive signer-directory lock.
enum Source {
    Registered {
        _meter: Box<WorkerMeter>,
    },
    Encrypted {
        _signer: std::fs::File,
        wallet: Zeroizing<Word>,
        job: std::path::PathBuf,
        funding: Word,
        index: u32,
    },
}

pub(super) struct Payment {
    request: ReservationRequest,
    reservation: Word,
    frame: TabTickFrame,
    key: ReceiptPqKey,
    cache_key: Zeroizing<Word>,
    secret: Zeroizing<Word>,
    salt: Zeroizing<[u8; 24]>,
    source: Source,
}

/// The operator's `Ed448` seed: `worker.key` of its offer directory
/// (`DREGG_OPERATOR_OFFER`), which also signs its bids and receipts.
pub(super) fn operator_seed() -> Result<Zeroizing<[u8; 57]>> {
    let dir = std::env::var_os("DREGG_OPERATOR_OFFER")
        .ok_or("set DREGG_OPERATOR_OFFER to the operator's offer directory")?;
    let seed = read(&Path::new(&dir).join("worker.key"), 57, true)?;
    Ok(Zeroizing::new(
        seed.as_slice()
            .try_into()
            .map_err(|_| "worker.key is not a 57-byte Ed448 seed")?,
    ))
}

pub(super) fn recover(root: &Path, leaf: Word, expected: u32) -> Result<Payment> {
    let job = root.join("jobs").join(bs58::encode(leaf).into_string());
    let saved = read(&job.join(OPEN), 56 + ReservationRequest::MAX_LEN, true)?;
    let (opening, body) = saved.split_at_checked(56).ok_or("short operator opening")?;
    let secret: &Word = opening[..32].try_into()?;
    let salt = opening[32..].try_into()?;
    let r = ReservationRequest::from_bytes(body)?;
    let t = r.terms;
    t.registered_amount().map_err(|_| "invalid channel terms")?;
    let seed = operator_seed()?;
    let key = ReceiptPqKey::from_ed448(&Ed448SigningKey::from_seed(*seed));
    if expected == 0
        || leaf != r.leaf
        || r.operator != key.pk_hash()
        || r.offer.pk() != key.pk()
    {
        return Err("wrong operator, leaf or payment tick".into());
    }
    let request = r.plan.request;
    // Validate the historical offer at its advertised start. Recovering a
    // past purchase does not admit a new session.
    r.offer.verify(
        &request,
        WorkerPin {
            key_hash: r.operator,
            payee: t.payee_owner_root,
        },
        r.offer.offer.ready_at,
    )?;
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
    Ok(Payment {
        request: r,
        reservation: sha256(&[body]),
        frame,
        key,
        // The buyer also knows the channel opening, so authenticate worker
        // storage with an operator-only key, independent of the channel.
        cache_key: Zeroizing::new(blake3::derive_key(
            "dreggference/operator/claim-cache-key/v1",
            &seed[..],
        )),
        secret: Zeroizing::new(*secret),
        salt: Zeroizing::new(salt),
        source: Source::Registered {
            _meter: Box::new(meter),
        },
    })
}

impl Payment {
    pub(super) fn wallet(&self) -> Result<Zeroizing<Word>> {
        Ok(match &self.source {
            Source::Encrypted { wallet, .. } => wallet.clone(),
            Source::Registered { .. } => Zeroizing::new(escrow::worker_prf()?),
        })
    }

    fn settlement(&self, index: u32) -> Result<(Word, u64)> {
        let r = &self.request;
        let t = r.terms;
        if let Source::Encrypted {
            index: retained, ..
        } = &self.source
        {
            if *retained != index
                || super::tier() != dsig_solana_wire::pcs::SolanaSecurityTier::Everyday80
            {
                return Err("wrong encrypted funding index or tier".into());
            }
        }
        if index >= LEAF_LIMIT
            || r.plan.request.asset != quote()
            || t.expiry_slot != r.plan.request.deadline
            || escrow::descriptor(*self.wallet()?)?.owner_root != t.payee_owner_root
        {
            return Err("wrong local worker or settlement channel".into());
        }
        let nf = pool5_nullifier(
            &t.channel_key(&self.secret),
            &r.leaf,
            u64::from(index),
            &r.plan.request.scope,
        );
        let due = u64::from(self.frame.tick)
            .checked_mul(t.unit_price)
            .ok_or("operator earnings overflow")?;
        Ok((nf, due))
    }
}

impl Payment {
    pub(super) fn key(&self) -> &ReceiptPqKey {
        &self.key
    }
    /// Channel expiry of the operator's own retained reservation.
    pub(super) fn expiry(&self) -> u64 {
        self.request.terms.expiry_slot
    }
    pub(super) fn reserved(&self) -> Result<u64> {
        self.request
            .terms
            .registered_amount()
            .map_err(|_| "invalid registered amount".into())
    }
    pub(super) fn wire(&self) -> [u8; TAB_TICK_WIRE_BYTES] {
        self.frame.to_wire_bytes()
    }
    pub(super) fn check_funding(&self, pin: Word) -> Result<()> {
        if let Source::Encrypted { funding, .. } = &self.source {
            if *funding != pin {
                return Err("operator and host disagree on encrypted funding pin".into());
            }
        }
        Ok(())
    }
    pub(super) fn check_host(&self, index: u32, nf: Word, reservation: Word) -> Result<u64> {
        let (expected, due) = self.settlement(index)?;
        if expected != nf
            || self.reservation != reservation
            // The encrypted policy and capacity were verified together
            // against the signed R1 reservation at mailbox recovery.
            || (matches!(&self.source, Source::Registered { .. })
                && self.request.plan.request.policy != super::policy_digest())
        {
            return Err("host differs from retained operator job".into());
        }
        Ok(due)
    }
}

// Each proof includes fresh output salts and encrypted deliveries. Keep one
// immutable result per authorized attempt, including across a lost response.
// Never return an unrelated, damaged or substituted proof from this cache.
fn cached_claim(
    path: &Path,
    id: Word,
    cache_key: &Word,
    create: impl FnOnce() -> Result<Vec<u8>>,
) -> Result<Vec<u8>> {
    const MAX: usize = 16 << 20;
    let tag = |proof: &[u8]| {
        let mut hash = blake3::Hasher::new_keyed(cache_key);
        hash.update(b"dreggference/operator/claim-cache/v1");
        hash.update(&id);
        hash.update(proof);
        hash.finalize()
    };
    if path.try_exists()? {
        if !path.symlink_metadata()?.is_dir() {
            return Err("invalid payout attempt".into());
        }
        let mut bytes = read(&path.join("claim.bin"), MAX, true)?;
        let saved = read(&path.join("claim.tag"), 32, true)?;
        if bytes.is_empty() || tag(&bytes) != blake3::Hash::from_bytes(saved.as_slice().try_into()?)
        {
            return Err("wrong or damaged retained worker claim".into());
        }
        return Ok(std::mem::take(&mut *bytes));
    }
    // Publish the proof and its keyed context together. The held worker
    // journal excludes competing writers. Both the wallet and the browser
    // consume this exact claim.bin. No second proof copy is needed.
    let bytes = create()?;
    if bytes.is_empty() || bytes.len() > MAX {
        return Err("invalid worker claim size".into());
    }
    let parent = path.parent().ok_or("missing job directory")?;
    let tmp = tempfile::tempdir_in(parent)?;
    close::retain(tmp.path(), "claim.bin", &bytes)?;
    close::retain(tmp.path(), "claim.tag", tag(&bytes).as_bytes())?;
    std::fs::rename(tmp.path(), path)?;
    std::fs::File::open(parent)?.sync_all()?;
    Ok(bytes)
}

/// Prove on the worker after buyer departure. Authenticate the snapshot and
/// refund descriptor independently before calling. No buyer secret, prompt,
/// model or private order directory is required.
pub(super) fn prove(
    paid: &Payment,
    attempt: &Path,
    pool: &ChainShieldedPool,
    index: u32,
    buyer: WalletPublicDescriptor,
) -> Result<([u8; 72], Vec<u8>)> {
    LiveLease::admit_local(
        pool,
        paid.request.plan.request.scope,
        quote(),
        u64::from(index),
        paid.request.terms,
        *paid.secret,
        *paid.salt,
        super::net().fresh()?,
    )?;
    let (_, pin) = pool.export_ledger()?;
    let (path, root) = pool
        .tree()
        .opening(index)
        .ok_or("missing live worker path")?;
    prove_compact(
        paid,
        attempt,
        pin,
        index,
        pool.tree().len(),
        root,
        path,
        buyer,
    )
}

fn check_inclusion(
    leaf: Word,
    index: u32,
    first: u32,
    root: Word,
    path: &[QuadStep],
    refund: bool,
) -> Result<()> {
    if index >= first {
        return Err("funding index outside occupied prefix".into());
    }
    super::compact_tree::check_room(first, refund)?;
    super::compact_tree::check_path(leaf, index, root, path)?;
    Ok(())
}

/// The pinned host authenticates the unspent status, reserves, append
/// position, scope and root at this checkpoint. Verify inclusion from the
/// private channel before using even a previously generated claim.
pub(super) fn prove_compact(
    paid: &Payment,
    attempt: &Path,
    pin: Word,
    index: u32,
    first: u32,
    root: Word,
    path: Vec<QuadStep>,
    buyer: WalletPublicDescriptor,
) -> Result<([u8; 72], Vec<u8>)> {
    if let Source::Encrypted { job, .. } = &paid.source {
        if attempt.parent() != Some(job.as_path()) {
            return Err("worker claim must stay in its encrypted grant directory".into());
        }
    }
    let (nf, due) = paid.settlement(index)?;
    let terms = paid.request.terms;
    let scope = paid.request.plan.request.scope;
    let amount = terms
        .registered_amount()
        .map_err(|_| "invalid reserved amount")?;
    let leaf = terms
        .channel_note(quote(), amount, &paid.secret, *paid.salt)
        .commitment();
    // A positive claim settles only before the channel expires. Read the
    // network slot now: the expiry is the one in the signed terms.
    if pin == [0; 32]
        || scope == [0; 32]
        || leaf != paid.request.leaf
        || terms.expiry_slot <= super::net().fresh()?
        || due == 0
        || due > amount
    {
        return Err("wrong worker funding or collection window".into());
    }
    check_inclusion(leaf, index, first, root, &path, due < amount)?;
    if buyer.owner_root != terms.payer_refund_owner_root || buyer.verify().is_err() {
        return Err("wrong or invalid refund descriptor".into());
    }
    let mut authority = [0; 72];
    authority[..32].copy_from_slice(&pin);
    authority[32..64].copy_from_slice(&nf);
    authority[64..].copy_from_slice(&due.to_le_bytes());
    let id = sha256(&[
        b"dreggference/operator/claim/v3",
        &authority,
        &scope,
        &root,
        &index.to_le_bytes(),
        &first.to_le_bytes(),
        &paid.reservation,
        &paid.frame.to_wire_bytes(),
        &buyer.dir_id,
        &[super::tier().tag()],
    ]);
    let bytes = cached_claim(attempt, id, &paid.cache_key, || {
        let opening = escrow::Opening {
            secret: *paid.secret,
            salt: *paid.salt,
            scope,
            index,
            first,
            root,
            path,
            buyer,
            worker: escrow::descriptor(*paid.wallet()?)?,
        };
        let claim = opening.prove_with_wallet(
            terms,
            paid.frame.tick.into(),
            paid.frame.preimage,
            Some(&*paid.wallet()?),
        )?;
        if claim.stmt.nf != nf || claim.stmt.pool_root != root || claim.stmt.pool_scope != scope {
            return Err("worker claim differs from funded channel".into());
        }
        let mut bytes = Vec::new();
        codec::write_claim(claim, &mut bytes)?;
        Ok(bytes)
    })?;
    Ok((authority, bytes))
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
    fn compact_claim_requires_exact_funded_path_and_room_for_refund() -> Result<()> {
        use dreggference_wire::pool5::SparsePool5Tree;
        let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
        let terms =
            *ShieldedPayWordPayer::new([1; 32], [2; 32], 3, 2, 500, [3; 32], [4; 32])
                .map_err(|e| format!("{e:?}"))?
                .terms();
        let leaf = terms.channel_note(quote(), 6, &[5; 32], [6; 24]).commitment();
        tree.insert([7; 32]).unwrap();
        let (index, old) = tree.insert(leaf).unwrap();
        tree.insert([8; 32]).unwrap();
        let (mut path, root) = tree.opening(index).unwrap();
        let first = tree.len();
        check_inclusion(leaf, index, first, root, &path, true)?;
        assert!(check_inclusion(leaf, index, first, old, &path, true).is_err());
        assert!(check_inclusion(leaf, 0, first, root, &path, true).is_err());
        assert!(check_inclusion(leaf, index, index, root, &path, true).is_err());
        assert!(check_inclusion(leaf, index, first, root, &path[1..], true).is_err());
        assert!(check_inclusion(leaf, index, LEAF_LIMIT - 1, root, &path, true).is_err());
        assert!(check_inclusion(leaf, index, LEAF_LIMIT - 1, root, &path, false).is_err());
        assert!(check_inclusion(leaf, index, LEAF_LIMIT - 2, root, &path, true).is_err());
        assert!(check_inclusion(leaf, index, LEAF_LIMIT - 4, root, &path, true).is_err());
        check_inclusion(leaf, index, LEAF_LIMIT - 4, root, &path, false)?;
        check_inclusion(leaf, index, LEAF_LIMIT - 5, root, &path, true)?;
        path[0].position |= 4;
        assert_eq!(
            dreggference_wire::pool_spend::quad_path_root(&leaf, &path),
            root
        );
        assert!(check_inclusion(leaf, index, first, root, &path, true).is_err());
        Ok(())
    }

    #[test]
    fn worker_claim_cache_binds_operator_and_attempt() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let job = dir.path();
        let key = [7; 32];
        let id = [8; 32];
        let other = [9; 32];
        let never = || -> Result<Vec<u8>> { panic!("regenerated a retained claim") };
        let attempt = job.join("attempt");
        let original = cached_claim(&attempt, id, &key, || Ok(vec![1, 2, 3]))?;
        assert_eq!(cached_claim(&attempt, id, &key, never)?, original);
        assert!(cached_claim(&attempt, id, &[12; 32], never).is_err());
        assert!(cached_claim(&attempt, other, &key, never).is_err());
        let file = attempt.join("claim.bin");
        let mut damaged = fs::read(&file)?;
        damaged[0] ^= 1;
        fs::write(&file, damaged)?;
        assert!(cached_claim(&attempt, id, &key, never).is_err());
        fs::write(&file, &original)?;
        fs::remove_file(attempt.join("claim.tag"))?;
        assert!(cached_claim(&attempt, id, &key, never).is_err());
        Ok(())
    }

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
