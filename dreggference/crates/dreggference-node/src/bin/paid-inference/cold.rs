//! The controller checkpoint may live alongside both endpoint journals.
//! Its current pin must be retained independently by the controller.
use super::*;
use dreggference_node::paid_service::checkpoint::CheckpointStore;
use dreggference_wire::receipt::sha256;

type Digest = [u8; 32];

#[derive(serde::Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Context {
    controller: Digest,
    initial_slot: u64,
    observed_slot: u64,
    index: Option<u64>,
    client_pin: Digest,
}

fn identity(p: &Purchase) -> Digest {
    sha256(&[
        b"DRG/paid-inference/cli/v1",
        &p.lair_id.to_le_bytes(),
        &p.principal.to_le_bytes(),
        &p.membrane.to_le_bytes(),
        &p.kernel.0,
        &p.constraint_book.0,
        &p.vat_public_key.0,
        &p.steps.to_le_bytes(),
        &p.verifier.0,
    ])
}

pub(super) struct Store<'a> {
    store: CheckpointStore,
    path: &'a Path,
    context: Context,
    current: Option<Digest>,
    expiry_slot: u64,
    poisoned: bool,
}

impl<'a> Store<'a> {
    #[cfg(test)]
    pub fn create(p: &Purchase, path: &'a Path, cm: Digest, slot: u64, index: u64) -> Result<Self> {
        Self::create_at(p, path, cm, slot, Some(index))
    }
    fn create_at(
        p: &Purchase,
        path: &'a Path,
        cm: Digest,
        slot: u64,
        index: Option<u64>,
    ) -> Result<Self> {
        if slot >= p.expiry_slot || index.is_some_and(|i| i >= 1 << 24) {
            return Err("invalid initial controller slot or leaf".into());
        }
        Ok(Self {
            expiry_slot: p.expiry_slot,
            store: CheckpointStore::create(
                &p.session_dir.join("controller.checkpoint"),
                p.scope.0,
                cm,
            )?,
            path,
            current: None,
            poisoned: false,
            context: Context {
                controller: identity(p),
                initial_slot: slot,
                observed_slot: slot,
                index,
                client_pin: [0; 32],
            },
        })
    }
    #[cfg(test)]
    pub fn resume(
        p: &Purchase,
        path: &'a Path,
        cm: Digest,
        index: u64,
    ) -> Result<(Self, Vec<u8>, Digest)> {
        let entry = Self::restore(p, path, cm)?;
        if entry.0.index() != Some(index) {
            return Err("wrong funded index".into());
        }
        Ok(entry)
    }
    pub fn restore(p: &Purchase, path: &'a Path, cm: Digest) -> Result<(Self, Vec<u8>, Digest)> {
        let latest = private_bytes(path)?;
        let pin = latest
            .as_slice()
            .try_into()
            .map_err(|_| "invalid independent controller pin")?;
        let (store, checkpoint) = CheckpointStore::resume(
            &p.session_dir.join("controller.checkpoint"),
            p.scope.0,
            cm,
            pin,
        )?;
        // Another process may have published between the first read and
        // acquisition of this session's exclusive checkpoint lock.
        if private_bytes(path)?.as_slice() != pin {
            return Err("latest controller pin changed during restart".into());
        }
        let context: Context = serde_json::from_slice(&checkpoint.frontier)
            .map_err(|_| "invalid controller context")?;
        if context.index.is_some_and(|i| i >= 1 << 24)
            || context.controller != identity(p)
            || context.initial_slot > context.observed_slot
            || context.observed_slot >= p.expiry_slot
        {
            return Err("controller, lease index, slot or authorized steps changed".into());
        }
        let client_pin = context.client_pin;
        Ok((
            Self {
                store,
                path,
                context,
                current: Some(pin),
                expiry_slot: p.expiry_slot,
                poisoned: false,
            },
            checkpoint.controller,
            client_pin,
        ))
    }
    pub fn index(&self) -> Option<u64> {
        self.context.index
    }
    pub fn bind(&mut self, bank: u64, index: u64) -> Result<()> {
        if self.index().is_some()
            || bank < self.floor()
            || bank >= self.expiry_slot
            || index >= 1 << 24
        {
            return Err("invalid first funding observation".into());
        }
        self.context.initial_slot = bank;
        self.context.observed_slot = bank;
        self.context.index = Some(index);
        Ok(())
    }
    pub fn approve(
        p: &Purchase,
        path: &'a Path,
        cm: Digest,
        slot: u64,
        nonce: Digest,
    ) -> Result<Self> {
        let mut store = Self::create_at(p, path, cm, slot, None)?;
        let pair = approval(p, nonce)?;
        store.publish(slot, pair)?;
        Ok(store)
    }
    pub fn initial_slot(&self) -> u64 {
        self.context.initial_slot
    }
    pub fn floor(&self) -> u64 {
        self.context.observed_slot
    }
    pub fn publish(&mut self, slot: u64, pair: (Vec<u8>, Digest)) -> Result<()> {
        self.publish_with(slot, pair, write_pin)
    }

    fn publish_with(
        &mut self,
        slot: u64,
        (controller, client_pin): (Vec<u8>, Digest),
        publish_pin: impl FnOnce(&Path, &Digest, bool) -> Result<()>,
    ) -> Result<()> {
        if self.poisoned {
            return Err("publication interrupted, reopen from the independent pin".into());
        }
        if slot < self.floor() || slot >= self.expiry_slot {
            return Err("controller slot regressed or lease expired".into());
        }
        let next = Context {
            client_pin,
            observed_slot: slot,
            ..self.context
        };
        let bytes = serde_json::to_vec(&next).map_err(|_| "cannot encode private context")?;
        // Even an error can follow a successful rename. Do not risk
        // overwriting the independently selected slot after a partial write.
        self.poisoned = true;
        if let Some(expected) = self.current {
            if private_bytes(self.path)?.as_slice() != expected {
                return Err("independent controller pin changed".into());
            }
        }
        let pin = self.store.save(&bytes, &controller)?;
        publish_pin(self.path, &pin, self.current.is_none())?;
        self.context = next;
        self.current = Some(pin);
        self.poisoned = false;
        Ok(())
    }
}

fn write_pin(path: &Path, pin: &Digest, create: bool) -> Result<()> {
    if !create {
        return save(path, pin);
    }
    let parent = path.parent().ok_or("invalid pin directory")?;
    let mut file = NamedTempFile::new_in(parent).map_err(|_| "cannot create pin")?;
    file.write_all(pin)
        .and_then(|_| file.as_file().sync_all())
        .map_err(|_| "cannot sync pin")?;
    file.persist_noclobber(path)
        .map_err(|_| "pin destination occupied")?;
    File::open(parent)
        .and_then(|d| d.sync_all())
        .map_err(|_| "cannot sync pin directory".into())
}

/// Called only after the independently pinned controller and client are
/// restored. Create uses persist_noclobber, including across races.
pub(super) fn worker_journal(
    path: &Path,
    empty: bool,
    authorized: usize,
    acknowledged: u32,
    pending: bool,
) -> Result<WorkerJournal<'_>> {
    match fs::symlink_metadata(path) {
        Ok(meta) if meta.is_file() => Ok(WorkerJournal::ResumeAt(path, acknowledged)),
        Err(e)
            if e.kind() == io::ErrorKind::NotFound
                && empty
                && authorized == 0
                && acknowledged == 0
                && !pending =>
        {
            Ok(WorkerJournal::Create(path))
        }
        _ => Err("missing or invalid worker journal for restored history".into()),
    }
}

pub fn validate_path(p: &Purchase, path: &Path, resume: bool) -> Result<()> {
    let resolve = |file: &Path| -> Result<PathBuf> {
        let parent = file
            .parent()
            .ok_or("missing pin directory")?
            .canonicalize()
            .map_err(|_| "missing pin directory")?;
        Ok(parent.join(file.file_name().ok_or("missing pin filename")?))
    };
    let dest = resolve(path)?;
    let session = if resume {
        p.session_dir
            .canonicalize()
            .map_err(|_| "missing funded session")?
    } else {
        resolve(&p.session_dir)?
    };
    if !path.is_absolute() || dest.starts_with(&session) {
        return Err("use an absolute controller pin path outside the session".into());
    }
    match (resume, path.try_exists().map_err(|_| "cannot inspect pin")?) {
        (true, false) if session.join("request.json").is_file() => {
            return Err("reservation request exists but no independent pin was found. Check the wallet before retrying. Recover the original pin or, if funded, retain the opening for prepare-refund at expiry.".into());
        }
        (true, false) => {
            return Err(
                "missing controller pin. Resume requires the original independent pin.".into(),
            )
        }
        (false, true) => return Err("start needs an unused controller pin path".into()),
        _ => {}
    }
    if let Some(status) = env::var_os("DREGG_INFERENCE_STATUS") {
        let status = resolve(Path::new(&status))?;
        if status == dest || status.starts_with(session) {
            return Err("status would replace private controller state".into());
        }
    }
    Ok(())
}

#[test]
fn cold_pin_selects_exact_snapshot_and_limits() {
    let session = tempfile::tempdir().unwrap();
    let trusted = tempfile::tempdir().unwrap();
    let pin = trusted.path().join("controller.pin");
    let mut p = recovery::test_purchase(session.path());
    let cm = [0x42; 32];
    assert!(validate_path(&p, &session.path().join("pin"), false).is_err());
    validate_path(&p, &pin, false).unwrap();
    let mut store = Store::create(&p, &pin, cm, 20, 1).unwrap();
    store.publish(20, (vec![7; 14], [1; 32])).unwrap();
    assert!(store.publish(19, (vec![8; 14], [2; 32])).is_err());
    // A crash after replacing the inactive slot, before returning a new
    // pin to trusted storage, must leave the selected snapshot intact.
    store.store.save(b"incomplete", b"never-published").unwrap();
    drop(store);
    assert!(validate_path(&p, &pin, false).is_err());
    validate_path(&p, &pin, true).unwrap();
    assert!(Store::resume(&p, &pin, cm, 2).is_err());
    p.steps -= 1;
    assert!(Store::resume(&p, &pin, cm, 1).is_err());
    p.steps += 1;
    let (mut store, bytes, receipt) = Store::resume(&p, &pin, cm, 1).unwrap();
    assert_eq!(bytes, [7; 14]);
    assert_eq!(receipt, [1; 32]);
    store.publish(21, (vec![9; 14], [3; 32])).unwrap();
    drop(store);
    let (store, bytes, receipt) = Store::resume(&p, &pin, cm, 1).unwrap();
    assert_eq!((store.initial_slot(), store.floor()), (20, 21));
    assert_eq!(bytes, [9; 14]);
    assert_eq!(receipt, [3; 32]);
    drop(store);
    save(&pin, &[85; 32]).unwrap();
    assert!(Store::resume(&p, &pin, cm, 1).is_err());
}

#[test]
fn cold_binding_precedes_worker_and_never_resets_used_leases() {
    let session = tempfile::tempdir().unwrap();
    let trusted = tempfile::tempdir().unwrap();
    let pin = trusted.path().join("controller.pin");
    let p = recovery::test_purchase(session.path());
    let worker = p.session_dir.join("worker.journal");
    let mut s = Store::create(&p, &pin, [4; 32], 20, 1).unwrap();
    s.publish(20, (vec![3; 8], [2; 32])).unwrap();
    drop(s);
    let (_s, bytes, head) = Store::resume(&p, &pin, [4; 32], 1).unwrap();
    assert_eq!(bytes, [3; 8]);
    assert_eq!(head, [2; 32]);
    assert!(matches!(
        worker_journal(&worker, true, 0, 0, false).unwrap(),
        WorkerJournal::Create(_)
    ));
    for (empty, n, ack, pending) in [
        (false, 0, 0, false),
        (true, 1, 0, false),
        (true, 0, 1, false),
        (true, 0, 0, true),
    ] {
        assert!(worker_journal(&worker, empty, n, ack, pending).is_err());
    }
    save(&worker, b"existing journal").unwrap();
    assert!(matches!(
        worker_journal(&worker, true, 0, 0, false).unwrap(),
        WorkerJournal::ResumeAt(_, 0)
    ));
    assert_eq!(fs::read(&worker).unwrap(), b"existing journal");
}

#[test]
fn cold_publication_errors_require_reopen() {
    let session = tempfile::tempdir().unwrap();
    let trusted = tempfile::tempdir().unwrap();
    let pin = trusted.path().join("controller.pin");
    let p = recovery::test_purchase(session.path());
    let cm = [4; 32];
    let mut s = Store::create(&p, &pin, cm, 20, 1).unwrap();
    s.publish(20, (vec![3; 8], [2; 32])).unwrap();
    let path = p.session_dir.join("controller.checkpoint");
    let pinned = fs::read(&path).unwrap();
    assert!(s
        .publish_with(21, (vec![4; 8], [3; 32]), |_, _, _| Err(
            "pin write interrupted".into()
        ))
        .is_err());
    assert_eq!(s.floor(), 20);
    assert!(s.publish(22, (vec![5; 8], [4; 32])).is_err());
    assert_eq!(fs::read(&path).unwrap(), pinned);
    drop(s);
    let (mut restored, bytes, _) = Store::resume(&p, &pin, cm, 1).unwrap();
    assert_eq!(bytes, [3; 8]);
    assert!(restored.publish(21, (Vec::new(), [3; 32])).is_err());
    assert!(restored.publish(21, (vec![6; 8], [4; 32])).is_err());
    assert_eq!(restored.floor(), 20);
    assert_eq!(fs::read(&path).unwrap(), pinned);
}

#[test]
fn cold_wait_interrupted_before_pin_never_recreates_authority() {
    let session = tempfile::tempdir().unwrap();
    let trusted = tempfile::tempdir().unwrap();
    let pin = trusted.path().join("controller.pin");
    let p = recovery::test_purchase(session.path());
    save(&session.path().join("request.json"), b"wallet request").unwrap();
    let err = validate_path(&p, &pin, true).unwrap_err();
    assert!(err.contains("prepare-refund"));
    assert!(!pin.exists());
    assert!(!session.path().join("controller.checkpoint").exists());
}

/// Exactly one copy. An absent exposed request is never regenerated from
/// the checkpoint. The wallet must also deduplicate by commitment.
pub fn request_path(p: &Purchase) -> Result<PathBuf> {
    let staged = p.session_dir.join("wallet.intent");
    let visible = p.session_dir.join("request.json");
    let present = |path: &Path| match fs::symlink_metadata(path) {
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(false),
        Ok(m) if m.is_file() => Ok(true),
        _ => Err("invalid wallet request path"),
    };
    match (present(&staged)?, present(&visible)?) {
        (true, false) => Ok(staged),
        (false, true) => Ok(visible),
        _ => Err("missing or ambiguous private wallet request".into()),
    }
}

/// Publish once under the exclusive controller lock in the private session.
/// An existing request is never replaced, including after a wallet timeout.
pub fn expose(p: &Purchase) -> Result<()> {
    let source = request_path(p)?;
    let visible = p.session_dir.join("request.json");
    if source != visible {
        if p.session_dir
            .join("opening.json")
            .try_exists()
            .map_err(|_| "cannot inspect opening")?
        {
            return Err("opening exists before wallet publication".into());
        }
        fs::rename(source, visible).map_err(|_| "cannot expose wallet request")?;
        File::open(&p.session_dir)
            .and_then(|dir| dir.sync_all())
            .map_err(|_| "cannot sync wallet request")?;
    }
    Ok(())
}

fn approval(p: &Purchase, nonce: Digest) -> Result<(Vec<u8>, Digest)> {
    if nonce == [0; 32] {
        return Err("missing wallet approval".into());
    }
    let bytes = private_bytes(&request_path(p)?)?;
    let plan = private_bytes(&p.session_dir.join("model.plan"))?;
    if plan.len() != 32 {
        return Err("missing approved model plan".into());
    }
    let digest = sha256(&[
        b"DRG/paid-inference/intent/v1",
        &identity(p),
        &nonce,
        &plan,
        &bytes,
    ]);
    let tag = blake3::keyed_hash(&p.custody.0, &digest);
    Ok((nonce.to_vec(), *tag.as_bytes()))
}

pub fn restore_approval(
    p: &Purchase,
    bytes: &[u8],
    pin: Digest,
    terms: dreggference_wire::pool5_payword::Pool5PayWordChannelTerms,
) -> Result<dreggference_node::paid_service::FundingSummary> {
    let nonce = bytes.try_into().map_err(|_| "invalid wallet approval")?;
    let (_, expected) = approval(p, nonce)?;
    if blake3::Hash::from_bytes(expected) != blake3::Hash::from_bytes(pin) {
        return Err("wallet request differs from approved intent".into());
    }
    Ok(dreggference_node::paid_service::FundingSummary {
        scope: p.scope.0,
        asset: p.asset.0,
        terms,
        amount: terms
            .max_ticks
            .checked_mul(terms.unit_price)
            .ok_or("invalid approved amount")?,
        model: dreggference_node::paid_service::REGISTERED,
        nonce,
    })
}

#[test]
fn approved_intent_survives_wallet_wait_without_a_second_request() {
    let session = tempfile::tempdir().unwrap();
    let trusted = tempfile::tempdir().unwrap();
    let pin = trusted.path().join("latest");
    let dir = session.path();
    let mut p = recovery::test_purchase(dir);
    let bank = recovery::bank::fixture(dreggference_node::chain::payword::sbf_key_digest());
    let terms = *bank.channel.terms();
    let staged = dir.join("wallet.intent");
    let published = dir.join("request.json");
    let plan = dir.join("model.plan");
    save(&plan, &[2; 32]).unwrap();
    let cm = save_request_at(&staged, &bank.pool, &terms, 10, &[7; 32], &[8; 24]).unwrap();
    let expected = private_bytes(&staged).unwrap();
    let nonce = [3; 32];
    // Stop after the initial pin is durable, before the wallet path exists.
    drop(Store::approve(&p, &pin, cm, 18, nonce).unwrap());
    assert!(!published.exists());
    assert_eq!(recovery::reservation(&p).unwrap().3, cm);
    p.steps -= 1;
    assert!(Store::restore(&p, &pin, cm).is_err());
    p.steps += 1;
    let (store, body, tag) = Store::restore(&p, &pin, cm).unwrap();
    assert_eq!(store.index(), None);
    assert!(restore_approval(&p, &[4; 32], tag, terms).is_err());
    p.custody.0[0] ^= 1;
    assert!(restore_approval(&p, &body, tag, terms).is_err());
    p.custody.0[0] ^= 1;
    save(&plan, &[5; 32]).unwrap();
    assert!(restore_approval(&p, &body, tag, terms).is_err());
    save(&plan, &[2; 32]).unwrap();
    save(&staged, b"modified").unwrap();
    assert!(restore_approval(&p, &body, tag, terms).is_err());
    assert!(!published.exists());
    save(&staged, &expected).unwrap();
    let grant = restore_approval(&p, &body, tag, terms).unwrap();
    assert_eq!((grant.nonce, grant.amount), (nonce, 10));
    expose(&p).unwrap();
    assert!(!staged.exists());
    let before = fs::metadata(&published).unwrap();
    save(&dir.join("STOP"), b"").unwrap();
    assert!(wait_for_wallet(&p).is_err());
    drop(store);

    // Resume after a lost wallet reply. The same inode remains visible.
    let (mut store, body, tag) = Store::restore(&p, &pin, cm).unwrap();
    assert_eq!(
        restore_approval(&p, &body, tag, terms).unwrap().nonce,
        nonce
    );
    expose(&p).unwrap();
    assert_eq!(
        private_bytes(&published).unwrap().as_slice(),
        expected.as_slice()
    );
    assert_eq!(
        before.modified().unwrap(),
        fs::metadata(&published).unwrap().modified().unwrap()
    );
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        assert_eq!(before.ino(), fs::metadata(&published).unwrap().ino());
    }
    assert!(store.bind(17, 1).is_err());
    store.bind(20, 1).unwrap();
    assert!(store.bind(20, 2).is_err());
    store.publish(20, (vec![1; 16], [4; 32])).unwrap();
    drop(store);
    assert!(Store::resume(&p, &pin, cm, 2).is_err());
    let (bound, _, _) = Store::resume(&p, &pin, cm, 1).unwrap();
    assert_eq!(bound.initial_slot(), 20);
    fs::remove_file(&published).unwrap();
    assert!(expose(&p).is_err());
    assert!(!published.exists());
}

#[test]
fn bank_binding_and_expiry_bound_every_published_slot() {
    let session = tempfile::tempdir().unwrap();
    let trusted = tempfile::tempdir().unwrap();
    let path = trusted.path().join("latest");
    let p = recovery::test_purchase(session.path());
    let cm = [7; 32];
    let expiry = p.expiry_slot;
    let prior = expiry - 5;
    let bank = expiry - 1;
    assert!(Store::create_at(&p, &path, cm, expiry, None).is_err());
    let mut store = Store::create_at(&p, &path, cm, prior, None).unwrap();
    store.publish(prior, (vec![1], [2; 32])).unwrap();
    let pin = fs::read(&path).unwrap();
    assert!(store.bind(expiry, 1).is_err());
    assert!(store.bind(expiry + 1, 1).is_err());
    assert!(store.index().is_none());
    store.bind(bank, 1).unwrap();
    assert_eq!(store.floor(), bank);
    for slot in [prior, bank - 1, expiry, expiry + 1] {
        assert!(store.publish(slot, (vec![3], [4; 32])).is_err());
        assert_eq!(fs::read(&path).unwrap(), pin);
    }
    drop(store);
    let (mut restored, bytes, _) = Store::restore(&p, &path, cm).unwrap();
    assert_eq!(bytes, [1]);
    assert_eq!(restored.index(), None);
    assert_eq!(restored.floor(), prior);
    restored.bind(bank, 1).unwrap();
    restored.publish(bank, (vec![3], [4; 32])).unwrap();
    drop(restored);
    let (mut bound, bytes, _) = Store::resume(&p, &path, cm, 1).unwrap();
    assert_eq!(bytes, [3]);
    assert_eq!((bound.initial_slot(), bound.floor()), (bank, bank));
    let pin = fs::read(&path).unwrap();
    assert!(bound.publish(expiry, (vec![5], [6; 32])).is_err());
    assert_eq!(fs::read(&path).unwrap(), pin);
}
