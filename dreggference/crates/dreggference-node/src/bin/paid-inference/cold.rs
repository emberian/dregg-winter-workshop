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
    index: u64,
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
    poisoned: bool,
}

impl<'a> Store<'a> {
    pub fn create(p: &Purchase, path: &'a Path, cm: Digest, slot: u64, index: u64) -> Result<Self> {
        Ok(Self {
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
    pub fn resume(
        p: &Purchase,
        path: &'a Path,
        cm: Digest,
        index: u64,
    ) -> Result<(Self, Vec<u8>, Digest)> {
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
        if context.index != index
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
                poisoned: false,
            },
            checkpoint.controller,
            client_pin,
        ))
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
        if slot < self.floor() {
            return Err("controller slot regressed".into());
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
