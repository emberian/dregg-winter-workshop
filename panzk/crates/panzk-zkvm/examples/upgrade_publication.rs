//! Offline publication and receiver-side preflight for scripts/check-funded-upgrade.
//! The pin selects one publisher and release. Only the receiver supplies authority,
//! the interpretation of the three slots, the allowed transition and evidence rules.
#[allow(dead_code)]
#[path = "repository/da.rs"]
mod da;
#[allow(dead_code)]
#[path = "../src/lair/tests/upgrade_policy.rs"]
mod upgrade_policy;
use dreggference_wire::mldsa44::{MLDSA44_PK_LEN, MLDSA44_SIG_LEN, mldsa44_verify};
use dsig_realcrypto::sha256::sha256;
use panzk_zkvm::{
    bushel_host::{self, FloorChecker, table_digest},
    captp_vat::{MlDsa44VatSigner, WormholeSigner},
    floor_checker::{self, FloorCert, ZkLeanFloor},
    zolean,
};
use std::{
    fs,
    io::{Read, Write},
    path::Path,
};
use upgrade_policy::{Requirement, UpgradePolicy, bundle};

const CONTEXT: &[u8] = b"PanZK/escrow-upgrade/genesis-lean-hol/v1";
const ROLES: [&str; 3] = ["genesis", "upgrade", "hol"];
const BODY: usize = MLDSA44_PK_LEN + ROLES.len() * 32;
type Result<T> = std::result::Result<T, String>;

// Fresh local directories. Repeated evidence may name the same shard.
fn put(path: &Path, bytes: &[u8]) -> Result<()> {
    fs::create_dir_all(path.parent().unwrap()).map_err(|e| e.to_string())?;
    match fs::File::create_new(path) {
        Ok(mut file) => file.write_all(bytes).map_err(|e| e.to_string()),
        Err(e)
            if e.kind() == std::io::ErrorKind::AlreadyExists
                && read(path, bytes.len())? == bytes =>
        {
            Ok(())
        }
        Err(e) => Err(format!("write {}: {e}", path.display())),
    }
}

fn read(path: &Path, limit: usize) -> Result<Vec<u8>> {
    let mut bytes = Vec::new();
    fs::File::open(path)
        .and_then(|f| f.take(limit as u64 + 1).read_to_end(&mut bytes))
        .map_err(|e| format!("read {}: {e}", path.display()))?;
    if bytes.len() > limit {
        return Err("oversized input".into());
    }
    Ok(bytes)
}

fn publish(certs: &Path, store: &Path, pin: &Path) -> Result<()> {
    // One ephemeral key for this local control. No signing state goes to storage.
    let mut seed = [0; 32];
    std::io::stdin()
        .read_exact(&mut seed)
        .map_err(|_| "expected 32 random bytes on stdin")?;
    let signer = MlDsa44VatSigner::from_seed(seed);
    let mut release = signer.public_key().to_vec();
    for role in ROLES {
        let bytes = read(&certs.join(format!("{role}.cert")), 8 << 20)?;
        let id = da::store(store, &bytes)?;
        release.extend(id);
        println!(
            "{role} {}",
            id.iter().map(|b| format!("{b:02x}")).collect::<String>()
        );
    }
    let digest = sha256(&release);
    release.extend(
        signer
            .sign(&release, CONTEXT)
            .map_err(|_| "signing failed")?,
    );
    put(&store.join("release"), &release)?;
    put(pin, &digest)
}

fn admit(store: &Path, pin: &Path, route: &str, out: &Path) -> Result<()> {
    let release = read(&store.join("release"), BODY + MLDSA44_SIG_LEN)?;
    if release.len() != BODY + MLDSA44_SIG_LEN
        || sha256(&release[..BODY]) != read(pin, 32)?.as_slice()
    {
        return Err("wrong pinned publication".into());
    }
    let (body, sig) = release.split_at(BODY);
    let (key, ids) = body.split_at(MLDSA44_PK_LEN);
    if !mldsa44_verify(
        key.try_into().unwrap(),
        body,
        CONTEXT,
        sig.try_into().unwrap(),
    ) {
        return Err("publication signature refused".into());
    }
    let requirement = match route {
        "both" => Requirement::Both,
        "bridge" => Requirement::HolWithBatch,
        "lean" => Requirement::Lean,
        _ => return Err("expected lean, both or bridge".into()),
    };
    let policy = UpgradePolicy::new(requirement);
    let recover = |i: usize| {
        let id = ids[i * 32..][..32].try_into().unwrap();
        da::recover(store, id).map_err(|e| format!("{} unavailable: {e}", ROLES[i]))
    };
    let genesis = recover(0)?;
    let lean = (requirement != Requirement::HolWithBatch)
        .then(|| recover(1))
        .transpose()?;
    let hol = (requirement != Requirement::Lean)
        .then(|| recover(2))
        .transpose()?;
    let floor = ZkLeanFloor::upgrade_gate()
        .map_err(|e| format!("floor: {e:?}"))?
        .digest;
    let old = table_digest(
        &FloorCert::from_bytes(&genesis)
            .ok_or("invalid genesis")?
            .table,
    );
    let new = table_digest(&policy.batch_table());
    let change = bundle(lean.as_deref().unwrap_or_default(), hol.as_deref());
    if !policy.check(&old, &floor, &bundle(&genesis, None))
        || !policy.check_preserves(&old, &new, &change)
        || !policy.check(&new, &floor, &change)
    {
        return Err("receiver refused upgrade evidence".into());
    }
    // Only hand off complete, verified inputs. A fresh host still checks the live
    // class, measure, pending calls and local signatures on actual installation.
    fs::create_dir(out).map_err(|e| e.to_string())?;
    for (role, data) in ROLES.into_iter().zip([Some(genesis), lean, hol]) {
        if let Some(bytes) = data {
            put(&out.join(format!("{role}.cert")), &bytes)?;
        }
    }
    Ok(())
}

fn main() -> Result<()> {
    let args = std::env::args().skip(1).collect::<Vec<_>>();
    match args.as_slice() {
        [cmd, certs, store, pin] if cmd == "publish" => {
            publish(certs.as_ref(), store.as_ref(), pin.as_ref())
        }
        [cmd, store, pin, route, out] if cmd == "admit" => {
            admit(store.as_ref(), pin.as_ref(), route, out.as_ref())
        }
        _ => Err(
            "publish CERTS STORE PIN < SEED | admit STORE PIN lean|both|bridge FRESH_DIR".into(),
        ),
    }
}
