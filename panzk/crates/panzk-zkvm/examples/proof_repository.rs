//! Local, content-addressed release DAG. A release is an immutable snapshot
//! of closed theorem artifacts, with zero, one or two parent releases.
//! An admission list is supplied independently by the consuming application.
//! Run scripts/check-proof-repository for the multi-process demonstration.
#[path = "repository/da.rs"]
mod da;
#[path = "repository/identity.rs"]
mod identity;
#[path = "hol_diamond/interface.rs"]
mod interface;
#[path = "repository/package.rs"]
mod package;
#[path = "evidence_plans/planner.rs"]
#[allow(dead_code)] // Repository packages price actual bytes, not CPU estimates.
mod planner;
#[path = "repository/portal.rs"]
mod portal;
#[path = "math_support/prime.rs"]
#[allow(dead_code)] // Closed classes come from the local admission list.
mod prime;
use dsig_binfield::BinZkProfile;
use dsig_realcrypto::sha256::sha256;
use identity::{Key, hex};
use panzk_zkvm::zolean::{ZoleanCert, search::Claim};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    io::{Read, Write},
    path::Path,
};

const MAX_RECORDS: usize = 65536;
type Res<T> = Result<T, String>;
fn key(s: &str) -> Res<Key> {
    if s.len() != 64 || !s.is_ascii() {
        return Err("expected a 32-byte hex digest".into());
    }
    let mut k = [0; 32];
    for (i, b) in k.iter_mut().enumerate() {
        *b = u8::from_str_radix(&s[2 * i..2 * i + 2], 16).map_err(|_| "invalid hex")?;
    }
    Ok(k)
}

fn read(path: &Path, limit: usize) -> Res<Vec<u8>> {
    let mut bytes = vec![];
    fs::File::open(path)
        .and_then(|f| f.take(limit as u64 + 1).read_to_end(&mut bytes))
        .map_err(|e| format!("read {}: {e}", path.display()))?;
    if bytes.len() > limit {
        return Err("oversize object".into());
    }
    Ok(bytes)
}

// Immutable object store, including concurrent identical contributions.
// Link only fully written objects. Never overwrite an existing name.
fn put(path: &Path, bytes: &[u8]) -> Res<()> {
    use std::sync::atomic::{AtomicU64, Ordering};
    static NEXT: AtomicU64 = AtomicU64::new(0);
    let parent = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    fs::create_dir_all(parent).map_err(|e| e.to_string())?;
    let tmp = parent.join(format!(
        ".object-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    let mut f = fs::File::create_new(&tmp).map_err(|e| e.to_string())?;
    let result = (|| {
        f.write_all(bytes)
            .and_then(|_| f.sync_all())
            .map_err(|e| e.to_string())?;
        match fs::hard_link(&tmp, path) {
            Ok(()) => Ok(()),
            Err(e)
                if e.kind() == std::io::ErrorKind::AlreadyExists
                    && read(path, bytes.len())? == bytes =>
            {
                Ok(())
            }
            Err(e) => Err(format!("immutable object {}: {e}", path.display())),
        }
    })();
    fs::remove_file(tmp).map_err(|e| e.to_string())?;
    result
}

struct Policy {
    permits: BTreeSet<(u8, Key)>,
    root: Key,
}
impl Policy {
    fn load(path: &Path) -> Res<Self> {
        let mut permits = BTreeSet::new();
        let text =
            String::from_utf8(read(path, 1 << 20)?).map_err(|_| "invalid policy encoding")?;
        for line in text.lines() {
            let fields: Vec<_> = line.split_whitespace().collect();
            let ["admit", profile, id] = fields.as_slice() else {
                return Err("invalid policy entry".into());
            };
            let profile = profile.parse().map_err(|_| "invalid profile")?;
            BinZkProfile::from_id(profile).ok_or("unknown profile")?;
            permits.insert((profile, key(id)?));
        }
        if permits.is_empty() {
            return Err("empty admission list".into());
        }
        let mut encoded = b"PanZK/repository-policy/v1".to_vec();
        for &(p, id) in &permits {
            encoded.push(p);
            encoded.extend(id);
        }
        Ok(Self {
            permits,
            root: sha256(&encoded),
        })
    }

    fn verify(&self, bytes: &[u8]) -> Res<(Key, dsig_binfield::BinDigest)> {
        let cert = ZoleanCert::from_bytes(bytes).ok_or("malformed certificate")?;
        let b = cert.smooth_bucket.ok_or("missing public class")?;
        let mut c = Claim {
            domain: cert.domain,
            root: cert.env_root,
            goal: cert.goal_expr_hash,
            profile: BinZkProfile::Everyday80,
            budgets: vec![b],
        };
        // A receipt cannot nominate its trust root or profile. The lookup
        // binds every field of the proposed request to an external permit.
        for profile in [
            BinZkProfile::Qrom148,
            BinZkProfile::Standard128,
            BinZkProfile::Everyday80,
        ] {
            c.profile = profile;
            if self
                .permits
                .contains(&(profile.id(), identity::permit(&c, &c.budgets[0])))
                && c.verify(bytes).is_ok()
            {
                return Ok((identity::theorem(&c), c.goal));
            }
        }
        Err("certificate refused by local policy or verifier".into())
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct Record {
    claim: Key,
    receipt: Key,
    da: Key,
}
impl Record {
    fn bytes(&self) -> Vec<u8> {
        [self.claim, self.receipt, self.da].concat()
    }
    fn leaf(&self) -> Key {
        sha256(&[&[2][..], &self.bytes()].concat())
    }
}

// Ordered Merkle tree. Bind the count separately so a repeated final leaf
// at an odd level can never be interpreted as another catalog entry.
fn opening(rows: &[Record], mut index: usize) -> (Key, Vec<Key>) {
    let mut layer: Vec<_> = rows.iter().map(Record::leaf).collect();
    let mut siblings = vec![];
    while layer.len() > 1 {
        if layer.len() % 2 != 0 {
            layer.push(*layer.last().unwrap());
        }
        siblings.push(layer[index ^ 1]);
        index /= 2;
        layer = layer
            .chunks_exact(2)
            .map(|x| sha256(&[&[3][..], &x[0], &x[1]].concat()))
            .collect();
    }
    (layer[0], siblings)
}

struct Release {
    parents: Vec<Key>,
    rows: Vec<Record>,
}
impl Release {
    fn header(&self, policy: Key, index_root: Key) -> Vec<u8> {
        let parents = sha256(&[&[5][..], &self.parents.concat()].concat());
        [
            &[4][..],
            &policy,
            &parents,
            &(self.rows.len() as u64).to_be_bytes(),
            &index_root,
        ]
        .concat()
    }
    fn id(&self, policy: Key) -> Key {
        sha256(&self.header(policy, opening(&self.rows, 0).0))
    }
    fn write(&self, dir: &Path, policy: Key) -> Res<Key> {
        if self.rows.is_empty() || self.rows.len() > MAX_RECORDS {
            return Err("catalog size".into());
        }
        let id = self.id(policy);
        let mut body = vec![self.parents.len() as u8];
        body.extend(self.parents.concat());
        for row in &self.rows {
            body.extend(row.bytes())
        }
        put(&dir.join("releases").join(hex(&id)), &body)?;
        Ok(id)
    }
    fn load(dir: &Path, policy: Key, id: Key) -> Res<Self> {
        let file = read(&dir.join("releases").join(hex(&id)), 65 + 96 * MAX_RECORDS)?;
        let n = *file.first().ok_or("empty release")? as usize;
        if n > 2 || file.len() <= 1 + 32 * n || !(file.len() - 1 - 32 * n).is_multiple_of(96) {
            return Err("malformed release".into());
        }
        let parents: Vec<Key> = file[1..1 + 32 * n]
            .chunks_exact(32)
            .map(|x| x.try_into().unwrap())
            .collect();
        let rows: Vec<Record> = file[1 + 32 * n..]
            .chunks_exact(96)
            .map(|x| Record {
                claim: x[..32].try_into().unwrap(),
                receipt: x[32..64].try_into().unwrap(),
                da: x[64..].try_into().unwrap(),
            })
            .collect();
        if !parents.windows(2).all(|p| p[0] < p[1]) || !rows.windows(2).all(|r| r[0] < r[1]) {
            return Err("noncanonical catalog order".into());
        }
        let release = Self { parents, rows };
        if release.id(policy) != id {
            return Err("release or policy digest mismatch".into());
        }
        Ok(release)
    }

    fn fixture(&self, policy: Key, index: usize) -> Res<Vec<u8>> {
        let entry = self.rows.get(index).ok_or("index outside release")?;
        let (root, siblings) = opening(&self.rows, index);
        let header = self.header(policy, root);
        let mut blob = sha256(&header).to_vec();
        blob.extend(&header[1..]);
        blob.extend((index as u64).to_be_bytes());
        blob.extend(entry.bytes());
        blob.extend(siblings.concat());
        Ok(blob)
    }
}

fn union(parents: &[Release]) -> Vec<Record> {
    parents
        .iter()
        .flat_map(|r| r.rows.iter().copied())
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect()
}

// Derive the exact new object, if any, from the parent snapshots.
// Every parent ID is part of the checkpoint preimage.
fn delta(dir: &Path, policy: Key, r: &Release) -> Res<Option<Record>> {
    let prev = r
        .parents
        .iter()
        .map(|&p| Release::load(dir, policy, p))
        .collect::<Res<Vec<_>>>()?;
    if prev.iter().any(|p| p.rows.len() >= r.rows.len()) {
        return Err("non-growing revision".into());
    }
    let old = union(&prev);
    if prev.len() == 2 {
        if old != r.rows {
            return Err("invalid merge".into());
        }
    } else if old.len() + 1 != r.rows.len()
        || old.iter().any(|row| r.rows.binary_search(row).is_err())
    {
        return Err("invalid extension".into());
    }
    Ok(r.rows
        .iter()
        .find(|row| old.binary_search(row).is_err())
        .copied())
}

// Full checkout validates every revision edge. Strictly smaller parents
// rule out cycles. Sibling branches can share ancestors and artifacts.
fn history(dir: &Path, policy: Key, id: Key) -> Res<Release> {
    let tip = Release::load(dir, policy, id)?;
    let mut todo = vec![id];
    let mut seen = BTreeSet::new();
    while let Some(k) = todo.pop() {
        if !seen.insert(k) {
            continue;
        }
        let r = Release::load(dir, policy, k)?;
        delta(dir, policy, &r)?;
        todo.extend(r.parents);
    }
    eprintln!("checked {} releases", seen.len());
    Ok(tip)
}

struct Verified {
    policy: Key,
    release: Key,
    goals: BTreeMap<Key, dsig_binfield::BinDigest>,
}

fn run() -> Res<()> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let [dir, policy, cmd, params @ ..] = args.as_slice() else {
        return Err(
            "proof_repository DIR POLICY add|merge|advance|audit|resolve|pack|receive|open|anchor ...".into(),
        );
    };
    let dir = Path::new(dir);
    let policy = Policy::load(Path::new(policy))?;
    match (cmd.as_str(), params) {
        ("pack" | "receive", _) => package::run(dir, &policy, cmd, params)?,
        ("add", [receipt]) | ("add", [receipt, _]) => {
            let bytes = read(Path::new(receipt), 8 << 20)?;
            let (claim, _) = policy.verify(&bytes)?;
            let mut r = Release {
                parents: vec![],
                rows: vec![],
            };
            if let Some(parent) = params.get(1) {
                let id = key(parent)?;
                r.parents.push(id);
                r.rows = Release::load(dir, policy.root, id)?.rows;
            }
            let row = Record {
                claim,
                receipt: sha256(&bytes),
                da: da::store(dir, &bytes)?,
            };
            match r.rows.binary_search(&row) {
                Ok(_) => {
                    println!("{}", hex(&r.parents[0]));
                    return Ok(());
                }
                Err(i) => r.rows.insert(i, row),
            }
            println!("{}", hex(&r.write(dir, policy.root)?));
        }
        ("merge", [left, right]) => {
            let mut parents = vec![key(left)?, key(right)?];
            parents.sort();
            let sources = parents
                .iter()
                .map(|&id| Release::load(dir, policy.root, id))
                .collect::<Res<Vec<_>>>()?;
            let rows = union(&sources);
            if sources.iter().any(|r| r.rows.len() >= rows.len()) {
                return Err("merge requires two contributing branches".into());
            }
            println!(
                "{}",
                hex(&Release { parents, rows }.write(dir, policy.root)?)
            );
        }
        // Trust the supplied parent pins only after a previous audit.
        // This checks the new validity obligations, not continuing DA.
        ("advance", [tip, _]) | ("advance", [tip, _, _]) => {
            let release = Release::load(dir, policy.root, key(tip)?)?;
            let mut trusted = params[1..]
                .iter()
                .map(|p| key(p))
                .collect::<Res<Vec<_>>>()?;
            trusted.sort();
            if trusted != release.parents {
                return Err("expected different parents".into());
            }
            let change = delta(dir, policy.root, &release)?;
            if let Some(row) = change {
                let bytes = da::recover(dir, row.da)?;
                if sha256(&bytes) != row.receipt || policy.verify(&bytes)?.0 != row.claim {
                    return Err("wrong added artifact".into());
                }
            }
            println!(
                "advanced from {} trusted parents, {} new proofs",
                trusted.len(),
                usize::from(change.is_some())
            );
        }
        // Resolve just one theorem under the supplied index pin. A missing
        // producer or unavailable proof need not invalidate every realization.
        // This checks the requested proof independently of the history.
        ("resolve", [tip, requested, out]) => {
            let release = Release::load(dir, policy.root, key(tip)?)?;
            let claim = key(requested)?;
            let mut failed = 0usize;
            for row in release.rows.iter().filter(|r| r.claim == claim) {
                if let Ok(bytes) = da::recover(dir, row.da)
                    && sha256(&bytes) == row.receipt
                    && policy.verify(&bytes).is_ok_and(|(c, _)| c == claim)
                {
                    put(Path::new(out), &bytes)?;
                    println!(
                        "resolved {} after {failed} unavailable or invalid alternatives",
                        hex(&row.receipt)
                    );
                    return Ok(());
                }
                failed += 1;
            }
            return Err("no available verified realization".into());
        }
        ("open", [tip, index, path]) => {
            let r = Release::load(dir, policy.root, key(tip)?)?;
            let b = r.fixture(policy.root, index.parse().map_err(|_| "expected index")?)?;
            fs::File::create_new(path)
                .and_then(|mut f| f.write_all(&b))
                .map_err(|e| e.to_string())?;
            println!("{} bytes", b.len());
        }
        ("audit", [tip]) | ("audit", [tip, _]) | ("anchor", [tip]) => {
            let id = key(tip)?;
            let release = history(dir, policy.root, id)?;
            let mut total = 0;
            let mut sample = 0;
            let mut unique = BTreeMap::new();
            for r in &release.rows {
                let bytes = da::recover(dir, r.da)?;
                let (claim, goal) = policy.verify(&bytes)?;
                if sha256(&bytes) != r.receipt || claim != r.claim {
                    return Err("artifact mismatch".into());
                }
                total += bytes.len();
                unique.insert(claim, goal);
                if cmd == "audit" {
                    sample += da::audit(&bytes, r.da)?;
                    if let Some(out) = params.get(1) {
                        put(&Path::new(out).join(hex(&r.receipt)), &bytes)?;
                    }
                }
                println!(
                    "claim={} receipt={} da={}",
                    hex(&r.claim),
                    hex(&r.receipt),
                    hex(&r.da)
                );
            }
            println!(
                "{} distinct claims, {} proofs, {total} receipt bytes, {sample} sample bytes",
                unique.len(),
                release.rows.len()
            );
            if cmd == "anchor" {
                portal::consume(&Verified {
                    policy: policy.root,
                    release: id,
                    goals: unique,
                })?;
            }
        }
        _ => return Err("invalid repository command".into()),
    }
    Ok(())
}
fn main() {
    if let Err(e) = run() {
        eprintln!("{e}");
        std::process::exit(1)
    }
}
