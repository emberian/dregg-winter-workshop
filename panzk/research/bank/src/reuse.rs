//! A proof of a batch of existential BLAKE3 subtrees, independently reusable.
//! CVs alone are never admitted. A checked receipt covers each exact
//! offset/length/CV triple, and consumers derive the corresponding tree sites.
use super::*;
use blake3::hazmat::HasherExt;
use serde_json::json;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, HashSet};

fn key(port: &Value) -> String {
    hex::encode(Sha256::digest(fragments::canonical(port)))
}
fn binding(ports: &Value) -> Vec<u8> {
    let mut h = Sha256::new();
    h.update(b"PanZK/reusable-subtrees/v1");
    h.update(fragments::canonical(ports));
    h.finalize().to_vec()
}

// Canonical maximal dyadic chunks wholly inside the payload. Chunk zero
// and the final partial payload chunk remain in the bank proof.
pub fn sites(length: usize) -> Vec<(usize, usize)> {
    assert!(length >= 73);
    let mut start = 1024;
    let end = (length - 65) / 1024 * 1024;
    let mut out = vec![];
    while start < end {
        let available = 1usize << (usize::BITS - 1 - (end - start).leading_zeros());
        let align = 1usize << start.trailing_zeros();
        let len = available.min(align).min(131072);
        out.push((start, len));
        start += len;
    }
    out
}

fn nodes(
    ports: &Value,
    witness: Option<&BTreeMap<String, Vec<u8>>>,
) -> (Vec<plan::Call>, Vec<proof::Port>) {
    let list = ports.as_array().unwrap();
    assert!(!list.is_empty() && list.len() <= 128);
    let mut seen = HashSet::new();
    let mut all = vec![];
    let mut outputs = vec![];
    let mut budget = 65536usize;
    for port in list {
        let offset = port["offset"].as_u64().unwrap() as usize;
        let len = port["length"].as_u64().unwrap() as usize;
        assert!(len >= 1024 && len <= 131072 && len.is_power_of_two() && offset % len == 0);
        let id = key(port);
        assert!(seen.insert(id.clone()));
        budget = budget
            .checked_sub(len / 64 + len / 1024 - 1)
            .expect("subtree call budget");
        let blank = vec![0; len];
        let bytes = witness.map(|w| w[&id].as_slice()).unwrap_or(&blank);
        assert_eq!(bytes.len(), len);
        let (mut calls, last) = plan::subtree(bytes, offset);
        let base = all.len();
        for c in &mut calls {
            for (_, src, _, _) in &mut c.links {
                *src += base;
            }
        }
        all.extend(calls);
        let value = super::bytes(&port["cv"]);
        assert_eq!(value.len(), 32);
        outputs.push(proof::Port {
            node: base + last,
            start: 0,
            value,
        });
    }

    (all, outputs)
}

pub struct Checked {
    ports: HashSet<String>,
    classical: bool,
}
impl Checked {
    pub fn admits(&self, port: &Value) -> bool {
        self.ports.contains(&key(port))
    }
    fn extend(&mut self, other: Self) {
        self.ports.extend(other.ports);
        self.classical |= other.classical;
    }
    fn from_ports(ports: &Value) -> Self {
        Self {
            ports: ports.as_array().unwrap().iter().map(key).collect(),
            classical: false,
        }
    }
}

// This is receiver state, like the independently selected deployment
// enrollment. Callers must keep it outside sender-controlled packet trees.
pub fn restore_at(trusted: &Value, allow_classical: bool) -> Checked {
    assert_eq!(trusted["version"], 1);
    assert_eq!(trusted["relation"], "PanZK/reusable-subtrees/v1");
    assert!(
        trusted.get("security").is_none() || trusted["security"] == "Classical128",
        "unknown receipt security"
    );
    let classical = trusted["security"] == "Classical128";
    assert!(
        !classical || allow_classical,
        "classical recursion not admitted by Qrom policy"
    );
    let mut checked = Checked::from_ports(&trusted["ports"]);
    checked.classical = classical;
    checked
}
fn publish(
    bytes: &[u8],
    output: &str,
    ready: impl FnOnce() -> Result<(), &'static str>,
) -> Result<(), &'static str> {
    use std::{
        io::Write,
        path::{Path, PathBuf},
        sync::atomic::{AtomicU64, Ordering},
    };
    static SEQ: AtomicU64 = AtomicU64::new(0);
    let dst = Path::new(output);
    let dir = dst
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    struct Temp(PathBuf);
    impl Drop for Temp {
        fn drop(&mut self) {
            let _ = fs::remove_file(&self.0);
        }
    }
    let (tmp, mut file) = loop {
        let path = dir.join(format!(
            ".subtree-{}-{}.tmp",
            std::process::id(),
            SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        match fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&path)
        {
            Ok(f) => break (Temp(path), f),
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(_) => return Err("temporary receipt unavailable"),
        }
    };
    file.write_all(bytes).map_err(|_| "receipt write")?;
    file.sync_all().map_err(|_| "receipt sync")?;
    drop(file);
    ready()?;
    match fs::hard_link(&tmp.0, dst) {
        Ok(()) => {}
        Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
            if fs::read(dst).map_err(|_| "existing receipt read")? != bytes {
                return Err("different checked receipt");
            }
        }
        Err(_) => return Err("receipt publish"),
    }
    drop(tmp);
    fs::File::open(dir)
        .and_then(|f| f.sync_all())
        .map_err(|_| "receipt directory sync")?;
    Ok(())
}

pub fn admit(ports: &Value, wire: &[u8], output: &str) -> Result<(), &'static str> {
    verify(ports, wire)?;
    let state = json!({"version":1,"relation":"PanZK/reusable-subtrees/v1","ports":ports,
        "certificate":hex::encode(Sha256::digest(wire))});
    publish(&fragments::canonical(&state), output, || Ok(()))
}

fn certificate_id(ports: &Value, wire: &[u8]) -> String {
    let mut h = Sha256::new();
    h.update(b"PanZK/subtree-bundle/v1");
    h.update(binding(ports));
    h.update(Sha256::digest(wire));
    hex::encode(h.finalize())
}

type Batch = (Value, Vec<u8>);
fn read_batches(dir: &std::path::Path) -> Result<Vec<Batch>, &'static str> {
    let read = |name: &str, limit: usize| -> Result<Vec<u8>, &'static str> {
        use std::io::Read;
        let mut bytes = vec![];
        fs::File::open(dir.join(name))
            .map_err(|_| "missing batch file")?
            .take(limit as u64 + 1)
            .read_to_end(&mut bytes)
            .map_err(|_| "batch read")?;
        if bytes.len() > limit {
            return Err("bundle byte budget");
        }
        Ok(bytes)
    };
    if !dir.join("index.json").exists() {
        let raw = read("ports.json", 1 << 20)?;
        let wire = read("proof.bin", (32 << 20) - raw.len())?;
        return Ok(vec![(
            serde_json::from_slice(&raw).map_err(|_| "ports json")?,
            wire,
        )]);
    }
    let index: Vec<String> =
        serde_json::from_slice(&read("index.json", 8192)?).map_err(|_| "bundle index")?;
    if index.is_empty() || index.len() > 32 {
        return Err("bundle count");
    }
    let mut ids = HashSet::new();
    let mut total = 0;
    let mut batches = vec![];
    for id in index {
        if id.len() != 64
            || !id
                .bytes()
                .all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c))
            || !ids.insert(id.clone())
        {
            return Err("invalid bundle identifier");
        }
        let raw = read(
            &format!("{id}.ports.json"),
            (1 << 20).min((32 << 20) - total),
        )?;
        let ports: Value = serde_json::from_slice(&raw).map_err(|_| "ports json")?;
        let wire = read(&format!("{id}.proof.bin"), (32 << 20) - total - raw.len())?;
        total += raw.len() + wire.len();
        if total > 32 << 20 {
            return Err("bundle byte budget");
        }
        if certificate_id(&ports, &wire) != id {
            return Err("bundle digest");
        }
        batches.push((ports, wire));
    }
    Ok(batches)
}

fn port_list(desc: &Value) -> &Value {
    if desc.is_array() {
        desc
    } else {
        &desc["ports"]
    }
}
fn verify_at(desc: &Value, wire: &[u8], allow_classical: bool) -> Result<Checked, &'static str> {
    if desc.is_array() {
        return verify(desc, wire);
    }
    if !allow_classical || desc["format"] != "recursive-chunk/v1" {
        return Err("certificate format or security policy");
    }
    #[cfg(not(feature = "recursive"))]
    {
        let _ = wire;
        Err("recursive backend not compiled")
    }
    #[cfg(feature = "recursive")]
    {
        let ports = port_list(desc);
        let list = ports.as_array().ok_or("ports array")?;
        if list.len() != 1 || list[0]["length"] != 1024 {
            return Err("recursive chunk dimensions");
        }
        let offset = list[0]["offset"].as_u64().ok_or("recursive chunk offset")?;
        let cv = bytes(&list[0]["cv"]);
        if cv.len() != 32 {
            return Err("recursive chunk CV");
        }
        let expected =
            core::array::from_fn(|i| u32::from_le_bytes(cv[4 * i..4 * i + 4].try_into().unwrap()));
        crate::chunk_relation::verify_chunk(wire, offset, expected)
            .map_err(|_| "recursive certificate")?;
        let mut checked = Checked::from_ports(ports);
        checked.classical = true;
        Ok(checked)
    }
}
pub fn verify_bundle_at(
    dir: &std::path::Path,
    allow_classical: bool,
) -> Result<Checked, &'static str> {
    let mut result = Checked {
        ports: HashSet::new(),
        classical: false,
    };
    for (ports, wire) in read_batches(dir)? {
        result.extend(verify_at(&ports, &wire, allow_classical)?);
    }
    Ok(result)
}

// Packaging supplies no authority. The reader verifies every indexed batch.
pub fn bundle(output: &str, sources: &[String]) -> Result<(), &'static str> {
    let out = std::path::Path::new(output);
    let mut batches = BTreeMap::new();
    for src in sources {
        for (ports, wire) in read_batches(std::path::Path::new(src))? {
            batches
                .entry(certificate_id(&ports, &wire))
                .or_insert((ports, wire));
        }
    }
    if batches.is_empty() || batches.len() > 32 {
        return Err("bundle count");
    }
    fs::create_dir(out).map_err(|_| "bundle output exists")?;
    for (id, (ports, wire)) in &batches {
        fs::write(
            out.join(format!("{id}.ports.json")),
            fragments::canonical(ports),
        )
        .map_err(|_| "ports write")?;
        fs::write(out.join(format!("{id}.proof.bin")), wire).map_err(|_| "proof write")?;
    }
    fs::write(
        out.join("index.json"),
        fragments::canonical(&json!(batches.keys().collect::<Vec<_>>())),
    )
    .map_err(|_| "index write")?;
    Ok(())
}

pub fn admit_bundle(
    dir: &std::path::Path,
    previous: Option<&Value>,
    output: &str,
) -> Result<(), &'static str> {
    admit_bundle_at(dir, previous, output, false)
}
pub fn admit_bundle_at(
    dir: &std::path::Path,
    previous: Option<&Value>,
    output: &str,
    allow_classical: bool,
) -> Result<(), &'static str> {
    let mut classical = false;

    let mut union = BTreeMap::new();
    let mut certificates = std::collections::BTreeSet::new();
    if let Some(old) = previous {
        classical |= restore_at(old, allow_classical).classical;
        for p in old["ports"].as_array().unwrap() {
            union.insert(key(p), p.clone());
        }
        if let Some(id) = old["certificate"].as_str() {
            certificates.insert(id.to_owned());
        }
        if let Some(ids) = old["certificates"].as_array() {
            for id in ids {
                certificates.insert(id.as_str().unwrap().to_owned());
            }
        }
    }
    // All new proofs must pass before the output path can appear.
    for (ports, wire) in read_batches(dir)? {
        classical |= verify_at(&ports, &wire, allow_classical)?.classical;
        certificates.insert(hex::encode(Sha256::digest(&wire)));
        for p in port_list(&ports).as_array().unwrap() {
            union.insert(key(p), p.clone());
        }
    }
    let mut state = json!({"version":1,"relation":"PanZK/reusable-subtrees/v1",
        "ports":union.into_values().collect::<Vec<_>>(),"certificates":certificates});
    if classical {
        state["security"] = json!("Classical128");
    }
    publish(&fragments::canonical(&state), output, || Ok(()))
}

pub fn prove(ports: &Value, witness: &BTreeMap<String, Vec<u8>>) -> Vec<u8> {
    let (calls, out) = nodes(ports, Some(witness));
    proof::execute_ports(&calls, &out, "fragment", None, "", &binding(ports)).unwrap()
}
pub fn verify(ports: &Value, wire: &[u8]) -> Result<Checked, &'static str> {
    let (calls, out) = nodes(ports, None);
    proof::execute_ports(&calls, &out, "fragment", Some(wire), "", &binding(ports))?;
    Ok(Checked::from_ports(ports))
}

// Build each port from actual bytes. One batch can serve several independent
// consumers. Independent batches can be unioned without changing any proof.
// Offsets are part of each certified port.
pub fn collect(
    source: &Value,
    manifest: &mut Value,
    known: &mut BTreeMap<String, Vec<u8>>,
    ports: &mut BTreeMap<String, Value>,
) {
    assert_eq!(
        source["changes"].as_array().unwrap().len(),
        manifest["changes"].as_array().unwrap().len()
    );
    for (raw, row) in source["changes"]
        .as_array()
        .unwrap()
        .iter()
        .zip(manifest["changes"].as_array_mut().unwrap())
    {
        assert_eq!(raw["key"], row["key"]);
        row.as_object_mut().unwrap().remove("same_middle");
        for side in ["old", "new"] {
            if !row[side]["body"].is_array() {
                continue;
            }
            let a = &raw[side];
            let mut data = a["lamports"].as_u64().unwrap().to_le_bytes().to_vec();
            data.extend(bytes(&a["data"]));
            data.push(a["executable"].as_bool().unwrap() as u8);
            data.extend(bytes(&a["owner"]));
            data.extend(bytes(&raw["key"]));
            let imports: Vec<_> = sites(data.len())
                .into_iter()
                .map(|(at, len)| {
                    let part = data[at..at + len].to_vec();
                    let cv = blake3::Hasher::new()
                        .set_input_offset(at as u64)
                        .update(&part)
                        .finalize_non_root();
                    let port = json!({"offset":at,"length":len,"cv":hex::encode(cv)});
                    let id = key(&port);
                    known.entry(id.clone()).or_insert(part);
                    ports.entry(id).or_insert(port.clone());
                    port
                })
                .collect();
            row[side]["imports"] = json!(imports);
        }
    }
}

pub fn imports(a: &Value, checked: &Checked) -> Vec<plan::Import> {
    let length = a["body"][0].as_u64().unwrap() as usize + 73;
    let positions = sites(length);
    let ports = a["imports"].as_array().unwrap();
    assert_eq!(ports.len(), positions.len());
    ports
        .iter()
        .zip(positions)
        .map(|(p, (at, len))| {
            assert_eq!(p["offset"].as_u64(), Some(at as u64));
            assert_eq!(p["length"].as_u64(), Some(len as u64));
            assert!(checked.admits(p), "unverified subtree");
            (at, len, bytes(&p["cv"]).try_into().unwrap())
        })
        .collect()
}

pub fn build_batch(source: &Value, reg: &Value, out: &std::path::Path, selected: Option<&Value>) {
    let mut manifest = fragments::manifest(source, reg, false);
    let mut witnesses = BTreeMap::new();
    let mut ports = BTreeMap::new();
    collect(source, &mut manifest, &mut witnesses, &mut ports);
    let list = if let Some(list) = selected {
        for p in list.as_array().unwrap() {
            assert!(ports.contains_key(&key(p)), "unknown requested port");
        }
        list.clone()
    } else {
        json!(ports.into_values().collect::<Vec<_>>())
    };
    let wire = prove(&list, &witnesses);
    fs::create_dir(out).unwrap();
    fs::write(out.join("ports.json"), fragments::canonical(&list)).unwrap();
    fs::write(out.join("proof.bin"), wire).unwrap();
    eprintln!("subtree ports={}", list.as_array().unwrap().len());
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn interrupted_receipt_publication_can_retry_without_replacement() {
        let path = std::env::temp_dir().join(format!(
            "panzk-port-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        fs::create_dir(&path).unwrap();
        let dst = path.join("receipt");
        let name = dst.to_str().unwrap();
        assert_eq!(
            publish(b"checked", name, || Err("interrupted")),
            Err("interrupted")
        );
        assert!(!dst.exists());
        assert_eq!(fs::read_dir(&path).unwrap().count(), 0);
        publish(b"checked", name, || Ok(())).unwrap();
        publish(b"checked", name, || Ok(())).unwrap();
        assert_eq!(
            publish(b"other", name, || Ok(())),
            Err("different checked receipt")
        );
        assert_eq!(fs::read(&dst).unwrap(), b"checked");
        fs::remove_file(&dst).unwrap();
        fs::remove_dir(&path).unwrap();
    }

    #[test]
    fn false_and_relocated_subtrees_do_not_become_checked() {
        let data: Vec<_> = (0..2048).map(|i| (i * 79) as u8).collect();
        let cv = blake3::Hasher::new()
            .set_input_offset(2048)
            .update(&data)
            .finalize_non_root();
        let port = json!({"offset":2048,"length":2048,"cv":hex::encode(cv)});
        let ports = json!([port]);
        let mut witness = BTreeMap::new();
        witness.insert(key(&ports[0]), data);
        let wire = prove(&ports, &witness);
        assert!(verify(&ports, &wire).unwrap().admits(&ports[0]));
        let mut bad = ports.clone();
        bad[0]["offset"] = json!(4096);
        assert!(verify(&bad, &wire).is_err());
        let mut false_ports = ports.clone();
        false_ports[0]["cv"] = json!(hex::encode([3; 32]));
        let (calls, out) = nodes(&false_ports, None);
        let false_wire = proof::execute_ports(
            &calls,
            &out,
            "fragment",
            None,
            "high",
            &binding(&false_ports),
        )
        .unwrap();
        assert!(verify(&false_ports, &false_wire).is_err());
    }
    #[test]
    fn sites_cover_only_whole_payload_chunks() {
        for data in [129usize, 951, 952, 1024, 3072, 131097, 1048576] {
            let total = data + 73;
            let mut at = 1024;
            for (start, len) in sites(total) {
                assert_eq!(start, at);
                assert_eq!(start % len, 0);
                assert!(len <= 131072);
                assert!(start >= 8 && start + len <= 8 + data);
                at += len;
            }
            assert_eq!(at, ((total - 65) / 1024 * 1024).max(1024));
        }
    }
}
