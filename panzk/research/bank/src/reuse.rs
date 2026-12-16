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
}
impl Checked {
    pub fn admits(&self, port: &Value) -> bool {
        self.ports.contains(&key(port))
    }
    fn from_ports(ports: &Value) -> Self {
        Self {
            ports: ports.as_array().unwrap().iter().map(key).collect(),
        }
    }
}

// This is receiver state, like the independently selected deployment
// enrollment. Callers must keep it outside sender-controlled packet trees.
pub fn restore(trusted: &Value) -> Checked {
    assert_eq!(trusted["version"], 1);
    assert_eq!(trusted["relation"], "PanZK/reusable-subtrees/v1");
    Checked::from_ports(&trusted["ports"])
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
// consumers. This prototype admits one batch per bank proof. A different
// port set needs a fresh covering batch. Offsets are part of the certificate.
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

pub fn build_batch(source: &Value, reg: &Value, out: &std::path::Path) {
    let mut manifest = fragments::manifest(source, reg, false);
    let mut witnesses = BTreeMap::new();
    let mut ports = BTreeMap::new();
    collect(source, &mut manifest, &mut witnesses, &mut ports);
    let list = json!(ports.into_values().collect::<Vec<_>>());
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
