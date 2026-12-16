#[cfg(feature = "recursive")]
mod chunk_relation;
mod fragments;
mod gate;
mod joint;
mod plan;
mod proof;
mod reuse;
use serde_json::Value;
use std::{env, fs, time::Instant};
fn bytes(v: &Value) -> Vec<u8> {
    hex::decode(v.as_str().unwrap()).unwrap()
}
fn native(images: &[(bool, Vec<u8>)], raw: Vec<u8>) -> Vec<u8> {
    accumulate(images, raw, &[])
}
fn accumulate(images: &[(bool, Vec<u8>)], mut raw: Vec<u8>, views: &[plan::View]) -> Vec<u8> {
    for (i, (neg, data)) in images.iter().enumerate() {
        let mut xof = [0; 2048];
        match views.get(i) {
            Some(plan::View::Frontier(siblings)) => {
                fragments::frontier_xof(data, siblings, &mut xof)
            }
            Some(plan::View::Body { .. }) => panic!("omitted body requires a proof"),
            _ => blake3::Hasher::new()
                .update(data)
                .finalize_xof()
                .fill(&mut xof),
        }
        for (a, b) in raw.chunks_exact_mut(2).zip(xof.chunks_exact(2)) {
            let x = u16::from_le_bytes((&*a).try_into().unwrap());
            let y = u16::from_le_bytes(b.try_into().unwrap());
            a.copy_from_slice(
                &if *neg {
                    x.wrapping_sub(y)
                } else {
                    x.wrapping_add(y)
                }
                .to_le_bytes(),
            );
        }
    }
    raw
}
// Differential only. Recompute the entire last signed block under the
// false input. Thus the compression rows AND public output pins are true.
// Only the counter constant or CV link should fail.
fn wrong_last(data: &[u8], parent: &[u8], child: &mut [u8], fault: &str) {
    use panzk_xorand::blake3::{blake3_hash_trace, compress_words};
    let mut root = blake3_hash_trace(data).0.pop().unwrap();
    if fault == "splice" {
        root.cv[0] ^= 1;
    }
    let counter = if fault == "counter" { 30 } else { 31 };
    let block = compress_words(
        &root.cv,
        &root.block_words,
        counter,
        root.block_len,
        root.flags,
    );
    for (j, y) in block.into_iter().enumerate() {
        for half in 0..2 {
            let i = 31 * 64 + 4 * j + 2 * half;
            let x = u16::from_le_bytes(parent[i..i + 2].try_into().unwrap());
            child[i..i + 2]
                .copy_from_slice(&x.wrapping_add((y >> (16 * half)) as u16).to_le_bytes());
        }
    }
}

// Bound each decoded workshop file before building large tables.
fn load(path: &str) -> Result<Vec<u8>, &'static str> {
    use std::io::Read;
    const MAX: u64 = 32 << 20;
    let mut v = Vec::new();
    fs::File::open(path)
        .map_err(|_| "missing file")?
        .take(MAX + 1)
        .read_to_end(&mut v)
        .map_err(|_| "file read")?;
    if v.len() as u64 > MAX {
        return Err("workshop file budget");
    }
    Ok(v)
}

fn main() -> Result<(), &'static str> {
    let args: Vec<_> = env::args().collect();
    if args.get(1).is_some_and(|op| op == "joint") {
        return joint::dispatch(&args[2..]);
    }
    // Hash oracle for the offline Python Origin.bank_proof differential.
    if args.get(1).map(String::as_str) == Some("keccak") {
        use sha3::{Digest, Keccak256};
        println!(
            "{}",
            hex::encode(Keccak256::digest(hex::decode(&args[2]).unwrap()))
        );
        return Ok(());
    }
    if args[1] == "bundle-subtrees" {
        return reuse::bundle(&args[2], &args[3..]);
    }
    if args[1] == "admit-classical-bundle" {
        return reuse::admit_bundle_at(std::path::Path::new(&args[2]), None, &args[3], true);
    }
    if args[1] == "admit-bundle" {
        return reuse::admit_bundle(std::path::Path::new(&args[2]), None, &args[3]);
    }
    if args[1] == "extend-subtrees" {
        let previous: Value = serde_json::from_slice(&load(&args[2])?).unwrap();
        return reuse::admit_bundle(std::path::Path::new(&args[3]), Some(&previous), &args[4]);
    }
    let started = Instant::now();
    let v: Value = serde_json::from_slice(&load(&args[2])?).unwrap();
    if args[1] == "enroll" {
        let registration = fragments::enroll(&v, &load(&args[3])?);
        use sha2::{Digest, Sha256};
        let bytes = fragments::canonical(&registration);
        let mut enrolled = v;
        enrolled["fragment_sha256"] = Value::String(hex::encode(Sha256::digest(&bytes)));
        fs::write(&args[4], bytes).unwrap();
        println!("{}", enrolled);
        return Ok(());
    }
    if args[1] == "subtrees" {
        let reg: Value = serde_json::from_slice(&load(&args[3])?).unwrap();
        let selected = args
            .get(5)
            .map(|p| serde_json::from_slice::<Value>(&load(p).unwrap()).unwrap());
        reuse::build_batch(&v, &reg, std::path::Path::new(&args[4]), selected.as_ref());
        return Ok(());
    }
    if args[1] == "admit-subtrees" {
        reuse::admit(&v, &load(&args[3])?, &args[4])?;
        return Ok(());
    }
    let parent = bytes(&v["parent_raw"]);
    assert_eq!(parent.len(), 2048);
    if matches!(
        args[1].as_str(),
        "export" | "public-export" | "reuse-export" | "cached-export"
    ) || args.get(4).is_some_and(|a| {
        matches!(
            a.as_str(),
            "fragment" | "frontier" | "reuse" | "cached" | "classical-reuse" | "classical-cached"
        )
    }) {
        return fragments::dispatch(&args, &v, &parent);
    }
    let images = decode_images(&v);
    let shared = args[4].as_str();
    assert!(matches!(
        shared,
        "repeat" | "prefix" | "shared" | "wide" | "joined" | "single" | "packed" | "columns"
    ));
    let now = Instant::now();
    if args[1] == "native" || args[1] == "replay" {
        let child = native(&images, parent.clone());
        eprintln!("native={:?}", now.elapsed());
        if args[1] == "replay" {
            let policy: Value = serde_json::from_slice(&load(&args[5])?).unwrap();
            gate::accept(&v, &policy, &child);
        } else {
            println!("{}", hex::encode(gate::bank(&v, &child)));
        }
    } else if args[1] == "prove" {
        let mut child = native(&images, parent.clone());
        let fault = args.get(5).map(String::as_str).unwrap_or("");
        assert!(matches!(fault, "" | "high" | "counter" | "splice"));
        if matches!(fault, "counter" | "splice") {
            assert!(images.len() == 1 && !images[0].0 && images[0].1.len() == 174);
            wrong_last(&images[0].1, &parent, &mut child, fault);
        }
        if fault == "high" {
            child[2047] ^= 128;
        }
        let proof = proof::run(&images, &parent, &child, shared, None, fault)?;
        child.extend(proof);
        eprintln!("archive={} prove={:?}", child.len(), now.elapsed());
        fs::write(&args[3], child).unwrap();
    } else {
        assert!(matches!(args[1].as_str(), "verify" | "accept"));
        let archive = load(&args[3])?;
        let (child, proof) = archive
            .split_at_checked(2048)
            .ok_or("missing child vector")?;
        proof::run(&images, &parent, child, shared, Some(proof), "")?;
        if args[1] == "accept" {
            let policy: Value = serde_json::from_slice(&load(&args[5])?).unwrap();
            gate::accept(&v, &policy, child);
        }
        eprintln!("verified={:?}", now.elapsed());
    }
    eprintln!("including input and gate={:?}", started.elapsed());
    Ok(())
}

fn decode_images(v: &Value) -> Vec<(bool, Vec<u8>)> {
    let mut images = vec![];
    let mut prev = vec![];
    assert!(v["changes"].as_array().unwrap().len() <= 65536);
    for row in v["changes"].as_array().unwrap() {
        let key = bytes(&row["key"]);
        assert!(key.len() == 32 && key > prev && row["old"] != row["new"]);
        assert!(row.get("old").is_some() && row.get("new").is_some());
        let old = images.len();
        prev = key.clone();
        for side in ["old", "new"] {
            let a = &row[side];
            if a.is_null() {
                continue;
            }
            let lamports = a["lamports"].as_u64().unwrap();
            assert!(lamports > 0);
            let owner = bytes(&a["owner"]);
            assert_eq!(owner.len(), 32);
            let mut buf = lamports.to_le_bytes().to_vec();
            buf.extend(bytes(&a["data"]));
            buf.push(a["executable"].as_bool().unwrap() as u8);
            buf.extend(owner);
            buf.extend(&key);

            images.push((side == "old", buf));
        }
        if images.len() == old + 2 {
            assert_ne!(images[old].1, images[old + 1].1, "cancelled image");
        }
    }
    assert!(!images.is_empty());
    images
}
