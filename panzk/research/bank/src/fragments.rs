//! Public, transferable changes. Payload omission is not a hiding protocol.
//! The receiver enrolls an approved program once, independently of the prover.
use super::*;
use blake3::hazmat::{HasherExt, left_subtree_len};
use plan::View;
use serde_json::json;
use sha2::{Digest, Sha256};
use solana_pubkey::Pubkey;

// Pin sorted object order explicitly even if another consumer enables
// serde_json/preserve_order. Arrays (including old/new roles) keep order.
pub fn canonical(v: &Value) -> Vec<u8> {
    let mut sorted = v.clone();
    sorted.sort_all_objects();
    serde_json::to_vec(&sorted).unwrap()
}

fn loader() -> Pubkey {
    "BPFLoaderUpgradeab1e11111111111111111111111"
        .parse()
        .unwrap()
}
fn program_data(program: &[u8]) -> Pubkey {
    assert_eq!(program.len(), 32);
    Pubkey::find_program_address(&[program], &loader()).0
}

// Freeze every subtree off the first chunk. The raw CVs are computed
// with their original input offsets. Only the low 8 lamport bytes vary.
pub fn enroll(anchor: &Value, elf: &[u8]) -> Value {
    assert_eq!(hex::encode(Sha256::digest(elf)), anchor["elf"]);
    let pd = program_data(&bytes(&anchor["program"]));
    let mut image = vec![0; 8];
    image.extend(3u32.to_le_bytes());
    image.extend(0u64.to_le_bytes());
    image.push(1);
    image.extend([0; 32]); // workshop genesis upgrade authority
    image.extend(elf);
    image.push(0);
    image.extend(loader().to_bytes());
    image.extend(pd.to_bytes());
    assert!(image.len() > 1024);
    let mut end = image.len();
    let mut siblings = vec![];
    while end > 1024 {
        let split = left_subtree_len(end as u64) as usize;
        let cv = blake3::Hasher::new()
            .set_input_offset(split as u64)
            .update(&image[split..end])
            .finalize_non_root();
        siblings.push(hex::encode(cv));
        end = split;
    }
    siblings.reverse();
    json!({"version":1,"genesis":anchor["genesis"],"program":anchor["program"],"elf":anchor["elf"],
           "length":image.len(),"prefix":hex::encode(&image[8..1024]),"siblings":siblings})
}

pub fn frontier_xof(first: &[u8], siblings: &[[u8; 32]], out: &mut [u8; 2048]) {
    use blake3::hazmat::{Mode, merge_subtrees_non_root, merge_subtrees_root_xof};
    assert_eq!(first.len(), 1024);
    let (top, inner) = siblings.split_last().unwrap();
    let mut left = blake3::Hasher::new().update(first).finalize_non_root();
    for sib in inner {
        left = merge_subtrees_non_root(&left, sib, Mode::Hash);
    }
    merge_subtrees_root_xof(&left, top, Mode::Hash).fill(out);
}

const SIDES: [&str; 2] = ["old", "new"];

// Do not copy other source fields (e.g. a duplicate witness or record).
pub fn manifest(edge: &Value, reg: &Value, public: bool) -> Value {
    let mut out = json!({});
    for field in [
        "slot",
        "version",
        "genesis",
        "program",
        "elf",
        "signature",
        "bitmap",
        "block",
        "footer",
        "parent_raw",
        "parent_inner",
        "signatures",
        "last",
        "changes",
    ] {
        out[field] = edge[field].clone();
    }
    let pd = hex::encode(program_data(&bytes(&reg["program"])).to_bytes());
    for row in out["changes"].as_array_mut().unwrap() {
        let data = SIDES.map(|s| {
            if row[s].is_null() {
                vec![]
            } else {
                bytes(&row[s]["data"])
            }
        });
        let pivot = data[0]
            .iter()
            .zip(&data[1])
            .position(|(x, y)| x != y)
            .unwrap_or(0);
        // Optional aliasing of complete interior chunks. No caller can
        // name a CV or supply a residual. Both uses get one set of wires.
        let end = ((data[0].len() + 8) / 1024) * 1024;
        if !public
            && row["key"] != pd
            && data[0].len() == data[1].len()
            && end > 1024
            && data[0][1016..end - 8] == data[1][1016..end - 8]
        {
            row["same_middle"] = json!(true);
        }
        for (s, buf) in SIDES.into_iter().zip(data) {
            if row[s].is_null() {
                continue;
            }
            let a = &row[s];
            let mut item =
                json!({"owner":a["owner"],"lamports":a["lamports"],"executable":a["executable"]});
            if row["key"] == pd {
                assert_eq!(buf.len() + 73, reg["length"].as_u64().unwrap() as usize);
                assert_eq!(buf[..45], bytes(&reg["prefix"])[..45]);
                assert_eq!(hex::encode(Sha256::digest(&buf[45..])), reg["elf"]);
                item["deployment"] = json!(true);
            } else if !public && buf.len() > 128 {
                item["body"] = json!([buf.len(), pivot, buf[pivot]]);
            } else {
                item["data"] = a["data"].clone();
            }
            row[s] = item;
        }
    }
    out
}

// Build a canonical representative for the public positions. If both
// payloads are omitted, they must expose the SAME coordinate. Hence a
// different representative implies different actual preimages.
fn prepare(
    edge: &Value,
    reg: &Value,
    full: Option<&Value>,
    public: bool,
    checked: Option<&reuse::Checked>,
) -> (Vec<(bool, Vec<u8>)>, Vec<View>) {
    assert_eq!(reg["version"], 1);
    assert_eq!(reg["genesis"], edge["genesis"]);
    let program = bytes(&reg["program"]);
    let pd = program_data(&program).to_bytes();
    let mut expanded = edge.clone();
    let mut found = [false; 2];
    let mut views = vec![];
    let mut remaining = 3_500_000usize;
    for row in expanded["changes"].as_array_mut().unwrap() {
        let key = bytes(&row["key"]);
        let same = row["same_middle"] == true;
        if same {
            assert!(row["old"]["body"].is_array() && row["new"]["body"].is_array());
            assert_eq!(row["old"]["body"][0], row["new"]["body"][0]);
        }
        let mut disclosed = None;
        for s in SIDES {
            let a = &mut row[s];
            if a.is_null() {
                continue;
            }
            if key == pd {
                assert!(
                    a["deployment"] == true && a.get("data").is_none() && a.get("body").is_none()
                );
                assert_eq!(bytes(&a["owner"]), loader().to_bytes());
                assert_eq!(a["executable"], false);
                found[0] |= s == "new";
                a["data"] = reg["prefix"].clone();
                assert_eq!(bytes(&a["data"]).len(), 1016);
                let siblings = reg["siblings"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|v| bytes(v).try_into().unwrap())
                    .collect();
                views.push(View::Frontier(siblings));
            } else if let Some(body) = a.get("body") {
                assert!(!public && a.get("data").is_none() && a.get("deployment").is_none());
                let [n, i, b]: [usize; 3] = serde_json::from_value(body.clone()).unwrap();
                assert!(n > 128 && i < n && b < 256);
                remaining = remaining.checked_sub(n).unwrap();
                assert_eq!(*disclosed.get_or_insert(i), i);
                let mut buf = vec![0; n];
                buf[i] = b as u8;
                a["data"] = json!(hex::encode(buf));
                if a.get("imports").is_some() {
                    assert!(!same);
                    views.push(View::Reused {
                        pivot: i,
                        imports: reuse::imports(a, checked.expect("missing certificate")),
                    });
                } else {
                    views.push(View::Body {
                        pivot: i,
                        same_middle: same && s == "new",
                    });
                }
            } else {
                assert!(a.get("deployment").is_none());
                assert!(public || bytes(&a["data"]).len() <= 128);
                views.push(View::Literal);
            }
            if key == program && s == "new" {
                let mut ptr = 2u32.to_le_bytes().to_vec();
                ptr.extend(pd);
                assert_eq!(bytes(&a["data"]), ptr);
                assert_eq!(bytes(&a["owner"]), loader().to_bytes());
                assert_eq!(a["executable"], true);
                found[1] = true;
            }
        }
    }
    assert_eq!(found, [true, true]);
    let mut images = decode_images(&expanded);
    assert_eq!(images.len(), views.len());
    if let Some(src) = full {
        let originals = decode_images(src);
        assert_eq!(images.len(), originals.len());
        for (img, actual) in images.iter_mut().zip(originals) {
            assert_eq!(img.0, actual.0);
            assert_eq!(&img.1[img.1.len() - 32..], &actual.1[actual.1.len() - 32..]);
            img.1 = actual.1;
        }
    }
    let mut budget = 65_536usize;
    for ((_, data), view) in images.iter_mut().zip(&views) {
        if matches!(view, View::Frontier(_)) {
            data.truncate(1024);
        }
        let cost = match view {
            View::Frontier(siblings) => 16 + siblings.len() + 31,
            _ => data.len().div_ceil(64) + data.len().div_ceil(1024) + 31,
        };
        budget = budget.checked_sub(cost).unwrap();
    }
    (images, views)
}

pub fn dispatch(args: &[String], v: &Value, parent: &[u8]) -> Result<(), &'static str> {
    let start = Instant::now();
    let proving = matches!(
        args[1].as_str(),
        "export" | "public-export" | "reuse-export" | "cached-export"
    );
    let public = args[1] == "public-export" || (!proving && args[4] == "frontier");
    let policy: Value =
        serde_json::from_slice(&load(if proving { &args[3] } else { &args[5] })?).unwrap();
    let reg = if proving {
        &policy
    } else {
        &policy["registration"]
    };
    for label in ["program", "elf"] {
        if let Some(value) = v.get(label) {
            if value != &reg[label] {
                return Err("deployment label mismatch");
            }
        }
    }
    let batch = if args[1] == "cached-export" || (!proving && args[4] == "cached") {
        let trusted: Value = serde_json::from_slice(&load(&args[6])?).unwrap();
        Some(reuse::restore(&trusted))
    } else if args[1] == "reuse-export" || (!proving && args[4] == "reuse") {
        let dir = std::path::Path::new(&args[6]);
        let ports: Value =
            serde_json::from_slice(&load(dir.join("ports.json").to_str().unwrap())?).unwrap();
        Some(reuse::verify(
            &ports,
            &load(dir.join("proof.bin").to_str().unwrap())?,
        )?)
    } else {
        None
    };
    let mut projected;
    let edge = if proving {
        projected = manifest(v, reg, public);
        if batch.is_some() {
            reuse::collect(
                v,
                &mut projected,
                &mut Default::default(),
                &mut Default::default(),
            );
        }
        &projected
    } else {
        assert_eq!(args[1], if public { "replay" } else { "accept" });
        assert_eq!(
            hex::encode(Sha256::digest(canonical(reg))),
            policy["fragment_sha256"],
            "unapproved deployment fragment"
        );
        let routes = policy["routes"].as_array().ok_or("missing routes")?;
        if routes.is_empty() {
            return Err("empty request");
        }
        for route in routes {
            assert_eq!(route["program"], reg["program"]);
        }
        v
    };
    let (images, views) = prepare(edge, reg, proving.then_some(v), public, batch.as_ref());
    if public {
        let child = accumulate(&images, parent.to_vec(), &views);
        if proving {
            assert_eq!(child, native(&decode_images(v), parent.to_vec()));
            fs::write(&args[4], serde_json::to_vec(edge).unwrap()).unwrap();
        } else {
            gate::accept(v, &policy, &child);
        }
        return Ok(());
    }
    let (calls, ends) = plan::project(&images, parent, true, &views);
    let (calls, ends) = plan::intern(calls, ends);
    let archive = if proving {
        native(&decode_images(v), parent.to_vec())
    } else {
        load(&args[3])?
    };
    let (child, wire) = archive.split_at_checked(2048).ok_or("missing child")?;
    let mut h = Sha256::new();
    h.update(b"PanZK/fragment/v1");
    h.update(canonical(&json!([reg, edge["changes"]])));
    h.update(parent);
    h.update(child);
    let proof = proof::execute(
        &calls,
        ends,
        child,
        "fragment",
        (!proving).then_some(wire),
        "",
        &h.finalize(),
    )?;
    if proving {
        let dir = std::path::Path::new(&args[4]);
        fs::create_dir(dir).unwrap();
        fs::write(
            dir.join("manifest.json"),
            serde_json::to_vec(&edge).unwrap(),
        )
        .unwrap();
        fs::write(dir.join("proof.bin"), [child, &proof].concat()).unwrap();
    } else {
        gate::accept(v, &policy, child);
    }
    eprintln!("fragment elapsed={:?}", start.elapsed());
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn approved_right_subtrees_survive_different_balances() {
        for len in [1025, 2048, 2049, 5119, 8192, 9403] {
            let elf: Vec<_> = (0..len - 118).map(|i| (i * 43) as u8).collect();
            let program = [7; 32];
            let anchor = json!({"program":hex::encode(program),"genesis":hex::encode([9;32]),"elf":hex::encode(Sha256::digest(&elf))});
            let reg = enroll(&anchor, &elf);
            let paths: Vec<[u8; 32]> = reg["siblings"]
                .as_array()
                .unwrap()
                .iter()
                .map(|cv| bytes(cv).try_into().unwrap())
                .collect();
            for amount in [1u64, 12345, u64::MAX] {
                let mut image = amount.to_le_bytes().to_vec();
                image.extend(3u32.to_le_bytes());
                image.extend([0; 8]);
                image.push(1);
                image.extend([0; 32]);
                image.extend(&elf);
                image.push(0);
                image.extend(loader().to_bytes());
                image.extend(program_data(&program).to_bytes());
                assert_eq!(image.len(), len);
                let mut first = amount.to_le_bytes().to_vec();
                first.extend(bytes(&reg["prefix"]));
                let mut result = [0; 2048];
                frontier_xof(&first, &paths, &mut result);
                assert_eq!(result.to_vec(), native(&[(false, image)], vec![0; 2048]));
            }
        }
    }

    #[test]
    fn omitted_payload_is_witness_except_for_the_disclosed_byte() {
        let parent = vec![11; 2048];
        for n in [129, 951, 952, 1024, 2048] {
            let pivot = n - 1;
            let view = [View::Body {
                pivot,
                same_middle: false,
            }];
            let data: Vec<_> = (0..n + 73).map(|i| (i * 71) as u8).collect();
            let mut blank = data.clone();
            blank[8..8 + pivot].fill(0);
            let full = vec![(true, data)];
            let redacted = vec![(true, blank)];
            let plan = |images: &[(bool, Vec<u8>)]| {
                let (nodes, ends) = plan::project(images, &parent, true, &view);
                plan::intern(nodes, ends)
            };
            let (nodes, ends) = plan(&full);
            let (check, last) = plan(&redacted);
            assert_eq!(ends, last);
            assert_eq!(nodes.len(), check.len());
            let child = native(&full, parent.clone());
            let good = proof::execute(&nodes, ends, &child, "fragment", None, "", b"test").unwrap();
            proof::execute(&check, last, &child, "fragment", Some(&good), "", b"test").unwrap();
            let mut lie = redacted;
            lie[0].1[8 + pivot] ^= 1;
            let (bad, last) = plan(&lie);
            // Same transcript header. Only the actual wiring distinguishes this claim.
            assert!(
                proof::execute(&bad, last, &child, "fragment", Some(&good), "", b"test").is_err()
            );
        }
    }
}
