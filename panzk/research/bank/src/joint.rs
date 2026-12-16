//! A fresh witness for one or two independently selected bank transitions.
//! Every signed accumulator has its own seed and 32 output ports. Neither
//! state continuity nor the identity of the authorized chain is inferred.
use super::*;
use blake3::hazmat::HasherExt;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, HashMap};
use std::path::Path;

type Check<T> = Result<T, &'static str>;

fn json(path: &str) -> Check<Value> {
    serde_json::from_slice(&load(path)?).map_err(|_| "invalid json")
}

// A site can cover only complete interior BLAKE3 chunks of the payload.
// The default vector is recomputed by the receiver at the actual offset.
// Reject inconsistent disclosures, and never hardwire a changed subtree.
fn zero_sites(
    images: &[(bool, Vec<u8>)],
    views: &mut [plan::View],
    proving: bool,
    zeros: &mut BTreeMap<(usize, usize), [u8; 32]>,
) -> Check<()> {
    for ((_, image), view) in images.iter().zip(views) {
        let plan::View::Body { pivot, .. } = *view else {
            continue;
        };
        let mut imports = Vec::new();
        for (at, len) in reuse::sites(image.len()) {
            if image[at..at + len].iter().any(|&x| x != 0) {
                return Err(if proving {
                    "nonzero interior: use general mode"
                } else {
                    "nonzero disclosed pivot"
                });
            }
            let cv = zeros.entry((at, len)).or_insert_with(|| {
                blake3::Hasher::new()
                    .set_input_offset(at as u64)
                    .update(&vec![0; len])
                    .finalize_non_root()
            });
            imports.push((at, len, *cv));
        }
        *view = plan::View::Reused { pivot, imports };
    }
    Ok(())
}

#[derive(Default)]
struct Joint {
    calls: Vec<plan::Call>,
    public: HashMap<plan::Call, usize>,
    outputs: Vec<proof::Port>,
}

impl Joint {
    fn add(&mut self, calls: Vec<plan::Call>, ends: [usize; 32], child: &[u8]) {
        // First intern within each bank. Local witness origin indices
        // repeat across banks. Never compare or alias them across plans.
        let (local, ends) = plan::intern(calls, ends);
        let mut map = Vec::with_capacity(local.len());
        let before = self.calls.len();
        for mut node in local {
            for (_, src, _, _) in &mut node.links {
                // Only dependencies on earlier calls can be remapped.
                assert!(*src < map.len(), "non-topological plan");
                *src = map[*src];
            }
            let id = if node.free == 0 {
                *self.public.entry(node.clone()).or_insert_with(|| {
                    self.calls.push(node);
                    self.calls.len() - 1
                })
            } else {
                self.calls.push(node);
                self.calls.len() - 1
            };
            map.push(id);
        }
        for (node, value) in ends.into_iter().zip(child.chunks_exact(64)) {
            self.outputs.push(proof::Port {
                node: map[node],
                start: 512,
                value: value.to_vec(),
            });
        }
        eprintln!("local={} added={}", map.len(), self.calls.len() - before);
    }
}

// joint prove|verify general|zero registration.json jobs.json packet
// jobs is receiver-controlled on verification and never read from packet.
pub(crate) fn dispatch(args: &[String]) -> Check<()> {
    let (args, trace_dir) = match args {
        [op, mode, _, _, _, dir]
            if op == "verify" && mode.starts_with("keccak-") && cfg!(feature = "evm-trace") =>
        {
            (&args[..5], Some(Path::new(dir)))
        }
        _ => (args, None),
    };
    let [op, mode, registration, jobs, dir] = args else {
        return Err("joint arguments");
    };
    let proving = match op.as_str() {
        "prove" => true,
        "verify" => false,
        _ => return Err("bad operation"),
    };
    // The receiver selects the suite and shape, never the packet.
    let (keccak, shape) = match mode.strip_prefix("keccak-") {
        #[cfg(feature = "evm-bank")]
        Some(shape) => (true, shape),
        #[cfg(not(feature = "evm-bank"))]
        Some(_) => return Err("rebuild with evm-bank for the Keccak experiment"),
        None => (false, mode.as_str()),
    };
    let explicit = keccak && shape.starts_with("full-");
    let shape = if explicit { &shape[5..] } else { shape };
    if !matches!(shape, "general" | "zero" | "zero-local") {
        return Err("unknown joint mode");
    }
    let reg = json(registration)?;
    let jobs = json(jobs)?;
    let requests = jobs["banks"].as_array().ok_or("requests")?;
    if !(1..=2).contains(&requests.len()) {
        return Err("expected one or two banks");
    }
    let pin = Sha256::digest(fragments::canonical(&reg));
    if jobs["fragment_sha256"] != hex::encode(pin) {
        return Err("deployment pin");
    }
    let packet = Path::new(dir);
    let proof_path = packet.join("proof.bin");
    let edge_path = packet.join("manifest.json");
    let (mut edges, mut children, wire) = if proving {
        (vec![], vec![], vec![])
    } else {
        let edges = json(edge_path.to_str().unwrap())?
            .as_array()
            .ok_or("manifest")?
            .clone();
        if edges.len() != requests.len() {
            return Err("count");
        }
        let mut all = load(proof_path.to_str().unwrap())?;
        let n = 2048 * requests.len();
        if all.len() <= n {
            return Err("short wire");
        }
        let wire = all.split_off(n);
        (edges, all, wire)
    };
    let started = Instant::now();
    let mut dag = Joint::default();
    let mut zeros = BTreeMap::new();
    let mut seen = std::collections::BTreeSet::new();
    for (i, req) in requests.iter().enumerate() {
        let full = if proving {
            let v = json(req["source"].as_str().ok_or("source")?)?;
            children.extend(native(&decode_images(&v), bytes(&v["parent_raw"])));
            edges.push(fragments::manifest(&v, &reg, false));
            Some(v)
        } else {
            None
        };
        let e = &edges[i];
        for k in ["program", "genesis", "elf"] {
            if e[k] != reg[k] {
                return Err("wrong deployment");
            }
        }
        let parent = bytes(&e["parent_raw"]);
        if parent.len() != 2048 {
            return Err("parent dimensions");
        }
        let child = &children[2048 * i..2048 * (i + 1)];
        let key = gate::bank(e, child);
        if req["bank"] != hex::encode(key) || req["last"] != e["last"] || !seen.insert(key) {
            return Err("bank binding");
        }
        if req["slot"] != e["slot"] || req["block"] != e["block"] {
            return Err("header binding");
        }
        if req["routes"].as_array().is_none_or(|rs| {
            rs.is_empty()
                || rs
                    .iter()
                    .any(|r| r["program"] != reg["program"] || r["genesis"] != reg["genesis"])
        }) {
            return Err("wrong route");
        }
        let (images, mut views) = fragments::prepare(e, &reg, full.as_ref(), false, None);
        if shape != "general" {
            zero_sites(&images, &mut views, proving, &mut zeros)?;
        }
        let (calls, ends) = plan::project(&images, &parent, true, &views);
        // Control retaining all operations across bank boundaries.
        if shape == "zero-local" {
            dag.public.clear();
        }
        dag.add(calls, ends, child);
    }
    if dag.calls.len() > 8192 || dag.outputs.len() != 32 * requests.len() {
        return Err("single opening budget");
    }
    let mut h = Sha256::new();
    if keccak && !explicit {
        // The recipe covers every public input to projection, interning,
        // lane assignment, links and pins. Bump on any compiler change.
        h.update(b"PanZK/joint-bank/generated-wiring/v1");
    } else {
        h.update(b"PanZK/joint-bank/v1");
    }
    h.update(pin);
    h.update(fragments::canonical(&serde_json::json!([mode, edges])));
    h.update(&children);
    eprintln!(
        "banks={} ports={} constants={} plan_us={}",
        requests.len(),
        dag.outputs.len(),
        zeros.len(),
        started.elapsed().as_micros()
    );
    let mut replay = proof::Replay::default();
    let proof = proof::execute_recorded(
        &dag.calls,
        &dag.outputs,
        if explicit {
            "joint-keccak-full"
        } else if keccak {
            "joint-keccak"
        } else {
            "joint"
        },
        (!proving).then_some(wire.as_slice()),
        "",
        &h.finalize(),
        trace_dir.map(|_| &mut replay),
    )?;
    if proving {
        fs::create_dir(packet).map_err(|_| "new packet directory required")?;
        fs::write(edge_path, fragments::canonical(&Value::Array(edges)))
            .map_err(|_| "manifest write")?;
        children.extend(proof);
        fs::write(proof_path, children).map_err(|_| "proof write")?;
    } else {
        let answers = edges
            .iter()
            .zip(requests)
            .zip(children.chunks_exact(2048))
            .map(|((e, r), child)| gate::answer(e, r, child))
            .collect::<Vec<_>>();
        if let Some(dir) = trace_dir {
            // Only export public verifier inputs after the entire request succeeds.
            fs::create_dir(dir).map_err(|_| "new trace directory required")?;
            fs::write(
                dir.join("trees.json"),
                serde_json::to_vec(&replay.trees).unwrap(),
            )
            .map_err(|_| "tree write")?;
            fs::write(dir.join("tape.bin"), &replay.tape).map_err(|_| "tape write")?;
            fs::write(dir.join("frame.hex"), &replay.frame).map_err(|_| "frame write")?;
            fs::write(dir.join("statement.hex"), &replay.statement)
                .map_err(|_| "statement write")?;
        }
        println!("{}", Value::Array(answers));
    }
    eprintln!("total_us={}", started.elapsed().as_micros());
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bank_local_free_origins_never_alias() {
        // A complete interior payload is different from a public cell
        // with the same representative bytes, even on two zero images.
        let images = vec![(false, vec![0; 4096])];
        let mut joint = Joint::default();
        for _ in 0..2 {
            let (calls, ends) = plan::project(&images, &[0; 2048], true, &[plan::View::Literal]);
            joint.add(calls, ends, &[0; 2048]);
        }
        let n = joint.calls.len();
        assert_eq!(joint.outputs[0].node, joint.outputs[32].node);
        for _ in 0..2 {
            let (calls, ends) = plan::project(
                &images,
                &[0; 2048],
                true,
                &[plan::View::Body {
                    pivot: 0,
                    same_middle: false,
                }],
            );
            joint.add(calls, ends, &[0; 2048]);
        }
        assert!(joint.calls.len() > n);
        assert_ne!(joint.outputs[64].node, joint.outputs[96].node);
    }

    #[test]
    fn dirty_middle_requires_actual_compression() {
        let mut data = vec![0; 4169];
        data[2049] = 1;
        let images = vec![(false, data)];
        let mut views = [plan::View::Body {
            pivot: 2049 - 8,
            same_middle: false,
        }];
        assert!(zero_sites(&images, &mut views, true, &mut BTreeMap::new()).is_err());
        assert!(zero_sites(&images, &mut views, false, &mut BTreeMap::new()).is_err());
        let (calls, _) = plan::project(&images, &[0; 2048], true, &views);
        assert!(calls.iter().any(|c| c.free != 0));
    }
}
