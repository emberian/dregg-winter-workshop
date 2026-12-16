use crate::plan::*;
use dsig_binfield::{BinTarget, BinTranscript};
use dsig_field::rng::XofRng;
use dsig_slab::{Layout, SlabOpening, SlabProver, SlabVerifier, Wiring, WiringProof};
use panzk_xorand::{SimdXorAndCo, SimdXorAndProof};

const TARGET: BinTarget = BinTarget::Qrom128;

fn frame(out: &mut Vec<u8>, part: &[u8]) {
    out.extend((part.len() as u32).to_le_bytes());
    out.extend(part);
}
fn read<'a>(bytes: &mut &'a [u8]) -> &'a [u8] {
    let n = u32::from_le_bytes(bytes[..4].try_into().unwrap()) as usize;
    let (part, tail) = bytes[4..].split_at(n);
    *bytes = tail;
    part
}

// Both sides derive every input source and the last 16,384 output positions.
// Verification never evaluates a BLAKE3 compression.
pub fn run(
    images: &[(bool, Vec<u8>)],
    parent: &[u8],
    child: &[u8],
    mode: &str,
    mut proof: Option<&[u8]>,
    fault: &str,
) -> Vec<u8> {
    use sha2::{Digest, Sha256};
    use std::collections::BTreeMap;
    let (calls, ends) = plan(images, parent, mode != "repeat");
    let (calls, ends) = if matches!(mode, "shared" | "wide" | "joined" | "single") {
        intern(calls, ends)
    } else {
        (calls, ends)
    };
    let circuit = circuit();
    // Memory policy belongs to the caller, never the receipt.
    let limit = match mode {
        "wide" => 1024,
        "joined" => 2048,
        "single" => 4096,
        _ => 256,
    };
    let mut exports = BTreeMap::new();
    for (i, c) in calls.iter().enumerate() {
        for &(_, src, start, len) in &c.links {
            if src / limit != i / limit {
                exports.entry((src, start)).or_insert(vec![0u8; len / 8]);
            }
        }
    }
    let mut header = Sha256::new();
    header.update(mode.as_bytes());
    for (neg, data) in images {
        header.update([*neg as u8]);
        header.update((data.len() as u64).to_le_bytes());
        header.update(data);
    }
    header.update(parent);
    header.update(child);
    let digest = header.finalize();
    let mut archive = vec![];
    eprintln!(
        "total_calls={} cut_bytes={}",
        calls.len(),
        exports.values().map(Vec::len).sum::<usize>()
    );
    for (idx, calls) in calls.chunks(limit).enumerate() {
        let base = idx * limit;
        let lanes = calls.len().next_power_of_two();
        let b = lanes.ilog2() as usize;
        let vars = SimdXorAndCo::segment_vars(&circuit, b);
        let layout = Layout::new(&[("xof", vars)]).unwrap();
        let co = SimdXorAndCo::new(&layout, "xof", &circuit, b, vec![]).unwrap();
        let pos = |l, x| co.position(&layout, l, x);
        let output = |l, j| pos(l, circuit.output_wire(j).unwrap());
        let mut wiring = Wiring::default();
        let mut words = if proof.is_none() {
            vec![0u64; layout.words()]
        } else {
            vec![]
        };
        let mut links = 0;
        for (lane, c) in calls.iter().enumerate() {
            let mut inputs = c.bits.clone();
            let mut bound = vec![false; inputs.len()];
            for &(dst, src, start, len) in &c.links {
                for j in 0..len {
                    if src < base {
                        let bit = exports[&(src, start)][j / 8] >> (j % 8) & 1 != 0;
                        inputs[dst + j] = bit;
                        continue;
                    }
                    let p = output(src - base, start + j);
                    wiring.equal(pos(lane, dst + j), p);
                    bound[dst + j] = true;
                    links += 1;
                    if proof.is_none() {
                        inputs[dst + j] = (words[p / 64] >> (p % 64)) & 1 != 0;
                    }
                }
            }
            for (j, &v) in inputs.iter().enumerate() {
                if !bound[j] {
                    wiring.fix(pos(lane, j), v);
                }
            }
            if proof.is_none() {
                if base + lane == ends[31] {
                    if fault == "counter" {
                        inputs[24 * 32] = false;
                    }
                    if fault == "splice" {
                        inputs[0] ^= true;
                    }
                }
                for (x, v) in circuit.eval(&inputs).into_iter().enumerate() {
                    let p = pos(lane, x);
                    words[p / 64] |= (v as u64) << (p % 64);
                }
            }
        }
        if proof.is_none() {
            let pad = circuit.eval(&vec![false; circuit.inputs()]);
            for l in calls.len()..lanes {
                for (x, &v) in pad.iter().enumerate() {
                    let p = pos(l, x);
                    words[p / 64] |= (v as u64) << (p % 64);
                }
            }
        }
        for (j, &last) in ends.iter().enumerate() {
            if last / limit != idx {
                continue;
            }
            let lane = last - base;
            for i in 0..512 {
                let p = output(lane, 512 + i);
                let expected = child[64 * j + i / 8] >> (i % 8) & 1 != 0;
                if proof.is_none() && fault != "high" {
                    assert_eq!(
                        words[p / 64] >> (p % 64) & 1 != 0,
                        expected,
                        "signed output"
                    );
                }
                wiring.fix(p, expected);
            }
        }
        let mut stmt = digest.to_vec();
        stmt.extend((idx as u64).to_le_bytes());
        // Exact cut positions and lengths come from the verifier's DAG. Both
        // adjacent proofs pin the same bytes. Fan-out exports a value once.
        for (&(src, start), buf) in exports
            .iter_mut()
            .filter(|((src, _), _)| *src / limit == idx)
        {
            if let Some(wire) = proof.as_mut() {
                let (head, tail) = wire.split_at(buf.len());
                buf.copy_from_slice(head);
                *wire = tail;
            }
            for j in 0..buf.len() * 8 {
                let p = output(src - base, start + j);
                if proof.is_none() {
                    buf[j / 8] |= (((words[p / 64] >> (p % 64)) & 1) as u8) << (j % 8);
                }
                wiring.fix(p, buf[j / 8] >> (j % 8) & 1 != 0);
            }
            archive.extend_from_slice(buf);
            stmt.extend_from_slice(buf);
        }
        eprintln!(
            "calls={} lanes={lanes} rows={} padded={} links={links} statement={}",
            calls.len(),
            calls.len() * circuit.rows().len(),
            lanes << circuit.row_vars(),
            stmt.len()
        );
        let mut t = BinTranscript::new(b"workshop/bank-signed-xof/v1");
        if let Some(wire) = proof.as_mut() {
            let steps = SimdXorAndProof::from_bytes(read(wire)).unwrap();
            let link = WiringProof::from_bytes(read(wire)).unwrap();
            let op = SlabOpening::from_bytes(read(wire)).unwrap();

            let mut v = SlabVerifier::new(layout, &op.commitment, TARGET, &stmt, &mut t).unwrap();
            v.run(&co, &steps, &mut t).unwrap();
            v.run(&wiring, &link, &mut t).unwrap();
            v.finish(&op, &mut t).unwrap();
        } else {
            let mut rng = XofRng::from_seed([17; 32]);
            let mut p = SlabProver::commit(layout, words, TARGET, &stmt, &mut t).unwrap();
            let steps = p.run(&co, &mut rng, &mut t).unwrap().to_bytes();
            let link = p.run(&wiring, &mut rng, &mut t).unwrap().to_bytes();
            let op = p.open(&mut t).unwrap().to_bytes();
            eprintln!(
                "steps={} link={} opening={}",
                steps.len(),
                link.len(),
                op.len()
            );

            for part in [steps, link, op] {
                frame(&mut archive, &part);
            }
        }
    }
    if let Some(wire) = proof {
        assert!(wire.is_empty());
    }
    archive
}
