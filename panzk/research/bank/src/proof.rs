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
type Checked<T> = Result<T, &'static str>;
fn take<'a>(bytes: &mut &'a [u8], n: usize) -> Checked<&'a [u8]> {
    let (head, rest) = bytes.split_at_checked(n).ok_or("truncated proof")?;
    *bytes = rest;
    Ok(head)
}
fn read<'a>(bytes: &mut &'a [u8]) -> Checked<&'a [u8]> {
    let n = u32::from_le_bytes(take(bytes, 4)?.try_into().unwrap());
    take(bytes, n as usize)
}

// Templates are compiler-derived, never decoded from the archive.
// Keep the export key unambiguous even if new call kinds are added.
fn validate_links(calls: &[Call]) -> Checked<()> {
    for (i, c) in calls.iter().enumerate() {
        for &(dst, src, start, len) in &c.links {
            if src >= i
                || !matches!((start, len), (0, 256) | (512, 512))
                || dst.checked_add(len).is_none_or(|end| end > c.bits.len())
            {
                return Err("invalid dependency");
            }
        }
    }
    Ok(())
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
) -> Checked<Vec<u8>> {
    use sha2::{Digest, Sha256};
    use std::collections::BTreeMap;
    // Bound memory before building lane templates, even for repeat mode.
    // Each chunk contributes ceil(bytes/64) calls and each parent adds
    // one. Replace the final call with 32 outputs, or repeat every tree.
    if images.is_empty() || parent.len() != 2048 || child.len() != 2048 {
        return Err("invalid transition dimensions");
    }
    // Two live sides may share most of their chunk tree (e.g. program
    // capitalization changes). Bound input expansion and proved work separately.
    let share = matches!(mode, "shared" | "wide" | "joined" | "single" | "packed");
    let budget = 65_536;
    let input_budget = if share { 2 * budget } else { budget };
    let mut count = 0;
    for (_, data) in images {
        if data.is_empty() {
            return Err("empty image");
        }
        let tree = data.len().div_ceil(64) + data.len().div_ceil(1024) - 1;
        count += if mode == "repeat" {
            32 * tree
        } else {
            tree + 31
        };
        if count > input_budget {
            return Err("workshop compression budget");
        }
    }
    let (calls, ends) = plan(images, parent, mode != "repeat");
    assert_eq!(count, calls.len(), "schedule cost");
    let (calls, ends) = if share {
        intern(calls, ends)
    } else {
        (calls, ends)
    };
    if calls.len() > budget {
        return Err("workshop compression budget");
    }
    validate_links(&calls)?;
    let circuit = circuit();
    // Memory policy belongs to the caller, never the receipt.
    let limit = match mode {
        "wide" => 1024,
        "joined" | "packed" => 2048,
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
        let packed = mode == "packed";
        // Transpose public input constants into the slab's native lane order.
        // A hole in the mask belongs to a copy, never silently assert zero.
        let mut pins = if packed {
            vec![(0u64, 0u64); (lanes * circuit.inputs()).div_ceil(64)]
        } else {
            vec![]
        };
        for (lane, c) in calls.iter().enumerate() {
            let mut inputs = c.bits.clone();
            let mut bound = vec![false; inputs.len()];
            for &(dst, src, start, len) in &c.links {
                if packed && src >= base {
                    // CV outputs are consecutive. Sum pins alternate with carry
                    // gates inside each u16 and have no carry at the boundary.
                    let run = if start == 0 { 256 } else { 16 };
                    assert_eq!(len % run, 0);
                    for j in (0..len).step_by(run) {
                        let p = output(src - base, start + j);
                        let stride = output(src - base, start + j + 1) - p;
                        assert!(
                            (0..run).all(|i| output(src - base, start + j + i) == p + i * stride)
                        );
                        wiring.equal_strided(p, stride, pos(lane, dst + j), lanes, run, 1);
                    }
                }
                for j in 0..len {
                    if src < base {
                        let bit = exports[&(src, start)][j / 8] >> (j % 8) & 1 != 0;
                        inputs[dst + j] = bit;
                        continue;
                    }
                    let p = output(src - base, start + j);
                    if !packed {
                        wiring.equal(pos(lane, dst + j), p);
                    }
                    bound[dst + j] = true;
                    links += 1;
                    if proof.is_none() {
                        inputs[dst + j] = (words[p / 64] >> (p % 64)) & 1 != 0;
                    }
                }
            }
            for (j, &v) in inputs.iter().enumerate() {
                if !bound[j] {
                    let p = pos(lane, j);
                    if packed {
                        pins[p / 64].0 |= 1 << (p % 64);
                        pins[p / 64].1 |= (v as u64) << (p % 64);
                    } else {
                        wiring.fix(p, v);
                    }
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
        for (word, (mut mask, value)) in pins.into_iter().enumerate() {
            if mask == u64::MAX {
                wiring.fix_word(64 * word, value, 64);
            } else {
                while mask != 0 {
                    let j = mask.trailing_zeros() as usize;
                    wiring.fix(64 * word + j, (value >> j) & 1 != 0);
                    mask &= mask - 1;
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
                let cut = take(wire, buf.len())?;
                buf.copy_from_slice(cut);
            }
            for j in 0..buf.len() * 8 {
                let p = output(src - base, start + j);
                if proof.is_none() {
                    buf[j / 8] |= (((words[p / 64] >> (p % 64)) & 1) as u8) << (j % 8);
                }
                wiring.fix(p, buf[j / 8] >> (j % 8) & 1 != 0);
            }
            if proof.is_none() {
                archive.extend_from_slice(buf);
            }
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
            let steps =
                SimdXorAndProof::from_bytes(read(wire)?).ok_or("invalid SimdXorAndProof")?;
            let link = WiringProof::from_bytes(read(wire)?).ok_or("invalid WiringProof")?;
            let op = SlabOpening::from_bytes(read(wire)?).ok_or("invalid SlabOpening")?;

            let mut v = SlabVerifier::new(layout, &op.commitment, TARGET, &stmt, &mut t)
                .map_err(|_| "invalid commitment")?;
            v.run(&co, &steps, &mut t).map_err(|_| "invalid XOF rows")?;
            v.run(&wiring, &link, &mut t)
                .map_err(|_| "invalid wiring")?;
            v.finish(&op, &mut t).map_err(|_| "invalid opening")?;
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
    if proof.is_some_and(|wire| !wire.is_empty()) {
        return Err("trailing proof");
    }
    Ok(archive)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reject_forward_and_mis_sized_cuts() {
        let (mut nodes, _) = plan(&[(false, vec![0; 174])], &[0; 2048], true);
        validate_links(&nodes).unwrap();
        nodes[1].links[0].1 = 2;
        assert_eq!(validate_links(&nodes), Err("invalid dependency"));
        nodes[1].links[0] = (0, 0, 0, 512);
        assert_eq!(validate_links(&nodes), Err("invalid dependency"));
        assert_eq!(
            run(
                &[(false, vec![])],
                &[0; 2048],
                &[0; 2048],
                "shared",
                None,
                ""
            ),
            Err("empty image")
        );
    }

    #[test]
    fn full_packed_column_and_signed_accumulator_link() {
        // Two exact one-block messages give 64 lanes. Deliberately use
        // short primitive inputs here so counter 31 is in a full word.
        let images = vec![(true, vec![1; 64]), (false, vec![2; 64])];
        let parent = vec![0u8; 2048];
        let child = crate::native(&images, parent.clone());
        let honest = run(&images, &parent, &child, "packed", None, "").unwrap();
        run(&images, &parent, &child, "packed", Some(&honest), "").unwrap();
        let mut bad_child = child;
        let previous = crate::native(&images[..1], parent.clone());
        crate::wrong_last(&images[1].1, &previous, &mut bad_child, "counter");
        let bad = run(&images, &parent, &bad_child, "packed", None, "counter").unwrap();
        assert_eq!(
            run(&images, &parent, &bad_child, "packed", Some(&bad), ""),
            Err("invalid wiring")
        );
    }
}
