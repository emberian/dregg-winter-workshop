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
                || dst.checked_add(len).is_none_or(|end| end > INPUTS)
            {
                return Err("invalid dependency");
            }
        }
    }
    Ok(())
}

// Physical lane bits are the low bits of the slab index. Transpose both
// values and presence, retaining holes even when a copied value is zero.
fn transpose(rows: &[(Input, Input)]) -> Vec<(u64, u64)> {
    let n = rows.len();
    if n == 0 {
        return vec![];
    }
    let mut columns = vec![(0, 0); (n * INPUTS).div_ceil(64)];
    for (block, chunk) in rows.chunks(64).enumerate() {
        for w in 0..WORDS {
            let mut m = [0; 64];
            let mut v = [0; 64];
            for (i, (mask, value)) in chunk.iter().enumerate() {
                m[i] = mask[w];
                v[i] = value[w];
            }
            dsig_binfield::poly::transpose64(&mut m);
            dsig_binfield::poly::transpose64(&mut v);
            for j in 0..64.min(INPUTS - w * 64) {
                let p = (w * 64 + j) * n + 64 * block;
                columns[p / 64].0 |= m[j] << (p % 64);
                columns[p / 64].1 |= (v[j] & m[j]) << (p % 64);
            }
        }
    }
    columns
}

// Both sides derive every input source and the last 16,384 output positions.
// Verification never evaluates a BLAKE3 compression.
pub fn run(
    images: &[(bool, Vec<u8>)],
    parent: &[u8],
    child: &[u8],
    mode: &str,
    proof: Option<&[u8]>,
    fault: &str,
) -> Checked<Vec<u8>> {
    use sha2::{Digest, Sha256};
    // Bound memory before building lane templates, even for repeat mode.
    // Each chunk contributes ceil(bytes/64) calls and each parent adds
    // one. Replace the final call with 32 outputs, or repeat every tree.
    if images.is_empty() || parent.len() != 2048 || child.len() != 2048 {
        return Err("invalid transition dimensions");
    }
    // Two live sides may share most of their chunk tree (e.g. program
    // capitalization changes). Bound input expansion and proved work separately.
    let share = matches!(
        mode,
        "shared" | "wide" | "joined" | "single" | "packed" | "columns"
    );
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
    execute(&calls, ends, child, mode, proof, fault, &digest)
}

pub fn execute(
    calls: &[Call],
    ends: [usize; 32],
    child: &[u8],
    mode: &str,
    proof: Option<&[u8]>,
    fault: &str,
    digest: &[u8],
) -> Checked<Vec<u8>> {
    if child.len() != 2048 {
        return Err("invalid child");
    }
    let outputs: Vec<_> = ends
        .iter()
        .enumerate()
        .map(|(j, &node)| Port {
            node,
            start: 512,
            value: child[64 * j..64 * (j + 1)].to_vec(),
        })
        .collect();
    execute_ports(calls, &outputs, mode, proof, fault, digest)
}

pub struct Port {
    pub node: usize,
    pub start: usize,
    pub value: Vec<u8>,
}

// Use exactly the same Qrom128 geometry as the control. The new construction
// is experimental and does not inherit the native Fiat–Shamir argument.
fn suite(
    keccak: bool,
    vars: usize,
    _trace: bool,
) -> Checked<(BinTranscript, dsig_binfield::BinPcsParams)> {
    let params = dsig_binfield::BinPcsParams::for_target(vars, TARGET)
        .map_err(|_| "unsupported geometry")?;
    if !keccak {
        return Ok((BinTranscript::new(b"workshop/bank-signed-xof/v1"), params));
    }
    #[cfg(not(feature = "evm-bank"))]
    return Err("Keccak suite disabled");
    #[cfg(feature = "evm-bank")]
    {
        const DOMAIN: &[u8] = b"workshop/bank-signed-xof/keccak/v1";
        #[cfg(feature = "evm-trace")]
        if _trace {
            return Ok((
                BinTranscript::new_evm_traced(DOMAIN),
                params.with_keccak_merkle(),
            ));
        }
        Ok((BinTranscript::new_evm(DOMAIN), params.with_keccak_merkle()))
    }
}

#[derive(Default)]
pub struct Replay {
    pub tape: Vec<u8>,
    pub frame: String,
    pub trees: Vec<serde_json::Value>,
    pub statement: String,
}

pub fn execute_ports(
    calls: &[Call],
    outputs: &[Port],
    mode: &str,
    proof: Option<&[u8]>,
    fault: &str,
    digest: &[u8],
) -> Checked<Vec<u8>> {
    execute_recorded(calls, outputs, mode, proof, fault, digest, None)
}

pub fn execute_recorded(
    calls: &[Call],
    outputs: &[Port],
    mode: &str,
    mut proof: Option<&[u8]>,
    fault: &str,
    digest: &[u8],
    replay: Option<&mut Replay>,
) -> Checked<Vec<u8>> {
    use std::collections::BTreeMap;
    if calls.is_empty() || calls.len() > 65536 || outputs.is_empty() {
        return Err("invalid ports");
    }
    if outputs
        .iter()
        .any(|p| p.node >= calls.len() || !matches!((p.start, p.value.len()), (0, 32) | (512, 64)))
    {
        return Err("invalid output port");
    }
    let generated = mode == "joint-keccak";
    let keccak = generated || mode == "joint-keccak-full";
    if generated && (calls.len() > 8192 || digest.len() != 32) {
        return Err("generated wiring requires a single joint statement");
    }
    let mode = if keccak { "joint" } else { mode };
    if replay.is_some()
        && (!cfg!(feature = "evm-trace") || !keccak || proof.is_none() || calls.len() > 8192)
    {
        return Err("replay requires one Keccak verifier group and evm-trace");
    }
    validate_links(calls)?;
    let circuit = circuit();
    // Memory policy belongs to the caller, never the receipt.
    let limit = match mode {
        "joint" => 8192,
        "wide" => 1024,
        "joined" | "packed" => 2048,
        "single" | "columns" | "fragment" => 4096,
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
    let mut archive = vec![];
    eprintln!(
        "total_calls={} cut_bytes={}",
        calls.len(),
        exports.values().map(Vec::len).sum::<usize>()
    );
    #[cfg(feature = "evm-trace")]
    let mut replay = replay;
    for (idx, calls) in calls.chunks(limit).enumerate() {
        let base = idx * limit;
        let lanes = calls.len().next_power_of_two();
        let b = lanes.ilog2() as usize;
        let vars = SimdXorAndCo::segment_vars(&circuit, b);
        let layout = Layout::new(&[("xof", vars)]).unwrap();
        let co = SimdXorAndCo::new(&layout, "xof", &circuit, b, vec![]).unwrap();
        // Only storage order changes. Keep execution, cuts and counter
        // order topological. Cluster equal holes in the public bit mask so
        // entire 64-lane words can be pinned with a single descriptor.
        let mut physical: Vec<_> = (0..lanes).collect();
        if matches!(mode, "columns" | "fragment" | "joint") {
            let mut order: Vec<_> = (0..calls.len()).collect();
            order.sort_by_cached_key(|&i| {
                calls[i]
                    .links
                    .iter()
                    .filter(|link| link.1 >= base)
                    .map(|link| (link.0, link.3))
                    .collect::<Vec<_>>()
            });
            for (slot, logical) in order.into_iter().enumerate() {
                physical[logical] = slot;
            }
        }
        let pos = |l: usize, x| co.position(&layout, physical[l], x);
        let output = |l, j| pos(l, circuit.output_wire(j).unwrap());
        let mut wiring = Wiring::default();
        let mut words = if proof.is_none() {
            vec![0u64; layout.words()]
        } else {
            vec![]
        };
        let mut links = 0;
        let packed = matches!(mode, "packed" | "columns" | "fragment" | "joint");
        // Transpose public input constants into the slab's native lane order.
        // A hole in the mask belongs to a copy, never silently assert zero.
        let mut pins = if packed {
            vec![([0u64; WORDS], [0u64; WORDS]); lanes]
        } else {
            vec![]
        };
        for (lane, c) in calls.iter().enumerate() {
            let mut inputs = c.template();
            let mut mask = [u64::MAX; WORDS];
            // These bytes remain witness inputs. Their compression gates,
            // downstream links and signed outputs are still mandatory.
            let mut free = c.free;
            while free != 0 {
                let j = free.trailing_zeros() as usize;
                mask[4 + j / 8] &= !(255u64 << (8 * (j % 8)));
                free &= free - 1;
            }
            for &(dst, src, start, len) in &c.links {
                if src < base {
                    put_bits(&mut inputs, dst, &exports[&(src, start)]);
                    continue;
                }
                links += len;
                put_bits(&mut mask, dst, &[0; 64][..len / 8]);
                if packed {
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
                if !packed || proof.is_none() {
                    for j in 0..len {
                        let p = output(src - base, start + j);
                        if !packed {
                            wiring.equal(pos(lane, dst + j), p);
                        }
                        if proof.is_none() {
                            let i = dst + j;
                            inputs[i / 64] = (inputs[i / 64] & !(1u64 << (i % 64)))
                                | (((words[p / 64] >> (p % 64)) & 1) << (i % 64));
                        }
                    }
                }
            }
            if packed {
                pins[physical[lane]] = (mask, inputs);
            } else {
                for j in 0..INPUTS {
                    if mask[j / 64] >> (j % 64) & 1 != 0 {
                        wiring.fix(pos(lane, j), inputs[j / 64] >> (j % 64) & 1 != 0);
                    }
                }
            }
            if proof.is_none() {
                let mut inputs = expand(&inputs);
                if base + lane == outputs.last().unwrap().node {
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
        for (word, (mut mask, value)) in transpose(&pins).into_iter().enumerate() {
            if mask == u64::MAX {
                wiring.fix_word(64 * word, value, 64);
            } else if matches!(mode, "columns" | "fragment" | "joint") {
                while mask != 0 {
                    let j = mask.trailing_zeros() as usize;
                    let n = (mask >> j).trailing_ones() as usize;
                    wiring.fix_word(64 * word + j, value >> j, n);
                    mask &= !(((1u64 << n) - 1) << j);
                }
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
        for port in outputs {
            if port.node / limit != idx {
                continue;
            }
            let lane = port.node - base;
            for i in 0..port.value.len() * 8 {
                let p = output(lane, port.start + i);
                let expected = port.value[i / 8] >> (i % 8) & 1 != 0;
                if proof.is_none() && fault != "high" {
                    assert_eq!(words[p / 64] >> (p % 64) & 1 != 0, expected, "output port");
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
                #[cfg(test)]
                if fault == "cut" && src == 224 && start == 512 && j == 0 {
                    buf[0] ^= 1;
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
        let (mut t, params) = suite(keccak, layout.committed_vars(), replay.is_some())?;
        eprintln!(
            "suite={} vars={} queries={} pow={} folds={:?}",
            if keccak { "keccak-lab" } else { "native" },
            params.bit_vars,
            params.queries,
            params.pow_bits,
            params.fold_schedule
        );
        if let Some(wire) = proof.as_mut() {
            let steps =
                SimdXorAndProof::from_bytes(read(wire)?).ok_or("invalid SimdXorAndProof")?;
            let link = WiringProof::from_bytes(read(wire)?).ok_or("invalid WiringProof")?;
            let op = SlabOpening::from_bytes(read(wire)?).ok_or("invalid SlabOpening")?;

            let mut v =
                SlabVerifier::new_with_params(layout, &op.commitment, params, &stmt, &mut t)
                    .map_err(|_| "invalid commitment")?;
            v.run(&co, &steps, &mut t).map_err(|_| "invalid XOF rows")?;
            if generated {
                v.run(
                    &wiring.generated_by(digest.try_into().unwrap()),
                    &link,
                    &mut t,
                )
            } else {
                v.run(&wiring, &link, &mut t)
            }
            .map_err(|_| "invalid wiring")?;
            #[cfg(feature = "evm-trace")]
            if let Some(rec) = replay.as_deref_mut() {
                use dsig_field::keccak::keccak256;
                let (result, trees) =
                    dsig_binfield::pcs::with_keccak_merkle_witness(|| v.finish(&op, &mut t));
                result.map_err(|_| "invalid opening")?;
                if !trees
                    .iter()
                    .map(|tree| tree.root)
                    .eq(std::iter::once(op.commitment.root)
                        .chain(op.pcs.inner_roots.iter().copied()))
                {
                    return Err("replay root coverage");
                }
                rec.trees=trees.into_iter().map(|tree|serde_json::json!({
                    "tree_id":tree.tree_id,"height":tree.height,"root":hex::encode(tree.root),
                    "leaves":tree.leaves.iter().map(|(pos,v)|(*pos,hex::encode(v))).collect::<Vec<_>>(),
                    "siblings":tree.siblings.iter().map(hex::encode).collect::<Vec<_>>()
                })).collect();
                rec.statement = hex::encode(stmt);
                rec.frame = hex::encode(keccak256(t.evm_pending_frame().ok_or("missing frame")?));
                rec.tape = t
                    .take_evm_calls()
                    .ok_or("missing calls")?
                    .into_iter()
                    .flat_map(|c| c.to_replay_bytes())
                    .collect();
                continue;
            }
            v.finish(&op, &mut t).map_err(|_| "invalid opening")?;
        } else {
            let mut rng = XofRng::from_seed([17; 32]);
            let mut p = SlabProver::commit_with_params(layout, words, params, &stmt, &mut t)
                .map_err(|_| "commit failed")?;
            let steps = p.run(&co, &mut rng, &mut t).unwrap().to_bytes();
            let link = if generated {
                p.run(
                    &wiring.generated_by(digest.try_into().unwrap()),
                    &mut rng,
                    &mut t,
                )
            } else {
                p.run(&wiring, &mut rng, &mut t)
            }
            .unwrap()
            .to_bytes();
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
    fn forged_accumulator_cut_fails_even_with_consistent_consumer() {
        // Eight 32-counter roots fill slab zero. Every subsequent sum
        // starts from the transmitted bits. Forge the first coordinate
        // after the eighth root, then use the matching false endpoint.
        let images: Vec<_> = (1..=9).map(|x| (false, vec![x; 64])).collect();
        let parent = vec![0; 2048];
        let mut partial = crate::native(&images[..8], parent.clone());
        partial[0] ^= 1;
        let forged = crate::native(&images[8..], partial);
        assert_ne!(forged, crate::native(&images, parent.clone()));
        let wire = run(&images, &parent, &forged, "shared", None, "cut").unwrap();
        assert_eq!(
            run(&images, &parent, &forged, "shared", Some(&wire), ""),
            Err("invalid wiring")
        );
    }

    #[cfg(feature = "evm-bank")]
    #[test]
    fn generated_key_never_replaces_counter_and_copy_constraints() {
        // Give the wrong final block a matching public output, including
        // its contribution to the signed accumulator. The only lie is
        // inside the generated wiring. The arithmetic rows remain valid.
        let images = vec![(false, vec![7u8; 174])];
        let parent = vec![0; 2048];
        let (calls, ends) = plan(&images, &parent, true);
        let child = crate::native(&images, parent.clone());
        let mode = "joint-keccak";
        for fault in ["counter", "splice"] {
            let mut forged = child.clone();
            crate::wrong_last(&images[0].1, &parent, &mut forged, fault);
            assert_ne!(forged, child);
            let key = dsig_field::keccak::keccak256(&forged);
            let wire = execute(&calls, ends, &forged, mode, None, fault, &key).unwrap();
            assert_eq!(
                execute(&calls, ends, &forged, mode, Some(&wire), "", &key),
                Err("invalid wiring")
            );
        }
    }

    #[test]
    fn transposed_masks_preserve_every_live_bit_and_hole() {
        for n in [1, 2, 16, 32, 64, 128, 256] {
            let rows: Vec<(Input, Input)> = (0..n)
                .map(|i| {
                    let mask = core::array::from_fn(|j| 0xc51e3u64.rotate_left((i * 7 + j) as u32));
                    let val =
                        core::array::from_fn(|j| 0xb7d33c8u64.rotate_left((i + j * 13) as u32));
                    (mask, val)
                })
                .collect();
            let pins = transpose(&rows);
            for (i, (mask, value)) in rows.iter().enumerate() {
                for j in 0..INPUTS {
                    let p = j * n + i;
                    let m = mask[j / 64] >> (j % 64) & 1;
                    assert_eq!(pins[p / 64].0 >> (p % 64) & 1, m);
                    assert_eq!(
                        pins[p / 64].1 >> (p % 64) & 1,
                        (value[j / 64] >> (j % 64)) & m
                    );
                }
            }
        }
    }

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
