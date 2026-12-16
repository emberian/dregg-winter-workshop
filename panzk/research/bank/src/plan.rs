//! A verifier-derived DAG. No hash evaluations or witness-supplied indices in scheduling.
use panzk_xorand::{Circuit, Lin, Row, blake3::*};

const SIGN: usize = BLAKE3_INPUT_BITS;
const ACC: usize = SIGN + 1;
pub const INPUTS: usize = ACC + 512;

// Move intermediate wires to make room for a signed 32-coordinate accumulator.
// Carry majority(a,b,c) = c XOR ((a XOR c) AND (b XOR c)).
pub fn circuit() -> Circuit {
    let shift = |x: u32| if x < SIGN as u32 { x } else { x + 513 };
    let lift = |x: &Lin| Lin {
        c: x.c,
        ws: x.ws.iter().copied().map(shift).collect(),
    };
    let base = blake3_compress();
    let mut rows: Vec<_> = base
        .rows()
        .iter()
        .map(|r| Row {
            out: shift(r.out),
            a: lift(&r.a),
            b: lift(&r.b),
            c: lift(&r.c),
        })
        .collect();
    let mut outputs: Vec<_> = base.outputs().iter().map(lift).collect();
    let sign = Lin::wire(SIGN as u32);
    for j in 0..32 {
        let mut carry = sign.clone();
        for i in 16 * j..16 * j + 16 {
            let a = Lin::wire((ACC + i) as u32);
            let b = outputs[i].xor(&sign);
            let out = (INPUTS + rows.len()) as u32;
            rows.push(Row {
                out,
                a: Lin::zero(),
                b: Lin::zero(),
                c: a.xor(&b).xor(&carry),
            });
            outputs.push(Lin::wire(out));
            if i % 16 != 15 {
                rows.push(Row {
                    out: out + 1,
                    a: a.xor(&carry),
                    b: b.xor(&carry),
                    c: carry,
                });
                carry = Lin::wire(out + 1);
            }
        }
    }
    Circuit::from_rows(INPUTS, rows, outputs).unwrap()
}

#[derive(Clone, Hash, Eq, PartialEq)]
pub struct Call {
    block: [u8; 64],
    pub free: u64,
    // Symbolic identity of omitted input bytes. Live data is never
    // consulted to decide which witness variables the verifier equates.
    origin: Option<(usize, usize)>,
    offset: Option<usize>,
    counter: u64,
    length: u32,
    flags: u32,
    subtract: bool,
    initial: [u8; 64],
    // (input offset, producer lane, producer output offset, width)
    pub links: Vec<(usize, usize, usize, usize)>,
}

pub const WORDS: usize = INPUTS.div_ceil(64);
pub type Input = [u64; WORDS];

pub fn put_bits(words: &mut Input, start: usize, bytes: &[u8]) {
    // All dependencies are whole words, but ACC begins after the sign bit.
    assert_eq!(bytes.len() % 8, 0);
    let shift = start % 64;
    for (i, chunk) in bytes.chunks_exact(8).enumerate() {
        let value = u64::from_le_bytes(chunk.try_into().unwrap());
        let j = i + start / 64;
        words[j] = (words[j] & !(u64::MAX << shift)) | (value << shift);
        if shift != 0 {
            words[j + 1] = (words[j + 1] & (u64::MAX << shift)) | (value >> (64 - shift));
        }
    }
}

pub fn expand(words: &Input) -> [bool; INPUTS] {
    core::array::from_fn(|i| words[i / 64] >> (i % 64) & 1 != 0)
}

impl Call {
    pub fn template(&self) -> Input {
        let mut words = [0; WORDS];
        put_bits(&mut words, 0, &digest_bytes(&IV));
        put_bits(&mut words, 256, &self.block);
        words[12] = self.counter;
        words[13] = self.length as u64 | ((self.flags as u64) << 32);
        words[14] = self.subtract as u64;
        put_bits(&mut words, ACC, &self.initial);
        words
    }
}
fn call(block: &[u8], counter: u64, flags: u32) -> Call {
    let mut buf = [0; 64];
    buf[..block.len()].copy_from_slice(block);
    Call {
        block: buf,
        free: 0,
        origin: None,
        offset: None,
        counter,
        length: block.len() as u32,
        flags,
        subtract: false,
        initial: [0; 64],
        links: vec![],
    }
}
fn push(calls: &mut Vec<Call>, c: Call) -> usize {
    calls.push(c);
    calls.len() - 1
}

// The largest power-of-two strict prefix is BLAKE3's left subtree.
fn tree(calls: &mut Vec<Call>, data: &[u8], chunk: u64) -> Call {
    tree_import(calls, data, chunk, &[])
}

pub type Import = (usize, usize, [u8; 32]);
fn tree_import(calls: &mut Vec<Call>, data: &[u8], chunk: u64, imports: &[Import]) -> Call {
    if data.len() > 1024 {
        let split = data.len().next_power_of_two() / 2;
        let mut parent = call(&[0; 64], 0, PARENT);
        for (begin, part, counter) in [
            (0, &data[..split], chunk),
            (32, &data[split..], chunk + (split / 1024) as u64),
        ] {
            if let Some((_, _, cv)) = imports
                .iter()
                .find(|&&(at, len, _)| at == counter as usize * 1024 && len == part.len())
            {
                parent.block[begin..begin + 32].copy_from_slice(cv);
            } else {
                let c = tree_import(calls, part, counter, imports);
                let source = push(calls, c);
                parent.links.push((256 + 8 * begin, source, 0, 256));
            }
        }
        return parent;
    }
    let mut prev = None;
    for (i, block) in data.chunks(64).enumerate() {
        let last = (i + 1) * 64 >= data.len();
        let flags = if i == 0 { CHUNK_START } else { 0 } | if last { CHUNK_END } else { 0 };
        let mut c = call(block, chunk, flags);
        c.offset = Some(chunk as usize * 1024 + 64 * i);
        if let Some(p) = prev {
            c.links.push((0, p, 0, 256));
        }
        if last {
            return c;
        }
        prev = Some(push(calls, c));
    }
    unreachable!("positive account encoding")
}

pub enum View {
    Literal,
    Body { pivot: usize, same_middle: bool },
    Frontier(Vec<[u8; 32]>),
    Reused { pivot: usize, imports: Vec<Import> },
}

pub fn plan(images: &[(bool, Vec<u8>)], parent: &[u8], shared: bool) -> (Vec<Call>, [usize; 32]) {
    project(images, parent, shared, &[])
}

pub fn project(
    images: &[(bool, Vec<u8>)],
    parent: &[u8],
    shared: bool,
    views: &[View],
) -> (Vec<Call>, [usize; 32]) {
    let mut calls = vec![];
    let mut ends = [0; 32];
    for (idx, (neg, data)) in images.iter().enumerate() {
        let begin = calls.len();
        let imports = match views.get(idx) {
            Some(View::Reused { imports, .. }) => imports.as_slice(),
            _ => &[],
        };
        let mut root = tree_import(&mut calls, data, 0, imports);
        match views.get(idx) {
            None | Some(View::Literal) => {}
            Some(View::Body { pivot, .. }) | Some(View::Reused { pivot, .. }) => {
                let same_middle = matches!(
                    views.get(idx),
                    Some(View::Body {
                        same_middle: true,
                        ..
                    })
                );
                // Leaf compression calls appear in byte order, interspersed
                // with parent nodes. The 65-byte suffix keeps the root block
                // outside the payload, so no free data repeats across counters.

                for node in calls[begin..].iter_mut().chain(std::iter::once(&mut root)) {
                    if node.flags & PARENT != 0 {
                        continue;
                    }
                    let offset = node.offset.unwrap();
                    let mut at = offset;
                    for j in 0..node.length as usize {
                        if (8..data.len() - 65).contains(&at) && at != 8 + pivot {
                            node.free |= 1 << j;
                        }
                        at += 1;
                    }
                    if node.free != 0 {
                        // Only complete chunks strictly inside the body.
                        let chunk = offset / 1024;
                        let owner =
                            if same_middle && chunk > 0 && (chunk + 1) * 1024 <= data.len() - 65 {
                                idx - 1
                            } else {
                                idx
                            };
                        node.origin = Some((owner, offset));
                    }
                }

                assert_eq!(root.free, 0);
            }
            Some(View::Frontier(right)) => {
                assert_eq!(data.len(), 1024);
                assert!(!right.is_empty());
                for cv in right {
                    let left = push(&mut calls, root);
                    let mut block = [0; 64];
                    block[32..].copy_from_slice(cv);
                    root = call(&block, 0, PARENT);
                    root.links.push((256, left, 0, 256));
                }
            }
        }
        for (j, end) in ends.iter_mut().enumerate() {
            let mut c = if shared || j == 0 {
                root.clone()
            } else {
                tree(&mut calls, data, 0)
            };
            c.flags |= ROOT;
            c.counter = j as u64;
            c.subtract = *neg;
            if idx == 0 {
                c.initial.copy_from_slice(&parent[64 * j..64 * (j + 1)]);
            } else {
                c.links.push((ACC, *end, 512, 512));
            }
            *end = push(&mut calls, c);
        }
    }
    (calls, ends)
}

// One existential non-root subtree. Offset and length are public and
// enter the root statement. Output is the first eight compression words.
pub fn subtree(bytes: &[u8], offset: usize) -> (Vec<Call>, usize) {
    assert!(offset % 1024 == 0 && bytes.len().is_power_of_two() && bytes.len() >= 1024);
    assert!(offset % bytes.len() == 0);
    let mut nodes = vec![];
    let root = tree(&mut nodes, bytes, (offset / 1024) as u64);
    let last = push(&mut nodes, root);
    for node in &mut nodes {
        if let Some(pos) = node.offset {
            node.free = if node.length == 64 {
                u64::MAX
            } else {
                (1u64 << node.length) - 1
            };
            node.origin = Some((0, pos));
        }
    }
    (nodes, last)
}

// Public structural sharing only. Never deduplicate by an alleged output hash.
// A changed dependency gets a different index even with identical block bytes.
pub fn intern(calls: Vec<Call>, mut ends: [usize; 32]) -> (Vec<Call>, [usize; 32]) {
    let mut ids = vec![];
    let mut unique = vec![];
    let mut seen = std::collections::HashMap::new();
    for mut call in calls {
        for (_, src, _, _) in &mut call.links {
            *src = ids[*src];
        }
        let mut key = call.clone();
        if key.free != 0 {
            assert!(key.origin.is_some());
            for j in 0..64 {
                if key.free >> j & 1 != 0 {
                    key.block[j] = 0;
                }
            }
        }
        let id = *seen.entry(key).or_insert_with(|| push(&mut unique, call));
        ids.push(id);
    }
    for x in &mut ends {
        *x = ids[*x];
    }
    (unique, ends)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn equal_suffix_with_different_predecessors_stays_distinct() {
        let a = vec![0; 174];
        let mut b = a.clone();
        b[0] = 1;
        let (calls, ends) = plan(&[(false, a), (false, b)], &[0; 2048], true);
        assert_eq!(calls[1].template(), calls[35].template());
        assert_ne!(calls[1].links, calls[35].links);
        assert_eq!(intern(calls, ends).0.len(), 68);
    }

    #[test]
    fn every_root_bit_and_signed_coordinate_matches_native() {
        let circuit = circuit();
        // Nonzero history, exact chunk boundary, incomplete and unbalanced trees.
        let mut expected = [0xa5u8; 2048];
        let images: Vec<_> = [174, 1024, 1025, 3072, 4097]
            .into_iter()
            .enumerate()
            .map(|(i, n)| {
                (
                    i % 2 != 0,
                    (0..n).map(|j| (j * 17 + i) as u8).collect::<Vec<_>>(),
                )
            })
            .collect();
        let (nodes, ends) = plan(&images, &expected, true);
        let (nodes, _) = intern(nodes, ends);
        let mut outputs: Vec<Vec<bool>> = vec![];
        let mut roots = 0;
        let mut xof = [0u8; 2048];
        for node in nodes {
            let mut inputs = expand(&node.template());
            for (dst, src, off, n) in node.links {
                inputs[dst..dst + n].copy_from_slice(&outputs[src][off..off + n]);
            }
            let out = circuit.output_bits(&circuit.eval(&inputs));
            if inputs[27 * 32 + 3] {
                let (negative, data) = &images[roots / 32];
                let counter = roots % 32;
                if counter == 0 {
                    ::blake3::Hasher::new()
                        .update(data)
                        .finalize_xof()
                        .fill(&mut xof);
                }
                for j in 0..32 {
                    let idx = 64 * counter + j * 2;
                    let word = |b: &[u8]| u16::from_le_bytes([b[idx], b[idx + 1]]);
                    let bits = |start| {
                        (0..16).fold(0u16, |acc, i| {
                            acc | (u16::from(out[start + 16 * j + i]) << i)
                        })
                    };
                    let y = word(&xof);
                    assert_eq!(bits(0), y);
                    let x = word(&expected);
                    let value = if *negative {
                        x.wrapping_sub(y)
                    } else {
                        x.wrapping_add(y)
                    };
                    assert_eq!(bits(512), value);
                    expected[idx..idx + 2].copy_from_slice(&value.to_le_bytes());
                }
                roots += 1;
            }
            outputs.push(out);
        }
        assert_eq!(roots, 32 * images.len());
    }
}
