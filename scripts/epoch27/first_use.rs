// SPDX-License-Identifier: AGPL-3.0-or-later
//! Measure the projection scales needed by epoch.rs on the authenticated
//! public 27B checkpoint. See docs/notes/syndropil/first-use.md.
#![allow(dead_code)]
include!("weights.rs");
use bonsai_model::hadamard::f16_to_f32;
use sha2::{Digest, Sha256};
use std::io::Write;

const MODEL: &str = "e0fc5f3d47b9c926d52677d303b19df356a2376614b3e1cb9973865fc04ca431";
const INDEX: &str = "59fa482a47ccc6a0d930e81de89cd30fb1514489dbf95973c7c888f8b6a17c22";
const CACHE: &str = "8f68a175a0493c10a8495680169c75a05992c90ec4a8df4128e0054de2991597";
const OUTPUTS: usize = 3_899_392;
const CHUNK: usize = 1 << 20;

fn hash(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

fn max_bits(column: &[u8]) -> u16 {
    // Half floats are ordered by their encoding on this domain. Keep
    // validation for every block, including non-maximal negative scales.
    let mut max = 0u16;
    for b in column.chunks_exact(28) {
        let u = u16::from_le_bytes([b[26], b[27]]);
        assert!(u < 0x7c00 || u == 0x8000, "invalid PTQ1_0 scale");
        max = max.max(u & 0x7fff);
    }
    max
}

fn maxima(f: &mut File, index: &str, verify: bool) -> Vec<u8> {
    // Read disk order and write projection order, including fused matrices.
    let mut pieces = vec![];
    let mut base = 0;
    for line in index.lines() {
        let d: Vec<usize> = line
            .split_whitespace()
            .map(|s| s.parse().unwrap())
            .collect();
        assert!(d[0] > 0 && d[0] % 128 == 0 && d.len() % 2 == 1);
        for p in d[1..].chunks_exact(2) {
            pieces.push((p[0], d[0] / 128 * 28, p[1], base));
            base += p[1];
        }
    }
    assert_eq!(base, OUTPUTS);
    pieces.sort_unstable();
    let mut packed = vec![0u8; base * 2];
    let mut scratch = vec![0; CHUNK];
    let end = f.metadata().unwrap().len() as usize;
    let mut digest = Sha256::new();
    let mut cursor = 0;
    for (off, stride, n, out) in pieces.into_iter().chain([(end, 1, 0, 0)]) {
        assert!(off >= cursor);
        if verify {
            while cursor < off {
                let count = CHUNK.min(off - cursor);
                f.read_exact(&mut scratch[..count]).unwrap();
                digest.update(&scratch[..count]);
                cursor += count;
            }
        } else {
            f.seek(SeekFrom::Start(off as u64)).unwrap();
            cursor = off;
        }
        let rows = CHUNK / stride;
        for j in (0..n).step_by(rows) {
            let count = stride * rows.min(n - j);
            let buf = &mut scratch[..count];
            f.read_exact(buf).unwrap();
            if verify {
                digest.update(&*buf);
            }
            cursor += count;
            for (i, column) in buf.chunks_exact(stride).enumerate() {
                let dst = (out + j + i) * 2;
                packed[dst..dst + 2].copy_from_slice(&max_bits(column).to_le_bytes());
            }
        }
    }
    if verify {
        assert_eq!(format!("{:x}", digest.finalize()), MODEL);
    }
    packed
}

fn split_scales(b: &[u8], index: &str) -> Vec<Vec<f32>> {
    assert_eq!(hash(index.as_bytes()), INDEX);
    assert_eq!(hash(b), CACHE);
    let mut chunks = b.chunks_exact(2);
    let scales = index
        .lines()
        .map(|line| {
            let n = line
                .split_whitespace()
                .skip(2)
                .step_by(2)
                .map(|v| v.parse::<usize>().unwrap())
                .sum::<usize>();
            chunks
                .by_ref()
                .take(n)
                .map(|p| f16_to_f32(u16::from_le_bytes([p[0], p[1]])) / 127.)
                .collect()
        })
        .collect();
    assert_eq!(chunks.len(), 0);
    scales
}

/// Requires a previously authenticated GGUF. The maxima are independently pinned.
pub fn pinned_scales(f: &mut File, index: &str) -> Vec<Vec<f32>> {
    assert_eq!(hash(index.as_bytes()), INDEX);
    split_scales(&maxima(f, index, false), index)
}

/// Authenticate the public scale cache and restore each projection in order.
pub fn replay_scales(path: &str, index: &str) -> Vec<Vec<f32>> {
    split_scales(&std::fs::read(path).unwrap(), index)
}

fn main() {
    let start = Instant::now();
    let args: Vec<_> = std::env::args().collect();
    let idx = std::fs::read_to_string(&args[2]).unwrap();
    assert_eq!(hash(idx.as_bytes()), INDEX);
    let model = || File::open(&args[1]).unwrap();
    let path = &args[4];
    let scales: Vec<Vec<f32>> = match &args[3][..] {
        "old" => {
            let mut f = model();
            idx.lines()
                .map(|line| columns(&mut f, line).scales)
                .collect()
        }
        "publish" => {
            let bytes = maxima(&mut model(), &idx, true);
            let mut cache = File::create_new(path).unwrap();
            cache.write_all(&bytes).unwrap();
            cache.sync_all().unwrap();
            split_scales(&bytes, &idx)
        }
        "pinned" => pinned_scales(&mut model(), &idx),
        "replay" => replay_scales(path, &idx),
        _ => panic!("old|publish|pinned|replay"),
    };
    let elapsed = start.elapsed().as_secs_f64();
    assert_eq!(scales.len(), 256);
    assert_eq!(scales.iter().map(Vec::len).sum::<usize>(), OUTPUTS);
    let mut digest = Sha256::new();
    for s in scales.iter().flatten() {
        digest.update(s.to_le_bytes());
    }
    println!(
        "{} scales={} elapsed_s={elapsed:.6} fp32_sha256={:x}",
        args[3],
        OUTPUTS,
        digest.finalize()
    );
}
