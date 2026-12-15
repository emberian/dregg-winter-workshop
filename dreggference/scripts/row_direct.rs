// Local prover for the direct Osaka control. No Cargo workspace build.
// Input is 32 rows of 456 coefficients as packed two-limb GF64 values.
#![allow(dead_code)]
#[path = "../../dsig-v2/crates/dsig-solana-wire/src/keccak.rs"]
mod wire;
use std::io::{self, Read, Write};
use wire::host_keccak256 as hash;

const N: usize = 1 << 18;
const W: usize = 456;
const ROWS: usize = 32;

fn mul(mut x: u32, mut y: u32) -> u32 {
    let mut z = 0;
    for _ in 0..32 {
        z ^= x & 0u32.wrapping_sub(y & 1);
        x = (x << 1) ^ (0x8d & 0u32.wrapping_sub(x >> 31));
        y >>= 1;
    }
    z
}

fn scale(x: u64, y: u32) -> u64 {
    mul(x as u32, y) as u64 | (mul((x >> 32) as u32, y) as u64) << 32
}

fn inverse(x: u32) -> u32 {
    let mut r = x;
    for _ in 0..30 {
        r = mul(mul(r, r), x);
    }
    r = mul(r, r);
    assert_eq!(mul(x, r), 1);
    r
}

// The normalized additive polynomials L_i vanish on [0,2^i) and
// L_i(2^i)=1. Evaluate a novel-basis expansion in nine butterfly layers.
fn coords() -> [[u32; 19]; 9] {
    let mut v = [[0; 19]; 9];
    for i in 0..19 {
        v[0][i] = 1 << i;
    }
    for i in 1..9 {
        let p = v[i - 1][i];
        let k = inverse(mul(p, p) ^ p);
        for j in i..19 {
            let x = v[i - 1][j];
            v[i][j] = mul(mul(x, x) ^ x, k);
        }
        assert_eq!(v[i][i], 1);
    }
    v
}

fn commit() {
    let mut data = vec![0; ROWS * W * 8];
    io::stdin().read_exact(&mut data).unwrap();
    let mut cols = vec![[0u8; 256]; N];
    let phi = coords();
    let mut block = [0u64; 512];
    let mut twiddles = [0u32; 512];
    for base in (0..N).step_by(512) {
        for s in (0..9).rev() {
            let width = 1 << s;
            for begin in (0..512).step_by(2 * width) {
                let mut point = (N + base + begin) as u32;
                let mut x = 0;
                while point != 0 {
                    x ^= phi[s][point.trailing_zeros() as usize];
                    point &= point - 1;
                }
                twiddles[begin + width] = x;
            }
        }
        for (row, chunk) in data.chunks_exact(W * 8).enumerate() {
            for (i, w) in chunk.chunks_exact(8).enumerate() {
                block[i] = u64::from_be_bytes(w.try_into().unwrap());
            }
            block[W..].fill(0);
            for s in (0..9).rev() {
                let width = 1 << s;
                for begin in (0..512).step_by(width * 2) {
                    let x = twiddles[begin + width];
                    for i in begin..begin + width {
                        block[i] ^= scale(block[i + width], x);
                        block[i + width] ^= block[i];
                    }
                }
            }
            for i in 0..512 {
                cols[base + i][8 * row..8 * row + 8].copy_from_slice(&block[i].to_be_bytes());
            }
        }
    }
    let mut tree = vec![[0; 32]; 2 * N];
    for (i, col) in cols.iter().enumerate() {
        let mut buf = [0; 260];
        buf[..4].copy_from_slice(&(i as u32).to_be_bytes());
        buf[4..].copy_from_slice(col);
        tree[N + i] = hash(&buf);
    }
    for level in 1..=18 {
        let size = N >> level;
        for i in 0..size {
            let mut buf = [0; 68];
            buf[..4].copy_from_slice(&((level << 24) | i as u32).to_be_bytes());
            buf[4..36].copy_from_slice(&tree[2 * (size + i)]);
            buf[36..].copy_from_slice(&tree[2 * (size + i) + 1]);
            tree[size + i] = hash(&buf);
        }
    }
    let mut out = io::BufWriter::new(io::stdout().lock());
    out.write_all(tree.as_flattened()).unwrap();
    out.write_all(cols.as_flattened()).unwrap();
}

// A fixed 42-column wire rejects repeated query indices. Search past a
// candidate nonce with a duplicate instead of changing the query count.
fn distinct_queries(seed: [u8; 32]) -> bool {
    let mut frame = [0u8; 64];
    frame[..32].copy_from_slice(&seed);
    let mut seen = [0usize; 42];
    for i in 0..seen.len() {
        frame[63] = i as u8;
        let h = hash(&frame);
        let index = u32::from_be_bytes(h[28..].try_into().unwrap()) as usize % N;
        if seen[..i].contains(&index) {
            return false;
        }
        seen[i] = index;
    }
    true
}

fn main() {
    if std::env::args().nth(1).as_deref() == Some("nonce") {
        let mut msg = [0; 40];
        io::stdin().read_exact(&mut msg[..32]).unwrap();
        for nonce in 0u64.. {
            msg[32..].copy_from_slice(&nonce.to_be_bytes());
            let h = hash(&msg);
            if h[29] & 3 == 0 && h[30] == 0 && h[31] == 0 && distinct_queries(h) {
                io::stdout().write_all(&msg[32..]).unwrap();
                return;
            }
        }
    } else {
        commit();
    }
}
