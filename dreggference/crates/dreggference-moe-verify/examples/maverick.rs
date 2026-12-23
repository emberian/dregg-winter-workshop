// SPDX-License-Identifier: AGPL-3.0-or-later
//! One routed block at the shape of Llama 4 Maverick's (5120 wide, experts 8192 wide, one of 128 experts and the
//! shared one for each request) with generated weights, and a two-output head.
//!
//!   maverick audit <requests>...           all 128 experts in the release; the verifier reads the weights it needs
//!   maverick open <requests>...            one expert and the shared one, committed; the verifier has a root
//!   maverick open=<width> <requests>...    the same with experts of another width: the full one takes 21 GiB
//!
//! `DSIG_THREADS` sets the threads. A block has no attention, and the numbers are of one block.
use std::borrow::Cow;
use std::collections::BTreeMap;
use std::sync::{Arc, Mutex};
use std::time::Instant;

use dreggference_moe_verify::net::{Shape, Tables, DOWN};
use dreggference_moe_verify::receipt::*;
use dsig_projection::mxfp4::Mxfp4;
use dsig_projection::release::{BlockSource, Manifest, MatrixId, MatrixShape, TileCommitments, DENSE};
use dsig_projection::{Result as Checked, WeightFormat};

const CELLS: usize = 24;
const CONTEXT: [u8; 32] = [7; 32];

fn next(s: &mut u64) -> u64 {
    *s = s.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let z = (*s ^ *s >> 30).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    let z = (z ^ z >> 27).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ z >> 31
}

type Kept = BTreeMap<(MatrixId, usize, usize), Arc<Vec<u8>>>;

/// Weights that are a function of their place. Tiles read while `keep` is set stay in memory, like a loaded model's.
#[derive(Default)]
struct Generated {
    keep: bool,
    kept: Mutex<Kept>,
}

fn blocks(m: &MatrixShape, start: usize, rows: usize) -> Vec<u8> {
    let mut b = vec![0; Mxfp4::block_bytes(rows, m.cols)];
    dsig_field::par::for_each_aligned_chunk_mut(&mut b, Mxfp4::block_bytes(1, m.cols), 64, |at, part| {
        for (r, row) in part.chunks_exact_mut(Mxfp4::block_bytes(1, m.cols)).enumerate() {
            let row_number = (start + at / Mxfp4::block_bytes(1, m.cols) + r) as u64;
            let mut s = u64::from(m.id.expert) << 40 ^ u64::from(m.id.slot) << 32 ^ row_number;
            for blk in row.chunks_exact_mut(17) {
                blk[..8].copy_from_slice(&next(&mut s).to_le_bytes());
                blk[8..16].copy_from_slice(&next(&mut s).to_le_bytes());
                // Weights near 1/64: a row of a 5120-wide matrix has a product near 1.
                blk[16] = 119 + (s >> 60 & 3) as u8;
            }
        }
    });
    b
}

impl BlockSource for Generated {
    type Format = Mxfp4;

    fn read_rows(&self, m: &MatrixShape, start: usize, rows: usize) -> Checked<Cow<'_, [u8]>> {
        if !self.keep {
            return Ok(Cow::Owned(blocks(m, start, rows)));
        }
        let mut kept = self.kept.lock().unwrap();
        let b = kept.entry((m.id, start, rows)).or_insert_with(|| Arc::new(blocks(m, start, rows))).clone();
        Ok(Cow::Owned(b.to_vec()))
    }
}

fn kib(key: &str) -> u64 {
    let s = std::fs::read_to_string("/proc/self/status").unwrap_or_default();
    s.lines().find(|l| l.starts_with(key)).and_then(|l| l.split_whitespace().nth(1)?.parse().ok()).unwrap_or(0)
}

fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1e3
}

fn requests(n: usize, d: usize) -> Vec<i16> {
    let mut s = 5;
    (0..n * d).map(|_| (next(&mut s) % 1021) as i16 - 510).collect()
}

fn window(shape: &Shape, tables: &Tables, src: &Generated, prover: Prover<'_>, n: usize) {
    let x = requests(n, shape.d);
    Run::new(shape, tables, src, &x, CELLS).unwrap(); // loads the weights it uses
    let t = Instant::now();
    let run = Run::new(shape, tables, src, &x, CELLS).unwrap();
    let infer = ms(t);
    let (outputs, used) = (run.outputs.clone(), run.used());
    let weights: usize = used.iter().map(|&m| shape.matrix(m).unwrap()).map(|(r, c)| r * c).sum();
    let experts = used.iter().filter(|m| m.slot == DOWN && m.expert != DENSE).count();
    let t = Instant::now();
    let receipt = run.prove(shape, tables, prover, src, &CONTEXT, &x).unwrap();
    let prove = ms(t);
    let release = Release { shape: *shape, root: prover.root() };
    let open = matches!(prover, Prover::Groups(_));
    let t = Instant::now();
    let got = verify(&release, tables, (!open).then_some(src), &CONTEXT, &x, &receipt).unwrap();
    let check = ms(t);
    assert_eq!(got, outputs);
    let proof = match &receipt.proof {
        Proof::Opened(o) => o.groups.iter().map(|g| g.to_bytes().len()).sum::<usize>() + 50 * o.siblings.len(),
        Proof::Audited(p) => p.iter().map(|p| p.proof_bytes()).sum(),
    };
    println!(
        "requests {n:3}  experts {experts:3}  weights {:.0}M  products {infer:.0} ms  prove {prove:.0} ms ({:.1}/request)  verify {check:.0} ms ({:.1}/request)  proof {proof} B ({}/request)  activations {} B ({}/request)  VmHWM {} MiB",
        weights as f64 / 1e6, prove / n as f64, check / n as f64, proof / n, receipt.product_bytes(), receipt.product_bytes() / n, kib("VmHWM") >> 10
    );
}

fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    let sizes: Vec<usize> = a[1..].iter().map(|n| n.parse().expect("a number of requests")).collect();
    let (mode, width) = a[0].split_once('=').unwrap_or((&a[0], "8192"));
    let open = match mode { "audit" => false, "open" => true, _ => panic!("audit | open") };
    let shape = Shape { d: 5120, h: width.parse().expect("a width"), layers: 1, experts: if open { 1 } else { 128 }, k: 1, shared: true, outputs: 2, memory: None };
    let tables = Tables::default();
    println!("threads {}, load {}", dsig_field::par::threads(), std::fs::read_to_string("/proc/loadavg").unwrap_or_default().trim());
    let stream = Generated::default();
    let loaded = Generated { keep: true, ..Default::default() };
    let t = Instant::now();
    if open {
        let groups = Groups::build(&shape, Grouping::Experts, &stream, CELLS).unwrap();
        println!("commitments to {} weights: {:.0} ms, VmHWM {} MiB", shape.matrices(CELLS).iter().map(|m| m.rows * m.cols).sum::<usize>(), ms(t), kib("VmHWM") >> 10);
        sizes.iter().for_each(|&n| window(&shape, &tables, &loaded, Prover::Groups(&groups), n));
    } else {
        let man = Manifest::build(&stream, &shape.matrices(CELLS), TileCommitments::default()).unwrap();
        println!("manifest of {} weights: {:.0} ms, VmHWM {} MiB", shape.matrices(CELLS).iter().map(|m| m.rows * m.cols).sum::<usize>(), ms(t), kib("VmHWM") >> 10);
        sizes.iter().for_each(|&n| window(&shape, &tables, &loaded, Prover::Tiles(&man), n));
    }
}
