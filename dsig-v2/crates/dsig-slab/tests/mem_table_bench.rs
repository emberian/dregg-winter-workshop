//! Prices of the read/write table (`dsig_slab::mem_table`) on its consumers' shapes: the EVM block
//! of 26651203 (3,802 accesses of 2,434 keys, two-word key digests, nine-word values) and sBPF
//! memory at computed addresses (one-word keys `run | region | offset`, one-word values).
//!
//! Run: `cargo test -p dsig-slab --test mem_table_bench -- --ignored --nocapture` (threads from
//! `DSIG_THREADS`). It prints the channel's prover and verifier time, proof bytes and claims per
//! shape. The order rows (two AND rows and two words per access) are the publisher's rows,
//! priced by the row and word prices of `slab_floor_bench`.

use std::time::Instant;

use dsig_binfield::BinTranscript;
use dsig_field::rng::XofRng;
use dsig_slab::mem_table::{AccessGroup, EntryGroup, Lanes, MemTable};
use dsig_slab::{Bits, CoProver, CoVerifier, Layout};

struct Shape {
    name: &'static str,
    kw: usize,
    vw: usize,
    keys: usize,
    accesses: usize,
}

fn lane_vars(words: usize) -> usize {
    words.next_power_of_two().trailing_zeros() as usize
}

fn rows(n: usize) -> usize {
    n.next_power_of_two().max(1)
}

fn bench(s: &Shape, reps: usize) {
    let (kw, vw) = (s.kw, s.vw);
    let ev = lane_vars(1 + kw + vw + 1);
    let av = lane_vars(1 + kw + 1 + 2 * vw + 2);
    let (er, ar) = (rows(s.keys), rows(s.accesses));
    let layout = Layout::new(&[
        ("init", 6 + ev + er.trailing_zeros() as usize),
        ("acc", 6 + av + ar.trailing_zeros() as usize),
        ("fin", 6 + ev + er.trailing_zeros() as usize),
    ])
    .unwrap();
    let lanes = |name: &str, rows: usize, word_vars: usize| Lanes { seg: layout.id(name).unwrap(), rows, word_vars };
    let key: Vec<usize> = (1..=kw).collect();
    let val: Vec<usize> = (1 + kw..1 + kw + vw).collect();
    let entry = |l: Lanes, time: Option<usize>| EntryGroup { lanes: l, en: 0, key: key.clone(), val: val.clone(), time };
    let t_ix = 1 + kw;
    let rd: Vec<usize> = (t_ix + 1..t_ix + 1 + vw).collect();
    let wr: Vec<usize> = (t_ix + 1 + vw..t_ix + 1 + 2 * vw).collect();
    let acc = AccessGroup {
        lanes: lanes("acc", ar, av),
        en: 0,
        key: key.clone(),
        time: t_ix,
        rd,
        wr,
        src: t_ix + 1 + 2 * vw,
        gap: t_ix + 2 + 2 * vw,
    };
    let table = MemTable::new(
        kw,
        vw,
        vec![entry(lanes("init", er, ev), None)],
        vec![acc.clone()],
        vec![entry(lanes("fin", er, ev), Some(1 + kw + vw))],
    )
    .unwrap();

    let mut rng = XofRng::from_seed([0x4d; 32]);
    let key_of = |i: usize| -> Vec<u64> {
        (0..kw as u64).map(|j| 0x9E37_79B9_7F4A_7C15u64.wrapping_mul(i as u64 + 1).rotate_left(17 * j as u32 + 1)).collect()
    };
    let mut mem: Vec<Vec<u64>> = (0..s.keys).map(|_| (0..vw).map(|_| rng.next_u64()).collect()).collect();
    let mut words = vec![0u64; layout.words()];
    let put = |words: &mut Vec<u64>, l: &Lanes, r: usize, row: &[u64]| {
        for (j, &x) in row.iter().enumerate() {
            words[l.word(&layout, r, j)] = x;
        }
    };
    let init_l = table.init[0].lanes;
    for (i, v) in mem.iter().enumerate() {
        put(&mut words, &init_l, i, &[&[1][..], &key_of(i), v].concat());
    }
    // Two accesses per operation, of distinct keys; every third writes; rows past the trace are
    // disabled with a time above zero.
    let mut prev = usize::MAX;
    for a in 0..ar {
        let time = 2 * (a / 2) as u64 + 1;
        if a >= s.accesses {
            words[acc.lanes.word(&layout, a, acc.time)] = time;
            continue;
        }
        let mut k = (rng.next_u64() as usize) % s.keys;
        if a % 2 == 1 && k == prev {
            k = (k + 1) % s.keys;
        }
        prev = k;
        let rdv = mem[k].clone();
        let wrv: Vec<u64> = if a % 3 == 0 { (0..vw).map(|_| rng.next_u64()).collect() } else { rdv.clone() };
        mem[k] = wrv.clone();
        put(&mut words, &acc.lanes, a, &[&[1][..], &key_of(k), &[time], &rdv, &wrv].concat());
    }
    let fin_l = table.fin[0].lanes;
    for (i, v) in mem.iter().enumerate() {
        put(&mut words, &fin_l, i, &[&[1][..], &key_of(i), v].concat());
    }
    let tf = Instant::now();
    table.fill(&layout, &mut words).unwrap();
    let fill_ms = tf.elapsed().as_secs_f64() * 1e3;
    table.check(&layout, &words).unwrap();

    let co = table.channel().unwrap();
    let bits = Bits { layout: &layout, words: &words };
    let mut best = f64::INFINITY;
    let mut verify_ms = 0.0;
    let mut bytes = 0;
    let mut claims = 0;
    for rep in 0..reps {
        let mut t = BinTranscript::new(b"mem-table-bench");
        let t0 = Instant::now();
        let (p, c) = co.prove(&bits, &mut XofRng::from_seed([0x4e; 32]), &mut t).unwrap();
        best = best.min(t0.elapsed().as_secs_f64() * 1e3);
        if rep == 0 {
            let mut tv = BinTranscript::new(b"mem-table-bench");
            let tv0 = Instant::now();
            assert_eq!(co.verify(&layout, &p, &mut tv).unwrap(), c);
            verify_ms = tv0.elapsed().as_secs_f64() * 1e3;
            bytes = p.to_bytes().len();
            claims = c.len();
        }
    }
    let leaves = 2 * (er + ar);
    println!(
        "BENCH mem_table {:<10} kw={kw} vw={vw} keys={} accesses={} rows(init/acc/fin)={er}/{ar}/{er} leaves={leaves} \
         prove={best:.2} ms ({:.2} us/access, {:.3} us/leaf) verify={verify_ms:.2} ms bytes={bytes} claims={claims} fill={fill_ms:.2} ms",
        s.name,
        s.keys,
        s.accesses,
        best * 1e3 / s.accesses as f64,
        best * 1e3 / leaves as f64,
    );
}

#[test]
#[ignore = "price measurement; run with --ignored --nocapture"]
fn mem_table_prices_on_consumer_shapes() {
    let reps: usize = std::env::var("SLAB_BENCH_REPS").ok().and_then(|s| s.parse().ok()).unwrap_or(3);
    println!("mem_table_bench threads={} reps={reps}", dsig_field::par::threads());
    let shapes = [
        Shape { name: "evm-block", kw: 2, vw: 9, keys: 2434, accesses: 3802 },
        Shape { name: "sbpf-2^14", kw: 1, vw: 1, keys: 1 << 12, accesses: 1 << 14 },
        Shape { name: "sbpf-2^16", kw: 1, vw: 1, keys: 1 << 14, accesses: 1 << 16 },
        Shape { name: "sbpf-2^18", kw: 1, vw: 1, keys: 1 << 16, accesses: 1 << 18 },
    ];
    for s in &shapes {
        bench(s, reps);
    }
}
