//! Prices of the read/write table (`dsig_slab::mem_table`) on its consumers' shapes: the EVM block
//! of 26651203 (3,802 accesses of 2,434 keys, two-word key digests, nine-word values) and sBPF
//! memory at computed addresses (one-word keys `run | region | offset`, one-word values).
//!
//! Run: `cargo test -p dsig-slab --test mem_table_bench -- --ignored --nocapture` (threads from
//! `DSIG_THREADS`). It prints the channel's prover and verifier time, proof bytes and claims per
//! shape. The order rows (two AND rows and two words per access) are the publisher's rows,
//! priced by the row and word prices of `slab_floor_bench`. The `pairs` shapes order two
//! accesses of a lane together (`mem_table::PairGroup`: times and sources as 32-bit fields, one
//! checker word and one row per access); their line is the channel's price on that layout.

use std::time::Instant;

use dsig_binfield::BinTranscript;
use dsig_field::rng::XofRng;
use dsig_slab::mem_table::{AccCore, AccessGroup, EntryGroup, Lanes, MemTable, PairGroup};
use dsig_slab::channel::{BatchField, ChannelBatch, ChannelCo, ChannelPort};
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

/// The same table with every two accesses of an operation in one lane, ordered as a pair.
fn bench_pairs(name: &str, keys: usize, accesses: usize, reps: usize) {
    let (er, lr) = (rows(keys), rows(accesses / 2));
    let layout = Layout::new(&[("init", 6 + 2 + er.trailing_zeros() as usize), ("pairs", 6 + 4 + lr.trailing_zeros() as usize), ("fin", 6 + 2 + er.trailing_zeros() as usize)]).unwrap();
    let lanes = |name: &str, rows: usize, word_vars: usize| Lanes { seg: layout.id(name).unwrap(), rows, word_vars };
    let entry = |l: Lanes, time: Option<usize>| EntryGroup { lanes: l, en: 0, key: vec![1], val: vec![2], time };
    let core = |o: usize| AccCore { en: o, key: vec![o + 1], rd: vec![o + 2], wr: vec![o + 3] };
    let pair = PairGroup { lanes: lanes("pairs", lr, 4), a: core(0), b: core(4), time: 8, src: 9, carry: 10 };
    let table = MemTable::new(1, 1, vec![entry(lanes("init", er, 2), None)], vec![], vec![entry(lanes("fin", er, 2), Some(3))])
        .unwrap()
        .with_pairs(vec![pair.clone()])
        .unwrap();
    let mut rng = XofRng::from_seed([0x4d; 32]);
    let key_of = |i: usize| 0x9E37_79B9_7F4A_7C15u64.wrapping_mul(i as u64 + 1).rotate_left(1);
    let mut mem: Vec<u64> = (0..keys).map(|_| rng.next_u64()).collect();
    let mut words = vec![0u64; layout.words()];
    let put = |words: &mut Vec<u64>, l: &Lanes, r: usize, at: usize, row: &[u64]| {
        for (j, &x) in row.iter().enumerate() {
            words[l.word(&layout, r, at + j)] = x;
        }
    };
    let (init_l, fin_l) = (table.init[0].lanes, table.fin[0].lanes);
    for (i, &v) in mem.iter().enumerate() {
        put(&mut words, &init_l, i, 0, &[1, key_of(i), v]);
    }
    for r in 0..lr {
        let t = 2 * r as u64 + 1;
        put(&mut words, &pair.lanes, r, pair.time, &[t | t << 32]);
        if 2 * r >= accesses {
            continue;
        }
        let ka = (rng.next_u64() as usize) % keys;
        let kb = (ka + 1 + (rng.next_u64() as usize) % (keys - 1)) % keys;
        for (side, (o, k)) in [(0usize, ka), (4usize, kb)].into_iter().enumerate() {
            let rd = mem[k];
            let wr = if (2 * r + side) % 3 == 0 { rng.next_u64() } else { rd };
            mem[k] = wr;
            put(&mut words, &pair.lanes, r, o, &[1, key_of(k), rd, wr]);
        }
    }
    for (i, &v) in mem.iter().enumerate() {
        put(&mut words, &fin_l, i, 0, &[1, key_of(i), v]);
    }
    let tf = Instant::now();
    table.fill(&layout, &mut words).unwrap();
    let fill_ms = tf.elapsed().as_secs_f64() * 1e3;
    table.check(&layout, &words).unwrap();
    let co = table.channel().unwrap();
    let bits = Bits { layout: &layout, words: &words };
    let mut best = f64::INFINITY;
    let (mut verify_ms, mut bytes) = (0.0, 0);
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
        }
    }
    let leaves = 2 * (er + 2 * lr);
    println!(
        "BENCH mem_table {name:<10} pairs keys={keys} accesses={accesses} leaves={leaves} prove={best:.2} ms ({:.2} us/access, {:.3} us/leaf) \
         verify={verify_ms:.2} ms bytes={bytes} fill={fill_ms:.2} ms checker words/access=1 rows/access=1",
        best * 1e3 / accesses as f64,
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
    for log in [14, 16, 18] {
        bench_pairs(&format!("sbpf-2^{log}"), 1 << (log - 2), 1 << log, reps);
    }
}

/// One side of a span as a batch port (public keys, a run at an unaligned offset, a broadcast
/// time word) against the same tuples committed row by row, and both sides committed row by row:
/// the difference is the batch side's price per word.
fn bench_batch(log: usize, reps: usize) {
    let n = 1usize << log;
    let layout = Layout::new(&[("src", 6 + log + 1), ("dst", 6 + 2 + log), ("dst2", 6 + 2 + log)]).unwrap();
    let (src, dst, dst2) = (layout.id("src").unwrap(), layout.id("dst").unwrap(), layout.id("dst2").unwrap());
    let mut words = vec![0u64; layout.words()];
    let mut rng = XofRng::from_seed([0x4f; 32]);
    let s0 = layout.word_range(src).start;
    for w in 0..2 * n {
        words[s0 + w] = rng.next_u64();
    }
    let (base, at, tw) = (0x3_0000_0000u64, 3usize, 2 * n - 1);
    for d in [dst, dst2] {
        let d0 = layout.word_range(d).start;
        for i in 0..n {
            let row = [1, base + 8 * i as u64, words[s0 + at + i], words[s0 + tw]];
            for (j, x) in row.into_iter().enumerate() {
                words[d0 + (i << 2) + j] = x;
            }
        }
    }
    let port = |seg| ChannelPort::from_word_layout(seg, n, 2, 0, 0, &[1, 2, 3]).unwrap();
    let batch = ChannelBatch {
        n,
        row_vars: log,
        fields: vec![BatchField::Key { base, stride_log: 3 }, BatchField::Run { seg: src, at }, BatchField::Word { seg: src, word: tw }],
    };
    let with_batch = ChannelCo::new(vec![], vec![port(dst)]).unwrap().with_batches(vec![batch], vec![]);
    let rows_only = ChannelCo::new(vec![port(dst2)], vec![port(dst)]).unwrap();
    let bits = Bits { layout: &layout, words: &words };
    let time = |co: &ChannelCo| {
        let mut best = f64::INFINITY;
        for _ in 0..reps {
            let mut t = BinTranscript::new(b"batch-bench");
            let t0 = Instant::now();
            let (p, c) = co.prove(&bits, &mut XofRng::from_seed([0x50; 32]), &mut t).unwrap();
            best = best.min(t0.elapsed().as_secs_f64() * 1e3);
            let mut tv = BinTranscript::new(b"batch-bench");
            assert_eq!(co.verify(&layout, &p, &mut tv).unwrap(), c);
        }
        best
    };
    let (tb, tr) = (time(&with_batch), time(&rows_only));
    println!(
        "BENCH batch_port 2^{log} rows: batch+rows prove={tb:.2} ms, rows+rows prove={tr:.2} ms; batch side {:.3} us/word, committed side {:.3} us/word (channel only; the committed side also commits 4 words a row)",
        (tb - tr / 2.0) * 1e3 / n as f64,
        tr / 2.0 * 1e3 / n as f64,
    );
}

#[test]
#[ignore = "price measurement; run with --ignored --nocapture"]
fn batch_port_prices() {
    let reps: usize = std::env::var("SLAB_BENCH_REPS").ok().and_then(|s| s.parse().ok()).unwrap_or(3);
    println!("batch_port_prices threads={} reps={reps}", dsig_field::par::threads());
    for log in [12, 14, 16] {
        bench_batch(log, reps);
    }
}
