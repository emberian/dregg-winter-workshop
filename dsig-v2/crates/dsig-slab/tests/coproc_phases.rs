//! Where the time of the slab coprocessors goes: each listed coprocessor proves one synthetic table
//! of a production shape with `DSIG_SLAB_TRACE=1` (its phase laps on stderr), is verified once,
//! and prints one `COPROC` line with its best prove time over `COPROC_REPS` runs (default 3) and
//! its proof bytes. Nothing here changes a prover or a verifier.
//!
//! `COPROC` lists the runs, comma separated:
//!
//! * `link:<log_k>:<log_n>`: [`PointerLinkCo`] on an indexed one-word arena of `2^log_k` entries,
//!   read by one host of `2^log_n` lanes with one enabled port each (`en`, address, value): the
//!   lookups a slab circuit's shout tables run.
//! * `channel:<row_vars>:<tuple words>`: [`ChannelCo`], one emit and one receive port of
//!   `2^row_vars` rows each (the receive rows a permutation of the emit rows), every row enabled.
//! * `adjacent:<lane_vars>:<stride_vars>`: [`AdjacentLinkCo`] in the shape the svmexec lanes run
//!   (`panzk-zkvm` `tests/lane_kit`): four hosts on one lane segment, each with one port, the
//!   chain (`Shift(1)` on the host), a public table read at `Shift(0)` and two public rows.
//! * `keccak:<log_n>` and `inplace:<log_n>`: `2^log_n` Keccak-f permutations with [`KeccakCo`]
//!   (a segment of its own) and with [`KeccakInPlaceCo`] (one port of a host of `2^log_n` lanes of
//!   64 words).
//!
//! ```sh
//! DSIG_SLAB_TRACE=1 COPROC=link:16:16,channel:16:2 DSIG_THREADS=1 \
//!   cargo test --profile measure -p dsig-slab --test coproc_phases -- --ignored --nocapture
//! ```

use std::fmt::Debug;
use std::sync::Arc;
use std::time::Instant;

use dsig_binfield::BinTranscript;
use dsig_field::rng::{SplitMix64, XofRng};
use dsig_keccak_gkr::{State, Variant, stacked_boundary_words};
use dsig_slab::adjacent_link::{PublicTable, RecordSource, StaticTarget};
use dsig_slab::channel::{ChannelCo, ChannelPort};
use dsig_slab::keccak_in_place::{KeccakInPlaceCo, PermHost, PermPort};
use dsig_slab::{
    AdjacentHost, AdjacentLinkCo, Bits, CoProver, CoVerifier, KeccakCo, Layout, LinkHost, LinkPort, LinkTarget,
    PointerLinkCo,
};

fn reps() -> usize {
    std::env::var("COPROC_REPS").ok().and_then(|s| s.parse().ok()).unwrap_or(3)
}

/// Prove `reps` times (best time), verify the last proof, print one line.
fn run<C, P, E>(name: &str, co: &C, layout: &Layout, words: &[u64], bytes: impl Fn(&P) -> usize)
where
    C: CoProver<Proof = P, Error = E> + CoVerifier<Proof = P, Error = E>,
    E: Debug,
{
    let bits = Bits { layout, words };
    let mut best = f64::INFINITY;
    let mut last = None;
    for _ in 0..reps().max(1) {
        let mut t = BinTranscript::new(b"coproc-phases");
        let t0 = Instant::now();
        let out = co.prove(&bits, &mut XofRng::from_seed([7; 32]), &mut t).expect("proves");
        best = best.min(t0.elapsed().as_secs_f64() * 1e3);
        last = Some((out, t.challenge_ext()));
    }
    let ((proof, claims), end) = last.expect("one run");
    let mut t = BinTranscript::new(b"coproc-phases");
    let got = co.verify(layout, &proof, &mut t).expect("verifies");
    assert_eq!(got, claims, "{name}: the verifier's claims");
    assert_eq!(t.challenge_ext(), end, "{name}: the transcripts end together");
    eprintln!(
        "COPROC {name} | threads {} | prove {best:.3} ms | {} B | {} claims | table 2^{} bits",
        dsig_field::par::threads(),
        bytes(&proof),
        claims.len(),
        layout.bit_vars()
    );
}

fn link(log_k: usize, log_n: usize) {
    let stride_vars = 8;
    let layout = Layout::new(&[("arena", log_k + 6), ("host", log_n + stride_vars), ("ptr", log_n + 6)]).expect("layout");
    let id = |n: &str| layout.id(n).unwrap();
    let host = LinkHost { seg: id("host"), lane_vars: log_n, stride_vars, ptr_seg: id("ptr"), ports: vec![LinkPort::indexed(0, 1, 2)] };
    let co = PointerLinkCo::new(&layout, LinkTarget::words(id("arena"), log_k), vec![host]).expect("co");
    let mut rng = SplitMix64::new((log_k * 64 + log_n) as u64);
    let arena: Vec<u64> = (0..1usize << log_k).map(|_| rng.next_u64()).collect();
    let mut words = vec![0u64; layout.words()];
    words[layout.word_range(id("arena"))].copy_from_slice(&arena);
    let (h0, lw) = (layout.word_range(id("host")).start, 1usize << (stride_vars - 6));
    for u in 0..1usize << log_n {
        let a = (rng.next_u64() as usize) & ((1 << log_k) - 1);
        words[h0 + u * lw..h0 + u * lw + 3].copy_from_slice(&[1, a as u64, arena[a]]);
    }
    co.fill_pointers(&layout, &mut words);
    run(&format!("link k=2^{log_k} n=2^{log_n}"), &co, &layout, &words, |p: &dsig_slab::PointerLinkProof| p.byte_len());
}

fn channel(row_vars: usize, width: usize) {
    let word_vars = (width + 1).next_power_of_two().trailing_zeros() as usize;
    let seg_vars = row_vars + word_vars + 6;
    let layout = Layout::new(&[("emit", seg_vars), ("recv", seg_vars)]).expect("layout");
    let (se, sr) = (layout.id("emit").unwrap(), layout.id("recv").unwrap());
    let n = 1usize << row_vars;
    let tuple: Vec<usize> = (1..=width).collect();
    let emit = ChannelPort::from_word_layout(se, n, word_vars, 0, 0, &tuple).expect("port");
    let recv = ChannelPort::from_word_layout(sr, n, word_vars, 0, 0, &tuple).expect("port");
    let co = ChannelCo::new(vec![emit], vec![recv]).expect("co");
    let mut rng = SplitMix64::new(0xc4a ^ row_vars as u64);
    let rows: Vec<Vec<u64>> = (0..n).map(|_| (0..width).map(|_| rng.next_u64()).collect()).collect();
    let mut words = vec![0u64; layout.words()];
    let put = |words: &mut [u64], seg, r: usize, row: &[u64]| {
        let base = layout.word_range(seg).start + (r << word_vars);
        words[base] = 1;
        words[base + 1..base + 1 + width].copy_from_slice(row);
    };
    // The receive rows are the emit rows permuted: row `r` at `r * odd mod n`, a bijection.
    for (r, row) in rows.iter().enumerate() {
        put(&mut words, se, r, row);
        put(&mut words, sr, r.wrapping_mul(2 * 0x9e37 + 1) % n, row);
    }
    run(&format!("channel rows=2^{row_vars} width {width}"), &co, &layout, &words, |p: &dsig_slab::channel::ChannelProof| p.byte_len());
}

fn adjacent(lane_vars: usize, stride_vars: usize) {
    let layout = Layout::new(&[("lanes", lane_vars + stride_vars)]).expect("layout");
    let seg = layout.id("lanes").unwrap();
    let lanes = 1usize << lane_vars;
    let lw = 1usize << (stride_vars - 6);
    // The svmexec lane's words: a constant-one word, 3 chained state words in and out, 3 link
    // enables (NEXT, FIRST, LAST) past them, 9 published words read from a public table.
    let (one, next, first, last) = (0usize, lw - 3, lw - 2, lw - 1);
    let state_in: Vec<usize> = (1..4).collect();
    let state_out: Vec<usize> = (4..7).collect();
    let public: Vec<usize> = (7..16).collect();
    let mut rng = SplitMix64::new(0xad1 ^ lane_vars as u64);
    let mut words = vec![0u64; layout.words()];
    let start: Vec<u64> = (0..3).map(|_| rng.next_u64()).collect();
    let mut state = start.clone();
    let mut table_rows = Vec::with_capacity(lanes);
    for u in 0..lanes {
        let w = &mut words[u * lw..(u + 1) * lw];
        for x in w.iter_mut() {
            *x = rng.next_u64();
        }
        w[one] = 1;
        for (j, &k) in state_in.iter().enumerate() {
            w[k] = state[j];
        }
        state = state.iter().map(|_| rng.next_u64()).collect();
        for (j, &k) in state_out.iter().enumerate() {
            w[k] = state[j];
        }
        w[next] = u64::from(u + 1 < lanes);
        w[first] = u64::from(u == 0);
        w[last] = u64::from(u + 1 == lanes);
        table_rows.push([1, w[next], w[first], w[last]].into_iter().chain(public.iter().map(|&k| w[k])).collect::<Vec<u64>>());
    }
    let host = |target, source, record: Vec<usize>, en: usize, values: &[usize]| AdjacentHost {
        seg,
        lane_vars,
        stride_vars,
        target,
        source,
        record,
        ports: vec![LinkPort { en_word: en, addr_word: None, val_words: [en].iter().chain(values).copied().collect() }],
        chain: false,
    };
    let row = |state: &[u64]| {
        let r: Vec<u64> = [1].into_iter().chain(state.iter().copied()).collect();
        RecordSource::Public(Arc::new(PublicTable { lane_vars: 0, rows: vec![r] }))
    };
    let cols = |c: usize| (0..c).collect::<Vec<_>>();
    let own: Vec<usize> = [next, first, last].iter().chain(&public).copied().collect();
    let table = PublicTable { lane_vars, rows: table_rows };
    let hosts = vec![
        host(StaticTarget::Shift(1), RecordSource::Host, [one].iter().chain(&state_in).copied().collect(), next, &state_out),
        host(StaticTarget::Shift(0), RecordSource::Public(Arc::new(table)), cols(1 + own.len()), one, &own),
        host(StaticTarget::Row(0), row(&start), cols(4), first, &state_in),
        host(StaticTarget::Row(0), row(&state), cols(4), last, &state_out),
    ];
    let co = AdjacentLinkCo::new(&layout, hosts).expect("co");
    run(&format!("adjacent lanes=2^{lane_vars} stride=2^{stride_vars}"), &co, &layout, &words, |p: &dsig_slab::AdjacentLinkProof| p.byte_len());
}

fn keccak_states(log_n: usize) -> (Vec<State>, Vec<State>) {
    let n = 1usize << log_n;
    let mut rng = SplitMix64::new(0x6b6563 ^ log_n as u64);
    let inputs: Vec<State> = (0..n).map(|_| core::array::from_fn(|_| rng.next_u64())).collect();
    let outputs = inputs
        .iter()
        .map(|&s| {
            let mut s = s;
            dsig_field::keccak::keccak_p(&mut s, 24);
            s
        })
        .collect();
    (inputs, outputs)
}

fn keccak(log_n: usize) {
    let n = 1usize << log_n;
    let layout = Layout::new(&[("keccak", KeccakCo::vars(n))]).expect("layout");
    let seg = layout.id("keccak").unwrap();
    let co = KeccakCo { variant: Variant::Keccak24, seg, instances: n };
    let (inputs, outputs) = keccak_states(log_n);
    let mut words = vec![0u64; layout.words()];
    words[layout.word_range(seg)].copy_from_slice(&stacked_boundary_words(&inputs, &outputs));
    run(&format!("keccak (own segment) n=2^{log_n}"), &co, &layout, &words, |p: &dsig_keccak_gkr::GkrProof| p.to_bytes().len());
}

fn inplace(log_n: usize) {
    let n = 1usize << log_n;
    let stride_vars = 12;
    let layout = Layout::new(&[("host", log_n + stride_vars)]).expect("layout");
    let seg = layout.id("host").unwrap();
    let (inputs, outputs) = keccak_states(log_n);
    let lw = 1usize << (stride_vars - 6);
    let mut words = vec![0u64; layout.words()];
    for u in 0..n {
        words[u * lw..u * lw + 25].copy_from_slice(&inputs[u]);
        words[u * lw + 25..u * lw + 50].copy_from_slice(&outputs[u]);
    }
    let port = PermPort { in_words: (0..25).collect(), out_words: (25..50).collect() };
    let co = KeccakInPlaceCo::new(&layout, Variant::Keccak24, vec![PermHost { seg, lane_vars: log_n, stride_vars, ports: vec![port] }])
        .expect("co");
    run(&format!("keccak in place n=2^{log_n}"), &co, &layout, &words, |p: &dsig_slab::keccak_in_place::KeccakInPlaceProof| p.byte_len());
}

#[test]
#[ignore = "measurement; run with --ignored --nocapture and COPROC set"]
fn coproc_phases() {
    let list = std::env::var("COPROC").unwrap_or_else(|_| "link:8:10,channel:10:2,adjacent:8:13,keccak:6,inplace:6".into());
    for item in list.split(',') {
        let f: Vec<&str> = item.split(':').collect();
        let num = |i: usize| f[i].parse::<usize>().expect("a number");
        match f[0] {
            "link" => link(num(1), num(2)),
            "channel" => channel(num(1), num(2)),
            "adjacent" => adjacent(num(1), num(2)),
            "keccak" => keccak(num(1)),
            "inplace" => inplace(num(1)),
            other => panic!("unknown run {other}"),
        }
    }
}
