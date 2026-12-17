//! SPL Token TransferChecked, N executions of one lifted sBPF path as N lanes of one proof.
//!
//! The lane circuit is `solana-lift/artifacts/spl_token_transfer_checked.wprg`, the rows
//! `SolanaLift.Checked.checkedStep` that `lake exe solana-lift-emit` writes (131 word rows over
//! 180 words; 13 of them a word AND of two non-constant sides). Every lane of one segment is a
//! trace of those rows, proved together by one [`SimdWordAndCo`] (or, as the semantic VM runs its
//! regions, one [`RaggedSimdWordAndCo`] of one region). One [`AdjacentLinkCo`] then states what
//! connects the lanes:
//!
//! * the chain: lane `u`'s output state words (the program's `state_out`) are lane `u + 1`'s input
//!   state words (`state_in`), for every lane but the last;
//! * the instructions: every lane's published words (amount, decimals, authority, its data
//!   length) and its three link words are the rows of a public table the receiver supplies;
//! * the ends: lane 0's input state is the public start state, the last lane's output state the
//!   public end state.
//!
//! In Lean, `SolanaLift.Checked.lanes_chain` turns the rows of every lane and the chain link into
//! consecutive steps of `Relation checkedStep checkedPorts`, and `checked_relation_executes` makes
//! each step a run of the certified program bytes (105 sBPF instructions).
//!
//! Three words past the circuit's 180 (inside the lane's 256-word stride, read by no row) are the
//! link's enables, each a public column: `NEXT` (1 in every lane but the last), `FIRST` (1 in lane
//! 0) and `LAST` (1 in the last lane). A link port's first value word is its enable and is compared
//! with the record's first word, which here is the circuit's constant-one word (`oneW`, the first
//! word after the declared inputs, fixed to 1 by `checkedRows`' first row).
//!
//! The lanes are one chain from the start state of
//! `solana-lift/artifacts/spl_token_transfer_checked.chain` (`lake exe solana-lift-replay
//! checked`): lanes 0 to 3 are its four transfers, whose successor states the test compares with
//! the Lean reference interpreter's runs; later lanes transfer `1 + (u mod 8)` with the same
//! accounts and authority, their states solved from the rows.
//!
//! Measured 2026-12-17 on persvati (prover sources of dsig-slab, dsig-binfield and dsig-field as
//! committed at c2bb885b4), best of three, SIMD form (one-region ragged form in brackets). One
//! thread, bench mode on CPU 1 at 4.0 GHz: 16 lanes 6.9 ms; 4,096 lanes 704 ms (668); 65,536
//! lanes 10.0 s (9.16 s), 4.0 GB peak (3.2 GB), proof 396 KB (opening 377 KB), verification
//! 9.9 ms. Slope 4,096 to 65,536: 151 us per lane (138): commitment 32, lane rows 46 (34), links
//! 11, opening 62. Sixteen threads on the shared Zen 5c cores at load average 46-55: 65,536 lanes
//! 7.3 s (6.8 s), 112 us per lane (103). A lane commits 2^14 bits (256 words, 183 used), and
//! commitment and opening are 62% of the prover's time.
//!
//! ```sh
//! cargo test --locked -p panzk-zkvm --test checked_lanes -- --nocapture
//! CHECKED_LANES=16,256,4096 CHECKED_LANES_FORM=simd \
//!   cargo test --locked -p panzk-zkvm --test checked_lanes -- --ignored --nocapture lanes_cost
//! ```
use std::sync::Arc;
use std::time::{Duration, Instant};

use dsig_binfield::{BinTarget, BinTranscript};
use dsig_field::rng::XofRng;
use dsig_slab::adjacent_link::{PublicTable, RecordSource, StaticTarget};
use dsig_slab::word_ops::{RaggedRegionSpec, RaggedSimdWordAndCo, SimdWordAndCo, WordCircuitBundle, WordSystem};
use dsig_slab::{AdjacentHost, AdjacentLinkCo, CoProver, CoVerifier, Layout, LinkPort, SegId, SlabProver, SlabVerifier};
use panzk_zkvm::word_ivc::cycle::StepProgram;

const WPRG: &[u8] = include_bytes!("../../../../solana-lift/artifacts/spl_token_transfer_checked.wprg");
const CHAIN: &[u8] = include_bytes!("../../../../solana-lift/artifacts/spl_token_transfer_checked.chain");
const STATEMENT: &[u8] = b"panzk-zkvm/checked-lanes/v1";
const SEG: &str = "lanes";

/// The circuit, its ports and the lane geometry, all read from the emitted bytes.
struct Template {
    step: StepProgram,
    system: WordSystem,
    state_in: Vec<usize>,
    state_out: Vec<usize>,
    public: Vec<usize>,
    /// `oneW`: the first word after the declared inputs.
    one: usize,
    /// The link words, the first three past the circuit's words.
    next: usize,
    first: usize,
    last: usize,
    word_vars: usize,
}

impl Template {
    fn load() -> Self {
        let step = StepProgram::from_lean_wprg(WPRG).unwrap();
        let bundle = WordCircuitBundle::from_lean_wprg_bytes(WPRG).unwrap();
        assert!(bundle.mul_rows.is_empty());
        let system = bundle.and_system;
        let ports = step.program().ports().clone();
        let n = system.word_count;
        let word_vars = system.transparent_word_vars();
        assert!(n + 3 <= 1 << word_vars, "no room for the link words in a lane");
        let one = bundle.input_words;
        // `checkedRows` starts with `oneW = 1`: with that word cleared, the first row fails.
        let mut w = vec![0u64; n];
        w[one] = 1;
        let [a, b, c] = system.eval_row(0, &w);
        assert_eq!((a & b) ^ c, 0);
        w[one] = 0;
        let [a, b, c] = system.eval_row(0, &w);
        assert_ne!((a & b) ^ c, 0);
        Self {
            step,
            system,
            state_in: ports.state_in,
            state_out: ports.state_out,
            public: ports.public,
            one,
            next: n,
            first: n + 1,
            last: n + 2,
            word_vars,
        }
    }

    fn stride_vars(&self) -> usize {
        6 + self.word_vars
    }

    fn layout(&self, lane_vars: usize) -> Layout {
        Layout::new(&[(SEG, self.system.simd_segment_vars(lane_vars))]).unwrap()
    }
}

/// The start state, then per lane its published words and its trace.
struct Lanes {
    start: Vec<u64>,
    public: Vec<Vec<u64>>,
    traces: Vec<Vec<u64>>,
}

impl Lanes {
    fn end(&self, tpl: &Template) -> Vec<u64> {
        let w = self.traces.last().unwrap();
        tpl.state_out.iter().map(|&i| w[i]).collect()
    }
}

fn chain(tpl: &Template) -> (Vec<u64>, Vec<(Vec<u64>, Vec<u64>)>) {
    let s = tpl.state_in.len();
    let p = tpl.public.len();
    let words: Vec<u64> = CHAIN.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect();
    assert_eq!((words.len() - s) % (p + s), 0);
    let steps = words[s..].chunks_exact(p + s).map(|x| (x[..p].to_vec(), x[p..].to_vec())).collect();
    (words[..s].to_vec(), steps)
}

fn lanes(tpl: &Template, n: usize) -> Lanes {
    let (start, steps) = chain(tpl);
    assert_eq!(steps.len(), 4);
    let p = tpl.step.program();
    let mut state = start.clone();
    let mut public = Vec::with_capacity(n);
    let mut traces = Vec::with_capacity(n);
    for u in 0..n {
        let x = match steps.get(u) {
            Some((x, _)) => x.clone(),
            None => {
                let mut x = steps[0].0.clone();
                x[0] = 1 + (u as u64 % 8);
                x
            }
        };
        let given: Vec<u64> = state.iter().chain(&x).copied().collect();
        let w = tpl.step.witness(&given).unwrap();
        p.check(&state, &w).unwrap();
        state = p.state_of(&w);
        if let Some((_, after)) = steps.get(u) {
            assert_eq!(&state, after, "lane {u} differs from the reference run");
        }
        public.push(x);
        traces.push(w);
    }
    Lanes { start, public, traces }
}

/// The public instruction table: per lane `[1, NEXT, FIRST, LAST, published words..]`.
fn instructions(public: &[Vec<u64>], lane_vars: usize) -> PublicTable {
    let n = public.len();
    let rows = (0..n)
        .map(|u| {
            let mut r = vec![1, u64::from(u + 1 < n), u64::from(u == 0), u64::from(u + 1 == n)];
            r.extend(&public[u]);
            r
        })
        .collect();
    PublicTable { lane_vars, rows }
}

/// What a receiver is given: the published words of every lane, the start and the end state.
struct Statement<'a> {
    public: &'a [Vec<u64>],
    start: &'a [u64],
    end: &'a [u64],
}

fn link(tpl: &Template, layout: &Layout, lane_vars: usize, table: PublicTable, start: &[u64], end: &[u64]) -> AdjacentLinkCo {
    let seg = layout.id(SEG).unwrap();
    let host = |target, source, record: Vec<usize>, en: usize, values: &[usize]| AdjacentHost {
        seg,
        lane_vars,
        stride_vars: tpl.stride_vars(),
        target,
        source,
        record,
        ports: vec![LinkPort { en_word: en, addr_word: None, val_words: [en].iter().chain(values).copied().collect() }],
        chain: false,
    };
    let row = |words: &[u64]| {
        let r: Vec<u64> = [1].iter().chain(words).copied().collect();
        RecordSource::Public(Arc::new(PublicTable { lane_vars: 0, rows: vec![r] }))
    };
    let cols = |c: usize| (0..c).collect::<Vec<_>>();
    let own: Vec<usize> = [tpl.next, tpl.first, tpl.last].iter().chain(&tpl.public).copied().collect();
    let s = tpl.state_in.len();
    let hosts = vec![
        // Lane u's output state is lane u + 1's input state.
        host(
            StaticTarget::Shift(1),
            RecordSource::Host,
            [tpl.one].iter().chain(&tpl.state_in).copied().collect(),
            tpl.next,
            &tpl.state_out,
        ),
        // Lane u's link words and published words are row u of the instruction table.
        host(StaticTarget::Shift(0), RecordSource::Public(Arc::new(table)), cols(1 + own.len()), tpl.one, &own),
        // Lane 0 starts in the start state; the last lane ends in the end state.
        host(StaticTarget::Row(0), row(start), cols(1 + s), tpl.first, &tpl.state_in),
        host(StaticTarget::Row(0), row(end), cols(1 + s), tpl.last, &tpl.state_out),
    ];
    AdjacentLinkCo::new(layout, hosts).unwrap()
}

fn table(tpl: &Template, layout: &Layout, lanes: &Lanes) -> Vec<u64> {
    let n = lanes.traces.len();
    let mut words = vec![0u64; layout.words()];
    let range = layout.word_range(layout.id(SEG).unwrap());
    let seg = &mut words[range];
    for (u, w) in lanes.traces.iter().enumerate() {
        let lane = &mut seg[u << tpl.word_vars..(u + 1) << tpl.word_vars];
        lane[..w.len()].copy_from_slice(w);
        lane[tpl.next] = u64::from(u + 1 < n);
        lane[tpl.first] = u64::from(u == 0);
        lane[tpl.last] = u64::from(u + 1 == n);
    }
    words
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Form {
    Simd,
    Ragged,
}

#[derive(Default, Debug, Clone, Copy)]
struct Cost {
    commit: Duration,
    lanes: Duration,
    links: Duration,
    open: Duration,
    verify: Duration,
    lanes_bytes: usize,
    links_bytes: usize,
    opening_bytes: usize,
}

impl Cost {
    fn prove(&self) -> Duration {
        self.commit + self.lanes + self.links + self.open
    }
    fn bytes(&self) -> usize {
        self.lanes_bytes + self.links_bytes + self.opening_bytes
    }
}

fn run<C>(
    layout: &Layout,
    words: Vec<u64>,
    co: &C,
    bytes: impl Fn(&<C as CoProver>::Proof) -> usize,
    prover_link: &AdjacentLinkCo,
    verifier_link: &AdjacentLinkCo,
) -> Result<Cost, String>
where
    C: CoProver + CoVerifier<Proof = <C as CoProver>::Proof>,
    <C as CoProver>::Error: std::fmt::Debug,
    <C as CoVerifier>::Error: std::fmt::Debug,
{
    let target = BinTarget::Classical128;
    let mut cost = Cost::default();
    let mut rng = XofRng::from_seed([0x5c; 32]);
    let mut t = BinTranscript::new(STATEMENT);
    let s = Instant::now();
    let mut sp = SlabProver::commit(layout.clone(), words, target, STATEMENT, &mut t).map_err(|e| format!("commit {e:?}"))?;
    cost.commit = s.elapsed();
    let s = Instant::now();
    let lanes = sp.run(co, &mut rng, &mut t).map_err(|e| format!("lanes {e:?}"))?;
    cost.lanes = s.elapsed();
    let s = Instant::now();
    let links = sp.run(prover_link, &mut rng, &mut t).map_err(|e| format!("links {e:?}"))?;
    cost.links = s.elapsed();
    let s = Instant::now();
    let opening = sp.open(&mut t).map_err(|e| format!("open {e:?}"))?;
    cost.open = s.elapsed();
    cost.lanes_bytes = bytes(&lanes);
    cost.links_bytes = links.byte_len();
    cost.opening_bytes = opening.byte_len();

    let s = Instant::now();
    let mut tv = BinTranscript::new(STATEMENT);
    let mut sv = SlabVerifier::new(layout.clone(), &opening.commitment, target, STATEMENT, &mut tv).map_err(|e| format!("verify {e:?}"))?;
    sv.run(co, &lanes, &mut tv).map_err(|e| format!("verify lanes {e:?}"))?;
    sv.run(verifier_link, &links, &mut tv).map_err(|e| format!("verify links {e:?}"))?;
    sv.finish(&opening, &mut tv).map_err(|e| format!("verify opening {e:?}"))?;
    cost.verify = s.elapsed();
    Ok(cost)
}

/// Prove the lanes in `form` and verify against the receiver's statement: the instruction table,
/// start and end states it is given.
fn prove(tpl: &Template, form: Form, lanes: &Lanes, words: Vec<u64>, receiver: Option<Statement<'_>>) -> Result<Cost, String> {
    let n = lanes.traces.len();
    assert!(n.is_power_of_two() && n >= 2);
    let lane_vars = n.trailing_zeros() as usize;
    let layout = tpl.layout(lane_vars);
    let end = lanes.end(tpl);
    let prover_link = link(tpl, &layout, lane_vars, instructions(&lanes.public, lane_vars), &lanes.start, &end);
    let verifier_link = match receiver {
        Some(s) => link(tpl, &layout, lane_vars, instructions(s.public, lane_vars), s.start, s.end),
        None => prover_link.clone(),
    };
    match form {
        Form::Simd => {
            let co = SimdWordAndCo::new(&layout, SEG, &tpl.system, lane_vars).unwrap();
            run(&layout, words, &co, |p| p.byte_len(), &prover_link, &verifier_link)
        }
        Form::Ragged => {
            let seg = layout.id(SEG).unwrap();
            assert_eq!(seg, SegId(0));
            let co = RaggedSimdWordAndCo::new(&layout, &[RaggedRegionSpec::new(seg, lane_vars, &tpl.system)]).unwrap();
            run(&layout, words, &co, |p| p.byte_len(), &prover_link, &verifier_link)
        }
    }
}

/// Sixteen chained TransferChecked lanes prove and verify in both forms; a lane with one word
/// changed, a lane re-solved from another input state, and a receiver given another amount, start
/// or end state do not verify.
#[test]
fn sixteen_checked_lanes() {
    let tpl = Template::load();
    let n = 16;
    let ok = lanes(&tpl, n);
    let layout = tpl.layout(4);
    let words = table(&tpl, &layout, &ok);
    for form in [Form::Simd, Form::Ragged] {
        let cost = prove(&tpl, form, &ok, words.clone(), None).unwrap();
        eprintln!("{form:?} 16 lanes: {cost:?}");
    }

    // Lane 5's destination balance after the transfer, changed in lane 5 and carried into lane 6:
    // the link holds and lane 5's credit row does not.
    let credit = tpl.state_out[tpl.state_in.len() - 31 + 9];
    let mut changed = ok.traces.clone();
    changed[5][credit] ^= 1;
    changed[6][tpl.state_in[tpl.state_in.len() - 31 + 9]] ^= 1;
    let changed = Lanes { start: ok.start.clone(), public: ok.public.clone(), traces: changed };
    for form in [Form::Simd, Form::Ragged] {
        let e = prove(&tpl, form, &changed, table(&tpl, &layout, &changed), None).unwrap_err();
        assert!(e.starts_with("verify lanes"), "one word, {form:?}: {e}");
    }

    // Lane 6 solved from a state lane 5 did not leave: its rows hold and the chain link does not.
    let mut other = ok.traces.clone();
    let mut state: Vec<u64> = tpl.state_out.iter().map(|&i| other[5][i]).collect();
    state[tpl.state_in.len() - 31 + 9] += 1;
    let given: Vec<u64> = state.iter().chain(&ok.public[6]).copied().collect();
    other[6] = tpl.step.witness(&given).unwrap();
    tpl.step.program().check(&state, &other[6]).unwrap();
    let other = Lanes { start: ok.start.clone(), public: ok.public.clone(), traces: other };
    let e = prove(&tpl, Form::Simd, &other, table(&tpl, &layout, &other), None).unwrap_err();
    assert!(e.starts_with("verify links"), "chain: {e}");

    // The receiver's statement differs from the lanes: an amount, the start state, the end state.
    let end = ok.end(&tpl);
    let mut amount = ok.public.clone();
    amount[3][0] += 1;
    let mut start = ok.start.clone();
    start[9] += 1;
    let mut last = end.clone();
    last[9] -= 1;
    for (what, receiver) in [
        ("amount", Statement { public: &amount, start: &ok.start, end: &end }),
        ("start", Statement { public: &ok.public, start: &start, end: &end }),
        ("end", Statement { public: &ok.public, start: &ok.start, end: &last }),
    ] {
        let e = prove(&tpl, Form::Simd, &ok, words.clone(), Some(receiver)).unwrap_err();
        assert!(e.starts_with("verify links"), "{what}: {e}");
    }
    // The same statement, given to the receiver separately, verifies.
    let same = Statement { public: &ok.public, start: &ok.start, end: &end };
    prove(&tpl, Form::Simd, &ok, words, Some(same)).unwrap();
}

fn peak_rss_kib() -> Option<u64> {
    let status = std::fs::read_to_string("/proc/self/status").ok()?;
    let line = status.lines().find(|l| l.starts_with("VmHWM:"))?;
    line.split_whitespace().nth(1)?.parse().ok()
}

/// Cost per lane: `CHECKED_LANES` (comma-separated powers of two, default `16,256,4096`),
/// `CHECKED_LANES_FORM` (`simd` or `ragged`), `CHECKED_LANES_REPS` (default 3; the best of them).
/// One size per process gives that size's peak RSS.
#[test]
#[ignore = "measurement"]
fn lanes_cost() {
    let sizes: Vec<usize> = std::env::var("CHECKED_LANES")
        .unwrap_or_else(|_| "16,256,4096".into())
        .split(',')
        .map(|s| s.trim().parse().unwrap())
        .collect();
    let form = match std::env::var("CHECKED_LANES_FORM").as_deref() {
        Ok("ragged") => Form::Ragged,
        _ => Form::Simd,
    };
    let reps: usize = std::env::var("CHECKED_LANES_REPS").ok().and_then(|s| s.parse().ok()).unwrap_or(3);
    let threads = std::env::var("DSIG_THREADS").unwrap_or_else(|_| "default".into());
    let tpl = Template::load();
    let rows = tpl.system.num_rows();
    eprintln!(
        "template: {} words ({} with link words, stride 2^{}), {rows} rows (row vars {}), {} terms",
        tpl.system.word_count,
        tpl.last + 1,
        tpl.word_vars,
        tpl.system.transparent_row_vars(),
        tpl.system.num_terms()
    );
    for n in sizes {
        let s = Instant::now();
        let l = lanes(&tpl, n);
        let solve = s.elapsed();
        let lane_vars = n.trailing_zeros() as usize;
        let layout = tpl.layout(lane_vars);
        let s = Instant::now();
        let words = table(&tpl, &layout, &l);
        let fill = s.elapsed();
        let mut best: Option<Cost> = None;
        let mut all = vec![];
        for _ in 0..reps {
            let c = prove(&tpl, form, &l, words.clone(), None).unwrap();
            all.push(c.prove().as_secs_f64() * 1e3);
            if best.is_none_or(|b| c.prove() < b.prove()) {
                best = Some(c);
            }
        }
        let b = best.unwrap();
        let ms = |d: Duration| d.as_secs_f64() * 1e3;
        let peak = peak_rss_kib().map_or("n/a".into(), |k| format!("{:.1} MiB", k as f64 / 1024.0));
        eprintln!(
            "LANES form={form:?} threads={threads} n={n} committed_bits=2^{} prove_ms={:.3} commit_ms={:.3} lanes_ms={:.3} links_ms={:.3} open_ms={:.3} verify_ms={:.3} bytes={} (lanes {} links {} opening {}) solve_ms={:.3} fill_ms={:.3} peak_rss={peak} reps_ms={all:.3?} us_per_lane={:.3}",
            layout.bit_vars(),
            ms(b.prove()),
            ms(b.commit),
            ms(b.lanes),
            ms(b.links),
            ms(b.open),
            ms(b.verify),
            b.bytes(),
            b.lanes_bytes,
            b.links_bytes,
            b.opening_bytes,
            ms(solve),
            ms(fill),
            ms(b.prove()) * 1e3 / n as f64,
        );
    }
}
