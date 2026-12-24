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
//! In Lean, `SolanaLift.Checked.checkedLanes_chain` turns the rows of every lane and the chain link into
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
//! committed at 478448449), best of three, SIMD form (one-region ragged form in brackets). One
//! thread, bench mode on CPU 1 at 4.0 GHz: 16 lanes 6.9 ms; 4,096 lanes 704 ms (668); 65,536
//! lanes 10.0 s (9.16 s), 4.0 GB peak (3.2 GB), proof 396 KB (opening 377 KB), verification
//! 9.9 ms. Slope 4,096 to 65,536: 151 us per lane (138): commitment 32, lane rows 46 (34), links
//! 11, opening 62. Sixteen threads on the shared Zen 5c cores at load average 46-55: 65,536 lanes
//! 7.3 s (6.8 s), 112 us per lane (103). A lane commits 2^14 bits (256 words, 183 used), and
//! commitment and opening are 62% of the prover's time.
//!
//! *The reduced circuit* (`CHECKED_LANES_FORM=elim`, `sixteen_reduced_lanes`):
//! `spl_token_transfer_checked_elim.slbc`, which linear witness elimination
//! (`Dsig.Compiler.SlabLinElim`, `elimWith_sound` / `elimWith_complete`) makes of the step rows,
//! is 38 rows over 87 words (139 terms against 325), and its `pubIoWords` are the ports: state_in,
//! published, state_out and the constant-one word, in its own word indices, with repeats (a
//! state word the step only copies is one word on both sides; aliased input fields are one word).
//! The links take their words from that list. A lane is the trace words
//! `spl_token_transfer_checked_elim.keep` names, checked against the reduced circuit with ports
//! `before ++ published ++ after ++ [1]`; it commits 2^13 bits (128 words, 90 used).
//!
//! Measured 2026-12-17 on persvati (working tree over 82eec6da8), one thread, bench mode on CPU 1
//! at 4.0 GHz, best of three, step rows / reduced: 16 lanes 7.2 / 4.5 ms, 64.6 / 49.4 KB;
//! 4,096 lanes 731 / 341 ms, 227 / 204 KB, verification 2.6 / 3.0 ms, 372 / 189 MiB peak;
//! 65,536 lanes 10.09 / 5.32 s, 396 / 368 KB, verification 10.1 / 10.1 ms, 4.04 / 1.54 GB peak.
//! Slope 4,096 to 65,536: 152 / 81 us per lane: commitment 34 / 17, lane rows 46 / 20, links
//! 11 / 9, opening 62 / 35.
//!
//! *The lane form* (`CHECKED_LANES_FORM=lanes`, `sixteen_lane_form_lanes`):
//! `spl_token_transfer_checked_lanes.slbc` (Lean `SolanaLift.CheckedElim.checkedLanes`,
//! `checkedLanes_relation`) is 22 rows over 23 words (122 terms) with no public words; each of the
//! 174 port positions is a lane word, a constant or a free value
//! (`spl_token_transfer_checked_lanes.forms`). The links hold the word positions: every state
//! position is a word on both sides, one constant on both sides, or one free value on both sides
//! (passed through), and the published positions that are words go in the instruction table. The
//! receiver checks the rest (`Template::receiver`): constant state positions at the start and
//! the end, each passed-through free value at the start, at the end and in every lane's published
//! positions that name it (the authority), constant published positions. A lane commits 2^11 bits
//! (32 words, 26 used); the constant-one word is lane word 15, fixed by the circuit's first row.
//! Same tree and settings: 4,096 lanes 72.9 ms (commitment 5.3, rows 32.5, links 7.4, opening
//! 27.7), 205 KB, verification 1.7 ms, 43 MiB peak; 65,536 lanes 1.53 s (258, 572, 114, 583),
//! 292 KB, verification 5.5 ms, 598 MiB peak; slope 23.7 us per lane: commitment 4.1, rows 8.8,
//! links 1.7, opening 9.0.
//!
//! *The compiled path circuit* (`CHECKED_LANES_FORM=path` / `path-elim`, `sixteen_path_lanes`,
//! `sixteen_path_elim_lanes`): the lowering of the lifted path (Lean `SolanaLift.Path`,
//! `pathCircuit?` of the executor's run of the mainnet program, 45 words and 39 AND rows, no
//! hand-written row) with one more public word held to 1, the links' enable (`withOne`, 46 words,
//! 40 rows): `spl_token_checked_path.slbc`; and its linear witness elimination
//! (`spl_token_checked_path_elim.slbc`, 33 words, 27 rows, 13 copied atoms aliased). Both are
//! written by `lake exe solana-lift-path ../programs/spl_token.so OUT_DIR` with their definitions
//! (`.slrn`): a lane's witness is [`LoadedSlabCircuit::run`] of those definitions on the lane's 31
//! atoms (22 eight-byte and 9 one-byte reads of the input), and Lean `lane_run_sat` says that run
//! satisfies the lane whenever the path's 25 conditions hold of the atoms (`pathCircuit_complete`,
//! `Circuit.run_eq`); `checkedLane_run` makes a satisfied lane a run of the certified program.
//! The public words are the atoms, the two written balances and the held word. The links bind:
//! lane `u`'s two written balances (destination `+ amount`, source `- amount`) to lane `u + 1`'s
//! two balance atoms; every lane's other 29 atoms (the amount, keys, owners, flags, the decimals,
//! the instruction tag) and its link words to row `u` of the instruction table; lane 0's balance
//! atoms to the start, the last lane's written balances to the end.
//! `spl_token_checked_path.lanes` names the balance atoms, their public words and the amount, and
//! holds the atoms of the example input; lane `u` moves `1 + u % 8`. Measured (svmexec) on
//! persvati, working tree over f755e2b7f, bench mode CPU 1 at 4.0 GHz, one thread, best of three,
//! slope 4,096 to 65,536: path 45.0 us per lane (commitment 8.0, rows 17.4, links 3.5, opening
//! 16.1), path-elim 39.4 (7.9, 11.0, 3.3, 17.2); in the same session the step rows 150.0 and the
//! lane form 24.2. 65,536 lanes: path 2.92 s, 329,696 B, verification 31.4 ms, 1.09 GB peak;
//! path-elim 2.56 s, 331,096 B, 31.5 ms, 0.86 GB. Both commit 2^28 bits (a 64-word stride: 46
//! or 33 words and 3 link words).
//!
//! The harness (templates, the solved chain, the links, the proof and the cost lines) is
//! `tests/lane_kit/mod.rs`, which `class_lanes` shares.
//!
//! *The lane form's pins as wiring* (`masked_lanes_cost`, `sixteen_masked_lanes`): the seven rows
//! `op(w) & K = c` of Lean `Dsig.Compiler.SlabMasks.maskSplit` (read off the rows here, compared
//! with the pins `maskSplit` gives; a measurement of the form, not of an emitted artifact) as one
//! `Wiring`: a strided zero run per zero pin and, per pin with ones, the pattern once at a spare
//! word of lane 0 and a strided copy of every lane's run onto it. 15 rows remain. Persvati, the
//! working tree of 14:19, bench CPU 1, best of three, 65,536 lanes, rows / wiring: 1,493.6 /
//! 1,468.2 ms (rows 600.2 / 372.8, wiring 0 / 183.5, opening 508.8 / 525.4, links 120.7 / 124.4),
//! 290,168 / 296,240 B, verification 5.57 / 5.68 ms; slope 4,096 to 65,536 21.6 / 22.1 us per
//! lane. The rows saved (3.7 us per lane) go to the wiring (2.8 us per lane, its sumcheck over
//! every committed bit) and a larger opening: it does not pay.
//!
//! *The link's price* (`CHECKED_LANES_CHAIN=k`, `CHECKED_LANES_LINKS=0`): the reduced circuit
//! (2^7-word stride) at 4,096 lanes with 0, 4, 28 and 83 chained ports: prover 285.8 / 325.4 /
//! 335.3 / 345.4 ms, links 0 / 14.4 / 19.8 / 36.6, opening 102.1 / 130.9 / 137.4 / 131.3,
//! verification of the link 0 / 0.69 / 0.78 / 1.03 ms, link proof 11,640 B at every count. Per
//! lane: the link's prover 3.2 us plus 0.07 us per port, and 7.5 us more opening once there is a
//! link; the verifier 0.6 ms plus 4.3 us per port.
//!
//! *A family of N instances, three ways* (`family_cost`; same words, instance `u` at word
//! `u * 256`, no links; same session): N flat copies as `SLBC` v1 AND rows, one `SLBC` v2
//! `UniformRowBlock` of N instances, and one [`SimdWordAndCo`] of N lanes. Transparent (one
//! [`WordAndCo`] on the circuit's [`WordSystem`] for flat and block), N = 4,096: prover 890 / 787
//! / 624 ms, of which the rows 435 / 341 / 172 (commitment and opening alike, 2^26 bits),
//! verification 119 / 1.6 / 1.6 ms, proof 213 / 214 / 211 KB, descriptor 27.3 MB / 8.3 KB /
//! 7.3 KB (`WPRG` template). N = 256: prover 59 / 31 / 25 ms, verification 7.3 / 1.2 / 1.2 ms.
//! Hiding through `prove_slab_circuit` (Everyday80), flat / block, N = 4,096: 1.35 / 1.05 s,
//! verification 121 / 2.2 ms, 276 / 281 KB. The verifier's step weight and constant sum run over
//! every flat row and term (O(N rows)); for a block they fold over the template with O(log N)
//! per stride cluster, and for SIMD the lanes enter as one `eq` evaluation, so both stay at
//! O(template + log N). The prover expands a block's rows and pays O(N) for them; the SIMD
//! coprocessor's lane-collapsed rows cost the least.
//!
//! ```sh
//! cargo test --locked -p panzk-zkvm --test checked_lanes -- --nocapture
//! CHECKED_LANES=16,256,4096 CHECKED_LANES_FORM=simd \
//!   cargo test --locked -p panzk-zkvm --test checked_lanes -- --ignored --nocapture lanes_cost
//! CHECKED_FAMILY=16,256,4096 \
//!   cargo test --locked -p panzk-zkvm --test checked_lanes -- --ignored --nocapture family_cost
//! ```
mod lane_kit;

use std::time::{Duration, Instant};

use dsig_binfield::BinZkProfile;
use dsig_field::rng::XofRng;
use dsig_slab::word_ops::{ShiftOp, SimdWordAndCo, WordAndCo, WordCircuitBundle, WordLin, WordSystem};
use dsig_slab::{Layout, LoadedSlabCircuit, Wiring, prove_slab_circuit, verify_slab_circuit};
use lane_kit::{Form, Lanes, PortForm, STATEMENT, SEG, Statement, Template, prove, reps, run, sizes, table};
use panzk_zkvm::word_ivc::cycle::StepProgram;

const WPRG: &[u8] = include_bytes!("../../../../solana-lift/artifacts/spl_token_transfer_checked.wprg");
const CHAIN: &[u8] = include_bytes!("../../../../solana-lift/artifacts/spl_token_transfer_checked.chain");
const ELIM_SLBC: &[u8] = include_bytes!("../../../../solana-lift/artifacts/spl_token_transfer_checked_elim.slbc");
const ELIM_KEEP: &[u8] = include_bytes!("../../../../solana-lift/artifacts/spl_token_transfer_checked_elim.keep");
const LANES_SLBC: &[u8] = include_bytes!("../../../../solana-lift/artifacts/spl_token_transfer_checked_lanes.slbc");
const LANES_KEEP: &[u8] = include_bytes!("../../../../solana-lift/artifacts/spl_token_transfer_checked_lanes.keep");
const LANES_FORMS: &[u8] = include_bytes!("../../../../solana-lift/artifacts/spl_token_transfer_checked_lanes.forms");
const PATH_SLBC: &[u8] = include_bytes!("../../../../solana-lift/artifacts/spl_token_checked_path.slbc");
const PATH_SLRN: &[u8] = include_bytes!("../../../../solana-lift/artifacts/spl_token_checked_path.slrn");
const PATH_ELIM_SLBC: &[u8] = include_bytes!("../../../../solana-lift/artifacts/spl_token_checked_path_elim.slbc");
const PATH_ELIM_SLRN: &[u8] = include_bytes!("../../../../solana-lift/artifacts/spl_token_checked_path_elim.slrn");
const PATH_LANES: &[u8] = include_bytes!("../../../../solana-lift/artifacts/spl_token_checked_path.lanes");

/// The rows a lane proves.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Circuit {
    /// The emitted step rows (`.wprg`) over the whole solved trace.
    Trace,
    /// The reduced circuit of linear witness elimination (`_elim.slbc`) over the trace words
    /// `_elim.keep` names; its `pubIoWords` are the ports.
    Reduced,
    /// The lane form (`_lanes.slbc`, Lean `SolanaLift.CheckedElim.checkedLanes`) over the trace
    /// words `_lanes.keep` names: no public words, and every port position a lane word, a constant
    /// or a free value (`_lanes.forms`).
    Lanes,
    /// The compiled path circuit with its held word (`spl_token_checked_path.slbc`), each lane the
    /// run of its definitions (`.slrn`) on the lane's atoms.
    Path,
    /// Its linear witness elimination (`spl_token_checked_path_elim.slbc`, `.slrn`).
    PathElim,
}

/// A path lane's circuit, its definitions and `spl_token_checked_path.lanes`.
struct PathRun {
    c: LoadedSlabCircuit,
    slrn: &'static [u8],
    atoms: usize,
    /// The atom holding the amount.
    amount: usize,
    /// Per written balance, the atom that reads it and the public position of its new value.
    ins: Vec<usize>,
    outs: Vec<usize>,
    /// The published positions' atoms: every atom but the balances.
    published: Vec<usize>,
    /// The atoms of the example input, lane 0's but for the amount.
    start: Vec<u64>,
}

impl PathRun {
    fn load(slbc: &[u8], slrn: &'static [u8]) -> Self {
        let c = LoadedSlabCircuit::from_slbc_bytes(slbc).unwrap();
        assert!(c.is_word_and_only());
        let d: Vec<usize> = PATH_LANES.chunks_exact(8).map(|b| u64::from_le_bytes(b.try_into().unwrap()) as usize).collect();
        let (atoms, public, s, amount) = (d[0], d[1], d[2], d[3]);
        assert_eq!(c.pub_io_len(), public + 1, "the atoms, the written values and the held word");
        let ins = d[4..4 + s].to_vec();
        let outs = d[4 + s..4 + 2 * s].to_vec();
        let start = d[4 + 2 * s..].iter().map(|&v| v as u64).collect::<Vec<_>>();
        assert_eq!(start.len(), atoms);
        let published = (0..atoms).filter(|a| !ins.contains(a)).collect();
        Self { c, slrn, atoms, amount, ins, outs, published, start }
    }

    /// The public positions in port order: state_in ++ published ++ state_out ++ [the held word].
    fn ports(&self) -> Vec<usize> {
        let one = self.c.pub_io_len() - 1;
        self.ins.iter().chain(&self.published).chain(&self.outs).chain([&one]).copied().collect()
    }

    /// The lane on atoms `xs`: the run of the definitions, which satisfies the circuit with the
    /// atoms as its first public words and the held word 1, and the written balances.
    fn lane(&self, xs: &[u64]) -> (Vec<u64>, Vec<u64>) {
        let w = self.c.run(self.slrn, xs).unwrap();
        let io: Vec<u64> = self.c.pub_io_words().iter().map(|&i| w[i]).collect();
        self.c.check_witness(&io, &w).unwrap();
        assert_eq!(&io[..self.atoms], xs, "the run starts from the atoms");
        assert_eq!(io.last(), Some(&1));
        (w, self.outs.iter().map(|&o| io[o]).collect())
    }
}

/// The template of `circuit`, and for the path forms the lanes' circuit and definitions.
fn template(circuit: Circuit) -> (Template, Option<PathRun>) {
    let step = || StepProgram::from_lean_wprg(WPRG).unwrap();
    match circuit {
        Circuit::Trace => {
            let bundle = WordCircuitBundle::from_lean_wprg_bytes(WPRG).unwrap();
            assert!(bundle.mul_rows.is_empty());
            (Template::trace(step(), bundle.and_system), None)
        }
        Circuit::Reduced => (Template::slbc(step(), ELIM_SLBC, Some(ELIM_KEEP), None), None),
        Circuit::Lanes => (Template::slbc(step(), LANES_SLBC, Some(LANES_KEEP), Some(LANES_FORMS)), None),
        Circuit::Path | Circuit::PathElim => {
            let pr = match circuit {
                Circuit::Path => PathRun::load(PATH_SLBC, PATH_SLRN),
                _ => PathRun::load(PATH_ELIM_SLBC, PATH_ELIM_SLRN),
            };
            let io = pr.c.pub_io_words();
            let forms = pr.ports().iter().map(|&k| PortForm::Word(io[k])).collect();
            let tpl = Template::rows(pr.c.word_system().unrolled(), forms, pr.ins.len(), pr.published.len());
            (tpl, Some(pr))
        }
    }
}

/// The chain from the start state of `CHAIN`: lanes 0 to 3 its four transfers, whose successor
/// states are compared with the Lean reference interpreter's runs; later lanes transfer
/// `1 + (u mod 8)` with the same accounts and authority. The path lanes for the path forms.
fn lanes(tpl: &Template, path: Option<&PathRun>, n: usize) -> Lanes {
    if let Some(pr) = path {
        return path_lanes(tpl, pr, n);
    }
    let (start, steps) = chain(tpl);
    assert_eq!(steps.len(), 4);
    let lanes = Lanes::solve(tpl, start, n, |u, _, _| match steps.get(u) {
        Some((x, _)) => x.clone(),
        None => {
            let mut x = steps[0].0.clone();
            x[0] = 1 + (u as u64 % 8);
            x
        }
    });
    for (u, (x, reference)) in steps.iter().enumerate().take(n) {
        assert_eq!(&lanes.public[u], x, "lane {u} publishes its instruction");
        assert_eq!(&lanes.after[u], reference, "lane {u} differs from the reference run");
    }
    lanes
}

fn chain(tpl: &Template) -> (Vec<u64>, Vec<(Vec<u64>, Vec<u64>)>) {
    let (s, p) = (tpl.s, tpl.p);
    let words: Vec<u64> = CHAIN.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect();
    assert_eq!((words.len() - s) % (p + s), 0);
    let steps = words[s..].chunks_exact(p + s).map(|x| (x[..p].to_vec(), x[p..].to_vec())).collect();
    (words[..s].to_vec(), steps)
}

/// The path lanes: lane `u` moves `1 + u % 8` and starts from the balances lane `u - 1` wrote;
/// the published words are the other atoms.
fn path_lanes(tpl: &Template, pr: &PathRun, n: usize) -> Lanes {
    let mut xs = pr.start.clone();
    let start: Vec<u64> = pr.ins.iter().map(|&a| xs[a]).collect();
    let (mut public, mut traces, mut afters) = (Vec::with_capacity(n), Vec::with_capacity(n), Vec::with_capacity(n));
    for u in 0..n {
        xs[pr.amount] = 1 + (u as u64 % 8);
        let before: Vec<u64> = pr.ins.iter().map(|&a| xs[a]).collect();
        let x: Vec<u64> = pr.published.iter().map(|&a| xs[a]).collect();
        let (w, after) = pr.lane(&xs);
        let io: Vec<u64> = before.iter().chain(&x).chain(&after).chain(&[1]).copied().collect();
        tpl.check_ports(&io, &w).unwrap_or_else(|k| panic!("lane {u}, port position {k}"));
        for (&a, &v) in pr.ins.iter().zip(&after) {
            xs[a] = v;
        }
        traces.push(w);
        public.push(x);
        afters.push(after);
    }
    Lanes { start, public, traces, after: afters }
}

/// Sixteen chained TransferChecked lanes of the step rows prove and verify in both forms; a lane
/// with one word changed, a lane re-solved from another input state, and a receiver given another
/// amount, start or end state do not verify.
#[test]
fn sixteen_checked_lanes() {
    sixteen(Circuit::Trace);
}

/// As [`sixteen_checked_lanes`], every lane the reduced circuit of linear witness elimination.
#[test]
fn sixteen_reduced_lanes() {
    sixteen(Circuit::Reduced);
}

/// As [`sixteen_checked_lanes`], every lane the lane form: the receiver checks the positions that
/// are no lane word.
#[test]
fn sixteen_lane_form_lanes() {
    sixteen(Circuit::Lanes);
}

fn sixteen(circuit: Circuit) {
    let (tpl, _) = template(circuit);
    let n = 16;
    let ok = lanes(&tpl, None, n);
    let layout = tpl.layout(4);
    let words = table(&tpl, &layout, &ok);
    for form in [Form::Simd, Form::Ragged] {
        let cost = prove(&tpl, form, &ok, words.clone(), None).unwrap();
        eprintln!("{circuit:?} {form:?} 16 lanes: {cost:?}");
    }

    // Lane 5's destination balance after the transfer, changed in lane 5 and carried into lane 6:
    // the link holds and lane 5's credit row does not.
    let credit = tpl.s - 31 + 9;
    let mut changed = ok.traces.clone();
    changed[5][tpl.state_word(credit, true)] ^= 1;
    changed[6][tpl.state_word(credit, false)] ^= 1;
    let changed = Lanes { traces: changed, ..ok.clone() };
    for form in [Form::Simd, Form::Ragged] {
        let e = prove(&tpl, form, &changed, table(&tpl, &layout, &changed), None).unwrap_err();
        assert!(e.starts_with("verify lanes"), "one word, {form:?}: {e}");
    }

    // Lane 6 solved from a state lane 5 did not leave: its rows hold and the chain link does not.
    let mut other = ok.traces.clone();
    let mut state = ok.after[5].clone();
    state[credit] += 1;
    let given: Vec<u64> = state.iter().chain(&ok.public[6]).copied().collect();
    let w = tpl.step().witness(&given).unwrap();
    tpl.step().program().check(&state, &w).unwrap();
    other[6] = tpl.lane(&state, &ok.public[6], &tpl.step().program().state_of(&w), &w);
    let other = Lanes { traces: other, ..ok.clone() };
    let e = prove(&tpl, Form::Simd, &other, table(&tpl, &layout, &other), None).unwrap_err();
    assert!(e.starts_with("verify links"), "chain: {e}");

    // The receiver's statement differs from the lanes: an amount; at the start or at the end, a
    // balance (state position 9), a field every step passes through (position 1, which positions
    // 48 and 53 alias) or a field the step fixes to a constant (position 22); the authority lane 3
    // publishes. A position that is a lane word is held by the links, one that is not by the
    // receiver.
    let end = ok.end();
    let at = |k: usize| if matches!(tpl.ports[k], PortForm::Word(_)) { "verify links" } else { "receiver" };
    let (s, p) = (tpl.s, tpl.p);
    let mut cases: Vec<(String, &str, Vec<Vec<u64>>, Vec<u64>, Vec<u64>)> = Vec::new();
    let mut public = ok.public.clone();
    public[3][0] += 1;
    cases.push(("amount".into(), at(s), public, ok.start.clone(), end.to_vec()));
    for (what, j) in [("balance", 9), ("passed-through", 1), ("constant", 22)] {
        let mut start = ok.start.clone();
        start[j] ^= 1;
        cases.push((format!("{what} at the start"), at(j), ok.public.clone(), start, end.to_vec()));
        let mut last = end.to_vec();
        last[j] ^= 1;
        cases.push((format!("{what} at the end"), at(s + p + j), ok.public.clone(), ok.start.clone(), last));
    }
    let mut public = ok.public.clone();
    public[3][2] ^= 1;
    cases.push(("authority".into(), at(s + 2), public, ok.start.clone(), end.to_vec()));
    for (what, expect, public, start, end) in &cases {
        let receiver = Statement { public, start, end };
        let e = prove(&tpl, Form::Simd, &ok, words.clone(), Some(receiver)).unwrap_err();
        assert!(e.starts_with(*expect), "{what}: {e}");
    }
    // The same statement, given to the receiver separately, verifies.
    let same = Statement { public: &ok.public, start: &ok.start, end };
    prove(&tpl, Form::Simd, &ok, words, Some(same)).unwrap();
}

/// Sixteen chained lanes of the compiled path circuit prove and verify in both forms; a lane with
/// one word changed, a lane run from a balance the previous lane did not leave, and a receiver
/// given another amount, start or end balance do not verify.
#[test]
fn sixteen_path_lanes() {
    sixteen_path(Circuit::Path);
}

/// As [`sixteen_path_lanes`], every lane the linear witness elimination of the path circuit.
#[test]
fn sixteen_path_elim_lanes() {
    sixteen_path(Circuit::PathElim);
}

fn sixteen_path(circuit: Circuit) {
    let (tpl, pr) = template(circuit);
    let pr = pr.unwrap();
    let n = 16;
    let ok = lanes(&tpl, Some(&pr), n);
    let layout = tpl.layout(4);
    let words = table(&tpl, &layout, &ok);
    for form in [Form::Simd, Form::Ragged] {
        let cost = prove(&tpl, form, &ok, words.clone(), None).unwrap();
        eprintln!("{circuit:?} {form:?} 16 lanes: {cost:?}");
    }

    // Lane 5's first written balance, changed in lane 5 and carried into lane 6: the link holds and
    // lane 5's binding of that balance to its sum does not.
    let mut changed = ok.traces.clone();
    changed[5][tpl.state_word(0, true)] ^= 1;
    changed[6][tpl.state_word(0, false)] ^= 1;
    let changed = Lanes { traces: changed, ..ok.clone() };
    for form in [Form::Simd, Form::Ragged] {
        let e = prove(&tpl, form, &changed, table(&tpl, &layout, &changed), None).unwrap_err();
        assert!(e.starts_with("verify lanes"), "one word, {form:?}: {e}");
    }

    // Lane 6 run from a balance lane 5 did not leave: its rows hold and the chain link does not.
    let mut xs = pr.start.clone();
    for (k, &a) in pr.ins.iter().enumerate() {
        xs[a] = ok.after[5][k];
    }
    for (i, &a) in pr.published.iter().enumerate() {
        xs[a] = ok.public[6][i];
    }
    xs[pr.ins[0]] += 1;
    let mut other = ok.traces.clone();
    other[6] = pr.lane(&xs).0;
    let other = Lanes { traces: other, ..ok.clone() };
    let e = prove(&tpl, Form::Simd, &other, table(&tpl, &layout, &other), None).unwrap_err();
    assert!(e.starts_with("verify links"), "chain: {e}");

    // The receiver's statement differs from the lanes: lane 3's amount, a balance at the start or
    // at the end.
    let end = ok.end();
    let amount = pr.published.iter().position(|&a| a == pr.amount).unwrap();
    let mut public = ok.public.clone();
    public[3][amount] += 1;
    let mut start = ok.start.clone();
    start[1] += 1;
    let mut last = end.to_vec();
    last[0] -= 1;
    for (what, receiver) in [
        ("amount", Statement { public: &public, start: &ok.start, end }),
        ("start", Statement { public: &ok.public, start: &start, end }),
        ("end", Statement { public: &ok.public, start: &ok.start, end: &last }),
    ] {
        let e = prove(&tpl, Form::Simd, &ok, words.clone(), Some(receiver)).unwrap_err();
        assert!(e.starts_with("verify links"), "{what}: {e}");
    }
    let same = Statement { public: &ok.public, start: &ok.start, end };
    prove(&tpl, Form::Simd, &ok, words, Some(same)).unwrap();
}

/// Cost per lane: `CHECKED_LANES` (comma-separated powers of two, default `16,256,4096`),
/// `CHECKED_LANES_FORM` (`simd`, `ragged`, `elim` / `elim-ragged` for the reduced circuit,
/// `lanes` / `lanes-ragged` for the lane form, `path` / `path-ragged` / `path-elim` /
/// `path-elim-ragged` for the compiled path circuit),
/// `CHECKED_LANES_REPS` (default 3; the best of them), `CHECKED_LANES_CHAIN` (link only that
/// many chained state words), `CHECKED_LANES_LINKS=0` (no links). One size per process gives that size's peak RSS.
#[test]
#[ignore = "measurement"]
fn lanes_cost() {
    let (circuit, form) = match std::env::var("CHECKED_LANES_FORM").as_deref() {
        Ok("ragged") => (Circuit::Trace, Form::Ragged),
        Ok("elim") => (Circuit::Reduced, Form::Simd),
        Ok("elim-ragged") => (Circuit::Reduced, Form::Ragged),
        Ok("lanes") => (Circuit::Lanes, Form::Simd),
        Ok("lanes-ragged") => (Circuit::Lanes, Form::Ragged),
        Ok("path") => (Circuit::Path, Form::Simd),
        Ok("path-ragged") => (Circuit::Path, Form::Ragged),
        Ok("path-elim") => (Circuit::PathElim, Form::Simd),
        Ok("path-elim-ragged") => (Circuit::PathElim, Form::Ragged),
        _ => (Circuit::Trace, Form::Simd),
    };
    let (mut tpl, path) = template(circuit);
    // `CHECKED_LANES_CHAIN=k`: link only the first `k` chained state words (a cost measurement of
    // the link against its ports; such a proof binds less of the state).
    let label = match std::env::var("CHECKED_LANES_CHAIN").ok().and_then(|k| k.parse::<usize>().ok()) {
        Some(k) => {
            tpl.chained.truncate(k);
            tpl.state_in.truncate(k);
            tpl.state_out.truncate(k);
            format!("{circuit:?}/chain{k}")
        }
        None => format!("{circuit:?}"),
    };
    // `CHECKED_LANES_LINKS=0`: the lanes' rows only, no links (the link's zero-port point).
    let label = if std::env::var("CHECKED_LANES_LINKS").as_deref() == Ok("0") {
        tpl.one = None;
        format!("{label}/no-links")
    } else {
        label
    };
    lane_kit::lanes_cost(&tpl, &label, form, &sizes("CHECKED_LANES"), reps(), |n| lanes(&tpl, path.as_ref(), n), |_| None);
}

/// SLBC term code of a shift (Lean `encodeSlabCircuitSlbc`).
fn shift_code(op: ShiftOp) -> Vec<u8> {
    match op {
        ShiftOp::Id => vec![0, 0],
        ShiftOp::Sll(s) => vec![1, s],
        ShiftOp::Srl(s) => vec![2, s],
        ShiftOp::Sar(s) => vec![3, s],
        ShiftOp::Rotr32(s) => vec![4, s],
        ShiftOp::Rotr64(s) => vec![5, s],
        ShiftOp::Sll32(s) => vec![6, s],
        ShiftOp::Srl32(s) => vec![7, s],
        ShiftOp::Rsm { rot, ash, mask } => vec![0x80, rot, ash, mask.k, mask.start, mask.lenm1],
        ShiftOp::LaneRot32 { .. } => panic!("no SLBC code for {op:?}"),
    }
}

fn put32(b: &mut Vec<u8>, v: usize) {
    b.extend(u32::try_from(v).unwrap().to_le_bytes());
}

/// Flat row `r` of `sys` as three SLBC linear forms, word `k` written as `word(k)`.
fn put_row(b: &mut Vec<u8>, sys: &WordSystem, r: usize, word: impl Fn(usize) -> usize) {
    for s in 0..3 {
        let terms = sys.row_terms(r, s);
        b.extend(sys.consts[r][s].to_le_bytes());
        put32(b, terms.len());
        for t in terms {
            put32(b, word(t.word_index()));
            b.extend(shift_code(t.shift_op()));
        }
    }
}

/// `SLBC` header: magic, version, `numWords`, no public words, `n_and` flat AND rows, no
/// multiplications, tables or reads, then `n_blocks` for v2.
fn slbc_header(version: usize, num_words: usize, n_and: usize, n_blocks: Option<usize>) -> Vec<u8> {
    let mut b = b"SLBC".to_vec();
    for v in [version, num_words, 0, n_and, 0, 0, 0].into_iter().chain(n_blocks) {
        put32(&mut b, v);
    }
    b
}

/// `n` copies of `sys` as flat `SLBC` v1 AND rows, copy `u` on words `u * stride + k`.
fn slbc_flat(sys: &WordSystem, n: usize, stride: usize) -> Vec<u8> {
    let rows = sys.num_rows();
    let mut b = slbc_header(1, n * stride, n * rows, None);
    for u in 0..n {
        for r in 0..rows {
            put_row(&mut b, sys, r, |k| u * stride + k);
        }
    }
    b
}

/// `n` instances of `sys` as one `SLBC` v2 `UniformRowBlock`: code `k` is word `k + r * stride`
/// in instance `r`, the template is `sys`'s rows.
fn slbc_block(sys: &WordSystem, n: usize, stride: usize) -> Vec<u8> {
    let (rows, words) = (sys.num_rows(), sys.word_count);
    let mut b = slbc_header(2, n * stride, 0, Some(1));
    for v in [n, 0, words, rows, 0] {
        put32(&mut b, v);
    }
    for k in 0..words {
        b.push(0);
        put32(&mut b, k);
        put32(&mut b, stride);
    }
    for r in 0..rows {
        put_row(&mut b, sys, r, |k| k);
    }
    b
}

fn best<T>(reps: usize, mut f: impl FnMut() -> (Duration, T)) -> (Duration, T) {
    (0..reps).map(|_| f()).min_by_key(|(d, _)| *d).unwrap()
}

/// N instances of the TransferChecked step rows (`CHECKED_FAMILY`, default `16,256,4096`, best
/// of `CHECKED_LANES_REPS`), each an honest lane of the chain, proved three ways on the same
/// words (instance `u` at words `u * 2^word_vars ..`) and verified:
///
/// * `flat`: N copies as flat `SLBC` v1 AND rows;
/// * `block`: one `SLBC` v2 `UniformRowBlock` of N instances of the template;
/// * `simd`: one [`SimdWordAndCo`] of N lanes of the template (no link).
///
/// `flat` and `block` run twice: hiding, through `prove_slab_circuit` (Everyday80), and transparent, the circuit's [`WordSystem`] by one
/// [`WordAndCo`] on a [`SlabProver`] as `simd` runs. The descriptor is the `SLBC` bytes, or for
/// `simd` the template's `WPRG` bytes.
#[test]
#[ignore = "measurement"]
fn family_cost() {
    let reps = reps();
    let (tpl, _) = template(Circuit::Trace);
    let stride = 1usize << tpl.word_vars;
    // The step rows over the step's words (the template's system also counts the link words).
    let sys = WordSystem { word_count: tpl.words, ..tpl.system.clone() };
    let ms = |d: Duration| d.as_secs_f64() * 1e3;
    for n in sizes("CHECKED_FAMILY") {
        let l = lanes(&tpl, None, n);
        let lane_vars = n.trailing_zeros() as usize;
        let mut witness = vec![0u64; n * stride];
        for (u, w) in l.traces.iter().enumerate() {
            witness[u * stride..u * stride + w.len()].copy_from_slice(w);
        }
        for (name, slbc) in [("flat", slbc_flat(&sys, n, stride)), ("block", slbc_block(&sys, n, stride))] {
            let c = LoadedSlabCircuit::from_slbc_bytes(&slbc).unwrap();
            c.check_witness(&[], &witness).unwrap();
            let mut rng = XofRng::from_seed([0x5d; 32]);
            let (prove_t, proof) = best(reps, || {
                let s = Instant::now();
                let p = prove_slab_circuit(&c, &[], &witness, STATEMENT, BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &mut rng).unwrap();
                (s.elapsed(), p)
            });
            let (verify_t, ()) = best(reps, || {
                let s = Instant::now();
                verify_slab_circuit(&c, &[], STATEMENT, BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &proof).unwrap();
                (s.elapsed(), ())
            });
            eprintln!(
                "FAMILY form={name} mode=hiding n={n} descriptor_bytes={} prove_ms={:.3} verify_ms={:.3} bytes={}",
                slbc.len(),
                ms(prove_t),
                ms(verify_t),
                proof.byte_len()
            );
            let sys = c.word_system();
            let layout = Layout::new(&[("words", WordAndCo::segment_vars(sys))]).unwrap();
            let co = WordAndCo::new(&layout, "words", sys).unwrap();
            let mut words = vec![0u64; layout.words()];
            co.fill(&layout, &witness, &mut words);
            let (_, cost) = best(reps, || {
                let cost = run(&layout, words.clone(), std::slice::from_ref(&co), |p| p.byte_len(), &[], None, None).unwrap();
                (cost.prove(), cost)
            });
            eprintln!(
                "FAMILY form={name} mode=transparent n={n} descriptor_bytes={} prove_ms={:.3} commit_ms={:.3} rows_ms={:.3} open_ms={:.3} verify_ms={:.3} bytes={} (rows {} opening {})",
                slbc.len(),
                ms(cost.prove()),
                ms(cost.commit),
                ms(cost.lanes),
                ms(cost.open),
                ms(cost.verify),
                cost.bytes(),
                cost.lanes_bytes,
                cost.opening_bytes
            );
        }
        let layout = tpl.layout(lane_vars);
        let words = table(&tpl, &layout, &l);
        let co = SimdWordAndCo::new(&layout, SEG, &tpl.system, lane_vars).unwrap();
        let (_, cost) = best(reps, || {
            let cost = run(&layout, words.clone(), std::slice::from_ref(&co), |p| p.byte_len(), &[], None, None).unwrap();
            (cost.prove(), cost)
        });
        eprintln!(
            "FAMILY form=simd mode=transparent n={n} descriptor_bytes={} prove_ms={:.3} commit_ms={:.3} rows_ms={:.3} open_ms={:.3} verify_ms={:.3} bytes={} (rows {} opening {})",
            sys.to_bytes().len(),
            ms(cost.prove()),
            ms(cost.commit),
            ms(cost.lanes),
            ms(cost.open),
            ms(cost.verify),
            cost.bytes(),
            cost.lanes_bytes,
            cost.opening_bytes
        );
    }
}

/// A pin of the lane form: `w word & mask = value`, `mask` one run of bits (Lean
/// `Dsig.Compiler.SlabMasks.Pin`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Pin {
    word: usize,
    mask: u64,
    value: u64,
}

impl Pin {
    /// The run: its lowest bit and its width.
    fn run(&self) -> (usize, usize) {
        let lo = self.mask.trailing_zeros() as usize;
        let width = 64 - lo - self.mask.leading_zeros() as usize;
        assert_eq!(self.mask, (u64::MAX >> (64 - width)) << lo, "one run of bits");
        (lo, width)
    }
}

fn side(sys: &WordSystem, r: usize, s: usize) -> WordLin {
    WordLin { terms: sys.row_terms(r, s).iter().map(|t| (t.word_index(), t.shift_op())).collect(), constant: sys.consts[r][s] }
}

/// The lane form's rows `op(w) & K = c` (one word under `Id` or `Srl` on one side, constants on
/// the other two) as pins, and the other rows: Lean `Dsig.Compiler.SlabMasks.maskSplit`
/// (`maskSplit_sat`), read off the rows here. The test compares the pins with the seven
/// `maskSplit` gives on `spl_token_transfer_checked_lanes.slbc`; the measurement is of that form,
/// not of an emitted artifact.
fn mask_split(sys: &WordSystem) -> (WordSystem, Vec<Pin>) {
    let mut rest = WordSystem::new(sys.word_count);
    let mut pins = Vec::new();
    for r in 0..sys.num_rows() {
        let [a, b, c] = [0, 1, 2].map(|s| side(sys, r, s));
        let pin = match (&a.terms[..], &b.terms[..], &c.terms[..]) {
            ([(w, op)], [], []) if a.constant == 0 => Some((*w, *op, b.constant)),
            ([], [(w, op)], []) if b.constant == 0 => Some((*w, *op, a.constant)),
            _ => None,
        };
        let pin = pin.and_then(|(word, op, k)| match op {
            ShiftOp::Id => Some(Pin { word, mask: k, value: c.constant }),
            ShiftOp::Srl(s) if (k << s) >> s == k => Some(Pin { word, mask: k << s, value: c.constant << s }),
            _ => None,
        });
        match pin {
            Some(p) if p.value & !p.mask == 0 => pins.push(p),
            _ => rest.push_lin(&a, &b, &c),
        }
    }
    (rest, pins)
}

/// The pins of `n` lanes as wiring on the lanes' segment: a pin to zeros is one strided run of
/// zeros, one with ones the pattern written once at a spare word of lane 0 (`spare`, a word past
/// the link words) and one strided copy of every lane's run onto it (Lean
/// `Dsig.Verifier.WiringForms.Wiring.pin`).
fn pin_wiring(tpl: &Template, pins: &[Pin], n: usize) -> Wiring {
    let layout = tpl.layout(n.trailing_zeros() as usize);
    let seg = layout.id(SEG).unwrap();
    let stride = 1usize << tpl.stride_vars();
    let at = |word: usize, bit: usize| layout.position(seg, (word << 6) | bit);
    let mut wiring = Wiring::default();
    for (k, p) in pins.iter().filter(|p| p.value != 0).enumerate() {
        let (lo, width) = p.run();
        let spare = spare_word(tpl, k);
        wiring.fix_word(at(spare, 0), p.value >> lo, width);
        wiring.equal_strided(at(p.word, lo), stride, at(spare, 0), 0, n, width);
    }
    for p in pins.iter().filter(|p| p.value == 0) {
        let (lo, width) = p.run();
        wiring.fix_zero_strided(at(p.word, lo), stride, n, width);
    }
    wiring
}

/// The `k`-th spare word of a lane: past the circuit's and the link words, inside the stride.
fn spare_word(tpl: &Template, k: usize) -> usize {
    let w = tpl.words + 3 + k;
    assert!(w < 1 << tpl.word_vars, "no spare word in the lane's stride");
    w
}

/// The lane-form lanes with lane 0's spare words holding the patterns of the pins with ones.
fn pinned_lanes(tpl: &Template, pins: &[Pin], n: usize) -> Lanes {
    let mut l = lanes(tpl, None, n);
    let ones: Vec<&Pin> = pins.iter().filter(|p| p.value != 0).collect();
    let lane0 = &mut l.traces[0];
    lane0.resize(spare_word(tpl, ones.len().max(1) - 1) + 1, 0);
    for (k, p) in ones.iter().enumerate() {
        lane0[spare_word(tpl, k)] = p.value >> p.run().0;
    }
    l
}

/// The lane form with its pins split off: the rows that remain and the pins `maskSplit` gives.
fn masked_template() -> (Template, Vec<Pin>) {
    let (mut tpl, _) = template(Circuit::Lanes);
    let (rest, pins) = mask_split(&tpl.system);
    let expect = [
        (3, 0x0000_ffff_0000_0000, 0x0000_0001_0000_0000),
        (10, 0x0000_00ff_0000_0000, 0x0000_0001_0000_0000),
        (2, 0xff, 0),
        (6, 0x0000_ff00_0000_0000, 0x0000_0100_0000_0000),
        (4, 0xffff_ff00_0000_0000, 0),
        (7, 0xffff_ffff_ffff_0000, 0),
        (11, 0xffff_ff00_0000_0000, 0),
    ];
    let got: Vec<(usize, u64, u64)> = pins.iter().map(|p| (p.word, p.mask, p.value)).collect();
    assert_eq!(got, expect, "the pins of Lean maskSplit");
    assert_eq!((tpl.system.num_rows(), rest.num_rows()), (22, 15));
    tpl.system = rest;
    (tpl, pins)
}

/// Sixteen lane-form lanes with the seven pins as wiring instead of rows prove and verify; a lane
/// whose pinned bit differs, its other rows holding, does not verify, at the wiring (the lanes'
/// rows only, no links, so that nothing else reads the word).
#[test]
fn sixteen_masked_lanes() {
    let (mut tpl, pins) = masked_template();
    let ok = pinned_lanes(&tpl, &pins, 16);
    let layout = tpl.layout(4);
    let wiring = pin_wiring(&tpl, &pins, 16);
    let cost = lane_kit::prove_wired(&tpl, Form::Simd, &ok, table(&tpl, &layout, &ok), None, Some(&wiring)).unwrap();
    eprintln!("masked 16 lanes: {cost:?}");
    let (word, bit) = pins
        .iter()
        .flat_map(|p| (0..64).filter(move |b| p.mask >> b & 1 == 1).map(move |b| (p.word, b)))
        .find(|&(w, b)| {
            let mut lane = ok.traces[5].clone();
            lane[w] ^= 1 << b;
            lane.resize(tpl.system.word_count, 0);
            tpl.system.eval_check(&lane)
        })
        .expect("a pinned bit no remaining row reads");
    let mut traces = ok.traces.clone();
    traces[5][word] ^= 1 << bit;
    let changed = Lanes { traces, ..ok.clone() };
    tpl.one = None;
    let e = lane_kit::prove_wired(&tpl, Form::Simd, &changed, table(&tpl, &layout, &changed), None, Some(&wiring)).unwrap_err();
    assert!(e.starts_with("verify wiring"), "pinned bit {bit} of word {word}: {e}");
}

/// [`lanes_cost`] of the lane form with its pins as wiring (`CHECKED_LANES`, `CHECKED_LANES_REPS`).
#[test]
#[ignore = "measurement"]
fn masked_lanes_cost() {
    let (tpl, pins) = masked_template();
    lane_kit::lanes_cost(&tpl, "Lanes-pins-wired", Form::Simd, &sizes("CHECKED_LANES"), reps(), |n| pinned_lanes(&tpl, &pins, n), |n| {
        Some(pin_wiring(&tpl, &pins, n))
    });
}
