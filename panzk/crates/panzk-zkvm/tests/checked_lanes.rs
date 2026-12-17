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
//! Measured 2026-12-17 on persvati (working tree over 57b4860ad), one thread, bench mode on CPU 1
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
//! holds the atoms of the example input; lane `u` moves `1 + u % 8`.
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
use std::collections::HashMap;
use std::sync::Arc;
use std::time::{Duration, Instant};

use dsig_binfield::{BinTarget, BinTranscript, BinZkProfile};
use dsig_field::rng::XofRng;
use dsig_slab::adjacent_link::{PublicTable, RecordSource, StaticTarget};
use dsig_slab::word_ops::{
    RaggedRegionSpec, RaggedSimdWordAndCo, ShiftOp, SimdWordAndCo, WordAndCo, WordCircuitBundle, WordSystem,
};
use dsig_slab::{
    AdjacentHost, AdjacentLinkCo, CoProver, CoVerifier, Layout, LinkPort, LoadedSlabCircuit, SegId, SlabProver, SlabVerifier,
    prove_slab_circuit, verify_slab_circuit,
};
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
const STATEMENT: &[u8] = b"panzk-zkvm/checked-lanes/v1";
const SEG: &str = "lanes";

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

/// Where one port position's value is in a lane (Lean `PortForm`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum PortForm {
    Word(usize),
    Const(u64),
    /// A value of the lane that no word holds, named by its number.
    Free(u64),
}

fn u32s(bytes: &[u8]) -> Vec<usize> {
    bytes.chunks_exact(4).map(|b| u32::from_le_bytes(b.try_into().unwrap()) as usize).collect()
}

/// `.forms`: per position a kind byte (0 word, 1 constant, 2 free value) and a `u64` LE payload.
fn port_forms(bytes: &[u8]) -> Vec<PortForm> {
    assert_eq!(bytes.len() % 9, 0);
    bytes
        .chunks_exact(9)
        .map(|b| {
            let v = u64::from_le_bytes(b[1..].try_into().unwrap());
            match b[0] {
                0 => PortForm::Word(v as usize),
                1 => PortForm::Const(v),
                2 => PortForm::Free(v),
                k => panic!("port form kind {k}"),
            }
        })
        .collect()
}

/// The circuit, its ports and the lane geometry, all read from the emitted bytes.
struct Template {
    step: StepProgram,
    /// [`Circuit::Path`] and [`Circuit::PathElim`]: the lane's circuit and definitions.
    path: Option<PathRun>,
    system: WordSystem,
    /// [`Circuit::Reduced`] and [`Circuit::Lanes`]: the loaded circuit and, per lane word `k`, the
    /// trace word `keep[k]`.
    reduced: Option<(LoadedSlabCircuit, Vec<usize>)>,
    /// Per port position, state_in (`s`) ++ published (`p`) ++ state_out (`s`) ++ [one], its form.
    ports: Vec<PortForm>,
    s: usize,
    p: usize,
    /// The state positions that are lane words on both sides, linked lane to lane, and their
    /// input and output words.
    chained: Vec<usize>,
    state_in: Vec<usize>,
    state_out: Vec<usize>,
    /// The published positions that are lane words, and their words.
    public_pos: Vec<usize>,
    public: Vec<usize>,
    /// The constant-one word (the trace's `oneW`, the first word after the declared inputs).
    one: usize,
    /// The link words, the first three past the circuit's words.
    next: usize,
    first: usize,
    last: usize,
    word_vars: usize,
}

impl Template {
    fn load(circuit: Circuit) -> Self {
        use PortForm::*;
        let step = StepProgram::from_lean_wprg(WPRG).unwrap();
        let ports = step.program().ports().clone();
        let mut path = None;
        let (system, reduced, forms) = match circuit {
            Circuit::Trace => {
                let bundle = WordCircuitBundle::from_lean_wprg_bytes(WPRG).unwrap();
                assert!(bundle.mul_rows.is_empty());
                let words = ports.state_in.iter().chain(&ports.public).chain(&ports.state_out).chain([&bundle.input_words]);
                (bundle.and_system, None, words.map(|&w| Word(w)).collect::<Vec<_>>())
            }
            Circuit::Reduced => {
                let c = LoadedSlabCircuit::from_slbc_bytes(ELIM_SLBC).unwrap();
                assert!(c.is_word_and_only());
                let keep = u32s(ELIM_KEEP);
                assert_eq!(keep.len(), c.num_words());
                // `pubIoWords`: state_in ++ published ++ state_out ++ [one], entries may repeat.
                let forms = c.pub_io_words().iter().map(|&w| Word(w)).collect();
                (c.word_system().unrolled(), Some((c, keep)), forms)
            }
            Circuit::Lanes => {
                let c = LoadedSlabCircuit::from_slbc_bytes(LANES_SLBC).unwrap();
                let system = c.pure_and_system().expect("the lane form is AND rows without public words");
                let keep = u32s(LANES_KEEP);
                assert_eq!(keep.len(), c.num_words());
                (system, Some((c, keep)), port_forms(LANES_FORMS))
            }
            Circuit::Path | Circuit::PathElim => {
                let pr = match circuit {
                    Circuit::Path => PathRun::load(PATH_SLBC, PATH_SLRN),
                    _ => PathRun::load(PATH_ELIM_SLBC, PATH_ELIM_SLRN),
                };
                let io = pr.c.pub_io_words();
                let forms = pr.ports().iter().map(|&k| Word(io[k])).collect();
                let system = pr.c.word_system().unrolled();
                path = Some(pr);
                (system, None, forms)
            }
        };
        let (s, p) = match &path {
            Some(pr) => (pr.ins.len(), pr.published.len()),
            None => (ports.state_in.len(), ports.public.len()),
        };
        assert_eq!(forms.len(), 2 * s + p + 1);
        let Word(one) = forms[2 * s + p] else { panic!("the constant-one position is not a lane word") };
        // A state position is a word on both sides (linked), one constant on both sides, or one
        // free value on both sides (passed through every lane; the receiver checks it).
        let mut chained = Vec::new();
        for j in 0..s {
            match (forms[j], forms[s + p + j]) {
                (Word(_), Word(_)) => chained.push(j),
                (Const(a), Const(b)) => assert_eq!(a, b, "state position {j}: no step follows another"),
                (Free(a), Free(b)) if a == b => {}
                pair => panic!("state position {j}: no link for {pair:?}"),
            }
        }
        let word = |k: usize| match forms[k] {
            Word(w) => w,
            f => unreachable!("{f:?}"),
        };
        let state_in = chained.iter().map(|&j| word(j)).collect();
        let state_out = chained.iter().map(|&j| word(s + p + j)).collect();
        let public_pos: Vec<usize> = (0..p).filter(|&i| matches!(forms[s + i], Word(_))).collect();
        let public = public_pos.iter().map(|&i| word(s + i)).collect();

        let n = system.word_count;
        let word_vars = system.transparent_word_vars();
        assert!(n + 3 <= 1 << word_vars, "no room for the link words in a lane");
        // The link enables are compared with `one`: some row reads only `one`, holds when it is 1
        // and fails when it is 0 (in the trace, `checkedRows`' first row `oneW = 1`).
        let pins_one = (0..system.num_rows()).any(|r| {
            let only_one = (0..3).all(|s| system.row_terms(r, s).iter().all(|t| t.word_index() == one));
            let holds = |v: u64| {
                let mut w = vec![0u64; n];
                w[one] = v;
                let [a, b, c] = system.eval_row(r, &w);
                (a & b) ^ c == 0
            };
            only_one && holds(1) && !holds(0)
        });
        assert!(pins_one, "no row fixes the constant-one word");
        Self {
            step,
            path,
            system,
            reduced,
            ports: forms,
            s,
            p,
            chained,
            state_in,
            state_out,
            public_pos,
            public,
            one,
            next: n,
            first: n + 1,
            last: n + 2,
            word_vars,
        }
    }

    /// The lane word of state position `j`, on the input side or the output side.
    fn state_word(&self, j: usize, output: bool) -> usize {
        match self.ports[if output { self.s + self.p + j } else { j }] {
            PortForm::Word(w) => w,
            f => panic!("state position {j} is {f:?}"),
        }
    }

    /// A lane's words from its solved trace `w`, which ran from `before` on the published words
    /// `x` to `after`: the trace itself, or the words `keep` names, which satisfy the circuit
    /// (with ports `before ++ x ++ after ++ [1]` when it has public words); the port forms hold.
    fn lane(&self, before: &[u64], x: &[u64], after: &[u64], w: &[u64]) -> Vec<u64> {
        let io: Vec<u64> = before.iter().chain(x).chain(after).chain(&[1]).copied().collect();
        let lane = match &self.reduced {
            None => w.to_vec(),
            Some((c, keep)) => {
                let lane: Vec<u64> = keep.iter().map(|&k| w[k]).collect();
                c.check_witness(if c.pub_io_len() == 0 { &[] } else { &io }, &lane).unwrap();
                lane
            }
        };
        self.check_ports(&io, &lane).unwrap_or_else(|k| panic!("port position {k}"));
        lane
    }

    /// Lean `forms.map (eval w f) = s ++ x ++ t ++ [1]` for some free values `f`: a word position
    /// holds its lane word, a constant position its constant, positions naming one free value one
    /// value.
    fn check_ports(&self, io: &[u64], lane: &[u64]) -> Result<(), usize> {
        let mut free = HashMap::new();
        for (k, (&f, &v)) in self.ports.iter().zip(io).enumerate() {
            let holds = match f {
                PortForm::Word(w) => lane[w] == v,
                PortForm::Const(c) => c == v,
                PortForm::Free(f) => *free.entry(f).or_insert(v) == v,
            };
            if !holds {
                return Err(k);
            }
        }
        Ok(())
    }

    /// What the receiver checks itself, the port positions that are no lane word: a constant
    /// state position holds its constant at the start and at the end; a free value of the state is
    /// passed through every lane, so the start, the end and every lane's published positions
    /// naming it hold one value; a free value only published holds one value within each lane; a
    /// constant published position holds its constant in every lane.
    fn receiver(&self, st: &Statement<'_>) -> Result<(), String> {
        use PortForm::*;
        let (s, p) = (self.s, self.p);
        let mut through = HashMap::new();
        for j in 0..s {
            let holds = match self.ports[j] {
                Word(_) => true,
                Const(c) => st.start[j] == c && st.end[j] == c,
                Free(f) => {
                    let v = *through.entry(f).or_insert(st.start[j]);
                    st.start[j] == v && st.end[j] == v
                }
            };
            if !holds {
                return Err(format!("state position {j}"));
            }
        }
        for (u, x) in st.public.iter().enumerate() {
            let mut own = HashMap::new();
            for (i, &xi) in x.iter().enumerate().take(p) {
                let holds = match self.ports[s + i] {
                    Word(_) => true,
                    Const(c) => xi == c,
                    Free(f) => match through.get(&f) {
                        Some(&v) => xi == v,
                        None => *own.entry(f).or_insert(xi) == xi,
                    },
                };
                if !holds {
                    return Err(format!("published position {i} of lane {u}"));
                }
            }
        }
        Ok(())
    }

    fn stride_vars(&self) -> usize {
        6 + self.word_vars
    }

    fn layout(&self, lane_vars: usize) -> Layout {
        Layout::new(&[(SEG, self.system.simd_segment_vars(lane_vars))]).unwrap()
    }
}

/// The start state, then per lane its published words, its words ([`Template::lane`]) and the
/// state it leaves.
#[derive(Clone)]
struct Lanes {
    start: Vec<u64>,
    public: Vec<Vec<u64>>,
    traces: Vec<Vec<u64>>,
    after: Vec<Vec<u64>>,
}

impl Lanes {
    fn end(&self) -> &[u64] {
        self.after.last().unwrap()
    }

    fn statement(&self) -> Statement<'_> {
        Statement { public: &self.public, start: &self.start, end: self.end() }
    }
}

fn chain(tpl: &Template) -> (Vec<u64>, Vec<(Vec<u64>, Vec<u64>)>) {
    let (s, p) = (tpl.s, tpl.p);
    let words: Vec<u64> = CHAIN.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect();
    assert_eq!((words.len() - s) % (p + s), 0);
    let steps = words[s..].chunks_exact(p + s).map(|x| (x[..p].to_vec(), x[p..].to_vec())).collect();
    (words[..s].to_vec(), steps)
}

fn lanes(tpl: &Template, n: usize) -> Lanes {
    if let Some(pr) = &tpl.path {
        return path_lanes(tpl, pr, n);
    }
    let (start, steps) = chain(tpl);
    assert_eq!(steps.len(), 4);
    let p = tpl.step.program();
    let mut state = start.clone();
    let mut public = Vec::with_capacity(n);
    let mut traces = Vec::with_capacity(n);
    let mut afters = Vec::with_capacity(n);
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
        let after = p.state_of(&w);
        if let Some((_, reference)) = steps.get(u) {
            assert_eq!(&after, reference, "lane {u} differs from the reference run");
        }
        traces.push(tpl.lane(&state, &x, &after, &w));
        public.push(x);
        afters.push(after.clone());
        state = after;
    }
    Lanes { start, public, traces, after: afters }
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

/// The public instruction table: per lane `[1, NEXT, FIRST, LAST, published words..]` (the
/// published positions that are lane words).
fn instructions(tpl: &Template, public: &[Vec<u64>], lane_vars: usize) -> PublicTable {
    let n = public.len();
    let rows = (0..n)
        .map(|u| {
            let mut r = vec![1, u64::from(u + 1 < n), u64::from(u == 0), u64::from(u + 1 == n)];
            r.extend(tpl.public_pos.iter().map(|&i| public[u][i]));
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

/// The links of statement `st`: the chain, the instruction table, the start and the end, over the
/// lane words of the chained state positions and of the published positions.
fn link(tpl: &Template, layout: &Layout, lane_vars: usize, st: &Statement<'_>) -> AdjacentLinkCo {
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
    let row = |state: &[u64]| {
        let r: Vec<u64> = [1].into_iter().chain(tpl.chained.iter().map(|&j| state[j])).collect();
        RecordSource::Public(Arc::new(PublicTable { lane_vars: 0, rows: vec![r] }))
    };
    let cols = |c: usize| (0..c).collect::<Vec<_>>();
    let own: Vec<usize> = [tpl.next, tpl.first, tpl.last].iter().chain(&tpl.public).copied().collect();
    let s = tpl.chained.len();
    let table = instructions(tpl, st.public, lane_vars);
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
        host(StaticTarget::Row(0), row(st.start), cols(1 + s), tpl.first, &tpl.state_in),
        host(StaticTarget::Row(0), row(st.end), cols(1 + s), tpl.last, &tpl.state_out),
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

/// Commit `words`, run `co` and the link (prover's, verifier's) when there is one, open, verify.
fn run<C>(
    layout: &Layout,
    words: Vec<u64>,
    co: &C,
    bytes: impl Fn(&<C as CoProver>::Proof) -> usize,
    link: Option<(&AdjacentLinkCo, &AdjacentLinkCo)>,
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
    let links = match link {
        Some((prover_link, _)) => Some(sp.run(prover_link, &mut rng, &mut t).map_err(|e| format!("links {e:?}"))?),
        None => None,
    };
    cost.links = s.elapsed();
    let s = Instant::now();
    let opening = sp.open(&mut t).map_err(|e| format!("open {e:?}"))?;
    cost.open = s.elapsed();
    cost.lanes_bytes = bytes(&lanes);
    cost.links_bytes = links.as_ref().map_or(0, |l| l.byte_len());
    cost.opening_bytes = opening.byte_len();

    let s = Instant::now();
    let mut tv = BinTranscript::new(STATEMENT);
    let mut sv = SlabVerifier::new(layout.clone(), &opening.commitment, target, STATEMENT, &mut tv).map_err(|e| format!("verify {e:?}"))?;
    sv.run(co, &lanes, &mut tv).map_err(|e| format!("verify lanes {e:?}"))?;
    if let (Some((_, verifier_link)), Some(links)) = (link, &links) {
        sv.run(verifier_link, links, &mut tv).map_err(|e| format!("verify links {e:?}"))?;
    }
    sv.finish(&opening, &mut tv).map_err(|e| format!("verify opening {e:?}"))?;
    cost.verify = s.elapsed();
    Ok(cost)
}

/// Prove the lanes in `form` and verify against the receiver's statement: the instruction table,
/// start and end states it is given, which it first checks itself ([`Template::receiver`]).
fn prove(tpl: &Template, form: Form, lanes: &Lanes, words: Vec<u64>, receiver: Option<Statement<'_>>) -> Result<Cost, String> {
    let n = lanes.traces.len();
    assert!(n.is_power_of_two() && n >= 2);
    let lane_vars = n.trailing_zeros() as usize;
    let layout = tpl.layout(lane_vars);
    let st = receiver.unwrap_or_else(|| lanes.statement());
    tpl.receiver(&st).map_err(|e| format!("receiver {e}"))?;
    let prover_link = link(tpl, &layout, lane_vars, &lanes.statement());
    let verifier_link = link(tpl, &layout, lane_vars, &st);
    let link = Some((&prover_link, &verifier_link));
    match form {
        Form::Simd => {
            let co = SimdWordAndCo::new(&layout, SEG, &tpl.system, lane_vars).unwrap();
            run(&layout, words, &co, |p| p.byte_len(), link)
        }
        Form::Ragged => {
            let seg = layout.id(SEG).unwrap();
            assert_eq!(seg, SegId(0));
            let co = RaggedSimdWordAndCo::new(&layout, &[RaggedRegionSpec::new(seg, lane_vars, &tpl.system)]).unwrap();
            run(&layout, words, &co, |p| p.byte_len(), link)
        }
    }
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
    let tpl = Template::load(circuit);
    let n = 16;
    let ok = lanes(&tpl, n);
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
    let w = tpl.step.witness(&given).unwrap();
    tpl.step.program().check(&state, &w).unwrap();
    other[6] = tpl.lane(&state, &ok.public[6], &tpl.step.program().state_of(&w), &w);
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
    let tpl = Template::load(circuit);
    let pr = tpl.path.as_ref().unwrap();
    let n = 16;
    let ok = lanes(&tpl, n);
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

fn peak_rss_kib() -> Option<u64> {
    let status = std::fs::read_to_string("/proc/self/status").ok()?;
    let line = status.lines().find(|l| l.starts_with("VmHWM:"))?;
    line.split_whitespace().nth(1)?.parse().ok()
}

fn sizes(var: &str) -> Vec<usize> {
    std::env::var(var).unwrap_or_else(|_| "16,256,4096".into()).split(',').map(|s| s.trim().parse().unwrap()).collect()
}

fn reps() -> usize {
    std::env::var("CHECKED_LANES_REPS").ok().and_then(|s| s.parse().ok()).unwrap_or(3)
}

/// Cost per lane: `CHECKED_LANES` (comma-separated powers of two, default `16,256,4096`),
/// `CHECKED_LANES_FORM` (`simd`, `ragged`, `elim` / `elim-ragged` for the reduced circuit,
/// `lanes` / `lanes-ragged` for the lane form, `path` / `path-ragged` / `path-elim` /
/// `path-elim-ragged` for the compiled path circuit),
/// `CHECKED_LANES_REPS` (default 3; the best of them). One size per process gives that size's
/// peak RSS.
#[test]
#[ignore = "measurement"]
fn lanes_cost() {
    let sizes = sizes("CHECKED_LANES");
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
    let reps = reps();
    let threads = std::env::var("DSIG_THREADS").unwrap_or_else(|_| "default".into());
    let tpl = Template::load(circuit);
    let rows = tpl.system.num_rows();
    eprintln!(
        "template {circuit:?}: {} words ({} with link words, stride 2^{}), {rows} rows (row vars {}), {} terms",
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
            "LANES circuit={circuit:?} form={form:?} threads={threads} n={n} committed_bits=2^{} prove_ms={:.3} commit_ms={:.3} lanes_ms={:.3} links_ms={:.3} open_ms={:.3} verify_ms={:.3} bytes={} (lanes {} links {} opening {}) solve_ms={:.3} fill_ms={:.3} peak_rss={peak} reps_ms={all:.3?} us_per_lane={:.3}",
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

/// SLBC term code of a shift (Lean `encodeSlabCircuitSlbc`).
fn shift_code(op: ShiftOp) -> [u8; 2] {
    match op {
        ShiftOp::Id => [0, 0],
        ShiftOp::Sll(s) => [1, s],
        ShiftOp::Srl(s) => [2, s],
        ShiftOp::Sar(s) => [3, s],
        ShiftOp::Rotr32(s) => [4, s],
        ShiftOp::Rotr64(s) => [5, s],
        ShiftOp::Sll32(s) => [6, s],
        ShiftOp::Srl32(s) => [7, s],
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
/// `flat` and `block` run twice: hiding, through `prove_slab_circuit` (Everyday80, the
/// transparent forms' Classical128 target), and transparent, the circuit's [`WordSystem`] by one
/// [`WordAndCo`] on a [`SlabProver`] as `simd` runs. The descriptor is the `SLBC` bytes, or for
/// `simd` the template's `WPRG` bytes.
#[test]
#[ignore = "measurement"]
fn family_cost() {
    let reps = reps();
    let tpl = Template::load(Circuit::Trace);
    let stride = 1usize << tpl.word_vars;
    let ms = |d: Duration| d.as_secs_f64() * 1e3;
    for n in sizes("CHECKED_FAMILY") {
        let l = lanes(&tpl, n);
        let lane_vars = n.trailing_zeros() as usize;
        let mut witness = vec![0u64; n * stride];
        for (u, w) in l.traces.iter().enumerate() {
            witness[u * stride..u * stride + w.len()].copy_from_slice(w);
        }
        for (name, slbc) in [("flat", slbc_flat(&tpl.system, n, stride)), ("block", slbc_block(&tpl.system, n, stride))] {
            let c = LoadedSlabCircuit::from_slbc_bytes(&slbc).unwrap();
            c.check_witness(&[], &witness).unwrap();
            let mut rng = XofRng::from_seed([0x5d; 32]);
            let (prove_t, proof) = best(reps, || {
                let s = Instant::now();
                let p = prove_slab_circuit(&c, &[], &witness, STATEMENT, BinZkProfile::Everyday80, &mut rng).unwrap();
                (s.elapsed(), p)
            });
            let (verify_t, ()) = best(reps, || {
                let s = Instant::now();
                verify_slab_circuit(&c, &[], STATEMENT, BinZkProfile::Everyday80, &proof).unwrap();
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
                let cost = run(&layout, words.clone(), &co, |p| p.byte_len(), None).unwrap();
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
            let cost = run(&layout, words.clone(), &co, |p| p.byte_len(), None).unwrap();
            (cost.prove(), cost)
        });
        eprintln!(
            "FAMILY form=simd mode=transparent n={n} descriptor_bytes={} prove_ms={:.3} commit_ms={:.3} rows_ms={:.3} open_ms={:.3} verify_ms={:.3} bytes={} (rows {} opening {})",
            tpl.system.to_bytes().len(),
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
