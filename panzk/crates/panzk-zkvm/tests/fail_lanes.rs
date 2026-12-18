//! The four failing transactions of mainnet slot 482,658,242 that take one path (indices 104, 244,
//! 528 and 56: the first program stops after 357 instructions and returns 1), proved as lanes of
//! one template, with the lane form's two multiplication rows proved by a strided multiplier
//! over the lane segment.
//!
//! `lake exe solana-lift-mixed lift solana-lift/vectors/slot482658242/tx{104,244,528,56}-run0.bin
//! --out solana-lift/artifacts/slot482658242` (job `solift/fail-run0`) runs the symbolic executor
//! over each run's 97 input regions from the runtime's entry machine, checks that the four runs
//! take one path of one shape and that each record is the run the path describes (steps, register
//! 0, units left), lowers the path's 60 conditions and its register 0 (Lean
//! `SolanaLift.Path.exitSpec`, which keeps the 47 conditions no other implies, `pruneConds`;
//! `pathCircuit?`: 136 words, 118 AND rows, 2 multiplication rows: the product by the constant 9
//! is a shift and one addition, `SolanaLift.Path.mulOpW`) and writes the lane form (`laneForm`:
//! 123 words, 110 AND rows, the 2 multiplication rows on bare lane words; stride 128)
//! as `tx104_run0.slbc`, `.keep`, `.forms`, with `withOne` of the circuit and its definitions
//! (`_plain.slbc`, `.slrn`: the multiplication rows' words by `Def.mul`, the division's quotient
//! and remainder by `Def.div`) and the four runs' atom values (`.lanes`).
//!
//! A lane's words: [`LoadedSlabCircuit::run`] of the definitions on the atoms (Lean
//! `lane_run_sat`, now for every path the lowering accepts: that run satisfies the circuit
//! whenever the path's conditions hold), then the words `.keep` names. In Lean, `run_lane` makes a
//! satisfied lane a run of trjitt's machine from the runtime's multi-region entry that halts with
//! register 0 = 1; a run that returns an error code keeps nothing else (`Svm.bpfExecute` returns
//! the transaction context unchanged and `.fail (programError 1)`).
//!
//! Lane `u` is run `u % 4` of the four transactions.
//!
//! Measured 2026-12-17 23:26-23:32, before the product by 9 became a shift and an addition (it was
//! then the third multiplication row) on persvati, one thread, bench mode on CPU 1 at 4.0 GHz (load of
//! the other cores 1.6-8.9), sources of be693efe9 with this test's working tree, best of three
//! (`LANES_TARGET`, `LANES_HIDING`). Lane form 125 words (stride 128), 110 rows, 3 multiplication
//! rows; with the multiplier's mask segment the table is 2^30 bits at 65,536 lanes.
//! Transparent, `Classical128`: 4,096 / 16,384 / 65,536 lanes 708 / 2,386 / 9,586 ms; slope 144.5 us
//! per lane, 0.40 us per instruction (357); at 65,536 lanes commitment 1,529, AND rows 2,353,
//! multiplier 3,852 (19.6 us per 64x64 row), links 345, opening 1,508 ms; 444,024 B; verification
//! 72 ms; 7.06 GB peak. The SPL Token CPI lane (tx167 run 2) in the same session: slope 23.1 us.
//! Transparent, `Everyday80` (the default since 18:45): 696 / 7,445 / 12,149 ms (its opening is 5.4
//! s at 16,384 lanes and 4.1 s at 65,536); 353,768 B. Hiding: 4,096 / 16,384 / 65,536 lanes 751 /
//! 4,101 / 32,670 ms (opening 24.2 s at 65,536); 355,976 B.
//!
//! ```sh
//! cargo test --locked -p panzk-zkvm --test fail_lanes -- --nocapture
//! FAIL_LANES=4096,65536 \
//!   cargo test --locked -p panzk-zkvm --test fail_lanes -- --ignored --nocapture fail_lanes_cost
//! ```
mod lane_kit;

use dsig_slab::LoadedSlabCircuit;
use lane_kit::{Form, Lanes, Template, port_forms, prove, reps, sizes, table, u32s};

const SLBC: &[u8] = include_bytes!("../../../../solana-lift/artifacts/slot482658242/tx104_run0.slbc");
const KEEP: &[u8] = include_bytes!("../../../../solana-lift/artifacts/slot482658242/tx104_run0.keep");
const FORMS: &[u8] = include_bytes!("../../../../solana-lift/artifacts/slot482658242/tx104_run0.forms");
const PLAIN: &[u8] = include_bytes!("../../../../solana-lift/artifacts/slot482658242/tx104_run0_plain.slbc");
const SLRN: &[u8] = include_bytes!("../../../../solana-lift/artifacts/slot482658242/tx104_run0.slrn");
const LANES: &[u8] = include_bytes!("../../../../solana-lift/artifacts/slot482658242/tx104_run0.lanes");

/// The template, and the circuit, definitions and atom values each run's lane is solved from.
struct FailLanes {
    tpl: Template,
    plain: LoadedSlabCircuit,
    keep: Vec<usize>,
    runs: Vec<Vec<u64>>,
}

impl FailLanes {
    fn load() -> Self {
        let c = LoadedSlabCircuit::from_slbc_bytes(SLBC).unwrap();
        let mul = c.word_and_mul_rows().expect("the lane form has AND rows and bare-word multiplication rows only");
        assert_eq!(mul.len(), 2);
        assert_eq!(c.pub_io_len(), 0);
        let forms = port_forms(FORMS);
        let p = forms.len() - 1;
        let tpl = Template::rows(c.word_system().unrolled(), forms, 0, p).with_mul(mul);
        let plain = LoadedSlabCircuit::from_slbc_bytes(PLAIN).unwrap();
        let d: Vec<u64> = LANES.chunks_exact(8).map(|b| u64::from_le_bytes(b.try_into().unwrap())).collect();
        let (a, n) = (d[0] as usize, d[1] as usize);
        assert_eq!(n, 4, "four transactions");
        let runs = (0..n).map(|i| d[2 + i * a..2 + (i + 1) * a].to_vec()).collect();
        Self { tpl, plain, keep: u32s(KEEP), runs }
    }

    /// Run `i`'s lane: its published words and its lane words.
    fn lane(&self, i: usize) -> (Vec<u64>, Vec<u64>) {
        let atoms = &self.runs[i];
        let w = self.plain.run(SLRN, atoms).unwrap();
        let io: Vec<u64> = self.plain.pub_io_words().iter().map(|&k| w[k]).collect();
        self.plain.check_witness(&io, &w).unwrap();
        assert_eq!(&io[..atoms.len()], &atoms[..], "the run starts from the atoms");
        assert_eq!(io.last(), Some(&1), "the held word");
        let lane: Vec<u64> = self.keep.iter().map(|&k| w[k]).collect();
        self.tpl.check_ports(&io, &lane).unwrap_or_else(|k| panic!("port position {k}"));
        for &[a, b, lo, hi] in &self.tpl.mul {
            let p = u128::from(lane[a]) * u128::from(lane[b]);
            assert_eq!((lane[lo], lane[hi]), (p as u64, (p >> 64) as u64), "a multiplication row");
        }
        (io[..io.len() - 1].to_vec(), lane)
    }

    /// `n` lanes, lane `u` the run of transaction `u % 4`.
    fn lanes(&self, n: usize) -> Lanes {
        let four: Vec<_> = (0..self.runs.len()).map(|i| self.lane(i)).collect();
        let (public, traces) = (0..n).map(|u| four[u % four.len()].clone()).unzip();
        Lanes { start: vec![], public, traces, after: vec![vec![]; n] }
    }
}

/// Sixteen lanes (each of the four transactions four times) prove and verify. A changed word that
/// only a multiplication row reads is refused by the multiplier (its prover checks the rows); a
/// changed word an AND row reads, by the word system.
#[test]
fn sixteen_fail_lanes() {
    let fl = FailLanes::load();
    eprintln!("slot 482658242 tx 104/244/528/56: {}", fl.tpl.describe());
    let ok = fl.lanes(16);
    let layout = fl.tpl.layout(4);
    let cost = prove(&fl.tpl, Form::Simd, &ok, table(&fl.tpl, &layout, &ok), None).unwrap();
    eprintln!("16 lanes: {cost:?}");

    let system = &fl.tpl.system;
    let and_read = |w: usize| (0..system.num_rows()).any(|r| (0..3).flat_map(|s| system.row_terms(r, s)).any(|t| t.word_index() == w));
    let only_mul = fl.tpl.mul.iter().flatten().copied().find(|&w| !and_read(w)).expect("a word only a multiplication row reads");
    let mut traces = ok.traces.clone();
    traces[5][only_mul] ^= 1 << 40;
    let changed = Lanes { traces, ..ok.clone() };
    let e = prove(&fl.tpl, Form::Simd, &changed, table(&fl.tpl, &layout, &changed), None).unwrap_err();
    // The multiplier's prover checks its rows before proving; either it or the verifier refuses.
    assert!(e.starts_with("mul ") || e.starts_with("verify mul"), "word {only_mul} of lane 5: {e}");

    lane_kit::changed_word_fails(&fl.tpl, &ok, |l| table(&fl.tpl, &layout, l), Form::Simd);
}

/// Cost per lane: `FAIL_LANES` (comma-separated powers of two, default `16,256,4096`),
/// `CHECKED_LANES_REPS` (default 3; the best of them), `LANES_HIDING=1` for the hiding prover.
#[test]
#[ignore = "measurement"]
fn fail_lanes_cost() {
    let fl = FailLanes::load();
    lane_kit::lanes_cost(&fl.tpl, "slot482658242-tx104", Form::Simd, &sizes("FAIL_LANES"), reps(), |n| fl.lanes(n), |_| None);
}
