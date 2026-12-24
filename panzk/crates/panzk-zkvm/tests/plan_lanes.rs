// SPDX-License-Identifier: AGPL-3.0-or-later
//! Run 0 of transaction 14 of mainnet slot 482,658,242 (508 sBPF instructions), a plan of four
//! lifted segment instances (Lean `SolanaLift.Path.Runs.Tx14Run0`), proved: every instance a lane
//! of its own circuit, the words one instance hands to a later one compared.
//!
//! `solana-lift-segments plan-lanes solana-lift/vectors/slot482658242/tx14-run0.bin --out
//! solana-lift/artifacts/slot482658242` (job `solift/plan-tx14`) computes the plan's chain, gives
//! each instance the circuit of its conditions and of the values later instances and the run's
//! result take from it (`SolanaLift.Path.planSpecs`), writes each circuit's lane files, the link file
//! (`planLinks`: for every atom of every instance and every result value, the word it must equal) and
//! the input it was recorded on.
//!
//! What the receiver concludes is Lean `bpfExecute_of_planLanes`: every instance's circuit satisfied
//! on its public words (`Proved.of_lane`), and those words agreeing as the link file lists
//! ([`LinkFile::check`], Lean `LinksHold`), give `Svm.bpfExecute` of the instruction, with the
//! register 0 and region bytes the result words say.
//!
//! Two shapes. *Each*: one proof per template, `n` activations of the plan as `n` lanes of each;
//! the hand-off words are public and the receiver compares them. *Joint*: the four templates in one
//! proof ([`lane_kit::Joint`]), the hand-offs strided copies between the templates' segments, so the
//! receiver sees only the atoms it reads in the input, and the result.
//!
//! The activations here are copies of the one recorded run.
//!
//! Lane forms of 8, 9, 15 and 58 words and 10, 12, 8 and 63 AND rows, one multiplication row in the
//! last: 90 committed words for the 508 instructions (0.177 each), 104 with strides (0.205). Three
//! hand-off words.
//!
//! Measured 2026-12-21 20:17-20:20 on persvati, `measure` profile, one thread, bench mode on CPU 1 at
//! 4.0 GHz (other cores at load 25-34), best of three, `Everyday80`:
//!
//! | shape, mode, activations | prove | per activation | per instruction | proof | verify |
//! |---|---|---|---|---|---|
//! | joint, transparent, 4,096 | 169 ms | 41.3 us | 0.081 us | 285,560 B | 11.3 ms |
//! | joint, transparent, 65,536 | 2,481 ms | 37.9 us | 0.075 us | 668,696 B | 56.7 ms |
//! | each, transparent, 4,096 | 192 ms | 46.9 us | 0.092 us | 580,704 B | 14.9 ms |
//! | each, transparent, 65,536 | 2,428 ms | 37.1 us | 0.073 us | 1,659,608 B | 72.6 ms |
//! | joint, hiding, 4,096 | 253 ms | 61.8 us | 0.122 us | 459,704 B | 21.8 ms |
//! | joint, hiding, 65,536 | 3,258 ms | 49.7 us | 0.098 us | 742,856 B | 68.7 ms |
//! | each, hiding, 4,096 | 417 ms | 101.8 us | 0.200 us | 673,680 B | 25.4 ms |
//!
//! Of the joint transparent proof at 65,536: commitment 239 ms, AND rows 793, the one
//! multiplication row 764 (11.7 us an activation), links 172, the hand-offs' wiring 188, opening
//! 324; 1.3 GB peak. One ragged word system over the four templates instead of one each takes 1,301
//! ms for the rows and saves 3 KB (`PLAN_LANES_FORM=ragged`). The proving times do not include the
//! witness: 20 us per activation, every instance's definitions run and its circuit checked.
//!
//! ```sh
//! cargo test --locked -p panzk-zkvm --test plan_lanes -- --nocapture
//! PLAN_LANES=4096,65536 PLAN_LANES_SHAPE=joint \
//!   cargo test --locked -p panzk-zkvm --test plan_lanes -- --ignored --nocapture plan_lanes_cost
//! ```
mod lane_kit;

use std::time::Instant;

use lane_kit::{Form, Joint, Known, Lanes, Mode, PathLane, print_cost, prove, prove_in, reps, sizes, table};

/// The run's instructions.
const INSNS: usize = 508;

fn artifact(ext: &str) -> Vec<u8> {
    let path = format!("{}/../../../solana-lift/artifacts/slot482658242/tx14_run0{ext}", env!("CARGO_MANIFEST_DIR"));
    std::fs::read(&path).unwrap_or_else(|e| panic!("{path}: {e} (scripts/emit-all solift/plan-tx14)"))
}

fn u64s(bytes: &[u8]) -> Vec<u64> {
    bytes.chunks_exact(8).map(|b| u64::from_le_bytes(b.try_into().unwrap())).collect()
}

/// What a public word must equal (Lean `SolanaLift.Path.Link`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Link {
    Const(u64),
    /// Little-endian bytes of the input space.
    Read { offset: usize, bytes: usize },
    Sysvar(usize),
    /// Public word `pos` of instance `inst`.
    Out { inst: usize, pos: usize },
    /// The instance's own call-record word.
    Own(u64),
}

/// The input space and the sysvar words (`.input`).
struct Input {
    space: Vec<u8>,
    sysvars: Vec<u64>,
}

/// The link file (Lean `linkFile`): per instance each atom's link, then per result value its place
/// (input region or, for register 0, `u64::MAX`; offset; bytes) and its link.
struct LinkFile {
    atoms: Vec<Vec<Link>>,
    result: Vec<([u64; 3], Link)>,
}

impl LinkFile {
    fn parse(bytes: &[u8]) -> Self {
        let words = u64s(bytes);
        let mut at = words.iter().copied();
        let mut next = || at.next().expect("a link file's words");
        let (n, _, m) = (next(), next(), next());
        let link = |[kind, x, y]: [u64; 3]| match kind {
            0 => Link::Const(x),
            1 => Link::Read { offset: x as usize, bytes: y as usize },
            2 => Link::Sysvar(x as usize),
            3 => Link::Out { inst: x as usize, pos: y as usize },
            4 => Link::Own(x),
            k => panic!("link kind {k}"),
        };
        let atoms = (0..n)
            .map(|_| {
                let a = next();
                (0..a).map(|_| link([next(), next(), next()])).collect()
            })
            .collect();
        let result = (0..m).map(|_| ([next(), next(), next()], link([next(), next(), next()]))).collect();
        assert!(at.next().is_none());
        Self { atoms, result }
    }

    /// The word a link of instance `k` names (Lean `Link.val`), `pubs` the instances' public words.
    fn value(&self, link: Link, k: usize, input: &Input, pubs: &[&[u64]]) -> u64 {
        match link {
            Link::Out { inst, pos } => pubs[inst][pos],
            Link::Own(_) => pubs[k][self.atoms[k].iter().position(|&l| l == link).unwrap()],
            l => known(l, input).unwrap(),
        }
    }

    /// Lean `LinksHold`: every atom word is the word its link names. `Err` names the first instance
    /// and position that differ, and its link.
    fn check(&self, input: &Input, pubs: &[&[u64]]) -> Result<(), (usize, usize, Link)> {
        for (k, atoms) in self.atoms.iter().enumerate() {
            for (p, &l) in atoms.iter().enumerate() {
                if pubs[k][p] != self.value(l, k, input, pubs) {
                    return Err((k, p, l));
                }
            }
        }
        Ok(())
    }

    /// The run's result (Lean `finalExprs`): register 0, then the stored values.
    fn result_words(&self, input: &Input, pubs: &[&[u64]]) -> Vec<u64> {
        let last = pubs.len() - 1;
        self.result.iter().map(|&(_, l)| self.value(l, last, input, pubs)).collect()
    }

    /// The hand-offs: `[(earlier instance, position), (instance, atom)]`.
    fn hand_offs(&self) -> Vec<[(usize, usize); 2]> {
        let mut out = vec![];
        for (k, atoms) in self.atoms.iter().enumerate() {
            for (p, l) in atoms.iter().enumerate() {
                if let Link::Out { inst, pos } = *l {
                    assert!(inst < k, "a word of an earlier instance");
                    out.push([(inst, pos), (k, p)]);
                }
            }
        }
        out
    }

    /// The public words a receiver of the joint proof knows: the atoms it reads in the input and
    /// the result words `result`, per instance of `widths[k]` published words, for `n` activations.
    fn known(&self, input: &Input, result: &[u64], widths: &[usize], n: usize) -> Result<Known, usize> {
        let mut one: Vec<Vec<Option<u64>>> = widths.iter().map(|&w| vec![None; w]).collect();
        for (k, atoms) in self.atoms.iter().enumerate() {
            for (p, &l) in atoms.iter().enumerate() {
                one[k][p] = known(l, input);
            }
        }
        for (i, (&(_, l), &v)) in self.result.iter().zip(result).enumerate() {
            match l {
                Link::Out { inst, pos } => one[inst][pos] = Some(v),
                l => {
                    if known(l, input) != Some(v) {
                        return Err(i);
                    }
                }
            }
        }
        Ok(one.into_iter().map(|x| vec![x; n]).collect())
    }
}

/// The value of a link the receiver reads itself.
fn known(l: Link, input: &Input) -> Option<u64> {
    match l {
        Link::Const(v) => Some(v),
        Link::Read { offset, bytes } => {
            Some((0..bytes).fold(0, |x, i| x | u64::from(input.space.get(offset + i).copied().unwrap_or(0)) << (8 * i)))
        }
        Link::Sysvar(i) => Some(input.sysvars[i]),
        Link::Out { .. } | Link::Own(_) => None,
    }
}

struct Plan {
    insts: Vec<PathLane>,
    links: LinkFile,
    input: Input,
}

impl Plan {
    fn load() -> Self {
        let links = LinkFile::parse(&artifact(".links"));
        let insts = (0..links.atoms.len())
            .map(|k| {
                let f = |ext: &str| artifact(&format!("_inst{k}{ext}"));
                PathLane::load(&f(".slbc"), &f(".keep"), &f(".forms"), &f("_plain.slbc"), &f(".slrn"), &f(".lanes"))
            })
            .collect::<Vec<_>>();
        for (k, i) in insts.iter().enumerate() {
            assert_eq!(i.runs.len(), 1);
            assert_eq!(i.runs[0].len(), links.atoms[k].len(), "a link per atom");
        }
        let raw = artifact(".input");
        let size = u64::from_le_bytes(raw[..8].try_into().unwrap()) as usize;
        let input = Input { space: raw[8..8 + size].to_vec(), sysvars: u64s(&raw[8 + size..]) };
        Self { insts, links, input }
    }

    /// `n` activations: per instance its `n` lanes.
    fn lanes(&self, n: usize) -> Vec<Lanes> {
        self.insts.iter().map(|i| i.lanes(n)).collect()
    }

    fn joint(&self, lane_vars: usize) -> Joint<'_> {
        Joint::new(self.insts.iter().map(|i| &i.tpl).collect(), lane_vars, self.links.hand_offs())
    }

    fn widths(&self) -> Vec<usize> {
        self.insts.iter().map(|i| i.tpl.p).collect()
    }

    /// The result of the recorded run.
    fn result(&self) -> Vec<u64> {
        let l = self.lanes(1);
        self.links.result_words(&self.input, &activation(&l, 0))
    }

    /// Each hand-off whose consumer's circuit is satisfied by another value too: the hand-off and
    /// the consumer's lane solved again on that value (one bit changed).
    fn moved_hand_offs(&self) -> Vec<([(usize, usize); 2], Vec<u64>, Vec<u64>)> {
        let mut out = vec![];
        for h in self.links.hand_offs() {
            let (k, p) = h[1];
            let moved = (0..64).find_map(|b| {
                let mut atoms = self.insts[k].runs[0].clone();
                atoms[p] ^= 1 << b;
                self.insts[k].solve(&atoms).ok()
            });
            match moved {
                Some((public, lane)) => out.push((h, public, lane)),
                None => eprintln!("hand-off {h:?}: the instance's own conditions fix the word"),
            }
        }
        out
    }
}

/// The public words of activation `u`, per instance.
fn activation(lanes: &[Lanes], u: usize) -> Vec<&[u64]> {
    lanes.iter().map(|l| &l.public[u][..]).collect()
}

fn with_lane(lanes: &[Lanes], k: usize, u: usize, public: &[u64], lane: &[u64]) -> Vec<Lanes> {
    let mut out = lanes.to_vec();
    out[k].public[u] = public.to_vec();
    out[k].traces[u] = lane.to_vec();
    out
}

/// Every instance's sixteen lanes prove and verify in a proof of their own, and the published
/// words of every activation agree as the link file lists; the result is the recorded one. An
/// instance solved again on another hand-off word still proves, and the comparison refuses it. A
/// changed lane word does not verify.
#[test]
fn plan_proved_instance_by_instance() {
    let plan = Plan::load();
    let hand_offs = plan.links.hand_offs();
    eprintln!("hand-offs {hand_offs:?}; {} result words", plan.links.result.len());
    assert!(!hand_offs.is_empty());
    let ok = plan.lanes(16);
    let prove_one = |k: usize, l: &Lanes| {
        let tpl = &plan.insts[k].tpl;
        prove(tpl, Form::Simd, l, table(tpl, &tpl.layout(4), l), None)
    };
    for (k, l) in ok.iter().enumerate() {
        let tpl = &plan.insts[k].tpl;
        eprintln!("instance {k}: {}", tpl.describe());
        eprintln!("instance {k}, 16 lanes: {:?}", prove_one(k, l).unwrap());
        lane_kit::changed_word_fails(tpl, l, |l| table(tpl, &tpl.layout(4), l), Form::Simd);
    }
    for u in 0..16 {
        assert_eq!(plan.links.check(&plan.input, &activation(&ok, u)), Ok(()));
    }
    let result = plan.result();
    assert_eq!(plan.links.result[0].0[0], u64::MAX, "register 0 is the first result");
    assert_eq!(result[0], 0, "the recorded run returned 0");

    let moved = plan.moved_hand_offs();
    assert!(!moved.is_empty(), "no hand-off word can change");
    for (h, public, lane) in moved {
        let (k, p) = h[1];
        let changed = with_lane(&ok, k, 5, &public, &lane);
        prove_one(k, &changed[k]).expect("the changed instance is a satisfied lane of its own circuit");
        let (k1, p1, link) = plan.links.check(&plan.input, &activation(&changed, 5)).unwrap_err();
        assert_eq!((k1, p1, link), (k, p, Link::Out { inst: h[0].0, pos: h[0].1 }));
        eprintln!("hand-off {h:?} changed: the instance proves, the comparison refuses");
    }
}

/// Sixteen activations in one proof, the hand-offs proved inside it, transparent and hiding. The
/// receiver gives the input's atoms and the result. An activation whose instance was solved again
/// on another hand-off word is refused by the wiring; another result, by the links.
#[test]
fn plan_proved_in_one_proof() {
    let plan = Plan::load();
    let joint = plan.joint(4);
    let ok = plan.lanes(16);
    let (result, widths) = (plan.result(), plan.widths());
    let public = plan.links.known(&plan.input, &result, &widths, 16).unwrap();
    for form in [Form::Simd, Form::Ragged] {
        for mode in [Mode::Transparent, Mode::Hiding] {
            let cost = joint.prove(form, mode, joint.table(&ok), &public, &public).unwrap();
            eprintln!("one proof, 16 activations, {form:?}, {mode:?}, 2^{} bits: {cost:?}", joint.layout.bit_vars());
        }
    }
    for ([a, (k, p)], x, lane) in plan.moved_hand_offs() {
        // The result as the changed instances give it, so that only the hand-off is wrong.
        let changed = with_lane(&ok, k, 5, &x, &lane);
        let mut claimed = public.clone();
        for (c, l) in claimed.iter_mut().zip(&changed) {
            for (at, v) in c[5].iter_mut().zip(&l.public[5]) {
                *at = at.map(|_| *v);
            }
        }
        let e = joint.prove(Form::Simd, Mode::Transparent, joint.table(&changed), &claimed, &claimed).unwrap_err();
        assert!(e.contains("wiring"), "hand-off {a:?} -> ({k}, {p}): {e}");
        let e = joint.prove(Form::Simd, Mode::Hiding, joint.table(&changed), &claimed, &claimed).unwrap_err();
        assert!(e.contains("wiring"), "hand-off {a:?} -> ({k}, {p}), hiding: {e}");
    }
    // Another result: a value the receiver reads itself is refused before the proof, a published one
    // by the links.
    let mut links = 0;
    for i in 0..result.len() {
        let mut other = result.clone();
        other[i] ^= 1;
        if let Ok(claimed) = plan.links.known(&plan.input, &other, &widths, 16) {
            let e = joint.prove(Form::Simd, Mode::Transparent, joint.table(&ok), &public, &claimed).unwrap_err();
            assert!(e.starts_with("verify links") || e.starts_with("receiver"), "result word {i}: {e}");
            links += 1;
        }
    }
    eprintln!("{links} of {} result words are published", result.len());
    assert!(links > 0, "no result word is published, so no proof was asked of another result");
    // A changed lane word: of each template, the first word whose change breaks one of its rows.
    for (k, i) in plan.insts.iter().enumerate() {
        let lane = &ok[k].traces[5];
        let w = (0..lane.len())
            .find(|&w| {
                let mut l = lane.clone();
                l[w] ^= 1;
                l.resize(i.tpl.system.word_count, 0);
                !i.tpl.system.eval_check(&l)
            })
            .expect("a word some row reads");
        let mut l = lane.clone();
        l[w] ^= 1;
        let changed = with_lane(&ok, k, 5, &ok[k].public[5], &l);
        let e = joint.prove(Form::Simd, Mode::Transparent, joint.table(&changed), &public, &public).unwrap_err();
        assert!(e.starts_with("verify lanes") || e.starts_with("mul"), "word {w} of instance {k}: {e}");
    }
}

/// Cost per activation of the plan (one lane of each template) and per instruction: `PLAN_LANES`
/// (comma-separated powers of two, default `16,256,4096`), `PLAN_LANES_SHAPE` (`joint`, the
/// default, or `each`: a proof per template, their sum on the `PLAN` line), `PLAN_LANES_FORM=ragged`
/// for one ragged word system over the templates of the joint proof, `CHECKED_LANES_REPS`
/// (default 3; the best of them), `LANES_HIDING=1` for the hiding prover.
#[test]
#[ignore = "measurement"]
fn plan_lanes_cost() {
    let plan = Plan::load();
    let each = std::env::var("PLAN_LANES_SHAPE").as_deref() == Ok("each");
    let form = if std::env::var("PLAN_LANES_FORM").as_deref() == Ok("ragged") { Form::Ragged } else { Form::Simd };
    let mode = Mode::from_env();
    let s = Instant::now();
    for _ in 0..1000 {
        for i in &plan.insts {
            std::hint::black_box(i.solve(&i.runs[0]).unwrap());
        }
    }
    eprintln!("witness: {:.3} us per activation (each instance's definitions run on its atoms and the lane checked)", s.elapsed().as_secs_f64() * 1e3);
    let (mut words, mut stride) = (0, 0);
    for (k, i) in plan.insts.iter().enumerate() {
        eprintln!("instance {k}: {}", i.tpl.describe());
        words += i.tpl.words;
        stride += 1usize << i.tpl.word_vars;
    }
    eprintln!(
        "plan: {words} committed words for {INSNS} instructions ({:.3} per instruction), {stride} with strides ({:.3})",
        words as f64 / INSNS as f64,
        stride as f64 / INSNS as f64
    );
    for n in sizes("PLAN_LANES") {
        let s = Instant::now();
        let lanes = plan.lanes(n);
        let solve = s.elapsed();
        let costs = if each {
            let one = |k: usize| {
                let (tpl, l) = (&plan.insts[k].tpl, &lanes[k]);
                let layout = tpl.layout(n.trailing_zeros() as usize);
                let s = Instant::now();
                let words = table(tpl, &layout, l);
                let fill = s.elapsed();
                print_cost(&format!("tx14-run0-inst{k}"), "Simd", n, layout.bit_vars(), solve, fill, reps(), || {
                    prove_in(tpl, Form::Simd, mode, l, words.clone(), None, None).unwrap()
                })
            };
            (0..plan.insts.len()).map(one).collect()
        } else {
            let joint = plan.joint(n.trailing_zeros() as usize);
            let public = plan.links.known(&plan.input, &plan.result(), &plan.widths(), n).unwrap();
            let s = Instant::now();
            let words = joint.table(&lanes);
            let fill = s.elapsed();
            vec![print_cost("tx14-run0", &format!("joint-{form:?}"), n, joint.layout.bit_vars(), solve, fill, reps(), || {
                joint.prove(form, mode, words.clone(), &public, &public).unwrap()
            })]
        };
        let prove_us: f64 = costs.iter().map(|c| c.prove().as_secs_f64() * 1e6).sum();
        let verify_ms: f64 = costs.iter().map(|c| c.verify.as_secs_f64() * 1e3).sum();
        let bytes: usize = costs.iter().map(|c| c.bytes()).sum();
        eprintln!(
            "PLAN shape={} mode={mode:?} n={n} prove_ms={:.3} us_per_activation={:.3} us_per_instruction={:.4} bytes={bytes} verify_ms={verify_ms:.3}",
            if each { "each" } else { "joint" },
            prove_us / 1e3,
            prove_us / n as f64,
            prove_us / (n * INSNS) as f64
        );
    }
}
