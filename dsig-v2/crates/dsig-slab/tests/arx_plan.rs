//! A whole RISC-V guest proved as one slab proof: every segment program of the plan's expansion
//! runs on its own [`ArxCo`] over all of that segment's instances, under one commitment; the
//! instances' links (an input word is a constant or an output word of an earlier instance) are the
//! slab's [`Wiring`], and so are its pins (each condition output is `1`, each output byte the public
//! output's); one opening. A program with products (`mul`, `mulhi`) has one [`IntMulCo`] per part
//! over that part's segment, which proves its multiplier rows in place.
//!
//! The two sides read different directories. The prover reads what `rv-arx whole` wrote
//! (rvlift/lean/RvArxMain.lean): its expansion `insts.txt` and `seg<i>.arxp`. The receiver reads
//! only what `rv-recv` (rvlift/lean/RvRecvMain.lean) computed from the ELF and the plan's hints
//! `plan.txt`: the same files, derived there by `RvLift.Arx.PlanFile.expandBy`, the segment tier's
//! `Tier.expand` (hypothesis `hx` of `RvLift.Arx.whole_received`), after `AState.exits` (`hex`). The
//! receiver's timed check builds its coprocessors, layout and wiring from those files and checks the
//! proof; `rv-recv`'s own time (ELF read, expansion, write) is printed by `rv-recv`. What is not yet a
//! theorem: that the wiring built here is `wiring (rvKey ...)` of `whole_received`'s `hw`.
//!
//! ```text
//! ARX_PLAN=<rv-arx whole output directory>  ARX_RECV=<rv-recv output directory>
//! ARX_FLOOR_TARGET=everyday80|classical128|common128  ARX_FLOOR_DEST=chain|offchain  ARX_FLOOR_RATE=1..4  ARX_FLOOR_TRIALS=2
//! ARX_FLOOR_OPEN=direct|batch  ARX_PLAN_PARTS=6 (instances rounded to a 2^(1-parts) of their power of two)
//! ```
//!
//! `fib_guest_proves_whole_in_one_proof` runs on the expansions `scripts/emit-all rvlift/fib-plan`
//! (prover) and `rvlift/fib-recv` (receiver) write to tests/data/rvlift/fib and fib-recv (the
//! Fibonacci guest, unrolled 37 times, at Everyday80 off chain).
//!
//! ```text
//! DSIG_THREADS=1 cargo test -p dsig-slab --test arx_plan -- --ignored --nocapture
//! ```

use std::time::Instant;

use dsig_binfield::pcs::BinPcsParams;
use dsig_binfield::pcs_plan::Destination;
use dsig_binfield::{BinTarget, BinTranscript};
use dsig_field::rng::XofRng;
use dsig_slab::arx::{ArxCo, ArxProgram};
use dsig_slab::{IntMulCo, Layout, MulShape, SlabProver, SlabVerifier, Wiring};

/// Where an input word comes from.
#[derive(Clone, Copy, Debug)]
enum Link {
    Const(u64),
    /// Output `q` of instance `k`.
    Out(usize, usize),
}

struct Inst {
    seg: usize,
    links: Vec<Link>,
    pins: Vec<(usize, u64)>,
}

/// An expansion (`insts.txt` and its programs), as `RvLift.Arx.PlanFile.expansionFiles` writes it.
struct Plan {
    /// Per segment its program (`None` for a segment with nothing to prove).
    progs: Vec<Option<ArxProgram>>,
    /// The guest's instructions: every segment's instructions per instance times its instances,
    /// and the exit call.
    instructions: usize,
    insts: Vec<Inst>,
}

fn hex(s: &str) -> u64 {
    u64::from_str_radix(s, 16).unwrap_or_else(|_| panic!("hex {s}"))
}

/// A list field: comma-separated, `-` when empty.
fn items(s: &str) -> impl Iterator<Item = &str> {
    s.split(',').filter(move |_| s != "-")
}

fn parse(dir: &str) -> Plan {
    let text = std::fs::read_to_string(format!("{dir}/insts.txt")).unwrap_or_else(|_| panic!("{dir}/insts.txt"));
    let mut progs = Vec::new();
    let mut insts = Vec::new();
    let mut instructions = 1; // the exit call
    for line in text.lines() {
        let t: Vec<&str> = line.split(' ').collect();
        match t[..] {
            ["seg", i, "n", n, "reps", reps, "prog", prog] => {
                assert_eq!(i.parse::<usize>().expect("segment"), progs.len(), "segments in order");
                instructions += n.parse::<usize>().expect("n") * reps.parse::<usize>().expect("reps");
                progs.push((prog != "none").then(|| {
                    let bytes = std::fs::read(format!("{dir}/{prog}")).expect("a segment program");
                    ArxProgram::from_bytes(&bytes).expect("an emitted program")
                }));
            }
            ["inst", k, "seg", seg, "links", links, "pins", pins] => {
                assert_eq!(k.parse::<usize>().expect("instance"), insts.len(), "instances in order");
                let links = items(links)
                    .map(|l| match l.split(':').collect::<Vec<_>>()[..] {
                        ["c", v] => Link::Const(hex(v)),
                        ["o", k, q] => Link::Out(k.parse().expect("k"), q.parse().expect("q")),
                        _ => panic!("link {l}"),
                    })
                    .collect();
                let pins = items(pins)
                    .map(|p| {
                        let (q, v) = p.split_once('=').expect("q=v");
                        (q.parse().expect("q"), hex(v))
                    })
                    .collect();
                insts.push(Inst { seg: seg.parse().expect("seg"), links, pins });
            }
            ["acc", ..] => panic!("{dir}: the expansion makes port accesses, and this test has no rvmem coprocessor"),
            _ => panic!("{dir}/insts.txt: line {line}"),
        }
    }
    Plan { progs, instructions, insts }
}

/// Strided runs of `(src, dst)` word copies, in order: a run continues while both positions move
/// by the same strides.
fn copy_runs(pairs: &[(usize, usize)], w: &mut Wiring) -> usize {
    let mut runs = 0;
    let mut i = 0;
    while i < pairs.len() {
        let (s0, d0) = pairs[i];
        let mut count = 1;
        if i + 1 < pairs.len() {
            let (ss, ds) = (pairs[i + 1].0.wrapping_sub(s0), pairs[i + 1].1.wrapping_sub(d0));
            while i + count < pairs.len()
                && pairs[i + count].0 == s0.wrapping_add(count.wrapping_mul(ss))
                && pairs[i + count].1 == d0.wrapping_add(count.wrapping_mul(ds))
            {
                count += 1;
            }
            w.equal_strided(s0, ss, d0, ds, count, 64);
        } else {
            w.equal_run(s0, d0, 64);
        }
        runs += 1;
        i += count;
    }
    runs
}

/// Runs of fixed words at one stride.
fn fix_runs(fixed: &[(usize, u64)], w: &mut Wiring) -> usize {
    let mut runs = 0;
    let mut i = 0;
    while i < fixed.len() {
        let (p0, _) = fixed[i];
        let mut count = 1;
        let stride = if i + 1 < fixed.len() { fixed[i + 1].0.wrapping_sub(p0) } else { 0 };
        if stride > 0 && stride % 64 == 0 {
            while i + count < fixed.len() && fixed[i + count].0 == p0 + count * stride {
                count += 1;
            }
        }
        if count == 1 {
            w.fix_word(p0, fixed[i].1, 64);
        } else {
            w.fix_word_slice(p0, stride / 64, fixed[i..i + count].iter().map(|f| f.1).collect());
        }
        runs += 1;
        i += count;
    }
    runs
}

struct Opts {
    target: BinTarget,
    dest: Destination,
    rate: Option<usize>,
    /// The claims go straight to the opening; else through the claim batch.
    direct: bool,
    trials: usize,
    /// Instances rounded up to a multiple of `2^(1 - parts)` of their leading power of two.
    parts: usize,
}

/// What a side builds from an expansion: the layout, one coprocessor per segment program, the
/// multipliers, and each instance's index among its segment's instances.
struct Built<'a> {
    layout: Layout,
    caps: Vec<usize>,
    local: Vec<usize>,
    cos: Vec<Option<ArxCo<'a>>>,
    muls: Vec<IntMulCo>,
}

fn build<'a>(plan: &'a Plan, o: &Opts) -> Built<'a> {
    // each instance's segment-local index
    let mut count = vec![0usize; plan.progs.len()];
    let local: Vec<usize> = plan
        .insts
        .iter()
        .map(|x| {
            count[x.seg] += 1;
            count[x.seg] - 1
        })
        .collect();
    // Each program's instances rounded up to a multiple of a 2^(1 - parts) of their leading power
    // of two, so a program whose count is just under a power of two need not double the table.
    let caps: Vec<usize> = plan
        .progs
        .iter()
        .zip(&count)
        .map(|(p, &c)| {
            p.as_ref().map_or(0, |p| {
                assert_eq!(p.width, 64, "64-bit programs");
                let top = c.max(1).ilog2() as usize;
                c.max(1).next_multiple_of(1usize << top.saturating_sub(o.parts - 1))
            })
        })
        .collect();
    // A program with products keeps its slot in one segment per part; each part's multiplier rows
    // get a mask segment of their own.
    let mut named: Vec<(String, usize)> = Vec::new();
    let mut mul_parts: Vec<Vec<(String, String)>> = vec![Vec::new(); plan.progs.len()];
    for (s, p) in plan.progs.iter().enumerate() {
        if let Some(p) = p {
            let segs = ArxCo::segments(p, &format!("arx{s}"), caps[s]);
            if !p.mul_pairs().is_empty() {
                for (k, (seg, _)) in segs.iter().enumerate() {
                    let mask = format!("arx{s}m{k}");
                    named.push((mask.clone(), MulShape::WORD.mask_segment_vars()));
                    mul_parts[s].push((seg.clone(), mask));
                }
            }
            named.extend(segs);
        }
    }
    let named_ref: Vec<(&str, usize)> = named.iter().map(|(n, v)| (n.as_str(), *v)).collect();
    let layout = Layout::new(&named_ref).expect("a layout");
    let cos: Vec<Option<ArxCo>> = plan
        .progs
        .iter()
        .enumerate()
        .map(|(s, p)| p.as_ref().map(|p| ArxCo::in_layout(p, &layout, &format!("arx{s}"), caps[s]).expect("a coprocessor")))
        .collect();
    let muls: Vec<IntMulCo> = cos
        .iter()
        .enumerate()
        .filter_map(|(s, co)| co.as_ref().map(|co| (s, co)))
        .flat_map(|(s, co)| {
            let templates = co.mul_templates();
            assert_eq!(templates.len(), mul_parts[s].len(), "one multiplier per part");
            templates
                .into_iter()
                .zip(&mul_parts[s])
                .map(|((seg, template, stride, count), (name, mask))| {
                    assert_eq!(layout.id(name), Some(seg), "the part's segment");
                    IntMulCo::strided(&layout, name, mask, MulShape::WORD.into(), template, 0, stride, count).expect("a multiplier")
                })
                .collect::<Vec<_>>()
        })
        .collect();
    Built { layout, caps, local, cos, muls }
}

/// The wiring and pins of an expansion, with its link count and its runs of copies and of fixed
/// words. With `change`, the last pinned word (the public output's last byte) is pinned to another
/// value.
fn wiring_of(plan: &Plan, b: &Built, change: bool) -> (Wiring, usize, usize, usize) {
    let pos = |s: usize, i: usize, word: usize| b.cos[s].as_ref().expect("a program").word_position(&b.layout, i, word, 0);
    let mut copies: Vec<Vec<(usize, usize)>> = vec![Vec::new(); 64];
    let mut fixed: Vec<Vec<(usize, u64)>> = vec![Vec::new(); 64];
    let mut links = 0;
    let last = plan.insts.iter().rposition(|x| !x.pins.is_empty());
    for (k, x) in plan.insts.iter().enumerate() {
        let Some(co) = b.cos[x.seg].as_ref() else { continue };
        for (j, l) in x.links.iter().enumerate() {
            let dst = pos(x.seg, b.local[k], j);
            match *l {
                Link::Const(v) => fixed[j % 64].push((dst, v)),
                Link::Out(k2, q) => {
                    let s2 = plan.insts[k2].seg;
                    let src = pos(s2, b.local[k2], b.cos[s2].as_ref().expect("a program").output_word(q));
                    copies[j % 64].push((src, dst));
                    links += 1;
                }
            }
        }
        for (i, &(q, v)) in x.pins.iter().enumerate() {
            let v = if change && Some(k) == last && i + 1 == x.pins.len() { v ^ 1 } else { v };
            fixed[(32 + q) % 64].push((pos(x.seg, b.local[k], co.output_word(q)), v));
        }
    }
    let mut wiring = Wiring::default();
    let copy_runs_n: usize = copies.iter().map(|c| copy_runs(c, &mut wiring)).sum();
    let fix_runs_n: usize = fixed.iter().map(|f| fix_runs(f, &mut wiring)).sum();
    (wiring, links, copy_runs_n, fix_runs_n)
}

fn params_of(layout: &Layout, o: &Opts) -> BinPcsParams {
    let p = BinPcsParams::for_destination(layout.committed_vars(), o.target, o.dest).expect("a plan row");
    match o.rate {
        None => p,
        Some(r) => BinPcsParams::new_with_pow(layout.committed_vars(), r, 5, o.target, p.pow_bits).expect("parameters"),
    }
}

/// The best trial's seconds, the proof's bytes, the guest's instructions, and whether a receiver
/// whose public output differs in one byte accepted the proof.
struct Outcome {
    /// witness, commit, programs, wiring, open, prove, verify, multiplier (part of programs);
    /// the receiver's parse, build (layout, coprocessors, multipliers), wiring, check
    /// (verify = parse + build + wiring + check).
    t: [f64; 12],
    bytes: usize,
    instructions: usize,
    changed_output_accepted: bool,
}

fn prove_plan(prover_dir: &str, recv_dir: &str, o: &Opts) -> Outcome {
    // the prover's parse, build and wiring, once (timed and printed; not part of a trial)
    let t0 = Instant::now();
    let plan = parse(prover_dir);
    let built = build(&plan, o);
    let (wiring, links, copy_runs_n, fix_runs_n) = wiring_of(&plan, &built, false);
    let prep = t0.elapsed().as_secs_f64();
    let layout = &built.layout;
    let params = params_of(layout, o);
    let mul_rows: usize = built.muls.iter().map(|m| m.rows()).sum();
    println!(
        "plan {prover_dir} (receiver {recv_dir}): {} instructions, {} instances, {} programs, {mul_rows} multiplier rows, table 2^{} bits, {links} links in {copy_runs_n} runs, {fix_runs_n} fixed runs, instances {:?}, [{:?} {:?} rate 1/{} {} queries {} pow bits]",
        plan.instructions,
        plan.insts.len(),
        plan.progs.iter().filter(|p| p.is_some()).count(),
        layout.committed_vars(),
        built.caps,
        o.target,
        o.dest,
        1usize << params.log_inv_rate,
        params.queries,
        params.pow_bits
    );

    let mut best: Option<[f64; 12]> = None;
    let mut bytes = 0;
    let mut changed_output_accepted = false;
    for trial in 0..=o.trials {
        let t0 = Instant::now();
        // witness: every instance's outputs, in order; then each program's table segment
        let mut outs: Vec<Vec<u64>> = Vec::with_capacity(plan.insts.len());
        let mut inputs: Vec<Vec<Vec<u64>>> =
            plan.progs.iter().zip(&built.caps).map(|(p, &c)| p.as_ref().map_or(Vec::new(), |p| vec![vec![0; p.inputs]; c])).collect();
        for (k, x) in plan.insts.iter().enumerate() {
            let Some(p) = plan.progs[x.seg].as_ref() else {
                outs.push(Vec::new());
                continue;
            };
            let inp: Vec<u64> = x
                .links
                .iter()
                .map(|l| match *l {
                    Link::Const(v) => v,
                    Link::Out(k2, q) => outs[k2][q],
                })
                .collect();
            let out = p.outputs_of(&inp);
            for &(q, v) in &x.pins {
                assert_eq!(out[q], v, "instance {k}: output {q} is not the pinned value");
            }
            inputs[x.seg][built.local[k]] = inp;
            outs.push(out);
        }
        let mut words = vec![0u64; layout.words()];
        for (s, co) in built.cos.iter().enumerate() {
            if let Some(co) = co {
                co.fill(layout, &inputs[s], &mut words);
            }
        }
        let mut mask_rng = XofRng::from_seed([9; 32]);
        for m in &built.muls {
            m.fill_mask(layout, &mut words, &mut mask_rng);
        }
        let witness = t0.elapsed().as_secs_f64();
        assert!(wiring.holds(&dsig_slab::Bits { layout, words: &words }), "the witness satisfies the wiring");

        let mut rng = XofRng::from_seed([7; 32]);
        let mut tp = BinTranscript::new(b"rvlift-guest");
        let t0 = Instant::now();
        let mut sp = SlabProver::commit_with_params(layout.clone(), words, params.clone(), b"s", &mut tp).expect("commits");
        let commit = t0.elapsed().as_secs_f64();
        let t0 = Instant::now();
        let proofs: Vec<_> = built.cos.iter().flatten().map(|co| sp.run(co, &mut rng, &mut tp).expect("proves")).collect();
        let t1 = Instant::now();
        let mproofs: Vec<_> = built.muls.iter().map(|m| sp.run(m, &mut rng, &mut tp).expect("the multiplier proves")).collect();
        let mul = t1.elapsed().as_secs_f64();
        let run = t0.elapsed().as_secs_f64();
        let t0 = Instant::now();
        let wproof = sp.run(&wiring, &mut rng, &mut tp).expect("the wiring proves");
        let wire = t0.elapsed().as_secs_f64();
        let t0 = Instant::now();
        let opening = if o.direct { sp.open_direct(&mut tp) } else { sp.open(&mut tp) }.expect("opens");
        let open = t0.elapsed().as_secs_f64();
        bytes = opening.to_bytes().len()
            + proofs.iter().map(|p| p.to_bytes().len()).sum::<usize>()
            + mproofs.iter().map(|p| p.to_bytes().len()).sum::<usize>()
            + wproof.to_bytes().len();

        // The receiver, from rv-recv's expansion only: its programs' coprocessors, the layout, the
        // multipliers, the links and pins; then the proof. With `change`, the same proof against
        // a public output one byte different.
        let receive = |change: bool| -> (bool, [f64; 4]) {
            let t0 = Instant::now();
            let rplan = parse(recv_dir);
            let t_parse = t0.elapsed().as_secs_f64();
            let t0 = Instant::now();
            let rb = build(&rplan, o);
            let rparams = params_of(&rb.layout, o);
            let t_build = t0.elapsed().as_secs_f64();
            let t0 = Instant::now();
            let w = wiring_of(&rplan, &rb, change).0;
            let t_wire = t0.elapsed().as_secs_f64();
            let t0 = Instant::now();
            let ok = (|| {
                let mut tv = BinTranscript::new(b"rvlift-guest");
                let Ok(mut sv) = SlabVerifier::new_with_params(rb.layout.clone(), &opening.commitment, rparams, b"s", &mut tv) else {
                    return false;
                };
                for (co, p) in rb.cos.iter().flatten().zip(&proofs) {
                    if sv.run(co, p, &mut tv).is_err() {
                        return false;
                    }
                }
                for (m, p) in rb.muls.iter().zip(&mproofs) {
                    if sv.run(m, p, &mut tv).is_err() {
                        return false;
                    }
                }
                if sv.run(&w, &wproof, &mut tv).is_err() {
                    return false;
                }
                if o.direct { sv.finish_direct(&opening, &mut tv).is_ok() } else { sv.finish(&opening, &mut tv).is_ok() }
            })();
            (ok, [t_parse, t_build, t_wire, t0.elapsed().as_secs_f64()])
        };
        let t0 = Instant::now();
        let (accepted, r) = receive(false);
        let verify = t0.elapsed().as_secs_f64();
        assert!(accepted, "the receiver accepts the proof");
        changed_output_accepted |= receive(true).0;
        let t = [witness, commit, run, wire, open, witness + commit + run + wire + open, verify, mul, r[0], r[1], r[2], r[3]];
        eprintln!("[plan] trial {trial}: prove {:.4} s, receive {:.4} s", t[5], t[6]);
        if (trial > 0 || o.trials == 0) && best.is_none_or(|b| t[5] < b[5]) {
            best = Some(t);
        }
    }
    let t = best.expect("a trial");
    println!(
        "guest one proof: prove {:.4} s = witness {:.4} + commit {:.4} + programs {:.4} (multiplier {:.4}) + wiring {:.4} + open {:.4}; {:.3} us per instruction = {:.2} MHz; prover's parse, build and wiring {:.1} ms; receive {:.1} ms = parse {:.1} + build {:.1} + wiring {:.1} + check {:.1}; proof {bytes} B",
        t[5],
        t[0],
        t[1],
        t[2],
        t[7],
        t[3],
        t[4],
        t[5] / plan.instructions as f64 * 1e6,
        plan.instructions as f64 / t[5] / 1e6,
        prep * 1e3,
        t[6] * 1e3,
        t[8] * 1e3,
        t[9] * 1e3,
        t[10] * 1e3,
        t[11] * 1e3
    );
    Outcome { t, bytes, instructions: plan.instructions, changed_output_accepted }
}

#[test]
#[ignore = "benchmark; run with ARX_PLAN and ARX_RECV set"]
fn whole_guest_one_proof() {
    let dir = std::env::var("ARX_PLAN").expect("ARX_PLAN=<rv-arx whole output directory>");
    let recv = std::env::var("ARX_RECV").expect("ARX_RECV=<rv-recv output directory>");
    let env = |n: &str| std::env::var(n).ok().filter(|v| !v.is_empty());
    let o = Opts {
        target: match env("ARX_FLOOR_TARGET").as_deref() {
            None | Some("classical128") => BinTarget::Classical128,
            Some("common128") => BinTarget::Common128,
            Some("everyday80") => BinTarget::Everyday80,
            Some(x) => panic!("ARX_FLOOR_TARGET={x}"),
        },
        dest: match env("ARX_FLOOR_DEST").as_deref() {
            None | Some("chain") => Destination::Chain,
            Some("offchain") => Destination::Offchain,
            Some(x) => panic!("ARX_FLOOR_DEST={x}"),
        },
        rate: env("ARX_FLOOR_RATE").map(|v| v.parse().expect("rate")),
        direct: match env("ARX_FLOOR_OPEN").as_deref() {
            None | Some("direct") => true,
            Some("batch") => false,
            Some(x) => panic!("ARX_FLOOR_OPEN={x}"),
        },
        trials: env("ARX_FLOOR_TRIALS").map_or(2, |v| v.parse().expect("trials")),
        parts: env("ARX_PLAN_PARTS").map_or(6, |v| v.parse().expect("parts")),
    };
    let out = prove_plan(&dir, &recv, &o);
    assert!(!out.changed_output_accepted, "a public output one byte different is not accepted");
}

/// The Fibonacci guest (rvlift/guests, 300,000 iterations), whole, as one proof at the default
/// tier: `rv-arx whole` writes the prover's expansion (scripts/artifacts.tsv job rvlift/fib-plan),
/// `rv-recv` the receiver's from the ELF and the plan's hints (job rvlift/fib-recv); the receiver
/// accepts the proof and does not accept it for a public output one byte different.
#[test]
fn fib_guest_proves_whole_in_one_proof() {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/data/rvlift/fib");
    let recv = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/data/rvlift/fib-recv");
    let o = Opts { target: BinTarget::Everyday80, dest: Destination::Offchain, rate: None, direct: false, trials: 0, parts: 6 };
    let out = prove_plan(dir, recv, &o);
    assert_eq!(out.instructions, 1_500_090, "the guest's instructions, the exit call included");
    assert!(out.bytes > 0 && out.t[5] > 0.0);
    assert!(!out.changed_output_accepted, "a public output one byte different is not accepted");
}
