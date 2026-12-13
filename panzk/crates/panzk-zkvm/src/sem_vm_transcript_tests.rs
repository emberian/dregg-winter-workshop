//! The `BinPcs` verifier's transcript as a `sem_vm` program (Lean `SemVmTranscript`), on the
//! known-answer openings of `dsig-binfield/src/pcs_verify_kat.rs`: the program's challenges are
//! the model's (`Dsig.Spine.BinPcsVerify.coins`, computed by Lean into `tests/data/binpcs_coins.txt`),
//! a transparent proof of the run verifies, and tampered runs are refused.

use super::*;
use super::tests::prove_verify;
use dsig_binfield::{BinExt, BinPcsParams, BinPcsProof};

const KAT: &str = include_str!("../../../../dsig-v2/lean/Dsig/Spine/BinPcsVerifyKatData.lean");
const COINS: &str = include_str!("../tests/data/binpcs_coins.txt");

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect()
}

/// A known-answer case: protocol label, descriptor, root, claims `(z, v)` as bytes, proof bytes;
/// and, for an opening inside a longer transcript, the sponge it starts from (its 25 words and the
/// byte position in the rate) instead of a fresh transcript on `proto`.
#[derive(Clone)]
pub(super) struct Kat {
    pub(super) proto: Vec<u8>,
    pub(super) desc: Vec<u8>,
    pub(super) root: Vec<u8>,
    pub(super) claims: Vec<(Vec<u8>, Vec<u8>)>,
    pub(super) proof: Vec<u8>,
    pub(super) start: Option<([u64; 25], usize)>,
}

pub(super) fn kat(name: &str) -> Kat {
    kat_case(name, "honest")
}

pub(super) fn kat_case(name: &str, case: &str) -> Kat {
    let key = format!("\"case {name}/{case} ");
    let line = KAT.lines().find(|l| l.trim_start().starts_with(&key)).expect("the case");
    let line = line.trim().trim_end_matches(',').trim_matches('"');
    let f: Vec<&str> = line.split(' ').collect();
    let claims = if f[5] == "-" {
        Vec::new()
    } else {
        f[5].split(',').map(|c| {
            let (z, v) = c.split_once(':').unwrap();
            (unhex(z), unhex(v))
        }).collect()
    };
    Kat { proto: unhex(f[2]), desc: unhex(f[3]), root: unhex(f[4]), claims, proof: unhex(f[6]), start: None }
}

/// The duplex of `dsig_field::Transcript`, recording the absorbed stream and its refills.
struct Duplex {
    st: [u64; 25],
    pos: usize,
    stream: Vec<u8>,
    buf: Vec<u8>,
    refills: usize,
    forge_block: Option<usize>,
}

impl Duplex {
    fn new(proto: &[u8]) -> Self {
        let mut d = Duplex { st: [0; 25], pos: 0, stream: Vec::new(), buf: Vec::new(), refills: 0, forge_block: None };
        d.absorb(b"dsig-v2/bin-transcript", proto);
        d
    }

    /// The duplex resumed from a sponge at byte `pos` of its rate: the stream starts with `pos`
    /// zero bytes (absorbing them leaves the sponge as it is), so its chunks stay the duplex's blocks.
    fn resume(st: [u64; 25], pos: usize) -> Self {
        Duplex { st, pos, stream: vec![0; pos], buf: Vec::new(), refills: 0, forge_block: None }
    }

    fn absorb_raw(&mut self, data: &[u8]) {
        for &b in data {
            self.st[self.pos / 8] ^= (b as u64) << (8 * (self.pos % 8));
            self.pos += 1;
            if self.pos == 136 {
                keccak_p(&mut self.st, 12);
                self.pos = 0;
            }
        }
        self.stream.extend_from_slice(data);
    }

    fn absorb(&mut self, label: &[u8], data: &[u8]) {
        let mut v = (label.len() as u64).to_le_bytes().to_vec();
        v.extend_from_slice(label);
        v.extend_from_slice(&(data.len() as u64).to_le_bytes());
        v.extend_from_slice(data);
        self.absorb_raw(&v);
        self.buf.clear();
    }

    fn refill(&mut self) {
        let mut c = self.st;
        c[self.pos / 8] ^= 0x1C << (8 * (self.pos % 8));
        c[16] ^= 0x80 << 56;
        keccak_p(&mut c, 12);
        let block: Vec<u8> = c[..17].iter().flat_map(|w| w.to_le_bytes()).collect();
        let mut v = b"squeeze".to_vec();
        v.extend_from_slice(&block);
        if self.forge_block == Some(self.refills) {
            v[7] ^= 1;
        }
        self.refills += 1;
        self.absorb_raw(&v);
        self.buf = block;
    }

    fn next_u64(&mut self) -> u64 {
        if self.buf.len() < 8 {
            self.refill();
        }
        let w = u64::from_le_bytes(self.buf[..8].try_into().unwrap());
        self.buf.drain(..8);
        w
    }

    fn ext(&mut self) -> [u64; 5] {
        core::array::from_fn(|_| self.next_u64())
    }
}

fn exts(xs: &[BinExt]) -> Vec<u8> {
    xs.iter().flat_map(|x| x.to_bytes()).collect()
}

/// `coins`, replayed natively: the stream the program reads, and the challenge words in the
/// model's order (an extension as its five words, a query index reduced to its bits).
pub(super) fn replay(k: &Kat, params: &BinPcsParams) -> (Vec<u8>, Vec<Vec<u64>>) {
    replay_with(k, params, Forge::None)
}

/// A forgery the replay makes consistently from there on.
#[derive(Clone, Copy, PartialEq)]
enum Forge {
    None,
    /// The root's label absorbed as `binpcs/rootX`.
    Label,
    /// Refill `k`'s block absorbed with its first byte flipped.
    Block(usize),
}

fn replay_with(k: &Kat, params: &BinPcsParams, forge: Forge) -> (Vec<u8>, Vec<Vec<u64>>) {
    let pf = BinPcsProof::from_bytes(&k.proof).expect("a proof");
    let mut d = match k.start {
        Some((st, pos)) => Duplex::resume(st, pos),
        None => Duplex::new(&k.proto),
    };
    d.forge_block = if let Forge::Block(i) = forge { Some(i) } else { None };
    let mut out = Vec::new();
    d.absorb(b"binpcs/params", &k.desc);
    d.absorb(if forge == Forge::Label { b"binpcs/rootX" } else { b"binpcs/root0" }, &k.root);
    d.absorb(b"binpcs/num_claims", &(k.claims.len() as u64).to_le_bytes());
    for (z, v) in &k.claims {
        d.absorb(b"binpcs/point", z);
        d.absorb(b"binpcs/value", v);
    }
    for s in &pf.lane_evals {
        d.absorb(b"binpcs/lanes", &exts(s));
    }
    out.push(d.ext().to_vec());
    out.push(d.ext().to_vec());
    let mut i = 0;
    for (s, &k) in params.fold_schedule.iter().enumerate() {
        for _ in 0..k {
            d.absorb(b"binpcs/sumcheck", &exts(&pf.sumcheck[i]));
            d.absorb(b"binpcs/fold_terms", &exts(&pf.fold_terms[i]));
            out.push(d.ext().to_vec());
            out.push(d.ext().to_vec());
            i += 1;
        }
        if s + 1 < params.fold_schedule.len() {
            d.absorb(b"binpcs/inner_root", &pf.inner_roots[s]);
        }
    }
    d.absorb(b"binpcs/final", &exts(&pf.final_coeffs));
    for _ in 0..params.final_vars {
        d.absorb(b"binpcs/sumcheck", &exts(&pf.sumcheck[i]));
        out.push(d.ext().to_vec());
        i += 1;
    }
    if params.pow_bits > 0 {
        d.absorb(b"binpcs/pow", &pf.pow_nonce.to_le_bytes());
        out.push(vec![d.next_u64()]);
    }
    let bits = params.word_vars + params.log_inv_rate - params.fold_schedule[0];
    for _ in 0..params.queries {
        out.push(vec![if bits == 0 { 0 } else { d.next_u64() & ((1u64 << bits) - 1) }]);
    }
    (d.stream, out)
}

/// The model's coins for `name`, in the same order and form.
fn model_coins(name: &str) -> Vec<Vec<u64>> {
    let mut out = Vec::new();
    let mut on = false;
    for l in COINS.lines() {
        let f: Vec<&str> = l.split(' ').collect();
        if f[0] == "CASE" {
            on = f[1] == name;
            continue;
        }
        if !on {
            continue;
        }
        let nums: Vec<u64> = f[1..].iter().filter(|x| !x.is_empty()).map(|x| x.parse().unwrap()).collect();
        match f[0] {
            "eta" | "alpha" => out.push(nums),
            // a tail round's pair is `(r, 0)`
            "r" => {
                out.push(nums[..5].to_vec());
                if !nums[5..].iter().all(|&x| x == 0) {
                    out.push(nums[5..].to_vec());
                }
            }
            "pow" => {}
            "q" => out.extend(nums.into_iter().map(|q| vec![q])),
            _ => panic!("{l}"),
        }
    }
    out
}

/// The program's advice besides the stream (`SemVmTranscript.encodeTxPlan`).
pub(super) struct TxPlan {
    s_words: usize,
    q_w: usize,
    p_cell: usize,
    s_cell: usize,
    pub(super) k_cell: usize,
    bits: usize,
    nq: usize,
    lanes: usize,
    /// Per lane, its row of the public table.
    table: Vec<Vec<u64>>,
    chals: Vec<(usize, usize, usize)>,
    refill_lanes: Vec<usize>,
}

pub(super) fn tx_plan(bytes: &[u8]) -> TxPlan {
    let w: Vec<u64> = bytes.chunks(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect();
    let h: Vec<usize> = w[..9].iter().map(|&x| x as usize).collect();
    let (lanes, width) = (h[7], h[8]);
    let table = (0..lanes).map(|u| w[9 + width * u..9 + width * (u + 1)].to_vec()).collect();
    let mut at = 9 + width * lanes;
    let nc = w[at] as usize;
    let chals = (0..nc).map(|i| (w[at + 1 + 3 * i] as usize, w[at + 2 + 3 * i] as usize, w[at + 3 + 3 * i] as usize)).collect();
    at += 1 + 3 * nc;
    let nr = w[at] as usize;
    let refill_lanes = w[at + 1..at + 1 + nr].iter().map(|&x| x as usize).collect();
    TxPlan { s_words: h[0], q_w: h[1], p_cell: h[2], s_cell: h[3], k_cell: h[4], bits: h[5], nq: h[6], lanes, table, chals, refill_lanes }
}

/// The query list's advice: the sampled `q`, per `q_i` its position `p_i` in the sorted,
/// deduplicated list `s`, and per `s_j` an index `r_j` with `q_{r_j} = s_j`.
pub(super) struct Queries {
    pub(super) q: Vec<u64>,
    p: Vec<u64>,
    pub(super) s: Vec<u64>,
    r: Vec<u64>,
}

pub(super) fn queries(q: &[u64]) -> Queries {
    let mut s = q.to_vec();
    s.sort_unstable();
    s.dedup();
    let p = q.iter().map(|x| s.binary_search(x).unwrap() as u64).collect();
    let r = s.iter().map(|x| q.iter().position(|y| y == x).unwrap() as u64).collect();
    Queries { q: q.to_vec(), p, s, r }
}

/// The arena: the stream (as words, zero past its end), the sampled query words, and the cells of
/// the query list (`SemVmTranscript.TxArena`).
pub(super) fn arena(stream: &[u8], plan: &TxPlan, qs: &Queries) -> Vec<u64> {
    let mut s = stream.to_vec();
    s.resize(plan.s_words * 8, 0);
    let mut a: Vec<u64> = s.chunks(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect();
    a.resize(2 * (plan.k_cell + 1), 0);
    a[plan.q_w..plan.q_w + qs.q.len()].copy_from_slice(&qs.q);
    for (i, &p) in qs.p.iter().enumerate() {
        a[2 * (plan.p_cell + i)] = p;
    }
    for (j, (&x, &r)) in qs.s.iter().zip(&qs.r).enumerate() {
        a[2 * (plan.s_cell + j)] = x;
        a[2 * (plan.s_cell + j) + 1] = r;
    }
    a[2 * plan.k_cell] = qs.s.len() as u64;
    a
}

/// The query words of a replay's coins (its last `nq`), reduced to their bits.
pub(super) fn sampled(native: &[Vec<u64>], plan: &TxPlan) -> Vec<u64> {
    native[native.len() - plan.nq..].iter().map(|w| w[0] & ((1u64 << plan.bits) - 1)).collect()
}

/// The challenge words the run exposes: refill `k`'s block is carried by the lane after it.
fn run_coins(e: &SemExecution, plan: &TxPlan) -> Vec<Vec<u64>> {
    plan.chals.iter().map(|&(k, j, n)| {
        let lane = &e.region_lane_inputs[1][plan.refill_lanes[k] + 1];
        lane[4 + 25 + j..4 + 25 + j + n].to_vec()
    }).collect()
}

struct Shape {
    name: &'static str,
    bits: usize,
    target: BinTarget,
    book: &'static [u8],
    plan: &'static [u8],
}

const C13: Shape = Shape {
    name: "c13",
    bits: 13,
    target: BinTarget::Classical128,
    book: include_bytes!("../artifacts/sem_vm/tx_c13.sembook"),
    plan: include_bytes!("../artifacts/sem_vm/tx_c13.txplan"),
};
const C17: Shape = Shape {
    name: "c17",
    bits: 17,
    target: BinTarget::Classical128,
    book: include_bytes!("../artifacts/sem_vm/tx_c17.sembook"),
    plan: include_bytes!("../artifacts/sem_vm/tx_c17.txplan"),
};
const C22: Shape = Shape {
    name: "c22",
    bits: 22,
    target: BinTarget::Classical128,
    book: include_bytes!("../artifacts/sem_vm/tx_c22.sembook"),
    plan: include_bytes!("../artifacts/sem_vm/tx_c22.txplan"),
};

/// Run a shape's program on its honest opening; the run, the plan, the arena and the coins it
/// should expose.
fn run_shape(sh: &Shape) -> (SemVmProgram, SemExecution, TxPlan, Vec<u64>, Vec<Vec<u64>>, usize) {
    let k = kat(sh.name);
    let params = BinPcsParams::for_target(sh.bits, sh.target).unwrap();
    let desc_bytes: Vec<u8> = params.descriptor_words().into_iter().flat_map(u64::to_le_bytes).collect();
    assert_eq!(desc_bytes, k.desc, "{}: the row", sh.name);
    let (stream, native) = replay(&k, &params);
    let plan = tx_plan(sh.plan);
    let qs = queries(&sampled(&native, &plan));
    let model = model_coins(sh.name);
    let qbits = params.word_vars + params.log_inv_rate - params.fold_schedule[0];
    // The pow word is not in `model_coins`; the native replay's is dropped the same way.
    let native: Vec<Vec<u64>> = {
        let mut n = native;
        if params.pow_bits > 0 {
            let at = 2 + 2 * params.total_folds() + params.final_vars;
            n.remove(at);
        }
        n
    };
    assert_eq!(native, model, "{}: the native replay draws the model's coins", sh.name);
    let prog = SemVmProgram::from_lean_book_bytes(sh.book).unwrap();
    let arena = arena(&stream, &plan, &qs);
    let e = prog.execute(0, 0, 0, 1 << 30, [0; 4], arena.clone()).unwrap();
    (prog, e, plan, arena, model, qbits)
}

/// The program's challenge words against the model's coins, a query word reduced to its bits;
/// the pow word (between the tail rounds and the queries) is skipped as the model list skips it.
fn program_coins(e: &SemExecution, plan: &TxPlan, qbits: usize, pow: bool, before_pow: usize) -> Vec<Vec<u64>> {
    let mut ws = run_coins(e, plan);
    if pow {
        ws.remove(before_pow);
    }
    for w in ws.iter_mut().skip(before_pow) {
        w[0] &= (1u64 << qbits) - 1;
    }
    ws
}

#[test]
fn transcript_program_draws_the_model_coins() {
    for sh in [&C13, &C17, &C22] {
        let (prog, e, plan, _, model, qbits) = run_shape(sh);
        assert_eq!(e.statement.outcome, SemOutcome::Ok, "{}", sh.name);
        let params = BinPcsParams::for_target(sh.bits, sh.target).unwrap();
        let before_pow = 2 + 2 * params.total_folds() + params.final_vars;
        let got = program_coins(&e, &plan, qbits, params.pow_bits > 0, before_pow);
        assert_eq!(got.len(), model.len(), "{}", sh.name);
        assert_eq!(got, model, "{}: the program's challenges are the model's coins", sh.name);
        let pow_line = COINS.lines().skip_while(|l| *l != COINS.lines().find(|l| l.starts_with(&format!("CASE {} ", sh.name))).unwrap())
            .find(|l| l.starts_with("pow ")).unwrap();
        let model_pow: u64 = pow_line[4..].parse().unwrap();
        let prog_pow = if params.pow_bits > 0 { run_coins(&e, &plan)[before_pow][0] } else { 0 };
        assert_eq!(prog_pow, model_pow, "{}: the grinding word", sh.name);
        assert_eq!(e.activation_counts, vec![1, plan.lanes, plan.nq], "{}", sh.name);
        // The book's public table is the plan's templates.
        let tbl: Vec<Vec<u64>> = prog.regions[1].effects.iter().find_map(|x| match x {
            SemEffect::TableRead(p) => Some(p.rows().map(<[u64]>::to_vec).collect()),
            _ => None,
        }).unwrap();
        assert_eq!(tbl, plan.table, "{}", sh.name);
    }
}

/// The lane that absorbs stream byte `i` (its chunk's absorb lane).
fn absorb_lane(plan: &TxPlan, i: usize) -> usize {
    (0..plan.lanes).filter(|u| !plan.refill_lanes.contains(u)).nth(i / 136).unwrap()
}

/// The honest c13 run proves; and each of the lane's checks refuses a forgery that is
/// consistent everywhere else, which the program without that check runs to the end and proves:
/// a label byte (the constants), a template that agrees with it (the table link), a squeezed
/// block (the block check), a sampled query word (the challenge check).
#[test]
fn transcript_run_proves_and_each_check_refuses_its_forgery() {
    let (prog, e, plan, arena0, _, _) = run_shape(&C13);
    prove_verify(&prog, &e, "").unwrap();
    let k = kat("c13");
    let params = BinPcsParams::for_target(13, BinTarget::Classical128).unwrap();
    let (honest, native) = replay(&k, &params);
    let qs = queries(&sampled(&native, &plan));
    let at = |s: &[u8], pat: &[u8]| s.windows(pat.len()).position(|w| w == pat).unwrap();
    // 1. A label byte: the root's label read as `binpcs/rootX`, the stream consistent with it.
    let (forged, fnative) = replay_with(&k, &params, Forge::Label);
    let forged_arena = arena(&forged, &plan, &queries(&sampled(&fnative, &plan)));
    // 2. A squeezed block absorbed with a byte flipped, the rest of the stream following it.
    let (blk, bnative) = replay_with(&k, &params, Forge::Block(3));
    // 3. A sampled query word one off in the arena (its list entries following it).
    let mut q = qs.q.clone();
    q[5] ^= 1;
    let cases: [(&str, Vec<u64>, &[u8]); 3] = [
        ("consts", forged_arena.clone(), include_bytes!("../artifacts/sem_vm/tx_c13_nov.sembook")),
        ("block", arena(&blk, &plan, &queries(&sampled(&bnative, &plan))), include_bytes!("../artifacts/sem_vm/tx_c13_nob.sembook")),
        ("chal", arena(&honest, &plan, &queries(&q)), include_bytes!("../artifacts/sem_vm/tx_c13_noc.sembook")),
    ];
    for (what, a, without) in cases {
        assert_ne!(a, arena0, "{what}");
        let r = prog.execute(0, 0, 0, 1 << 30, [0; 4], a.clone()).unwrap();
        assert_eq!(r.statement.outcome, SemOutcome::Trap, "{what}: the program refuses it");
        let weak = SemVmProgram::from_lean_book_bytes(without).unwrap();
        let r = weak.execute(0, 0, 0, 1 << 30, [0; 4], a).unwrap();
        assert_eq!(r.statement.outcome, SemOutcome::Ok, "{what}: without the check the forgery runs");
        prove_verify(&weak, &r, "").unwrap_or_else(|x| panic!("{what}: and proves: {x}"));
    }
    // 4. A template that agrees with the forged label: the executor reads the label byte changed
    // in row `u`'s `B`. The run is accepted; the proof is refused by the table link, and verifies
    // with it switched off.
    let i = at(&honest, b"binpcs/root0") + 11;
    let u = absorb_lane(&plan, i);
    TABLE_LIE.with(|l| l.set(Some((u, 25 + (i % 136) / 8, ((b'0' ^ b'X') as u64) << (8 * (i % 8))))));
    let r = prog.execute(0, 0, 0, 1 << 30, [0; 4], forged_arena);
    TABLE_LIE.with(|l| l.set(None));
    let r = r.unwrap();
    assert_eq!(r.statement.outcome, SemOutcome::Ok, "the template agrees with the label");
    let err = prove_verify(&prog, &r, "").expect_err("a template that is not the table's is refused");
    assert!(err.contains("adjacent"), "{err}");
    prove_verify(&prog, &r, "table").expect("without the table link the forged template verifies");
}

/// The sorted query list is exactly the sampled set, strictly increasing: an entry dropped, one
/// added, a repeat, two swapped, a length past the queries' count, and a position past the list's
/// end each trap the query list's chain.
#[test]
fn transcript_query_list_is_the_sampled_set() {
    let (prog, _, plan, _, _, _) = run_shape(&C13);
    let params = BinPcsParams::for_target(13, BinTarget::Classical128).unwrap();
    let (stream, native) = replay(&kat("c13"), &params);
    let qs = queries(&sampled(&native, &plan));
    let run = |qs: &Queries| prog.execute(0, 0, 0, 1 << 30, [0; 4], arena(&stream, &plan, qs)).unwrap().statement.outcome;
    assert_eq!(run(&qs), SemOutcome::Ok);
    assert!(qs.s.len() < qs.q.len(), "the sample repeats an index, so deduplication is exercised");
    let lies: Vec<(&str, Queries)> = vec![
        ("dropped", {
            let mut l = queries(&qs.q);
            let x = l.s.remove(3);
            l.r.remove(3);
            l.p = l.q.iter().map(|y| l.s.binary_search(y).unwrap_or(if *y == x { 3 } else { 0 }) as u64).collect();
            l
        }),
        ("added", {
            let mut l = queries(&qs.q);
            let x = (0..1u64 << plan.bits).find(|x| !l.s.contains(x)).unwrap();
            let j = l.s.partition_point(|y| *y < x);
            l.s.insert(j, x);
            l.r.insert(j, 0);
            l.p = l.q.iter().map(|y| l.s.binary_search(y).unwrap() as u64).collect();
            l
        }),
        ("repeat", {
            let mut l = queries(&qs.q);
            let (x, r) = (l.s[4], l.r[4]);
            l.s.insert(4, x);
            l.r.insert(4, r);
            l.p = l.q.iter().map(|y| l.s.binary_search(y).unwrap() as u64).collect();
            l
        }),
        ("swapped", {
            let mut l = queries(&qs.q);
            l.s.swap(1, 2);
            l.r.swap(1, 2);
            l.p = l.q.iter().map(|y| l.s.iter().position(|z| z == y).unwrap() as u64).collect();
            l
        }),
        ("position", {
            let mut l = queries(&qs.q);
            l.p[0] = l.s.len() as u64;
            l
        }),
    ];
    for (what, l) in lies {
        assert_eq!(run(&l), SemOutcome::Trap, "{what}");
    }
}

/// The grinding word: the known-answer case with its nonce changed (the model refuses it with
/// `pow`) traps at the block that draws the word; the program without the challenge checks runs it.
#[test]
fn transcript_refuses_the_pow_tampered_case() {
    let params = BinPcsParams::for_target(17, BinTarget::Classical128).unwrap();
    assert!(params.pow_bits > 0);
    let k = kat_case("c17", "nonce");
    let plan = tx_plan(C17.plan);
    let (stream, native) = replay(&k, &params);
    let before_pow = 2 + 2 * params.total_folds() + params.final_vars;
    assert_ne!(native[before_pow][0] % (1 << params.pow_bits), 0, "the tampered nonce misses the grinding target");
    let a = arena(&stream, &plan, &queries(&sampled(&native, &plan)));
    let prog = SemVmProgram::from_lean_book_bytes(C17.book).unwrap();
    assert_eq!(prog.execute(0, 0, 0, 1 << 30, [0; 4], a.clone()).unwrap().statement.outcome, SemOutcome::Trap);
    let weak = SemVmProgram::from_lean_book_bytes(include_bytes!("../artifacts/sem_vm/tx_c17_noc.sembook")).unwrap();
    assert_eq!(weak.execute(0, 0, 0, 1 << 30, [0; 4], a.clone()).unwrap().statement.outcome, SemOutcome::Ok, "without the check it runs");
    let honest = kat("c17");
    let (hs, hn) = replay(&honest, &params);
    assert_eq!(hn[before_pow][0] % (1 << params.pow_bits), 0);
    let ha = arena(&hs, &plan, &queries(&sampled(&hn, &plan)));
    assert_eq!(prog.execute(0, 0, 0, 1 << 30, [0; 4], ha).unwrap().statement.outcome, SemOutcome::Ok);
}

/// The absorbed proof words are bound: a proof with one lane value changed runs to the end and
/// draws other challenges from `eta` on; and a run whose absorbed word is changed in the arena
/// afterwards (its lanes keep the old one) is refused, by the arena link.
#[test]
fn transcript_binds_the_absorbed_proof_words() {
    let (prog, e, plan, _, model, qbits) = run_shape(&C13);
    let params = BinPcsParams::for_target(13, BinTarget::Classical128).unwrap();
    let before_pow = 2 + 2 * params.total_folds() + params.final_vars;
    // claim 0's lane 7, first byte (after the claim count)
    let mut k = kat("c13");
    k.proof[4 + 40 * 7] ^= 1;
    let (stream, native) = replay(&k, &params);
    let r = prog.execute(0, 0, 0, 1 << 30, [0; 4], arena(&stream, &plan, &queries(&sampled(&native, &plan)))).unwrap();
    assert_eq!(r.statement.outcome, SemOutcome::Ok);
    let got = program_coins(&r, &plan, qbits, false, before_pow);
    assert_eq!(got, native, "the program draws the changed proof's coins");
    assert_ne!(got[0], model[0], "eta moves");
    // The honest run with the word changed in its arena afterwards.
    let honest = replay(&kat("c13"), &params).0;
    let i = honest.windows(12).position(|w| w == b"binpcs/lanes").unwrap() + 12 + 8 + 40 * 7;
    let mut e2 = e.clone();
    e2.arena_words[i / 8] ^= 1 << (8 * (i % 8));
    let err = prove_verify(&prog, &e2, "").expect_err("the changed word is refused");
    assert!(err.contains("arena") || err.contains("Arena"), "{err}");
    prove_verify(&prog, &e2, "arena").expect("without the arena link the changed word verifies");
}

/// Counts for the transcript program at each known-answer shape (run with
/// `--features dsig-field/opcount -- --ignored --nocapture`): the table, the proof by part, the
/// prover's and verifier's operations, and the time of one proof and one verification.
#[test]
#[ignore]
fn transcript_measure() {
    use dsig_field::opcount::{OPS, snapshot};
    let delta = |b: [u64; OPS.len()]| {
        let a = snapshot();
        OPS.iter().zip(b.iter().zip(a)).map(|(op, (b, a))| format!("{op:?}={}", a - b)).collect::<Vec<_>>().join(" ")
    };
    for sh in [&C13, &C17, &C22] {
        let (prog, e, plan, _, _, _) = run_shape(sh);
        let table = prog.assemble_plain_table(&e, false).unwrap();
        let layout = &table.layout;
        println!("=== tx {} lanes {} refills {} queries {} arena_words {}", sh.name, plan.lanes, plan.refill_lanes.len(), plan.nq, e.arena_words.len());
        println!("table logical 2^{} committed 2^{} data_bits {}", layout.bit_vars(), layout.committed_vars(), layout.committed_data_bits());
        for s in layout.segments() {
            println!("  seg {:<10} 2^{}", s.name, s.vars);
        }
        let t0 = std::time::Instant::now();
        let b = snapshot();
        let proof = prog.prove_binpcs(&e, BinTarget::Classical128, [0x5a; 32]).unwrap();
        let tp = t0.elapsed().as_secs_f64() * 1e3;
        let ops_p = delta(b);
        let i = &proof.inner;
        let opt = |x: Option<Vec<u8>>| x.map_or(0, |v| v.len());
        println!(
            "proof {} B: opening {} entry {} regions {} arena_link {} exec_link {} wide_exec {} adjacent {} perm {} aligned {} wiring {}",
            proof.to_bytes().len(),
            proof.opening.to_bytes().len(),
            i.entry.to_bytes().len(),
            i.regions.to_bytes().len(),
            opt(i.arena_link.as_ref().map(|x| x.to_bytes())),
            i.exec_link.to_bytes().len(),
            i.wide_exec_links.iter().map(|x| x.to_bytes().len()).sum::<usize>(),
            opt(i.adjacent.as_ref().map(|x| x.to_bytes())),
            opt(i.perm.as_ref().map(|x| x.to_bytes())),
            opt(i.aligned.as_ref().map(|x| x.to_bytes())),
            i.wiring.to_bytes().len()
        );
        let t1 = std::time::Instant::now();
        let b = snapshot();
        prog.verify_binpcs(&e.statement, BinTarget::Classical128, &proof).unwrap();
        let tv = t1.elapsed().as_secs_f64() * 1e3;
        println!("prove ops: {ops_p}");
        println!("verify ops: {}", delta(b));
        println!("prove_ms {tp:.1} verify_ms {tv:.2}");
    }
}
