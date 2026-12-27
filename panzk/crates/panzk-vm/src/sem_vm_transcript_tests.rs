//! The `BinPcs` verifier's word-duplex transcript as a `sem_vm` program (Lean `SemVmTranscript`,
//! `wire.md` §2.1 `0x30` unframed duplex), on the known-answer openings of
//! `dsig-binfield/src/pcs_verify_kat.rs`: the program's challenges are the model's
//! (`Dsig.Spine.BinPcsVerify.coins`, computed by Lean into `tests/data/binpcs_coins.txt`),
//! a transparent proof of the run verifies, and tampered runs are refused.

use super::*;
use super::tests::prove_verify;
use dsig_binfield::pcs::OpeningEncoding;
use dsig_binfield::{BinExt, BinPcsParams, BinPcsProof};
use dsig_binfield::transcript::FORMAT_WORD;
use dsig_field::keccak::DOMAIN_DUPLEX;

const KAT: &str = include_str!("../../../../dsig-v2/lean/Dsig/Spine/BinPcsVerifyKatData.lean");
const COINS: &str = include_str!("../../panzk-zkvm/tests/data/binpcs_coins.txt");

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect()
}

/// A known-answer case: protocol label, descriptor words (as LE bytes), 48-byte root, claims
/// `(z, v)` as bytes, proof bytes; and, for an opening inside a longer proof (`Binding::InProof`),
/// the aligned 25-word `DuplexState` it resumes from instead of a fresh transcript on `proto`.
#[derive(Clone)]
pub(super) struct Kat {
    pub(super) proto: Vec<u8>,
    pub(super) desc: Vec<u8>,
    pub(super) root: Vec<u8>,
    pub(super) claims: Vec<(Vec<u8>, Vec<u8>)>,
    pub(super) proof: Vec<u8>,
    pub(super) bound_state: Option<[u64; 25]>,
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
    Kat { proto: unhex(f[2]), desc: unhex(f[3]), root: unhex(f[4]), claims, proof: unhex(f[6]), bound_state: None }
}

/// Recorded word-duplex transcript: flat absorbed words `A` and per-squeezing-call 17-word outputs `O`.
pub(super) struct ReplayOut {
    pub(super) absorbed: Vec<u64>,
    pub(super) squeezed: Vec<[u64; 17]>,
}

/// The `0x30` word duplex of `dsig_field::Duplex`, recording `A` and `O`.
struct WordDuplex {
    st: [u64; 25],
    pending: Vec<u64>,
    squeezing: bool,
    pos: usize,
    absorbed: Vec<u64>,
    squeezed: Vec<[u64; 17]>,
}

impl WordDuplex {
    fn new(proto: &[u8]) -> Self {
        let mut d = WordDuplex {
            st: [0; 25],
            pending: Vec::with_capacity(16),
            squeezing: false,
            pos: 0,
            absorbed: Vec::new(),
            squeezed: Vec::new(),
        };
        d.absorb_word(FORMAT_WORD);
        d.absorb_bytes(proto);
        d
    }

    fn from_aligned(st: [u64; 25]) -> Self {
        WordDuplex {
            st,
            pending: Vec::with_capacity(16),
            squeezing: false,
            pos: 0,
            absorbed: Vec::new(),
            squeezed: Vec::new(),
        }
    }

    fn call(&mut self, sigma: &[u64]) {
        debug_assert!(sigma.len() <= 16);
        for (s, &w) in self.st.iter_mut().zip(sigma) {
            *s ^= w;
        }
        self.st[sigma.len()] ^= DOMAIN_DUPLEX as u64;
        self.st[16] ^= 0x80u64 << 56;
        keccak_p(&mut self.st, 12);
    }

    fn absorb_word(&mut self, w: u64) {
        self.absorbed.push(w);
        if self.squeezing {
            self.squeezing = false;
            self.pending.clear();
            self.pos = 0;
        }
        if self.pending.len() == 16 {
            let p = core::mem::take(&mut self.pending);
            self.call(&p);
        }
        self.pending.push(w);
    }

    fn absorb_words(&mut self, ws: &[u64]) {
        for &w in ws {
            self.absorb_word(w);
        }
    }

    fn absorb_bytes(&mut self, bs: &[u8]) {
        self.absorb_word(bs.len() as u64);
        for c in bs.chunks(8) {
            let mut b = [0u8; 8];
            b[..c.len()].copy_from_slice(c);
            self.absorb_word(u64::from_le_bytes(b));
        }
    }

    fn absorb_le_bytes(&mut self, bs: &[u8]) {
        debug_assert_eq!(bs.len() % 8, 0);
        for c in bs.chunks_exact(8) {
            self.absorb_word(u64::from_le_bytes(c.try_into().unwrap()));
        }
    }

    fn absorb_exts(&mut self, xs: &[BinExt]) {
        for x in xs {
            for limb in x.0 {
                self.absorb_word(limb.0);
            }
        }
    }

    fn draw_word(&mut self) -> u64 {
        if !self.squeezing {
            let p = core::mem::take(&mut self.pending);
            self.call(&p);
            self.squeezed.push(self.st[..17].try_into().unwrap());
            self.squeezing = true;
            self.pos = 0;
        } else if self.pos == 17 {
            self.call(&[]);
            self.squeezed.push(self.st[..17].try_into().unwrap());
            self.pos = 0;
        }
        let w = self.st[self.pos];
        self.pos += 1;
        w
    }

    fn ext(&mut self) -> [u64; 5] {
        core::array::from_fn(|_| self.draw_word())
    }
}

/// `coins`, replayed natively over the `0x30` word duplex: returns `(ReplayOut, challenges)` where
/// `challenges` holds `eta`, `alpha`, fold `(alpha_j, beta_j)`, tail `r_j`, `pow`, and `queries`.
pub(super) fn replay(k: &Kat, params: &BinPcsParams) -> (ReplayOut, Vec<Vec<u64>>) {
    replay_with(k, params, Forge::None)
}

/// A forgery the replay makes consistently from there on.
#[derive(Clone, Copy, PartialEq)]
enum Forge {
    None,
    /// Flip bit 0 of the first descriptor word (`descriptor_words[0]`) in `A`.
    Const,
    /// Flip bit 0 of word 0 in squeezed block `k` in `O`.
    Block(usize),
}

fn replay_with(k: &Kat, params: &BinPcsParams, forge: Forge) -> (ReplayOut, Vec<Vec<u64>>) {
    let pf = BinPcsProof::from_bytes(&k.proof, params.digest_width()).expect("a proof");
    let mut d = match k.bound_state {
        Some(st) => WordDuplex::from_aligned(st),
        None => WordDuplex::new(&k.proto),
    };
    let mut out = Vec::new();
    if k.bound_state.is_none() {
        let mut desc_words: Vec<u64> = k.desc.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect();
        if forge == Forge::Const {
            desc_words[0] ^= 1;
        }
        d.absorb_words(&desc_words);
        d.absorb_word(k.claims.len() as u64);
        for (z, v) in &k.claims {
            d.absorb_le_bytes(z);
            d.absorb_le_bytes(v);
        }
        d.absorb_le_bytes(&k.root);
    }
    for s in &pf.lane_evals {
        d.absorb_exts(s);
    }
    out.push(d.ext().to_vec());
    out.push(d.ext().to_vec());
    let mut i = 0;
    for (s, &kf) in params.fold_schedule.iter().enumerate() {
        for _ in 0..kf {
            d.absorb_exts(&pf.sumcheck[i]);
            d.absorb_exts(&pf.fold_terms[i]);
            out.push(d.ext().to_vec());
            out.push(d.ext().to_vec());
            i += 1;
        }
        if s + 1 < params.fold_schedule.len() {
            d.absorb_le_bytes(&pf.inner_roots[s]);
        }
    }
    d.absorb_exts(&pf.final_coeffs);
    for _ in 0..params.final_vars {
        d.absorb_exts(&pf.sumcheck[i]);
        out.push(d.ext().to_vec());
        i += 1;
    }
    d.absorb_word(pf.pow_nonce);
    out.push(vec![d.draw_word()]);
    let bits = params.word_vars + params.log_inv_rate - params.fold_schedule[0];
    for _ in 0..params.queries {
        out.push(vec![if bits == 0 { 0 } else { d.draw_word() & ((1u64 << bits) - 1) }]);
    }
    if let Forge::Block(idx) = forge {
        d.squeezed[idx][0] ^= 1;
    }
    (ReplayOut { absorbed: d.absorbed, squeezed: d.squeezed }, out)
}

/// The model's coins for `name` (Lean `Dsig.Spine.BinPcsVerify.coins`), including `pow` word.
fn model_coins(name: &str) -> (Vec<Vec<u64>>, u64) {
    let mut out = Vec::new();
    let mut pow_word = 0u64;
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
            "r" => {
                out.push(nums[..5].to_vec());
                if !nums[5..].iter().all(|&x| x == 0) {
                    out.push(nums[5..].to_vec());
                }
            }
            "pow" => pow_word = nums[0],
            "q" => out.extend(nums.into_iter().map(|q| vec![q])),
            _ => panic!("{l}"),
        }
    }
    (out, pow_word)
}

/// The program's advice layout (`SemVmTranscript.encodeTxPlan`).
pub(super) struct TxPlan {
    pub(super) a_words: usize,
    pub(super) o_base: usize,
    pub(super) n_squeeze: usize,
    pub(super) q_w: usize,
    p_cell: usize,
    s_cell: usize,
    pub(super) k_cell: usize,
    pub(super) end_cell: usize,
    bits: usize,
    pub(super) nq: usize,
    pub(super) enc_tag: usize,
    pub(super) lanes: usize,
    /// Per lane, its 91-word row of the public table.
    table: Vec<Vec<u64>>,
    chals: Vec<(usize, usize, usize)>,
    squeeze_lanes: Vec<usize>,
}

pub(super) fn tx_plan(bytes: &[u8]) -> TxPlan {
    let w: Vec<u64> = bytes.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect();
    let h: Vec<usize> = w[..14].iter().map(|&x| x as usize).collect();
    let (lanes, width) = (h[12], h[13]);
    let table = (0..lanes).map(|u| w[14 + width * u..14 + width * (u + 1)].to_vec()).collect();
    let mut at = 14 + width * lanes;
    let nc = w[at] as usize;
    let chals = (0..nc)
        .map(|i| (w[at + 1 + 3 * i] as usize, w[at + 2 + 3 * i] as usize, w[at + 3 + 3 * i] as usize))
        .collect();
    at += 1 + 3 * nc;
    let ns = w[at] as usize;
    let squeeze_lanes = w[at + 1..at + 1 + ns].iter().map(|&x| x as usize).collect();
    TxPlan {
        a_words: h[0],
        o_base: h[1],
        n_squeeze: h[2],
        q_w: h[3],
        p_cell: h[4],
        s_cell: h[5],
        k_cell: h[6],
        end_cell: h[7],
        bits: h[8],
        nq: h[9],
        enc_tag: h[10],
        lanes,
        table,
        chals,
        squeeze_lanes,
    }
}

/// The query list's advice (`OpeningEncoding::Merged`): sampled `q`, position `p_i` in sorted
/// deduplicated list `s`, and witness index `r_j` with `q_{r_j} = s_j`.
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

/// The transcript arena: absorbed words `A`, squeezing outputs `O`, sampled `q`, and (for
/// `OpeningEncoding::Merged`) the sorted query list cells (`SemVmTranscript.TxArena`).
pub(super) fn arena(rep: &ReplayOut, plan: &TxPlan, qs: &Queries) -> Vec<u64> {
    assert!(rep.absorbed.len() <= plan.a_words, "absorbed words fit in aWords");
    assert_eq!(rep.squeezed.len(), plan.n_squeeze, "squeezed call count");
    let mut a = vec![0u64; 2 * plan.end_cell];
    a[..rep.absorbed.len()].copy_from_slice(&rep.absorbed);
    for (k, blk) in rep.squeezed.iter().enumerate() {
        a[plan.o_base + 18 * k..plan.o_base + 18 * k + 17].copy_from_slice(blk);
    }
    a[plan.q_w..plan.q_w + qs.q.len()].copy_from_slice(&qs.q);
    if plan.enc_tag == OpeningEncoding::Merged.descriptor_tag() as usize {
        for (i, &p) in qs.p.iter().enumerate() {
            a[2 * (plan.p_cell + i)] = p;
        }
        for (j, (&x, &r)) in qs.s.iter().zip(&qs.r).enumerate() {
            a[2 * (plan.s_cell + j)] = x;
            a[2 * (plan.s_cell + j) + 1] = r;
        }
        a[2 * plan.k_cell] = qs.s.len() as u64;
    }
    a
}

/// The query words of a replay's coins (its last `nq`), reduced to their bits.
pub(super) fn sampled(native: &[Vec<u64>], plan: &TxPlan) -> Vec<u64> {
    native[native.len() - plan.nq..].iter().map(|w| w[0] & ((1u64 << plan.bits) - 1)).collect()
}

/// The challenge words checked by the run (stored in `O` and verified equal to `SP.perm`'s output
/// by each squeezing lane).
fn run_coins(e: &SemExecution, plan: &TxPlan) -> Vec<Vec<u64>> {
    plan.chals
        .iter()
        .map(|&(sq, word, n)| {
            let off = plan.o_base + 18 * sq + word;
            e.arena_words[off..off + n].to_vec()
        })
        .collect()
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
    book: include_bytes!("../../panzk-zkvm/artifacts/sem_vm/tx_c13.sembook"),
    plan: include_bytes!("../../panzk-zkvm/artifacts/sem_vm/tx_c13.txplan"),
};
const C17: Shape = Shape {
    name: "c17",
    bits: 17,
    target: BinTarget::Classical128,
    book: include_bytes!("../../panzk-zkvm/artifacts/sem_vm/tx_c17.sembook"),
    plan: include_bytes!("../../panzk-zkvm/artifacts/sem_vm/tx_c17.txplan"),
};
const C22: Shape = Shape {
    name: "c22",
    bits: 22,
    target: BinTarget::Classical128,
    book: include_bytes!("../../panzk-zkvm/artifacts/sem_vm/tx_c22.sembook"),
    plan: include_bytes!("../../panzk-zkvm/artifacts/sem_vm/tx_c22.txplan"),
};

/// Run a shape's program on its honest opening; returns the program, execution, plan, arena,
/// model coins (without pow), model pow word, and query bit-width.
fn run_shape(sh: &Shape) -> (SemVmProgram, SemExecution, TxPlan, Vec<u64>, Vec<Vec<u64>>, u64, usize) {
    let k = kat(sh.name);
    let params = BinPcsParams::for_target(sh.bits, sh.target).unwrap();
    let desc_bytes: Vec<u8> = params.descriptor_words().into_iter().flat_map(u64::to_le_bytes).collect();
    assert_eq!(desc_bytes, k.desc, "{}: the row", sh.name);
    let (rep, native) = replay(&k, &params);
    let plan = tx_plan(sh.plan);
    let qs = queries(&sampled(&native, &plan));
    let (model, model_pow) = model_coins(sh.name);
    let qbits = params.word_vars + params.log_inv_rate - params.fold_schedule[0];
    let before_pow = 2 + 2 * params.total_folds() + params.final_vars;
    let mut native_no_pow = native;
    let got_pow = native_no_pow.remove(before_pow)[0];
    assert_eq!(got_pow, model_pow, "{}: native replay pow word matches Lean", sh.name);
    assert_eq!(native_no_pow, model, "{}: native replay draws the model's coins", sh.name);
    let prog = SemVmProgram::from_lean_book_bytes(sh.book).unwrap();
    let a = arena(&rep, &plan, &qs);
    let e = prog.execute(0, 0, 0, 1 << 30, [0; 4], a.clone()).unwrap();
    (prog, e, plan, a, model, model_pow, qbits)
}

/// The program's challenge words against the model's coins (pow word returned separately, query
/// words reduced to `qbits`).
fn program_coins(e: &SemExecution, plan: &TxPlan, qbits: usize, before_pow: usize) -> (Vec<Vec<u64>>, u64) {
    let mut ws = run_coins(e, plan);
    let pow = ws.remove(before_pow)[0];
    for w in ws.iter_mut().skip(before_pow) {
        w[0] &= (1u64 << qbits) - 1;
    }
    (ws, pow)
}

#[test]
fn transcript_program_draws_the_model_coins() {
    for sh in [&C13, &C17, &C22] {
        let (prog, e, plan, _, model, model_pow, qbits) = run_shape(sh);
        assert_eq!(e.statement.outcome, SemOutcome::Ok, "{}", sh.name);
        let params = BinPcsParams::for_target(sh.bits, sh.target).unwrap();
        let before_pow = 2 + 2 * params.total_folds() + params.final_vars;
        let (got, prog_pow) = program_coins(&e, &plan, qbits, before_pow);
        assert_eq!(got.len(), model.len(), "{}", sh.name);
        assert_eq!(got, model, "{}: the program's challenges are the model's coins", sh.name);
        assert_eq!(prog_pow, model_pow, "{}: the grinding word", sh.name);
        assert_eq!(e.activation_counts, vec![1, plan.lanes, plan.nq], "{}", sh.name);
        assert_eq!(plan.squeeze_lanes.len(), plan.n_squeeze);
        // The book's public table is the plan's templates.
        let tbl: Vec<Vec<u64>> = prog.regions[1]
            .effects
            .iter()
            .find_map(|x| match x {
                SemEffect::TableRead(p) => Some(p.rows().map(<[u64]>::to_vec).collect()),
                _ => None,
            })
            .unwrap();
        assert_eq!(tbl, plan.table, "{}", sh.name);
    }
}

/// The honest c13 run proves; and each of the lane's checks refuses a forgery that is consistent
/// everywhere else, which the program without that check runs to the end and proves:
/// a forged constant header word (`consts`), a template that agrees with it (table link),
/// a forged squeezed block (`block`), and a forged query word (`chal`).
#[test]
fn transcript_run_proves_and_each_check_refuses_its_forgery() {
    let (prog, e, plan, arena0, _, _, _) = run_shape(&C13);
    prove_verify(&prog, &e, "").unwrap();
    let k = kat("c13");
    let params = BinPcsParams::for_target(13, BinTarget::Classical128).unwrap();
    let (honest, native) = replay(&k, &params);
    let qs = queries(&sampled(&native, &plan));
    // 1. Constant header word: flip bit 0 of descriptor_words[0] in `A`, transcript consistent from there.
    let (forged, fnative) = replay_with(&k, &params, Forge::Const);
    let forged_arena = arena(&forged, &plan, &queries(&sampled(&fnative, &plan)));
    // 2. Squeezed block 3 word 0 flipped in `O` (arena mismatch against `SP.perm`).
    let (blk, bnative) = replay_with(&k, &params, Forge::Block(3));
    // 3. Sampled query word 5 flipped in the arena (its list entries following it).
    let mut q = qs.q.clone();
    q[5] ^= 1;
    let cases: [(&str, Vec<u64>, &[u8]); 3] = [
        ("consts", forged_arena.clone(), include_bytes!("../../panzk-zkvm/artifacts/sem_vm/tx_c13_nov.sembook")),
        ("block", arena(&blk, &plan, &queries(&sampled(&bnative, &plan))), include_bytes!("../../panzk-zkvm/artifacts/sem_vm/tx_c13_nob.sembook")),
        ("chal", arena(&honest, &plan, &queries(&q)), include_bytes!("../../panzk-zkvm/artifacts/sem_vm/tx_c13_noc.sembook")),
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
    // 4. A template that agrees with the forged descriptor word: `descriptor_words[0]` sits at
    // word index `1 (formatWord) + 1 (protoLen) + ceil(proto.len() / 8)` = 4 of lane 0;
    // its expected value `cv[4]` sits at template column `58 + 4 = 62`.
    let desc_w = 2 + k.proto.len().div_ceil(8);
    assert!(desc_w < 16);
    assert_eq!(honest.absorbed[desc_w] ^ forged.absorbed[desc_w], 1);
    TABLE_LIE.with(|l| l.set(Some((0, 58 + desc_w, 1))));
    let r = prog.execute(0, 0, 0, 1 << 30, [0; 4], forged_arena);
    TABLE_LIE.with(|l| l.set(None));
    let r = r.unwrap();
    assert_eq!(r.statement.outcome, SemOutcome::Ok, "the template agrees with the forged word");
    let err = prove_verify(&prog, &r, "").expect_err("a template that is not the table's is refused");
    assert!(err.contains("adjacent"), "{err}");
    prove_verify(&prog, &r, "table").expect("without the table link the forged template verifies");
}

/// The sorted query list is exactly the sampled set, strictly increasing: an entry dropped, one
/// added, a repeat, two swapped, and a position past the list's end each trap `qSrc`.
#[test]
fn transcript_query_list_is_the_sampled_set() {
    let (prog, _, plan, _, _, _, _) = run_shape(&C13);
    let params = BinPcsParams::for_target(13, BinTarget::Classical128).unwrap();
    let (rep, native) = replay(&kat("c13"), &params);
    let qs = queries(&sampled(&native, &plan));
    let run = |qs: &Queries| prog.execute(0, 0, 0, 1 << 30, [0; 4], arena(&rep, &plan, qs)).unwrap().statement.outcome;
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
/// `pow`) traps at the grinding call; the program without the challenge check runs it.
#[test]
fn transcript_refuses_the_pow_tampered_case() {
    let params = BinPcsParams::for_target(17, BinTarget::Classical128).unwrap();
    assert!(params.pow_bits > 0);
    let k = kat_case("c17", "nonce");
    let plan = tx_plan(C17.plan);
    let (rep, native) = replay(&k, &params);
    let before_pow = 2 + 2 * params.total_folds() + params.final_vars;
    assert_ne!(native[before_pow][0] % (1 << params.pow_bits), 0, "the tampered nonce misses the grinding target");
    let a = arena(&rep, &plan, &queries(&sampled(&native, &plan)));
    let prog = SemVmProgram::from_lean_book_bytes(C17.book).unwrap();
    assert_eq!(prog.execute(0, 0, 0, 1 << 30, [0; 4], a.clone()).unwrap().statement.outcome, SemOutcome::Trap);
    let weak = SemVmProgram::from_lean_book_bytes(include_bytes!("../../panzk-zkvm/artifacts/sem_vm/tx_c17_noc.sembook")).unwrap();
    assert_eq!(weak.execute(0, 0, 0, 1 << 30, [0; 4], a).unwrap().statement.outcome, SemOutcome::Ok, "without the check it runs");
    let honest = kat("c17");
    let (hr, hn) = replay(&honest, &params);
    assert_eq!(hn[before_pow][0] % (1 << params.pow_bits), 0);
    let ha = arena(&hr, &plan, &queries(&sampled(&hn, &plan)));
    assert_eq!(prog.execute(0, 0, 0, 1 << 30, [0; 4], ha).unwrap().statement.outcome, SemOutcome::Ok);
}

/// The absorbed proof words are bound: a proof with one lane value changed runs to the end and
/// draws other challenges from `eta` on; and a run whose absorbed word is changed in the arena
/// afterwards (its lanes keep the old one) is refused by the arena link.
#[test]
fn transcript_binds_the_absorbed_proof_words() {
    let (prog, e, plan, _, model, _, qbits) = run_shape(&C13);
    let params = BinPcsParams::for_target(13, BinTarget::Classical128).unwrap();
    let before_pow = 2 + 2 * params.total_folds() + params.final_vars;
    // Claim 0's lane 7, first byte (after the 8-byte `u64` claim count).
    let mut k = kat("c13");
    k.proof[8 + 40 * 7] ^= 1;
    let (rep, mut native) = replay(&k, &params);
    let expected_pow = native.remove(before_pow)[0];
    let r = prog.execute(0, 0, 0, 1 << 30, [0; 4], arena(&rep, &plan, &queries(&sampled(&native, &plan)))).unwrap();
    assert_eq!(r.statement.outcome, SemOutcome::Ok);
    let (got, got_pow) = program_coins(&r, &plan, qbits, before_pow);
    assert_eq!(got, native, "the program draws the changed proof's coins");
    assert_eq!(got_pow, expected_pow);
    assert_ne!(got[0], model[0], "eta moves");
    // The honest run with that absorbed word changed in its arena afterwards.
    let honest = replay(&kat("c13"), &params).0;
    let diff_word = honest.absorbed.iter().zip(&rep.absorbed).position(|(a, b)| a != b).unwrap();
    let mut e2 = e.clone();
    e2.arena_words[diff_word] ^= 1;
    let err = prove_verify(&prog, &e2, "").expect_err("the changed word is refused");
    assert!(err.contains("arena") || err.contains("Arena"), "{err}");
    prove_verify(&prog, &e2, "arena").expect("without the arena link the changed word verifies");
}

/// Counts for the transcript program at each known-answer shape (run with
/// `--features dsig-field/opcount -- --ignored --nocapture`).
#[test]
#[ignore]
fn transcript_measure() {
    use dsig_field::opcount::{OPS, snapshot};
    let delta = |b: [u64; OPS.len()]| {
        let a = snapshot();
        OPS.iter().zip(b.iter().zip(a)).map(|(op, (b, a))| format!("{op:?}={}", a - b)).collect::<Vec<_>>().join(" ")
    };
    for sh in [&C13, &C17, &C22] {
        let (prog, e, plan, _, _, _, _) = run_shape(sh);
        let table = prog.assemble_plain_table(&e, false).unwrap();
        let layout = &table.layout;
        println!("=== tx {} lanes {} squeezes {} queries {} arena_words {}", sh.name, plan.lanes, plan.n_squeeze, plan.nq, e.arena_words.len());
        println!("table logical 2^{} committed 2^{} data_bits {}", layout.bit_vars(), layout.committed_vars(), layout.committed_data_bits());
        for s in layout.segments() {
            println!("  seg {:<10} 2^{}", s.name, s.vars);
        }
        let t0 = std::time::Instant::now();
        let b = snapshot();
        let proof = prog.prove(&e, &SemProveOptions::new(SemBinPcsPolicy::new(BinTarget::Classical128, dsig_binfield::Destination::Offchain), [0x5a; 32])).unwrap();
        let tp = t0.elapsed().as_secs_f64() * 1e3;
        let ops_p = delta(b);
        let i = &proof.inner;
        let opt = |x: Option<Vec<u8>>| x.map_or(0, |v| v.len());
        println!(
            "proof {} B: opening {} regions {} arena_link {} exec_links {} adjacent {} perm {} aligned {} wiring {}",
            proof.to_bytes().len(),
            proof.opening.to_bytes().len(),
            i.regions.to_bytes().len(),
            opt(i.arena_link.as_ref().map(|x| x.to_bytes())),
            i.exec_links.iter().map(|x| x.to_bytes().len()).sum::<usize>(),
            opt(i.adjacent.as_ref().map(|x| x.to_bytes())),
            opt(i.perm.as_ref().map(|x| x.to_bytes())),
            opt(i.aligned.as_ref().map(|x| x.to_bytes())),
            i.wiring.to_bytes().len()
        );
        let t1 = std::time::Instant::now();
        let b = snapshot();
        prog.verify(&e.statement, &proof, &SemBinPcsPolicy::new(BinTarget::Classical128, dsig_binfield::Destination::Offchain)).unwrap();
        let tv = t1.elapsed().as_secs_f64() * 1e3;
        println!("prove ops: {ops_p}");
        println!("verify ops: {}", delta(b));
        println!("prove_ms {tp:.1} verify_ms {tv:.2}");
    }
}
