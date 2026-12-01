//! `w ∉ L(A)` for an NFA `A` without determinising it, cryptographically bound to a hiding
//! width-16 `Poseidon2` commitment over `Fp61`.
//!
//! **Certificate** (`Dsig.Automata.checkNfaUpperSubset`, sound by
//! `nfaUpperSubset_implies_absent`): state sets `start, rows[0], .., rows[|w|-1]` with
//! `init ⊆ start`, `step(prev, w_i) ⊆ rows[i]`, and no accepting state in the last set. Any
//! upper-closed over-approximation of the reachable sets is a valid certificate; the exact
//! reachable sets are the one [`synthesize`] returns.
//!
//! **Bound Proof** ([`NfaAbsenceCircuit`]): the Lean generator
//! `Dsig.Emit.Certs.compileNfaAbsenceDescriptor` compiles both the subset-absence certificate and
//! an in-circuit width-16 `Poseidon2` commitment (`Dsig.Emit.Certs.nfaWordCommit`) to the private
//! word `w` blinded with 4 random `Fp61` salt limbs (`244` bits). The verifier checks the proof
//! against the public [`WordCommitment`] (`[Fp; 4]`), rejecting empty-word or alternate-word
//! forgeries while keeping the word, its length (up to [`NfaAbsenceCircuit::capacity`]), and the
//! NFA state sets zero-knowledge.

use crate::pinned;
use dsig_field::fp::P;
use dsig_field::rng::XofRng;
use dsig_field::{Fp, Transcript};
use dsig_piop::{PiopDescriptor, PublicInputs, Witness, ZkPiopProof, ZkVerifyError, prove_zk, verify_zk_closed};
use std::sync::OnceLock;

/// A 4-limb (`244`-bit) hiding + binding width-16 `Poseidon2` word commitment.
pub type WordCommitment = [Fp; 4];

/// Four blinding `Fp61` salt limbs (`244` bits of zero-knowledge hiding).
pub type WordSalt = [Fp; 4];

// --- Width-16 Poseidon2 over Fp61 (matches `Dsig.Emit.Guardrail.permuteNat` bit-for-bit) ---

const P2_WIDTH: usize = 16;
const P2_RATE: usize = 12;
const P2_RF_HALF: usize = 4;
const P2_RP: usize = 22;
const P2_SBOXES: usize = 2 * P2_RF_HALF * P2_WIDTH + P2_RP;

struct RoundConsts {
    ext_init: [[Fp; P2_WIDTH]; P2_RF_HALF],
    internal: [Fp; P2_RP],
    ext_term: [[Fp; P2_WIDTH]; P2_RF_HALF],
}

fn p2_consts() -> &'static RoundConsts {
    static RC: OnceLock<RoundConsts> = OnceLock::new();
    RC.get_or_init(|| {
        let mut rng = XofRng::from_seed(*b"dsig-dark-coord/poseidon2-rc-v2!");
        RoundConsts {
            ext_init: core::array::from_fn(|_| core::array::from_fn(|_| rng.fp())),
            internal: core::array::from_fn(|_| rng.fp()),
            ext_term: core::array::from_fn(|_| core::array::from_fn(|_| rng.fp())),
        }
    })
}

#[inline]
fn mds4(x: &mut [Fp; 4]) {
    let t0 = x[0] + x[1];
    let t1 = x[2] + x[3];
    let t2 = x[1] + x[1] + t1;
    let t3 = x[3] + x[3] + t0;
    let t4 = t1 + t1;
    let t4 = t4 + t4 + t3;
    let t5 = t0 + t0;
    let t5 = t5 + t5 + t2;
    let t6 = t3 + t5;
    let t7 = t2 + t4;
    x[0] = t6;
    x[1] = t5;
    x[2] = t7;
    x[3] = t4;
}

fn mat_external(s: &mut [Fp; P2_WIDTH]) {
    for chunk in s.chunks_exact_mut(4) {
        let mut b = [chunk[0], chunk[1], chunk[2], chunk[3]];
        mds4(&mut b);
        chunk.copy_from_slice(&b);
    }
    let sums: [Fp; 4] = core::array::from_fn(|j| s[j] + s[4 + j] + s[8 + j] + s[12 + j]);
    for i in 0..P2_WIDTH {
        s[i] += sums[i % 4];
    }
}

fn mat_internal(s: &mut [Fp; P2_WIDTH]) {
    let sum: Fp = s.iter().copied().sum();
    s[0] = sum - s[0] - s[0];
    for (i, slot) in s.iter_mut().enumerate().skip(1) {
        *slot = sum + *slot * Fp::new(1u64 << (i - 1));
    }
}

/// Width-16 `Poseidon2` permutation matching `Dsig.Emit.Guardrail.permuteNat`.
pub fn poseidon2_permute(s: &mut [Fp; P2_WIDTH]) {
    let rc = p2_consts();
    mat_external(s);
    for r in 0..P2_RF_HALF {
        for i in 0..P2_WIDTH {
            let x = s[i] + rc.ext_init[r][i];
            s[i] = x * x * x;
        }
        mat_external(s);
    }
    for r in 0..P2_RP {
        let x = s[0] + rc.internal[r];
        s[0] = x * x * x;
        mat_internal(s);
    }
    for r in 0..P2_RF_HALF {
        for i in 0..P2_WIDTH {
            let x = s[i] + rc.ext_term[r][i];
            s[i] = x * x * x;
        }
        mat_external(s);
    }
}

fn poseidon2_permute_traced(s: &mut [Fp; P2_WIDTH], sboxes: &mut Vec<Fp>) {
    let rc = p2_consts();
    mat_external(s);
    for r in 0..P2_RF_HALF {
        for i in 0..P2_WIDTH {
            let x = s[i] + rc.ext_init[r][i];
            s[i] = x * x * x;
            sboxes.push(s[i]);
        }
        mat_external(s);
    }
    for r in 0..P2_RP {
        let x = s[0] + rc.internal[r];
        s[0] = x * x * x;
        sboxes.push(s[0]);
        mat_internal(s);
    }
    for r in 0..P2_RF_HALF {
        for i in 0..P2_WIDTH {
            let x = s[i] + rc.ext_term[r][i];
            s[i] = x * x * x;
            sboxes.push(s[i]);
        }
        mat_external(s);
    }
}

/// 12-to-4 compression matching `Dsig.Emit.Certs.poseidon2Compress`.
pub fn poseidon2_compress(ins: &[Fp; P2_RATE]) -> WordCommitment {
    let mut s = [Fp::ZERO; P2_WIDTH];
    s[..P2_RATE].copy_from_slice(ins);
    poseidon2_permute(&mut s);
    [s[0], s[1], s[2], s[3]]
}

fn sbox_columns() -> &'static [String] {
    static COLS: OnceLock<Vec<String>> = OnceLock::new();
    COLS.get_or_init(|| {
        let mut names = Vec::with_capacity(P2_SBOXES);
        for r in 0..P2_RF_HALF {
            for i in 0..P2_WIDTH {
                names.push(format!("f{r}_{i}"));
            }
        }
        for r in 0..P2_RP {
            names.push(format!("p{r}"));
        }
        for r in 0..P2_RF_HALF {
            for i in 0..P2_WIDTH {
                names.push(format!("g{r}_{i}"));
            }
        }
        names
    })
}

/// Mirrors `Dsig.Emit.Certs.nfaChunkWidth`.
pub fn chunk_width(sigma: usize) -> usize {
    let base = (sigma as u128) + 1;
    let fits = |k: u32| base.checked_pow(k).is_some_and(|v| v < P as u128);
    if fits(16) {
        16
    } else if fits(8) {
        8
    } else if fits(4) {
        4
    } else if fits(2) {
        2
    } else {
        1
    }
}

/// Mirrors `Dsig.Emit.Certs.nfaChunkSize`.
pub fn chunk_size(sigma: usize, rows: usize) -> usize {
    rows.min(chunk_width(sigma))
}

/// A state set over `n` states.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct StateSet {
    words: Vec<u64>,
    n: usize,
}

impl StateSet {
    pub fn empty(n: usize) -> Self {
        Self { words: vec![0; n.div_ceil(64).max(1)], n }
    }

    pub fn len_states(&self) -> usize {
        self.n
    }

    pub fn contains(&self, q: usize) -> bool {
        q < self.n && (self.words[q / 64] >> (q % 64)) & 1 == 1
    }

    pub fn insert(&mut self, q: usize) {
        assert!(q < self.n, "state out of range");
        self.words[q / 64] |= 1 << (q % 64);
    }

    pub fn remove(&mut self, q: usize) {
        if q < self.n {
            self.words[q / 64] &= !(1 << (q % 64));
        }
    }

    pub fn is_subset(&self, other: &Self) -> bool {
        self.n == other.n && self.words.iter().zip(&other.words).all(|(a, b)| a & !b == 0)
    }

    pub fn iter(&self) -> impl Iterator<Item = usize> + '_ {
        (0..self.n).filter(|&q| self.contains(q))
    }
}

/// An NFA over `Fin σ` with `n` states (`Dsig.Automata.Nfa (Fin σ) n`).
#[derive(Clone, Debug)]
pub struct Nfa {
    n: usize,
    sigma: usize,
    init: StateSet,
    accept: StateSet,
    /// `succ[q][x]` = `{ r | edge q x r }`.
    succ: Vec<Vec<Vec<usize>>>,
}

impl Nfa {
    pub fn new(
        n: usize,
        sigma: usize,
        init: impl Fn(usize) -> bool,
        accept: impl Fn(usize) -> bool,
        edge: impl Fn(usize, usize, usize) -> bool,
    ) -> Self {
        let mut i = StateSet::empty(n);
        let mut a = StateSet::empty(n);
        for q in 0..n {
            if init(q) {
                i.insert(q);
            }
            if accept(q) {
                a.insert(q);
            }
        }
        let succ = (0..n).map(|q| (0..sigma).map(|x| (0..n).filter(|&r| edge(q, x, r)).collect()).collect()).collect();
        Self { n, sigma, init: i, accept: a, succ }
    }

    pub fn num_states(&self) -> usize {
        self.n
    }

    pub fn alphabet(&self) -> usize {
        self.sigma
    }

    pub fn init(&self) -> &StateSet {
        &self.init
    }

    pub fn accept(&self) -> &StateSet {
        &self.accept
    }

    pub fn edge(&self, q: usize, x: usize, r: usize) -> bool {
        self.succ[q][x].contains(&r)
    }

    pub fn num_edges(&self) -> usize {
        self.succ.iter().flatten().map(Vec::len).sum()
    }

    /// `Dsig.Automata.stepSet`.
    pub fn step_set(&self, s: &StateSet, x: usize) -> StateSet {
        let mut out = StateSet::empty(self.n);
        for q in s.iter() {
            for &r in &self.succ[q][x] {
                out.insert(r);
            }
        }
        out
    }

    /// `Nfa.Lang`, decided by on-the-fly subset simulation.
    pub fn accepts(&self, w: &[usize]) -> bool {
        let last = w.iter().fold(self.init.clone(), |s, &x| self.step_set(&s, x));
        last.iter().any(|q| self.accept.contains(q))
    }

    /// Number of reachable states of the subset-construction DFA, or `None` past `limit`.
    pub fn determinized_size(&self, limit: usize) -> Option<usize> {
        let mut seen = std::collections::HashSet::new();
        let mut stack = vec![self.init.clone()];
        seen.insert(self.init.clone());
        while let Some(s) = stack.pop() {
            for x in 0..self.sigma {
                let t = self.step_set(&s, x);
                if seen.insert(t.clone()) {
                    if seen.len() > limit {
                        return None;
                    }
                    stack.push(t);
                }
            }
        }
        Some(seen.len())
    }

    /// The `dsig-emit nfa` spec of this automaton (`Dsig.Emit.Certs.parseNfaSpec`).
    pub fn to_spec(&self, log_rows: usize) -> String {
        let mut s = String::from("nfa v1\n");
        s.push_str(&std::format!("states {}\nalphabet {}\nlog_rows {log_rows}\n", self.n, self.sigma));
        let list = |set: &StateSet| set.iter().map(|q| q.to_string()).collect::<Vec<_>>().join(" ");
        if self.init.iter().next().is_some() {
            s.push_str(&std::format!("init {}\n", list(&self.init)));
        }
        if self.accept.iter().next().is_some() {
            s.push_str(&std::format!("accept {}\n", list(&self.accept)));
        }
        for q in 0..self.n {
            for x in 0..self.sigma {
                for &r in &self.succ[q][x] {
                    s.push_str(&std::format!("edge {q} {x} {r}\n"));
                }
            }
        }
        s
    }
}

/// Mirrors `Dsig.Automata.checkNfaPath` (sound by `checkNfaPath_sound`).
pub fn check_nfa_path(a: &Nfa, w: &[usize], path: &[usize]) -> bool {
    let Some((&q0, rest)) = path.split_first() else { return false };
    if q0 >= a.n || !a.init.contains(q0) || rest.len() != w.len() || w.iter().any(|&x| x >= a.sigma) {
        return false;
    }
    let mut q = q0;
    for (&x, &r) in w.iter().zip(rest) {
        if r >= a.n || !a.edge(q, x, r) {
            return false;
        }
        q = r;
    }
    a.accept.contains(q)
}

/// Mirrors `Dsig.Automata.checkNfaUpperSubset`.
pub fn check_nfa_upper_subset(a: &Nfa, w: &[usize], start: &StateSet, rows: &[StateSet]) -> bool {
    if start.n != a.n || rows.iter().any(|r| r.n != a.n) || w.iter().any(|&x| x >= a.sigma) {
        return false;
    }
    if !a.init.is_subset(start) || w.len() != rows.len() {
        return false;
    }
    let mut s = start;
    for (x, t) in w.iter().zip(rows) {
        if !a.step_set(s, *x).is_subset(t) {
            return false;
        }
        s = t;
    }
    s.iter().all(|q| !a.accept.contains(q))
}

/// The exact reachable-set certificate, or `None` when `w ∈ L(A)`.
pub fn synthesize(a: &Nfa, w: &[usize]) -> Option<(StateSet, Vec<StateSet>)> {
    let start = a.init.clone();
    let mut rows = Vec::with_capacity(w.len());
    let mut s = start.clone();
    for &x in w {
        s = a.step_set(&s, x);
        rows.push(s.clone());
    }
    check_nfa_upper_subset(a, w, &start, &rows).then_some((start, rows))
}

/// `Dsig.Emit.Certs.kthFromEndNfa k`: `(a|b)* a (a|b)^k` over `{a = 0, b = 1}`.
pub fn kth_from_end_nfa(k: usize) -> Nfa {
    Nfa::new(
        k + 2,
        2,
        |q| q == 0,
        |q| q == k + 1,
        |q, x, r| (q == 0 && r == 0) || (q == 0 && x == 0 && r == 1) || (1 <= q && q <= k && r == q + 1),
    )
}

/// `Dsig.Emit.Certs.akiaNfa`: `AKIA` followed by at least four key characters, anywhere.
pub fn akia_nfa() -> Nfa {
    Nfa::new(
        9,
        5,
        |q| q == 0,
        |q| q == 8,
        |q, x, r| {
            let key_char = x <= 3;
            (q == 0 && r == 0)
                || (q == 0 && x == 0 && r == 1)
                || (q == 1 && x == 1 && r == 2)
                || (q == 2 && x == 2 && r == 3)
                || (q == 3 && x == 0 && r == 4)
                || ((4..=7).contains(&q) && key_char && r == q + 1)
                || (q == 8 && r == 8)
        },
    )
}

/// The byte classes of [`akia_nfa`]: `A`, `K`, `I`, other `[A-Z0-9]`, anything else.
pub fn akia_class(b: u8) -> usize {
    match b {
        b'A' => 0,
        b'K' => 1,
        b'I' => 2,
        b'B'..=b'Z' | b'0'..=b'9' => 3,
        _ => 4,
    }
}

pub const LIMB_BITS: usize = 30;

pub const PROTOCOL: &[u8] = b"dsig-certs/nfa-absence";

/// A pinned NFA-absence descriptor together with the automaton it was compiled from.
pub struct NfaAbsenceCircuit {
    desc: PiopDescriptor,
    nfa: Nfa,
    rows: usize,
    chunk_sz: usize,
    num_limbs: usize,
    num_blocks: usize,
    perm_rows: usize,
}

/// The state-set rows a prover commits: `cur[i]`, `nxt[i]` for every padded row.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Trace {
    /// Letter per row; `σ` is the padding letter.
    pub sym: Vec<usize>,
    pub cur: Vec<StateSet>,
    pub nxt: Vec<StateSet>,
}

impl NfaAbsenceCircuit {
    pub fn kth20() -> Self {
        Self::load(pinned::Pinned::NfaAbsenceKth20.load(), kth_from_end_nfa(20))
    }

    pub fn akia() -> Self {
        Self::load(pinned::Pinned::NfaAbsenceAkia.load(), akia_nfa())
    }

    /// A descriptor emitted by `dsig-emit nfa SPEC OUT` from `nfa.to_spec(..)`, loaded under the
    /// pin `dsig-emit` printed. Fails if the bytes do not match the pin.
    pub fn from_user(cbor: &[u8], pin: &[u8; 32], nfa: Nfa) -> Result<Self, dsig_piop::DescriptorError> {
        Ok(Self::load(pinned::load_user(cbor, pin)?, nfa))
    }

    fn load(desc: PiopDescriptor, nfa: Nfa) -> Self {
        let (_, step) = desc.table("step").expect("step table");
        let (_, perm) = desc.table("perm").expect("perm table");
        let rows = step.rows();
        let perm_rows = perm.rows();
        let chunk_sz = chunk_size(nfa.sigma, rows);
        let num_limbs = rows / chunk_sz;
        let num_blocks = num_limbs.div_ceil(8);
        let sel = (0..=nfa.sigma).all(|x| step.column(&format!("s{x}")).is_some());
        let states = (0..nfa.n).all(|q| step.column(&format!("c{q}")).is_some() && step.column(&format!("n{q}")).is_some());
        assert!(sel && states && step.columns().len() == 7 + (nfa.sigma + 1) + 2 * nfa.n + 3, "descriptor shape matches NFA");
        assert!(perm_rows >= num_blocks && (0..4).all(|k| perm.column(&format!("h{k}")).is_some()), "perm table shape matches");
        Self { desc, nfa, rows, chunk_sz, num_limbs, num_blocks, perm_rows }
    }

    pub fn nfa(&self) -> &Nfa {
        &self.nfa
    }

    pub fn descriptor(&self) -> &PiopDescriptor {
        &self.desc
    }

    /// Maximum word length (padded row count).
    pub fn capacity(&self) -> usize {
        self.rows
    }

    /// Mirrors `Dsig.Emit.Certs.packWordLimbs`: Horner base-`(σ + 1)` packed field limbs of `w`
    /// (`x + 1` for real letters, `0` for trailing padding).
    pub fn pack_word_limbs(&self, w: &[usize]) -> Vec<Fp> {
        assert!(w.len() <= self.rows, "word length {} exceeds capacity {}", w.len(), self.rows);
        assert!(w.iter().all(|&x| x < self.nfa.sigma), "symbol out of range");
        let base = Fp::new((self.nfa.sigma + 1) as u64);
        (0..self.num_limbs)
            .map(|j| {
                let mut acc = Fp::ZERO;
                for o in 0..self.chunk_sz {
                    let r = j * self.chunk_sz + o;
                    let code = w.get(r).map_or(0, |&x| (x + 1) as u64);
                    acc = acc * base + Fp::new(code);
                }
                acc
            })
            .collect()
    }

    /// Mirrors `Dsig.Emit.Certs.nfaWordCommit` bit-for-bit: hiding + binding width-16 `Poseidon2`
    /// commitment to `w` blinded with 4 random `Fp61` `salt` limbs (`244` bits).
    pub fn commit_word(&self, w: &[usize], salt: &WordSalt) -> WordCommitment {
        let limbs = self.pack_word_limbs(w);
        let mut chain = *salt;
        for b in 0..self.num_blocks {
            let mut ins = [Fp::ZERO; P2_RATE];
            for lane in 0..8 {
                if let Some(&v) = limbs.get(8 * b + lane) {
                    ins[lane] = v;
                }
            }
            ins[8..12].copy_from_slice(&chain);
            chain = poseidon2_compress(&ins);
        }
        chain
    }

    /// The honest trace: exact reachable sets, padded with trailing identity letters. `None` when
    /// `w ∈ L(A)`, a letter is out of range, or `w` is longer than [`Self::capacity`].
    pub fn trace(&self, w: &[usize]) -> Option<Trace> {
        if w.len() > self.rows || w.iter().any(|&x| x >= self.nfa.sigma) || self.nfa.accepts(w) {
            return None;
        }
        let pad = self.nfa.sigma;
        let sym: Vec<usize> = (0..self.rows).map(|i| w.get(i).copied().unwrap_or(pad)).collect();
        let mut cur = Vec::with_capacity(self.rows);
        let mut nxt = Vec::with_capacity(self.rows);
        let mut s = self.nfa.init.clone();
        for &x in &sym {
            let t = if x == pad { s.clone() } else { self.nfa.step_set(&s, x) };
            cur.push(s);
            nxt.push(t.clone());
            s = t;
        }
        Some(Trace { sym, cur, nxt })
    }

    fn limbs(&self, s: &StateSet) -> Vec<u64> {
        let count = self.nfa.n.div_ceil(LIMB_BITS).max(1);
        (0..count)
            .map(|k| (0..LIMB_BITS).filter(|j| s.contains(LIMB_BITS * k + j)).map(|j| 1u64 << j).sum())
            .collect()
    }

    fn trace_acc_and_perm(&self, tr: &Trace, salt: &WordSalt) -> (Vec<Fp>, Vec<Fp>, Vec<[Fp; P2_RATE]>, WordCommitment) {
        let base = Fp::new((self.nfa.sigma + 1) as u64);
        let mut acc_in = Vec::with_capacity(self.rows);
        let mut acc_out = Vec::with_capacity(self.rows);
        let mut prev = Fp::ZERO;
        for r in 0..self.rows {
            acc_in.push(prev);
            let sym_val = if tr.sym[r] < self.nfa.sigma { Fp::new((tr.sym[r] + 1) as u64) } else { Fp::ZERO };
            let cur = if r % self.chunk_sz == 0 { sym_val } else { prev * base + sym_val };
            acc_out.push(cur);
            prev = cur;
        }
        let mut perm_inputs = vec![[Fp::ZERO; P2_RATE]; self.perm_rows];
        let mut chain = *salt;
        for b in 0..self.num_blocks {
            let mut ins = [Fp::ZERO; P2_RATE];
            for lane in 0..8 {
                let j = 8 * b + lane;
                if j < self.num_limbs {
                    ins[lane] = acc_out[j * self.chunk_sz + (self.chunk_sz - 1)];
                }
            }
            ins[8..12].copy_from_slice(&chain);
            perm_inputs[b] = ins;
            chain = poseidon2_compress(&ins);
        }
        (acc_in, acc_out, perm_inputs, chain)
    }

    fn public_commit_cols(&self, commitment: &WordCommitment) -> [Vec<Fp>; 4] {
        core::array::from_fn(|k| {
            let mut col = vec![Fp::ZERO; self.perm_rows];
            col[self.num_blocks - 1] = commitment[k];
            col
        })
    }

    /// Fill every public and committed column from `tr`, `salt`, and claimed `commitment`
    /// (which need not be honest).
    pub fn witness(&self, tr: &Trace, salt: &WordSalt, commitment: &WordCommitment) -> Witness<'_> {
        let mut w = Witness::new(&self.desc);
        let col = |f: &dyn Fn(usize) -> bool| -> Vec<Fp> { (0..self.rows).map(|i| Fp::new(f(i) as u64)).collect() };
        let mut put = |table: &str, name: String, v: Vec<Fp>| w.set(table, &name, v).expect("column");
        for x in 0..=self.nfa.sigma {
            put("step", format!("s{x}"), col(&|i| tr.sym[i] == x));
        }
        for q in 0..self.nfa.n {
            put("step", format!("c{q}"), col(&|i| tr.cur[i].contains(q)));
            put("step", format!("n{q}"), col(&|i| tr.nxt[i].contains(q)));
        }
        let pad = self.nfa.sigma;
        let prev_pad: Vec<Fp> =
            (0..self.rows).map(|r| if r == 0 { Fp::ZERO } else { Fp::from(tr.sym[r - 1] == pad) }).collect();
        let (acc_in, acc_out, perm_inputs, _) = self.trace_acc_and_perm(tr, salt);
        put("step", "prev_pad".into(), prev_pad);
        put("step", "acc_in".into(), acc_in);
        put("step", "acc_out".into(), acc_out.clone());

        let (first, last) = (self.limbs(&tr.cur[0]), self.limbs(&tr.nxt[self.rows - 1]));
        for k in 0..first.len() {
            put("bnd", format!("limb{k}"), vec![Fp::new(first[k]), Fp::new(last[k])]);
        }
        put("bnd", "bnd_pad".into(), vec![Fp::ZERO, Fp::from(tr.sym[self.rows - 1] == pad)]);
        put("bnd", "bnd_acc".into(), vec![Fp::ZERO, acc_out[self.rows - 1]]);

        for (k, hcol) in self.public_commit_cols(commitment).into_iter().enumerate() {
            put("perm", format!("h{k}"), hcol);
        }
        for i in 0..P2_RATE {
            put("perm", format!("in_{i}"), perm_inputs.iter().map(|row| row[i]).collect());
        }
        let mut sboxes: Vec<Vec<Fp>> = (0..P2_SBOXES).map(|_| Vec::with_capacity(self.perm_rows)).collect();
        let mut trace = Vec::with_capacity(P2_SBOXES);
        for row in &perm_inputs {
            let mut s = [Fp::ZERO; P2_WIDTH];
            s[..P2_RATE].copy_from_slice(row);
            trace.clear();
            poseidon2_permute_traced(&mut s, &mut trace);
            for (scol, &v) in sboxes.iter_mut().zip(&trace) {
                scol.push(v);
            }
        }
        for (name, scol) in sbox_columns().iter().zip(sboxes) {
            put("perm", name.clone(), scol);
        }
        w
    }

    /// HVZK proof binding `tr`'s private word (blinded with `salt`) to the returned
    /// [`WordCommitment`] and proving that word is outside `L(A)`.
    pub fn prove(&self, tr: &Trace, salt: &WordSalt, rng: &mut XofRng) -> (WordCommitment, ZkPiopProof) {
        let (_, _, _, commitment) = self.trace_acc_and_perm(tr, salt);
        let proof = self.prove_against(tr, salt, &commitment, rng);
        (commitment, proof)
    }

    /// Prove `tr` against an explicit `commitment` (used to test forgery rejection when
    /// `commitment` does not match `tr`).
    pub fn prove_against(
        &self,
        tr: &Trace,
        salt: &WordSalt,
        commitment: &WordCommitment,
        rng: &mut XofRng,
    ) -> ZkPiopProof {
        let (proof, keccak) =
            prove_zk(&self.witness(tr, salt, commitment), rng, &mut Transcript::new(PROTOCOL)).expect("complete witness");
        debug_assert!(keccak.is_empty());
        proof
    }

    /// Verify that `proof` certifies `w ∉ L(A)` for the word committed in `commitment`.
    pub fn verify(&self, commitment: &WordCommitment, proof: &ZkPiopProof) -> Result<(), ZkVerifyError> {
        let mut public = PublicInputs::new(&self.desc);
        for (k, hcol) in self.public_commit_cols(commitment).into_iter().enumerate() {
            public.set("perm", &format!("h{k}"), hcol).map_err(ZkVerifyError::PublicInputs)?;
        }
        verify_zk_closed(&public, proof, &mut Transcript::new(PROTOCOL))
    }
}

fn akia_circuit() -> &'static NfaAbsenceCircuit {
    static AKIA: OnceLock<NfaAbsenceCircuit> = OnceLock::new();
    AKIA.get_or_init(NfaAbsenceCircuit::akia)
}

/// Commit raw payload bytes (`<= 128` bytes) under [`NfaAbsenceCircuit::akia`]'s 5-class alphabet.
pub fn commit_akia_bytes(bytes: &[u8], salt: &WordSalt) -> WordCommitment {
    let w: Vec<usize> = bytes.iter().map(|&b| akia_class(b)).collect();
    akia_circuit().commit_word(&w, salt)
}

/// Prove that raw payload bytes (`<= 128` bytes) contain no `AKIA[A-Z0-9]{4}` access key pattern,
/// returning `(commitment, proof)` bound to `bytes` under `salt`, or `None` if a key matches or
/// `bytes.len() > 128`.
pub fn prove_akia_absent(bytes: &[u8], salt: &WordSalt, rng: &mut XofRng) -> Option<(WordCommitment, ZkPiopProof)> {
    let c = akia_circuit();
    let w: Vec<usize> = bytes.iter().map(|&b| akia_class(b)).collect();
    let tr = c.trace(&w)?;
    Some(c.prove(&tr, salt, rng))
}

/// Verify an AKIA absence proof against its public [`WordCommitment`].
pub fn verify_akia_absent(commitment: &WordCommitment, proof: &ZkPiopProof) -> Result<(), ZkVerifyError> {
    akia_circuit().verify(commitment, proof)
}
