//! `w ∉ L(A)` for an NFA `A` without determinising it.
//!
//! **Certificate** (`Dsig.Automata.checkNfaUpperSubset`, sound by
//! `nfaUpperSubset_implies_absent`): state sets `start, rows[0], .., rows[|w|-1]` with
//! `init ⊆ start`, `step(prev, w_i) ⊆ rows[i]`, and no accepting state in the last set. Any
//! upper-closed over-approximation of the reachable sets is a valid certificate; the exact
//! reachable sets are the one [`synthesize`] returns.
//!
//! **Proof** ([`NfaAbsenceCircuit`]): the Lean generator `Dsig.Emit.Certs.compileNfaAbsenceDescriptor`
//! compiles this certificate for a fixed `A` into a `dsig-piop` descriptor with one row per letter
//! (`O(|w| · (|Q| + |Σ| + |E|))` constraint work, no `2^|Q|` subset table), loaded here under its
//! pin and proved with the HVZK `dsig-whir` backend. The word, the state sets, and the word length
//! (up to the padded row count) stay private.

use dsig_field::rng::XofRng;
use dsig_field::{Fp, Transcript};
use dsig_piop::{PiopDescriptor, PublicInputs, Witness, ZkPiopProof, ZkVerifyError, prove_zk, verify_zk};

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
    pub fn new(n: usize, sigma: usize, init: impl Fn(usize) -> bool, accept: impl Fn(usize) -> bool, edge: impl Fn(usize, usize, usize) -> bool) -> Self {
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
}

/// Mirrors `Dsig.Automata.checkNfaPath` (sound by `checkNfaPath_sound`): `path` is a run of
/// `|w| + 1` states from an initial to an accepting state.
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

/// Mirrors `Dsig.Automata.checkNfaUpperSubset` (`checkMasks`: `covers a.init start` and
/// `subsetRows a covers start w rows`).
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

/// Lean-emitted `nfa_absence_kth20.dsig.cbor` (`compileNfaAbsenceDescriptor (kthFromEndNfa 20) 6`).
pub const KTH20_CBOR: &[u8] = include_bytes!("../descriptors/nfa_absence_kth20.dsig.cbor");
pub const KTH20_PIN: &str = "9193f6b1efa83f6c3a34b442ada3cb0b21193e04889c9b6d7cb1af7760dda0e3";
/// Lean-emitted `nfa_absence_akia.dsig.cbor` (`compileNfaAbsenceDescriptor akiaNfa 7`).
pub const AKIA_CBOR: &[u8] = include_bytes!("../descriptors/nfa_absence_akia.dsig.cbor");
pub const AKIA_PIN: &str = "5589a77da1c95ef080dcd7a5b768501c99da38d47d2015fed0afc85854ad0330";

pub(crate) fn pin(hex: &str) -> [u8; 32] {
    core::array::from_fn(|i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).expect("hex pin"))
}

pub const PROTOCOL: &[u8] = b"dsig-certs/nfa-absence";

/// A pinned NFA-absence descriptor together with the automaton it was compiled from.
pub struct NfaAbsenceCircuit {
    desc: PiopDescriptor,
    nfa: Nfa,
    rows: usize,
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
        Self::load(KTH20_CBOR, KTH20_PIN, kth_from_end_nfa(20))
    }

    pub fn akia() -> Self {
        Self::load(AKIA_CBOR, AKIA_PIN, akia_nfa())
    }

    fn load(cbor: &[u8], pin_hex: &str, nfa: Nfa) -> Self {
        let desc = PiopDescriptor::from_canonical_dcbor(cbor, &pin(pin_hex)).expect("pinned descriptor");
        let (_, step) = desc.table("step").expect("step table");
        let rows = step.rows();
        let sel = (0..=nfa.sigma).all(|x| step.column(&format!("s{x}")).is_some());
        let states = (0..nfa.n).all(|q| step.column(&format!("c{q}")).is_some() && step.column(&format!("n{q}")).is_some());
        assert!(sel && states && step.columns().len() == 3 + nfa.sigma + 1 + 2 * nfa.n, "descriptor shape matches NFA");
        Self { desc, nfa, rows }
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

    /// The honest trace: exact reachable sets, padded with the identity letter. `None` when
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

    /// Fill the descriptor's committed columns from `tr` (which need not be honest).
    pub fn witness(&self, tr: &Trace) -> Witness<'_> {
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
        let (first, last) = (self.limbs(&tr.cur[0]), self.limbs(&tr.nxt[self.rows - 1]));
        for k in 0..first.len() {
            put("bnd", format!("limb{k}"), vec![Fp::new(first[k]), Fp::new(last[k])]);
        }
        w
    }

    /// HVZK proof that the prover knows a word of length `<= capacity` outside `L(A)`.
    pub fn prove(&self, tr: &Trace, rng: &mut XofRng) -> ZkPiopProof {
        let (proof, keccak) = prove_zk(&self.witness(tr), rng, &mut Transcript::new(PROTOCOL)).expect("complete witness");
        debug_assert!(keccak.is_empty());
        proof
    }

    pub fn verify(&self, proof: &ZkPiopProof) -> Result<(), ZkVerifyError> {
        verify_zk(&PublicInputs::new(&self.desc), proof, &mut Transcript::new(PROTOCOL)).map(|_| ())
    }
}
