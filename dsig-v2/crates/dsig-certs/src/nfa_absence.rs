//! `w ∉ L(A)` for an NFA `A` without determinising it, for a word the verifier knows only by a
//! hiding `TurboSHAKE256` commitment.
//!
//! **Certificate** (`Dsig.Automata.checkNfaUpperSubset`, sound by
//! `nfaUpperSubset_implies_absent`): state sets `start, rows[0], .., rows[|w|-1]` with
//! `init ⊆ start`, `step(prev, w_i) ⊆ rows[i]`, and no accepting state in the last set. Any
//! upper-closed over-approximation of the reachable sets is a valid certificate; the exact
//! reachable sets are the one [`synthesize`] returns.
//!
//! **Bound proof** ([`NfaAbsenceCircuit`]): the Lean circuit `Dsig.Emit.NfaSlab.nfaAbsenceCircuit`
//! checks the certificate, 64 positions a row, and opens the public [`WordCommitment`]
//! (`Dsig.Emit.NfaSlab.wordCommit`) to the same private word in-circuit. A satisfying trace holds a
//! word that opens the commitment and is not in the language (`nfaAbsence_sound`); for a commitment
//! whose opening is known, that word is it, or two hashed blocks collide (`nfaAbsence_opened`). The
//! proof hides the word, its length (up to [`NfaAbsenceCircuit::capacity`]), the salt and the state
//! sets.

use crate::pinned;
use dsig_binfield::{BinZkProfile, Destination};
use dsig_field::rng::XofRng;
use dsig_slab::slab_circuit::{LoadedSlabCircuit, SlabCircuitError, SlabCircuitProof, prove_slab_circuit, verify_slab_circuit};
use dsig_slab::turboshake_block::{self, SLOT_WORDS};
use std::sync::OnceLock;

/// The commitment to a word: 32 bytes, as little-endian words.
pub type WordCommitment = [u64; 4];

/// The 256 bits that hide a committed word.
pub type WordSalt = [u64; 4];

/// A proof that a committed word is outside a language.
pub type NfaAbsenceProof = SlabCircuitProof;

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

    /// The subset-construction automaton over bytes, each byte read as the letter `class` gives
    /// it, or `None` past `limit` states.
    pub fn byte_dfa(&self, class: impl Fn(u8) -> usize, limit: usize) -> Option<ByteDfa> {
        let class: [usize; 256] = core::array::from_fn(|b| class(b as u8));
        let mut sets = vec![self.init.clone()];
        let mut next: Vec<[u32; 256]> = Vec::new();
        while let Some(s) = sets.get(next.len()).cloned() {
            let mut by_letter = Vec::with_capacity(self.sigma);
            for x in 0..self.sigma {
                let t = self.step_set(&s, x);
                let id = sets.iter().position(|u| *u == t).unwrap_or_else(|| {
                    sets.push(t);
                    sets.len() - 1
                });
                by_letter.push(id as u32);
            }
            if sets.len() > limit {
                return None;
            }
            next.push(core::array::from_fn(|b| by_letter[class[b]]));
        }
        let accept = sets.iter().map(|s| s.iter().any(|q| self.accept.contains(q))).collect();
        Some(ByteDfa { next, accept })
    }

    /// The `dsig-emit nfa` spec of this automaton (`Dsig.Emit.NfaSlab.parseNfaSpec`), for words of at
    /// most `2^log_rows` letters (`log_rows` at least 6).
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

/// A deterministic byte automaton ([`Nfa::byte_dfa`]): one table lookup per byte.
#[derive(Clone, Debug)]
pub struct ByteDfa {
    next: Vec<[u32; 256]>,
    accept: Vec<bool>,
}

impl ByteDfa {
    pub fn num_states(&self) -> usize {
        self.next.len()
    }

    pub fn accepts(&self, bytes: &[u8]) -> bool {
        let last = bytes.iter().fold(0usize, |q, &b| self.next[q][b as usize] as usize);
        self.accept[last]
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

/// `Dsig.Emit.NfaSlab.kthFromEndNfa k`: `(a|b)* a (a|b)^k` over `{a = 0, b = 1}`.
pub fn kth_from_end_nfa(k: usize) -> Nfa {
    Nfa::new(
        k + 2,
        2,
        |q| q == 0,
        |q| q == k + 1,
        |q, x, r| (q == 0 && r == 0) || (q == 0 && x == 0 && r == 1) || (1 <= q && q <= k && r == q + 1),
    )
}

/// `Dsig.Emit.NfaSlab.akiaNfa`: `AKIA` followed by at least four key characters, anywhere.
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

/// `Dsig.Emit.NfaSlab.wordTag`.
const WORD_TAG: &[u8] = b"NFAW/v1";
/// Letter words of one hash block (`Dsig.Emit.NfaSlab.chunk`).
const CHUNK: usize = 12;
/// What a proof is bound to besides its circuit and commitment.
const CONTEXT: &[u8] = b"dsig-certs/nfa-absence/v2";

/// Why [`NfaAbsenceCircuit::from_user`] refuses a circuit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NfaCircuitError {
    /// The bytes do not have the pinned digest.
    Pin,
    /// No word capacity gives this automaton a circuit of this size.
    Shape,
    Circuit(SlabCircuitError),
}

/// A pinned NFA-absence circuit together with the automaton it was compiled from.
pub struct NfaAbsenceCircuit {
    circuit: LoadedSlabCircuit,
    nfa: Nfa,
    /// Words of 64 positions.
    lanes: usize,
}

/// A word and the state sets a prover commits: `sets[i]` before position `i`, and one more after
/// the last.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Trace {
    /// The letter of each position; `σ` where there is none.
    pub sym: Vec<usize>,
    pub sets: Vec<StateSet>,
}

/// Words before each part of the trace (`Dsig.Emit.NfaSlab.{letterIdx, setIdx, moveIdx, slotIdx}`).
struct Layout {
    sets: usize,
    moves: usize,
    slots: usize,
    blocks: usize,
}

impl Layout {
    fn new(nfa: &Nfa, lanes: usize) -> Self {
        let sets = 4 + nfa.sigma * lanes;
        let moves = sets + nfa.n * (lanes + 1);
        Self { sets, moves, slots: moves + nfa.n * (nfa.sigma + 1) * lanes, blocks: (nfa.sigma * lanes).div_ceil(CHUNK) }
    }

    fn words(&self) -> usize {
        self.slots + self.blocks * SLOT_WORDS
    }
}

impl NfaAbsenceCircuit {
    pub fn kth20() -> Self {
        Self::load(pinned::NFA_ABSENCE_KTH20, kth_from_end_nfa(20)).expect("the Lean circuit of this automaton")
    }

    pub fn akia() -> Self {
        Self::load(pinned::NFA_ABSENCE_AKIA, akia_nfa()).expect("the Lean circuit of this automaton")
    }

    /// A circuit emitted by `dsig-emit nfa SPEC OUT` from `nfa.to_spec(..)`, loaded under the pin
    /// `dsig-emit` printed.
    pub fn from_user(slbc: &[u8], pin: &[u8; 50], nfa: Nfa) -> Result<Self, NfaCircuitError> {
        let loaded = Self::load(slbc, nfa)?;
        if loaded.circuit.digest50() != pin { Err(NfaCircuitError::Pin) } else { Ok(loaded) }
    }

    fn load(slbc: &[u8], nfa: Nfa) -> Result<Self, NfaCircuitError> {
        let circuit = LoadedSlabCircuit::from_slbc_bytes(slbc).map_err(NfaCircuitError::Circuit)?;
        let lanes = (0..15).map(|k| 1 << k).find(|&l| Layout::new(&nfa, l).words() == circuit.num_words());
        let lanes = lanes.filter(|_| circuit.pub_io_len() == 4).ok_or(NfaCircuitError::Shape)?;
        Ok(Self { circuit, nfa, lanes })
    }

    pub fn nfa(&self) -> &Nfa {
        &self.nfa
    }

    pub fn circuit(&self) -> &LoadedSlabCircuit {
        &self.circuit
    }

    /// The longest word.
    pub fn capacity(&self) -> usize {
        64 * self.lanes
    }

    /// `Dsig.Emit.NfaSlab.letterWords`: bit `b` of word `x * lanes + l` says that position
    /// `64 l + b` holds letter `x`.
    fn letter_words(&self, sym: &[usize]) -> Vec<u64> {
        let mut words = vec![0u64; self.nfa.sigma * self.lanes];
        for (p, &x) in sym.iter().enumerate().filter(|&(_, &x)| x < self.nfa.sigma) {
            words[x * self.lanes + p / 64] |= 1 << (p % 64);
        }
        words
    }

    /// `Dsig.Emit.NfaSlab.wordCommit`: the commitment to `w` hidden by `salt`.
    pub fn commit_word(&self, w: &[usize], salt: &WordSalt) -> WordCommitment {
        assert!(w.len() <= self.capacity(), "word length {} exceeds capacity {}", w.len(), self.capacity());
        assert!(w.iter().all(|&x| x < self.nfa.sigma), "symbol out of range");
        self.letter_words(w).chunks(CHUNK).fold(*salt, |chain, c| turboshake_block::hash(WORD_TAG, &[&chain, c].concat()))
    }

    /// The exact reachable sets, whatever they say about the word. `None` when a letter is out of
    /// range or `w` is longer than [`Self::capacity`].
    pub fn run(&self, w: &[usize]) -> Option<Trace> {
        if w.len() > self.capacity() || w.iter().any(|&x| x >= self.nfa.sigma) {
            return None;
        }
        let mut sym = w.to_vec();
        sym.resize(self.capacity(), self.nfa.sigma);
        let mut sets = vec![self.nfa.init.clone()];
        for (i, &x) in sym.iter().enumerate() {
            let next = if x == self.nfa.sigma { sets[i].clone() } else { self.nfa.step_set(&sets[i], x) };
            sets.push(next);
        }
        Some(Trace { sym, sets })
    }

    /// [`Self::run`] of a word outside the language: `None` when `w ∈ L(A)` too.
    pub fn trace(&self, w: &[usize]) -> Option<Trace> {
        self.run(w).filter(|t| !t.sets[self.capacity()].iter().any(|q| self.nfa.accept.contains(q)))
    }

    /// The circuit's words for `tr` under `salt`, and the commitment they open. Nothing is checked:
    /// a trace that is no certificate gives words the circuit refuses.
    pub fn witness(&self, tr: &Trace, salt: &WordSalt) -> (Vec<u64>, WordCommitment) {
        let (n, sigma, lanes) = (self.nfa.n, self.nfa.sigma, self.lanes);
        let at = Layout::new(&self.nfa, lanes);
        let mut w = vec![0u64; at.words()];
        w[..4].copy_from_slice(salt);
        let letters = self.letter_words(&tr.sym);
        w[4..at.sets].copy_from_slice(&letters);
        for (p, set) in tr.sets.iter().enumerate() {
            for q in set.iter() {
                w[at.sets + q * (lanes + 1) + p / 64] |= 1 << (p % 64);
            }
        }
        for l in 0..lanes {
            let used = (0..sigma).fold(0, |a, x| a ^ letters[x * lanes + l]);
            for q in 0..n {
                let set = w[at.sets + q * (lanes + 1) + l];
                for x in 0..=sigma {
                    let letter = if x < sigma { letters[x * lanes + l] } else { !used };
                    w[at.moves + (q * (sigma + 1) + x) * lanes + l] = set & letter;
                }
            }
        }
        let mut chain = *salt;
        for (slot, c) in w[at.slots..].chunks_exact_mut(SLOT_WORDS).zip(letters.chunks(CHUNK)) {
            chain = turboshake_block::fill(slot, WORD_TAG, &[&chain, c].concat());
        }
        (w, chain)
    }

    /// A hiding proof that the word of `tr`, committed under `salt`, is outside the language. An
    /// error when `tr` is not a certificate of that.
    pub fn prove(&self, tr: &Trace, salt: &WordSalt, rng: &mut XofRng) -> Result<(WordCommitment, NfaAbsenceProof), SlabCircuitError> {
        let (witness, commitment) = self.witness(tr, salt);
        self.circuit.check_witness(&commitment, &witness)?;
        let proof =
            prove_slab_circuit(&self.circuit, &commitment, &witness, CONTEXT, BinZkProfile::Everyday80, Destination::Offchain, rng)?;
        Ok((commitment, proof))
    }

    /// Verify that `proof` certifies `w ∉ L(A)` for the word committed in `commitment`.
    pub fn verify(&self, commitment: &WordCommitment, proof: &NfaAbsenceProof) -> Result<(), SlabCircuitError> {
        verify_slab_circuit(&self.circuit, commitment, CONTEXT, BinZkProfile::Everyday80, Destination::Offchain, proof)
    }
}

fn akia_circuit() -> &'static NfaAbsenceCircuit {
    static AKIA: OnceLock<NfaAbsenceCircuit> = OnceLock::new();
    AKIA.get_or_init(NfaAbsenceCircuit::akia)
}

/// A 32-byte name of the rule [`contains_akia`] decides: the first 32 bytes of the digest of
/// [`NfaAbsenceCircuit::akia`]'s circuit, which the proof binds whole.
pub fn akia_pin() -> [u8; 32] {
    core::array::from_fn(|i| akia_circuit().circuit.digest50()[i])
}

/// Whether `bytes`, of any length, contain an `AKIA[A-Z0-9]{4}` access key pattern: `akiaNfa.Lang`
/// decided on bytes the caller holds. The bound proof below is for a word the verifier must not see.
pub fn contains_akia(bytes: &[u8]) -> bool {
    static DFA: OnceLock<ByteDfa> = OnceLock::new();
    DFA.get_or_init(|| akia_nfa().byte_dfa(akia_class, 1 << 9).expect("at most 2^9 state sets")).accepts(bytes)
}

/// Commit raw payload bytes (`<= 128` bytes) under [`NfaAbsenceCircuit::akia`]'s 5-class alphabet.
pub fn commit_akia_bytes(bytes: &[u8], salt: &WordSalt) -> WordCommitment {
    let w: Vec<usize> = bytes.iter().map(|&b| akia_class(b)).collect();
    akia_circuit().commit_word(&w, salt)
}

/// Prove that raw payload bytes (`<= 128` bytes) contain no `AKIA[A-Z0-9]{4}` access key pattern,
/// returning `(commitment, proof)` bound to `bytes` under `salt`, or `None` if a key matches or
/// `bytes.len() > 128`.
pub fn prove_akia_absent(bytes: &[u8], salt: &WordSalt, rng: &mut XofRng) -> Option<(WordCommitment, NfaAbsenceProof)> {
    let c = akia_circuit();
    let w: Vec<usize> = bytes.iter().map(|&b| akia_class(b)).collect();
    let tr = c.trace(&w)?;
    Some(c.prove(&tr, salt, rng).expect("the reachable sets are a certificate"))
}

/// Verify an AKIA absence proof against its public [`WordCommitment`].
pub fn verify_akia_absent(commitment: &WordCommitment, proof: &NfaAbsenceProof) -> Result<(), SlabCircuitError> {
    akia_circuit().verify(commitment, proof)
}
