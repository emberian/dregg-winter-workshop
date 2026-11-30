//! The clientDataJSON automaton on the spine.
//!
//! The descriptor is `compileDfaRoutingDescriptor cdjDfa lt ld` (dsig-v2
//! `lean/Dsig/Emit/Generators.lean`), emitted from `lean/PanZk/Passkey/ClientDataDfa.lean` as
//! canonical dCBOR and loaded under its pin. Its tables: `step` (`2^lt` rows: the index `i`, the
//! public symbol `sym`, `is_last`, and the committed states `st`, `nxt` and `nxt_acc`), `delta` (the
//! transition table as preprocessed columns `st, sym, nxt, acc`, and the committed lookup
//! multiplicity `m`) and `bnd` (the run's two ends, with the committed final state `end_st`). The
//! soundness theorem `compileDfaRoutingDescriptor_sound_and_complete` says a satisfying assignment
//! whose public `sym` column is a word makes the automaton accept that word.
//!
//! **Deferred column.** `step.sym` is deferred to the table with width 8: the word is the
//! clientDataJSON's bytes followed by zeros, and [`DfaCo::wiring`] ties symbol `r` to the byte the
//! caller names, or to `0` past the clientDataJSON's length. So the word stays secret.
//!
//! **Witness.** The honest run is computed from the descriptor's own transition table (its
//! preprocessed `delta` columns), the way `honestDfaWitness` defines it in Lean; nothing about the
//! automaton is restated here.

use std::collections::HashMap;

use dsig_field::Fp;
use dsig_piop::{PiopDescriptor, PublicInputs, Witness};
use dsig_spine::Layout;
use dsig_spine::piop::{PiopMap, PiopProver, PiopVerifier};
use dsig_spine::wiring::Wiring;

/// Bits of a committed state number. A completeness bound only: the descriptor itself constrains
/// every state through the transition lookup.
const STATE_WIDTH: usize = 16;

fn width(table: &str, column: &str) -> usize {
    match (table, column) {
        ("step", "sym") => 8,
        ("step", "nxt_acc") => 1,
        (_, "st" | "nxt" | "end_st") => STATE_WIDTH,
        // a multiplicity counts step rows, at most 2^lt
        ("delta", "m") => 17,
        _ => 1,
    }
}

/// The automaton coprocessor for one emitted descriptor.
pub struct DfaCo {
    desc: &'static PiopDescriptor,
    map: PiopMap,
    rows: usize,
    init: u64,
    /// `(state, symbol) -> (next, accepting, first delta row)`.
    delta: HashMap<(u64, u64), (u64, bool, usize)>,
}

impl DfaCo {
    /// The coprocessor named `prefix` for a loaded descriptor.
    pub fn new(desc: &'static PiopDescriptor, prefix: &str) -> Result<Self, String> {
        let (_, step) = desc.table("step").ok_or("no step table")?;
        let (_, delta_t) = desc.table("delta").ok_or("no delta table")?;
        let (_, bnd) = desc.table("bnd").ok_or("no bnd table")?;
        let pre = |t: &dsig_piop::ir::Table, c: &str| -> Result<Vec<u64>, String> {
            let (i, _) = t.column(c).ok_or_else(|| format!("no column {c}"))?;
            Ok(t.preprocessed_values(i).ok_or_else(|| format!("{c} is not preprocessed"))?.into_iter().map(Fp::value).collect())
        };
        let (st, sym, nxt, acc) = (pre(delta_t, "st")?, pre(delta_t, "sym")?, pre(delta_t, "nxt")?, pre(delta_t, "acc")?);
        let mut delta = HashMap::new();
        for j in 0..st.len() {
            delta.entry((st[j], sym[j])).or_insert((nxt[j], acc[j] == 1, j));
        }
        let init = pre(bnd, "init_st")?[0];
        let map = PiopMap::new(desc, prefix, &[("step", "sym")], width).map_err(|e| format!("{e:?}"))?;
        Ok(Self { desc, map, rows: step.rows(), init, delta })
    }

    /// Symbols per run: the longest clientDataJSON this descriptor takes.
    pub fn rows(&self) -> usize {
        self.rows
    }

    pub fn segments(&self) -> Vec<(&str, usize)> {
        self.map.segments()
    }

    /// Run the automaton on `word` (padded with zeros to [`DfaCo::rows`]): whether it accepts.
    pub fn accepts(&self, word: &[u8]) -> Result<bool, String> {
        if word.len() > self.rows {
            return Err(format!("a word of {} bytes, the automaton takes {}", word.len(), self.rows));
        }
        let mut q = self.init;
        let mut acc = false;
        for r in 0..self.rows {
            let a = word.get(r).copied().unwrap_or(0) as u64;
            let &(n, ac, _) = self.delta.get(&(q, a)).ok_or_else(|| format!("no transition from state {q} on {a}"))?;
            q = n;
            acc = ac;
        }
        Ok(acc)
    }

    /// The witness of the run on `word`, as `honestDfaWitness` defines it. It satisfies the
    /// descriptor only if the automaton accepts.
    pub fn witness(&self, word: &[u8]) -> Result<Witness<'static>, String> {
        if word.len() > self.rows {
            return Err(format!("a word of {} bytes, the automaton takes {}", word.len(), self.rows));
        }
        let n = self.rows;
        let mut syms = Vec::with_capacity(n);
        let mut st = Vec::with_capacity(n);
        let mut nxt = Vec::with_capacity(n);
        let mut nacc = Vec::with_capacity(n);
        let mut m = vec![0u64; self.desc.table("delta").ok_or("no delta table")?.1.rows()];
        let mut q = self.init;
        for r in 0..n {
            let a = word.get(r).copied().unwrap_or(0) as u64;
            let &(next, ac, j) = self.delta.get(&(q, a)).ok_or_else(|| format!("no transition from state {q} on {a}"))?;
            syms.push(Fp::new(a));
            st.push(Fp::new(q));
            nxt.push(Fp::new(next));
            nacc.push(Fp::new(ac as u64));
            m[j] += 1;
            q = next;
        }
        let mut w = Witness::new(self.desc);
        let e = |e: dsig_piop::WitnessError| format!("{e:?}");
        w.set("step", "sym", syms).map_err(e)?;
        w.set("step", "st", st).map_err(e)?;
        w.set("step", "nxt", nxt).map_err(e)?;
        w.set("step", "nxt_acc", nacc).map_err(e)?;
        w.set("delta", "m", m.into_iter().map(Fp::new).collect()).map_err(e)?;
        w.set("bnd", "end_st", vec![Fp::ZERO, Fp::new(q)]).map_err(e)?;
        Ok(w)
    }

    pub fn fill(&self, layout: &Layout, witness: &Witness<'static>, words: &mut [u64]) -> Result<(), String> {
        self.map.fill(layout, witness, words).map_err(|e| format!("{e:?}"))
    }

    pub fn prover<'a>(&'a self, witness: &'a Witness<'static>) -> PiopProver<'a, 'static> {
        PiopProver { map: &self.map, witness }
    }

    /// The verifier's public inputs: none, `sym` is deferred.
    pub fn public(&self) -> PublicInputs<'static> {
        PublicInputs::new(self.desc)
    }

    pub fn verifier<'a>(&'a self, public: &'a PublicInputs<'static>) -> PiopVerifier<'a, 'static> {
        PiopVerifier { map: &self.map, public }
    }

    /// Table position of bit `j` of symbol `r`.
    pub fn symbol_bit(&self, layout: &Layout, r: usize, j: usize) -> Result<usize, String> {
        self.map.position(layout, "step", "sym", j, r).map_err(|e| format!("{e:?}"))
    }

    /// Tie symbol `r` to the byte whose bit `j` is at `byte_bit(r, j)` for `r < len`, and to `0`
    /// for `r >= len`.
    pub fn wiring(&self, layout: &Layout, w: &mut Wiring, len: usize, byte_bit: impl Fn(usize, usize) -> usize) -> Result<(), String> {
        if len > self.rows {
            return Err(format!("a word of {len} bytes, the automaton takes {}", self.rows));
        }
        for r in 0..self.rows {
            for j in 0..8 {
                let p = self.map.position(layout, "step", "sym", j, r).map_err(|e| format!("{e:?}"))?;
                if r < len {
                    w.equal(p, byte_bit(r, j));
                } else {
                    w.fix(p, false);
                }
            }
        }
        Ok(())
    }
}
