//! Reference interpreter for the pinned clientDataJSON automaton.
use std::collections::HashMap;

use dsig_field::Fp;
use dsig_piop::PiopDescriptor;

pub struct Automaton {
    rows: usize,
    init: u64,
    delta: HashMap<(u64, u64), (u64, bool)>,
}

impl Automaton {
    pub fn new(desc: &PiopDescriptor) -> Result<Self, String> {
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
            delta.entry((st[j], sym[j])).or_insert((nxt[j], acc[j] == 1));
        }
        let init = pre(bnd, "init_st")?[0];
        Ok(Self { rows: step.rows(), init, delta })
    }

    /// Run the automaton on `word` (padded with zeros to the descriptor length): whether it accepts.
    pub fn accepts(&self, word: &[u8]) -> Result<bool, String> {
        if word.len() > self.rows {
            return Err(format!("a word of {} bytes, the automaton takes {}", word.len(), self.rows));
        }
        let mut q = self.init;
        let mut acc = false;
        for r in 0..self.rows {
            let a = word.get(r).copied().unwrap_or(0) as u64;
            let &(n, ac) = self.delta.get(&(q, a)).ok_or_else(|| format!("no transition from state {q} on {a}"))?;
            q = n;
            acc = ac;
        }
        Ok(acc)
    }
}
