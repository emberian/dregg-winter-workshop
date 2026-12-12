#!/usr/bin/env python3
"""Measurement patch for notes/wire.md: applied to a COPY of the tree only (never the shared tree).
Adds an event log of the transcript (absorbs, squeezes, words drawn), of Merkle multi-openings and of
the opening's sampled queries, with the cumulative Keccak-p[1600,12] count at each event."""
import re, sys, pathlib
root = pathlib.Path(sys.argv[1])

def edit(rel, subs):
    p = root / rel
    s = p.read_text()
    for old, new in subs:
        assert s.count(old) == 1, (rel, old[:60], s.count(old))
        s = s.replace(old, new)
    p.write_text(s)

edit("dsig-v2/crates/dsig-field/src/transcript.rs", [
("#[derive(Clone)]\npub struct Transcript {",
'''/// Measurement only (`dsig-v2/notes/wire.md`): a log of transcript events.
pub mod wiretrace {
    use std::sync::Mutex;
    use std::sync::atomic::{AtomicBool, Ordering};
    static ON: AtomicBool = AtomicBool::new(false);
    static LOG: Mutex<Vec<String>> = Mutex::new(Vec::new());
    pub fn set(on: bool) {
        ON.store(on, Ordering::Relaxed);
    }
    #[inline]
    pub fn on() -> bool {
        ON.load(Ordering::Relaxed)
    }
    /// Cumulative `Keccak-p[1600, 12]` count (the `opcount` feature).
    pub fn perms() -> u64 {
        crate::opcount::snapshot()[5]
    }
    pub fn push(s: String) {
        if on() {
            LOG.lock().unwrap().push(s);
        }
    }
    pub fn dump(path: &str) {
        let v = std::mem::take(&mut *LOG.lock().unwrap());
        std::fs::write(path, v.join("\\n") + "\\n").unwrap();
    }
}

#[derive(Clone)]
pub struct Transcript {'''),
("        self.sponge.absorb(data);\n        self.used = self.buffer.len();\n    }",
'''        self.sponge.absorb(data);
        self.used = self.buffer.len();
        if wiretrace::on() {
            let l: String = label.iter().map(|&b| if b.is_ascii_graphic() { b as char } else { '_' }).collect();
            wiretrace::push(format!("A {l} {} {}", data.len(), wiretrace::perms()));
        }
    }'''),
("        self.buffer = block;\n        self.used = 0;\n    }",
'''        self.buffer = block;
        self.used = 0;
        if wiretrace::on() {
            wiretrace::push(format!("S {}", wiretrace::perms()));
        }
    }'''),
("        let v = u64::from_le_bytes(self.buffer[self.used..self.used + 8].try_into().unwrap());\n        self.used += 8;\n        v",
'''        let v = u64::from_le_bytes(self.buffer[self.used..self.used + 8].try_into().unwrap());
        self.used += 8;
        if wiretrace::on() {
            wiretrace::push("U".into());
        }
        v'''),
])

edit("dsig-v2/crates/dsig-field/src/merkle.rs", [
("pub fn root_from_opening(height: usize, leaves: &[(usize, Digest)], siblings: &[Digest]) -> Option<Digest> {\n",
'''pub fn root_from_opening(height: usize, leaves: &[(usize, Digest)], siblings: &[Digest]) -> Option<Digest> {
    if crate::transcript::wiretrace::on() {
        let idx: Vec<String> = leaves.iter().map(|l| l.0.to_string()).collect();
        crate::transcript::wiretrace::push(format!("M {height} {} {} {} {}", leaves.len(), siblings.len(), crate::transcript::wiretrace::perms(), idx.join(",")));
    }
    let out = root_from_opening_inner(height, leaves, siblings);
    if crate::transcript::wiretrace::on() {
        crate::transcript::wiretrace::push(format!("m {}", crate::transcript::wiretrace::perms()));
    }
    out
}

fn root_from_opening_inner(height: usize, leaves: &[(usize, Digest)], siblings: &[Digest]) -> Option<Digest> {
'''),
])

edit("dsig-v2/crates/dsig-binfield/src/pcs.rs", [
("    let mut queries: Vec<usize> = (0..params.queries).map(|_| t.challenge_index(top_fiber_bits)).collect();\n    queries.sort_unstable();\n    queries.dedup();\n\n    let fibers = OpenedFibers::rebuild(",
'''    let mut queries: Vec<usize> = (0..params.queries).map(|_| t.challenge_index(top_fiber_bits)).collect();
    if dsig_field::transcript::wiretrace::on() {
        let raw: Vec<String> = queries.iter().map(|q| q.to_string()).collect();
        dsig_field::transcript::wiretrace::push(format!(
            "Q bit_vars={} rate={} folds={:?} final={} queries={} pow={} claims={} perms={} raw={}",
            params.bit_vars, params.log_inv_rate, params.fold_schedule, params.final_vars, params.queries, params.pow_bits,
            claims.len(), dsig_field::transcript::wiretrace::perms(), raw.join(",")
        ).replace(", ", ";"));
    }
    queries.sort_unstable();
    queries.dedup();

    let fibers = OpenedFibers::rebuild('''),
])

edit("panzk/crates/panzk-zkvm/src/sem_vm.rs", [
("fn verify_traced<T>(name: &str, f: impl FnOnce() -> T) -> T {\n",
'''fn verify_traced<T>(name: &str, f: impl FnOnce() -> T) -> T {
    dsig_field::transcript::wiretrace::push(format!("C {name} {}", dsig_field::transcript::wiretrace::perms()));
'''),
])

edit("panzk/crates/panzk-zkvm/src/sem_vm_query_tests.rs", [
("        r.prog.verify_binpcs(&e.statement, BinTarget::Classical128, &proof).unwrap();\n        let tv = t1.elapsed().as_secs_f64() * 1e3;",
'''        dsig_field::transcript::wiretrace::set(true);
        r.prog.verify_binpcs(&e.statement, BinTarget::Classical128, &proof).unwrap();
        dsig_field::transcript::wiretrace::set(false);
        dsig_field::transcript::wiretrace::push(String::new());
        dsig_field::transcript::wiretrace::dump(&format!("{}/vp_{}.trace", std::env::var("WIRE_OUT").unwrap(), sh.name));
        let tv = t1.elapsed().as_secs_f64() * 1e3;'''),
])
print("patched")
