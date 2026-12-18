//! Write the statement a Lean-emitted slab circuit's compiled wiring receiver reads, as
//! `dsig_slab::slab_circuit::ReceiverRun` records it: the words `a` (the words before the block
//! list) and `b` (the touched blocks), then the receiver's words, each eight bytes little-endian.
//! `leaf-rows wiring` (dsig-v2/lean/LeafRows.lean) emits a verified cycle leaf's recorded rows from
//! this file; a transparent proof's run of the same circuit has these words
//! (`Wiring::receiver_statement`, a function of the circuit and its public words alone).
//!
//! `wiring_statement <circuit.slbc> <public words> <out.run>`: the public words are `n` zeros.
//! The `scripts/emit-all` job `dsig/leaf-receipt-slot` runs it.
use dsig_slab::slab_circuit::LoadedSlabCircuit;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let [_, slbc, public, out] = args.as_slice() else {
        eprintln!("usage: wiring_statement <circuit.slbc> <public words> <out.run>");
        std::process::exit(2);
    };
    let bytes = std::fs::read(slbc).unwrap_or_else(|e| panic!("{slbc}: {e}"));
    let circuit = LoadedSlabCircuit::from_slbc_bytes(&bytes).expect("circuit loads");
    let public: usize = public.parse().expect("a number of public words");
    let plan = circuit.build_plan(&vec![0; public]).expect("circuit plans");
    let (a, b, words) = plan.wiring.receiver_statement(&plan.layout);
    let file: Vec<u8> = [a, b].into_iter().chain(words.iter().copied()).flat_map(u64::to_le_bytes).collect();
    std::fs::write(out, &file).unwrap_or_else(|e| panic!("{out}: {e}"));
    println!("{out}: a {a}, b {b}, {} words, table 2^{}", words.len(), plan.layout.bit_vars());
}
