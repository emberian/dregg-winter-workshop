//! Write the statement a Lean-emitted slab circuit's compiled wiring receiver reads, as
//! `dsig_slab::slab_circuit::ReceiverRun` records it: the words `a` (the words before the block
//! list) and `b` (the touched blocks), then the receiver's words, each eight bytes little-endian.
//! `leaf-rows wiring` (dsig-v2/lean/LeafRows.lean) emits a verified cycle leaf's recorded rows from
//! this file; a transparent proof's run of the same circuit and public words has these words
//! (`Wiring::receiver_statement`, a function of the circuit and its public words).
//!
//! `wiring_statement buyer <out.run>`: the buyer leg on `blinded_port::buyer_leg_fixture`'s public
//! words (the `scripts/emit-all` job `dsig/leaf-buyer-leg`);
//! `wiring_statement <circuit.slbc> <public words file> <out.run>`: little-endian `u64` words.
use dsig_slab::blinded_port::{BUYER_LEG_SLBC, buyer_leg_fixture};
use dsig_slab::slab_circuit::LoadedSlabCircuit;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let read = |p: &str| std::fs::read(p).unwrap_or_else(|e| panic!("{p}: {e}"));
    let (slbc, public, out) = match args.as_slice() {
        [_, buyer, out] if buyer == "buyer" => (BUYER_LEG_SLBC.to_vec(), buyer_leg_fixture().0, out),
        [_, slbc, public, out] => (
            read(slbc),
            read(public).chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect(),
            out,
        ),
        _ => {
            eprintln!("usage: wiring_statement buyer <out.run> | <circuit.slbc> <public words> <out.run>");
            std::process::exit(2);
        }
    };
    let circuit = LoadedSlabCircuit::from_slbc_bytes(&slbc).expect("circuit loads");
    let plan = circuit.build_plan(&public).expect("circuit plans");
    let (a, b, words) = plan.wiring.receiver_statement(&plan.layout);
    let file: Vec<u8> = [a, b].into_iter().chain(words.iter().copied()).flat_map(u64::to_le_bytes).collect();
    std::fs::write(out, &file).unwrap_or_else(|e| panic!("{out}: {e}"));
    println!("{out}: a {a}, b {b}, {} words, table 2^{}", words.len(), plan.layout.bit_vars());
}
