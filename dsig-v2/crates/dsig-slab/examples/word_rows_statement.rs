//! Write the statement the compiled word-row receiver (`WordRowsC.receive`) reads for a word system
//! a recursive step registers: [`WordSystem::receiver_words`], eight bytes little-endian a word.
//! `leaf-rows wordrows` (dsig-v2/lean/LeafRows.lean) records the receiver on it and emits the rows
//! of `dsig-sheetpan`'s `batchrows` segment (the `scripts/emit-all` job `dsig/batch-rows`).
//!
//! The lane variables are `<vars>` less the system's word variables (`dsig-sheetpan`'s batch
//! segment has `6 + 12` variables, so `<vars>` is `12` there).
//!
//! `word_rows_statement slbc <circuit.slbc> <vars> <out.words>`: the AND rows of a slab circuit
//! (`LoadedSlabCircuit::pure_and_system`, the receipt slot circuit);
//! `word_rows_statement wprg <program.wprg> <min words> <vars> <out.words>`: a Lean word program's
//! AND system padded to a square (`WordSystem::pad_square`, as `dsig-sheetpan`'s `Transition`
//! registers it);
//! `word_rows_statement chain <program.wprg> <copies> <min words> <vars> <out.words>`: `copies`
//! of a four-word state transition chained output to input (128 words a copy), padded the same.
use dsig_slab::slab_circuit::LoadedSlabCircuit;
use dsig_slab::word_ops::{WordCircuitBundle, WordSystem, WordSystemComposer};

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let read = |p: &str| std::fs::read(p).unwrap_or_else(|e| panic!("{p}: {e}"));
    let num = |s: &str| s.parse::<usize>().unwrap_or_else(|e| panic!("{s}: {e}"));
    let program = |p: &str| WordCircuitBundle::from_lean_wprg_bytes(&read(p)).expect("word program loads").and_system;
    let (system, vars, out) = match args.as_slice() {
        [_, k, slbc, vars, out] if k == "slbc" => {
            let circuit = LoadedSlabCircuit::from_slbc_bytes(&read(slbc)).expect("circuit loads");
            (circuit.pure_and_system().expect("an AND-rows circuit"), num(vars), out)
        }
        [_, k, wprg, min, vars, out] if k == "wprg" => {
            let mut s = program(wprg);
            s.pad_square(num(min));
            (s, num(vars), out)
        }
        [_, k, wprg, copies, min, vars, out] if k == "chain" => {
            let gadget = program(wprg);
            let copies = num(copies);
            let mut composer = WordSystemComposer::empty();
            let indices = composer.alloc_vec(copies * 128 + 4);
            for i in 0..copies {
                composer.embed(&gadget, &indices[128 * i..128 * i + 132]).expect("copy embeds");
            }
            let mut s: WordSystem = composer.finish().expect("chain composes");
            s.pad_square(num(min));
            (s, num(vars), out)
        }
        _ => {
            eprintln!(
                "usage: word_rows_statement slbc <circuit.slbc> <vars> <out> | wprg <program.wprg> <min words> <vars> <out> \
                 | chain <program.wprg> <copies> <min words> <vars> <out>"
            );
            std::process::exit(2);
        }
    };
    let lanes = vars - system.transparent_word_vars();
    let words = system.receiver_words(lanes);
    let file: Vec<u8> = words.iter().copied().flat_map(u64::to_le_bytes).collect();
    std::fs::write(out, &file).unwrap_or_else(|e| panic!("{out}: {e}"));
    println!(
        "{out}: {} words, {} rows ({} linear), {} system words, {lanes} lane variables",
        words.len(),
        system.num_rows(),
        system.split_linear().1.num_rows(),
        system.word_count
    );
}
