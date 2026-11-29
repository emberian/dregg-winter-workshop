# `panzk` — Verified Pancake/CakeML Dual-Target Native & Multi-Domain Post-Quantum Proof Compiler

Licensed under `MIT OR Apache-2.0`.

## Verified compiler from crepLang to dsig descriptors

`lean/PanZk/Compile/` is a compiler written and proved in Lean. Its source is a fragment of the
crepLang port in `lean/PanZk/Pancake/` (word arithmetic, comparisons, constant shifts,
multiplication, loads and stores in a fixed block of word cells, assignment, sequencing,
conditionals, and `while` loops unrolled to a bound). Its target is a
[dsig-v2](https://github.com/emberian/dsig-v2) `CanonicalDescriptor`, which the Rust `dsig-piop`
interpreter loads under a pin.

| File | Content |
| --- | --- |
| `FragmentSim.lean` | dsig's own Pancake fragment (`PanCatenaWeld`) agrees with crepLang evaluation on memory-free statements (`sim_forward`, `sim_backward`, `pureStmt_agrees`) |
| `Frag.lean`, `FragSem.lean` | the source fragment, its unrolled semantics `mexec`, and `mexec_sound` / `mexec_complete` against `Crep.evaluate` |
| `Circuit.lean`, `Builder.lean`, `WordOps.lean`, `Lower.lean` | boolean gate circuits and the lowering of expressions and statements, proved against `mexec` (`lowerS_spec`) |
| `Descriptor.lean` | gate circuits as a one-table descriptor, sound and complete against dsig's `Sat` |
| `Correct.lean` | `compile`, `compile_sound`, `compile_complete` |
| `Recognize.lean` | the same two theorems for a crepLang program and state read from S-expressions |
| `Tooth.lean` | counterexamples to weakened statements |

`compile_sound`: if the descriptor of a program is satisfiable with the bits of an initial state
on its public input rows and the bits of a final state followed by `ok = 1` on its public output
rows, then crepLang evaluates the program from the first state to the second and ends normally.
`compile_complete`: a normal evaluation whose initial clock is within every loop bound has a
satisfying witness. Both depend on `propext`, `Classical.choice` and `Quot.sound` only.

`mexec_sound` and `mexec_complete` are the only theorems that mention `Crep.evaluate`. Replacing
the source semantics by definitions imported from HOL4 needs either an equation between the two
evaluators or those two theorems again; nothing below them changes.

What is not proved here: the translation from panLang to crepLang (`Pancake/Compile.lean`, checked
against HOL4 vectors only), that `validateDescriptor` accepts every compiled descriptor (the
emitter checks each one it writes), and the soundness of the proof system that shows `Sat`.

    cd lean && lake build panzk-emit
    .lake/build/bin/panzk-emit ../crates/panzk-prove/artifacts ../vectors/crep.sexp ../programs/*.sexp
    cd .. && cargo test -p panzk-prove --test examples

`crates/panzk-prove` loads the emitted descriptors under their pins, proves and verifies. It
contains no constraint authoring and no Pancake semantics. A compiled circuit has one table row
per boolean gate, and `dsig-piop` accepts descriptors of at most 1 MiB. The largest example, one
64-bit multiplication, has 24,839 gates and a 481 kB descriptor, so programs much beyond 30,000
gates do not load.

## The semantic zkVM slice

`docs/SEMANTIC_ZKVM.md` describes a zkVM whose instruction set is the source semantics, with
memory and coprocessor calls answered outside the compiled circuit on one committed bit table.
`lean/PanZk/Zkvm/` proves that this externalization agrees with real loads, stores and calls
(`run_sound`), and `crates/panzk-zkvm` proves one program end to end: a message parser with a
SHA-256 call.

    cd lean && lake build panzk-zkvm-emit panzk-emit
    .lake/build/bin/panzk-zkvm-emit | python3 ../crates/panzk-zkvm/sha-msg.py > ../crates/panzk-zkvm/sha-msg.sexp
    .lake/build/bin/panzk-emit ../crates/panzk-zkvm/artifacts ../crates/panzk-zkvm/sha-msg.sexp
    cd .. && cargo test -p panzk-zkvm
    cargo run --release -p panzk-zkvm --example slice

The document lists what is proved, what is only tested, and what is open.
