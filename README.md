# `panzk`: a semantic zkVM for Pancake

`panzk` is building a zkVM whose instruction set is the semantics of
[Pancake](https://cakeml.org/) (the CakeML project's low-level language). Pancake is the glue:
application logic is a Pancake program compiled by a compiler written and proved in Lean, and the
expensive parts are coprocessor calls answered by [dsig-v2](https://github.com/emberian/dsig-v2)
on one shared commitment, instead of being executed instruction by instruction. The coprocessors
wired today are SHA-256 (the zkVM slice, and three calls in the passkey program), P-256 ECDSA and a
clientDataJSON automaton (the passkey program).

The target is one end-to-end theorem: an accepting verifier implies that the program ran under
the upstream HOL4 `panSem` semantics and produced the public output, and the proof reveals
nothing else. Which links of that chain are proved, tested only or missing is audited in dsig-v2
[`notes/theorem-chain.md`](https://github.com/emberian/dsig-v2/blob/main/notes/theorem-chain.md),
"Claim 1".

Crates: `panzk-prove` (loads the compiler's descriptors under their pins and runs dsig-piop),
`panzk-zkvm` (the semantic zkVM slice), `panzk-passkey` (a WebAuthn passkey verifier, being
built) and `panzk-passkey-vectors` (generates its test vectors).

Licensed under `MIT OR Apache-2.0`.

## Verified compiler from panLang and crepLang to dsig descriptors

`lean/PanZk/Compile/` is a compiler written and proved in Lean. Its sources are panLang and
crepLang as ported in `lean/PanZk/Pancake/`; its target is a
[dsig-v2](https://github.com/emberian/dsig-v2) `CanonicalDescriptor`, which the Rust `dsig-piop`
interpreter loads under a pin. The compiler lowers to dsig's `Region` IR through dsig's own
`PureStmt` and `lowerPanToRegion`, and dsig's `compileRegion` (proved in dsig-v2) lowers the
region to a descriptor.

| File | Content |
| --- | --- |
| `Frag.lean`, `FragSem.lean` | a crepLang fragment (word arithmetic, comparisons, constant shifts, multiplication, loads and stores in a fixed block of word cells, assignment, sequencing, conditionals, `while` unrolled to a bound), its unrolled semantics `mexec`, and `mexec_sound` / `mexec_complete` against `Crep.evaluate` |
| `ToRegion.lean` | the fragment as a dsig `PureStmt` and `Region`; `fragRegion_eval` says the region computes `mexec` |
| `Correct.lean` | `compile_sound`, `compile_complete`, `compile_valid` for the fragment |
| `Proc.lean`, `ProcSem.lean` | procedure bodies: the fragment with scoped `Dec`, `Return`, `Break`, `Continue`, `Tick`, and the entry call of a parameterless function, with `execEntry_sound` / `execEntry_classify` against `Crep.evaluate` |
| `ProcToRegion.lean` | bodies and the entry call as dsig regions (`entryRegion_eval`) |
| `PanEntry.lean`, `PanCorrect.lean`, `PanSafe.lean` | the panLang theorems `pan_sound_strong`, `pan_sound`, `pan_complete`, `pan_valid` (below) |
| `Recognize.lean`, `ProcRecognize.lean`, `FragCheck.lean`, `ProcCheck.lean` | reading programs and states from S-expressions, and decision procedures for the theorems' hypotheses |
| `PortMap.lean` | where each bit of each port word lives in the public column, with proofs |
| `FragmentSim.lean`, `FragmentSimMem.lean` | dsig's own Pancake fragment (`PanCatenaWeld`) against crepLang, with and without memory |
| `Tooth.lean`, `PanTooth.lean`, `PanSafeTooth.lean` | counterexamples to weakened statements and checks |

The panLang translation itself is `lean/PanZk/Pancake/Compile.lean`, proved correct in
`lean/PanZk/Pancake/CompileProof.lean` (`pc_compile_correct`, `compile_prog_correct`), a port of
CakeML's `pan_to_crep` correctness at one clock.

`pan_sound_strong`: if the descriptor of a panLang program's parameterless entry function is
satisfiable for the statement that the call takes the state `sIn` to a state `sOut` with `ok`
set, and the entry function passes the static check `PanSafe`, then the panLang call from every
ready state holding `sIn`'s memory and clock returns a value whose first word is `sOut`'s
returned word (or a value that is not one word, and then that word is `0`), and ends with
`sOut`'s memory and clock. `PanSafe` (decided by `panSafeB`, which `panzk-emit` runs) checks that
every variable is used in scope at its shape, that addresses, conditions and operands are words,
and that memory is not read where the translation drops the read
(`lean/PanZk/Pancake/CompileProof/SafeCheck.lean`). Under it the run is defined, and a run that
fails, which can then only be a load or store outside the memory, makes the crepLang run of the
translation fail too (`safe_error_reflected`, `entry_error_reflected`), which a satisfying
witness rules out. `pan_sound` is the same conclusion without the check, for a run assumed to
exist and not to fail. `pan_complete`: a run
that returns, with its clock within the loop bound, has a final state of that form whose
statement dsig's honest witness satisfies. `compile_sound` and `compile_complete` say the same
for the crepLang fragment, with the whole final state. All of these, and `pan_valid` /
`compile_valid` (the descriptor passes `validateDescriptor`), depend on `propext`,
`Classical.choice` and `Quot.sound` only.

Assumptions and limits, each stated in the theorems:

* The translation is a forward simulation, as in upstream `pan_to_crep`: `pan_sound` and
  `pan_complete` assume a run that does not fail (`res ≠ some .Error`). `pan_sound_strong`
  assumes no run, for programs that pass `PanSafe`, which rejects shared memory (the ports'
  evaluator does not model it) and the statements the compiled fragment does not contain.
  Globals are excluded (`localisedProg`).
* Loops are unrolled to a bound: completeness needs the initial clock within it.
* The panLang and crepLang evaluators are Lean ports checked against HOL4-evaluated vectors
  (`vectors/`), not yet proved equal to HOL4's `panSem` and `crepSem`. `mexec_sound`,
  `mexec_complete`, `execEntry_sound`, `execEntry_classify`, `compile_prog_correct`,
  `safe_total`, `typed_preserved` and `safe_error_reflected` are the theorems that mention the
  evaluators; replacing them by imported HOL4 definitions needs an
  equation between the evaluators or those theorems again.
* Not proved here: the soundness of the proof system that shows `Sat`.

    cd lean && lake build panzk-emit
    .lake/build/bin/panzk-emit ../crates/panzk-prove/artifacts ../vectors/crep.sexp ../programs/*.sexp
    cd .. && cargo test -p panzk-prove --test examples

`panzk-emit` writes, per example, the descriptor, its pin, the public column and committed
columns of the honest witness (the lists the theorems' statement and witness are defined from),
and the port map. It checks the theorems' hypotheses with decision procedures proved equivalent
to them, and checks that the descriptor bytes decode back to the descriptor; `--check` compares
the files on disk with what it would write. `crates/panzk-prove` loads each descriptor under its
pin and runs dsig-piop's WHIR-committed prover and verifier; it contains no constraint authoring
and no Pancake semantics. dsig's `compileRegion` wraps its word-level backend at the pinned revision: a row holds word
values, range-checked against one shared 65,536-row table, so the examples take 16 to 512 rows (11 to 270 gates) plus
the range table.

## The semantic zkVM slice

`docs/SEMANTIC_ZKVM.md` describes a zkVM whose instruction set is the source semantics, with
memory and coprocessor calls answered outside the compiled circuit on one committed bit table.
`lean/PanZk/Zkvm/` proves that this externalization agrees with real loads, stores and calls
(`run_sound`), and `crates/panzk-zkvm` proves one program end to end: a message parser with a
SHA-256 call.

    cd lean && lake build panzk-zkvm-emit panzk-emit
    .lake/build/bin/panzk-zkvm-emit program | python3 ../crates/panzk-zkvm/sha-msg.py > ../crates/panzk-zkvm/sha-msg.sexp
    .lake/build/bin/panzk-emit ../crates/panzk-zkvm/artifacts ../crates/panzk-zkvm/sha-msg.sexp
    cd .. && cargo test -p panzk-zkvm
    cargo run --release -p panzk-zkvm --example slice

The document lists what is proved, what is only tested, and what is open.
