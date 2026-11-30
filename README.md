# `panzk`: a semantic zkVM for Pancake

`panzk` is building a zkVM whose instruction set is the semantics of
[Pancake](https://cakeml.org/), the CakeML project's low-level language. Application logic is a
Pancake program, compiled by a compiler written and proved in Lean. The expensive steps
(SHA-256, P-256 ECDSA, parsing) are coprocessor calls answered by
[dsig-v2](https://github.com/emberian/dsig-v2) on one committed bit table. They are not
executed instruction by instruction.

The target is one end-to-end theorem: an accepting verifier implies that the program ran under
the upstream HOL4 `panSem` semantics and produced the public output, and the proof reveals
nothing else. dsig-v2's
[`notes/theorem-chain.md`](https://github.com/emberian/dsig-v2/blob/main/notes/theorem-chain.md),
"Claim 1", records which links are proved, tested only or missing.

Licensed under `MIT OR Apache-2.0`.

## What is built

- **A verified compiler** from panLang and crepLang to dsig descriptors (`lean/PanZk/Compile/`,
  below).
- **The semantic zkVM slice** (`crates/panzk-zkvm`, [`docs/SEMANTIC_ZKVM.md`](docs/SEMANTIC_ZKVM.md)).
  Memory and coprocessor calls are answered outside the compiled circuit. `lean/PanZk/Zkvm/`
  proves that this agrees with real loads, stores and calls (`run_sound`). One program is proved
  end to end: a message parser with a SHA-256 call.
- **A passkey verifier** (`crates/panzk-passkey`, [`docs/PASSKEY.md`](docs/PASSKEY.md)). It
  proves that a WebAuthn assertion passes a relying party's checks (WebAuthn L3 §7.2). The glue
  is a Pancake program. SHA-256, P-256 ECDSA and a clientDataJSON automaton are coprocessors.
  It is sound by the chain in `lean/PanZk/Passkey/Chain.lean`, with its open links named. It is
  **not zero-knowledge yet**: it uses the plain spine commitment and non-hiding provers.
- **SHA-256 over `GF(2)`** (`crates/panzk-xorand`). The compression is 23,296 AND rows with XOR
  operands, emitted from Lean. `sha256_xorand_sound` proves that satisfying rows compute the
  FIPS 180-4 compression function. In the
  passkey this backend proves the seven SHA-256 blocks in 0.26 s and 22,120 bytes, against
  8.71 s and 2,070,174 bytes on the `F_p` descriptor (`[Measured]`, bb2, 32 threads, `76c9961`,
  `docs/PASSKEY.md` §5).
- **VOLE-in-the-head with a Quicksilver check** (`crates/panzk-voleith`), a second prover for the
  same XOR-AND rows. `PanZk.Zkvm.VoleQs` proves what an accepting run means, down to
  `sha256_xorand_sound`.
- **An OpenTheory checker** (`lean/PanZk/OpenTheory/`, [`notes/hol-metatheory.md`](notes/hol-metatheory.md)),
  proved sound in `lean/PanZk/HolMeta/`. The HOL4 articles of CakeML's Pancake semantics and
  their ancestors are vendored under `articles/`. Target: read `panSem` from those articles
  instead of the Lean port.

Crates: `panzk-prove` loads the compiler's descriptors under their pins and runs dsig-piop.
`panzk-zkvm` is the slice. `panzk-passkey` is the passkey verifier, and `panzk-passkey-vectors`
generates its test vectors. `panzk-xorand` holds the `GF(2)` AND-row coprocessor, and
`panzk-voleith` the VOLE-in-the-head prover.

## The compiler

`lean/PanZk/Compile/` compiles panLang and crepLang, as ported in `lean/PanZk/Pancake/`, to a
dsig-v2 `CanonicalDescriptor`. It lowers to dsig's `Region` IR through dsig's `PureStmt` and
`lowerPanToRegion`. dsig's `compileRegion`, proved in dsig-v2, lowers the region to a descriptor.

| File | Content |
| --- | --- |
| `Frag.lean`, `FragSem.lean` | a crepLang fragment (word arithmetic, comparisons, constant shifts, multiplication, loads and stores in a fixed block of word cells, assignment, sequencing, conditionals, `while` unrolled to a bound), its semantics `mexec`, and `mexec_sound` / `mexec_complete` against `Crep.evaluate` |
| `ToRegion.lean` | the fragment as a dsig `Region`; `fragRegion_eval` says the region computes `mexec` |
| `Correct.lean` | `compile_sound`, `compile_complete`, `compile_valid` for the fragment |
| `Proc.lean`, `ProcSem.lean` | procedure bodies with scoped `Dec`, `Return`, `Break`, `Continue`, `Tick`, and the entry call of a parameterless function; `execEntry_sound` / `execEntry_classify` |
| `ProcToRegion.lean` | bodies and the entry call as regions (`entryRegion_eval`) |
| `PanEntry.lean`, `PanCorrect.lean`, `PanSafe.lean` | the panLang theorems `pan_sound_strong`, `pan_sound`, `pan_complete`, `pan_valid` |
| `Recognize.lean`, `ProcRecognize.lean`, `FragCheck.lean`, `ProcCheck.lean` | reading programs and states from S-expressions, and decision procedures for the theorems' hypotheses |
| `PortMap.lean` | where each bit of each port word lives in the public column |
| `FragmentSim.lean`, `FragmentSimMem.lean` | dsig's own Pancake fragment (`PanCatenaWeld`) against crepLang |
| `Tooth.lean`, `PanTooth.lean`, `PanSafeTooth.lean` | counterexamples to weakened statements and checks |

The panLang translation is `lean/PanZk/Pancake/Compile.lean`. `lean/PanZk/Pancake/CompileProof.lean`
proves it correct (`pc_compile_correct`, `compile_prog_correct`), porting CakeML's `pan_to_crep`
correctness at one clock.

**`pan_sound_strong`.** Suppose the descriptor of a panLang entry function is satisfiable for the
statement "the call takes `sIn` to `sOut` with `ok` set", and the function passes the static
check `PanSafe`. Then the panLang call, from every ready state holding `sIn`'s memory and clock,
returns `sOut`'s returned word and ends with `sOut`'s memory and clock. (If the returned value is
not one word, the word is `0`.) No run is assumed. `PanSafe` is decided by `panSafeB`, which
`panzk-emit` runs. It checks that variables are used in scope at their shape, that addresses,
conditions and operands are words, and that memory is not read where the translation drops the
read (`CompileProof/SafeCheck.lean`). A run that fails under it can only be an out-of-bounds load
or store. That failure carries over to the crepLang run of the translation
(`safe_error_reflected`, `entry_error_reflected`), and a satisfying witness rules it out.

`pan_sound` has the same conclusion without the check, for a run assumed to exist and not to
fail. `pan_complete`: a run that returns, with its clock within the loop bound, has a final state
whose statement dsig's honest witness satisfies. `compile_sound` and `compile_complete` say the
same for the crepLang fragment, with the whole final state. `pan_valid` / `compile_valid` say the
descriptor passes `validateDescriptor`. All of these use only `propext`, `Classical.choice` and
`Quot.sound`.

Limits, each stated in the theorems:

* `pan_sound` and `pan_complete` are a forward simulation, as upstream `pan_to_crep` is: they
  assume a run that does not fail. `pan_sound_strong` assumes no run, but only for programs that
  pass `PanSafe`. `PanSafe` rejects shared memory, which the ported evaluator does not model, and
  statements outside the compiled fragment. Globals are excluded (`localisedProg`).
* Loops are unrolled to a bound; completeness needs the initial clock within it.
* The panLang and crepLang evaluators are Lean ports, checked against HOL4-evaluated vectors in
  `vectors/` but not proved equal to HOL4's `panSem` and `crepSem`. The theorems that mention the
  evaluators are `mexec_sound`, `mexec_complete`, `execEntry_sound`, `execEntry_classify`,
  `compile_prog_correct`, `safe_total`, `typed_preserved` and `safe_error_reflected`. Replacing
  the ports with imported definitions needs an equation between the evaluators, or those theorems
  proved again.
* The soundness of the proof system that shows `Sat` is not proved here.

Reproduce:

    cd lean && lake build panzk-emit
    .lake/build/bin/panzk-emit ../crates/panzk-prove/artifacts ../vectors/crep.sexp ../programs/*.sexp
    cd .. && cargo test -p panzk-prove --test examples

`panzk-emit` writes, per example:
- the descriptor and its pin;
- the public and committed columns of the honest witness;
- the port map.

It also checks the theorems' hypotheses with decision procedures proved equivalent to them, and
checks that the descriptor bytes decode back to the descriptor. `--check` compares the files on
disk with what it would write. `panzk-prove` loads each descriptor under its pin and runs
dsig-piop's WHIR-committed prover and verifier. It authors no constraints and has no Pancake
semantics. On dsig's word-level backend the examples take 16 to 512 rows (11 to 270 gates), plus
one shared 65,536-row range table.

The slice:

    cd lean && lake build panzk-zkvm-emit panzk-emit
    .lake/build/bin/panzk-zkvm-emit program | python3 ../crates/panzk-zkvm/sha-msg.py > ../crates/panzk-zkvm/sha-msg.sexp
    .lake/build/bin/panzk-emit ../crates/panzk-zkvm/artifacts ../crates/panzk-zkvm/sha-msg.sexp
    cd .. && cargo test -p panzk-zkvm
    RUSTFLAGS='-C target-cpu=native' cargo run --release -p panzk-zkvm --example slice

`docs/SEMANTIC_ZKVM.md` lists what is proved, what is only tested, and what is open.
