# `panzk`: a semantic zkVM for Pancake

`panzk` is building a zkVM whose instruction set is the semantics of
[Pancake](https://cakeml.org/), the CakeML project's low-level language. Application logic is a
Pancake program, compiled by a compiler written and proved in Lean. The expensive steps
(SHA-256, P-256 ECDSA, parsing) are coprocessor calls answered by
[dsig-v2](https://github.com/emberian/dsig-v2) on one committed bit table. They are not
executed instruction by instruction.

The target is one end-to-end theorem: an accepting verifier implies that the program ran under
the upstream HOL4 `panSem` semantics and produced the public output, and the proof reveals
nothing else. It is not proved. dsig-v2's
[`notes/theorem-chain.md`](https://github.com/emberian/dsig-v2/blob/main/notes/theorem-chain.md),
"Claim 1", audits the links. That audit predates the vendored Pancake articles (below); the
equation between the Lean port and HOL4's `panSem` is still missing.

Licensed under `MIT OR Apache-2.0`.

## What is built

- **A verified compiler** from panLang and crepLang to dsig descriptors (`lean/PanZk/Compile/`,
  below).
- **The semantic zkVM slice** (`crates/panzk-zkvm`, [`docs/SEMANTIC_ZKVM.md`](docs/SEMANTIC_ZKVM.md)).
  Memory and coprocessor calls are answered outside the compiled circuit. When the handlers
  accept, the externalized run agrees with real loads, stores and calls (`run_sound`,
  `slice_sound`). One program, a message parser with a SHA-256 call, is built, and the Rust
  prover proves and verifies its runs. The theorem from an accepting verifier to its semantics is open
  (`SEMANTIC_ZKVM.md` §7, §9).
- **A zero-knowledge passkey verifier** (`crates/panzk-passkey`, [`docs/PASSKEY.md`](docs/PASSKEY.md)).
  It proves `Relation st` (`lean/PanZk/Passkey/Relation.lean`): an assertion passing the WebAuthn
  L3 §7.2 checks that file keeps, signed by the key behind a public commitment, for any valid
  WebAuthn origin and `1 <= prefix_len < cdj_len <= 256`. `ZkPasskeySystem` composes a
  prefix-folded VOLE-in-the-head binary half (lowered Pancake glue, SHA-256, and reachability-pruned
  `clientDataJSON` DFA) with `p256_ecdsa_a_linked` (hiding WHIR P-256 ECDSA + 3-repetition
  `GF(2^128)` Frigo–shelat MAC link over only the 768 interface bits `(qx, qy, e)`). Under
  `qrom-s` on a 32-core EPYC (`valid`, 132 B `clientDataJSON`), the proof is `1,278–1,281 KB` total
  (`323 KB` VOLE half + `~955 KB` hiding WHIR P-256 + `48 B` MACs; `1,113 KB` under `faest-128s`),
  proves in `9.6 s` warm (`~63 s` first cold prove with one-time table init), verifies in `510 ms`,
  peaks at `907 MiB` RSS, and gives the ECDSA twin-signature distinguisher advantage `0`
  (`tests/hiding.rs`). `passkey_sound` (`Chain.lean`) concludes `Relation st` from accepting
  handlers and normal termination; the handler-wiring link P6, the Lean hiding-mode eval-check
  model, and the proof-system links P8 remain open (`PASSKEY.md` §§3, 6).
- **SHA-256 over `GF(2)`** (`crates/panzk-xorand`). The compression is 23,296 AND rows with XOR
  operands, emitted from Lean. `sha256_xorand_sound` proves that satisfying rows compute the
  FIPS 180-4 compression function. In the
  passkey this backend proves the seven SHA-256 blocks in 0.26 s and 22,120 bytes, against
  8.71 s and 2,070,174 bytes on the `F_p` descriptor (`[Measured]`, bb2, 32 threads, `76c9961`,
  `docs/PASSKEY.md` §5).
- **VOLE-in-the-head with a Quicksilver check** (`crates/panzk-voleith`), a second prover for the
  same XOR-AND rows. `voleqs_sha256` (`PanZk.Zkvm.VoleQs`) concludes that the claimed digest is
  `sha256Compress` of the committed block, given accepting runs at three distinct keys, the VOLE
  correlation, `H_in` wires keyed as constants, claims covering every digest bit, ordered rows,
  and a batching vector that does not cancel the defects. Extraction in the random-oracle model, the
  PRG and the commitment hash are not proved.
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
statement "the call takes `sIn` to `sOut` with `ok` set", the function passes the static check
`PanSafe`, the loop bound is below `2^64` and the region costs at most `2^24`. Then the panLang
call, from every ready state holding `sIn`'s memory and clock, returns a value whose first word is
`sOut`'s returned word (or a value that is not one word, and then that word is `0`), and ends with
`sOut`'s memory and clock. No run is assumed. `PanSafe` is decided by `panSafeB`, which
`panzk-emit` runs. It checks that variables are used in scope at their shape, that addresses,
conditions and operands are words, and that memory is not read where the translation drops the
read (`CompileProof/SafeCheck.lean`). The failures it leaves are loads and stores outside the
memory, and a body that ends without returning or with `break` or `continue`. Each carries over
to the crepLang run of the entry call (`entry_error_reflected`; `safe_error_reflected` for
statements), and a satisfying witness rules it out.

`pan_sound` has the same conclusion without the check, for a run assumed to exist and not to
fail. `pan_complete`: from an `ok` input state, a run that returns, with its clock within the loop
bound, has a final state whose statement dsig's honest witness satisfies. Its returned word is
read as in `pan_sound_strong` (the first word, or `0` when the value is not one word), and its
memory and clock match. It assumes the same `2^64` and `2^24` bounds. `compile_sound` and `compile_complete` say the
same for the crepLang fragment, with the whole final state. `pan_valid` / `compile_valid` say the
descriptor passes `validateDescriptor`. dsig-v2's theorem-chain audit printed the axioms of
`pan_sound`, `compile_prog_correct` and the emitter theorems: `propext`, `Classical.choice` and
`Quot.sound`. The other names here have not been printed.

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
two 256-row lookup tables for bytes and nibble pairs.

The slice:

    cd lean && lake build panzk-zkvm-emit panzk-emit
    .lake/build/bin/panzk-zkvm-emit program | python3 ../crates/panzk-zkvm/sha-msg.py > ../crates/panzk-zkvm/sha-msg.sexp
    .lake/build/bin/panzk-emit ../crates/panzk-zkvm/artifacts ../crates/panzk-zkvm/sha-msg.sexp
    cd .. && cargo test -p panzk-zkvm
    RUSTFLAGS='-C target-cpu=native' cargo run --release -p panzk-zkvm --example slice

`docs/SEMANTIC_ZKVM.md` lists what is proved, what is only tested, and what is open.
