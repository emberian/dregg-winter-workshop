# Terms: what the Lean and Rust sources say, what the paper says

| Source name | In the paper | Used in this sense by |
|---|---|---|
| `HasType`, `DefEq` | typing judgment, typed definitional equality | Carneiro 2019, 2025 |
| `LowTyped`, `EqIn` | derivation that types only sorts below N | |
| `TyCert`, `ConvCert`, `checkTy` | certificate; certificate checker | certifying algorithms |
| `zkLeanSemBook`; book; region R_k | the checker program; its 25 procedures | |
| SemVM; `BookSem` | the proof system's machine; accepted run | |
| fact, premise row | fact (one judgment in a table) | tabling |
| `EnvEntry`, `holographicEnvRoot` | entry of the environment table; environment digest | Merkle commitment |
| `settledRoot` | statement digest (one hash of environment digest and goal digest) | |
| `HashEvent` | hash event: a collision or a zero digest | |
| `instBodyBlock`, `domInstBodyBv` | second hash of an instantiated body, tagged | domain separation |
| `CoinCheck.Small` | a link check that at most k/\|S\| of its challenges pass | Schwartz-Zippel |
| `SetModel`, `EnvModel` | set model; model of an environment | Werner, Barras |
| `Data`, `Built` | inductive type of the grammar; grammar of declarations | |
| `ds` in `Built`; `Family` | recursive types; sums of products | |
| `CodeSets` | every set of numbers is a type in `Type` | |
| `checkDecl`, `checkPlain` | declaration checker; its restriction to the grammar | |
| `RawConv`, `raw_total` | untyped conversion; its collapse | |
| ProofCompiler | certificate compiler | |
| `#EJ`, desugaring | projection; its recursor form | zkPi App. B |
| R_17 to R_23 | the seven procedures that check inductive declarations | |
| pass / own body / cone | checked against its environment / from first principles | zkPi Section 7.2 |

Not used in the paper: book, floor, tooth, ratchet, settled, slab, `.zolean`, contract, ledger.
