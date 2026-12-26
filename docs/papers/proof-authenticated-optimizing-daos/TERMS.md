# Terms: what the Lean development and the old draft say, what the paper says

Identifiers in typewriter font are Lean or Rust names and stay as they are; Appendix A has a list that maps them to
the paper's terms. "Source" is a work that uses the replacement in this sense.

| Was (old draft, Lean comments) | Now | Source |
|---|---|---|
| steward | holder, account holder; Alice | standard |
| finder; stranger | optimizer; Bob | superoptimization literature (Massalin 1987; Schkufza et al. 2013) |
| bushel; class object | contract; contract class | standard |
| floor | specification floor (coined, defined in Section 2); safety specification in the abstract | refinement: Abadi and Lamport 1991 |
| refines the floor | refinement, safety | Alpern and Schneider 1985 |
| keeps the floor live; way out; way on | liveness; exit | standard |
| dead code; bricked | a verifier that accepts nothing | |
| ransom; locked verifier; `lockedPay` | witness ransom (coined, defined in Section 2); the verifier V_n | no standard name |
| direct (`Kernel.direct`, `runOkFast`); "whoever has the prompt has the witness" | witness-computable circuit; schedule (coined, defined in Section 2) | witness generation is the standard name of the task |
| kernel (in `SkewRatchetBounty`: a circuit with its order) | word circuit with a schedule. "Kernel" is kept for Lean's type checker only | |
| slab; SLBC; SLRN | circuit over 64-bit words; its schedule | |
| Pareto equivalence (`ParetoEquiv`); translation | equivalence with translators (coined, defined in Section 2) | translation validation: Pnueli et al. 1998 |
| ratchet; skew Pareto ratchet | Ratchet (name of a protocol rule); cost ratchet in the subtitle and one result title | no standard name |
| improve / upgrade / defer (three Lean events) | Ratchet, Defer; "upgrade" only in the ordinary sense | |
| deferral; pending migration; settle | Defer rule, deferral; migration; the holder's one move | |
| written for (`Cell'.written`) | the verifier the root is written for (kept, defined in Section 3) | |
| took / takes (`Took`, `Acc`) | accepts | standard |
| leg | transaction; move | |
| book; CIC book; `zkLeanSemBook` | kernel checker (the fixed program that checks kernel typing) | Lean4Lean: Carneiro 2024 |
| `.zolean` | `.zolean` certificate (a format name, introduced once) | |
| hash event | hash event: a collision, or a preimage of a reserved value (defined at first use) | |
| tooth (`#tooth`) | a machine-checked refusal; not named in the paper | |
| brain; mind; agent; keeper | policy circuit; keyless account | |
| membrane; residual | "the residual of the same policy" in Result 7 only | partial evaluation |
| shard | proof shard (coined in the development, defined in Section 4) | |
| lamports | units | |
| hidden step; hidden exit; `SSQHIDE1` | Alice's move; the hidden move; blinded commitment | |
| sweep | collect (a pending payment); "sweep" only in a result title and the appendix | |
| offer; envelope; seat; ticket | submission; sealed submission; validator; single-use ticket | companion paper on threshold release |

## Terms that stay although the paper coins them

specification floor; witness ransom; witness-computable (with schedule); equivalence with translators; Ratchet and
Defer as rule names; shard; PrAOD (the title's term, defined in the introduction).

## Headings

| Old draft | Now |
|---|---|
| Who can use an improved contract? | Introduction |
| A witness can be held for ransom | Specification floors, liveness, and witness computability |
| What a receiver checks; Pinning the question; Why ordering is semantic | Verifying Lean 4 proofs in a circuit (run-in heads: The receiver forms the statement; Tables are well founded) |
| From typing to truth; Shrinking a certificate | (run-in heads) An accepted run implies the statement; Certificates are compiled and cut into shards |
| Packing a two-lot payment; An owner computes the new wires; Bounding the owner's work | the stateless example of Section 2; Result 5(b); Table 3 |
| An offline steward; Three certificates for a deferral; What the holder must supply | The protocol; Result 4; Result 10 |
| One signed move settles the change; A payment arrives during deferral | (run-in head) The holder's single move |
| Measurements | Measured costs |
| Reproduction and limits; Source guide | Limitations, reproducibility, and disclosure |
