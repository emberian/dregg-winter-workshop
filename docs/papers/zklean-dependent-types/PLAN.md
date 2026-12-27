# Plan

**Problem.** A receiver holds an environment E and a proposition G of Lean 4 and wants to be convinced by a short string that G
has a proof term over E, without seeing the term. The string proves that constraints are satisfied. What does that say about G?

**Main result in one sentence.** An accepted run of one fixed checker program, whose statement the receiver hashed itself, implies a
derivation of G over E, or exhibits a named hash event; satisfied constraints imply such a run, or a link check that few challenges pass;
and for a stated grammar of environments the derivation is true in sets.

**Example.** `append (cons n nil) ys` computes to `cons n ys`: the proof term is the identity function and all of the certificate is conversion.

**Therefore-chain.** The receiver checks a program's run, so the run has to be a derivation -> conversion must be data, so certificates;
untyped conversion collapses, so each step carries its type -> a certificate is large, so tables of facts and one program ->
the statement must be the receiver's, so two digests -> a derivation is worth its model, so sets, for a grammar of environments ->
what is covered and what it costs, against zkPi and against a kernel in a zkVM.

**Formal results.** 1 certificates sound and complete; 2 receiver; 3 procedures that can run; 4 constraints to derivation; 5 rules true in sets;
6 grammar of environments; 7 declared types; 8 collapse of untyped conversion; 9 error bounds. All in Lean 4, in 34 printed statements.
Measured: coverage on zkPi's names and on `Init`; cost; a small RISC-V checker proved end to end; instruction counts of a kernel compiled to RV64.
Projected: the proving time of that kernel. Assumed: soundness and hiding of the implemented argument system; TurboSHAKE as a random function.
