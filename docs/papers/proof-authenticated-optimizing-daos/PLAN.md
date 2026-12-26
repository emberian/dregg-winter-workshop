# Proof-Authenticated Optimizing DAOs: the plan, on one page

**Problem.** A contract that holds assets either never changes its code, and then keeps the cost of its first verifier
for good, or changes it on the word of a key or a vote, and then its holders trust whoever has that word. Can anybody
replace the verifier, with no key and no vote, so that the holders lose nothing by it: no asset, no right, and no
ability to make the next move themselves?

**Main result, in one sentence.** A replacement is safe to take from anybody exactly when a checked proof shows four
things (the new verifier stays within a specification fixed at genesis and keeps every live state able to leave; the
holders compute their next witness by a public bounded program; the proof is of the statement the receiver itself
formed; the replacement costs strictly less by a natural number), and then any number of replacements by anybody
keeps the holders' exit, terminates, and pays at most the reward rate times the cost saved, to the optimizer named in
the proof (all ten results machine-checked in Lean 4; the Rust implementation is tied to the model by tests, listed).

**Running example.** Alice's shielded two-asset account holds (1991, 77) under key k, committed as the hash chain
C = H(a, H(b, H(k, 0))), with a verifier of 650 steps, a specification floor, and a bounty of 1,000,000 at reward
r = 100 per step. Bob, who knows only the root, puts in force the tree verifier (M = H(H(a, b), k), 646 steps) and is
paid 4r = 400. A payment (7, 2) arrives while Alice is offline. Alice returns and in one blinded proof migrates
C to M, sweeps (7, 2) and withdraws (1998, 79), leaving N = H(H(0, 0), k). Beside it, for circuits without state: two
lots a, b at one price p, a p + b p = (a + b) p, eight words to six, weighted cost 24 to 16; a = 7, b = 11, p = 3
packs to 12999 and pays 54.

**Formal results and status.** MC: machine-checked in Lean 4, axioms within `propext`, `Classical.choice`,
`Quot.sound`. Nothing is proved on paper only. What is tested and not proved is the Rust side (last column of the
paper's table).

| # | Result | Status | Main declarations |
|---|---|---|---|
| 1 | Safety without liveness admits the verifier that accepts nothing; no history of replacements removes the exit | MC | `dead_code_refines_every_floor`, `dead_code_not_live`, `upgrade_never_bricks` |
| 2 | Equivalence of public relations admits a verifier whose witness only its author has | MC | `existential_exit_ransom_counterexample`, `ransom_refused`, `lockedPay_never_direct` |
| 3 | A scheduled circuit has one witness, computed from the given public words; kept through any replacements | MC | `owner_runs`, `outputs_determined`, `ransom_free_exit`, `owner_exit_after` |
| 4 | Equivalence with public translators carries every accepted message forward; the wallet's are 14 copies | MC | `paretoEquiv_eliminates_ransom`, `wallet_copies` |
| 5 | The ratchet: same statements, strictly lower cost, principal untouched, prizes at most r per unit saved, finitely many | MC | `replay_sound`, `realize_sat`, `upgrade_sound`, `prizes_bounded`, `refund_leaves_prizes`, `principal_conservation_…`, `ratchet_chain_length_le_initial_measure` |
| 6 | The prize goes to the optimizer named in the proved claim, or two circuits share a key | MC | `taken_is_leg_or_collision`, `front_run_refused` (both modules), `no_second_prize` |
| 7 | An account without a key that funds a bounty on its own circuit: converges, reserve kept | MC | `self_optimizing_agent_ratchet_converges_and_preserves_floor`, `settles` |
| 8 | A receiver's own 48-byte digests pin environment and goal; a cyclic universe level is no row | MC | `receiver_sound`, `cyclic_level_refused` |
| 9 | An accepted checker run types its goal with three universes, hence is consistent and means the verifier statement; compiled certificates cost no more; linked shards give the deferred upgrade | MC | `AcceptedRun.typed`, `run_not_false`, `agile_pareto_below_three`, `compileTyCertWith_cost_le`, `wallet_defer` |
| 10 | A deferred upgrade needs no opening and removes no exit; one accepted blinded move is a migration and a step within the floor; sweep and exit have explicit openings | MC | `defer_any_root`, `deferred_way_out`, `one_move_sound`, `sweep_exit`, `exit_available` |

**Section order, as a chain of "therefore".**
1. *Introduction.* The example. Fixed code keeps its cost; a key or a vote is a party to trust; therefore the rule of
   replacement has to be a proof, and four requirements say of what.
2. *Specification floors, liveness and witness computability.* Refinement is an inclusion, and the empty verifier is
   included in everything; therefore liveness is a second conjunct. An equivalence of public relations hides an
   existential over the witness; therefore whoever proves it may be the only one with a witness; therefore the
   holders' witness has to be the output of a public program: a schedule for circuits, translators for state.
3. *The protocol.* With those conditions the whole state machine is three rules (establish; ratchet or defer;
   transact, with migration inside the holder's own move), on one page with Figure 1. The cost is a natural number
   that every replacement lowers; therefore replacements end and prizes are bounded. The claim names its optimizer;
   therefore the proof cannot be handed in by another.
4. *Checking the proof.* The conditions are statements of Lean 4, so the account has to check Lean proofs; therefore
   a checker of kernel typing as a circuit, a receiver that pins environment and goal itself, an argument that an
   accepted run means the statement (three universes, set model), and shards so that a long proof fits a fixed
   checker. Figure 2: Bob's eight shards and Alice's one move.
5. *Formal results.* Ten results, each with assumptions and scope; one table with declarations, axioms and the
   boundary to the Rust code; the list of what binds model and code.
6. *Measured costs.* What the receiver and the holder pay, from `benchmark.txt`. 7. *Related work.* 8. *Limitations.*
Appendix A: the 38 extracted Lean statements with source blobs.

**Where the old draft's material goes.**

| Old draft (`zolean-self-upgrading-contracts/main.tex`) | Goes to |
|---|---|
| Dead refinement, live floor (1) | body 2, Result 1 |
| Ransom counterexample and its refusal (1.1) | body 2, Result 2; the remedies become Results 3 and 4 |
| What a receiver checks, pinning, ordering (2) | body 4, Result 8 |
| From typing to truth, set model, compile cost (3) | body 4, Result 9; "does not prove a quadratic speedup" into the scope of Result 9 |
| Two-lot payment, static counts table, packing, budget (4) | body 2 and 3 as the stateless example; counts in Table 2 |
| Offline steward, three certificates, copies (5) | body 3 and 4, Results 4, 9, 10 |
| One signed move, sweep (6) | body 3 and 4, Result 10 |
| Measurements (7) | body 6, one table; the earlier cache path and the earlier holder test are left out of the body (history) and stay in `benchmark.txt` |
| Reproduction, claim verifier, source guide (8) | Limitations (reproduction paragraph) and `DEPOSIT.md` |
| Raw 7pt theorem boxes in the body | Appendix A only |
| New since the old draft | bounty accounting, payment to the named optimizer, the autonomous loop (Results 5 to 7), class-level invariants of `PanZk.Bushel.Meta`, related work with references, Figures 1 and 2 |
