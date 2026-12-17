import Dsig.ConcreteSecurity.EvmJoinSplitPlan

/-!
# The small-table rows of the SemVM hiding opening

`panzk-zkvm` opens the hiding table of a turn or a batch of turns (up to `2^24` bits) under rows
of its own instead of the plan table's (`panzk/crates/panzk-zkvm/src/sem_vm.rs`,
`SMALL_TABLE_ROWS` and `COMPACT_TABLE_ROWS`, tried smallest first): one fold stage up to `2^22`
bits, two at `2^23` and `2^24`, the rest of the polynomial sent as the final message.

* `semTurnRows`: no grinding, at both targets (`SemHidingPolicy::Standard` at `Standard128` and
  at `Everyday80`); rate `2^-6` up to `2^23` bits, 90 or 91 queries (`Qrom128`), 65 or 66
  (`Classical128`); rate `2^-5` at `2^24`, 108 (`Qrom128`) and 79 (`Classical128`).
* `semCompactRows`: rate `2^-9` at `Qrom128`, 58 queries (`SemHidingPolicy::Compact`); the
  `2^20` row is `evmJoinSplit`.

Every row is a valid shape that meets its target under the accounting of
`Dsig.ConcreteSecurity.BinPcsPlan` and misses it with one query fewer (`semTurnRows_check`), so it
has the verifier statement `Row.OpeningSound` (`semTurnRows_opening`), conditional as that
statement is on `CWYZ26_AffineBaseFoldSound` at the row's shape. Every row's queries leave five
words of the hiding plan's pad block of `2^⌈log2 (q + 2)⌉` words (`semTurnRows_pad`), the
count `Dsig.Crypto.UniformZkWholeProofHvzk` needs behind an unopened sibling. The lines pinned at
the end are recomputed from the Rust rows by
`panzk/crates/panzk-zkvm/tests/sem_vm_turn_cost.rs` (`the_small_table_rows_are_the_lean_rows`).

Not stated here: the hiding of the whole proof at these rows (the general-position ranks are
checked by the prover on every opening, `UniformPlan::general_position`), and the reduced fiber
encoding, which is a change of wire format that the verifier undoes before its checks.
-/

namespace Dsig.ConcreteSecurity.BinPcsPlan

set_option exponentiation.threshold 8192

/-- `SMALL_TABLE_ROWS` at `Qrom128` and at `Classical128`. -/
def semTurnRows : List Row :=
  [ ⟨19, .qrom128, 6, [5], 8, 0, 137537, 1233, 64400, 91⟩,
    ⟨19, .classical128, 6, [5], 8, 0, 137537, 1233, 64400, 66⟩,
    ⟨20, .qrom128, 6, [5], 9, 0, 135585, 6445, 467756, 90⟩,
    ⟨20, .classical128, 6, [5], 9, 0, 135585, 6445, 467756, 66⟩,
    ⟨21, .qrom128, 6, [6], 9, 0, 135585, 6445, 467756, 90⟩,
    ⟨21, .classical128, 6, [6], 9, 0, 135585, 6445, 467756, 66⟩,
    ⟨22, .qrom128, 6, [6], 10, 0, 134241, 112493, 11386187, 90⟩,
    ⟨22, .classical128, 6, [6], 10, 0, 134241, 112493, 11386187, 65⟩,
    ⟨23, .qrom128, 6, [5, 3], 9, 0, 135585, 6445, 467756, 90⟩,
    ⟨23, .classical128, 6, [5, 3], 9, 0, 135585, 6445, 467756, 66⟩,
    ⟨24, .qrom128, 5, [6, 3], 9, 0, 191553, 3107, 155001, 108⟩,
    ⟨24, .classical128, 5, [6, 3], 9, 0, 191553, 3107, 155001, 79⟩ ]

/-- `COMPACT_TABLE_ROWS` at `Qrom128`. -/
def semCompactRows : List Row :=
  [ ⟨19, .qrom128, 9, [5], 8, 16, 48729, 4117, 634547, 58⟩,
    evmJoinSplit,
    ⟨21, .qrom128, 9, [6], 9, 16, 48013, 13328, 2852120, 58⟩ ]

/-- The pad block of a hiding plan at `q` queries has `2^(padBits q)` words
(`UniformPlan::from_params`: `(q + 2).next_power_of_two()`). -/
def padBits (q : Nat) : Nat := Nat.log2 (q + 1) + 1

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem semTurnRows_check : (semTurnRows ++ semCompactRows).all (fun r => r.meets && r.tight) = true := by
  decide +kernel

/-- Every small-table row has the opening's verifier statement and meets `2^-128` at its target. -/
theorem semTurnRows_opening (r : Row) (hr : r ∈ semTurnRows ++ semCompactRows) :
    r.OpeningSound ∧ r.soundness ≤ Frac.twoNeg 128 := by
  have h := List.all_eq_true.mp semTurnRows_check r hr
  simp only [Bool.and_eq_true] at h
  have h128 := List.all_eq_true.mp
    (by decide : (semTurnRows ++ semCompactRows).all (fun r => decide (128 ≤ r.soundnessBits)) = true) r hr
  exact ⟨Row.openingSound_of_meets h.1, Row.soundness_le_of_meets h.1 (of_decide_eq_true h128)⟩

/-- Every small-table row leaves five words of its pad block beyond the opened fibers. -/
theorem semTurnRows_pad :
    (semTurnRows ++ semCompactRows).all (fun r => decide (r.queries + 5 ≤ 2 ^ padBits r.queries)) = true := by
  decide

#assert_std_axioms semTurnRows_opening semTurnRows_pad

/--
info: binpcs n=19 target=q rate=6 folds=5 final=8 pow=0 theta=137537 m=1233 D=64400 q=91 k=18
binpcs n=19 target=c rate=6 folds=5 final=8 pow=0 theta=137537 m=1233 D=64400 q=66 k=18
binpcs n=20 target=q rate=6 folds=5 final=9 pow=0 theta=135585 m=6445 D=467756 q=90 k=19
binpcs n=20 target=c rate=6 folds=5 final=9 pow=0 theta=135585 m=6445 D=467756 q=66 k=19
binpcs n=21 target=q rate=6 folds=6 final=9 pow=0 theta=135585 m=6445 D=467756 q=90 k=20
binpcs n=21 target=c rate=6 folds=6 final=9 pow=0 theta=135585 m=6445 D=467756 q=66 k=20
binpcs n=22 target=q rate=6 folds=6 final=10 pow=0 theta=134241 m=112493 D=11386187 q=90 k=21
binpcs n=22 target=c rate=6 folds=6 final=10 pow=0 theta=134241 m=112493 D=11386187 q=65 k=21
binpcs n=23 target=q rate=6 folds=5,3 final=9 pow=0 theta=135585 m=6445 D=467756 q=90 k=23
binpcs n=23 target=c rate=6 folds=5,3 final=9 pow=0 theta=135585 m=6445 D=467756 q=66 k=23
binpcs n=24 target=q rate=5 folds=6,3 final=9 pow=0 theta=191553 m=3107 D=155001 q=108 k=24
binpcs n=24 target=c rate=5 folds=6,3 final=9 pow=0 theta=191553 m=3107 D=155001 q=79 k=24
binpcs n=19 target=q rate=9 folds=5 final=8 pow=16 theta=48729 m=4117 D=634547 q=58 k=19
binpcs n=20 target=q rate=9 folds=6 final=8 pow=18 theta=48729 m=4117 D=634547 q=58 k=20
binpcs n=21 target=q rate=9 folds=6 final=9 pow=16 theta=48013 m=13328 D=2852120 q=58 k=21
-/
#guard_msgs in
#eval IO.println ("\n".intercalate ((semTurnRows ++ semCompactRows).map Row.line))

end Dsig.ConcreteSecurity.BinPcsPlan
