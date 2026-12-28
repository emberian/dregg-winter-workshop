-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.VaultReceipt

/-!
# The rows that the verifier emitter reads

The room checks the full circuit before serialization. The image builder
reads a circuit without the construction hints. The reduced circuit has
the right fixed words, but using it as the full room would make the custody
header requirement impossible. File identity is separate from the parser
and projection results here.
-/

namespace SolanaLift.SolanaSquared.Whole.RecordedOpening

open Dsig.LastProof.Ext Dsig.Piop SolanaLift.LastProof
open PanZk.Zkvm.LastProofSteps (Circuit Hashing colsOf)

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

abbrev cap (R : Room Ext) (p : Plan) := Cap.capBytes p R.circuit R.hashing

/-- The fields kept in the circuit returned by `Cap.readRows`. The
correspondence of the file bytes to these fields is a separate input. -/
def rowsOnly (C : Circuit) : Circuit :=
  ⟨C.rows, C.k, C.words, C.base, [], [], C.stmt, 0, 0, [], 0, C.lanes⟩

/-- The program emitter can use the reduced circuit. The proof consumer
continues to use the checked circuit, including its header and hints. -/
theorem projection (R : Room Ext) (p : Plan) :
    colsOf (rowsOnly R.circuit) = colsOf R.circuit ∧
    Cap.capBytes p (rowsOnly R.circuit) R.hashing = cap R p ∧
    ∀ row b u, Cap.fixedCell (rowsOnly R.circuit) R.hashing row b u =
      Cap.fixedCell R.circuit R.hashing row b u := by
  have entries (b l n r : Nat) (a : Array UInt32) :
      Cap.entriesFrom (rowsOnly R.circuit) R.hashing.kinds b l n r a =
        Cap.entriesFrom R.circuit R.hashing.kinds b l n r a := by
    induction n generalizing r a with
    | zero => rfl
    | succ n ih =>
      rw [Cap.entriesFrom, Cap.entriesFrom, ih]
      rfl
  refine ⟨rfl, ?_, fun _ _ _ => rfl⟩
  have k : (rowsOnly R.circuit).k = R.circuit.k := rfl
  simp only [cap, Cap.capBytes, Cap.codeWords, k, entries]

/-- Requiring the raw rows-file projection to be the full custody room
would make the theorem inapplicable. Its header offset is always zero. -/
#tooth no_projected_room : ∀ (R : Room Ext) (book : List (BitVec 64)) (C : Circuit),
    CustodyRoom R book → R.circuit ≠ rowsOnly C := by
  intro R book C room eq
  have h := room.after
  rw [eq] at h
  exact absurd (show 8 ≤ 0 from h) (by decide)


private def reduced (parser : Cap.Rd (Circuit × Hashing)) : Prop :=
  ∀ i pair j, parser.run i = .ok (pair, j) → rowsOnly pair.1 = pair.1

private theorem reduced_bind {α : Type} {m : Cap.Rd α} {k : α → Cap.Rd (Circuit × Hashing)}
    (h : ∀ x, reduced (k x)) : reduced (m >>= k) := by
  intro i pair j r
  rw [StateT.run_bind] at r
  cases eq : m.run i with
  | error _ => rw [eq] at r; cases r
  | ok t =>
    rw [eq] at r
    exact h t.1 t.2 pair j r

private theorem reduced_if {P : Prop} [Decidable P] {a b : Cap.Rd (Circuit × Hashing)}
    (ha : reduced a) (hb : reduced b) : reduced (if P then a else b) := by
  split <;> assumption

private theorem reduced_abort {msg : String} {k : Unit → Cap.Rd (Circuit × Hashing)} :
    reduced ((throw msg : Cap.Rd Unit) >>= k) := by
  intro i pair j r
  cases r

private theorem reduced_pure {x : Circuit × Hashing} (h : rowsOnly x.1 = x.1) :
    reduced (pure x) := by
  intro i pair j r
  change Except.ok (ε := String) (x, i) = .ok (pair, j) at r
  cases r
  exact h

/-- The statement about the reader follows from its return value, for
every byte string on which the actual parser succeeds. -/
theorem parsed {src : ByteArray} {C : Circuit} {H : Hashing}
    (read : Cap.readRows src = .ok (C, H)) : rowsOnly C = C := by
  have strip : reduced (Cap.readRows.go src) := by
    dsimp only [Cap.readRows.go]
    repeat' first
      | (with_reducible apply reduced_abort)
      | ((with_reducible apply reduced_bind); intro)
      | (with_reducible apply reduced_if)
      | ((with_reducible apply reduced_pure); rfl)
  unfold Cap.readRows at read
  cases h : (Cap.readRows.go src).run 0 with
  | error _ => rw [h] at read; cases read
  | ok t =>
    rw [h] at read
    have same : t.1 = (C, H) := Except.ok.inj read
    have out := strip _ _ _ h
    rw [same] at out
    exact out

/-- A successful parse cannot stand in for the checked room itself. -/
#tooth no_raw_custody : ∀ (R : Room Ext) (book : List (BitVec 64)) (src : ByteArray) (H : Hashing),
    CustodyRoom R book → Cap.readRows src ≠ .ok (R.circuit, H) := by
  intro R book src H room eq
  exact no_projected_room R book R.circuit room (parsed eq).symm

/-- If the file carries the projection of the checked room, reading it
selects exactly the same columns, size and commitment as that room. -/
theorem parsed_image (R : Room Ext) (p : Plan) {src : ByteArray}
    (matchesRoom : Cap.readRows src = .ok (rowsOnly R.circuit, R.hashing)) :
    (Cap.readRows src).map (fun pair => (pair.1.k, colsOf pair.1, Cap.capBytes p pair.1 pair.2)) =
      .ok (R.circuit.k, colsOf R.circuit, cap R p) := by
  rw [matchesRoom]
  change Except.ok (ε := String) (R.circuit.k, colsOf (rowsOnly R.circuit),
    Cap.capBytes p (rowsOnly R.circuit) R.hashing) = _
  rw [(projection R p).2.1, (projection R p).1]

#assert_std_axioms projection no_projected_room parsed no_raw_custody parsed_image

end SolanaLift.SolanaSquared.Whole.RecordedOpening
