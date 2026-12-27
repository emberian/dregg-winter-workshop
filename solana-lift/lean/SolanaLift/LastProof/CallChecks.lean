-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.Cuts

/-!
# The code checks for a chunked verifier

The emitter checks that the main function fits 32767 slots. Every jump of the
dispatcher crosses a proper subterm of that function. Check its registers and
instructions independently of lengths, then use that one bound for all jumps.
-/

namespace SolanaLift.LastProof
open Trjitt.Sbpf SolanaLift.Asm

set_option autoImplicit false

/-- The fragment used by the dispatcher and the steps. -/
private def ordinary : Code → Bool
  | .ops xs => (Code.ops xs).ok && (Code.ops xs).described
  | .seq a b => ordinary a && ordinary b
  | .unless c b | .loop b c => c.ok && ordinary b
  | .call _ => true
  | _ => false

private theorem ordinary_code (c : Code) (h : ordinary c = true) (l : c.len ≤ 32767) :
    c.ok = true ∧ c.described = true ∧ c.outs = [] ∧ c.straight = true := by
  induction c with
  | ops xs => exact ⟨(Bool.and_eq_true_iff.mp h).1, (Bool.and_eq_true_iff.mp h).2, rfl, rfl⟩
  | call => exact ⟨rfl, rfl, rfl, rfl⟩
  | seq a b ia ib =>
    simp only [ordinary, Bool.and_eq_true] at h
    simp only [Code.len] at l
    obtain ⟨oa, da, ra, sa⟩ := ia h.1 (by omega)
    obtain ⟨ob, db, rb, sb⟩ := ib h.2 (by omega)
    simp [Code.ok, Code.described, Code.outs, Code.straight, oa, da, ra, sa, ob, db, rb, sb]
  | «unless» c b ih | loop b c ih =>
    simp only [ordinary, Bool.and_eq_true] at h
    simp only [Code.len] at l
    obtain ⟨o, d, r, s⟩ := ih h.2 (by omega)
    simp [Code.ok, Code.described, Code.outs, Code.straight, h.1, o, d, r, s, show b.len < 32767 by omega]
  | ret | «guard» | ite => cases h

private theorem ordinary_step (s : Step) : ordinary s.code = true := by
  cases s
  case name ws => exact Bool.and_eq_true_iff.mpr ⟨name_ok ws, name_described ws⟩
  all_goals rfl

private theorem ordinary_steps : ∀ l : List Step, ordinary (Code.all (l.map Step.code)) = true
  | [] => rfl
  | [s] => ordinary_step s
  | s :: t :: l => Bool.and_eq_true_iff.mpr ⟨ordinary_step s, ordinary_steps (t :: l)⟩

/-- The two dispatcher shapes, symbolic in the name, sizes and bodies. -/
private theorem ordinary_two (a b c d : UInt64) (used n : Nat) (first last : Code) :
    ordinary (inCalls [a, b, c, d] statementBytes used [(first, n)] last false) =
      ((ordinary first && true) && (ordinary last && true)) := by kernel_rfl

private theorem ordinary_three (a b c d : UInt64) (used n m : Nat) (first middle last : Code) :
    ordinary (inCalls [a, b, c, d] statementBytes used [(first, n), (middle, m)] last false) =
      ((ordinary first && true) && ((ordinary middle && true) && (ordinary last && true))) := by kernel_rfl

private theorem ordinary_calls (p : Plan) (cap : ByteArray) (hp : MultiPlan p) :
    ordinary (inCalls (circuitName p cap) statementBytes (savedSize p cap) (pieceCodes p cap)
      (.all ((lastPiece p cap).map Step.code)) false) = true := by
  have len : (pieces p cap).length = 1 ∨ (pieces p cap).length = 2 := by
    rw [pieces_length p cap hp]
    obtain ⟨q, hq, e⟩ := hp
    rw [e]
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact .inl rfl | exact .inr rfl
  unfold pieceCodes
  generalize pieces p cap = ps at len ⊢
  have hn : (circuitName p cap).length = 4 := by simp [circuitName]
  generalize circuitName p cap = name at hn ⊢
  obtain _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨_, _⟩⟩⟩⟩⟩ := name <;> try simp at hn
  rcases ps with _ | ⟨⟨first, n⟩, _ | ⟨⟨middle, m⟩, _ | ⟨_, _⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at len
  all_goals first
    | omega
    | simp only [List.map_cons, List.map_nil, ordinary_two, ordinary_three, ordinary_steps, Bool.and_self]

private noncomputable def tailOk (p : Plan) (cap : ByteArray) : Bool :=
  let r := (CutTrace.Fast.mainG p (circuitName p cap) rootTable.size).run { marks := false, partsAt := fParts p }
  r.1.1.all codeChecked && [roundF (p.nch + 1), roundF 5, shiftF].all codeChecked

set_option maxHeartbeats 1000000 in
private theorem tailOk_of_plan (p : Plan) (cap : ByteArray) (hp : MultiPlan p) :
    tailOk p cap = true := by
  obtain ⟨q, hq, e⟩ := hp
  generalize p.cols = cols at e
  subst p
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> rcases cols with _ | ⟨l, r⟩ <;> kernel_rfl

private theorem query_checks (p : Plan) (cap : ByteArray) (hp : MultiPlan p) :
    ((built p cap false).1.1.all codeChecked && [roundF (p.nch + 1), roundF 5, shiftF].all codeChecked) = true := by
  have h := CutTrace.same_mainG p (circuitName p cap) rootTable.size { marks := false, partsAt := fParts p }
  rw [show CutTrace.rev { marks := false, partsAt := fParts p } = { marks := false, partsAt := fParts p } by rfl] at h
  have first := congrArg (fun r => r.1.1) h
  have chk := tailOk_of_plan p cap hp
  dsimp only [tailOk] at chk
  unfold built
  rw [← first]
  exact chk

private theorem checks_tail (p : Plan) (cap : ByteArray) (hp : MultiPlan p) :
    (verifier p cap).functions.tail.all codeChecked = true := by
  obtain ⟨hq, hr⟩ := Bool.and_eq_true_iff.mp (query_checks p cap hp)
  rw [verifier_tail p cap false]
  simp only [List.all_append, fixed_checked, hq, hr, Bool.true_and]
  exact List.all_eq_true.mpr fun c hc => by
    obtain ⟨l, rfl⟩ := (built_outer p cap false).parts c hc
    exact steps_checked l

private theorem head_code {fs : List Code} {c : Code} (h : fs[0]? = some c) :
    fs = c :: fs.tail ∧ fs[0]! = c := by
  cases fs with
  | nil => contradiction
  | cons f fs =>
    have : f = c := Option.some.inj h
    subst c
    exact ⟨rfl, rfl⟩

/-- All premises on generated code for converting `runFuel` to a call of
the dispatcher, from the very length test in `SolanaLiftLastProof.program`. -/
theorem calls_checked (p : Plan) (cap : ByteArray) (hp : MultiPlan p)
    (hsize : ((verifier p cap).functions[0]!).len ≤ 32767) :
    (verifier p cap).functions.all codeChecked = true ∧
      (inCalls (circuitName p cap) statementBytes (savedSize p cap) (pieceCodes p cap)
        (.all ((lastPiece p cap).map Step.code)) false).straight = true := by
  obtain ⟨he, hl⟩ := head_code (verifier_first p cap hp)
  rw [hl, Code.len] at hsize
  obtain ⟨o, d, r, s⟩ := ordinary_code _ (ordinary_calls p cap hp) (by omega)
  refine ⟨?_, s⟩
  rw [he, List.all_cons, checks_tail p cap hp]
  simp only [codeChecked, Code.ok, Code.short, Code.described, Code.outs, o, d, r]
  rfl

#assert_std_axioms SolanaLift.LastProof.calls_checked

end SolanaLift.LastProof
