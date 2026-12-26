-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.EmittedCalls
import SolanaLift.LastProof.CallChecks

/-!
# A verifier execution across the cuts

The call trace below is at the `Exec` boundary. It records the selected bodies of
`inCalls`, the two copies bracketing each transaction boundary, and the last
write of the receipt. No value-level verdict is part of that trace.

A runtime that supplies such a trace must establish the provenance of the state
account and continuity of the proof bytes used in each call. The latter need
agree only where read. The heap is allowed to be completely fresh outside each
saved prefix. `Completed.facts` has the same conclusion and the same step contract
and definedness premises as `verifier_accepts`.
-/

namespace SolanaLift.LastProof
open Trjitt Trjitt.Sbpf SolanaLift.Asm

set_option autoImplicit false

set_option linter.constructorNameAsVariable false in
/-- A successful assembled call runs the selected part, between its own
`callFound` and `callLeft`, with all the subroutine indices of the emitted verifier. -/
theorem verifier_selected (p : Plan) (cap : ByteArray) (hp : MultiPlan p)
    (hsize : ((verifier p cap).functions[0]!).len ≤ 32767) {out : Assembled}
    (ha : assemble (verifier p cap).functions (verifier p cap).data = .ok out)
    {vm v : VmState} {s : St} (R : VRel vm s) (hpc : vm.pc = 0) (hfr : vm.frames = #[])
    {k : Nat} (h : runFuel out.prog (Refine.asmHandler (.ofProgram out.prog)) k vm = .halt .ok v)
    {i : Nat} {body : Code}
    (frame : ParserFrame (verifier p cap).functions (circuitName p cap) (savedSize p cap) (pieceCodes p cap)
      (.all ((lastPiece p cap).map Step.code)) i s)
    (found : ((pieceCodes p cap).map Prod.fst ++ [.all ((lastPiece p cap).map Step.code)])[i]? = some body)
    (fit : callByte i < 2^31) :
    ∃ s' u v' t', Selected (verifier p cap).functions (circuitName p cap) (pieceCodes p cap) i body s' u v' t' ∧
      (i = (pieceCodes p cap).length → t'.mem = memOf v.mem) := by
  obtain ⟨C, straight⟩ := calls_checked p cap hp hsize
  have ok : (verifier p cap).functions.all Code.ok = true :=
    List.all_eq_true.mpr fun c hc => by
      have := List.all_eq_true.mp C c hc; simp only [codeChecked, Bool.and_eq_true] at this; exact this.1.1
  have short : (verifier p cap).functions.all Code.short = true :=
    List.all_eq_true.mpr fun c hc => by
      have := List.all_eq_true.mp C c hc; simp only [codeChecked, Bool.and_eq_true] at this; exact this.1.2
  have hd : (verifier p cap).functions.all Code.described = true :=
    List.all_eq_true.mpr fun c hc => by
      have := List.all_eq_true.mp C c hc; simp only [codeChecked, Bool.and_eq_true] at this; exact this.2
  have prog := (assemble_is ha ok short).1
  obtain ⟨_, _, _, x, _, after, _⟩ := prog.accepts_exec hd (verifier_first p cap hp)
    (by simp only [Code.straight, straight, Bool.and_self]) R hpc hfr h
  obtain ⟨_, _, _, x, clear, _⟩ := exec_seq x
  obtain ⟨s', u, v', t', sel, end_⟩ := inCalls_selected x frame found fit
  refine ⟨s', u, v', t', sel, fun hi => ?_⟩
  obtain ⟨-, eq⟩ := exec_ops clear (fun _ e => by cases e)
  rw [end_ hi, after.mem, eq]
  rfl

/-- A receipt carries the actual selected executions and account observations.
Its first call starts with the input memory `I`, at the first body. -/
structure Receipt (p : Plan) (cap : ByteArray) (I state : Bytes) (base : UInt64) : Prop where
  plan : MultiPlan p
  trace : ∃ s u : St, u.mem.byte = I ∧
    EmittedCalls (envOf p cap false) (verifier p cap).functions (circuitName p cap) (pieceCodes p cap)
      I state base (lastPiece p cap) (pieces p cap) (initV I) 0 s u

theorem Receipt.chain {p : Plan} {cap : ByteArray} {I state : Bytes} {base : UInt64}
    (h : Receipt p cap I state base) :
    CallChain (envOf p cap false) (verifier p cap).functions I state base (lastPiece p cap)
      (pieces p cap) (initV I) I := by
  obtain ⟨s, u, first, tr⟩ := h.trace
  have hn : (circuitName p cap).length = 4 := by simp [circuitName]
  have x := tr.chain hn ⟨[], rfl, (List.nil_append (pieceCodes p cap)).symm⟩
  rw [first] at x
  exact x

def Completed (p : Plan) (cap : ByteArray) (I : Bytes) : Prop :=
  ∃ state base, Receipt p cap I state base

theorem Receipt.checked {p : Plan} {cap : ByteArray} {I state : Bytes} {base : UInt64}
    (h : Receipt p cap I state base) :
    get64 state base = 2 ∧ ∀ j, j < statementWords →
      get64 state (base + adr (saidAt + 8*j)) = get64 I (adr (statementAt + 8*j)) :=
  h.chain.checked

private theorem run_pieces {E : Env} {fs : List Code} {I state : Bytes}
    {base : UInt64} {last l : List Step} {xs : List (List Step × Nat)}
    (tr : CallChain E fs I state base last xs (initV I) I)
    (K : ∀ st, st.isPart = false → StepOk E fs st)
    (B : CutCoverage E I (initV I) xs)
    (placed : InPlace E fs l)
    (shape : (xs.map Prod.fst).flatten ++ last = l)
    (ok : (runV E I l (initV I)).ok) : (runV E I l (initV I)).facts := by
  subst l
  exact tr.simulates K placed B (rep_init I) trivial ok

set_option linter.constructorNameAsVariable false in
/-- A completed execution establishes exactly the facts of the uncut steps. -/
theorem Completed.facts {p : Plan} {cap : ByteArray} {I : Bytes} (h : Completed p cap I)
    (K : ∀ st, st.isPart = false → StepOk (envOf p cap false) (verifier p cap).functions st)
    (ok : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).ok) :
    (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).facts := by
  have receipt := h.choose_spec.choose_spec
  have tr := receipt.chain
  have shape := pieces_flatten p cap receipt.plan
  have hp : InPlace (envOf p cap false) (verifier p cap).functions (mainSteps p cap false) :=
    mainSteps_placed p cap false
  have B : CutCoverage (envOf p cap false) I (initV I) (pieces p cap) :=
    pieces_saved p cap receipt.plan I
  generalize mainSteps p cap false = l at hp shape ok ⊢
  generalize pieces p cap = xs at tr B shape
  generalize lastPiece p cap = last at tr shape
  generalize (verifier p cap).functions = fs at K tr hp
  generalize envOf p cap false = E at K tr B hp ok ⊢
  exact run_pieces tr K B hp shape ok

#assert_std_axioms SolanaLift.LastProof.verifier_selected SolanaLift.LastProof.Completed.facts SolanaLift.LastProof.Receipt.checked

end SolanaLift.LastProof
