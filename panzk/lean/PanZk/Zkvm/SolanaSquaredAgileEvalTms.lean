-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileEval
import PanZk.Zkvm.SolanaSquaredAgileAst

/-!
# Region 16 mode 3 checks an array against a list of terms

The return is the final packed counter shifted right by two. The heap
address also uses word arithmetic. Neither a carry of zero nor the end
of a tape says anything about the contents of the following heap cells.
-/

namespace PanZk.Zkvm.SolanaSquared.Agile

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.ZkLean.AgileVerifier

set_option autoImplicit false

def TmsAt (mem : Heap) : Word → Tms → Prop
  | p, .nil => (mem p).1 = 17#64
  | p, .cons t ts => (mem p).1 = 18#64 ∧ TmAt mem (mem (p + 1#64)).1 t ∧
      TmsAt mem (mem (p + 1#64)).2 ts

def tmsLength : Tms → Nat
  | .nil => 0
  | .cons _ ts => tmsLength ts + 1

/-- The verifier's zero-extended table on the actual interpreter tapes. -/
noncomputable def evalTable (I : Interp) (tp : Nat → Nat → Nat) (ts : Tms) : Nat → Nat :=
  tab I.H I.alu I.sg I.ex tp ts zeros

/-- An output array of the specified length. The zero extension is semantic. -/
def outputTable (mem : Heap) (base : Word) (len i : Nat) : Nat :=
  if i < len then (recAt mem (base + (BitVec.ofNat 64 i <<< 1))).nat else 0

variable {mem : Heap} {sponge : SpongeRel} {H : Comp} {Q : Asked}
  {p base tb cnt out : Word} {ts : Tms}

namespace Ast

open PanZk.ZkLean.KernelPrelude (k)
open PanZk.ZkLean.AgileVerifierEnv
open PanZk.ZkLean.SemVmBook (Sponge64 Block64 exprBounded64)
open PanZk.ZkLean.SemVmBookSound (HashEvent exprHashBlocks)
open Contract (Nm)

def RegTms : Tms → Prop
  | .nil => True
  | .cons t ts => RegTm t ∧ RegTms ts

theorem regs_tms_of_blocks {F : Sponge64}
    (h : (exprHashBlocks F .empty (tmsE ts)).length < 2 ^ 64) : RegTms ts := by
  induction ts with
  | nil => trivial
  | cons t ts ih =>
    simp only [tmsE, exprHashBlocks, List.length_cons, List.length_append] at h
    exact ⟨regs_tm_of_blocks (H := F) (t := t) (by omega), ih (by omega)⟩

theorem tms_bounded (xs : Tms) : exprBounded64 (tmsE xs) := by
  induction xs <;> simp only [tmsE, exprBounded64, k, tm_bounded, *, and_true] <;>
    exact ⟨by decide, fun _ h => by cases h⟩

theorem Shape.tms (h : Shape mem p (tmsE ts)) (reg : RegTms ts) : TmsAt mem p ts := by
  induction ts generalizing p with
  | nil =>
    rw [tmsE] at h
    cases h with
    | tmsNil tag => exact tag
  | cons t ts ih =>
    rw [tmsE] at h
    generalize ea : tmE t = a, eb : tmsE ts = b at h
    cases h with
    | tmsCons tag ha hb =>
      obtain ⟨first, rest⟩ := reg
      rw [← ea] at ha
      rw [← eb] at hb
      exact ⟨tag, ha.tm first, ih hb rest⟩

theorem Checked.tmsAt {F : Sponge64} {R : Block64 → Prop} {d : Dg}
    (read : Checked F R mem p d) (name : Nm F R d (tmsE ts))
    (reg : RegTms ts) (nb : ¬ HashEvent F R) : TmsAt mem p ts :=
  (read.bind name (tms_bounded ts) nb).tms reg

#assert_std_axioms regs_tms_of_blocks tms_bounded Shape.tms Checked.tmsAt

end Ast

private theorem output_succ (mem : Heap) (base : Word) (len i : Nat) :
    outputTable mem base (len + 1) (i + 1) = outputTable mem (base + 2#64) len i := by
  have step : base + (BitVec.ofNat 64 (i + 1) <<< 1) =
      base + 2#64 + (BitVec.ofNat 64 i <<< 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
    omega
  simp only [outputTable, Nat.succ_lt_succ_iff, step]

theorem outputTable_lt (mem : Heap) (base : Word) (len i : Nat) :
    outputTable mem base len i < 2 ^ 256 := by
  unfold outputTable
  split
  · exact Dg.nat_lt _
  · decide

theorem evalTape_state (mem : Heap) (tb : Word) :
    evalTape mem tb 0 = outputTable mem (mem tb).1 (mem tb).2.toNat := by
  funext i
  simp [evalTape, outputTable]

private theorem bump (cnt : Word) :
    ((((cnt + 1#64) <<< 2) ||| 3#64) >>> 2).toNat = (cnt.toNat + 1) % 2 ^ 62 := by
  rw [(pack_three _).2, BitVec.toNat_add]
  exact Nat.mod_mod_of_dvd _ (by decide : 2 ^ 62 ∣ 2 ^ 64)

/-- No size premise. The equality covers every item and the zero extension. -/
theorem TmsWalk.eval (hs : IsComp H Q sponge)
    (walk : TmsWalk mem sponge tb p base cnt out) (shape : TmsAt mem p ts)
    (small : cnt.toNat < 2 ^ 62) :
    out.toNat = (cnt.toNat + tmsLength ts) % 2 ^ 62 ∧
    evalTable (bookInterp H Q) (evalTape mem tb) ts = outputTable mem base (tmsLength ts) := by
  induction ts generalizing p base cnt with
  | nil =>
    change (mem p).1 = 17#64 at shape
    cases walk with
    | nil =>
      refine ⟨(Nat.mod_eq_of_lt small).symm, ?_⟩
      funext i
      exact (ite_eq_right (Nat.not_lt_zero i) : outputTable mem base 0 i = 0).symm
    | cons tag => rw [shape] at tag; contradiction
  | cons t ts ih =>
    obtain ⟨tag, head, tail⟩ := shape
    cases walk with
    | nil wrong => rw [tag] at wrong; contradiction
    | cons _ sub eq rest =>
      obtain ⟨count, table⟩ := ih rest tail (by rw [bump]; exact Nat.mod_lt _ (by decide))
      refine ⟨?_, ?_⟩
      · rw [count, bump, Nat.mod_add_mod, tmsLength]
        congr 1
        omega
      · funext i
        cases i with
        | zero =>
          have h := evalTm_eval hs head (sub.term eq)
          rw [evalRegs_zero, zerosC_eq, eval_val] at h
          rw [tmsLength, outputTable, ite_eq_left (Nat.zero_lt_succ _)]
          simp only [BitVec.zero_shiftLeft, BitVec.add_zero]
          exact h.symm
        | succ i =>
          rw [tmsLength, output_succ]
          exact congrFun table i

/-- The initial call made by both Init and Improve. -/
def TmsCall (mem : Heap) (sponge : SpongeRel) (p tb base out : Word) : Prop :=
  ∃ fuel left, BookSem agileBook mem sponge
    ⟨16#64, 3#64, p, fuel, out, left, 0#64, [tb, base, 0#64, 0#64]⟩

/-- Retain the tape and array from the enabled call, forgetting only fuel. -/
theorem TmsCall.of_run {fuel left : Word} (run : BookSem agileBook mem sponge
    ⟨16#64, 3#64, p, fuel, out, left, 0#64, [tb, base, 0#64, 0#64]⟩) :
    TmsCall mem sponge p tb base out := ⟨fuel, left, run⟩

theorem TmsCall.walk (hs : IsComp H Q sponge) (call : TmsCall mem sponge p tb base out) :
    TmsWalk mem sponge tb p base 0#64 out := by
  obtain ⟨_, _, sem⟩ := call
  simpa [dgAt] using auxLoop_terms hs sem rfl rfl (by change 3#64 &&& 3#64 = 3#64; decide)

/-- The length is exact modulo the counter width. Item values fit four words. -/
theorem evalTms_eval (hs : IsComp H Q sponge) (call : TmsCall mem sponge p tb base out)
    (shape : TmsAt mem p ts) :
    out.toNat = tmsLength ts % 2 ^ 62 ∧ out.toNat < 2 ^ 62 ∧
    evalTable (bookInterp H Q) (evalTape mem tb) ts = outputTable mem base (tmsLength ts) ∧
    ∀ i, evalTable (bookInterp H Q) (evalTape mem tb) ts i < 2 ^ 256 := by
  obtain ⟨count, table⟩ := (call.walk hs).eval hs shape (by decide)
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add] at count
  rw [table]
  exact ⟨count, count.symm ▸ Nat.mod_lt _ (by decide), rfl, outputTable_lt mem base _⟩

#assert_std_axioms evalTape_state outputTable_lt TmsWalk.eval TmsCall.of_run TmsCall.walk evalTms_eval

end PanZk.Zkvm.SolanaSquared.Agile
