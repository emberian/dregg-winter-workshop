
section model16
open Dsig.Compiler.Arx
variable (m : Model) (hb : m.bytes.length < 2 ^ 64 - 1)
include hb

omit hb in
theorem arxOuts_stop (C : Type) [Src C] (pk q f fo r ad o j n : UInt64) (h : ¬ j < n) :
    arxOuts C pk q f fo r ad o j n = true := by
  rw [arxOuts]; simp [h]

omit hb in
theorem arxOuts_step (C : Type) [Src C] (pk q f fo r ad o j n : UInt64) (h : j < n) :
    arxOuts C pk q f fo r ad o j n
      = ((if pk == 1 then
            portW C fo r j == (regW C pk q f r ad (u32At C (o + 8 * j))
              ||| ((if 2 * j + 1 < u32At C (q + 20) then regW C pk q f r ad (u32At C (o + 8 * j + 4)) else 0) <<< 32))
          else (portW C fo r j &&& wmask (u32At C (q + 8))) == regW C pk q f r ad (u32At C (o + 4 * j)))
        && arxOuts C pk q f fo r ad o (j + 1) n) := by
  rw [arxOuts, dif_pos h]
  dsimp only
  generalize (if pk == 1 then
            portW C fo r j == (regW C pk q f r ad (u32At C (o + 8 * j))
              ||| ((if 2 * j + 1 < u32At C (q + 20) then regW C pk q f r ad (u32At C (o + 8 * j + 4)) else 0) <<< 32))
          else (portW C fo r j &&& wmask (u32At C (q + 8))) == regW C pk q f r ad (u32At C (o + 4 * j))) = b
  cases b <;> rfl

open Classical in
/-- **The outputs of an `arx` instance in place**: the low `w` bits of each output word are the
register the program names. -/
theorem at_arxOuts0 {w : Nat} (hw : w = 32 ∨ w = 64) (q f fo r ad : UInt64) (R : List (BitVec w)) (nR : Nat)
    (hR : RegsOk m 0 q f r ad R nR) (hq8 : u32At (M m) (q + 8) = UInt64.ofNat w)
    (outs : List Nat) (ho : ∀ x ∈ outs, x < nR ∧ x < 2 ^ 32) (hn : outs.length < 2 ^ 32)
    (ow : Nat → BitVec 64) (how : ∀ j, j < outs.length → (portW (M m) fo r (UInt64.ofNat j)).toBitVec = ow j)
    (o : UInt64) (l : List UInt8) (h : At m o (outs.flatMap u32Bytes ++ l)) :
    ∀ e j, j + e = outs.length →
      arxOuts (M m) 0 q f fo r ad o (UInt64.ofNat j) (UInt64.ofNat outs.length)
        = decide (∀ k, j ≤ k → (hk : k < outs.length) → (ow k).setWidth w = R.getD outs[k] 0) := by
  have hl := at_len m h
  rw [List.length_append, flatMap_u32_len] at hl
  intro e
  induction e with
  | zero =>
    intro j hj
    rw [arxOuts_stop _ _ _ _ _ _ _ _ _ _ (by rw [UInt64.lt_iff_toNat_lt]; simp <;> omega)]
    symm; apply decide_eq_true; intro k h1 hk; omega
  | succ e ih =>
    intro j hj
    have hlt : UInt64.ofNat j < UInt64.ofNat outs.length := by rw [UInt64.lt_iff_toNat_lt]; simp <;> omega
    rw [arxOuts_step _ _ _ _ _ _ _ _ _ _ hlt]
    simp only [show ((0 : UInt64) == 1) = false from rfl, Bool.false_eq_true, ite_false]
    have hj1 : UInt64.ofNat j + 1 = UInt64.ofNat (j + 1) := by apply UInt64.toNat_inj.1; simp <;> omega
    rw [hj1, ih (j + 1) (by omega), hq8]
    have hjl : j < outs.length := by omega
    have hidx := at_u32s m hb outs (fun x hx => (ho x hx).2) o l h j hjl (o + 4 * UInt64.ofNat j)
      (by rw [UInt64.toNat_add, UInt64.toNat_mul]; simp <;> omega)
    rw [hidx]
    have hreg := hR outs[j] (ho _ (List.getElem_mem hjl)).1
    have hcur : ((portW (M m) fo r (UInt64.ofNat j) &&& wmask (UInt64.ofNat w)) == regW (M m) 0 q f r ad (UInt64.ofNat outs[j]))
        = decide ((ow j).setWidth w = R.getD outs[j] 0) := by
      apply Bool.eq_iff_iff.2
      rw [beq_iff_eq, decide_eq_true_iff]
      unfold Rep at hreg
      constructor
      · intro e; apply BitVec.eq_of_toNat_eq
        rw [← hreg, ← e, and_wmask w hw, BitVec.toNat_setWidth, ← how j hjl, UInt64.toNat_toBitVec]
      · intro e; apply UInt64.toNat_inj.1
        rw [hreg, ← e, and_wmask w hw, BitVec.toNat_setWidth, ← how j hjl, UInt64.toNat_toBitVec]
    rw [hcur]
    apply Bool.eq_iff_iff.2
    simp only [Bool.and_eq_true, decide_eq_true_iff]
    constructor
    · rintro ⟨h0, hrest⟩ k h1 hk
      by_cases e : k = j
      · subst e; exact h0
      · exact hrest k (by omega) hk
    · intro hall; exact ⟨hall j (Nat.le_refl _) hjl, fun k h1 hk => hall k (by omega) hk⟩

end model16
