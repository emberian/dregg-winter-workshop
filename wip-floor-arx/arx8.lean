
section model17
open Dsig.Compiler.Arx
variable (m : Model) (hb : m.bytes.length < 2 ^ 64 - 1)
include hb

omit hb in
theorem pack_or (lo hi : UInt64) (vlo vhi : BitVec 32) (hlo : Rep lo vlo) (hhi : Rep hi vhi) :
    (lo ||| (hi <<< 32)).toBitVec = Dsig.Compiler.SlabCall.pack2 vlo vhi := by
  unfold Rep at hlo hhi
  unfold Dsig.Compiler.SlabCall.pack2
  apply BitVec.eq_of_toNat_eq
  have h1 := vlo.isLt; have h2 := vhi.isLt
  rw [UInt64.toNat_toBitVec, UInt64.toNat_or, UInt64.toNat_shiftLeft, BitVec.toNat_append_eq_mul_add, hlo, hhi]
  simp only [show (32 : UInt64).toNat % 64 = 32 from rfl]
  rw [Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; calc vhi.toNat * 2 ^ 32 < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right h2 (by decide)
      _ = 2 ^ 64 := by decide), Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt h1, Nat.shiftLeft_eq]

/-- The value word `j` of a packed output list holds: its two registers, the high one `0` past the end. -/
def packAt (R : List (BitVec 32)) (outs : List Nat) (j : Nat) : BitVec 64 :=
  Dsig.Compiler.SlabCall.pack2 (R.getD (outs.getD (2 * j) 0) 0)
    (if 2 * j + 1 < outs.length then R.getD (outs.getD (2 * j + 1) 0) 0 else 0)

open Classical in
/-- **The outputs of an `arx2` instance in place**: every output word is its two registers. -/
theorem at_arxOuts1 (q f fo r ad : UInt64) (R : List (BitVec 32)) (nR : Nat)
    (hR : RegsOk m 1 q f r ad R nR) (outs : List Nat) (hq20 : u32At (M m) (q + 20) = UInt64.ofNat outs.length)
    (ho : ∀ x ∈ outs, x < nR ∧ x < 2 ^ 32) (hn : outs.length < 2 ^ 32) (no : Nat)
    (hno : no < 2 ^ 32) (hno2 : outs.length = 2 * no)
    (ow : Nat → BitVec 64) (how : ∀ j, j < no → (portW (M m) fo r (UInt64.ofNat j)).toBitVec = ow j)
    (o : UInt64) (l : List UInt8) (h : At m o (outs.flatMap u32Bytes ++ l)) :
    ∀ e j, j + e = no →
      arxOuts (M m) 1 q f fo r ad o (UInt64.ofNat j) (UInt64.ofNat no)
        = decide (∀ k, j ≤ k → k < no → ow k = packAt R outs k) := by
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
    have hlt : UInt64.ofNat j < UInt64.ofNat no := by rw [UInt64.lt_iff_toNat_lt]; simp <;> omega
    rw [arxOuts_step _ _ _ _ _ _ _ _ _ _ hlt]
    simp only [show ((1 : UInt64) == 1) = true from rfl, ite_true]
    have hj1 : UInt64.ofNat j + 1 = UInt64.ofNat (j + 1) := by apply UInt64.toNat_inj.1; simp <;> omega
    rw [hj1, ih (j + 1) (by omega), hq20]
    have hjn : (UInt64.ofNat j).toNat = j := by simp; omega
    -- the low register
    have hlo : Rep (regW (M m) 1 q f r ad (u32At (M m) (o + 8 * UInt64.ofNat j))) (R.getD (outs.getD (2 * j) 0) 0) := by
      by_cases h2j : 2 * j < outs.length
      · rw [at_u32s m hb outs (fun x hx => (ho x hx).2) o l h (2 * j) h2j _
          (by rw [UInt64.toNat_add, UInt64.toNat_mul, hjn]; simp <;> omega)]
        rw [show outs.getD (2 * j) 0 = outs[2 * j] by simp [List.getD_eq_getElem?_getD, h2j]]
        exact hR _ (ho _ (List.getElem_mem h2j)).1
      · omega
    have hc : (2 * UInt64.ofNat j + 1 < UInt64.ofNat outs.length) ↔ 2 * j + 1 < outs.length := by
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.toNat_mul, hjn]; simp <;> omega
    have hhi : Rep (if 2 * UInt64.ofNat j + 1 < UInt64.ofNat outs.length then
          regW (M m) 1 q f r ad (u32At (M m) (o + 8 * UInt64.ofNat j + 4)) else 0)
        (if 2 * j + 1 < outs.length then R.getD (outs.getD (2 * j + 1) 0) 0 else 0) := by
      by_cases h2 : 2 * j + 1 < outs.length
      · rw [if_pos (hc.2 h2), if_pos h2]
        rw [at_u32s m hb outs (fun x hx => (ho x hx).2) o l h (2 * j + 1) h2 _
          (by rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, hjn]; simp <;> omega)]
        rw [show outs.getD (2 * j + 1) 0 = outs[2 * j + 1] by simp [List.getD_eq_getElem?_getD, h2]]
        exact hR _ (ho _ (List.getElem_mem h2)).1
      · rw [if_neg (fun h' => h2 (hc.1 h')), if_neg h2]; rfl
    have hcur : (portW (M m) fo r (UInt64.ofNat j) == (regW (M m) 1 q f r ad (u32At (M m) (o + 8 * UInt64.ofNat j))
          ||| ((if 2 * UInt64.ofNat j + 1 < UInt64.ofNat outs.length then
            regW (M m) 1 q f r ad (u32At (M m) (o + 8 * UInt64.ofNat j + 4)) else 0) <<< 32)))
        = decide (ow j = packAt R outs j) := by
      apply Bool.eq_iff_iff.2
      rw [beq_iff_eq, decide_eq_true_iff]
      have hp := pack_or _ _ _ _ hlo hhi
      have hw := how j (by omega)
      constructor
      · intro e; rw [← hw, e, hp]; rfl
      · intro e; apply UInt64.toBitVec_inj.1; rw [hw, e, hp]; rfl
    rw [hcur]
    apply Bool.eq_iff_iff.2
    simp only [Bool.and_eq_true, decide_eq_true_iff]
    constructor
    · rintro ⟨h0, hrest⟩ k h1 hk
      by_cases e : k = j
      · subst e; exact h0
      · exact hrest k (by omega) hk
    · intro hall; exact ⟨hall j (Nat.le_refl _) (by omega), fun k h1 hk => hall k (by omega) hk⟩

end model17
