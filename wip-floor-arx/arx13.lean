
section model21
open Dsig.Compiler.Arx Dsig.Compiler.SlabCall

open Classical in
/-- The instances of a family, each as its instance check decides it. -/
theorem at_arxGo (C : Type) [Src C] (pk q f ni no ad : UInt64) (count : Nat) (hc : count < 2 ^ 32) (P : Nat → Prop)
    (hinst : ∀ r, r < count →
      (arxOps C pk q (f + 4) (UInt64.ofNat r) (ad + UInt64.ofNat r * u32At C (q + 16)) (q + 24) 0 (u32At C (q + 16)) != bad
        && arxOuts C pk q (f + 4) (f + 4 + 8 * ni) (UInt64.ofNat r) (ad + UInt64.ofNat r * u32At C (q + 16))
          (arxOps C pk q (f + 4) (UInt64.ofNat r) (ad + UInt64.ofNat r * u32At C (q + 16)) (q + 24) 0 (u32At C (q + 16)))
          0 no) = decide (P r)) :
    ∀ e r, r + e = count → arxGo C pk q f ni no ad (UInt64.ofNat r) (UInt64.ofNat count)
      = decide (∀ r', r ≤ r' → r' < count → P r') := by
  intro e
  induction e with
  | zero =>
    intro r hr
    rw [arxGo, dite_f (by rw [UInt64.lt_iff_toNat_lt]; simp <;> omega)]
    symm; apply decide_eq_true; intro r' h1 h2; omega
  | succ e ih =>
    intro r hr
    have hlt : UInt64.ofNat r < UInt64.ofNat count := by rw [UInt64.lt_iff_toNat_lt]; simp <;> omega
    rw [arxGo, dite_eq_left_iff.2 (fun h => absurd hlt h)]
    dsimp only
    have hr1 : UInt64.ofNat r + 1 = UInt64.ofNat (r + 1) := by apply UInt64.toNat_inj.1; simp <;> omega
    rw [hinst r (by omega), hr1, ih (r + 1) (by omega)]
    by_cases hp : P r
    · rw [decide_eq_true hp, ite_t rfl]
      apply decide_eq_decide.2
      constructor
      · intro h' r' h1 h2
        by_cases e : r' = r
        · subst e; exact hp
        · exact h' r' (by omega) h2
      · intro h' r' h1 h2; exact h' r' (by omega) h2
    · rw [decide_eq_false hp, ite_f (by simp)]
      symm; apply decide_eq_false; intro h'; exact hp (h' r (Nat.le_refl _) (by omega))

end model21
