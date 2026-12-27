import Dsig.Verifier.IntMulCTreeRun

/-! # The compiled receiver reads the statement as `decode` does

`Dsig.Verifier.IntMulC.receive` reads the statement's words through `UInt64` accessors (`nOf`,
`kOf`, `laOf`, …) and sums them in `UInt64` (`sumW`, `maxW`); `Dsig.Verifier.IntMulCDyn.decode`
reads the same words as a `Dsig.Spine.IntMulSound.Plan` in natural numbers. This module is the
bridge between the two at the model instance.

* `WordsOk w`, `GrpOk`: what `IntMulC.planOk` checks, in natural numbers;
  `planOk_words`: an evaluation whose statement passes `planOk` has `WordsOk` words.
* Given `WordsOk`, every compiled accessor and sum the receiver uses is the `UInt64` of the
  plan's value: the counts (`nOf_eq`, `gOf_eq`, `kTot_eq`, `lbTot_eq`, `kb_eq`, `mm_eq`), a
  group's record (`kOf_eq`, `lbG_eq`, `kbG_eq`, `kcG_eq`, `lbMax_eq`, …), the offsets (`kOff_eq`,
  `cOff_eq`, `colOf_eq`), the batches' trees and depths (`treesOf_*`, `depthOf_*`, `dMax_*`)
  and a row's runs (`runBits_eq`, `runOff_eq`, `rowW_eq`).
-/

namespace Dsig.Verifier.IntMulCWords

open Dsig.Spine.IntMulSound Dsig.Piop Dsig.Verifier.IntMulCSound Dsig.Verifier.IntMulCDyn
open Dsig.Verifier.IntMulCTreeRun (sumW_ofNat)

set_option autoImplicit false

/-! ## Loops over the statement -/

theorem sum_blockOff (len : Nat → Nat) : ∀ k, ((List.range k).map len).sum = blockOff len k
  | 0 => rfl
  | k + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_blockOff len k]
    simp [blockOff]

/-- A compiled sum of words is the sum of their values (no bound: both sides wrap alike). -/
theorem sumW_eq (k : Nat) (f : UInt64 → UInt64) (len : Nat → Nat) (hk : k < 2 ^ 64)
    (hf : ∀ i, i < k → (f (UInt64.ofNat i)).toNat = len i) :
    IntMulC.sumW (UInt64.ofNat k) f = UInt64.ofNat (blockOff len k) := by
  rw [sumW_ofNat k f hk, ← sum_blockOff]
  congr 1
  exact congrArg List.sum (List.map_congr_left fun i hi => hf i (List.mem_range.1 hi))

theorem maxW_eq (k : Nat) (f : UInt64 → UInt64) (d : Nat → Nat) (hk : k < 2 ^ 64)
    (hf : ∀ i, i < k → f (UInt64.ofNat i) = UInt64.ofNat (d i)) (hd : ∀ i, i < k → d i < 2 ^ 64) :
    IntMulC.maxW (UInt64.ofNat k) f = UInt64.ofNat (maxDepth d k) := by
  unfold IntMulC.maxW
  rw [loop_eq, u_ofNat hk]
  clear hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, ih (fun i hi => hf i (by omega)) (fun i hi => hd i (by omega))]
    have hm : maxDepth d k < 2 ^ 64 := by
      clear ih hf
      induction k with
      | zero => show 0 < 2 ^ 64; omega
      | succ k ih' =>
        show max _ _ < 2 ^ 64
        have := ih' (fun i hi => hd i (by omega)); have := hd k (by omega); omega
    simp only [List.foldl_cons, List.foldl_nil, hf k (by omega)]
    show (if UInt64.ofNat (d k) > UInt64.ofNat (maxDepth d k) then _ else _) = UInt64.ofNat (max (maxDepth d k) (d k))
    have hdk := hd k (by omega)
    by_cases h : maxDepth d k < d k
    · rw [ite_eq_left ((UInt64.ofNat_lt_iff_lt hm hdk).2 h), Nat.max_eq_right (by omega)]
    · rw [ite_eq_right (mt (UInt64.ofNat_lt_iff_lt hm hdk).1 h), Nat.max_eq_left (by omega)]

theorem depth_eq (x : Nat) (hx : x < 2 ^ 64) : IntMulC.depth (UInt64.ofNat x) = UInt64.ofNat (depth x) := by
  unfold IntMulC.depth depth
  by_cases h : x ≤ 2
  · rw [ite_eq_left (by rw [UInt64.le_iff_toNat_le, u_ofNat hx]; exact h), ite_eq_left h]; rfl
  · rw [ite_eq_right (by rw [UInt64.le_iff_toNat_le, u_ofNat hx]; exact h), ite_eq_right h]
    apply UInt64.toNat_inj.1
    have hl : (x - 1).log2 < 64 := (Nat.log2_lt (by omega)).2 (by omega)
    rw [u_add (by
        show (UInt64.log2 (UInt64.ofNat x - 1)).toNat + 1 < 2 ^ 64
        show (UInt64.ofNat x - 1).toNat.log2 + 1 < 2 ^ 64
        rw [u_sub (by rw [u_ofNat hx]; show 1 ≤ x; omega), u_ofNat hx]
        show (x - 1).log2 + 1 < 2 ^ 64; omega),
      u_ofNat (by omega)]
    show (UInt64.ofNat x - 1).toNat.log2 + 1 = _
    rw [u_sub (by rw [u_ofNat hx]; show 1 ≤ x; omega), u_ofNat hx]
    rfl

theorem wordsOf_eq (b : Nat) (hb : b + 63 < 2 ^ 64) :
    IntMulC.wordsOf (UInt64.ofNat b) = UInt64.ofNat (IntMulCDyn.wordsOf b) := by
  unfold IntMulC.wordsOf IntMulCDyn.wordsOf
  rw [show (63 : UInt64) = UInt64.ofNat 63 from rfl, show (64 : UInt64) = UInt64.ofNat 64 from rfl,
    ← UInt64.ofNat_add, ← UInt64.ofNat_div hb (by omega)]

/-- A loop that conjoins a check per index holds when each check does. -/
theorem loop_all (n : Nat) (hn : n < 2 ^ 64) (f : Bool → UInt64 → Bool) (hf : ∀ i, f false i = false) :
    IntMulC.loop (UInt64.ofNat n) f 0 true = true ↔ ∀ i, i < n → f true (UInt64.ofNat i) = true := by
  rw [loop_eq, u_ofNat hn]
  have key : ∀ (k : Nat) (b : Bool), (List.range k).foldl (fun a i => f a (UInt64.ofNat i)) b = true ↔
      b = true ∧ ∀ i, i < k → f true (UInt64.ofNat i) = true := by
    intro k
    induction k with
    | zero => intro b; simp
    | succ k ih =>
      intro b
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      cases hb : (List.range k).foldl (fun a i => f a (UInt64.ofNat i)) b with
      | false =>
        rw [hf]
        constructor
        · intro h; cases h
        · intro ⟨h1, h2⟩
          have := (ih b).2 ⟨h1, fun i hi => h2 i (by omega)⟩
          rw [hb] at this; cases this
      | true =>
        obtain ⟨h1, h2⟩ := (ih b).1 hb
        constructor
        · intro h; exact ⟨h1, fun i hi => by
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi' | hi'
            · exact h2 i hi'
            · rw [hi']; exact h⟩
        · intro ⟨_, h⟩; exact h k (by omega)
  rw [key]; simp

/-! ## The statement in natural numbers -/

section Words

variable (w : UInt64 → UInt64)

theorem wd_lt (i : Nat) : wd w i < 2 ^ 64 := (w (UInt64.ofNat i)).toNat_lt

theorem w_ofNat (i : Nat) : w (UInt64.ofNat i) = UInt64.ofNat (wd w i) := UInt64.ofNat_toNat.symm

/-- The checks of `planOk` on the group record at `o`, in natural numbers. -/
structure GrpOk (n m o : Nat) : Prop where
  o_lt : o < 2 ^ 40
  K_lt : wd w (o + 1) < 2 ^ 10
  J_lt : wd w (o + 2) < 2 ^ 10
  K_pos : 1 ≤ wd w (o + 1)
  J_pos : 1 ≤ wd w (o + 2)
  la : ∀ k, k < wd w (o + 1) → 1 ≤ wd w (o + 9 + 7 * k + 5) ∧ wd w (o + 9 + 7 * k + 5) ≤ 320
  lb : ∀ k, k < wd w (o + 1) → 1 ≤ wd w (o + 9 + 7 * k + 6) ∧ wd w (o + 9 + 7 * k + 6) ≤ 320
  lc : ∀ j, j < wd w (o + 2) → 1 ≤ wd w (o + 9 + 7 * wd w (o + 1) + 6 * j + 5)
    ∧ wd w (o + 9 + 7 * wd w (o + 1) + 6 * j + 5) ≤ 2 ^ 12
  rows : (wd w (o + 3) = 0 ∧ wd w o ≤ 2 ^ n ∧ wd w (o + 4) < 2 ^ 40 ∧
      ∀ v, v < wd w o * rowW w o → wd w (wd w (o + 4) + v) < 2 ^ m)
    ∨ (wd w (o + 3) = 1 ∧ wd w (o + 5) ≤ m ∧ wd w (o + 6) ≤ n ∧ wd w (o + 5) + wd w (o + 6) ≤ m ∧
      wd w (o + 8) ≤ 2 ^ (n - wd w (o + 6)) ∧ wd w o = wd w (o + 8) * 2 ^ wd w (o + 6) ∧
      wd w (o + 7) < 2 ^ (m - wd w (o + 5) - wd w (o + 6)) ∧ wd w (o + 4) < 2 ^ 40 ∧
      wd w (o + 8) < 2 ^ 20 ∧ ∀ v, v < wd w (o + 8) * rowW w o → wd w (wd w (o + 4) + v) < 2 ^ wd w (o + 5))

/-- **The checks of `planOk`, in natural numbers.** -/
structure WordsOk : Prop where
  n_le : wd w 0 ≤ 40
  m_le : wd w 1 ≤ 40
  G_lt : wd w 2 < 2 ^ 10
  G_pos : 1 ≤ wd w 2
  d_pos : 1 ≤ wd w 3
  d_le : wd w 3 ≤ 5
  grp : ∀ g, g < wd w 2 → GrpOk w (wd w 0) (wd w 1) (grpAt w g)

end Words

/-! ## The compiled accessors at natural positions -/

section Acc

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F] {env : Env F}

theorem rdk (o k : Nat) : env.w (UInt64.ofNat o + UInt64.ofNat k) = UInt64.ofNat (wd env.w (o + k)) := by
  rw [← UInt64.ofNat_add]; exact w_ofNat _ _

theorem nOf_at : IntMulC.nOf (Model env) = UInt64.ofNat (wd env.w 0) := w_ofNat env.w 0
theorem mOf_at : IntMulC.mOf (Model env) = UInt64.ofNat (wd env.w 1) := w_ofNat env.w 1
theorem gOf_at : IntMulC.gOf (Model env) = UInt64.ofNat (wd env.w 2) := w_ofNat env.w 2
theorem dOf_at : IntMulC.dOf (Model env) = UInt64.ofNat (wd env.w 3) := w_ofNat env.w 3
theorem grp_at (g : Nat) : IntMulC.grp (Model env) (UInt64.ofNat g) = UInt64.ofNat (grpAt env.w g) := rdk 4 g
theorem cntOf_at (o : Nat) : IntMulC.cntOf (Model env) (UInt64.ofNat o) = UInt64.ofNat (wd env.w o) := w_ofNat _ _
theorem kOf_at (o : Nat) : IntMulC.kOf (Model env) (UInt64.ofNat o) = UInt64.ofNat (wd env.w (o + 1)) := rdk o 1
theorem jOf_at (o : Nat) : IntMulC.jOf (Model env) (UInt64.ofNat o) = UInt64.ofNat (wd env.w (o + 2)) := rdk o 2
theorem kindOf_at (o : Nat) : IntMulC.kindOf (Model env) (UInt64.ofNat o) = UInt64.ofNat (wd env.w (o + 3)) := rdk o 3
theorem atOf_at (o : Nat) : IntMulC.atOf (Model env) (UInt64.ofNat o) = UInt64.ofNat (wd env.w (o + 4)) := rdk o 4
theorem sOf_at (o : Nat) : IntMulC.sOf (Model env) (UInt64.ofNat o) = UInt64.ofNat (wd env.w (o + 5)) := rdk o 5
theorem iOf_at (o : Nat) : IntMulC.iOf (Model env) (UInt64.ofNat o) = UInt64.ofNat (wd env.w (o + 6)) := rdk o 6
theorem hiOf_at (o : Nat) : IntMulC.hiOf (Model env) (UInt64.ofNat o) = UInt64.ofNat (wd env.w (o + 7)) := rdk o 7
theorem pOf_at (o : Nat) : IntMulC.pOf (Model env) (UInt64.ofNat o) = UInt64.ofNat (wd env.w (o + 8)) := rdk o 8
theorem laOf_at (p : Nat) : IntMulC.laOf (Model env) (UInt64.ofNat p) = UInt64.ofNat (wd env.w (p + 5)) := rdk p 5
theorem lbOf_at (p : Nat) : IntMulC.lbOf (Model env) (UInt64.ofNat p) = UInt64.ofNat (wd env.w (p + 6)) := rdk p 6
theorem lcOf_at (q : Nat) : IntMulC.lcOf (Model env) (UInt64.ofNat q) = UInt64.ofNat (wd env.w (q + 5)) := rdk q 5

theorem prodAt_at (o k : Nat) : IntMulC.prodAt (UInt64.ofNat o) (UInt64.ofNat k) = UInt64.ofNat (o + 9 + 7 * k) := by
  simp only [IntMulC.prodAt, UInt64.ofNat_add, UInt64.ofNat_mul]; rfl

theorem linAt_at (o j : Nat) :
    IntMulC.linAt (Model env) (UInt64.ofNat o) (UInt64.ofNat j) = UInt64.ofNat (o + 9 + 7 * wd env.w (o + 1) + 6 * j) := by
  unfold IntMulC.linAt; rw [kOf_at]; simp only [UInt64.ofNat_add, UInt64.ofNat_mul]; rfl

theorem weight_at (p : Nat) : weight env (UInt64.ofNat p) = weightAt env.w p := by
  unfold weight weightAt
  have e : ∀ l : List Nat, (l.map fun i => (env.w (UInt64.ofNat p + UInt64.ofNat i)).toNat * 2 ^ (64 * i)).sum
      = l.foldr (fun i acc => wd env.w (p + i) * 2 ^ (64 * i) + acc) 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.map_cons, List.sum_cons, ih, List.foldr_cons, rdk, u_ofNat (wd_lt _ _)]
  exact e _

theorem lt_toNat (a : UInt64) (k : Nat) (hk : k < 2 ^ 64) : (a < UInt64.ofNat k) = (a.toNat < k) := by
  rw [eq_iff_iff, UInt64.lt_iff_toNat_lt, u_ofNat hk]

theorem le_toNat (a : UInt64) (k : Nat) (hk : k < 2 ^ 64) : (a ≤ UInt64.ofNat k) = (a.toNat ≤ k) := by
  rw [eq_iff_iff, UInt64.le_iff_toNat_le, u_ofNat hk]

theorem one_le (a : UInt64) : (1 ≤ a) = (1 ≤ a.toNat) := by
  rw [eq_iff_iff, UInt64.le_iff_toNat_le]; rfl

theorem shl_eq (k : Nat) (hk : k < 64) : (1 : UInt64) <<< UInt64.ofNat k = UInt64.ofNat (2 ^ k) := by
  apply UInt64.toNat_inj.1
  rw [UInt64.toNat_shiftLeft, u_ofNat (by omega), u_ofNat (Nat.pow_lt_pow_right (by omega) hk),
    Nat.mod_eq_of_lt hk, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by show 1 * 2 ^ k < 2 ^ 64; rw [Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) hk)]
  exact Nat.one_mul _

end Acc

/-! ## A row's runs -/

section Runs

variable (w : UInt64 → UInt64) (o : Nat)

/-- Product `k`'s `la`, `lb` and linear term `j`'s `lc` of the group record at `o`. -/
def laN (k : Nat) : Nat := wd w (o + 9 + 7 * k + 5)
def lbN (k : Nat) : Nat := wd w (o + 9 + 7 * k + 6)
def lcN (j : Nat) : Nat := wd w (o + 9 + 7 * wd w (o + 1) + 6 * j + 5)

theorem getD_range_map {α : Type} (f : Nat → α) (K i : Nat) (hi : i < K) (d : α) :
    ((List.range K).map f).getD i d = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]; rfl

theorem runBits_a (k : Nat) (hk : k < wd w (o + 1)) : runBits w o (2 * k) = laN w o k := by
  unfold runBits
  rw [if_pos (by omega), if_pos (by omega), show 2 * k / 2 = k by omega, prodsAt, getD_range_map _ _ _ hk]; rfl

theorem runBits_b (k : Nat) (hk : k < wd w (o + 1)) : runBits w o (2 * k + 1) = lbN w o k := by
  unfold runBits
  rw [if_pos (by omega), if_neg (by omega), show (2 * k + 1) / 2 = k by omega, prodsAt, getD_range_map _ _ _ hk]; rfl

theorem runBits_c (j : Nat) (hj : j < wd w (o + 2)) : runBits w o (2 * wd w (o + 1) + j) = lcN w o j := by
  unfold runBits
  rw [if_neg (by omega), show 2 * wd w (o + 1) + j - 2 * wd w (o + 1) = j by omega, linsAt, getD_range_map _ _ _ hj]; rfl

theorem runOff_eq_blockOff (ρ : Nat) : runOff w o ρ = blockOff (fun r => IntMulCDyn.wordsOf (runBits w o r)) ρ := by
  unfold runOff; exact sum_blockOff _ ρ

/-- The words of the runs `a_k', b_k'` for `k' < k`. -/
def abN (k : Nat) : Nat := blockOff (fun k' => IntMulCDyn.wordsOf (laN w o k') + IntMulCDyn.wordsOf (lbN w o k')) k

theorem runOff_ab : ∀ k, k ≤ wd w (o + 1) → runOff w o (2 * k) = abN w o k
  | 0, _ => by rw [runOff_eq_blockOff]; rfl
  | k + 1, hk => by
    have ih := runOff_ab k (by omega)
    rw [runOff_eq_blockOff] at ih ⊢
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
    show blockOff _ (2 * k) + IntMulCDyn.wordsOf (runBits w o (2 * k)) + IntMulCDyn.wordsOf (runBits w o (2 * k + 1))
      = abN w o k + (IntMulCDyn.wordsOf (laN w o k) + IntMulCDyn.wordsOf (lbN w o k))
    rw [ih, runBits_a w o k (by omega), runBits_b w o k (by omega), Nat.add_assoc]

theorem runOff_c : ∀ j, j ≤ wd w (o + 2) →
    runOff w o (2 * wd w (o + 1) + j) = abN w o (wd w (o + 1)) + blockOff (fun j' => IntMulCDyn.wordsOf (lcN w o j')) j
  | 0, _ => by rw [Nat.add_zero, runOff_ab w o _ (Nat.le_refl _)]; rfl
  | j + 1, hj => by
    have ih := runOff_c j (by omega)
    rw [runOff_eq_blockOff] at ih ⊢
    show blockOff _ (2 * wd w (o + 1) + j) + IntMulCDyn.wordsOf (runBits w o (2 * wd w (o + 1) + j))
      = _ + (blockOff _ j + IntMulCDyn.wordsOf (lcN w o j))
    rw [ih, runBits_c w o j (by omega), Nat.add_assoc]

theorem rowW_eq_N : rowW w o = abN w o (wd w (o + 1)) + blockOff (fun j => IntMulCDyn.wordsOf (lcN w o j)) (wd w (o + 2)) :=
  runOff_c w o _ (Nat.le_refl _)

end Runs

section RunsC

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F] {env : Env F}

/-- The size checks of a group record that keep its rows' words small. -/
structure RecOk (w : UInt64 → UInt64) (o : Nat) : Prop where
  K_lt : wd w (o + 1) < 2 ^ 10
  J_lt : wd w (o + 2) < 2 ^ 10
  la : ∀ k, k < wd w (o + 1) → laN w o k ≤ 320
  lb : ∀ k, k < wd w (o + 1) → lbN w o k ≤ 320
  lc : ∀ j, j < wd w (o + 2) → lcN w o j ≤ 2 ^ 12

theorem wordsOf_le (b : Nat) (h : b ≤ 2 ^ 12) : IntMulCDyn.wordsOf b ≤ 65 := by unfold IntMulCDyn.wordsOf; omega

theorem abN_le (w : UInt64 → UInt64) (o : Nat) (hR : RecOk w o) : ∀ k, k ≤ wd w (o + 1) → abN w o k ≤ 10 * k
  | 0, _ => Nat.zero_le _
  | k + 1, hk => by
    have := abN_le w o hR k (by omega)
    have h1 := hR.la k (by omega); have h2 := hR.lb k (by omega)
    show abN w o k + (IntMulCDyn.wordsOf (laN w o k) + IntMulCDyn.wordsOf (lbN w o k)) ≤ _
    unfold IntMulCDyn.wordsOf; omega

theorem lcBlock_le (w : UInt64 → UInt64) (o : Nat) (hR : RecOk w o) : ∀ j, j ≤ wd w (o + 2) →
    blockOff (fun j' => IntMulCDyn.wordsOf (lcN w o j')) j ≤ 65 * j
  | 0, _ => Nat.zero_le _
  | j + 1, hj => by
    have := lcBlock_le w o hR j (by omega)
    have h1 := wordsOf_le _ (hR.lc j (by omega))
    show blockOff _ j + IntMulCDyn.wordsOf (lcN w o j) ≤ _; omega

theorem rowW_lt (w : UInt64 → UInt64) (o : Nat) (hR : RecOk w o) : rowW w o < 2 ^ 17 := by
  rw [rowW_eq_N]
  have := abN_le w o hR _ (Nat.le_refl _); have := lcBlock_le w o hR _ (Nat.le_refl _)
  have := hR.K_lt; have := hR.J_lt; omega

theorem abWords_at (o k : Nat) (hR : RecOk env.w o) (hk : k ≤ wd env.w (o + 1)) :
    IntMulC.abWords (Model env) (UInt64.ofNat o) (UInt64.ofNat k) = UInt64.ofNat (abN env.w o k) := by
  unfold IntMulC.abWords
  refine sumW_eq k _ _ (by have := hR.K_lt; omega) fun i hi => ?_
  have h1 := hR.la i (by omega); have h2 := hR.lb i (by omega)
  unfold laN at h1; unfold lbN at h2
  rw [prodAt_at, laOf_at, lbOf_at, wordsOf_eq (wd env.w (o + 9 + 7 * i + 5)) (by omega),
    wordsOf_eq (wd env.w (o + 9 + 7 * i + 6)) (by omega), ← UInt64.ofNat_add,
    u_ofNat (by unfold IntMulCDyn.wordsOf; omega)]; rfl

theorem lcSum_at (o j : Nat) (hR : RecOk env.w o) (hj : j ≤ wd env.w (o + 2)) :
    IntMulC.sumW (UInt64.ofNat j) (fun j' => IntMulC.wordsOf (IntMulC.lcOf (Model env) (IntMulC.linAt (Model env) (UInt64.ofNat o) j')))
      = UInt64.ofNat (blockOff (fun j' => IntMulCDyn.wordsOf (lcN env.w o j')) j) := by
  refine sumW_eq j _ _ (by have := hR.J_lt; omega) fun i hi => ?_
  have h1 := hR.lc i (by omega)
  have h2 := wordsOf_le _ h1
  unfold lcN at h1 h2
  rw [linAt_at, lcOf_at, wordsOf_eq (wd env.w (o + 9 + 7 * wd env.w (o + 1) + 6 * i + 5)) (by omega),
    u_ofNat (by omega)]; rfl

theorem rowW_at (o : Nat) (hR : RecOk env.w o) : IntMulC.rowW (Model env) (UInt64.ofNat o) = UInt64.ofNat (rowW env.w o) := by
  unfold IntMulC.rowW
  rw [kOf_at, jOf_at, abWords_at o _ hR (Nat.le_refl _), lcSum_at o _ hR (Nat.le_refl _), ← UInt64.ofNat_add, rowW_eq_N]

end RunsC

/-! ## `planOk` in natural numbers -/

section PlanOkN

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F] {env : Env F}

theorem lits : (1024 : UInt64).toNat = 2 ^ 10 ∧ (4096 : UInt64).toNat = 2 ^ 12 ∧
    (1048576 : UInt64).toNat = 2 ^ 20 ∧ (1099511627776 : UInt64).toNat = 2 ^ 40 ∧ (40 : UInt64).toNat = 40 ∧
    (320 : UInt64).toNat = 320 ∧ (1 : UInt64).toNat = 1 ∧ (0 : UInt64) = UInt64.ofNat 0 := by decide

theorem planOk_words (h : IntMulC.planOk (Model env) = true) : WordsOk env.w := by
  obtain ⟨c10, c12, c20, c40', c40, c320, c1, c0⟩ := lits
  unfold IntMulC.planOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hn, hm⟩, hG⟩, hG1⟩, hd1⟩, hd5⟩, hl⟩ := h
  rw [nOf_at, UInt64.le_iff_toNat_le, u_ofNat (wd_lt _ _), c40] at hn
  rw [mOf_at, UInt64.le_iff_toNat_le, u_ofNat (wd_lt _ _), c40] at hm
  rw [gOf_at, UInt64.lt_iff_toNat_lt, u_ofNat (wd_lt _ _), c10] at hG
  rw [gOf_at, UInt64.le_iff_toNat_le, u_ofNat (wd_lt _ _), c1] at hG1
  rw [dOf_at, UInt64.le_iff_toNat_le, u_ofNat (wd_lt _ _), c1] at hd1
  rw [dOf_at, UInt64.le_iff_toNat_le, u_ofNat (wd_lt _ _), show (5 : UInt64).toNat = 5 from rfl] at hd5
  have h64d : (64 * UInt64.ofNat (wd env.w 3)).toNat = 64 * wd env.w 3 := by
    rw [show (64 : UInt64) = UInt64.ofNat 64 from rfl, ← UInt64.ofNat_mul, u_ofNat (by omega)]
  rw [gOf_at, loop_all _ (wd_lt _ _) _ (fun _ => rfl)] at hl
  refine ⟨hn, hm, hG, hG1, hd1, hd5, fun g hg => ?_⟩
  have hg' := hl g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.true_and, grp_at] at hg'
  have ho : grpAt env.w g < 2 ^ 64 := wd_lt _ _
  generalize grpAt env.w g = o at hg' ho ⊢
  have tw : ∀ i, (UInt64.ofNat (wd env.w i)).toNat = wd env.w i := fun i => u_ofNat (wd_lt _ _)
  simp only [kOf_at, jOf_at, kindOf_at, cntOf_at, atOf_at, sOf_at, iOf_at, hiOf_at, pOf_at, nOf_at, mOf_at,
    UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, tw, u_ofNat ho, c10, c12, c20, c40', c40, c320, c1] at hg'
  obtain ⟨⟨⟨⟨⟨⟨⟨ho40, hK⟩, hJ⟩, hK1⟩, hJ1⟩, hla⟩, hlc⟩, hrows⟩ := hg'
  rw [loop_all _ (wd_lt _ _) _ (fun _ => rfl)] at hla hlc
  have hab : ∀ k, k < wd env.w (o + 1) → (1 ≤ laN env.w o k ∧ laN env.w o k ≤ 320) ∧ (1 ≤ lbN env.w o k ∧ lbN env.w o k ≤ 320) := by
    intro k hk
    have := hla k hk
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.true_and, prodAt_at, laOf_at, lbOf_at, dOf_at,
      UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, tw, h64d, c1] at this
    have h320 : 64 * wd env.w 3 ≤ 320 := by omega
    exact ⟨⟨this.1.1.1, Nat.le_trans this.1.1.2 h320⟩, this.1.2, Nat.le_trans this.2 h320⟩
  have hc : ∀ j, j < wd env.w (o + 2) → 1 ≤ lcN env.w o j ∧ lcN env.w o j ≤ 2 ^ 12 := by
    intro j hj
    have := hlc j hj
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.true_and, linAt_at, lcOf_at,
      UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, tw, c12, c1] at this
    exact this
  have hR : RecOk env.w o := ⟨hK, hJ, fun k hk => (hab k hk).1.2, fun k hk => (hab k hk).2.2, fun j hj => (hc j hj).2⟩
  have hrw := rowW_lt env.w o hR
  refine ⟨ho40, hK, hJ, hK1, hJ1, fun k hk => (hab k hk).1, fun k hk => (hab k hk).2, hc, ?_⟩
  rw [rowW_at o hR] at hrows
  have hn40 := hn; have hm40 := hm
  have shl : ∀ k, k ≤ 40 → ((1 : UInt64) <<< UInt64.ofNat k).toNat = 2 ^ k := fun k hk => by
    rw [shl_eq k (by omega), u_ofNat (Nat.pow_lt_pow_right (by omega) (by omega))]
  have rdd : ∀ a b : Nat, IntMulC.rd (Model env) (UInt64.ofNat a + UInt64.ofNat b) = UInt64.ofNat (wd env.w (a + b)) :=
    fun a b => rdk a b
  have hlt : ∀ a : Nat, (2 : Nat) ^ a ≤ 2 ^ 40 → (2 : Nat) ^ a < 2 ^ 64 := fun a h => by omega
  have p40 : ∀ a, a ≤ 40 → (2 : Nat) ^ a ≤ 2 ^ 40 := fun a h => Nat.pow_le_pow_right (by omega) h
  rw [u_beq0 _ (wd_lt _ _)] at hrows
  by_cases h0 : wd env.w (o + 3) = 0
  · left
    simp only [h0, decide_true, ite_true, Bool.and_eq_true, decide_eq_true_eq, shl _ hn40] at hrows
    obtain ⟨⟨hcnt, hat⟩, hloop⟩ := hrows
    have h2n := p40 _ hn40
    rw [← UInt64.ofNat_mul, loop_all _ (by have := Nat.mul_le_mul hcnt (Nat.le_of_lt hrw); omega) _ (fun _ => rfl)] at hloop
    refine ⟨h0, hcnt, hat, fun v hv => ?_⟩
    have := hloop v hv
    simp only [Bool.true_and, decide_eq_true_eq, rdd, tw, shl _ hm40] at this
    exact this
  · right
    simp only [h0, decide_false, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq] at hrows
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, hs⟩, hi⟩, hsi⟩, hp⟩, hcnt⟩, hhi⟩, hat⟩, hp20⟩, hloop⟩ := hrows
    have h1' : wd env.w (o + 3) = 1 := by
      have := beq_iff_eq.1 h1
      have := congrArg UInt64.toNat this
      rwa [tw] at this
    rw [← UInt64.ofNat_add, u_ofNat (by omega)] at hsi
    rw [← UInt64.ofNat_sub hi, shl _ (by omega)] at hp
    rw [← UInt64.ofNat_sub hs, ← UInt64.ofNat_sub (show wd env.w (o + 6) ≤ wd env.w 1 - wd env.w (o + 5) by omega),
      shl _ (by omega)] at hhi
    rw [shl_eq _ (by omega), ← UInt64.ofNat_mul] at hcnt
    have hcnt' : wd env.w o = wd env.w (o + 8) * 2 ^ wd env.w (o + 6) := by
      have := congrArg UInt64.toNat (beq_iff_eq.1 hcnt)
      rwa [tw, u_ofNat (n := wd env.w (o + 8) * 2 ^ wd env.w (o + 6))
        (by have := Nat.mul_le_mul (Nat.le_of_lt hp20) (p40 _ (show wd env.w (o + 6) ≤ 40 by omega)); omega)] at this
    rw [← UInt64.ofNat_mul, loop_all _ (by have := Nat.mul_le_mul (Nat.le_of_lt hp20) (Nat.le_of_lt hrw); omega) _
      (fun _ => rfl)] at hloop
    refine ⟨h1', hs, hi, hsi, hp, hcnt', hhi, hat, hp20, fun v hv => ?_⟩
    have := hloop v hv
    simp only [Bool.true_and, decide_eq_true_eq, rdd, tw, shl _ (show wd env.w (o + 5) ≤ 40 by omega)] at this
    exact this

end PlanOkN

/-! ## The plan `decode` reads -/

section Plan

variable (w : UInt64 → UInt64)

theorem blockOff_congr (f g : Nat → Nat) : ∀ K, (∀ k, k < K → f k = g k) → blockOff f K = blockOff g K
  | 0, _ => rfl
  | K + 1, h => by
    show blockOff f K + f K = blockOff g K + g K
    rw [blockOff_congr f g K (fun k hk => h k (by omega)), h K (by omega)]

theorem maxDepth_congr (f g : Nat → Nat) : ∀ K, (∀ k, k < K → f k = g k) → maxDepth f K = maxDepth g K
  | 0, _ => rfl
  | K + 1, h => by
    show max (maxDepth f K) (f K) = max (maxDepth g K) (g K)
    rw [maxDepth_congr f g K (fun k hk => h k (by omega)), h K (by omega)]

theorem maxDepth_le (f : Nat → Nat) (B : Nat) : ∀ K, (∀ k, k < K → f k ≤ B) → maxDepth f K ≤ B
  | 0, _ => Nat.zero_le _
  | K + 1, h => by
    show max (maxDepth f K) (f K) ≤ B
    have := maxDepth_le f B K (fun k hk => h k (by omega)); have := h K (by omega); omega

theorem blockOff_le (f : Nat → Nat) (B : Nat) : ∀ K, (∀ k, k < K → f k ≤ B) → blockOff f K ≤ B * K
  | 0, _ => Nat.zero_le _
  | K + 1, h => by
    show blockOff f K + f K ≤ B * (K + 1)
    have := blockOff_le f B K (fun k hk => h k (by omega)); have := h K (by omega)
    rw [Nat.mul_succ]; omega

theorem decode_n : (decode w).n = wd w 0 := rfl
theorem decode_m : (decode w).m = wd w 1 := rfl
theorem decode_G : (decode w).G = wd w 2 := by simp [Plan.G, decode]

theorem decode_grp (g : Nat) (hg : g < wd w 2) : (decode w).grp g = shapeAt w (grpAt w g) := by
  unfold Plan.grp decode; exact getD_range_map _ _ _ hg _

variable (o : Nat)

theorem shape_K : (shapeAt w o).K = wd w (o + 1) := by simp [Shape.K, shapeAt, prodsAt]
theorem shape_J : (shapeAt w o).J = wd w (o + 2) := by simp [Shape.J, shapeAt, linsAt]
theorem shape_count : (shapeAt w o).count = wd w o := rfl
theorem shape_rd : (shapeAt w o).rd = rdAt w o := rfl

theorem shape_la (k : Nat) (hk : k < wd w (o + 1)) : (shapeAt w o).la k = laN w o k := by
  unfold Shape.la; rw [show (shapeAt w o).prods = prodsAt w o from rfl, prodsAt, getD_range_map _ _ _ hk]; rfl
theorem shape_lb (k : Nat) (hk : k < wd w (o + 1)) : (shapeAt w o).lb k = lbN w o k := by
  unfold Shape.lb; rw [show (shapeAt w o).prods = prodsAt w o from rfl, prodsAt, getD_range_map _ _ _ hk]; rfl
theorem shape_u (k : Nat) (hk : k < wd w (o + 1)) : (shapeAt w o).u k = weightAt w (o + 9 + 7 * k) := by
  unfold Shape.u; rw [show (shapeAt w o).prods = prodsAt w o from rfl, prodsAt, getD_range_map _ _ _ hk]
theorem shape_lc (j : Nat) (hj : j < wd w (o + 2)) : (shapeAt w o).lc j = lcN w o j := by
  unfold Shape.lc; rw [show (shapeAt w o).lins = linsAt w o from rfl, linsAt, getD_range_map _ _ _ hj]; rfl
theorem shape_v (j : Nat) (hj : j < wd w (o + 2)) :
    (shapeAt w o).v j = weightAt w (o + 9 + 7 * wd w (o + 1) + 6 * j) := by
  unfold Shape.v; rw [show (shapeAt w o).lins = linsAt w o from rfl, linsAt, getD_range_map _ _ _ hj]

theorem shape_LB : (shapeAt w o).LB = blockOff (lbN w o) (wd w (o + 1)) := by
  unfold Shape.LB; rw [shape_K]; exact blockOff_congr _ _ _ fun k hk => shape_lb w o k hk
theorem shape_LC : (shapeAt w o).LC = blockOff (lcN w o) (wd w (o + 2)) := by
  unfold Shape.LC; rw [shape_J]; exact blockOff_congr _ _ _ fun j hj => shape_lc w o j hj

theorem shape_bits (ρ : Nat) : (shapeAt w o).bits ρ = runBits w o ρ := by
  unfold Shape.bits runBits; rw [shape_K]; rfl

end Plan

/-! ## The compiled reads are the plan's -/

theorem depth_le (x k : Nat) (h : x ≤ 2 ^ k) (hk : 1 ≤ k) : depth x ≤ k := by
  unfold depth
  split
  · exact hk
  · have := (Nat.log2_lt (n := x - 1) (k := k) (by omega)).2 (by omega); omega

section Bridge

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F] {env : Env F} (hW : WordsOk env.w)
include hW

theorem grpOk (g : Nat) (hg : g < (decode env.w).G) : GrpOk env.w (wd env.w 0) (wd env.w 1) (grpAt env.w g) :=
  hW.grp g (by rwa [decode_G] at hg)

theorem recOk (g : Nat) (hg : g < (decode env.w).G) : RecOk env.w (grpAt env.w g) :=
  have h := grpOk hW g hg
  ⟨h.K_lt, h.J_lt, fun k hk => (h.la k hk).2, fun k hk => (h.lb k hk).2, fun j hj => (h.lc j hj).2⟩

omit hW in
theorem nOf_eq : IntMulC.nOf (Model env) = UInt64.ofNat (decode env.w).n := nOf_at
omit hW in
theorem mOf_eq : IntMulC.mOf (Model env) = UInt64.ofNat (decode env.w).m := mOf_at
omit hW in
theorem gOf_eq : IntMulC.gOf (Model env) = UInt64.ofNat (decode env.w).G := by rw [gOf_at, decode_G]

theorem n_le : (decode env.w).n ≤ 40 := hW.n_le
theorem m_le : (decode env.w).m ≤ 40 := hW.m_le
theorem G_lt : (decode env.w).G < 2 ^ 10 := by rw [decode_G]; exact hW.G_lt
theorem G_pos : 1 ≤ (decode env.w).G := by rw [decode_G]; exact hW.G_pos

variable (g : Nat) (hg : g < (decode env.w).G)
include hg

omit hW in
theorem K_g : ((decode env.w).grp g).K = wd env.w (grpAt env.w g + 1) := by
  rw [decode_grp _ g (by rwa [decode_G] at hg), shape_K]
omit hW in
theorem J_g : ((decode env.w).grp g).J = wd env.w (grpAt env.w g + 2) := by
  rw [decode_grp _ g (by rwa [decode_G] at hg), shape_J]
theorem K_lt : ((decode env.w).grp g).K < 2 ^ 10 := by rw [K_g (env := env) g hg]; exact (grpOk hW g hg).K_lt
theorem J_lt : ((decode env.w).grp g).J < 2 ^ 10 := by rw [J_g (env := env) g hg]; exact (grpOk hW g hg).J_lt
theorem K_pos : 1 ≤ ((decode env.w).grp g).K := by rw [K_g (env := env) g hg]; exact (grpOk hW g hg).K_pos
theorem J_pos : 1 ≤ ((decode env.w).grp g).J := by rw [J_g (env := env) g hg]; exact (grpOk hW g hg).J_pos

omit hW in
theorem la_g (k : Nat) (hk : k < ((decode env.w).grp g).K) :
    ((decode env.w).grp g).la k = laN env.w (grpAt env.w g) k := by
  rw [K_g (env := env) g hg] at hk; rw [decode_grp _ g (by rwa [decode_G] at hg), shape_la _ _ _ hk]
omit hW in
theorem lb_g (k : Nat) (hk : k < ((decode env.w).grp g).K) :
    ((decode env.w).grp g).lb k = lbN env.w (grpAt env.w g) k := by
  rw [K_g (env := env) g hg] at hk; rw [decode_grp _ g (by rwa [decode_G] at hg), shape_lb _ _ _ hk]
omit hW in
theorem lc_g (j : Nat) (hj : j < ((decode env.w).grp g).J) :
    ((decode env.w).grp g).lc j = lcN env.w (grpAt env.w g) j := by
  rw [J_g (env := env) g hg] at hj; rw [decode_grp _ g (by rwa [decode_G] at hg), shape_lc _ _ _ hj]

theorem la_bd (k : Nat) (hk : k < ((decode env.w).grp g).K) :
    1 ≤ ((decode env.w).grp g).la k ∧ ((decode env.w).grp g).la k ≤ 320 := by
  rw [la_g (env := env) g hg k hk]; rw [K_g (env := env) g hg] at hk; exact (grpOk hW g hg).la k hk
theorem lb_bd (k : Nat) (hk : k < ((decode env.w).grp g).K) :
    1 ≤ ((decode env.w).grp g).lb k ∧ ((decode env.w).grp g).lb k ≤ 320 := by
  rw [lb_g (env := env) g hg k hk]; rw [K_g (env := env) g hg] at hk; exact (grpOk hW g hg).lb k hk
theorem lc_bd (j : Nat) (hj : j < ((decode env.w).grp g).J) :
    1 ≤ ((decode env.w).grp g).lc j ∧ ((decode env.w).grp g).lc j ≤ 2 ^ 12 := by
  rw [lc_g (env := env) g hg j hj]; rw [J_g (env := env) g hg] at hj; exact (grpOk hW g hg).lc j hj

theorem LB_g_le : ((decode env.w).grp g).LB ≤ 320 * 2 ^ 10 := by
  have := blockOff_le ((decode env.w).grp g).lb 320 _ fun k hk => (lb_bd hW g hg k hk).2
  have := K_lt hW g hg
  have := Nat.mul_le_mul_left 320 (Nat.le_of_lt this)
  unfold Shape.LB; omega
theorem LC_g_le : ((decode env.w).grp g).LC ≤ 2 ^ 12 * 2 ^ 10 := by
  have := blockOff_le ((decode env.w).grp g).lc (2 ^ 12) _ fun j hj => (lc_bd hW g hg j hj).2
  have := J_lt hW g hg
  have := Nat.mul_le_mul_left (2 ^ 12) (Nat.le_of_lt this)
  unfold Shape.LC; omega

omit hW in
theorem kOf_eq : IntMulC.kOf (Model env) (IntMulC.grp (Model env) (UInt64.ofNat g))
    = UInt64.ofNat ((decode env.w).grp g).K := by rw [grp_at, kOf_at, K_g (env := env) g hg]
omit hW in
theorem jOf_eq : IntMulC.jOf (Model env) (IntMulC.grp (Model env) (UInt64.ofNat g))
    = UInt64.ofNat ((decode env.w).grp g).J := by rw [grp_at, jOf_at, J_g (env := env) g hg]

omit hW in
theorem laOf_eq (k : Nat) (hk : k < ((decode env.w).grp g).K) :
    IntMulC.laOf (Model env) (IntMulC.prodAt (IntMulC.grp (Model env) (UInt64.ofNat g)) (UInt64.ofNat k))
      = UInt64.ofNat (((decode env.w).grp g).la k) := by
  rw [grp_at, prodAt_at, laOf_at, la_g (env := env) g hg k hk]; rfl
omit hW in
theorem lbOf_eq (k : Nat) (hk : k < ((decode env.w).grp g).K) :
    IntMulC.lbOf (Model env) (IntMulC.prodAt (IntMulC.grp (Model env) (UInt64.ofNat g)) (UInt64.ofNat k))
      = UInt64.ofNat (((decode env.w).grp g).lb k) := by
  rw [grp_at, prodAt_at, lbOf_at, lb_g (env := env) g hg k hk]; rfl
omit hW in
theorem lcOf_eq (j : Nat) (hj : j < ((decode env.w).grp g).J) :
    IntMulC.lcOf (Model env) (IntMulC.linAt (Model env) (IntMulC.grp (Model env) (UInt64.ofNat g)) (UInt64.ofNat j))
      = UInt64.ofNat (((decode env.w).grp g).lc j) := by
  rw [grp_at, linAt_at, lcOf_at, lc_g (env := env) g hg j hj]; rfl
omit hW in
theorem weightA_eq (k : Nat) (hk : k < ((decode env.w).grp g).K) :
    weight env (IntMulC.prodAt (IntMulC.grp (Model env) (UInt64.ofNat g)) (UInt64.ofNat k)) = ((decode env.w).grp g).u k := by
  rw [grp_at, prodAt_at, weight_at, decode_grp _ g (by rwa [decode_G] at hg), shape_u]
  rw [K_g (env := env) g hg] at hk; exact hk
omit hW in
theorem weightC_eq (j : Nat) (hj : j < ((decode env.w).grp g).J) :
    weight env (IntMulC.linAt (Model env) (IntMulC.grp (Model env) (UInt64.ofNat g)) (UInt64.ofNat j))
      = ((decode env.w).grp g).v j := by
  rw [grp_at, linAt_at, weight_at, decode_grp _ g (by rwa [decode_G] at hg), shape_v]
  rw [J_g (env := env) g hg] at hj; exact hj

theorem lbG_eq : IntMulC.lbG (Model env) (IntMulC.grp (Model env) (UInt64.ofNat g))
    = UInt64.ofNat ((decode env.w).grp g).LB := by
  unfold IntMulC.lbG
  rw [kOf_eq (env := env) g hg]
  exact sumW_eq _ _ _ (by have := K_lt hW g hg; omega) fun k hk => by
    rw [lbOf_eq (env := env) g hg k hk, u_ofNat (by have := (lb_bd hW g hg k hk).2; omega)]
theorem lcG_eq : IntMulC.lcG (Model env) (IntMulC.grp (Model env) (UInt64.ofNat g))
    = UInt64.ofNat ((decode env.w).grp g).LC := by
  unfold IntMulC.lcG
  rw [jOf_eq (env := env) g hg]
  exact sumW_eq _ _ _ (by have := J_lt hW g hg; omega) fun j hj => by
    rw [lcOf_eq (env := env) g hg j hj, u_ofNat (by have := (lc_bd hW g hg j hj).2; omega)]
theorem kbG_eq : IntMulC.kbG (Model env) (IntMulC.grp (Model env) (UInt64.ofNat g))
    = UInt64.ofNat ((decode env.w).grp g).kb := by
  unfold IntMulC.kbG; rw [lbG_eq hW g hg, depth_eq _ (by have := LB_g_le hW g hg; omega)]; rfl
theorem kcG_eq : IntMulC.kcG (Model env) (IntMulC.grp (Model env) (UInt64.ofNat g))
    = UInt64.ofNat ((decode env.w).grp g).kc := by
  unfold IntMulC.kcG; rw [lcG_eq hW g hg, depth_eq _ (by have := LC_g_le hW g hg; omega)]; rfl
theorem lbMax_eq : IntMulC.lbMax (Model env) (IntMulC.grp (Model env) (UInt64.ofNat g))
    = UInt64.ofNat (maxDepth ((decode env.w).grp g).lb ((decode env.w).grp g).K) := by
  unfold IntMulC.lbMax
  rw [kOf_eq (env := env) g hg]
  exact maxW_eq _ _ _ (by have := K_lt hW g hg; omega) (fun k hk => lbOf_eq (env := env) g hg k hk)
    (fun k hk => by have := (lb_bd hW g hg k hk).2; omega)

theorem kb_le : ((decode env.w).grp g).kb ≤ 19 :=
  depth_le _ _ (by have := LB_g_le hW g hg; omega) (by omega)
theorem kc_le : ((decode env.w).grp g).kc ≤ 22 :=
  depth_le _ _ (by have := LC_g_le hW g hg; omega) (by omega)

end Bridge

section Global

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F] {env : Env F} (hW : WordsOk env.w)
include hW

theorem kOff_eq (g : Nat) (hg : g ≤ (decode env.w).G) :
    IntMulC.kOff (Model env) (UInt64.ofNat g) = UInt64.ofNat ((decode env.w).kOff g) := by
  unfold IntMulC.kOff Plan.kOff
  exact sumW_eq _ _ _ (by have := G_lt hW; omega) fun i hi => by
    rw [kOf_eq (env := env) i (by omega), u_ofNat (by have := K_lt hW i (by omega); omega)]; rfl

theorem cOff_eq (g : Nat) (hg : g ≤ (decode env.w).G) :
    IntMulC.cOff (Model env) (UInt64.ofNat g) = UInt64.ofNat ((decode env.w).cOff g) := by
  unfold IntMulC.cOff Plan.cOff
  exact sumW_eq _ _ _ (by have := G_lt hW; omega) fun i hi => by
    rw [lbG_eq hW i (by omega), u_ofNat (by have := LB_g_le hW i (by omega); omega)]; rfl

theorem K_le : (decode env.w).K ≤ 2 ^ 10 * 2 ^ 10 := by
  have := blockOff_le (decode env.w).Kg (2 ^ 10) (decode env.w).G fun g hg => Nat.le_of_lt (K_lt hW g hg)
  have := Nat.mul_le_mul_left (2 ^ 10) (Nat.le_of_lt (G_lt hW))
  unfold Plan.K; omega

theorem LB_le : (decode env.w).LB ≤ 320 * 2 ^ 10 * 2 ^ 10 := by
  have := blockOff_le (decode env.w).LBg (320 * 2 ^ 10) (decode env.w).G fun g hg => LB_g_le hW g hg
  have := Nat.mul_le_mul_left (320 * 2 ^ 10) (Nat.le_of_lt (G_lt hW))
  unfold Plan.LB; omega

theorem kTot_eq : IntMulC.kTot (Model env) = UInt64.ofNat (decode env.w).K := by
  unfold IntMulC.kTot; rw [gOf_eq]; exact kOff_eq hW _ (Nat.le_refl _)

theorem lbTot_eq : IntMulC.lbTot (Model env) = UInt64.ofNat (decode env.w).LB := by
  unfold IntMulC.lbTot; rw [gOf_eq]; exact cOff_eq hW _ (Nat.le_refl _)

theorem kb_eq : IntMulC.depth (IntMulC.lbTot (Model env)) = UInt64.ofNat (decode env.w).kb := by
  rw [lbTot_eq hW, depth_eq _ (by have := LB_le hW; omega)]; rfl

theorem dLB_le : wd env.w 3 * (decode env.w).LB ≤ 5 * (320 * 2 ^ 10 * 2 ^ 10) :=
  Nat.mul_le_mul hW.d_le (LB_le hW)

theorem mm_eq : IntMulC.depth (IntMulC.dOf (Model env) * IntMulC.lbTot (Model env))
    = UInt64.ofNat (decode env.w).mm := by
  rw [lbTot_eq hW, dOf_at, ← UInt64.ofNat_mul, depth_eq _ (by have := dLB_le hW; omega)]; rfl

theorem kb_le' : (decode env.w).kb ≤ 29 := depth_le _ _ (by have := LB_le hW; omega) (by omega)
theorem mm_le : (decode env.w).mm ≤ 32 := by
  show Dsig.Spine.IntMulSound.depth ((decode env.w).d * (decode env.w).LB) ≤ 32
  rw [Dsig.Verifier.IntMulCDyn.decode_d]
  exact depth_le _ _ (by have := dLB_le hW; omega) (by omega)

theorem colOf_eq (g : Nat) (hg : g < (decode env.w).G) (k : Nat) (hk : k ≤ ((decode env.w).grp g).K) :
    IntMulC.colOf (Model env) (UInt64.ofNat g) (UInt64.ofNat k)
      = UInt64.ofNat ((decode env.w).cOff g + blockOff ((decode env.w).grp g).lb k) := by
  unfold IntMulC.colOf
  rw [cOff_eq hW g (by omega)]
  rw [sumW_eq k _ (((decode env.w).grp g).lb) (by have := K_lt hW g hg; omega) fun i hi => by
    rw [lbOf_eq (env := env) g hg i (by omega), u_ofNat (by have := (lb_bd hW g hg i (by omega)).2; omega)],
    ← UInt64.ofNat_add]

omit hW in
theorem treesOf_false : IntMulC.treesOf (Model env) false = UInt64.ofNat (2 * (decode env.w).G) := by
  unfold IntMulC.treesOf; rw [gOf_eq, UInt64.ofNat_mul]; rfl

theorem treesOf_true : IntMulC.treesOf (Model env) true = UInt64.ofNat (decode env.w).K := by
  unfold IntMulC.treesOf; exact kTot_eq hW

theorem depthOf_false (t : Nat) (ht : t < 2 * (decode env.w).G) :
    IntMulC.depthOf (Model env) false (UInt64.ofNat t) = UInt64.ofNat ((decode env.w).d0 t) := by
  unfold IntMulC.depthOf Plan.d0
  have hG := G_lt hW
  rw [show (UInt64.ofNat t % 2 == 0) = decide (t % 2 = 0) by
      rw [show (2 : UInt64) = UInt64.ofNat 2 from rfl, ← UInt64.ofNat_mod (by omega) (by decide), u_beq0 _ (by omega)],
    show UInt64.ofNat t / 2 = UInt64.ofNat (t / 2) by
      rw [show (2 : UInt64) = UInt64.ofNat 2 from rfl, UInt64.ofNat_div (by omega) (by decide)]]
  by_cases h : t % 2 = 0
  · simp only [h, decide_true, Bool.false_eq_true, ite_false, ite_true]; exact kbG_eq hW _ (by omega)
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]; exact kcG_eq hW _ (by omega)

theorem d0_le (t : Nat) (ht : t < 2 * (decode env.w).G) : (decode env.w).d0 t ≤ 22 := by
  unfold Plan.d0
  split
  · have := kb_le hW (t / 2) (by omega); omega
  · exact kc_le hW (t / 2) (by omega)

theorem dMax_false : IntMulC.dMax (Model env) false = UInt64.ofNat (decode env.w).D0 := by
  unfold IntMulC.dMax Plan.D0
  rw [treesOf_false]
  exact maxW_eq _ _ _ (by have := G_lt hW; omega) (fun t ht => depthOf_false hW t ht)
    (fun t ht => by have := d0_le hW t ht; omega)

theorem D0_le : (decode env.w).D0 ≤ 22 := maxDepth_le _ _ _ fun t ht => d0_le hW t ht

end Global

section Second

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F] {env : Env F} (hW : WordsOk env.w)
include hW

/-- The compiled search for global product `k`'s record, from group `g` on. -/
theorem prodFrom_eq (g' i : Nat) (hg' : g' < (decode env.w).G) (hi : i < ((decode env.w).grp g').K) :
    ∀ d g, g + d = g' → IntMulC.prodFrom (Model env) (UInt64.ofNat g)
        (UInt64.ofNat ((decode env.w).kOff g' + i - (decode env.w).kOff g))
      = IntMulC.prodAt (IntMulC.grp (Model env) (UInt64.ofNat g')) (UInt64.ofNat i)
  | 0, g, h => by
    have hG := G_lt hW
    have hK := K_lt hW g' hg'
    have hKo := K_le hW
    have hko : (decode env.w).kOff g' + (decode env.w).Kg g' ≤ (decode env.w).K :=
      blockOff_mono (decode env.w).Kg (show g' + 1 ≤ (decode env.w).G by omega)
    obtain rfl : g' = g := by omega
    rw [IntMulC.prodFrom, dif_pos (by rw [gOf_eq, UInt64.ofNat_lt_iff_lt (by unfold UInt64.size; omega) (by unfold UInt64.size; omega)]; omega)]
    simp only []
    rw [Nat.add_sub_cancel_left, kOf_eq (env := env) _ hg',
      if_pos ((UInt64.ofNat_lt_iff_lt (by unfold UInt64.size; omega) (by unfold UInt64.size; omega)).2 hi)]
  | d + 1, g, h => by
    have hG := G_lt hW
    have hKo := K_le hW
    have hK := K_lt hW g (by omega)
    have h1 : (decode env.w).kOff (g + 1) ≤ (decode env.w).kOff g' := blockOff_mono _ (by omega)
    have h1' : (decode env.w).kOff g + (decode env.w).Kg g ≤ (decode env.w).kOff g' := h1
    have hko : (decode env.w).kOff g' + (decode env.w).Kg g' ≤ (decode env.w).K :=
      blockOff_mono (decode env.w).Kg (show g' + 1 ≤ (decode env.w).G by omega)
    have hKg : (decode env.w).Kg g = ((decode env.w).grp g).K := rfl
    have hKg' : (decode env.w).Kg g' = ((decode env.w).grp g').K := rfl
    rw [IntMulC.prodFrom, dif_pos (by rw [gOf_eq, UInt64.ofNat_lt_iff_lt (by unfold UInt64.size; omega) (by unfold UInt64.size; omega)]; omega)]
    simp only []
    rw [kOf_eq (env := env) _ (by omega), if_neg (by rw [UInt64.ofNat_lt_iff_lt (by unfold UInt64.size; omega) (by unfold UInt64.size; omega)]; omega),
      ← UInt64.ofNat_sub (by omega), show UInt64.ofNat g + 1 = UInt64.ofNat (g + 1) from (UInt64.ofNat_add g 1).symm,
      show (decode env.w).kOff g' + i - (decode env.w).kOff g - ((decode env.w).grp g).K
        = (decode env.w).kOff g' + i - (decode env.w).kOff (g + 1) by
          show _ = _ - ((decode env.w).kOff g + (decode env.w).Kg g); omega]
    exact prodFrom_eq g' i hg' hi d (g + 1) (by omega)

omit hW in
theorem prodOf_lt (k : Nat) (hk : k < (decode env.w).K) :
    ((decode env.w).prodOf k).1 < (decode env.w).G ∧
      ((decode env.w).prodOf k).2 < ((decode env.w).grp ((decode env.w).prodOf k).1).K :=
  blockOf_lt (decode env.w).Kg (decode env.w).G k hk

theorem prodFrom_zero (k : Nat) (hk : k < (decode env.w).K) :
    IntMulC.prodFrom (Model env) 0 (UInt64.ofNat k)
      = IntMulC.prodAt (IntMulC.grp (Model env) (UInt64.ofNat ((decode env.w).prodOf k).1))
          (UInt64.ofNat ((decode env.w).prodOf k).2) := by
  obtain ⟨hg, hi⟩ := prodOf_lt (env := env) k hk
  have he := blockOf_eq (decode env.w).Kg (decode env.w).G k hk
  have := prodFrom_eq hW _ _ hg hi ((decode env.w).prodOf k).1 0 (Nat.zero_add _)
  rw [show (decode env.w).kOff ((decode env.w).prodOf k).1 + ((decode env.w).prodOf k).2 - (decode env.w).kOff 0 = k by
    unfold Plan.kOff Plan.prodOf at *; rw [he]; rfl] at this
  exact this

theorem depthOf_true (k : Nat) (hk : k < (decode env.w).K) :
    IntMulC.depthOf (Model env) true (UInt64.ofNat k) = UInt64.ofNat ((decode env.w).d1 k) := by
  obtain ⟨hg, hi⟩ := prodOf_lt (env := env) k hk
  unfold IntMulC.depthOf Plan.d1
  simp only [ite_true]
  rw [prodFrom_zero hW k hk, laOf_eq (env := env) _ hg _ hi, depth_eq _ (by have := (la_bd hW _ hg _ hi).2; omega)]
  rfl

theorem d1_le (k : Nat) (hk : k < (decode env.w).K) : (decode env.w).d1 k ≤ 9 := by
  obtain ⟨hg, hi⟩ := prodOf_lt (env := env) k hk
  exact depth_le _ _ (by have := (la_bd hW _ hg _ hi).2; omega) (by omega)

theorem dMax_true : IntMulC.dMax (Model env) true = UInt64.ofNat (decode env.w).D1 := by
  unfold IntMulC.dMax Plan.D1
  rw [treesOf_true hW]
  exact maxW_eq _ _ _ (by have := K_le hW; omega) (fun k hk => depthOf_true hW k hk)
    (fun k hk => by have := d1_le hW k hk; omega)

theorem D1_le : (decode env.w).D1 ≤ 9 := maxDepth_le _ _ _ fun k hk => d1_le hW k hk

end Second

end Dsig.Verifier.IntMulCWords
