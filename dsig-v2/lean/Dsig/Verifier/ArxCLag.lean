import Dsig.Verifier.ArxCSound

/-! # The compiled `ArxCo` receiver's Lagrange table

`Dsig.Verifier.ArxC.lagTab t lam` is the table of the skip domain's weights at the scratch entry
`lam` that `ArxC.receive` pushes once, after `λ` is drawn. At the model instance
(`Dsig.Verifier.ArxCSound.model`), with `z` the entry `lam`:

* `lagTab_eq`: the table is exactly `lagList env z`: the 256 differences `z + s_k`
  (`ArxCSound.lagD`), the prefix products `P_j` (`pre`), the suffix products `U_u` and `Y_u`
  (`suf … 128`, `suf … 256`), the 128 bit weights `bwOf` and the 128 point weights `pwOf`.
* `lag_bw`, `lag_pw`: read at `lagBW + j` and `lagPW + i` after any further pushes, they are
  `ArxSkipSound.lagW 128 j z` and `lagW 256 (128 + i) z` when the environment's skip points are
  `ArxSkipSound.skipPt CF` over `E = CF.E` (`lagW_bits`, `lagW_points`): the bit weights of
  `SkipDomain::bit_weights` and the point weights on `Λ` of `SkipDomain::point_weights`, with
  which the receiver forms `Q(λ)` (`ArxSkipSound.qAt`) and the side tables of the slot weights.

Hypotheses: `hlam` (the entry `lam` is already on the list) and `hL` (the list stays below
`2^64` entries) hold in `receive`, where `lam` is `λ`'s entry, pushed just before, and the
statement's bounds (`ArxC.wordsOk`) keep every length small.
-/

namespace Dsig.Verifier.ArxCLag

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Verifier.ArxCSound

set_option autoImplicit false

variable {F : Type} [LawfulField F] {env : Env F}

/-- Index arithmetic of the compiled code, below `2^64`. -/
macro "ix" : tactic =>
  `(tactic| (simp only [UInt64.toNat_add, UInt64.toNat_sub, UInt64.toNat_ofNat', UInt64.reduceToNat,
    List.length_append, List.length_map, List.length_range]; omega))

theorem getD_cur (X part : List F) (n k : Nat) (h : n = X.length + k) :
    (X ++ part).getD n zero = part.getD k zero := by
  rw [h, getD_mid]

theorem getD_old (X part : List F) (n : Nat) (h : n < X.length) :
    (X ++ part).getD n zero = X.getD n zero := getD_left X part n h

theorem pre_congr {f g : Nat → F} : ∀ n, (∀ k, k < n → f k = g k) → pre f n = pre g n
  | 0, _ => rfl
  | n + 1, h => by
    show mul (pre f n) (f n) = mul (pre g n) (g n)
    rw [pre_congr n fun k hk => h k (by omega), h n (by omega)]

variable (env) in
/-- What `lagTab` pushes at `z`: `z + s_k` (`k < 256`), `P_j` (`j ≤ 256`), `U_u`, `Y_u`
(`u ≤ 128`), the bit weights and the point weights. 1,027 entries. -/
noncomputable def lagList (z : F) : List F :=
  (List.range 256).map (lagD env z) ++ (List.range 257).map (pre (lagD env z))
    ++ (List.range 129).map (suf (lagD env z) 128) ++ (List.range 129).map (suf (lagD env z) 256)
    ++ (List.range 128).map (bwOf env z) ++ (List.range 128).map (pwOf env z)

theorem lagList_length (z : F) : (lagList env z).length = 1027 := by
  simp [lagList]

/-- The constant `c_n`: the compiled `inv (prod (n - 1) fun u => skipPt (u + 1))`. -/
theorem cOf_eq (m : UInt64) (n : Nat) (hn : m.toNat + 1 = n) (hm : n < 2 ^ 64) :
    (ArxC.Ops.inv (H := Model env) (ArxC.prod (H := Model env) m fun u => ArxC.Ops.skipPt (H := Model env) (u + 1)) : F)
      = cOf env n := by
  subst hn
  rw [inv_def, prod_eq]
  unfold cOf
  congr 1
  rw [← pre_shift]
  refine pre_congr _ fun k hk => ?_
  show env.skipPt (UInt64.ofNat k + 1).toNat = env.skipPt (k + 1)
  rw [u_add (by rw [u_ofNat (by omega)]; simp; omega), u_ofNat (by omega)]
  rfl

/-- **`lagTab` pushes the skip domain's weights at the entry `lam`.** -/
theorem lagTab_eq (t : Tok env) (lam : UInt64) (hlam : lam.toNat < t.s.length)
    (hL : t.s.length + 1027 < 2 ^ 64) :
    ArxC.lagTab (H := Model env) t lam = ({ t with s := t.s ++ lagList env (t.s.getD lam.toNat zero) } : St F) := by
  have z_old : ∀ X : List F, (t.s ++ X).getD lam.toNat zero = t.s.getD lam.toNat zero :=
    fun X => getD_old _ _ _ hlam
  generalize hz : t.s.getD lam.toNat zero = z
  simp only [ArxC.lagTab, len_def]
  rw [pushAll_eq t 256 _ (lagD env z) ?h1]
  simp only [UInt64.reduceToNat]
  rw [pushAll_eq ({ t with s := t.s ++ (List.range 256).map (lagD env z) } : St F) 257 _
    (pre (lagD env z)) ?h2]
  simp only [UInt64.reduceToNat]
  rw [pushAll_eq ({ t with s := t.s ++ (List.range 256).map (lagD env z)
      ++ (List.range 257).map (pre (lagD env z)) } : St F) 129 _ (suf (lagD env z) 128) ?h3]
  simp only [UInt64.reduceToNat]
  rw [pushAll_eq ({ t with s := t.s ++ (List.range 256).map (lagD env z)
      ++ (List.range 257).map (pre (lagD env z)) ++ (List.range 129).map (suf (lagD env z) 128) } : St F)
      129 _ (suf (lagD env z) 256) ?h4]
  simp only [UInt64.reduceToNat]
  rw [pushAll_eq ({ t with s := t.s ++ (List.range 256).map (lagD env z)
      ++ (List.range 257).map (pre (lagD env z)) ++ (List.range 129).map (suf (lagD env z) 128)
      ++ (List.range 129).map (suf (lagD env z) 256) } : St F) 128 _ (bwOf env z) ?h5]
  simp only [UInt64.reduceToNat]
  rw [pushAll_eq ({ t with s := t.s ++ (List.range 256).map (lagD env z)
      ++ (List.range 257).map (pre (lagD env z)) ++ (List.range 129).map (suf (lagD env z) 128)
      ++ (List.range 129).map (suf (lagD env z) 256) ++ (List.range 128).map (bwOf env z) } : St F)
      128 _ (pwOf env z) ?h6]
  · simp only [lagList, List.append_assoc, UInt64.reduceToNat]
  case h1 =>
    intro k hk
    have hk' : k < 256 := by simpa using hk
    simp only [add_def, get_def, skipPt_def, u_ofNat (show k < 2 ^ 64 by omega)]
    rw [z_old, hz]
    rfl
  case h2 =>
    intro j hj
    have hj' : j < 257 := by simpa using hj
    by_cases h0 : j = 0
    · subst h0; rfl
    · have hb : (UInt64.ofNat j == 0) = false := by
        rw [u_beq j 0 (by omega)]; simpa using h0
      simp only [hb, mul_def, get_def, Bool.false_eq_true, ite_false]
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [getD_cur _ _ _ j' (by ix), getD_old _ _ _ (by ix), getD_cur _ _ _ j' (by ix),
        getD_range_map _ _ _ (by omega), getD_range_map _ _ _ (by omega)]
      rfl
  case h3 =>
    intro u hu
    have hu' : u < 129 := by simpa using hu
    by_cases h0 : u = 0
    · subst h0; rfl
    · have hb : (UInt64.ofNat u == 0) = false := by
        rw [u_beq u 0 (by omega)]; simpa using h0
      simp only [hb, mul_def, get_def, Bool.false_eq_true, ite_false]
      obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
      rw [getD_cur _ _ _ u' (by ix), getD_old _ _ _ (by ix), getD_old _ _ _ (by ix),
        getD_cur _ _ _ (128 - (u' + 1)) (by ix), getD_range_map _ _ _ (by omega),
        getD_range_map _ _ _ (by omega)]
      rfl
  case h4 =>
    intro u hu
    have hu' : u < 129 := by simpa using hu
    by_cases h0 : u = 0
    · subst h0; rfl
    · have hb : (UInt64.ofNat u == 0) = false := by
        rw [u_beq u 0 (by omega)]; simpa using h0
      simp only [hb, mul_def, get_def, Bool.false_eq_true, ite_false]
      obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
      rw [getD_cur _ _ _ u' (by ix), getD_old _ _ _ (by ix), getD_old _ _ _ (by ix),
        getD_old _ _ _ (by ix), getD_cur _ _ _ (256 - (u' + 1)) (by ix),
        getD_range_map _ _ _ (by omega), getD_range_map _ _ _ (by omega)]
      rfl
  case h5 =>
    intro j hj
    have hj' : j < 128 := by simpa using hj
    simp only [mul_def, get_def]
    rw [cOf_eq 127 128 (by decide) (by decide), getD_old _ _ _ (by ix), getD_old _ _ _ (by ix),
      getD_old _ _ _ (by ix), getD_cur _ _ _ j (by ix), getD_old _ _ _ (by ix), getD_old _ _ _ (by ix),
      getD_cur _ _ _ (127 - j) (by ix),
      getD_range_map _ _ _ (by omega), getD_range_map _ _ _ (by omega)]
    unfold bwOf
    rw [← pre_suf _ j 128 (by omega), show 128 - 1 - j = 127 - j by omega]
  case h6 =>
    intro i hi
    have hi' : i < 128 := by simpa using hi
    simp only [mul_def, get_def]
    rw [cOf_eq 255 256 (by decide) (by decide), getD_old _ _ _ (by ix), getD_old _ _ _ (by ix),
      getD_old _ _ _ (by ix), getD_old _ _ _ (by ix), getD_cur _ _ _ (128 + i) (by ix), getD_old _ _ _ (by ix),
      getD_old _ _ _ (by ix), getD_cur _ _ _ (127 - i) (by ix),
      getD_range_map _ _ _ (by omega), getD_range_map _ _ _ (by omega)]
    unfold pwOf
    rw [← pre_suf _ (128 + i) 256 (by omega), show 256 - 1 - (128 + i) = 127 - i by omega]

/-- Entry `lagBW + j` of the table, read after any later pushes, is the bit weight. -/
theorem lagList_bw (s rest : List F) (z : F) (j : Nat) (hj : j < 128) :
    (s ++ lagList env z ++ rest).getD (s.length + 771 + j) zero = bwOf env z j := by
  rw [List.append_assoc, show s.length + 771 + j = s.length + (771 + j) by omega, getD_mid,
    getD_left _ _ _ (by rw [lagList_length]; omega)]
  simp only [lagList, List.append_assoc]
  rw [getD_cur _ _ _ (515 + j) (by simp only [List.length_map, List.length_range] <;> omega), getD_cur _ _ _ (258 + j) (by simp only [List.length_map, List.length_range] <;> omega),
    getD_cur _ _ _ (129 + j) (by simp only [List.length_map, List.length_range] <;> omega), getD_cur _ _ _ j (by simp only [List.length_map, List.length_range] <;> omega),
    getD_left _ _ _ (by simp only [List.length_map, List.length_range] <;> omega), getD_range_map _ _ _ hj]

/-- Entry `lagPW + i` of the table, read after any later pushes, is the point weight of `Λ_i`. -/
theorem lagList_pw (s rest : List F) (z : F) (i : Nat) (hi : i < 128) :
    (s ++ lagList env z ++ rest).getD (s.length + 899 + i) zero = pwOf env z i := by
  rw [List.append_assoc, show s.length + 899 + i = s.length + (899 + i) by omega, getD_mid,
    getD_left _ _ _ (by rw [lagList_length]; omega)]
  simp only [lagList, List.append_assoc]
  rw [getD_cur _ _ _ (643 + i) (by simp only [List.length_map, List.length_range] <;> omega), getD_cur _ _ _ (386 + i) (by simp only [List.length_map, List.length_range] <;> omega),
    getD_cur _ _ _ (257 + i) (by simp only [List.length_map, List.length_range] <;> omega), getD_cur _ _ _ (128 + i) (by simp only [List.length_map, List.length_range] <;> omega),
    getD_cur _ _ _ i (by simp only [List.length_map, List.length_range] <;> omega), getD_range_map _ _ _ hi]

/-! ## At the skip domain of a challenge field -/

variable {CF : Dsig.BinField.ChallengeField}
-- `E`: the challenge field's elements.
set_option hygiene false in
local notation "E" => Dsig.BinField.ChallengeField.E CF
open Dsig.Compiler.ArxSkipSound (lagW lagW_bits lagW_points)

/-- **The bit weights are `lagW 128`**: with the environment's skip points those of
`ArxSkipSound.skipPt CF`, `bwOf` is the Lagrange weight of `s_j` among the 128 points of
`S` (`SkipDomain::bit_weights`). -/
theorem bwOf_eq (env : Env E) (hs : env.skipPt = (Dsig.Compiler.ArxSkipSound.skipPt CF)) (z : E) (j : Nat)
    (hj : j < 128) : bwOf env z j = lagW 128 j z := by
  rw [lagW_bits hj]
  unfold bwOf cOf lagD
  rw [hs]

/-- **The point weights are `lagW 256`** at the points `128 + i` of `Λ`
(`SkipDomain::point_weights`' upper half). -/
theorem pwOf_eq (env : Env E) (hs : env.skipPt = (Dsig.Compiler.ArxSkipSound.skipPt CF)) (z : E) (i : Nat)
    (hi : i < 128) : pwOf env z i = lagW 256 (128 + i) z := by
  rw [lagW_points (by omega)]
  unfold pwOf cOf lagD
  rw [hs]

#assert_std_axioms cOf_eq lagTab_eq lagList_bw lagList_pw bwOf_eq pwOf_eq

end Dsig.Verifier.ArxCLag
