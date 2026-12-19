import Dsig.Verifier.BinPcsCCoins

/-! # The compiled shape and grinding checks are `BinPcsVerify`'s

At the model instance (`BinPcsCModel.instModel`) and the descriptor of a row with `rowOk`:

* `claimsOk_model`: `BinPcsC.claimsOk` is `BinPcsVerify.claimsBad` negated;
* `shapeOk_model`: `BinPcsC.shapeOk` is `BinPcsVerify.shapeBad` negated;
* `powOk_model`: `BinPcsC.powOk w` is the conjunction of `verifyBound`'s three grinding checks
  (`powBits = 0 → nonce = 0`, the grinding word's low `powBits` bits, no canopies).

The hypotheses bound the lists' lengths and the nonce below `2^64`, which every value the
compiled instance holds satisfies (`BinPcsProof::from_bytes` reads each as a `u64`). -/

namespace Dsig.Verifier.BinPcsCChecks

set_option autoImplicit false

open Dsig.Verifier.BinPcsC
open Dsig.Verifier.BinPcsCModel
open Dsig.Verifier.BinPcsCCoins
open Dsig.Spine.BinPcsVerify
open Dsig.BinField Dsig.Piop CommRingOps
open Dsig.ConcreteSecurity.BinPcsPlan (Row)
open Dsig.Emit.Duplex (Permutation)

/-- `allFrom` from `i` holds exactly when its predicate holds on the range. -/
theorem allFrom_iff (n : UInt64) (p : UInt64 → Bool) (i : UInt64) :
    allFrom n p i = true ↔ ∀ j : UInt64, i.toNat ≤ j.toNat → j.toNat < n.toNat → p j = true := by
  constructor
  · intro h j hij hjn
    rw [allFrom] at h
    by_cases hi : i < n
    · have hi' : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.1 hi
      simp only [hi, ↓reduceDIte] at h
      by_cases hp : p i = true
      · simp only [hp, ↓reduceIte] at h
        by_cases hji : j.toNat = i.toNat
        · rw [show j = i from UInt64.toNat_inj.1 hji]; exact hp
        · exact (allFrom_iff n p (i + 1)).1 h j
            (by rw [toNat_succ (by have := n.toNat_lt; omega)]; omega) hjn
      · simp [hp] at h
    · exact absurd (UInt64.lt_iff_toNat_lt.2 (by omega)) hi
  · exact allFrom_true n p i
termination_by (n - i).toNat
decreasing_by exact sub_succ_lt hi

/-- `ofNat a == x` reads as `a = x.toNat` for `a` below `2^64`. -/
theorem ofNat_beq (a : Nat) (x : UInt64) (ha : a < 2 ^ 64) : (UInt64.ofNat a == x) = decide (a = x.toNat) := by
  by_cases h : a = x.toNat
  · subst h; simp [UInt64.ofNat_toNat]
  · have : UInt64.ofNat a ≠ x := fun e => h (by rw [← e, toNat_ofNat_lt ha])
    simp [this, h]

variable [Permutation] (ms : MerkleSuite) (r : Row) (hr : rowOk r = true) (pf : Proof) (claims : List (List E × E)) {Xw : List Nat}

local notation "W" => V (descriptorWords ms r ++ Xw) pf claims

include hr in
/-- **The claim check**: one to 1,024 claims, each at a point of `bitVars` coordinates. -/
theorem claimsOk_model (hK : claims.length < 2 ^ 64) (hlen : ∀ cl ∈ claims, cl.1.length < 2 ^ 64) :
    claimsOk W = !claimsBad r claims := by
  have hr' := RowOk.of hr
  have hbv := bitVars_model (Xw := Xw) ms r pf claims hr'
  have hKt : (Ops.claim W 0 0).toNat = claims.length := toNat_ofNat_lt hK
  have hall : allFrom (Ops.claim W 0 0) (fun i => Ops.claim W 1 i == bitVars W) 0 = true ↔
      ∀ cl ∈ claims, cl.1.length = r.bitVars := by
    rw [allFrom_iff]
    constructor
    · intro h cl hcl
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hcl
      have hi64 : i < 2 ^ 64 := by omega
      have := h (UInt64.ofNat i) (Nat.zero_le _) (by rw [toNat_ofNat_lt hi64, hKt]; exact hi)
      have hc : Ops.claim W 1 (UInt64.ofNat i) = UInt64.ofNat claims[i].1.length := by
        show claimM claims 1 (UInt64.ofNat i) = _
        simp only [claimM, show (1 : UInt64) ≠ 0 by decide, ↓reduceIte, toNat_ofNat_lt hi64,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      rw [hc, ofNat_beq _ _ (hlen _ (List.getElem_mem hi)), hbv] at this
      simpa using this
    · intro h j _ hj
      rw [hKt] at hj
      have hc : Ops.claim W 1 j = UInt64.ofNat claims[j.toNat].1.length := by
        show claimM claims 1 j = _
        simp only [claimM, show (1 : UInt64) ≠ 0 by decide, ↓reduceIte,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      rw [hc, ofNat_beq _ _ (hlen _ (List.getElem_mem hj)), hbv]
      simpa using h _ (List.getElem_mem hj)
  have h1 : ((1 : UInt64) ≤ Ops.claim W 0 0) ↔ 1 ≤ claims.length := by
    rw [UInt64.le_iff_toNat_le, hKt]; rfl
  have h2 : (Ops.claim W 0 0 ≤ 1024) ↔ claims.length ≤ 1024 := by
    rw [UInt64.le_iff_toNat_le, hKt]; rfl
  have hE : claims.isEmpty = decide (claims.length = 0) := by cases claims <;> rfl
  have hany : (claims.any fun cl => cl.1.length != r.bitVars) = !decide (∀ cl ∈ claims, cl.1.length = r.bitVars) := by
    by_cases hA : ∀ cl ∈ claims, cl.1.length = r.bitVars
    · rw [decide_eq_true hA]
      simp only [Bool.not_true, List.any_eq_false, bne_iff_ne, ne_eq, Decidable.not_not]
      exact hA
    · rw [decide_eq_false hA]
      simp only [Bool.not_false, List.any_eq_true, bne_iff_ne, ne_eq]
      exact Classical.byContradiction fun hc => hA fun cl hcl =>
        Classical.byContradiction fun hne => hc ⟨cl, hcl, hne⟩
  have hallB : allFrom (Ops.claim W 0 0) (fun i => Ops.claim W 1 i == bitVars W) 0 =
      decide (∀ cl ∈ claims, cl.1.length = r.bitVars) := by
    cases h : allFrom (Ops.claim W 0 0) (fun i => Ops.claim W 1 i == bitVars W) 0
    · exact (decide_eq_false fun hA => by rw [hall.2 hA] at h; exact absurd h (by decide)).symm
    · exact (decide_eq_true (hall.1 h)).symm
  unfold claimsOk claimsBad
  dsimp only
  rw [hallB, hany, hE]
  rcases Decidable.em (∀ cl ∈ claims, cl.1.length = r.bitVars) with hA | hA
  · rw [decide_eq_true hA]
    simp only [UInt64.le_iff_toNat_le, hKt]
    generalize claims.length = n
    by_cases hk : 1 ≤ n <;> by_cases hk' : n ≤ 1024 <;> simp [hk, hk'] <;> omega
  · rw [decide_eq_false hA]
    simp

include hr in
/-- **The shape check**: the proof's lengths are the row's. -/
theorem shapeOk_model (hK : claims.length < 2 ^ 64) (hlen : ∀ i, lengthM pf i < 2 ^ 64) :
    shapeOk W = !shapeBad r claims pf := by
  have hr' := RowOk.of hr
  have hns := nStages_model (Xw := Xw) ms r pf claims hr'
  have hfv := finalVars_model (Xw := Xw) ms r pf claims hr'
  have hp : ∀ i : UInt64, Ops.pword W 0 i = UInt64.ofNat (lengthM pf i.toNat) := fun _ => rfl
  have hc : Ops.claim W 0 0 = UInt64.ofNat claims.length := rfl
  have e0 := ofNat_beq _ (UInt64.ofNat claims.length) (hlen 0)
  have e1 := ofNat_beq _ (BinPcsC.wordVars W) (hlen 1)
  have e3 := ofNat_beq _ (nStages W - 1) (hlen 3)
  have e2 := ofNat_beq _ (BinPcsC.totalFolds W) (hlen 2)
  have e4 := ofNat_beq _ ((1 <<< finalVars W) + 1) (hlen 4)
  have e5 := ofNat_beq _ (nStages W) (hlen 5)
  rw [toNat_ofNat_lt hK] at e0
  rw [wordVars_model (Xw := Xw) ms r pf claims hr'] at e1
  rw [toNat_pred (UInt64.lt_iff_toNat_lt.2 (by rw [hns]; exact hr'.nst1)), hns] at e3
  rw [totalFolds_model (Xw := Xw) ms r pf claims hr'] at e2
  have h4 : ((1 : UInt64) <<< finalVars W + 1).toNat = 2 ^ r.finalVars + 1 := by
    have h32 := hr'.fv16
    have hpow : 2 ^ r.finalVars ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) h32
    have hlt : 2 ^ r.finalVars + 1 < 2 ^ 64 := by omega
    rw [UInt64.toNat_add, UInt64.toNat_shiftLeft, hfv, UInt64.toNat_one,
      Nat.mod_eq_of_lt (show r.finalVars < 64 by omega), Nat.one_shiftLeft,
      Nat.mod_eq_of_lt (show 2 ^ r.finalVars < 2 ^ 64 by omega), Nat.mod_eq_of_lt hlt]
  rw [h4] at e4
  rw [hns] at e5
  unfold shapeOk shapeBad
  rw [hp, hp, hp, hp, hp, hp, hc]
  simp only [show (UInt64.toNat 0) = 0 from rfl, show (UInt64.toNat 1) = 1 from rfl, show (UInt64.toNat 2) = 2 from rfl,
    show (UInt64.toNat 3) = 3 from rfl, show (UInt64.toNat 4) = 4 from rfl, show (UInt64.toNat 5) = 5 from rfl]
  rw [e0, e1, e3, e2, e4, e5]
  simp only [lengthM, bne, Bool.not_or, Bool.not_not]
  rfl

/-- **The grinding checks** on the grinding word `w`. -/
theorem powOk_model (hr : rowOk r = true) (hn : pf.nonce < 2 ^ 64) (hc : pf.canopies.length < 2 ^ 64) (w : UInt64) :
    powOk W w = (decide (r.powBits ≠ 0 ∨ pf.nonce = 0) && decide (w.toNat % 2 ^ r.powBits = 0) && pf.canopies.isEmpty) := by
  have hr' := RowOk.of hr
  have hpb := powBits_model (Xw := Xw) ms r pf claims hr'
  have hpow : 2 ^ r.powBits ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) hr'.pow
  have hpw : powBits W = UInt64.ofNat r.powBits := rfl
  have hno : Ops.pword W 1 0 = UInt64.ofNat pf.nonce := by
    show pwordM pf 1 0 = _
    simp [pwordM]
  have hca : Ops.pword W 0 6 = UInt64.ofNat pf.canopies.length := rfl
  have h1 : (powBits W != 0) = decide (r.powBits ≠ 0) := by
    rw [bne, hpw, ofNat_beq _ _ (by have := hr'.pow; omega)]; rfl
  have h2 : (Ops.pword W 1 0 == 0) = decide (pf.nonce = 0) := by
    rw [hno, ofNat_beq _ _ hn]; rfl
  have h3 : (w % (1 <<< powBits W) == 0) = decide (w.toNat % 2 ^ r.powBits = 0) := by
    have hm : (w % (1 <<< powBits W)).toNat = w.toNat % 2 ^ r.powBits := by
      rw [UInt64.toNat_mod, UInt64.toNat_shiftLeft, hpb, UInt64.toNat_one,
        Nat.mod_eq_of_lt (show r.powBits < 64 by have := hr'.pow; omega), Nat.one_shiftLeft,
        Nat.mod_eq_of_lt (show 2 ^ r.powBits < 2 ^ 64 by omega)]
    by_cases h : w.toNat % 2 ^ r.powBits = 0
    · have : w % (1 <<< powBits W) = 0 := UInt64.toNat_inj.1 (by rw [hm, h]; rfl)
      simp [this, h]
    · have : w % (1 <<< powBits W) ≠ 0 := fun e => h (by rw [← hm, e]; rfl)
      simp [this, h]
  have h4 : (Ops.pword W 0 6 == 0) = pf.canopies.isEmpty := by
    rw [hca, ofNat_beq _ _ hc]
    cases pf.canopies <;> simp
  unfold powOk
  rw [h1, h2, h3, h4]
  simp only [Bool.decide_or]

#assert_std_axioms allFrom_iff ofNat_beq claimsOk_model shapeOk_model powOk_model

end Dsig.Verifier.BinPcsCChecks
