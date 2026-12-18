import Dsig.Verifier.ArxCModel

/-! # The compiled run's vector forms are its bit-by-bit forms

`Dsig.Verifier.ArxC` computes an op of a slot run a register at a time (`opRegs`, through
`vadd`) or a constraint side at a time (`opTermV`, through `dot`) when every word it reads lies
wholly inside or wholly outside the run's sub-slot (`opFast`). At the model instance
(`Dsig.Verifier.ArxCSound.Model`) these equal the bit-by-bit definitions `opBit` and `opTerm`,
which `Dsig.Verifier.ArxCSlotsRun` proves equal to `ArxCSlots`' forward run. The theorems are
about the definitions that run.

* `wordAt_get`, `regAt_get`: entry `b` of a word's run is the bit `xAt` / `rbit` reads.
* `opRegs_eq`: `opRegs` pushes `opBit` at every bit.
* `opTermV_eq`: `opTermV` is `opTerm`.
-/

namespace Dsig.Verifier.ArxCVec

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Verifier.ArxCSound Dsig.Verifier.ArxCModel

set_option autoImplicit false

theorem one_shl (nv : UInt64) (h : nv.toNat < 64) : ((1 : UInt64) <<< nv).toNat = 2 ^ nv.toNat := by
  rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt h, Nat.shiftLeft_eq, show (1 : UInt64).toNat = 1 from rfl, Nat.one_mul]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) h)

theorem pow_le40 (n : Nat) (h : n ≤ 40) : 2 ^ n ≤ 2 ^ 40 := Nat.pow_le_pow_right (by omega) h

variable {F : Type} [LawfulField F] (env : Env F)

/-- The committed place of a slot word below `2^26` is below `2^27`. -/
theorem committed_lt (k : UInt64) (hk : k.toNat < 2 ^ 26) (hA : (ArxC.nAdv (Model env)).toNat < 2 ^ 26) :
    (ArxC.committed (Model env) k).toNat < 2 ^ 30 := by
  unfold ArxC.committed
  split
  · omega
  · split
    · rw [u_add (by omega)]; omega
    · rename_i _ h
      have : (k - ArxC.nIn (Model env)).toNat ≤ k.toNat := by
        by_cases hle : ArxC.nIn (Model env) ≤ k
        · rw [UInt64.toNat_sub_of_le _ _ hle]; omega
        · exact absurd (UInt64.lt_iff_toNat_lt.2 (by have := mt UInt64.le_iff_toNat_le.2 hle; omega)) h
      omega

/-- **Entry `b` of slot word `k`'s run is the bit `xAt` reads** at its slot position, for a word
wholly inside or wholly outside the sub-slot (`wordFast`), the zero run at `Z`. -/
theorem wordAt_get (t : Tok env) (tb lo nv Z k b : UInt64)
    (hnv : nv.toNat ≤ 40) (hlo : lo.toNat < 2 ^ 42) (htb : tb.toNat < 2 ^ 50)
    (hp : (ArxC.committed (Model env) k).toNat < 2 ^ 30) (hW : wdOf env.w ≤ 64) (hb : b.toNat < wdOf env.w)
    (hZ : ∀ i, i < wdOf env.w → t.s.getD (Z.toNat + i) zero = zero)
    (hf : ArxC.wordFast (H := Model env) lo nv k = true) :
    t.s.getD ((ArxC.wordAt (H := Model env) tb lo nv Z k).toNat + b.toNat) zero =
      (ArxC.xAt (H := Model env) t tb lo nv (ArxC.slotPos (Model env) k b) : F) := by
  have hw : (ArxC.wOf (Model env)).toNat = wdOf env.w := rfl
  have h2 := pow_le40 _ hnv
  have hsh := one_shl nv (by omega)
  unfold ArxC.wordAt ArxC.wordFast at *
  unfold ArxC.xAt ArxC.slotPos
  generalize hc : ArxC.committed (Model env) k = c at hp hf ⊢
  generalize hwW : ArxC.wOf (Model env) = w at hw hf ⊢
  have hcb : c.toNat * wdOf env.w ≤ 2 ^ 30 * 64 := Nat.mul_le_mul (by omega) hW
  have hpN : (c * w).toNat = c.toNat * wdOf env.w := by
    rw [UInt64.toNat_mul, hw, Nat.mod_eq_of_lt (by have := Nat.mul_le_mul_left c.toNat hW; omega)]
  have hpw : (c * w + w).toNat = c.toNat * wdOf env.w + wdOf env.w := by rw [u_add (by omega), hpN, hw]
  have hpb : (c * w + b).toNat = c.toNat * wdOf env.w + b.toNat := by rw [u_add (by omega), hpN]
  have he : (lo + (1 : UInt64) <<< nv).toNat = lo.toNat + 2 ^ nv.toNat := by rw [u_add (by omega), hsh]
  have hs1 : lo.toNat ≤ c.toNat * wdOf env.w → (c * w - lo).toNat = c.toNat * wdOf env.w - lo.toNat := fun h => by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [hpN]; exact h)), hpN]
  have hs2 : lo.toNat ≤ c.toNat * wdOf env.w + b.toNat → (c * w + b - lo).toNat = c.toNat * wdOf env.w + b.toNat - lo.toNat :=
    fun h => by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [hpb]; exact h)), hpb]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt,
    hpN, hpw, hpb, he, hsh] at hf ⊢
  split
  · rename_i h1
    rw [hs1 h1]
    split
    · rename_i h2
      rw [if_pos (by omega), hs2 (by omega), if_pos (by omega), get_def, u_add (by rw [hs1 h1]; omega), hs1 h1,
        u_add (by rw [hs2 (by omega)]; omega), hs2 (by omega)]
      congr 1; omega
    · rename_i h2
      rw [hZ _ hb]
      split
      · rename_i h3
        rw [hs2 h3, if_neg (by omega)]; rfl
      · rfl
  · rename_i h1
    rw [hZ _ hb, if_neg (by omega)]; rfl

/-- **Entry `b` of register `r`'s run is the bit `rbit` reads**: an op's register at `RB`, an
input's word by `wordAt_get`. -/
theorem regAt_get (t : Tok env) (tb lo nv RB Z r b : UInt64)
    (hnv : nv.toNat ≤ 40) (hlo : lo.toNat < 2 ^ 42) (htb : tb.toNat < 2 ^ 50) (hRB : RB.toNat < 2 ^ 50)
    (hr : r.toNat < 2 ^ 26) (hA : (ArxC.nAdv (Model env)).toNat < 2 ^ 26)
    (hW : wdOf env.w ≤ 64) (hb : b.toNat < wdOf env.w)
    (hZ : ∀ i, i < wdOf env.w → t.s.getD (Z.toNat + i) zero = zero)
    (hf : ArxC.regFast (H := Model env) lo nv r = true) :
    t.s.getD ((ArxC.regAt (H := Model env) tb lo nv RB Z r).toNat + b.toNat) zero =
      (ArxC.rbit (H := Model env) t tb lo nv RB r b : F) := by
  have hw : (ArxC.wOf (Model env)).toNat = wdOf env.w := rfl
  unfold ArxC.regAt ArxC.rbit
  unfold ArxC.regFast at hf
  split
  · rename_i hrn
    have hf' : ArxC.wordFast (H := Model env) lo nv r = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hf
      rcases hf with h | h
      · exact absurd hrn (by simpa using h)
      · exact h
    exact wordAt_get env t tb lo nv Z r b hnv hlo htb (committed_lt env r hr hA) hW hb hZ hf'
  · rename_i hrn
    have hle : ArxC.nIn (Model env) ≤ r := by simpa using hrn
    have hs : (r - ArxC.nIn (Model env)).toNat ≤ r.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ hle]; omega
    have hm : ((r - ArxC.nIn (Model env)) * ArxC.wOf (Model env)).toNat =
        (r - ArxC.nIn (Model env)).toNat * wdOf env.w := by
      rw [UInt64.toNat_mul, hw, Nat.mod_eq_of_lt (by have := Nat.mul_le_mul hs hW; omega)]
    have hmb : (r - ArxC.nIn (Model env)).toNat * wdOf env.w ≤ 2 ^ 26 * 64 := Nat.mul_le_mul (by omega) hW
    have h1 : (RB + (r - ArxC.nIn (Model env)) * ArxC.wOf (Model env)).toNat =
        RB.toNat + (r - ArxC.nIn (Model env)).toNat * wdOf env.w := by rw [u_add (by rw [hm]; omega), hm]
    rw [get_def, show (RB + (r - ArxC.nIn (Model env)) * ArxC.wOf (Model env) + b).toNat =
      (RB + (r - ArxC.nIn (Model env)) * ArxC.wOf (Model env)).toNat + b.toNat from u_add (by rw [h1]; omega)]

/-! ## Runs below the token -/

/-- A slot word's run lies below the token: inside the table of `eq(ρ, ·)`, or the zero run. -/
theorem wordAt_lt (t : Tok env) (tb lo nv Z k : UInt64)
    (hnv : nv.toNat ≤ 40) (hlo : lo.toNat < 2 ^ 42) (htb : tb.toNat + 2 ^ nv.toNat ≤ t.s.length)
    (hZl : Z.toNat + wdOf env.w ≤ t.s.length) (hlen : t.s.length < 2 ^ 44)
    (hp : (ArxC.committed (Model env) k).toNat < 2 ^ 30) (hW : wdOf env.w ≤ 64)
    (hf : ArxC.wordFast (H := Model env) lo nv k = true) :
    (ArxC.wordAt (H := Model env) tb lo nv Z k).toNat + wdOf env.w ≤ t.s.length := by
  have hw : (ArxC.wOf (Model env)).toNat = wdOf env.w := rfl
  have h2 := pow_le40 _ hnv
  have hsh := one_shl nv (by omega)
  unfold ArxC.wordAt ArxC.wordFast at *
  generalize ArxC.committed (Model env) k = c at hp hf ⊢
  generalize hwW : ArxC.wOf (Model env) = w at hw hf ⊢
  have hcb : c.toNat * wdOf env.w ≤ 2 ^ 30 * 64 := Nat.mul_le_mul (by omega) hW
  have hpN : (c * w).toNat = c.toNat * wdOf env.w := by
    rw [UInt64.toNat_mul, hw, Nat.mod_eq_of_lt (by omega)]
  have hpw : (c * w + w).toNat = c.toNat * wdOf env.w + wdOf env.w := by rw [u_add (by omega), hpN, hw]
  have he : (lo + (1 : UInt64) <<< nv).toNat = lo.toNat + 2 ^ nv.toNat := by rw [u_add (by omega), hsh]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt,
    hpN, hpw, he, hsh] at hf ⊢
  split
  · rename_i h1
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [hpN]; exact h1)), hpN]
    split
    · rw [u_add (by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [hpN]; exact h1)), hpN]; omega),
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [hpN]; exact h1)), hpN]
      omega
    · exact hZl
  · exact hZl

/-- A register's run lies below the token: an input's word, or an op's register below `o`. -/
theorem regAt_lt (t : Tok env) (tb lo nv RB Z o r : UInt64)
    (hnv : nv.toNat ≤ 40) (hlo : lo.toNat < 2 ^ 42) (htb : tb.toNat + 2 ^ nv.toNat ≤ t.s.length)
    (hZl : Z.toNat + wdOf env.w ≤ t.s.length) (hlen : t.s.length < 2 ^ 44)
    (hRB : RB.toNat + o.toNat * wdOf env.w ≤ t.s.length) (hA : (ArxC.nAdv (Model env)).toNat < 2 ^ 26)
    (hr : r.toNat < (ArxC.nIn (Model env)).toNat + o.toNat) (hro : (ArxC.nIn (Model env)).toNat + o.toNat < 2 ^ 26)
    (hW : wdOf env.w ≤ 64) (hf : ArxC.regFast (H := Model env) lo nv r = true) :
    (ArxC.regAt (H := Model env) tb lo nv RB Z r).toNat + wdOf env.w ≤ t.s.length := by
  have hw : (ArxC.wOf (Model env)).toNat = wdOf env.w := rfl
  unfold ArxC.regAt
  unfold ArxC.regFast at hf
  split
  · rename_i hrn
    have hf' : ArxC.wordFast (H := Model env) lo nv r = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hf
      rcases hf with h | h
      · exact absurd hrn (by simpa using h)
      · exact h
    exact wordAt_lt env t tb lo nv Z r hnv hlo htb hZl hlen (committed_lt env r (by omega) hA) hW hf'
  · rename_i hrn
    have hle : ArxC.nIn (Model env) ≤ r := by simpa using hrn
    have hs : (r - ArxC.nIn (Model env)).toNat + 1 ≤ o.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ hle]; have := UInt64.le_iff_toNat_le.1 hle; omega
    have hm : ((r - ArxC.nIn (Model env)) * ArxC.wOf (Model env)).toNat =
        (r - ArxC.nIn (Model env)).toNat * wdOf env.w := by
      rw [UInt64.toNat_mul, hw, Nat.mod_eq_of_lt (by have := Nat.mul_le_mul (show (r - ArxC.nIn (Model env)).toNat ≤ 2 ^ 26 by omega) hW; omega)]
    have hmo : (r - ArxC.nIn (Model env)).toNat * wdOf env.w + wdOf env.w ≤ o.toNat * wdOf env.w := by
      have := Nat.mul_le_mul_right (wdOf env.w) hs; rw [Nat.succ_mul] at this; omega
    rw [u_add (by rw [hm]; omega), hm]
    omega

/-- A `vadd` of three runs below `t`'s list, after entries pushed since. -/
theorem vadd_runs (t : Tok env) (L : List F) (x y z n : UInt64)
    (hx : x.toNat + n.toNat ≤ t.s.length) (hy : y.toNat + n.toNat ≤ t.s.length) (hz : z.toNat + n.toNat ≤ t.s.length) :
    ArxC.Ops.vadd (H := Model env) ({ t with s := t.s ++ L } : St F) x y z n =
      ({ t with s := t.s ++ (L ++ (List.range n.toNat).map fun i =>
        add (add (t.s.getD (x.toNat + i) zero) (t.s.getD (y.toNat + i) zero)) (t.s.getD (z.toNat + i) zero)) } : St F) := by
  rw [vadd_def]
  simp only [List.append_assoc]
  congr 3
  refine List.map_congr_left fun i hi => ?_
  simp only [List.mem_range] at hi
  rw [getD_left _ _ _ (by omega), getD_left _ _ _ (by omega), getD_left _ _ _ (by omega)]

theorem ofNat_ne0 (i : Nat) (h : i + 1 < 2 ^ 64) : (UInt64.ofNat (i + 1) == 0) = false := by
  rw [beq_eq_false_iff_ne]; intro h0; have := congrArg UInt64.toNat h0; rw [u_ofNat h] at this; simp at this

theorem ofNat_pred (i : Nat) (h : i + 1 < 2 ^ 64) : UInt64.ofNat (i + 1) - 1 = UInt64.ofNat i := by
  apply UInt64.toNat_inj.1
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [u_ofNat h]; simp)), u_ofNat h, u_ofNat (by omega)]
  simp

omit [LawfulField F] in
theorem range_first (f : Nat → F) (W : Nat) (hW : 1 ≤ W) :
    (List.range W).map f = f 0 :: (List.range (W - 1)).map fun i => f (i + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, W = m + 1 := ⟨W - 1, by omega⟩
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  rfl

omit [LawfulField F] in
theorem range_last (f : Nat → F) (W : Nat) (hW : 1 ≤ W) :
    (List.range W).map f = (List.range (W - 1)).map f ++ [f (W - 1)] := by
  obtain ⟨m, rfl⟩ : ∃ m, W = m + 1 := ⟨W - 1, by omega⟩
  rw [List.range_succ, List.map_append]
  rfl

/-! ## `opRegs` is `opBit` at every bit -/

section regs

variable (t : Tok env) (tb lo nv RB Z o a : UInt64)
  (hnv : nv.toNat ≤ 40) (hlo : lo.toNat < 2 ^ 42) (htb : tb.toNat + 2 ^ nv.toNat ≤ t.s.length)
  (hZl : Z.toNat + wdOf env.w ≤ t.s.length) (hZ : ∀ i, i < wdOf env.w → t.s.getD (Z.toNat + i) zero = zero)
  (hRB : RB.toNat + o.toNat * wdOf env.w ≤ t.s.length) (hlen : t.s.length < 2 ^ 44)
  (hA : (ArxC.nAdv (Model env)).toNat < 2 ^ 25) (hro : (ArxC.nIn (Model env)).toNat + o.toNat < 2 ^ 25)
  (ha : a.toNat ≤ o.toNat) (hW : 32 ≤ wdOf env.w ∧ wdOf env.w ≤ 64)

include hnv hlo htb hZl hZ hRB hlen hA hro hW in
/-- Register `r`'s run, read below `t`: `rbit` at every bit, and inside the list. -/
theorem reg_run (r : UInt64) (hr : r.toNat < (ArxC.nIn (Model env)).toNat + o.toNat)
    (hf : ArxC.regFast (H := Model env) lo nv r = true) :
    (ArxC.regAt (H := Model env) tb lo nv RB Z r).toNat + wdOf env.w ≤ t.s.length ∧
      ∀ i, i < wdOf env.w → t.s.getD ((ArxC.regAt (H := Model env) tb lo nv RB Z r).toNat + i) zero =
        (ArxC.rbit (H := Model env) t tb lo nv RB r (UInt64.ofNat i) : F) := by
  have htb' : tb.toNat < 2 ^ 50 := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) htb) (by omega)
  have hRB' : RB.toNat < 2 ^ 50 := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hRB) (by omega)
  refine ⟨regAt_lt env t tb lo nv RB Z o r hnv hlo htb hZl hlen hRB (by omega) hr (by omega) hW.2 hf, fun i hi => ?_⟩
  have := regAt_get env t tb lo nv RB Z r (UInt64.ofNat i) hnv hlo htb' hRB' (by omega) (by omega) hW.2
    (by rw [u_ofNat (by omega)]; exact hi) hZ hf
  rwa [u_ofNat (by omega)] at this

include hnv hlo htb hZl hZ hlen hA hro ha hW in
/-- Op `o`'s advice word's run, read below `t`: `abit` at every bit. -/
theorem adv_run (hf : ArxC.wordFast (H := Model env) lo nv (ArxC.nIn (Model env) + a) = true) :
    (ArxC.wordAt (H := Model env) tb lo nv Z (ArxC.nIn (Model env) + a)).toNat + wdOf env.w ≤ t.s.length ∧
      ∀ i, i < wdOf env.w → t.s.getD ((ArxC.wordAt (H := Model env) tb lo nv Z (ArxC.nIn (Model env) + a)).toNat + i) zero =
        (ArxC.abit (H := Model env) t tb lo nv a (UInt64.ofNat i) : F) := by
  have hk : (ArxC.nIn (Model env) + a).toNat < 2 ^ 26 := by rw [u_add (by omega)]; omega
  have htb' : tb.toNat < 2 ^ 50 := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) htb) (by omega)
  refine ⟨wordAt_lt env t tb lo nv Z _ hnv hlo htb hZl hlen (committed_lt env _ hk (by omega)) hW.2 hf, fun i hi => ?_⟩
  have := wordAt_get env t tb lo nv Z _ (UInt64.ofNat i) hnv hlo htb' (committed_lt env _ hk (by omega)) hW.2
    (by rw [u_ofNat (by omega)]; exact hi) hZ hf
  rwa [u_ofNat (by omega)] at this

include hnv hlo htb hZl hZ hRB hlen hA hro ha hW in
/-- **`opRegs` pushes `opBit` at every bit** of an op other than `lin` whose words are runs
(`opFast`), its operands earlier registers (`opOk`). -/
theorem opRegs_eq (hop : ArxC.opOk (Model env) o = true) (hlin : ArxC.tagOf (Model env) o ≠ 2)
    (hf : ArxC.opFast (H := Model env) lo nv o a = true) :
    ArxC.opRegs (H := Model env) t tb lo nv RB Z o a =
      ({ t with s := t.s ++ (List.range (wdOf env.w)).map fun b =>
        (ArxC.opBit (H := Model env) t tb lo nv RB o a (UInt64.ofNat b) : F) } : St F) := by
  have hw : (ArxC.wOf (Model env)).toNat = wdOf env.w := rfl
  have hw1 : (ArxC.wOf (Model env) - 1).toNat = wdOf env.w - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [hw]; simp; omega)), hw]; rfl
  have hRun := reg_run env t tb lo nv RB Z o hnv hlo htb hZl hZ hRB hlen hA hro hW
  have hAdv := adv_run env t tb lo nv Z o a hnv hlo htb hZl hZ hlen hA hro ha hW
  have hZr : ∀ i, i < wdOf env.w → t.s.getD (Z.toNat + i) zero = zero := hZ
  have hreg : ∀ r : UInt64, ArxC.regOk (Model env) o r = true → r.toNat < (ArxC.nIn (Model env)).toNat + o.toNat :=
    fun r h => by
      unfold ArxC.regOk at h
      have := UInt64.lt_iff_toNat_lt.1 (of_decide_eq_true h)
      rwa [u_add (by omega)] at this
  have hst : ∀ L : List F, ({ t with s := t.s ++ L } : St F) = { t with s := t.s ++ L } := fun _ => rfl
  have ht0 : t = ({ t with s := t.s ++ [] } : St F) := by cases t; simp
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hsucc : ∀ x : UInt64, x.toNat + 1 < 2 ^ 64 → (x + 1).toNat = x.toNat + 1 := fun x h => by
    rw [u_add (by simpa using h)]; rfl
  unfold ArxC.opRegs ArxC.opBit
  unfold ArxC.opFast at hf
  unfold ArxC.opOk at hop
  obtain ⟨tg, htg⟩ : ∃ tg, ArxC.tagOf (Model env) o = tg := ⟨_, rfl⟩
  rw [htg] at hlin
  simp only [htg] at hf hop ⊢
  have hW1 : 1 ≤ wdOf env.w := by omega
  by_cases t0 : tg = 0
  · subst t0
    simp only [beq_self_eq_true, Bool.true_or, ite_true, Bool.and_eq_true, ArxC.carry] at hf hop ⊢
    obtain ⟨⟨hfa, hfb⟩, hfv⟩ := hf
    obtain ⟨la, ga⟩ := hRun _ (hreg _ hop.1) hfa
    obtain ⟨lb, gb⟩ := hRun _ (hreg _ hop.2) hfb
    obtain ⟨lv, gv⟩ := hAdv hfv
    rw [vadd_def, vadd_def]
    simp only [h1, hw1, List.append_assoc]
    refine congrArg (fun L => ({ t with s := t.s ++ L } : St F)) ?_
    rw [range_first _ _ hW1]
    simp only [List.range_one, List.map_cons, List.map_nil, List.singleton_append]
    congr 1
    · rw [ga 0 (by omega), gb 0 (by omega), hZr 0 (by omega)]
      simp
    · refine List.map_congr_left fun i hi => ?_
      simp only [List.mem_range] at hi
      rw [getD_left _ _ _ (by rw [hsucc _ (by omega)]; omega), getD_left _ _ _ (by rw [hsucc _ (by omega)]; omega),
        getD_left _ _ _ (by omega), hsucc _ (by omega), hsucc _ (by omega),
        show (ArxC.regAt tb lo nv RB Z (ArxC.opA (Model env) o)).toNat + 1 + i =
          (ArxC.regAt tb lo nv RB Z (ArxC.opA (Model env) o)).toNat + (i + 1) by omega,
        show (ArxC.regAt tb lo nv RB Z (ArxC.opB (Model env) o)).toNat + 1 + i =
          (ArxC.regAt tb lo nv RB Z (ArxC.opB (Model env) o)).toNat + (i + 1) by omega,
        ga _ (by omega), gb _ (by omega), gv _ (by omega), ofNat_ne0 i (by omega), ofNat_pred i (by omega)]
      rfl
  by_cases t7 : tg = 7
  · subst t7
    simp (config := { decide := true }) only [beq_self_eq_true, Bool.or_true, Bool.true_or, ite_true, Bool.and_eq_true,
      ArxC.carry, Bool.false_eq_true, ite_false, Bool.or_false, Bool.false_or] at hf hop ⊢
    obtain ⟨⟨hfa, hfb⟩, hfv⟩ := hf
    obtain ⟨la, ga⟩ := hRun _ (hreg _ hop.1) hfa
    obtain ⟨lb, gb⟩ := hRun _ (hreg _ hop.2) hfb
    obtain ⟨lv, gv⟩ := hAdv hfv
    rw [vadd_def, vadd_def]
    simp only [h1, hw1, List.append_assoc]
    refine congrArg (fun L => ({ t with s := t.s ++ L } : St F)) ?_
    rw [range_first _ _ hW1]
    simp only [List.range_one, List.map_cons, List.map_nil, List.singleton_append]
    congr 1
    · rw [ga 0 (by omega), gb 0 (by omega), hZr 0 (by omega)]
      simp
    · refine List.map_congr_left fun i hi => ?_
      simp only [List.mem_range] at hi
      rw [getD_left _ _ _ (by rw [hsucc _ (by omega)]; omega), getD_left _ _ _ (by rw [hsucc _ (by omega)]; omega),
        getD_left _ _ _ (by omega), hsucc _ (by omega), hsucc _ (by omega),
        show (ArxC.regAt tb lo nv RB Z (ArxC.opA (Model env) o)).toNat + 1 + i =
          (ArxC.regAt tb lo nv RB Z (ArxC.opA (Model env) o)).toNat + (i + 1) by omega,
        show (ArxC.regAt tb lo nv RB Z (ArxC.opB (Model env) o)).toNat + 1 + i =
          (ArxC.regAt tb lo nv RB Z (ArxC.opB (Model env) o)).toNat + (i + 1) by omega,
        ga _ (by omega), gb _ (by omega), gv _ (by omega), ofNat_ne0 i (by omega), ofNat_pred i (by omega)]
      rfl
  by_cases t1 : tg = 1
  · subst t1
    simp (config := { decide := true }) only [beq_self_eq_true, ite_true, Bool.and_eq_true,
      ArxC.carry, Bool.false_eq_true, ite_false, Bool.or_false, Bool.false_or] at hf hop ⊢
    obtain ⟨hfa, hfv⟩ := hf
    obtain ⟨la, ga⟩ := hRun _ (hreg _ hop.1) hfa
    obtain ⟨lv, gv⟩ := hAdv hfv
    rw [vadd_def, vadd_def]
    simp only [h1, hw1, List.append_assoc]
    refine congrArg (fun L => ({ t with s := t.s ++ L } : St F)) ?_
    rw [range_first _ _ hW1]
    simp only [List.range_one, List.map_cons, List.map_nil, List.singleton_append]
    congr 1
    · rw [ga 0 (by omega), hZr 0 (by omega)]
      simp only [add_zero]
      simp only [show (UInt64.ofNat 0 == 0) = true from rfl, ite_true, zero_def, add_def, add_zero]
    · refine List.map_congr_left fun i hi => ?_
      simp only [List.mem_range] at hi
      rw [getD_left _ _ _ (by rw [hsucc _ (by omega)]; omega), getD_left _ _ _ (by omega),
        getD_left _ _ _ (by omega), hsucc _ (by omega),
        show (ArxC.regAt tb lo nv RB Z (ArxC.opA (Model env) o)).toNat + 1 + i =
          (ArxC.regAt tb lo nv RB Z (ArxC.opA (Model env) o)).toNat + (i + 1) by omega,
        ga _ (by omega), gv _ (by omega), hZr i (by omega), ofNat_ne0 i (by omega), ofNat_pred i (by omega), add_zero]
      rfl
  by_cases t3 : tg = 3
  · subst t3
    simp (config := { decide := true }) only [beq_self_eq_true, ite_true, Bool.and_eq_true,
      Bool.false_eq_true, ite_false, Bool.or_false, Bool.false_or] at hf hop ⊢
    obtain ⟨⟨⟨_, _⟩, hfv⟩, hfc⟩ := hf
    obtain ⟨lc, gc⟩ := hRun _ (hreg _ hop.2) hfc
    obtain ⟨lv, gv⟩ := hAdv hfv
    rw [vadd_def]
    refine congrArg (fun L => ({ t with s := t.s ++ L } : St F)) ?_
    rw [hw]
    refine List.map_congr_left fun i hi => ?_
    simp only [List.mem_range] at hi
    rw [gv _ hi, gc _ hi, hZr i hi, add_zero]
    rfl
  by_cases t8 : tg = 8
  · subst t8
    simp (config := { decide := true }) only [beq_self_eq_true, Bool.or_true, ite_true, Bool.and_eq_true,
      Bool.false_eq_true, ite_false, Bool.or_false, Bool.false_or] at hf hop ⊢
    obtain ⟨⟨_, _⟩, hfv⟩ := hf
    obtain ⟨lv, gv⟩ := hAdv hfv
    have hwm : (ArxC.wordAt (H := Model env) tb lo nv Z (ArxC.nIn (Model env) + a) + (ArxC.wOf (Model env) - 1)).toNat =
        (ArxC.wordAt (H := Model env) tb lo nv Z (ArxC.nIn (Model env) + a)).toNat + (wdOf env.w - 1) := by
      rw [u_add (by rw [hw1]; omega), hw1]
    rw [vadd_def, vadd_def]
    simp only [h1, hw1, List.append_assoc, hwm]
    refine congrArg (fun L => ({ t with s := t.s ++ L } : St F)) ?_
    rw [range_first _ _ hW1]
    simp only [List.range_one, List.map_cons, List.map_nil, List.singleton_append]
    congr 1
    · rw [hZr 0 (by omega), Nat.add_zero, gv _ (by omega), add_zero, add_zero,
        show UInt64.ofNat (wdOf env.w - 1) = ArxC.wOf (Model env) - 1 from by
          apply UInt64.toNat_inj.1; rw [u_ofNat (by omega), hw1]]
      simp
    · refine List.map_congr_left fun i hi => ?_
      simp only [List.mem_range] at hi
      rw [getD_left _ _ _ (by omega), hZr i (by omega), add_zero, add_zero, ofNat_ne0 i (by omega)]
      rfl
  by_cases t456 : tg = 4 ∨ tg = 5 ∨ tg = 6
  · have e0 : (tg == 0) = false := by simp [t0]
    have e1 : (tg == 1) = false := by simp [t1]
    have e2 : (tg == 2) = false := by simp [hlin]
    have e3 : (tg == 3) = false := by simp [t3]
    have e7 : (tg == 7) = false := by simp [t7]
    have e8 : (tg == 8) = false := by simp [t8]
    have e9 : (tg == 9) = false := by rcases t456 with h | h | h <;> subst h <;> rfl
    have e10 : (tg == 10) = false := by rcases t456 with h | h | h <;> subst h <;> rfl
    have e456 : (tg == 4 || tg == 5 || tg == 6) = true := by rcases t456 with h | h | h <;> subst h <;> rfl
    simp only [e0, e1, e2, e3, e7, e8, e9, e10, e456, Bool.or_false, Bool.false_or, Bool.false_eq_true, ite_false,
      ite_true, Bool.and_eq_true] at hf hop ⊢
    obtain ⟨_, hfv⟩ := hf
    obtain ⟨lv, gv⟩ := hAdv hfv
    rw [vadd_def]
    refine congrArg (fun L => ({ t with s := t.s ++ L } : St F)) ?_
    rw [hw]
    refine List.map_congr_left fun i hi => ?_
    simp only [List.mem_range] at hi
    rw [gv _ hi, hZr i hi, add_zero, add_zero]
  · exfalso
    have e0 : (tg == 0) = false := by simp [t0]
    have e1 : (tg == 1) = false := by simp [t1]
    have e2 : (tg == 2) = false := by simp [hlin]
    have e3 : (tg == 3) = false := by simp [t3]
    have e7 : (tg == 7) = false := by simp [t7]
    have e8 : (tg == 8) = false := by simp [t8]
    have e456 : (tg == 4 || tg == 5 || tg == 6) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;> intro h <;> exact t456 (by simp [h])
    simp only [e0, e1, e2, e3, e7, e8, e456, Bool.or_false, Bool.false_eq_true, ite_false] at hf


include hnv hlo htb hZl hZ hRB hlen hA hro hW in
/-- **A `lin` term's source run within a segment**: from the segment's start `s` to any bit `b`
before the term's next break (`termBrk`), the entry `termSrc` at `s` plus `b - s` is below the
token and holds the shifted bit `sbit` at `b`. -/
theorem seg_get (u : UInt64) (hr : (ArxC.termReg (Model env) u).toNat < (ArxC.nIn (Model env)).toNat + o.toNat)
    (hf : ArxC.regFast (H := Model env) lo nv (ArxC.termReg (Model env) u) = true)
    (s b : Nat) (hsb : s ≤ b) (hb : b < wdOf env.w)
    (hseg : b = s ∨ b < (ArxC.termBrk (H := Model env) u (UInt64.ofNat s)).toNat) :
    (ArxC.termSrc (H := Model env) tb lo nv RB Z u (UInt64.ofNat s)).toNat + (b - s) < t.s.length ∧
      t.s.getD ((ArxC.termSrc (H := Model env) tb lo nv RB Z u (UInt64.ofNat s)).toNat + (b - s)) zero =
        (ArxC.sbit (H := Model env) t tb lo nv RB (ArxC.termReg (Model env) u) (ArxC.termCode (Model env) u)
          (UInt64.ofNat b) : F) := by
  have hw : (ArxC.wOf (Model env)).toNat = wdOf env.w := rfl
  obtain ⟨lr, gr⟩ := reg_run env t tb lo nv RB Z o hnv hlo htb hZl hZ hRB hlen hA hro hW _ hr hf
  unfold ArxC.termSrc ArxC.sbit
  unfold ArxC.termBrk at hseg
  dsimp only at hseg ⊢
  generalize ArxC.regAt (H := Model env) tb lo nv RB Z (ArxC.termReg (Model env) u) = R at lr gr
  generalize ArxC.termReg (Model env) u = r at gr
  generalize ArxC.termCode (Model env) u = code at hseg ⊢
  generalize hwW : ArxC.wOf (Model env) = w at hw hseg ⊢
  have hk : (code &&& 255).toNat < 256 := by
    rw [UInt64.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  generalize code &&& 255 = k at hk hseg ⊢
  generalize code >>> 8 = tg at hseg ⊢
  have hs64 : (UInt64.ofNat s).toNat = s := u_ofNat (by omega)
  have hb64 : (UInt64.ofNat b).toNat = b := u_ofNat (by omega)
  have hZb : Z.toNat + (b - s) < t.s.length := by omega
  have hZv : t.s.getD (Z.toNat + (b - s)) zero = zero := hZ _ (by omega)
  by_cases t0 : tg = 0
  · subst t0
    simp only [beq_self_eq_true, ite_true]
    rw [u_add (by omega), hs64, show R.toNat + s + (b - s) = R.toNat + b by omega]
    exact ⟨by omega, gr b hb⟩
  have e0 : (tg == 0) = false := by simp [t0]
  simp only [e0, Bool.false_eq_true, ite_false] at hseg ⊢
  have hkm : (k % w).toNat = k.toNat % wdOf env.w := by rw [UInt64.toNat_mod, hw]
  have hkw : k.toNat % wdOf env.w < wdOf env.w := Nat.mod_lt _ (by omega)
  by_cases t1 : tg = 1
  · subst t1
    simp only [beq_self_eq_true, ite_true] at hseg ⊢
    have hsk : (UInt64.ofNat s + k % w).toNat = s + k.toNat % wdOf env.w := by rw [u_add (by omega), hs64, hkm]
    have hbk : ((UInt64.ofNat b + k) % w).toNat = (b + k.toNat) % wdOf env.w := by
      rw [UInt64.toNat_mod, u_add (by omega), hb64, hw]
    have hmod : (b + k.toNat) % wdOf env.w = if b + k.toNat % wdOf env.w < wdOf env.w then b + k.toNat % wdOf env.w
        else b + k.toNat % wdOf env.w - wdOf env.w := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt hb]
      split
      · exact Nat.mod_eq_of_lt (by omega)
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hx : (w - k % w).toNat = wdOf env.w - k.toNat % wdOf env.w := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [hkm, hw]; omega)), hkm, hw]
    simp only [UInt64.lt_iff_toNat_lt, hsk, hw] at hseg ⊢
    have hrd : ∀ j, j < wdOf env.w → t.s.getD (R.toNat + j) zero = (ArxC.rbit (H := Model env) t tb lo nv RB r
        (UInt64.ofNat j) : F) := gr
    by_cases hlt : s + k.toNat % wdOf env.w < wdOf env.w
    · rw [if_pos hlt, u_add (by omega), hsk]
      have hbl : b + k.toNat % wdOf env.w < wdOf env.w := by
        rcases hseg with h | h
        · omega
        · simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, hs64, hx, hw] at h
          split at h <;> omega
      have hi : ((UInt64.ofNat b + k) % w) = UInt64.ofNat (b + k.toNat % wdOf env.w) := by
        apply UInt64.toNat_inj.1; rw [hbk, hmod, if_pos hbl, u_ofNat (by omega)]
      rw [hi, show R.toNat + (s + k.toNat % wdOf env.w) + (b - s) = R.toNat + (b + k.toNat % wdOf env.w) by omega]
      exact ⟨by omega, hrd _ hbl⟩
    · rw [if_neg hlt]
      have hle : w ≤ UInt64.ofNat s + k % w := UInt64.le_iff_toNat_le.2 (by rw [hsk, hw]; omega)
      rw [u_add (by rw [UInt64.toNat_sub_of_le _ _ hle, hsk, hw]; omega), UInt64.toNat_sub_of_le _ _ hle, hsk, hw]
      have hi : ((UInt64.ofNat b + k) % w) = UInt64.ofNat (b + k.toNat % wdOf env.w - wdOf env.w) := by
        apply UInt64.toNat_inj.1; rw [hbk, hmod, if_neg (by omega), u_ofNat (by omega)]
      rw [hi, show R.toNat + (s + k.toNat % wdOf env.w - wdOf env.w) + (b - s) =
        R.toNat + (b + k.toNat % wdOf env.w - wdOf env.w) by omega]
      exact ⟨by omega, hrd _ (by omega)⟩
  have e1 : (tg == 1) = false := by simp [t1]
  simp only [e1, Bool.false_eq_true, ite_false] at hseg ⊢
  have hsk : (UInt64.ofNat s + k).toNat = s + k.toNat := by rw [u_add (by omega), hs64]
  have hbk : (UInt64.ofNat b + k).toNat = b + k.toNat := by rw [u_add (by omega), hb64]
  by_cases t2 : tg = 2
  · subst t2
    simp only [beq_self_eq_true, ite_true] at hseg ⊢
    simp only [UInt64.lt_iff_toNat_lt, hsk, hbk, hw]
    by_cases hlt : s + k.toNat < wdOf env.w
    · have hbl : b + k.toNat < wdOf env.w := by
        rcases hseg with h | h
        · omega
        · have hx : (w - k).toNat = wdOf env.w - k.toNat := by
            rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [hw]; omega)), hw]
          simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, hs64, hx, hw] at h
          split at h <;> omega
      rw [if_pos hlt, if_pos hbl, u_add (by omega), hsk, show R.toNat + (s + k.toNat) + (b - s) = R.toNat + (b + k.toNat) by omega,
        show UInt64.ofNat b + k = UInt64.ofNat (b + k.toNat) from UInt64.toNat_inj.1 (by rw [hbk, u_ofNat (by omega)])]
      exact ⟨by omega, gr _ hbl⟩
    · rw [if_neg hlt, if_neg (by omega)]
      exact ⟨hZb, hZv⟩
  have e2 : (tg == 2) = false := by simp [t2]
  simp only [e2, Bool.false_eq_true, ite_false] at hseg ⊢
  simp only [UInt64.le_iff_toNat_le, hs64, hb64]
  by_cases hle : k.toNat ≤ s
  · rw [if_pos hle, if_pos (by omega)]
    have hsub : (UInt64.ofNat s - k).toNat = s - k.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [hs64]; omega)), hs64]
    rw [u_add (by omega), hsub, show R.toNat + (s - k.toNat) + (b - s) = R.toNat + (b - k.toNat) by omega,
      show UInt64.ofNat b - k = UInt64.ofNat (b - k.toNat) from UInt64.toNat_inj.1 (by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [hb64]; omega)), hb64, u_ofNat (by omega)])]
    exact ⟨by omega, gr _ (by omega)⟩
  · rw [if_neg hle, if_neg ?_]
    · exact ⟨hZb, hZv⟩
    · rcases hseg with h | h
      · omega
      · simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, hs64, hw] at h
        split at h <;> omega


omit [LawfulField F] in
theorem min3_le (e0 e1 e2 : UInt64) :
    let e := if e0 < e1 then (if e0 < e2 then e0 else e2) else (if e1 < e2 then e1 else e2)
    e.toNat ≤ e0.toNat ∧ e.toNat ≤ e1.toNat ∧ e.toNat ≤ e2.toNat := by
  intro e
  have h01 := @UInt64.lt_iff_toNat_lt e0 e1
  have h02 := @UInt64.lt_iff_toNat_lt e0 e2
  have h12 := @UInt64.lt_iff_toNat_lt e1 e2
  simp only [e]
  split <;> split <;> simp only [UInt64.lt_iff_toNat_lt, UInt64.not_lt, UInt64.le_iff_toNat_le] at * <;> omega

include hnv hlo htb hZl hZ hRB hlen hA hro hW in
/-- **`linSegs` pushes `opBit` at every bit from `s` on** for a `lin` op of at most three terms
whose registers are runs. -/
theorem linSegs_eq (htg : ArxC.tagOf (Model env) o = 2) (hc : (ArxC.opC (Model env) o).toNat ≤ 3)
    (hterms : ∀ u, u < (ArxC.opC (Model env) o).toNat →
      (ArxC.termReg (Model env) (ArxC.opB (Model env) o + UInt64.ofNat u)).toNat <
          (ArxC.nIn (Model env)).toNat + o.toNat ∧
        ArxC.regFast (H := Model env) lo nv (ArxC.termReg (Model env) (ArxC.opB (Model env) o + UInt64.ofNat u)) = true) :
    ∀ m s (L : List F), wdOf env.w - s = m → s ≤ wdOf env.w →
      L = (List.range s).map (fun b => (ArxC.opBit (H := Model env) t tb lo nv RB o a (UInt64.ofNat b) : F)) →
      ArxC.linSegs (H := Model env) ({ t with s := t.s ++ L } : St F) tb lo nv RB Z o (UInt64.ofNat s) =
        ({ t with s := t.s ++ (List.range (wdOf env.w)).map fun b =>
          (ArxC.opBit (H := Model env) t tb lo nv RB o a (UInt64.ofNat b) : F) } : St F) := by
  have hw : (ArxC.wOf (Model env)).toNat = wdOf env.w := rfl
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro s L hm hs hL
    rw [ArxC.linSegs]
    by_cases hsw : s < wdOf env.w
    · have hsw' : UInt64.ofNat s < ArxC.wOf (Model env) := UInt64.lt_iff_toNat_lt.2 (by rw [u_ofNat (by omega), hw]; exact hsw)
      rw [dif_pos hsw']
      dsimp only
      have hc' : ∀ u : Nat, u < 3 → (UInt64.ofNat u < ArxC.opC (Model env) o) = (u < (ArxC.opC (Model env) o).toNat) :=
        fun u hu => by rw [eq_iff_iff, UInt64.lt_iff_toNat_lt, u_ofNat (by omega)]
      -- each term's break bounds the segment
      have hbrk : ∀ u : Nat, u < (ArxC.opC (Model env) o).toNat → u < 3 →
          ArxC.segBrk (H := Model env) o (UInt64.ofNat u) (UInt64.ofNat s) =
            ArxC.termBrk (H := Model env) (ArxC.opB (Model env) o + UInt64.ofNat u) (UInt64.ofNat s) := fun u hu h3 => by
        unfold ArxC.segBrk; rw [if_pos (by rw [hc' u h3]; exact hu)]
      have hsrcZ : ∀ u : Nat, ¬ u < (ArxC.opC (Model env) o).toNat → u < 3 →
          ArxC.segSrc (H := Model env) tb lo nv RB Z o (UInt64.ofNat u) (UInt64.ofNat s) = Z := fun u hu h3 => by
        unfold ArxC.segSrc; rw [if_neg (by rw [hc' u h3]; exact hu)]
      have hsrcT : ∀ u : Nat, u < (ArxC.opC (Model env) o).toNat → u < 3 →
          ArxC.segSrc (H := Model env) tb lo nv RB Z o (UInt64.ofNat u) (UInt64.ofNat s) =
            ArxC.termSrc (H := Model env) tb lo nv RB Z (ArxC.opB (Model env) o + UInt64.ofNat u) (UInt64.ofNat s) :=
        fun u hu h3 => by unfold ArxC.segSrc; rw [if_pos (by rw [hc' u h3]; exact hu)]
      generalize hb0 : ArxC.segBrk (H := Model env) o 0 (UInt64.ofNat s) = e0
      generalize hb1 : ArxC.segBrk (H := Model env) o 1 (UInt64.ofNat s) = e1
      generalize hb2 : ArxC.segBrk (H := Model env) o 2 (UInt64.ofNat s) = e2
      have hmin := min3_le e0 e1 e2
      dsimp only at hmin
      generalize hE : (if e0 < e1 then (if e0 < e2 then e0 else e2) else (if e1 < e2 then e1 else e2)) = e at hmin ⊢
      have hs64 : (UInt64.ofNat s).toNat = s := u_ofNat (by omega)
      have hcase : (s < e.toNat ∧ e.toNat ≤ wdOf env.w ∧
          (if UInt64.ofNat s < e && e ≤ ArxC.wOf (Model env) then e else UInt64.ofNat s + 1) = e) ∨
          (if UInt64.ofNat s < e && e ≤ ArxC.wOf (Model env) then e else UInt64.ofNat s + 1) = UInt64.ofNat (s + 1) := by
        by_cases h : s < e.toNat ∧ e.toNat ≤ wdOf env.w
        · refine Or.inl ⟨h.1, h.2, if_pos ?_⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, hs64, hw]
          exact h
        · refine Or.inr ?_
          rw [if_neg ?_]
          · exact UInt64.toNat_inj.1 (by
              rw [u_add (by rw [hs64, show (1 : UInt64).toNat = 1 from rfl]; omega), hs64, u_ofNat (by omega)]; rfl)
          · simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, hs64, hw]
            exact h
      generalize he' : (if UInt64.ofNat s < e && e ≤ ArxC.wOf (Model env) then e else UInt64.ofNat s + 1) = e' at hcase ⊢
      have hE1 : s < e'.toNat ∧ e'.toNat ≤ wdOf env.w := by
        rcases hcase with ⟨h1, h2, h3⟩ | h
        · rw [h3]; exact ⟨h1, h2⟩
        · rw [h, u_ofNat (by omega)]; omega
      -- the bits of the segment
      have hin : ∀ u : Nat, u < (ArxC.opC (Model env) o).toNat → u < 3 → ∀ b, s ≤ b → b < e'.toNat →
          b = s ∨ b < (ArxC.termBrk (H := Model env) (ArxC.opB (Model env) o + UInt64.ofNat u) (UInt64.ofNat s)).toNat :=
        fun u hu h3 b hsb hb => by
          rcases hcase with ⟨h1, h2, h3'⟩ | h
          · right
            rw [← hbrk u hu h3]
            have : e.toNat ≤ (ArxC.segBrk (H := Model env) o (UInt64.ofNat u) (UInt64.ofNat s)).toNat := by
              obtain rfl | rfl | rfl : u = 0 ∨ u = 1 ∨ u = 2 := by omega
              · rw [show UInt64.ofNat 0 = 0 from rfl, hb0]; exact hmin.1
              · rw [show UInt64.ofNat 1 = 1 from rfl, hb1]; exact hmin.2.1
              · rw [show UInt64.ofNat 2 = 2 from rfl, hb2]; exact hmin.2.2
            rw [h3'] at hb; omega
          · left; rw [h, u_ofNat (by omega)] at hb; omega
      -- each source run: below the token, holding the term's bits or zeros
      have hG : ∀ u : Nat, u < 3 → (∀ i, i < e'.toNat - s →
          (ArxC.segSrc (H := Model env) tb lo nv RB Z o (UInt64.ofNat u) (UInt64.ofNat s)).toNat + i < t.s.length ∧
          t.s.getD ((ArxC.segSrc (H := Model env) tb lo nv RB Z o (UInt64.ofNat u) (UInt64.ofNat s)).toNat + i) zero =
            if u < (ArxC.opC (Model env) o).toNat then
              (ArxC.sbit (H := Model env) t tb lo nv RB (ArxC.termReg (Model env) (ArxC.opB (Model env) o + UInt64.ofNat u))
                (ArxC.termCode (Model env) (ArxC.opB (Model env) o + UInt64.ofNat u)) (UInt64.ofNat (s + i)) : F)
            else zero) := fun u h3 i hi => by
        by_cases hu : u < (ArxC.opC (Model env) o).toNat
        · rw [hsrcT u hu h3, if_pos hu]
          have := seg_get env t tb lo nv RB Z o hnv hlo htb hZl hZ hRB hlen hA hro hW _ (hterms u hu).1 (hterms u hu).2
            s (s + i) (by omega) (by omega) (hin u hu h3 (s + i) (by omega) (by omega))
          rwa [show s + i - s = i by omega] at this
        · rw [hsrcZ u hu h3, if_neg hu]
          exact ⟨by omega, hZ i (by omega)⟩
      have hn : (e' - UInt64.ofNat s).toNat = e'.toNat - s := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [hs64]; omega)), hs64]
      have hbd : ∀ u : Nat, u < 3 →
          (ArxC.segSrc (H := Model env) tb lo nv RB Z o (UInt64.ofNat u) (UInt64.ofNat s)).toNat +
            (e' - UInt64.ofNat s).toNat ≤ t.s.length := fun u h3 => by
        rw [hn]; have := (hG u h3 (e'.toNat - s - 1) (by omega)).1; omega
      have hb0' := hbd 0 (by omega)
      have hb1' := hbd 1 (by omega)
      have hb2' := hbd 2 (by omega)
      simp only [show UInt64.ofNat 0 = 0 from rfl, show UInt64.ofNat 1 = 1 from rfl,
        show UInt64.ofNat 2 = 2 from rfl] at hb0' hb1' hb2'
      have he'N : e' = UInt64.ofNat e'.toNat := (UInt64.ofNat_toNat).symm
      rw [vadd_runs env t L _ _ _ _ hb0' hb1' hb2', hn]
      obtain ⟨E, hE64, rfl⟩ : ∃ E, E < 2 ^ 64 ∧ e' = UInt64.ofNat E := ⟨e'.toNat, e'.toNat_lt, he'N⟩
      rw [u_ofNat hE64] at hE1 ⊢
      refine ih (wdOf env.w - E) (by omega) E _ rfl hE1.2 ?_
      rw [hL, show E = s + (E - s) by omega, List.range_add, List.map_append, List.map_map,
        show s + (E - s) - s = E - s by omega]
      congr 1
      refine List.map_congr_left fun i hi => ?_
      simp only [List.mem_range] at hi
      have hi' : i < (UInt64.ofNat E).toNat - s := by rw [u_ofNat hE64]; omega
      have g0 := (hG 0 (by omega) i hi').2
      have g1 := (hG 1 (by omega) i hi').2
      have g2 := (hG 2 (by omega) i hi').2
      simp only [show UInt64.ofNat 0 = 0 from rfl, show UInt64.ofNat 1 = 1 from rfl,
        show UInt64.ofNat 2 = 2 from rfl] at g0 g1 g2
      simp only [Function.comp, g0, g1, g2]
      unfold ArxC.opBit
      simp only [htg, show ((2 : UInt64) == 0 || (2 : UInt64) == 7) = false from rfl,
        show ((2 : UInt64) == 1) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ite_false, ite_true]
      rw [sum_eq]
      have hcN : (ArxC.opC (Model env) o).toNat = 0 ∨ (ArxC.opC (Model env) o).toNat = 1 ∨
          (ArxC.opC (Model env) o).toNat = 2 ∨ (ArxC.opC (Model env) o).toNat = 3 := by omega
      rcases hcN with h | h | h | h <;> rw [h] <;>
        simp only [sumTo, show UInt64.ofNat 0 = 0 from rfl, show UInt64.ofNat 1 = 1 from rfl,
          show UInt64.ofNat 2 = 2 from rfl, show (0 : Nat) < 1 from by decide, show (0 : Nat) < 2 from by decide,
          show (1 : Nat) < 2 from by decide, show (0 : Nat) < 3 from by decide, show (1 : Nat) < 3 from by decide,
          show (2 : Nat) < 3 from by decide, show ¬ (0 : Nat) < 0 from by decide, show ¬ (1 : Nat) < 0 from by decide,
          show ¬ (2 : Nat) < 0 from by decide, show ¬ (1 : Nat) < 1 from by decide, show ¬ (2 : Nat) < 1 from by decide,
          show ¬ (2 : Nat) < 2 from by decide, ite_true, ite_false, add_zero, zero_add]
    · have hsw' : ¬ UInt64.ofNat s < ArxC.wOf (Model env) := fun h => hsw (by
        have := UInt64.lt_iff_toNat_lt.1 h; rwa [u_ofNat (by omega), hw] at this)
      rw [dif_neg hsw', hL, show s = wdOf env.w by omega]

end regs

/-! ## `opTermV` is `opTerm` -/

theorem sumTo_plus (f g : Nat → F) : ∀ n, sumTo (fun x => add (f x) (g x)) n = add (sumTo f n) (sumTo g n)
  | 0 => (add_zero _).symm
  | n + 1 => by
    show add (sumTo _ n) (add (f n) (g n)) = add (add (sumTo f n) (f n)) (add (sumTo g n) (g n))
    rw [sumTo_plus f g n, add_assoc, add_assoc, ← add_assoc (f n), add_comm (f n) (sumTo g n), add_assoc]

theorem sumTo_shift (f : Nat → F) : ∀ n, sumTo f (n + 1) = add (f 0) (sumTo (fun i => f (i + 1)) n)
  | 0 => by show add zero (f 0) = add (f 0) zero; rw [zero_add, add_zero]
  | n + 1 => by
    show add (sumTo f (n + 1)) (f (n + 1)) = add (f 0) (add (sumTo (fun i => f (i + 1)) n) (f (n + 1)))
    rw [sumTo_shift f n, add_assoc]

theorem mul_plus (c x y : F) : mul c (add x y) = add (mul c x) (mul c y) := left_distrib c x y

section term

variable (t : Tok env) (tb lo nv RB Z o a : UInt64)
  (hnv : nv.toNat ≤ 40) (hlo : lo.toNat < 2 ^ 42) (htb : tb.toNat + 2 ^ nv.toNat ≤ t.s.length)
  (hZl : Z.toNat + wdOf env.w ≤ t.s.length) (hZ : ∀ i, i < wdOf env.w → t.s.getD (Z.toNat + i) zero = zero)
  (hRB : RB.toNat + o.toNat * wdOf env.w ≤ t.s.length) (hlen : t.s.length < 2 ^ 44)
  (hA : (ArxC.nAdv (Model env)).toNat < 2 ^ 25) (hro : (ArxC.nIn (Model env)).toNat + o.toNat < 2 ^ 25)
  (ha : a.toNat ≤ o.toNat) (hW : 32 ≤ wdOf env.w ∧ wdOf env.w ≤ 64)

include hnv hlo htb hZl hZ hRB hlen hA hro ha hW in
/-- **`opTermV` is `opTerm`** for an op whose words are runs (`opFast`), its operands earlier
registers (`opOk`), the side tables at `cw` below the token. -/
theorem opTermV_eq (cw : UInt64) (hcw : cw.toNat + 8 * wdOf env.w ≤ t.s.length)
    (hop : ArxC.opOk (Model env) o = true) (hf : ArxC.opFast (H := Model env) lo nv o a = true) :
    (ArxC.opTermV (H := Model env) t tb lo nv RB Z cw o a : F) = ArxC.opTerm (H := Model env) t tb lo nv RB cw o a := by
  have hw : (ArxC.wOf (Model env)).toNat = wdOf env.w := rfl
  have hw1 : (ArxC.wOf (Model env) - 1).toNat = wdOf env.w - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [hw]; simp; omega)), hw]; rfl
  have hRun := reg_run env t tb lo nv RB Z o hnv hlo htb hZl hZ hRB hlen hA hro hW
  have hAdv := adv_run env t tb lo nv Z o a hnv hlo htb hZl hZ hlen hA hro ha hW
  have hreg : ∀ r : UInt64, ArxC.regOk (Model env) o r = true → r.toNat < (ArxC.nIn (Model env)).toNat + o.toNat :=
    fun r h => by
      unfold ArxC.regOk at h
      have := UInt64.lt_iff_toNat_lt.1 (of_decide_eq_true h)
      rwa [u_add (by omega)] at this
  have hj : (a &&& 1).toNat < 2 := by rw [UInt64.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  -- the side tables' runs
  have hT : ∀ c : UInt64, c.toNat < 8 → (cw + (c + (a &&& 1)) * ArxC.wOf (Model env)).toNat =
      cw.toNat + (c.toNat + (a &&& 1).toNat) * wdOf env.w := fun c hc => by
    have hm : ((c + (a &&& 1)) * ArxC.wOf (Model env)).toNat = (c.toNat + (a &&& 1).toNat) * wdOf env.w := by
      rw [UInt64.toNat_mul, u_add (by omega), hw, Nat.mod_eq_of_lt (by
        have := Nat.mul_le_mul (show c.toNat + (a &&& 1).toNat ≤ 10 by omega) hW.2; omega)]
    rw [u_add (by rw [hm]; have := Nat.mul_le_mul (show c.toNat + (a &&& 1).toNat ≤ 10 by omega) hW.2; omega), hm]
  have hT0 : (cw + (a &&& 1) * ArxC.wOf (Model env)).toNat = cw.toNat + (a &&& 1).toNat * wdOf env.w := by
    have := hT 0 (by decide); rwa [show (0 : UInt64) + (a &&& 1) = a &&& 1 from UInt64.zero_add _,
      show (0 : UInt64).toNat = 0 from rfl, Nat.zero_add] at this
  have htw : ∀ sd : UInt64, sd.toNat < 4 → ∀ b, b < wdOf env.w →
      (ArxC.tw (H := Model env) t cw sd (a &&& 1) (UInt64.ofNat b) : F) =
        t.s.getD (cw.toNat + (2 * sd.toNat + (a &&& 1).toNat) * wdOf env.w + b) zero := fun sd hsd b hb => by
    unfold ArxC.tw
    have h2s : (2 * sd).toNat = 2 * sd.toNat := by
      rw [UInt64.toNat_mul, show (2 : UInt64).toNat = 2 from rfl]; exact Nat.mod_eq_of_lt (by omega)
    have hm : ((2 * sd + (a &&& 1)) * ArxC.wOf (Model env)).toNat = (2 * sd.toNat + (a &&& 1).toNat) * wdOf env.w := by
      rw [UInt64.toNat_mul, u_add (by rw [h2s]; omega), h2s, hw]
      rw [Nat.mod_eq_of_lt (by
        have := Nat.mul_le_mul (show 2 * sd.toNat + (a &&& 1).toNat ≤ 10 by omega) hW.2; omega)]
    have hb10 : (2 * sd.toNat + (a &&& 1).toNat) * wdOf env.w ≤ 10 * 64 :=
      Nat.mul_le_mul (by omega) hW.2
    rw [get_def, u_add (by rw [u_add (by rw [hm]; omega), hm, u_ofNat (by omega)]; omega),
      u_add (by rw [hm]; omega), hm, u_ofNat (by omega)]
  -- a side table against a run
  have hD : ∀ sd : UInt64, sd.toNat < 4 → ∀ (base x : UInt64) (fx : Nat → F),
      base.toNat = cw.toNat + (2 * sd.toNat + (a &&& 1).toNat) * wdOf env.w →
      (∀ i, i < wdOf env.w → t.s.getD (x.toNat + i) zero = fx i) →
      (ArxC.Ops.dot (H := Model env) t base x (ArxC.wOf (Model env)) : F) =
        sumTo (fun k => mul (ArxC.tw (H := Model env) t cw sd (a &&& 1) (UInt64.ofNat k)) (fx k)) (wdOf env.w) :=
    fun sd hsd base x fx hb hx => by
      rw [dot_def, hw]
      exact sumTo_congr _ fun i hi => by rw [htw sd hsd i hi, hx i hi, hb]
  have hC : ∀ (base x : UInt64), base.toNat = cw.toNat + (6 + (a &&& 1).toNat) * wdOf env.w →
      (∀ i, i < wdOf env.w → t.s.getD (x.toNat + i) zero = (ArxC.abit (H := Model env) t tb lo nv a (UInt64.ofNat i) : F)) →
      (ArxC.Ops.dot (H := Model env) t (base + 1) x (ArxC.wOf (Model env) - 1) : F) =
        sumTo (fun k => mul (ArxC.tw (H := Model env) t cw 3 (a &&& 1) (UInt64.ofNat k))
          (ArxC.carry (H := Model env) t tb lo nv a (UInt64.ofNat k))) (wdOf env.w) := fun base x hb hx => by
    rw [dot_def, hw1, show wdOf env.w = (wdOf env.w - 1) + 1 by omega, sumTo_shift]
    unfold ArxC.carry
    rw [show (UInt64.ofNat 0 == 0) = true from rfl, if_pos rfl, zero_def, mul_zero, zero_add]
    refine sumTo_congr _ fun i hi => ?_
    simp only [ofNat_ne0 i (by omega), Bool.false_eq_true, ite_false]
    rw [ofNat_pred i (by omega),
      htw 3 (by decide) (i + 1) (by omega), hx i (by omega), u_add (by rw [hb, show (1 : UInt64).toNat = 1 from rfl]; have := Nat.mul_le_mul (show 6 + (a &&& 1).toNat ≤ 10 by omega) hW.2; omega), hb]
    congr 2
    simp only [show (3 : UInt64).toNat = 3 from rfl, show (1 : UInt64).toNat = 1 from rfl]
    try rw [show (6 + (a &&& 1).toNat) * wdOf env.w = 6 * wdOf env.w + (a &&& 1).toNat * wdOf env.w from Nat.add_mul _ _ _]
    try rw [show (2 * 3 + (a &&& 1).toNat) * wdOf env.w = 6 * wdOf env.w + (a &&& 1).toNat * wdOf env.w from Nat.add_mul _ _ _]
    omega
  have hb2 : ∀ c : UInt64, c.toNat < 8 → ∀ sd : UInt64, 2 * sd.toNat = c.toNat →
      (cw + (c + (a &&& 1)) * ArxC.wOf (Model env)).toNat = cw.toNat + (2 * sd.toNat + (a &&& 1).toNat) * wdOf env.w :=
    fun c hc sd hsd => by rw [hT c hc, hsd]
  have hb0 : (cw + (a &&& 1) * ArxC.wOf (Model env)).toNat = cw.toNat + (2 * (0 : UInt64).toNat + (a &&& 1).toNat) * wdOf env.w := by
    rw [hT0, show (0 : UInt64).toNat = 0 from rfl, Nat.mul_zero, Nat.zero_add]
  unfold ArxC.opTermV ArxC.opTerm
  unfold ArxC.opFast at hf
  unfold ArxC.opOk at hop
  dsimp only
  obtain ⟨tg, htg⟩ : ∃ tg, ArxC.tagOf (Model env) o = tg := ⟨_, rfl⟩
  simp only [htg] at hf hop ⊢
  have hra : ∀ r : UInt64, ArxC.regOk (Model env) o r = true → ArxC.regFast (H := Model env) lo nv r = true →
      ∀ i, i < wdOf env.w → t.s.getD ((ArxC.regAt (H := Model env) tb lo nv RB Z r).toNat + i) zero =
        (ArxC.rbit (H := Model env) t tb lo nv RB r (UInt64.ofNat i) : F) :=
    fun r h1 h2 => (hRun r (hreg r h1) h2).2
  by_cases t078 : (tg == 0 || tg == 7 || tg == 8) = true
  · simp only [t078, ite_true, Bool.and_eq_true] at hf ⊢
    obtain ⟨⟨hfa, hfb⟩, hfv⟩ := hf
    have hopab : ArxC.regOk (Model env) o (ArxC.opA (Model env) o) = true ∧
        ArxC.regOk (Model env) o (ArxC.opB (Model env) o) = true := by
      simp only [Bool.or_eq_true, beq_iff_eq] at t078
      rcases t078 with (h | h) | h <;> subst h <;>
        simpa (config := { decide := true }) only [beq_self_eq_true, ite_true, Bool.and_eq_true, Bool.false_eq_true,
          ite_false, Bool.or_true, Bool.true_or, Bool.or_false, Bool.false_or] using hop
    simp only [add_def, sum_eq]
    simp only [sumTo_plus]
    congr 1; congr 1; congr 1
    · exact hD 0 (by decide) _ _ _ hb0 (hra _ hopab.1 hfa)
    · exact hD 1 (by decide) _ _ _ (hb2 2 (by decide) 1 rfl) (hra _ hopab.2 hfb)
    · exact hD 2 (by decide) _ _ _ (hb2 4 (by decide) 2 rfl) (hAdv hfv).2
    · exact hC _ _ (by rw [hT 6 (by decide)]; rfl) (hAdv hfv).2
  have e0 : (tg == 0) = false := by
    revert t078; cases h : tg == 0 <;> simp_all
  have e7 : (tg == 7) = false := by
    revert t078; cases h : tg == 7 <;> simp_all
  have e8 : (tg == 8) = false := by
    revert t078; cases h : tg == 8 <;> simp_all
  simp only [e0, e7, e8, Bool.or_false, Bool.false_eq_true, ite_false] at hf hop ⊢
  by_cases t1 : tg = 1
  · subst t1
    simp only [beq_self_eq_true, ite_true, Bool.and_eq_true] at hf hop ⊢
    obtain ⟨hfa, hfv⟩ := hf
    simp only [add_def, sum_eq]
    simp only [sumTo_plus]
    congr 1; congr 1
    · exact hD 0 (by decide) _ _ _ hb0 (hra _ hop.1 hfa)
    · exact hD 2 (by decide) _ _ _ (hb2 4 (by decide) 2 rfl) (hAdv hfv).2
    · exact hC _ _ (by rw [hT 6 (by decide)]; rfl) (hAdv hfv).2
  have e1 : (tg == 1) = false := by simp [t1]
  simp only [e1, Bool.false_eq_true, ite_false] at hf hop ⊢
  by_cases t3 : tg = 3
  · subst t3
    simp (config := { decide := true }) only [beq_self_eq_true, ite_true, Bool.and_eq_true, Bool.false_eq_true,
      ite_false] at hf hop ⊢
    obtain ⟨⟨⟨hfa, hfb⟩, hfv⟩, _⟩ := hf
    simp only [add_def, sum_eq]
    simp only [sumTo_plus]
    congr 1; congr 1
    · exact hD 0 (by decide) _ _ _ hb0 (hra _ hop.1.1 hfa)
    · exact hD 1 (by decide) _ _ _ (hb2 2 (by decide) 1 rfl) (hra _ hop.1.2 hfb)
    · exact hD 2 (by decide) _ _ _ (hb2 4 (by decide) 2 rfl) (hAdv hfv).2
  have e3 : (tg == 3) = false := by simp [t3]
  simp only [e3, Bool.false_eq_true, ite_false] at hf hop ⊢
  by_cases t6 : tg = 6
  · subst t6
    simp (config := { decide := true }) only [beq_self_eq_true, ite_true, Bool.and_eq_true, Bool.false_eq_true,
      ite_false, Bool.or_true, Bool.true_or, Bool.true_and] at hf hop ⊢
    obtain ⟨hfa, hfv⟩ := hf
    simp only [add_def, mul_def, sum_eq, mul_plus]
    simp only [sumTo_plus]
    congr 1
    · exact hD 2 (by decide) _ _ _ (hb2 4 (by decide) 2 rfl) (hAdv hfv).2
    · exact hD 2 (by decide) _ _ _ (hb2 4 (by decide) 2 rfl) (hra _ hop hfa)
  have e6 : (tg == 6) = false := by simp [t6]
  simp only [e6, Bool.false_eq_true, ite_false]

include hnv hlo htb hZl hZ hRB hlen hA hro hW in
/-- **An output's term in `runSum`**: when its slot word and register are runs (`wordFast`,
`regFast`), the two inner products against side table 2 are the bit-by-bit sum. -/
theorem outV_eq (cw : UInt64) (hcw : cw.toNat + 8 * wdOf env.w ≤ t.s.length) (j k r : UInt64) (hj : j.toNat < 2)
    (hk : k.toNat < 2 ^ 26) (hr : r.toNat < (ArxC.nIn (Model env)).toNat + o.toNat) :
    ((if (ArxC.wordFast (H := Model env) lo nv k && ArxC.regFast (H := Model env) lo nv r) = true then
        ArxC.Ops.add (ArxC.Ops.dot (H := Model env) t (cw + (4 + j) * ArxC.wOf (Model env))
            (ArxC.wordAt (H := Model env) tb lo nv Z k) (ArxC.wOf (Model env)))
          (ArxC.Ops.dot (H := Model env) t (cw + (4 + j) * ArxC.wOf (Model env))
            (ArxC.regAt (H := Model env) tb lo nv RB Z r) (ArxC.wOf (Model env)))
      else ArxC.sum (H := Model env) (ArxC.wOf (Model env)) fun b =>
        ArxC.Ops.mul (ArxC.tw (H := Model env) t cw 2 j b)
          (ArxC.Ops.add (ArxC.xAt (H := Model env) t tb lo nv (ArxC.slotPos (Model env) k b))
            (ArxC.rbit (H := Model env) t tb lo nv RB r b))) : Model env) =
      ArxC.sum (H := Model env) (ArxC.wOf (Model env)) fun b =>
        ArxC.Ops.mul (ArxC.tw (H := Model env) t cw 2 j b)
          (ArxC.Ops.add (ArxC.xAt (H := Model env) t tb lo nv (ArxC.slotPos (Model env) k b))
            (ArxC.rbit (H := Model env) t tb lo nv RB r b)) := by
  split
  · rename_i hf
    simp only [Bool.and_eq_true] at hf
    have hw : (ArxC.wOf (Model env)).toNat = wdOf env.w := rfl
    have htb' : tb.toNat < 2 ^ 50 := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) htb) (by omega)
    have hRun := (reg_run env t tb lo nv RB Z o hnv hlo htb hZl hZ hRB hlen hA hro hW r hr hf.2).2
    have h4 : (4 : UInt64).toNat = 4 := rfl
    have hq : ((4 + j) * ArxC.wOf (Model env)).toNat = (4 + j.toNat) * wdOf env.w := by
      rw [UInt64.toNat_mul, u_add (by rw [h4]; omega), h4, hw]
      exact Nat.mod_eq_of_lt (by have := Nat.mul_le_mul (show 4 + j.toNat ≤ 5 by omega) hW.2; omega)
    have hq5 : (4 + j.toNat) * wdOf env.w ≤ 5 * 64 := Nat.mul_le_mul (by omega) hW.2
    rw [add_def, dot_def, dot_def, sum_eq, hw, ← sumTo_plus]
    refine sumTo_congr _ fun i hi => ?_
    have h1 : t.s.getD ((cw + (4 + j) * ArxC.wOf (Model env)).toNat + i) zero =
        (ArxC.tw (H := Model env) t cw 2 j (UInt64.ofNat i) : F) := by
      have hc : (cw + (4 + j) * ArxC.wOf (Model env)).toNat = cw.toNat + (4 + j.toNat) * wdOf env.w := by
        rw [u_add (by rw [hq]; omega), hq]
      unfold ArxC.tw
      rw [get_def, show (2 : UInt64) * 2 = 4 from rfl, hc, u_add (by rw [hc, u_ofNat (by omega)]; omega), hc,
        u_ofNat (by omega)]
    have h2 := wordAt_get env t tb lo nv Z k (UInt64.ofNat i) hnv hlo htb' (committed_lt env k hk (by omega)) hW.2
      (by rw [u_ofNat (by omega)]; exact hi) hZ hf.1
    rw [u_ofNat (by omega)] at h2
    rw [h1, h2, hRun i hi]
    exact (mul_plus _ _ _).symm
  · rfl

end term

#assert_std_axioms committed_lt wordAt_get regAt_get wordAt_lt regAt_lt vadd_runs reg_run adv_run opRegs_eq seg_get
  min3_le linSegs_eq sumTo_plus sumTo_shift opTermV_eq outV_eq

end Dsig.Verifier.ArxCVec
