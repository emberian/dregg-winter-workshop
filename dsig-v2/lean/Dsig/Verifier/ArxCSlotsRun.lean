import Dsig.Verifier.ArxCSlots

/-! # The compiled slot weights are `ArxCSlots`' weights

`Dsig.Verifier.ArxC.runSum`, after `regsFrom`, is what the positions check of
`ArxC.receive` multiplies each sub-slot's value by. At the model instance
(`Dsig.Verifier.ArxCSound.Model`) over `E`, for a statement the compiled `ArxC.wordsOk` accepts:

* `opBit_eq`: the bit `regsFrom` pushes for an op is `ArxCSlots.opBitG` of the decoded op
  (`ArxCModel.opAt`), the constants left out.
* `regsFrom_eq`: `regsFrom` pushes the registers of the forward run `ArxCSlots.regT` over the
  slot `xSlot ρ lo` (bit `P` is `eq(ρ, P - lo)` for `lo ≤ P < lo + 2^|ρ|`, zero elsewhere) at
  the receiver's slot positions `posN`.
* `runSum_run`: `runSum` is `ArxCSlots.runF` of the decoded program (`decode w`) over that slot,
  with the side tables at `cw` holding `side(γ, i) · base(j, b)`.
* `runSum_eq`: hence `runSum = Σ_{pos < 2^|ρ|} eq(ρ, pos) Wt(lo + pos)`, the weights of
  `ArxCSlots.Wt` of the decoded program.
-/

namespace Dsig.Verifier.ArxCSlotsRun

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Verifier.ArxCSound Dsig.Verifier.ArxCModel Dsig.Verifier.ArxCSlots
open Dsig.Compiler
open Dsig.Compiler.ArxSkipSound (E)

set_option autoImplicit false

/-! ## The model reads the words as `Wd` does -/

section words

variable (env : Env E)

theorem tagOf_m (o : UInt64) : ArxC.tagOf (Model env) o = ArxC.tagOf (Wd env.w) o := rfl
theorem opA_m (o : UInt64) : ArxC.opA (Model env) o = ArxC.opA (Wd env.w) o := rfl
theorem opB_m (o : UInt64) : ArxC.opB (Model env) o = ArxC.opB (Wd env.w) o := rfl
theorem opC_m (o : UInt64) : ArxC.opC (Model env) o = ArxC.opC (Wd env.w) o := rfl
theorem nIn_m : ArxC.nIn (Model env) = ArxC.nIn (Wd env.w) := rfl
theorem nOps_m : ArxC.nOps (Model env) = ArxC.nOps (Wd env.w) := rfl
theorem nOut_m : ArxC.nOut (Model env) = ArxC.nOut (Wd env.w) := rfl
theorem nAdv_m : ArxC.nAdv (Model env) = ArxC.nAdv (Wd env.w) := rfl
theorem wOf_m : ArxC.wOf (Model env) = ArxC.wOf (Wd env.w) := rfl
theorem termReg_m (u : UInt64) : ArxC.termReg (Model env) u = ArxC.termReg (Wd env.w) u := rfl
theorem termCode_m (u : UInt64) : ArxC.termCode (Model env) u = ArxC.termCode (Wd env.w) u := rfl
theorem outReg_m (q : UInt64) : ArxC.outReg (Model env) q = ArxC.outReg (Wd env.w) q := rfl
theorem advised_m (o : UInt64) : ArxC.advised (Model env) o = ArxC.advised (Wd env.w) o := rfl
theorem slotPos_m (k b : UInt64) : ArxC.slotPos (Model env) k b = ArxC.slotPos (Wd env.w) k b := rfl

end words

/-! ## What `wordsOk` gives the run -/

section facts

variable (w : UInt64 → UInt64)

/-- The counts and per-op facts of an accepted statement. -/
theorem wfacts (hok : ArxC.wordsOk (Wd w) = true) :
    (ArxC.nIn (Wd w)).toNat < 2 ^ 24 ∧ (ArxC.nOps (Wd w)).toNat < 2 ^ 24 ∧ (ArxC.nOut (Wd w)).toNat < 2 ^ 24 ∧
      (ArxC.nTerms (Wd w)).toNat < 2 ^ 24 ∧ (ArxC.wOf (Wd w) = 32 ∨ ArxC.wOf (Wd w) = 64) ∧
      ArxC.nAdv (Wd w) = ArxC.sumW (ArxC.nOps (Wd w)) (ArxC.advised (Wd w)) ∧
      (∀ o, o < (ArxC.nOps (Wd w)).toNat → ArxC.opOk (Wd w) (UInt64.ofNat o) = true) ∧
      (∀ q, q < (ArxC.nOut (Wd w)).toNat → ArxC.outReg (Wd w) (UInt64.ofNat q) < ArxC.nIn (Wd w) + ArxC.nOps (Wd w)) := by
  simp only [ArxC.wordsOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc, Bool.or_eq_true] at hok
  obtain ⟨hw, hn, hN, hQ, hT, _, _, _, hA, _, _, _, hops, houts, _, _, _⟩ := hok
  refine ⟨by simpa using UInt64.lt_iff_toNat_lt.1 hn, by simpa using UInt64.lt_iff_toNat_lt.1 hN,
    by simpa using UInt64.lt_iff_toNat_lt.1 hQ, by simpa using UInt64.lt_iff_toNat_lt.1 hT, hw, hA,
    allW_true _ _ hops, fun q hq => of_decide_eq_true (allW_true _ _ houts q hq)⟩

theorem wdOf_pos (hok : ArxC.wordsOk (Wd w) = true) : 32 ≤ wdOf w ∧ wdOf w ≤ 64 := by
  rcases (wfacts w hok).2.2.2.2.1 with h | h <;> simp [wdOf, h]

theorem opAt_advised (o : Nat) :
    (ArxC.advised (Wd w) (UInt64.ofNat o)).toNat = if (opAt w o).advised then 1 else 0 := by
  unfold ArxC.advised opAt
  simp only []
  generalize ArxC.tagOf (Wd w) (UInt64.ofNat o) = tg
  by_cases t2 : tg = 2
  · subst t2; rfl
  by_cases t9 : tg = 9
  · subst t9; rfl
  by_cases t10 : tg = 10
  · subst t10; rfl
  have h : (tg == 2 || tg == 9 || tg == 10) = false := by simp [t2, t9, t10]
  rw [h]
  by_cases t0 : tg = 0
  · subst t0; rfl
  by_cases t1 : tg = 1
  · subst t1; rfl
  by_cases t3 : tg = 3
  · subst t3; rfl
  by_cases t4 : tg = 4
  · subst t4; rfl
  by_cases t5 : tg = 5
  · subst t5; rfl
  by_cases t7 : tg = 7
  · subst t7; rfl
  by_cases t8 : tg = 8
  · subst t8; rfl
  simp [t0, t1, t2, t3, t4, t5, t7, t8, t9, t10, Arx.Op.advised]

theorem decode_getD (o : Nat) (ho : o < (ArxC.nOps (Wd w)).toNat) : (decode w).ops.getD o (.copy 0) = opAt w o := by
  simp [decode, List.getD_eq_getElem?_getD, ho]

theorem decode_length : (decode w).ops.length = (ArxC.nOps (Wd w)).toNat := by simp [decode]

/-- The compiled running advice index is `advAt` of the decoded ops. -/
theorem advSum (m : Nat) (hm : m ≤ (ArxC.nOps (Wd w)).toNat) (hN : (ArxC.nOps (Wd w)).toNat < 2 ^ 24) :
    ((List.range m).foldl (fun acc k => acc + ArxC.advised (Wd w) (UInt64.ofNat k)) 0).toNat = advAt (decode w).ops m := by
  induction m with
  | zero => simp [advAt]
  | succ m ih =>
    have hle : advAt (decode w).ops m ≤ m := by
      have := advAt_le (decode w).ops (show m ≤ (decode w).ops.length by rw [decode_length]; omega)
      unfold advAt at this ⊢
      exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_take]; exact Nat.min_le_left _ _)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      advAt_succ (decode w).ops (by rw [decode_length]; omega), decode_getD w m (by omega), ← opAt_advised]
    have hadv : (ArxC.advised (Wd w) (UInt64.ofNat m)).toNat ≤ 1 := by rw [opAt_advised]; split <;> simp
    rw [UInt64.toNat_add, ih (by omega), Nat.mod_eq_of_lt (by omega)]

theorem nAdv_eq (hok : ArxC.wordsOk (Wd w) = true) : (ArxC.nAdv (Wd w)).toNat = (decode w).adviceWords := by
  obtain ⟨_, hN, _, _, _, hA, _⟩ := wfacts w hok
  rw [hA, ArxC.sumW, loop_eq, advSum w _ (Nat.le_refl _) hN, ← decode_length, advAt_length]

end facts

/-! ## The run's slot -/

/-- **The slot a run reads**: bit `P` is `eq(ρ, P - lo)` for `lo ≤ P < lo + 2^|ρ|`, zero
elsewhere. -/
def xSlot (ρ : List E) (lo P : Nat) : E := if lo ≤ P ∧ P < lo + 2 ^ ρ.length then eqTab ρ (P - lo) else zero

/-- The slot position of bit `b` of slot word `k`, as the receiver computes it
(`ArxC.slotPos`: the committed word, times the width, plus the bit). -/
def posN (w : UInt64 → UInt64) (k b : Nat) : Nat := (ArxC.slotPos (Wd w) (UInt64.ofNat k) (UInt64.ofNat b)).toNat

theorem one_shl (nv : UInt64) (h : nv.toNat < 64) : ((1 : UInt64) <<< nv).toNat = 2 ^ nv.toNat := by
  rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt h, Nat.shiftLeft_eq, show (1 : UInt64).toNat = 1 from rfl, Nat.one_mul]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) h)

section run

variable (env : Env E)

theorem xAt_eq (t : Tok env) (rb lo nv pos : UInt64) (hnv : nv.toNat < 64) :
    (ArxC.xAt (H := Model env) t rb lo nv pos : E) = xSlot (vec t.s rb.toNat nv.toNat) lo.toNat pos.toNat := by
  unfold ArxC.xAt xSlot
  have hlen : (vec t.s rb.toNat nv.toNat).length = nv.toNat := by simp [vec]
  rw [hlen]
  by_cases h1 : lo ≤ pos
  · have h1' := UInt64.le_iff_toNat_le.1 h1
    have hs : (pos - lo).toNat = pos.toNat - lo.toNat := UInt64.toNat_sub_of_le _ _ h1
    by_cases h2 : pos - lo < 1 <<< nv
    · have h2' := UInt64.lt_iff_toNat_lt.1 h2
      rw [hs, one_shl nv hnv] at h2'
      simp only [h1, h2, ite_true]
      rw [if_pos ⟨h1', by omega⟩, ← hs]
      rfl
    · have h2' := mt UInt64.lt_iff_toNat_lt.2 h2
      rw [hs, one_shl nv hnv] at h2'
      simp only [h1, h2, ite_true, ite_false]
      rw [if_neg (by omega)]; rfl
  · have h1' := mt UInt64.le_iff_toNat_le.2 h1
    simp only [h1, ite_false]
    rw [if_neg (by omega)]; rfl

end run

/-! ## One op's bits -/

theorem ofNat_add (a b : Nat) (h : a + b < 2 ^ 64) : UInt64.ofNat a + UInt64.ofNat b = UInt64.ofNat (a + b) := by
  apply UInt64.toNat_inj.1
  rw [u_add (by rw [u_ofNat (by omega), u_ofNat (by omega)]; omega), u_ofNat (by omega), u_ofNat (by omega), u_ofNat h]

theorem ofNat_sub1 (b : Nat) (h0 : 0 < b) (h : b < 2 ^ 64) : UInt64.ofNat b - 1 = UInt64.ofNat (b - 1) := by
  apply UInt64.toNat_inj.1
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [u_ofNat h]; simp; omega)), u_ofNat h,
    u_ofNat (by omega)]
  rfl

theorem ofNat_beq0 (b : Nat) (h : b < 2 ^ 64) : (UInt64.ofNat b == 0) = decide (b = 0) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← UInt64.toNat_inj, u_ofNat h]; rfl

theorem testBit_eq (x : UInt64) (b : Nat) (hb : b < 64) : ((x >>> UInt64.ofNat b) &&& 1 == 1) = x.toNat.testBit b := by
  rw [Bool.eq_iff_iff, beq_iff_eq, ← UInt64.toNat_inj]
  simp [UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.testBit, Nat.mod_eq_of_lt hb, Nat.and_one_is_mod]

theorem linFold_range {W : Nat} (R : Nat → Nat → E) (b : Nat) (f : Nat → Nat × Arx.Sh) : ∀ c,
    linFold add zero W R b ((List.range c).map f) zero = sumTo (fun u => shBit zero W (R (f u).1) (f u).2 b) c
  | 0 => rfl
  | c + 1 => by
    have ih := linFold_range (W := W) R b f c
    unfold linFold at ih ⊢
    rw [List.range_succ, List.map_append, List.foldl_append, ih]
    rfl

section bits

variable (env : Env E) (t : Tok env) (rb lo nv RB : UInt64)

/-- Bit `b` of register `r` in the compiled run. -/
noncomputable abbrev rbitN (r b : Nat) : E := ArxC.rbit (H := Model env) t rb lo nv RB (UInt64.ofNat r) (UInt64.ofNat b)

/-- Bit `b` of advice word `a` in the compiled run. -/
noncomputable abbrev abitN (a b : Nat) : E := ArxC.abit (H := Model env) t rb lo nv (UInt64.ofNat a) (UInt64.ofNat b)

theorem carry_eq (a b : Nat) (hb : b < 2 ^ 64) :
    (ArxC.carry (H := Model env) t rb lo nv (UInt64.ofNat a) (UInt64.ofNat b) : E) = carryG zero (abitN env t rb lo nv a) b := by
  unfold ArxC.carry carryG
  rw [ofNat_beq0 b hb]
  by_cases h : b = 0
  · simp [h]
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]
    rw [ofNat_sub1 b (by omega) hb]

theorem sbit_eq (r code : UInt64) {b : Nat} (hb : b < wdOf env.w) (hW : wdOf env.w ≤ 64) :
    (ArxC.sbit (H := Model env) t rb lo nv RB r code (UInt64.ofNat b) : E) =
      shBit zero (wdOf env.w) (fun b => rbitN env t rb lo nv RB r.toNat b) (shOf code) b := by
  have hk : (code &&& 255).toNat < 256 := by
    rw [UInt64.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hw : (ArxC.wOf (Model env)).toNat = wdOf env.w := rfl
  unfold ArxC.sbit shOf
  simp only [rbitN, UInt64.ofNat_toNat]
  generalize code >>> 8 = tg
  generalize hkk : code &&& 255 = k at hk
  by_cases h0 : tg = 0
  · subst h0; rfl
  by_cases h1 : tg = 1
  · subst h1
    simp only [beq_self_eq_true, ite_true, show ((1 : UInt64) == 0) = false from rfl, Bool.false_eq_true, ite_false, shBit]
    congr 1
    apply UInt64.toNat_inj.1
    rw [UInt64.toNat_mod, u_add (by rw [u_ofNat (by omega)]; omega), u_ofNat (by omega), hw,
      u_ofNat (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega))]
  by_cases h2 : tg = 2
  · subst h2
    simp only [beq_self_eq_true, ite_true, show ((2 : UInt64) == 0) = false from rfl,
      show ((2 : UInt64) == 1) = false from rfl, Bool.false_eq_true, ite_false, shBit]
    have hs : UInt64.ofNat b + k = UInt64.ofNat (b + k.toNat) := by
      rw [← ofNat_add _ _ (by omega), UInt64.ofNat_toNat]
    rw [hs]
    have hlt : (UInt64.ofNat (b + k.toNat) < ArxC.wOf (Model env)) = (b + k.toNat < wdOf env.w) := by
      rw [eq_iff_iff, UInt64.lt_iff_toNat_lt, u_ofNat (by omega), hw]
    simp only [hlt]
    rfl
  · have e0 : (tg == 0) = false := by simp [h0]
    have e1 : (tg == 1) = false := by simp [h1]
    have e2 : (tg == 2) = false := by simp [h2]
    simp only [e0, e1, e2, Bool.false_eq_true, ite_false, shBit]
    have hle : (k ≤ UInt64.ofNat b) = (k.toNat ≤ b) := by
      rw [eq_iff_iff, UInt64.le_iff_toNat_le, u_ofNat (by omega)]
    simp only [hle]
    split
    · congr 1
      apply UInt64.toNat_inj.1
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [u_ofNat (by omega)]; omega)),
        u_ofNat (by omega), u_ofNat (by omega)]
    · rfl

/-- **The bit `regsFrom` pushes for op `o` is `opBitG` of the decoded op**, constants left out,
over the compiled run's register and advice bits. -/
theorem opBit_eq (hok : ArxC.wordsOk (Wd env.w) = true) {o : Nat} (ho : o < (ArxC.nOps (Wd env.w)).toNat)
    (a : Nat) {b : Nat} (hb : b < wdOf env.w) :
    (ArxC.opBit (H := Model env) t rb lo nv RB (UInt64.ofNat o) (UInt64.ofNat a) (UInt64.ofNat b) : E) =
      opBitG add zero κ0 (rbitN env t rb lo nv RB) (abitN env t rb lo nv a) (opAt env.w o) b := by
  obtain ⟨_, _, _, hT, _, _, hops, _⟩ := wfacts env.w hok
  have hW := wdOf_pos env.w hok
  have hop := hops o ho
  have hw : (ArxC.wOf (Model env)).toNat = wdOf env.w := rfl
  unfold ArxC.opBit opAt
  unfold ArxC.opOk at hop
  simp only [tagOf_m, opA_m, opB_m, opC_m, wOf_m, termReg_m, termCode_m] at hop ⊢
  obtain ⟨tg, htg⟩ : ∃ tg, ArxC.tagOf (Wd env.w) (UInt64.ofNat o) = tg := ⟨_, rfl⟩
  simp only [htg] at hop ⊢
  have hc := carry_eq env t rb lo nv a b (by omega)
  by_cases t0 : tg = 0
  · subst t0
    simp only [beq_self_eq_true, Bool.true_or, ite_true, opBitG, rbitN, UInt64.ofNat_toNat, hc]
    rfl
  by_cases t7 : tg = 7
  · subst t7
    simp only [beq_self_eq_true, Bool.or_true, ite_true, opBitG, rbitN, UInt64.ofNat_toNat, hc, κ0,
      show ((7 : UInt64) == 0) = false from rfl, show ((7 : UInt64) == 1) = false from rfl,
      show ((7 : UInt64) == 2) = false from rfl, show ((7 : UInt64) == 3) = false from rfl,
      show ((7 : UInt64) == 4) = false from rfl, show ((7 : UInt64) == 5) = false from rfl,
      Bool.false_eq_true, ite_false, ite_self, add_zero]
    rfl
  have e0 : (tg == 0) = false := by simp [t0]
  have e7 : (tg == 7) = false := by simp [t7]
  simp only [e0, e7, Bool.or_false, Bool.false_eq_true, ite_false]
  by_cases t1 : tg = 1
  · subst t1
    simp only [beq_self_eq_true, ite_true, opBitG, rbitN, UInt64.ofNat_toNat, hc, κ0, add_zero]
    rfl
  have e1 : (tg == 1) = false := by simp [t1]
  simp only [e1, Bool.false_eq_true, ite_false]
  by_cases t2 : tg = 2
  · subst t2
    simp only [beq_self_eq_true, ite_true, opBitG, κ0, show ((2 : UInt64) == 0) = false from rfl,
      show ((2 : UInt64) == 1) = false from rfl, Bool.false_eq_true, ite_false] at hop ⊢
    have hbT : ArxC.opB (Wd env.w) (UInt64.ofNat o) ≤ ArxC.nTerms (Wd env.w) := by
      revert hop; cases ArxC.allW _ _ <;> simp_all
    have hcT : ArxC.opC (Wd env.w) (UInt64.ofNat o) ≤ ArxC.nTerms (Wd env.w) - ArxC.opB (Wd env.w) (UInt64.ofNat o) := by
      revert hop; cases ArxC.allW _ _ <;> simp_all
    have hbT' := UInt64.le_iff_toNat_le.1 hbT
    have hcT' := UInt64.le_iff_toNat_le.1 hcT
    rw [UInt64.toNat_sub_of_le _ _ hbT] at hcT'
    rw [linFold_range, sum_eq]
    refine sumTo_congr _ fun u hu => ?_
    have hu' : UInt64.ofNat u = UInt64.ofNat u := rfl
    rw [show ArxC.opB (Wd env.w) (UInt64.ofNat o) + UInt64.ofNat u =
        UInt64.ofNat ((ArxC.opB (Wd env.w) (UInt64.ofNat o)).toNat + u) by
      rw [← ofNat_add _ _ (by omega), UInt64.ofNat_toNat]]
    exact sbit_eq env t rb lo nv RB _ _ hb hW.2
  have e2 : (tg == 2) = false := by simp [t2]
  simp only [e2, Bool.false_eq_true, ite_false]
  by_cases t3 : tg = 3
  · subst t3
    simp only [beq_self_eq_true, ite_true, opBitG, rbitN, UInt64.ofNat_toNat]
    rfl
  have e3 : (tg == 3) = false := by simp [t3]
  simp only [e3, Bool.false_eq_true, ite_false]
  by_cases t8 : tg = 8
  · subst t8
    simp only [beq_self_eq_true, ite_true, opBitG, κ0, add_zero, ofNat_beq0 b (by omega),
      show ((8 : UInt64) == 4) = false from rfl, show ((8 : UInt64) == 5) = false from rfl,
      Bool.false_eq_true, ite_false]
    by_cases h0 : b = 0
    · simp only [h0, decide_true, ite_true]
      rw [show ArxC.wOf (Wd env.w) - 1 = UInt64.ofNat (wdOf env.w - 1) from
        (ofNat_sub1 _ (by omega) (by omega)).symm.trans (by rw [show UInt64.ofNat (wdOf env.w) = ArxC.wOf (Wd env.w) from
          UInt64.ofNat_toNat]) |>.symm]
    · simp only [h0, decide_false, Bool.false_eq_true, ite_false]
      rfl
  have e8 : (tg == 8) = false := by simp [t8]
  simp only [e8, Bool.false_eq_true, ite_false]
  by_cases t9 : tg = 9
  · subst t9
    simp only [beq_self_eq_true, ite_true, opBitG, rbitN, UInt64.ofNat_toNat,
      show ((9 : UInt64) == 4) = false from rfl, show ((9 : UInt64) == 5) = false from rfl,
      Bool.false_eq_true, ite_false, testBit_eq _ b (by omega), BitVec.getLsbD_ofNat, hb, decide_true,
      Bool.true_and]
    rfl
  have e9 : (tg == 9) = false := by simp [t9]
  simp only [e9, Bool.false_eq_true, ite_false]
  by_cases t10 : tg = 10
  · subst t10
    simp only [beq_self_eq_true, ite_true, opBitG, rbitN, UInt64.ofNat_toNat, Bool.and_eq_true, decide_eq_true_eq,
      show ((10 : UInt64) == 4) = false from rfl, show ((10 : UInt64) == 5) = false from rfl,
      show ((10 : UInt64) == 7) = false from rfl, show ((10 : UInt64) == 8) = false from rfl,
      show ((10 : UInt64) == 9) = false from rfl, show ((10 : UInt64) == 0) = false from rfl,
      show ((10 : UInt64) == 1) = false from rfl, show ((10 : UInt64) == 2) = false from rfl,
      show ((10 : UInt64) == 3) = false from rfl, Bool.or_self, Bool.false_eq_true, ite_false] at hop ⊢
    have hk : (ArxC.opB (Wd env.w) (UInt64.ofNat o)).toNat < wdOf env.w := UInt64.lt_iff_toNat_lt.1 hop.2
    congr 1
    have hsum : (UInt64.ofNat b + ArxC.opB (Wd env.w) (UInt64.ofNat o)).toNat =
        b + (ArxC.opB (Wd env.w) (UInt64.ofNat o)).toNat := by
      rw [u_add (by rw [u_ofNat (by omega)]; omega), u_ofNat (by omega)]
    by_cases h2 : b + (ArxC.opB (Wd env.w) (UInt64.ofNat o)).toNat < wdOf env.w
    · rw [if_pos h2]
      have h1 : UInt64.ofNat b + ArxC.opB (Wd env.w) (UInt64.ofNat o) < ArxC.wOf (Wd env.w) := by
        apply UInt64.lt_iff_toNat_lt.2
        change (UInt64.ofNat b + ArxC.opB (Wd env.w) (UInt64.ofNat o)).toNat < wdOf env.w
        omega
      simp only [h1, ↓reduceIte]
      · apply UInt64.toNat_inj.1
        rw [u_ofNat (by omega)]
        exact hsum
    · rw [if_neg h2]
      have h1 : ¬ UInt64.ofNat b + ArxC.opB (Wd env.w) (UInt64.ofNat o) < ArxC.wOf (Wd env.w) := by
        intro h1
        have := UInt64.lt_iff_toNat_lt.1 h1
        change (UInt64.ofNat b + ArxC.opB (Wd env.w) (UInt64.ofNat o)).toNat < wdOf env.w at this
        omega
      simp only [h1, ↓reduceIte]
      · apply UInt64.toNat_inj.1
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; unfold wdOf at hW; omega)), u_ofNat (by omega)]
        rfl
  have e10 : (tg == 10) = false := by simp [t10]
  simp only [e10, Bool.false_eq_true, ite_false]
  by_cases t4 : tg = 4
  · subst t4; simp only [beq_self_eq_true, ite_true, opBitG]
  by_cases t5 : tg = 5
  · subst t5
    simp only [beq_self_eq_true, ite_true, opBitG, show ((5 : UInt64) == 4) = false from rfl, Bool.false_eq_true,
      ite_false]
  have e4 : (tg == 4) = false := by simp [t4]
  have e5 : (tg == 5) = false := by simp [t5]
  simp only [e4, e5, Bool.false_eq_true, ite_false, opBitG]

end bits

/-! ## `regsFrom` pushes the run's registers -/

section regs

variable (env : Env E)

/-- The decoded program's register table over the slot `X` at the receiver's positions, laid
out as `regsFrom` pushes it: entry `i` is bit `i % w` of register `n + i / w`. -/
def tab (X : Nat → E) (i : Nat) : E :=
  regT add zero κ0 (decode env.w).inputs (decode env.w).ops X (posN env.w) (decode env.w).ops.length
    ((decode env.w).inputs + i / wdOf env.w) (i % wdOf env.w)

theorem vec_prefix (s l : List E) (b n : Nat) (h : b + n ≤ s.length) : vec (s ++ l) b n = vec s b n := by
  unfold vec
  exact List.map_congr_left fun k hk => by
    rw [getD_left _ _ _ (by simp at hk; omega)]

theorem getD_tab (s : List E) (X : Nat → E) (m i : Nat) (hi : i < m) :
    (s ++ (List.range m).map (tab env X)).getD (s.length + i) zero = tab env X i := by
  rw [getD_mid, getD_range_map _ _ _ hi]

/-- A register bit of the run, read from a state whose list is `t0`'s and then entries past it:
an input's from the slot, an op's from the entries past `t0`. -/
theorem rbit_eq (hok : ArxC.wordsOk (Wd env.w) = true) (t0 : Tok env) (rb lo nv RB : UInt64)
    (hRB : RB.toNat = t0.s.length) (hlen : t0.s.length < 2 ^ 40) (hrb : rb.toNat + nv.toNat ≤ t0.s.length)
    (hnv : nv.toNat < 64) (r : Nat) (hr : r < (decode env.w).inputs + (ArxC.nOps (Wd env.w)).toNat)
    (b : Nat) (hb : b < wdOf env.w) (L : List E) :
    (ArxC.rbit (H := Model env) { t0 with s := t0.s ++ L } rb lo nv RB (UInt64.ofNat r) (UInt64.ofNat b) : E) =
      if r < (decode env.w).inputs then xSlot (vec t0.s rb.toNat nv.toNat) lo.toNat (posN env.w r b)
      else (t0.s ++ L).getD (t0.s.length + ((r - (decode env.w).inputs) * (wdOf env.w) + b)) zero := by
  obtain ⟨hn, hN, _, _, _, _, _, _⟩ := wfacts env.w hok
  obtain ⟨_, _, hin, _, _⟩ := wordsOk_sound env.w hok
  have hW := wdOf_pos env.w hok
  have hpin : (decode env.w).inputs = (ArxC.nIn (Wd env.w)).toNat := hin
  unfold ArxC.rbit
  by_cases hrn : r < (decode env.w).inputs
  · have hc : UInt64.ofNat r < ArxC.nIn (Model env) := by
      apply UInt64.lt_iff_toNat_lt.2; rw [u_ofNat (by omega)]; change r < (ArxC.nIn (Wd env.w)).toNat; omega
    rw [if_pos hc, if_pos hrn, xAt_eq env _ rb lo nv _ hnv, vec_prefix _ _ _ _ hrb]
    rfl
  · have hc : ¬ UInt64.ofNat r < ArxC.nIn (Model env) := by
      intro h; have := UInt64.lt_iff_toNat_lt.1 h; rw [u_ofNat (by omega)] at this
      change r < (ArxC.nIn (Wd env.w)).toNat at this; omega
    rw [if_neg hc, if_neg hrn, get_def]
    congr 1
    have hsub : (UInt64.ofNat r - ArxC.nIn (Model env)).toNat = r - (decode env.w).inputs := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by
        rw [u_ofNat (by omega)]; change (ArxC.nIn (Wd env.w)).toNat ≤ r; omega)), u_ofNat (by omega)]
      rw [hpin]; rfl
    have hwN : (ArxC.wOf (Model env)).toNat = (wdOf env.w) := rfl
    have hbd : (r - (decode env.w).inputs) * (wdOf env.w) ≤ 2 ^ 25 * 64 := Nat.mul_le_mul (by omega) hW.2
    have hmul : ((UInt64.ofNat r - ArxC.nIn (Model env)) * ArxC.wOf (Model env)).toNat =
        (r - (decode env.w).inputs) * (wdOf env.w) := by
      rw [UInt64.toNat_mul, hsub, hwN, Nat.mod_eq_of_lt (by omega)]
    have h1 : (RB + (UInt64.ofNat r - ArxC.nIn (Model env)) * ArxC.wOf (Model env)).toNat =
        t0.s.length + (r - (decode env.w).inputs) * (wdOf env.w) := by
      rw [u_add (by rw [hmul, hRB]; omega), hmul, hRB]
    rw [u_add (by rw [h1, u_ofNat (by omega)]; omega), h1, u_ofNat (by omega)]
    omega

/-- **`regsFrom` pushes the register table** of the decoded program's forward run over the slot
`xSlot ρ lo`, `ρ` the `nv` entries from `rb`, constants left out. -/
theorem regsFrom_eq (hok : ArxC.wordsOk (Wd env.w) = true) (t0 : Tok env) (rb lo nv RB : UInt64)
    (hRB : RB.toNat = t0.s.length) (hlen : t0.s.length < 2 ^ 40) (hrb : rb.toNat + nv.toNat ≤ t0.s.length)
    (hnv : nv.toNat < 64) :
    ArxC.regsFrom (H := Model env) t0 rb lo nv RB 0 0 =
      ({ t0 with
        s := t0.s ++ List.map (tab env (xSlot (vec t0.s rb.toNat nv.toNat) lo.toNat)) (List.range ((ArxC.nOps (Wd env.w)).toNat * wdOf env.w)) } : St E) := by
  obtain ⟨hn, hN, _, _, _, _, _, _⟩ := wfacts env.w hok
  obtain ⟨_, hwf, hin, _, _⟩ := wordsOk_sound env.w hok
  have hW := wdOf_pos env.w hok
  have hplen : (decode env.w).ops.length = (ArxC.nOps (Wd env.w)).toNat := decode_length env.w
  have hpin : (decode env.w).inputs = (ArxC.nIn (Wd env.w)).toNat := hin
  have hpw := fun r hr b hb L => rbit_eq env hok t0 rb lo nv RB hRB hlen hrb hnv r hr b hb L
  have key : ∀ k o, (ArxC.nOps (Wd env.w)).toNat - o = k → o ≤ (ArxC.nOps (Wd env.w)).toNat → ∀ t : St E, t = ({ t0 with s := t0.s ++ (List.range (o * (wdOf env.w))).map (tab env (xSlot (vec t0.s rb.toNat nv.toNat) lo.toNat)) } : St E) →
      ArxC.regsFrom (H := Model env) t rb lo nv RB (UInt64.ofNat o) (UInt64.ofNat (advAt (decode env.w).ops o)) =
        ({ t0 with s := t0.s ++ (List.range ((ArxC.nOps (Wd env.w)).toNat * (wdOf env.w))).map (tab env (xSlot (vec t0.s rb.toNat nv.toNat) lo.toNat)) } : St E) := by
    intro k
    induction k with
    | zero =>
      intro o hk ho t ht
      have hoN : o = (ArxC.nOps (Wd env.w)).toNat := by omega
      rw [ArxC.regsFrom, dif_neg (by
        intro h; have := UInt64.lt_iff_toNat_lt.1 h; rw [u_ofNat (by omega)] at this; change o < (ArxC.nOps (Wd env.w)).toNat at this; omega), ht,
        hoN]
    | succ k ih =>
      intro o hk ho t ht
      have hoN : o < (ArxC.nOps (Wd env.w)).toNat := by omega
      have ho' : UInt64.ofNat o < ArxC.nOps (Model env) := by
        apply UInt64.lt_iff_toNat_lt.2; rw [u_ofNat (by omega)]; exact hoN
      rw [ArxC.regsFrom, dif_pos ho']
      have hadv := advAt_succ (decode env.w).ops (show o < (decode env.w).ops.length by omega)
      rw [decode_getD env.w o hoN] at hadv
      have hA : advAt (decode env.w).ops o ≤ o := by
        unfold advAt
        exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_take]; exact Nat.min_le_left _ _)
      have hwfo : (opAt env.w o).WF ((decode env.w).inputs + o) := by
        have := opsWF_get (decode env.w).ops (decode env.w).inputs hwf.1 o (by omega)
        rwa [decode_getD env.w o hoN] at this
      have hpush : ArxC.pushAll (H := Model env) t (ArxC.wOf (Model env))
          (fun t' b => ArxC.opBit t' rb lo nv RB (UInt64.ofNat o) (UInt64.ofNat (advAt (decode env.w).ops o)) b) =
          ({ t0 with s := t0.s ++ (List.range ((o + 1) * (wdOf env.w))).map (tab env (xSlot (vec t0.s rb.toNat nv.toNat) lo.toNat)) } : St E) := by
        rw [pushAll_eq t _ _ (fun b => tab env (xSlot (vec t0.s rb.toNat nv.toNat) lo.toNat) (o * (wdOf env.w) + b)) ?_]
        · rw [ht]
          simp only [List.append_assoc]
          congr 2
          rw [Nat.succ_mul, List.range_add, List.map_append, List.map_map]
          rfl
        · intro b hb
          change b < (wdOf env.w) at hb
          rw [opBit_eq env _ rb lo nv RB hok hoN _ hb]
          have hd : (o * (wdOf env.w) + b) / (wdOf env.w) = o := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb, Nat.zero_add]
          have hm : (o * (wdOf env.w) + b) % (wdOf env.w) = b := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
          have hst : tab env (xSlot (vec t0.s rb.toNat nv.toNat) lo.toNat) (o * (wdOf env.w) + b) = regT add zero κ0 (decode env.w).inputs (decode env.w).ops (xSlot (vec t0.s rb.toNat nv.toNat) lo.toNat) (posN env.w) (o + 1) ((decode env.w).inputs + o) b := by
            rw [tab, hd, hm, show (decode env.w).ops.length = (o + 1) + ((decode env.w).ops.length - (o + 1)) by omega,
              regT_stable add zero κ0 (decode env.w).inputs (decode env.w).ops (xSlot (vec t0.s rb.toNat nv.toNat) lo.toNat) (posN env.w) (o + 1) _ _ _ (by omega)]
          rw [hst]
          simp only [regT, ite_true]
          rw [decode_getD env.w o hoN]
          refine opBitG_congr add zero κ0 _ _ _ _ (opAt env.w o) (fun r hr b' hb' => ?_) (fun _ b' hb' => ?_) hwfo hb
          · rw [ht]
            simp only [rbitN]
            rw [List.append_assoc, hpw r (by omega) b' hb' _]
            split
            · rename_i hrn
              rw [regT_low add zero κ0 (decode env.w).inputs (decode env.w).ops (xSlot (vec t0.s rb.toNat nv.toNat) lo.toNat) (posN env.w) o r b' hrn]
            · rename_i hrn
              have hro : r - (decode env.w).inputs + 1 ≤ o := by omega
              have hj : (r - (decode env.w).inputs) * (wdOf env.w) + b' < o * (wdOf env.w) :=
                calc (r - (decode env.w).inputs) * (wdOf env.w) + b' < (r - (decode env.w).inputs) * (wdOf env.w) + (wdOf env.w) := by omega
                  _ = (r - (decode env.w).inputs + 1) * (wdOf env.w) := by rw [Nat.succ_mul]
                  _ ≤ o * (wdOf env.w) := Nat.mul_le_mul_right _ hro
              rw [← List.append_assoc, getD_left _ _ _ (by simp; omega), getD_tab env _ (xSlot (vec t0.s rb.toNat nv.toNat) lo.toNat) _ _ hj]
              have hd' : ((r - (decode env.w).inputs) * (wdOf env.w) + b') / (wdOf env.w) = r - (decode env.w).inputs := by
                rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb', Nat.zero_add]
              have hm' : ((r - (decode env.w).inputs) * (wdOf env.w) + b') % (wdOf env.w) = b' := by
                rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb']
              rw [tab, hd', hm', show (decode env.w).inputs + (r - (decode env.w).inputs) = r by omega,
                show (decode env.w).ops.length = o + ((decode env.w).ops.length - o) by omega,
                regT_stable add zero κ0 (decode env.w).inputs (decode env.w).ops (xSlot (vec t0.s rb.toNat nv.toNat) lo.toNat) (posN env.w) o _ _ _ hr]
          · show ArxC.xAt (H := Model env) _ rb lo nv
                (ArxC.slotPos (Model env) (ArxC.nIn (Model env) + UInt64.ofNat (advAt (decode env.w).ops o)) (UInt64.ofNat b')) = _
            have hpa : ArxC.nIn (Model env) + UInt64.ofNat (advAt (decode env.w).ops o) = UInt64.ofNat ((decode env.w).inputs + advAt (decode env.w).ops o) := by
              rw [hpin, ← ofNat_add _ _ (by omega), UInt64.ofNat_toNat]; rfl
            rw [ht, hpa, xAt_eq env _ rb lo nv _ hnv, List.append_assoc, vec_prefix _ _ _ _ hrb]
            rfl
      have hnext : UInt64.ofNat o + 1 = UInt64.ofNat (o + 1) := ofNat_add o 1 (by omega)
      have hanext : UInt64.ofNat (advAt (decode env.w).ops o) + ArxC.advised (Model env) (UInt64.ofNat o) =
          UInt64.ofNat (advAt (decode env.w).ops (o + 1)) := by
        apply UInt64.toNat_inj.1
        have h1 := opAt_advised env.w o
        have h2 : (ArxC.advised (Wd env.w) (UInt64.ofNat o)).toNat ≤ 1 := by rw [h1]; split <;> simp
        rw [u_add (by rw [u_ofNat (by omega)]; change _ + (ArxC.advised (Wd env.w) (UInt64.ofNat o)).toNat < _; omega),
          u_ofNat (by omega), u_ofNat (by rw [hadv]; split <;> omega), hadv]
        change _ + (ArxC.advised (Wd env.w) (UInt64.ofNat o)).toNat = _
        rw [h1]
      rw [hpush, hnext, hanext]
      exact ih (o + 1) (by omega) (by omega) _ rfl
  have h := key (ArxC.nOps (Wd env.w)).toNat 0 (by omega) (by omega) t0 (by simp)
  simpa [advAt] using h

end regs

end Dsig.Verifier.ArxCSlotsRun
