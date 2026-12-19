import Dsig.Verifier.ArxCSlots
import Dsig.Verifier.ArxCVec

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
variable {CF : Dsig.BinField.ChallengeField}
-- `E`: the challenge field's elements.
set_option hygiene false in
local notation "E" => Dsig.BinField.ChallengeField.E CF
variable {pins : Dsig.Compiler.ArxPinned.Pinned CF}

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

theorem nAdv_small (hok : ArxC.wordsOk (Wd w) = true) : (ArxC.nAdv (Wd w)).toNat < 2 ^ 25 := by
  obtain ⟨_, hN, _⟩ := wfacts w hok
  have hAle : (decode w).adviceWords ≤ (ArxC.nOps (Wd w)).toNat := by
    rw [← advAt_length, decode_length]
    unfold advAt
    exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_take]; exact Nat.min_le_left _ _)
  rw [nAdv_eq w hok]; omega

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

/-- **The table of `eq(ρ, ·)`** laid out from entry `tb` of `s`: `ArxC.receive` pushes it with
`eqPush` before each run, and the run reads its slot bits from it (`ArxC.xAt`). -/
structure TabAt (s : List E) (tb nv : UInt64) (ρ : List E) : Prop where
  len : ρ.length = nv.toNat
  le : tb.toNat + 2 ^ nv.toNat ≤ s.length
  get : ∀ i, i < 2 ^ nv.toNat → s.getD (tb.toNat + i) zero = eqTab ρ i

/-- A run of `n` zeros from entry `Z` of `s` (`ArxC.receive` pushes `w` of them). -/
structure ZeroAt (s : List E) (Z : UInt64) (n : Nat) : Prop where
  le : Z.toNat + n ≤ s.length
  get : ∀ i, i < n → s.getD (Z.toNat + i) zero = zero

theorem TabAt.app {s : List E} {tb nv : UInt64} {ρ : List E} (h : TabAt s tb nv ρ) (L : List E) :
    TabAt (s ++ L) tb nv ρ :=
  ⟨h.len, by have := h.le; simp; omega, fun i hi => by rw [getD_left _ _ _ (by have := h.le; omega)]; exact h.get i hi⟩

theorem ZeroAt.app {s : List E} {Z : UInt64} {n : Nat} (h : ZeroAt s Z n) (L : List E) : ZeroAt (s ++ L) Z n :=
  ⟨by have := h.le; simp; omega, fun i hi => by rw [getD_left _ _ _ (by have := h.le; omega)]; exact h.get i hi⟩

section run

variable (env : Env E)

/-- **The slot bit a run reads** from the table of `eq(ρ, ·)` laid out at `tb` (`ArxC.receive`
pushes it with `eqPush`): `xSlot ρ lo`. -/
theorem xAt_eq (t : Tok env) (tb lo nv pos : UInt64) (hnv : nv.toNat < 64) (ρ : List E) (hρ : ρ.length = nv.toNat)
    (hE : ∀ i, i < 2 ^ nv.toNat → t.s.getD (tb.toNat + i) zero = eqTab ρ i) (hov : tb.toNat + 2 ^ nv.toNat < 2 ^ 64) :
    (ArxC.xAt (H := Model env) t tb lo nv pos : E) = xSlot ρ lo.toNat pos.toNat := by
  unfold ArxC.xAt xSlot
  rw [hρ]
  by_cases h1 : lo ≤ pos
  · have h1' := UInt64.le_iff_toNat_le.1 h1
    have hs : (pos - lo).toNat = pos.toNat - lo.toNat := UInt64.toNat_sub_of_le _ _ h1
    by_cases h2 : pos - lo < 1 <<< nv
    · have h2' := UInt64.lt_iff_toNat_lt.1 h2
      rw [hs, one_shl nv hnv] at h2'
      simp only [h1, h2, ite_true]
      rw [if_pos ⟨h1', by omega⟩, get_def, u_add (by rw [hs]; omega), hs, hE _ (by omega)]
    · have h2' := mt UInt64.lt_iff_toNat_lt.2 h2
      rw [hs, one_shl nv hnv] at h2'
      simp only [h1, h2, ite_true, ite_false]
      rw [if_neg (by omega)]; rfl
  · have h1' := mt UInt64.le_iff_toNat_le.2 h1
    simp only [h1, ite_false]
    rw [if_neg (by omega)]; rfl

/-- `xAt` on a state whose list extends one holding the table of `eq(ρ, ·)` at `tb`. -/
theorem xAt_app (t0 : Tok env) (L : List E) (tb lo nv pos : UInt64) (hnv : nv.toNat < 64) (ρ : List E)
    (hrb : TabAt t0.s tb nv ρ) (hlen : t0.s.length < 2 ^ 63) :
    (ArxC.xAt (H := Model env) ({ t0 with s := t0.s ++ L } : St E) tb lo nv pos : E) = xSlot ρ lo.toNat pos.toNat :=
  xAt_eq env _ tb lo nv pos hnv ρ hrb.len (fun i hi => by
    show (t0.s ++ L).getD _ _ = _
    rw [getD_left _ _ _ (by have := hrb.le; omega)]; exact hrb.get i hi) (by have := hrb.le; omega)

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
theorem rbit_eq (hok : ArxC.wordsOk (Wd env.w) = true) (t0 : Tok env) (tb lo nv RB : UInt64)
    (hRB : RB.toNat = t0.s.length) (hlen : t0.s.length < 2 ^ 42) (ρ : List E) (hrb : TabAt t0.s tb nv ρ)
    (hnv : nv.toNat ≤ 40) (r : Nat) (hr : r < (decode env.w).inputs + (ArxC.nOps (Wd env.w)).toNat)
    (b : Nat) (hb : b < wdOf env.w) (L : List E) :
    (ArxC.rbit (H := Model env) { t0 with s := t0.s ++ L } tb lo nv RB (UInt64.ofNat r) (UInt64.ofNat b) : E) =
      if r < (decode env.w).inputs then xSlot ρ lo.toNat (posN env.w r b)
      else (t0.s ++ L).getD (t0.s.length + ((r - (decode env.w).inputs) * (wdOf env.w) + b)) zero := by
  obtain ⟨hn, hN, _, _, _, _, _, _⟩ := wfacts env.w hok
  obtain ⟨_, _, hin, _, _⟩ := wordsOk_sound env.w hok
  have hW := wdOf_pos env.w hok
  have hpin : (decode env.w).inputs = (ArxC.nIn (Wd env.w)).toNat := hin
  unfold ArxC.rbit
  by_cases hrn : r < (decode env.w).inputs
  · have hc : UInt64.ofNat r < ArxC.nIn (Model env) := by
      apply UInt64.lt_iff_toNat_lt.2; rw [u_ofNat (by omega)]; change r < (ArxC.nIn (Wd env.w)).toNat; omega
    rw [if_pos hc, if_pos hrn, xAt_app env t0 L tb lo nv _ (by omega) ρ hrb (by omega)]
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
`xSlot ρ lo`, read from the table of `eq(ρ, ·)` at `tb` (`TabAt`), constants left out. An op
whose words are runs takes `opRegs` (`ArxCVec.opRegs_eq`, `ArxCVec.linSegs_eq`), any other the
bit-by-bit `pushAll` of `opBit`; both push the same bits. -/
theorem regsFrom_eq (hok : ArxC.wordsOk (Wd env.w) = true) (t0 : Tok env) (tb lo nv RB Z : UInt64)
    (hRB : RB.toNat = t0.s.length) (hlen : t0.s.length < 2 ^ 42) (ρ : List E) (hrb : TabAt t0.s tb nv ρ)
    (hZ : ZeroAt t0.s Z (wdOf env.w)) (hnv : nv.toNat ≤ 40) (hlo : lo.toNat < 2 ^ 42) :
    ArxC.regsFrom (H := Model env) t0 tb lo nv RB Z 0 0 =
      ({ t0 with
        s := t0.s ++ List.map (tab env (xSlot ρ lo.toNat)) (List.range ((ArxC.nOps (Wd env.w)).toNat * wdOf env.w)) } : St E) := by
  obtain ⟨hn, hN, _, _, _, _, _, _⟩ := wfacts env.w hok
  obtain ⟨_, hwf, hin, _, _⟩ := wordsOk_sound env.w hok
  have hW := wdOf_pos env.w hok
  have hplen : (decode env.w).ops.length = (ArxC.nOps (Wd env.w)).toNat := decode_length env.w
  have hpin : (decode env.w).inputs = (ArxC.nIn (Wd env.w)).toNat := hin
  have hpw := fun r hr b hb L => rbit_eq env hok t0 tb lo nv RB hRB hlen ρ hrb hnv r hr b hb L
  have key : ∀ k o, (ArxC.nOps (Wd env.w)).toNat - o = k → o ≤ (ArxC.nOps (Wd env.w)).toNat → ∀ t : St E, t = ({ t0 with s := t0.s ++ (List.range (o * (wdOf env.w))).map (tab env (xSlot ρ lo.toNat)) } : St E) →
      ArxC.regsFrom (H := Model env) t tb lo nv RB Z (UInt64.ofNat o) (UInt64.ofNat (advAt (decode env.w).ops o)) =
        ({ t0 with s := t0.s ++ (List.range ((ArxC.nOps (Wd env.w)).toNat * (wdOf env.w))).map (tab env (xSlot ρ lo.toNat)) } : St E) := by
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
      have hlt : t.s.length = t0.s.length + o * wdOf env.w := by rw [ht]; simp
      have hNw : o * wdOf env.w ≤ 2 ^ 24 * 64 := Nat.mul_le_mul (by omega) hW.2
      have hTt : TabAt t.s tb nv ρ := by rw [ht]; exact hrb.app _
      have hZt : ZeroAt t.s Z (wdOf env.w) := by rw [ht]; exact hZ.app _
      -- the bit `opBit` reads at every state past `t`
      have hbit : ∀ (L : List E) (b : Nat), b < wdOf env.w →
          (ArxC.opBit (H := Model env) ({ t with s := t.s ++ L } : St E) tb lo nv RB (UInt64.ofNat o)
            (UInt64.ofNat (advAt (decode env.w).ops o)) (UInt64.ofNat b) : E) =
            tab env (xSlot ρ lo.toNat) (o * wdOf env.w + b) := by
          intro L b hb
          rw [opBit_eq env _ tb lo nv RB hok hoN _ hb]
          have hd : (o * (wdOf env.w) + b) / (wdOf env.w) = o := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb, Nat.zero_add]
          have hm : (o * (wdOf env.w) + b) % (wdOf env.w) = b := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
          have hst : tab env (xSlot ρ lo.toNat) (o * (wdOf env.w) + b) = regT add zero κ0 (decode env.w).inputs (decode env.w).ops (xSlot ρ lo.toNat) (posN env.w) (o + 1) ((decode env.w).inputs + o) b := by
            rw [tab, hd, hm, show (decode env.w).ops.length = (o + 1) + ((decode env.w).ops.length - (o + 1)) by omega,
              regT_stable add zero κ0 (decode env.w).inputs (decode env.w).ops (xSlot ρ lo.toNat) (posN env.w) (o + 1) _ _ _ (by omega)]
          rw [hst]
          simp only [regT, ite_true]
          rw [decode_getD env.w o hoN]
          refine opBitG_congr add zero κ0 _ _ _ _ (opAt env.w o) (fun r hr b' hb' => ?_) (fun _ b' hb' => ?_) hwfo hb
          · rw [ht]
            simp only [rbitN]
            rw [List.append_assoc, hpw r (by omega) b' hb' _]
            split
            · rename_i hrn
              rw [regT_low add zero κ0 (decode env.w).inputs (decode env.w).ops (xSlot ρ lo.toNat) (posN env.w) o r b' hrn]
            · rename_i hrn
              have hro : r - (decode env.w).inputs + 1 ≤ o := by omega
              have hj : (r - (decode env.w).inputs) * (wdOf env.w) + b' < o * (wdOf env.w) :=
                calc (r - (decode env.w).inputs) * (wdOf env.w) + b' < (r - (decode env.w).inputs) * (wdOf env.w) + (wdOf env.w) := by omega
                  _ = (r - (decode env.w).inputs + 1) * (wdOf env.w) := by rw [Nat.succ_mul]
                  _ ≤ o * (wdOf env.w) := Nat.mul_le_mul_right _ hro
              rw [← List.append_assoc, getD_left _ _ _ (by simp; omega), getD_tab env _ (xSlot ρ lo.toNat) _ _ hj]
              have hd' : ((r - (decode env.w).inputs) * (wdOf env.w) + b') / (wdOf env.w) = r - (decode env.w).inputs := by
                rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb', Nat.zero_add]
              have hm' : ((r - (decode env.w).inputs) * (wdOf env.w) + b') % (wdOf env.w) = b' := by
                rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb']
              rw [tab, hd', hm', show (decode env.w).inputs + (r - (decode env.w).inputs) = r by omega,
                show (decode env.w).ops.length = o + ((decode env.w).ops.length - o) by omega,
                regT_stable add zero κ0 (decode env.w).inputs (decode env.w).ops (xSlot ρ lo.toNat) (posN env.w) o _ _ _ hr]
          · show ArxC.xAt (H := Model env) _ tb lo nv
                (ArxC.slotPos (Model env) (ArxC.nIn (Model env) + UInt64.ofNat (advAt (decode env.w).ops o)) (UInt64.ofNat b')) = _
            have hpa : ArxC.nIn (Model env) + UInt64.ofNat (advAt (decode env.w).ops o) = UInt64.ofNat ((decode env.w).inputs + advAt (decode env.w).ops o) := by
              rw [hpin, ← ofNat_add _ _ (by omega), UInt64.ofNat_toNat]; rfl
            rw [hpa, xAt_app env t L tb lo nv _ (by omega) ρ hTt (by omega)]
            rfl
      have hfin : ({ t with s := t.s ++ (List.range (wdOf env.w)).map (fun b => tab env (xSlot ρ lo.toNat) (o * wdOf env.w + b)) } : St E) =
          ({ t0 with s := t0.s ++ (List.range ((o + 1) * (wdOf env.w))).map (tab env (xSlot ρ lo.toNat)) } : St E) := by
        rw [ht]
        simp only [List.append_assoc]
        congr 2
        rw [Nat.succ_mul, List.range_add, List.map_append, List.map_map]
        rfl
      have hpush : (if ArxC.opFast (H := Model env) lo nv (UInt64.ofNat o) (UInt64.ofNat (advAt (decode env.w).ops o)) = true then
            ArxC.opRegs (H := Model env) t tb lo nv RB Z (UInt64.ofNat o) (UInt64.ofNat (advAt (decode env.w).ops o))
          else ArxC.pushAll (H := Model env) t (ArxC.wOf (Model env))
            (fun t' b => ArxC.opBit t' tb lo nv RB (UInt64.ofNat o) (UInt64.ofNat (advAt (decode env.w).ops o)) b)) =
          ({ t0 with s := t0.s ++ (List.range ((o + 1) * (wdOf env.w))).map (tab env (xSlot ρ lo.toNat)) } : St E) := by
        rw [← hfin]
        split
        · rename_i hf
          have hbit0 : ∀ b, b < wdOf env.w → (ArxC.opBit (H := Model env) t tb lo nv RB (UInt64.ofNat o)
              (UInt64.ofNat (advAt (decode env.w).ops o)) (UInt64.ofNat b) : E) = tab env (xSlot ρ lo.toNat) (o * wdOf env.w + b) := by
            intro b hb
            have ht0 : t = ({ t with s := t.s ++ [] } : St E) := by cases t; simp
            rw [ht0]; exact hbit [] b hb
          have hAn : (ArxC.nAdv (Model env)).toNat < 2 ^ 25 := by
            exact nAdv_small env.w hok
          have huo : (UInt64.ofNat o).toNat = o := u_ofNat (by omega)
          have hua : (UInt64.ofNat (advAt (decode env.w).ops o)).toNat = advAt (decode env.w).ops o := u_ofNat (by omega)
          have hro : (ArxC.nIn (Model env)).toNat + (UInt64.ofNat o).toNat < 2 ^ 25 := by
            rw [huo]; change (ArxC.nIn (Wd env.w)).toNat + o < _; omega
          have hRBt : RB.toNat + (UInt64.ofNat o).toNat * wdOf env.w ≤ t.s.length := by rw [huo, hlt, hRB]; omega
          have hop : ArxC.opOk (Model env) (UInt64.ofNat o) = true := (wfacts env.w hok).2.2.2.2.2.2.1 o hoN
          have hreg : ∀ r : UInt64, ArxC.regOk (Model env) (UInt64.ofNat o) r = true →
              r.toNat < (ArxC.nIn (Model env)).toNat + (UInt64.ofNat o).toNat := fun r h => by
            unfold ArxC.regOk at h
            have := UInt64.lt_iff_toNat_lt.1 (of_decide_eq_true h)
            rwa [u_add (by omega)] at this
          have hregs : ArxC.opRegs (H := Model env) t tb lo nv RB Z (UInt64.ofNat o) (UInt64.ofNat (advAt (decode env.w).ops o)) =
              ({ t with s := t.s ++ (List.range (wdOf env.w)).map fun b =>
                (ArxC.opBit (H := Model env) t tb lo nv RB (UInt64.ofNat o) (UInt64.ofNat (advAt (decode env.w).ops o)) (UInt64.ofNat b) : E) } : St E) := by
            by_cases h2 : ArxC.tagOf (Model env) (UInt64.ofNat o) = 2
            · have hl : ArxC.opRegs (H := Model env) t tb lo nv RB Z (UInt64.ofNat o) (UInt64.ofNat (advAt (decode env.w).ops o)) =
                  ArxC.linSegs (H := Model env) ({ t with s := t.s ++ [] } : St E) tb lo nv RB Z (UInt64.ofNat o) (UInt64.ofNat 0) := by
                have ht0 : ({ t with s := t.s ++ [] } : St E) = t := by cases t; simp
                rw [ht0]
                unfold ArxC.opRegs
                simp only [h2, show ((2 : UInt64) == 0) = false from rfl, show ((2 : UInt64) == 7) = false from rfl,
                  show ((2 : UInt64) == 1) = false from rfl, Bool.or_false, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
                rfl
              unfold ArxC.opFast at hf
              unfold ArxC.opOk at hop
              simp only [h2, show ((2 : UInt64) == 0) = false from rfl, show ((2 : UInt64) == 7) = false from rfl,
                show ((2 : UInt64) == 8) = false from rfl, show ((2 : UInt64) == 1) = false from rfl, Bool.or_false,
                Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hf hop
              rw [hl]
              exact ArxCVec.linSegs_eq env t tb lo nv RB Z (UInt64.ofNat o) (UInt64.ofNat (advAt (decode env.w).ops o))
                (by omega) (by omega) (by have := hTt.le; omega) (by have := hZt.le; omega) hZt.get hRBt (by omega) hAn hro hW h2
                (UInt64.le_iff_toNat_le.1 hf.1)
                (fun u hu => by
                  have h1 := allW_true _ _ hop.2 u hu
                  simp only [Bool.and_eq_true] at h1
                  exact ⟨hreg _ h1.1.1, allW_true _ _ hf.2 u hu⟩)
                (wdOf env.w) 0 [] (by omega) (by omega) (by simp)
            · exact ArxCVec.opRegs_eq env t tb lo nv RB Z (UInt64.ofNat o) (UInt64.ofNat (advAt (decode env.w).ops o))
                (by omega) (by omega) (by have := hTt.le; omega) (by have := hZt.le; omega) hZt.get hRBt (by omega) hAn hro
                (by rw [hua, huo]; exact hA) hW hop h2 hf
          rw [hregs]
          congr 2
          exact List.map_congr_left fun b hb => hbit0 b (List.mem_range.1 hb)
        · exact pushAll_eq t _ _ _ fun b hb => hbit _ b hb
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

/-! ## `runSum` is the run's weighed constraint sides -/

/-- The side factor of side table `i`: `1, γ, γ², 1 + γ + γ²` (`ArxC.sideTabs`). -/
def sideC (γ : E) (i : Nat) : E :=
  if i = 0 then one else if i = 1 then γ else if i = 2 then mul γ γ else add (add one γ) (mul γ γ)

section sums

variable (env : Env E)

/-- The state `regsFrom` leaves: `t0`'s list, then the register table. -/
abbrev finS (t0 : Tok env) (ρ : List E) (lo : UInt64) : St E :=
  { t0 with s := t0.s ++ (List.range ((ArxC.nOps (Wd env.w)).toNat * wdOf env.w)).map (tab env (xSlot ρ lo.toNat)) }

/-- The register table read back: `regT` at every register of the program. -/
theorem rbit_fin (hok : ArxC.wordsOk (Wd env.w) = true) (t0 : Tok env) (tb lo nv RB : UInt64)
    (hRB : RB.toNat = t0.s.length) (hlen : t0.s.length < 2 ^ 42) (ρ : List E) (hrb : TabAt t0.s tb nv ρ)
    (hnv : nv.toNat ≤ 40) (r : Nat) (hr : r < (decode env.w).inputs + (ArxC.nOps (Wd env.w)).toNat)
    (b : Nat) (hb : b < wdOf env.w) :
    (ArxC.rbit (H := Model env) (finS env t0 ρ lo) tb lo nv RB (UInt64.ofNat r) (UInt64.ofNat b) : E) =
      regTF (decode env.w) (posN env.w) κ0 (xSlot ρ lo.toNat) r b := by
  have hW := wdOf_pos env.w hok
  have hplen := decode_length env.w
  unfold finS
  rw [rbit_eq env hok t0 tb lo nv RB hRB hlen ρ hrb hnv r hr b hb]
  split
  · rename_i hrn
    rw [regTF, regT_low add zero κ0 _ _ _ _ _ r b hrn]
  · rename_i hrn
    have hro : r - (decode env.w).inputs + 1 ≤ (ArxC.nOps (Wd env.w)).toNat := by omega
    have hj : (r - (decode env.w).inputs) * wdOf env.w + b < (ArxC.nOps (Wd env.w)).toNat * wdOf env.w :=
      calc (r - (decode env.w).inputs) * wdOf env.w + b < (r - (decode env.w).inputs) * wdOf env.w + wdOf env.w := by omega
        _ = (r - (decode env.w).inputs + 1) * wdOf env.w := by rw [Nat.succ_mul]
        _ ≤ _ := Nat.mul_le_mul_right _ hro
    rw [getD_tab env _ _ _ _ hj, tab]
    have hd' : ((r - (decode env.w).inputs) * wdOf env.w + b) / wdOf env.w = r - (decode env.w).inputs := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb, Nat.zero_add]
    have hm' : ((r - (decode env.w).inputs) * wdOf env.w + b) % wdOf env.w = b := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
    rw [hd', hm', show (decode env.w).inputs + (r - (decode env.w).inputs) = r by omega]

theorem abit_fin (hok : ArxC.wordsOk (Wd env.w) = true) (t0 : Tok env) (tb lo nv : UInt64) (hlen : t0.s.length < 2 ^ 42)
    (ρ : List E) (hrb : TabAt t0.s tb nv ρ) (hnv : nv.toNat ≤ 40) (L : List E) (a : Nat) (ha : a < 2 ^ 25) (b : Nat) :
    (ArxC.abit (H := Model env) { t0 with s := t0.s ++ L } tb lo nv (UInt64.ofNat a) (UInt64.ofNat b) : E) =
      xSlot ρ lo.toNat (posN env.w ((decode env.w).inputs + a) b) := by
  obtain ⟨hn, _⟩ := wfacts env.w hok
  obtain ⟨_, _, hin, _, _⟩ := wordsOk_sound env.w hok
  show ArxC.xAt (H := Model env) _ tb lo nv
      (ArxC.slotPos (Model env) (ArxC.nIn (Model env) + UInt64.ofNat a) (UInt64.ofNat b)) = _
  have hpa : ArxC.nIn (Model env) + UInt64.ofNat a = UInt64.ofNat ((decode env.w).inputs + a) := by
    rw [hin, ← ofNat_add _ _ (by omega), UInt64.ofNat_toNat]; rfl
  rw [hpa, xAt_app env t0 L tb lo nv _ (by omega) ρ hrb (by omega)]
  rfl

theorem tw_eq (hok : ArxC.wordsOk (Wd env.w) = true) (t0 : Tok env) (cw : UInt64) (base : Nat → Nat → E) (γ : E) (hlen : t0.s.length < 2 ^ 42)
    (hcw : cw.toNat + 8 * wdOf env.w ≤ t0.s.length)
    (htw : ∀ i jj b, i < 4 → jj < 2 → b < wdOf env.w →
      t0.s.getD (cw.toNat + (2 * i + jj) * wdOf env.w + b) zero = mul (sideC γ i) (base jj b))
    (L : List E) (i j : UInt64) (hi : i.toNat < 4) (hj : j.toNat < 2) (b : Nat) (hb : b < wdOf env.w) :
    (ArxC.tw (H := Model env) { t0 with s := t0.s ++ L } cw i j (UInt64.ofNat b) : E) = mul (sideC γ i.toNat) (base j.toNat b) := by
  unfold ArxC.tw
  rw [get_def]
  have hW : wdOf env.w ≤ 64 := (wdOf_pos env.w hok).2
  have hm : ((2 * i + j) * ArxC.wOf (Model env)).toNat = (2 * i.toNat + j.toNat) * wdOf env.w := by
    rw [UInt64.toNat_mul, u_add (by rw [UInt64.toNat_mul]; simp; omega), UInt64.toNat_mul,
      show (2 : UInt64).toNat = 2 from rfl, Nat.mod_eq_of_lt (show 2 * i.toNat < 2 ^ 64 by omega)]
    exact Nat.mod_eq_of_lt (by
      have : (2 * i.toNat + j.toNat) * wdOf env.w ≤ 9 * 64 := Nat.mul_le_mul (by omega) hW
      change (2 * i.toNat + j.toNat) * wdOf env.w < 2 ^ 64; omega)
  have hidx : (cw + (2 * i + j) * ArxC.wOf (Model env) + UInt64.ofNat b).toNat =
      cw.toNat + (2 * i.toNat + j.toNat) * wdOf env.w + b := by
    have : (2 * i.toNat + j.toNat) * wdOf env.w ≤ 9 * 64 := Nat.mul_le_mul (by omega) hW
    rw [u_add (by rw [u_add (by rw [hm]; omega), hm, u_ofNat (by omega)]; omega), u_add (by rw [hm]; omega), hm,
      u_ofNat (by omega)]
  rw [hidx, getD_left _ _ _ (by
    have : (2 * i.toNat + j.toNat) * wdOf env.w + b < 8 * wdOf env.w :=
      calc (2 * i.toNat + j.toNat) * wdOf env.w + b < (2 * i.toNat + j.toNat) * wdOf env.w + wdOf env.w := by omega
        _ = (2 * i.toNat + j.toNat + 1) * wdOf env.w := (Nat.add_one_mul (2 * i.toNat + j.toNat) (wdOf env.w)).symm
        _ ≤ 8 * wdOf env.w := Nat.mul_le_mul_right _ (by omega)
    omega), htw _ _ _ hi hj hb]

variable (hok : ArxC.wordsOk (Wd env.w) = true) (t0 : Tok env) (tb lo nv RB Z cw : UInt64)
  (hRB : RB.toNat = t0.s.length) (hlen : t0.s.length < 2 ^ 42) (ρ : List E) (hrb : TabAt t0.s tb nv ρ)
  (hnv : nv.toNat ≤ 40) (hZ : ZeroAt t0.s Z (wdOf env.w)) (hlo : lo.toNat < 2 ^ 42)
  (base : Nat → Nat → E) (γ : E) (hcw : cw.toNat + 8 * wdOf env.w ≤ t0.s.length)
  (htw : ∀ i jj b, i < 4 → jj < 2 → b < wdOf env.w →
    t0.s.getD (cw.toNat + (2 * i + jj) * wdOf env.w + b) zero = mul (sideC γ i) (base jj b))

include hok hRB hlen hrb hnv in
theorem rbitU (r : UInt64) (hr : r.toNat < (decode env.w).inputs + (ArxC.nOps (Wd env.w)).toNat)
    (b : Nat) (hb : b < wdOf env.w) :
    (ArxC.rbit (H := Model env) (finS env t0 ρ lo) tb lo nv RB r (UInt64.ofNat b) : E) =
      regTF (decode env.w) (posN env.w) κ0 (xSlot ρ lo.toNat) r.toNat b := by
  rw [← rbit_fin env hok t0 tb lo nv RB hRB hlen ρ hrb hnv r.toNat hr b hb, UInt64.ofNat_toNat]

include hok hlen hrb hnv in
theorem carry_fin (a : Nat) (ha : a < 2 ^ 25) (b : Nat) (hb : b < 2 ^ 64) :
    (ArxC.carry (H := Model env) (finS env t0 ρ lo) tb lo nv (UInt64.ofNat a) (UInt64.ofNat b) : E) =
      carryG zero (fun b => xSlot ρ lo.toNat (posN env.w ((decode env.w).inputs + a) b)) b := by
  rw [carry_eq env _ tb lo nv a b hb]
  unfold carryG
  split
  · rfl
  · exact abit_fin env hok t0 tb lo nv hlen ρ hrb hnv _ a ha _

include hok hRB hlen hrb hnv hcw htw in
/-- **An advised op's term in `runSum` is `kSum` of its constraint sides** in the run. -/
theorem opTerm_eq {o : Nat} (ho : o < (ArxC.nOps (Wd env.w)).toNat) (hadv : (opAt env.w o).advised = true) :
    (ArxC.opTerm (H := Model env) (finS env t0 ρ lo) tb lo nv RB cw (UInt64.ofNat o)
        (UInt64.ofNat (advAt (decode env.w).ops o)) : E) =
      kSum (w := wdOf env.w) base γ (advAt (decode env.w).ops o)
        (runSide (decode env.w) (posN env.w) κ0 (xSlot ρ lo.toNat) o) := by
  obtain ⟨hn, hN, _, _, _, _, hops, _⟩ := wfacts env.w hok
  obtain ⟨_, hwf, hin, _, _⟩ := wordsOk_sound env.w hok
  have hW := wdOf_pos env.w hok
  have hplen := decode_length env.w
  have hA : advAt (decode env.w).ops o ≤ o := by
    unfold advAt
    exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_take]; exact Nat.min_le_left _ _)
  have hwfo : (opAt env.w o).WF ((decode env.w).inputs + o) := by
    have := opsWF_get (decode env.w).ops (decode env.w).inputs hwf.1 o (by omega)
    rwa [decode_getD env.w o ho] at this
  have hop := hops o ho
  have hj : (UInt64.ofNat (advAt (decode env.w).ops o) &&& 1).toNat = advAt (decode env.w).ops o % 2 := by
    rw [UInt64.toNat_and, u_ofNat (by omega), show (1 : UInt64).toNat = 1 from rfl, Nat.and_one_is_mod]
  have hj2 : (UInt64.ofNat (advAt (decode env.w).ops o) &&& 1).toNat < 2 := by rw [hj]; omega
  have tw := tw_eq env hok t0 cw base γ hlen hcw htw
  have rU := rbitU env hok t0 tb lo nv RB hRB hlen ρ hrb hnv
  have cF := carry_fin env hok t0 tb lo nv hlen ρ hrb hnv (advAt (decode env.w).ops o) (by omega)
  have aF := abit_fin env hok t0 tb lo nv hlen ρ hrb hnv
    ((List.range ((ArxC.nOps (Wd env.w)).toNat * wdOf env.w)).map (tab env (xSlot ρ lo.toNat)))
    (advAt (decode env.w).ops o) (by omega)
  unfold ArxC.opTerm runSide
  rw [decode_getD env.w o ho]
  revert hwfo hadv
  unfold opAt
  unfold ArxC.opOk at hop
  simp only [tagOf_m, opA_m, opB_m, opC_m, wOf_m] at hop ⊢
  obtain ⟨tg, htg⟩ : ∃ tg, ArxC.tagOf (Wd env.w) (UInt64.ofNat o) = tg := ⟨_, rfl⟩
  simp only [htg] at hop ⊢
  intro hadv hwfo
  have s0 : (0 : UInt64).toNat = 0 := rfl
  have s1 : (1 : UInt64).toNat = 1 := rfl
  have s2 : (2 : UInt64).toNat = 2 := rfl
  have s3 : (3 : UInt64).toNat = 3 := rfl
  -- the three shapes with operands, carries and an advice word
  have shape3 : ∀ (x y : Nat → E) (hx : ∀ b, b < wdOf env.w → True), True := fun _ _ _ => trivial
  clear shape3
  by_cases t0' : tg = 0
  · subst t0'
    simp only [beq_self_eq_true, Bool.true_or, ite_true, Arx.Op.WF] at hwfo ⊢
    rw [sum_eq]
    refine sumTo_congr _ fun b hb => ?_
    change b < wdOf env.w at hb
    rw [tw _ 0 _ (by decide) hj2 b hb, tw _ 1 _ (by decide) hj2 b hb, tw _ 2 _ (by decide) hj2 b hb,
      tw _ 3 _ (by decide) hj2 b hb, rU _ (by change _ < _; omega) b hb, rU _ (by change _ < _; omega) b hb,
      cF b (by omega), aF b, hj]
    simp only [s0, s1, s2, s3, sideC, opSideG, sel3, tri]
    simp only [show (1 = 0) = False by decide, show (2 = 0) = False by decide, show (3 = 0) = False by decide,
      show (2 = 1) = False by decide, show (3 = 1) = False by decide, show (3 = 2) = False by decide, ite_true,
      ite_false, mul_def, add_def]
    field_alg
  have e0 : (tg == 0) = false := by simp [t0']
  simp only [e0, Bool.false_or] at hop ⊢
  by_cases t7 : tg = 7
  · subst t7
    simp only [beq_self_eq_true, Bool.true_or, Bool.or_true, ite_true, Arx.Op.WF, show ((7 : UInt64) == 0) = false from rfl, show ((7 : UInt64) == 1) = false from rfl, show ((7 : UInt64) == 2) = false from rfl, show ((7 : UInt64) == 3) = false from rfl, show ((7 : UInt64) == 4) = false from rfl, show ((7 : UInt64) == 5) = false from rfl, Bool.false_eq_true, ite_false] at hwfo hadv ⊢
    rw [sum_eq]
    refine sumTo_congr _ fun b hb => ?_
    change b < wdOf env.w at hb
    rw [tw _ 0 _ (by decide) hj2 b hb, tw _ 1 _ (by decide) hj2 b hb, tw _ 2 _ (by decide) hj2 b hb, tw _ 3 _ (by decide) hj2 b hb, rU _ (by change _ < _; omega) b hb, rU _ (by change _ < _; omega) b hb, cF b (by omega), aF b, hj]
    simp only [s0, s1, s2, s3, sideC, opSideG, sel3, tri]
    simp only [show (1 = 0) = False by decide, show (2 = 0) = False by decide, show (3 = 0) = False by decide,
      show (2 = 1) = False by decide, show (3 = 1) = False by decide, show (3 = 2) = False by decide, ite_true,
      ite_false, ite_self, mul_def, add_def, κ0, zero_def]
    field_alg
  have e7 : (tg == 7) = false := by simp [t7]
  by_cases t8 : tg = 8
  · subst t8
    simp only [beq_self_eq_true, Bool.true_or, Bool.or_true, ite_true, Arx.Op.WF, show ((8 : UInt64) == 0) = false from rfl, show ((8 : UInt64) == 1) = false from rfl, show ((8 : UInt64) == 2) = false from rfl, show ((8 : UInt64) == 3) = false from rfl, show ((8 : UInt64) == 4) = false from rfl, show ((8 : UInt64) == 5) = false from rfl, show ((8 : UInt64) == 7) = false from rfl, Bool.false_eq_true, ite_false] at hwfo hadv ⊢
    rw [sum_eq]
    refine sumTo_congr _ fun b hb => ?_
    change b < wdOf env.w at hb
    rw [tw _ 0 _ (by decide) hj2 b hb, tw _ 1 _ (by decide) hj2 b hb, tw _ 2 _ (by decide) hj2 b hb, tw _ 3 _ (by decide) hj2 b hb, rU _ (by change _ < _; omega) b hb, rU _ (by change _ < _; omega) b hb, cF b (by omega), aF b, hj]
    simp only [s0, s1, s2, s3, sideC, opSideG, sel3, tri]
    simp only [show (1 = 0) = False by decide, show (2 = 0) = False by decide, show (3 = 0) = False by decide,
      show (2 = 1) = False by decide, show (3 = 1) = False by decide, show (3 = 2) = False by decide, ite_true,
      ite_false, ite_self, mul_def, add_def, κ0, zero_def]
    field_alg
  have e8 : (tg == 8) = false := by simp [t8]
  simp only [e0, e7, e8, Bool.or_false, Bool.false_eq_true, ite_false] at hop ⊢
  by_cases t1 : tg = 1
  · subst t1
    simp only [beq_self_eq_true, ite_true, Arx.Op.WF, show ((1 : UInt64) == 0) = false from rfl, Bool.false_eq_true, ite_false] at hwfo hadv ⊢
    rw [sum_eq]
    refine sumTo_congr _ fun b hb => ?_
    change b < wdOf env.w at hb
    rw [tw _ 0 _ (by decide) hj2 b hb, tw _ 2 _ (by decide) hj2 b hb, tw _ 3 _ (by decide) hj2 b hb, rU _ (by change _ < _; omega) b hb, cF b (by omega), aF b, hj]
    simp only [s0, s1, s2, s3, sideC, opSideG, sel3, tri]
    simp only [show (1 = 0) = False by decide, show (2 = 0) = False by decide, show (3 = 0) = False by decide,
      show (2 = 1) = False by decide, show (3 = 1) = False by decide, show (3 = 2) = False by decide, ite_true,
      ite_false, ite_self, mul_def, add_def, κ0, zero_def]
    field_alg
  have e1 : (tg == 1) = false := by simp [t1]
  simp only [e1, Bool.false_eq_true, ite_false] at hop ⊢
  by_cases t2 : tg = 2
  · subst t2; simp [Arx.Op.advised] at hadv
  have e2 : (tg == 2) = false := by simp [t2]
  simp only [e2, Bool.false_eq_true, ite_false] at hop ⊢
  by_cases t3 : tg = 3
  · subst t3
    simp only [beq_self_eq_true, ite_true, Arx.Op.WF, show ((3 : UInt64) == 0) = false from rfl, show ((3 : UInt64) == 1) = false from rfl, show ((3 : UInt64) == 2) = false from rfl, Bool.false_eq_true, ite_false] at hwfo hadv ⊢
    rw [sum_eq]
    refine sumTo_congr _ fun b hb => ?_
    change b < wdOf env.w at hb
    rw [tw _ 0 _ (by decide) hj2 b hb, tw _ 1 _ (by decide) hj2 b hb, tw _ 2 _ (by decide) hj2 b hb, rU _ (by change _ < _; omega) b hb, rU _ (by change _ < _; omega) b hb, aF b, hj]
    simp only [s0, s1, s2, s3, sideC, opSideG, sel3, tri]
    simp only [show (1 = 0) = False by decide, show (2 = 0) = False by decide, show (3 = 0) = False by decide,
      show (2 = 1) = False by decide, show (3 = 1) = False by decide, show (3 = 2) = False by decide, ite_true,
      ite_false, ite_self, mul_def, add_def, κ0, zero_def]
    field_alg
  have e3 : (tg == 3) = false := by simp [t3]
  simp only [e3, Bool.false_eq_true, ite_false] at hop ⊢
  have hz : kSum (w := wdOf env.w) base γ (advAt (decode env.w).ops o) (fun _ _ => (zero : E)) = zero := by
    unfold kSum
    exact sumTo_eq_zero _ fun b _ => by simp only [tri]; field_alg
  by_cases t4 : tg = 4
  · subst t4
    simp only [beq_self_eq_true, ite_true, show ((4 : UInt64) == 6) = false from rfl, Bool.false_eq_true, ite_false,
      opSideG]
    exact hz.symm
  have e4 : (tg == 4) = false := by simp [t4]
  simp only [e4, Bool.false_eq_true, ite_false, Bool.false_or] at hop ⊢
  by_cases t5 : tg = 5
  · subst t5
    simp only [beq_self_eq_true, ite_true, show ((5 : UInt64) == 6) = false from rfl, Bool.false_eq_true, ite_false,
      opSideG]
    exact hz.symm
  have e5 : (tg == 5) = false := by simp [t5]
  simp only [e5, e7, e8, Bool.false_eq_true, ite_false, Bool.or_false] at hop ⊢
  by_cases t9 : tg = 9
  · subst t9; simp [Arx.Op.advised] at hadv
  have e9 : (tg == 9) = false := by simp [t9]
  simp only [e9, Bool.false_eq_true, ite_false] at hop ⊢
  by_cases t10 : tg = 10
  · subst t10; simp [Arx.Op.advised] at hadv
  have e10 : (tg == 10) = false := by simp [t10]
  simp only [e10, Bool.false_eq_true, ite_false] at hop ⊢
  by_cases t6 : tg = 6
  · subst t6
    simp only [beq_self_eq_true, ite_true, Arx.Op.WF, show ((6 : UInt64) == 0) = false from rfl, show ((6 : UInt64) == 1) = false from rfl, show ((6 : UInt64) == 2) = false from rfl, show ((6 : UInt64) == 3) = false from rfl, show ((6 : UInt64) == 4) = false from rfl, show ((6 : UInt64) == 5) = false from rfl, show ((6 : UInt64) == 7) = false from rfl, show ((6 : UInt64) == 8) = false from rfl, show ((6 : UInt64) == 9) = false from rfl, show ((6 : UInt64) == 10) = false from rfl, Bool.false_eq_true, ite_false] at hwfo ⊢
    rw [sum_eq]
    refine sumTo_congr _ fun b hb => ?_
    change b < wdOf env.w at hb
    rw [tw _ 2 _ (by decide) hj2 b hb, rU _ (by change _ < _; omega) b hb, aF b, hj]
    simp only [s0, s1, s2, s3, sideC, opSideG, sel3, tri]
    simp only [show (1 = 0) = False by decide, show (2 = 0) = False by decide, show (3 = 0) = False by decide,
      show (2 = 1) = False by decide, show (3 = 1) = False by decide, show (3 = 2) = False by decide, ite_true,
      ite_false, ite_self, mul_def, add_def, κ0, zero_def]
    field_alg
  · have e6 : (tg == 6) = false := by simp [t6]
    simp [e6] at hop

theorem eqIdx_m (t : Tok env) (b n i : UInt64) :
    (ArxC.Ops.eqIdx t b n i : Model env) = eqTab (vec t.s b.toNat n.toNat) i.toNat := rfl

/-- Op `o`'s term of `fSum`. -/
noncomputable def opTermS (sk kv1 : UInt64) (o : Nat) : E :=
  if ((decode env.w).ops.getD o (.copy 0)).advised then
    mul (eqTab (vec t0.s sk.toNat kv1.toNat) (advAt (decode env.w).ops o / 2))
      (kSum (w := wdOf env.w) base γ (advAt (decode env.w).ops o)
        (runSide (decode env.w) (posN env.w) κ0 (xSlot ρ lo.toNat) o))
  else zero

include hok hRB hlen hrb hnv hZ hlo hcw htw in
theorem opsSum_eq (sk kv1 : UInt64) (hsk : sk.toNat + kv1.toNat ≤ t0.s.length) :
    ∀ k o, (ArxC.nOps (Wd env.w)).toNat - o = k → o ≤ (ArxC.nOps (Wd env.w)).toNat →
      (ArxC.opsSum (H := Model env) (finS env t0 ρ lo) tb lo nv RB Z cw sk kv1 (UInt64.ofNat o)
          (UInt64.ofNat (advAt (decode env.w).ops o)) (sumTo (opTermS env t0 lo ρ base γ sk kv1) o) : E) =
        sumTo (opTermS env t0 lo ρ base γ sk kv1) (ArxC.nOps (Wd env.w)).toNat := by
  obtain ⟨hn, hN, _⟩ := wfacts env.w hok
  intro k
  induction k with
  | zero =>
    intro o hk ho
    have hoN : o = (ArxC.nOps (Wd env.w)).toNat := by omega
    rw [ArxC.opsSum, dif_neg (by
      intro h; have := UInt64.lt_iff_toNat_lt.1 h; rw [u_ofNat (by omega)] at this
      change o < (ArxC.nOps (Wd env.w)).toNat at this; omega), hoN]
  | succ k ih =>
    intro o hk ho
    have hoN : o < (ArxC.nOps (Wd env.w)).toNat := by omega
    have ho' : UInt64.ofNat o < ArxC.nOps (Model env) := by
      apply UInt64.lt_iff_toNat_lt.2; rw [u_ofNat (by omega)]; exact hoN
    rw [ArxC.opsSum, dif_pos ho']
    have hadv := advAt_succ (decode env.w).ops (show o < (decode env.w).ops.length by rw [decode_length]; omega)
    rw [decode_getD env.w o hoN] at hadv
    have hA : advAt (decode env.w).ops o ≤ o := by
      unfold advAt
      exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_take]; exact Nat.min_le_left _ _)
    have h1 := opAt_advised env.w o
    have hnext : UInt64.ofNat o + 1 = UInt64.ofNat (o + 1) := ofNat_add o 1 (by omega)
    have hanext : UInt64.ofNat (advAt (decode env.w).ops o) + ArxC.advised (Model env) (UInt64.ofNat o) =
        UInt64.ofNat (advAt (decode env.w).ops (o + 1)) := by
      apply UInt64.toNat_inj.1
      have h2 : (ArxC.advised (Wd env.w) (UInt64.ofNat o)).toNat ≤ 1 := by rw [h1]; split <;> simp
      rw [u_add (by rw [u_ofNat (by omega)]; change _ + (ArxC.advised (Wd env.w) (UInt64.ofNat o)).toNat < _; omega),
        u_ofNat (by omega), u_ofNat (by rw [hadv]; split <;> omega), hadv]
      change _ + (ArxC.advised (Wd env.w) (UInt64.ofNat o)).toNat = _
      rw [h1]
    have hV : (if ArxC.opFast (H := Model env) lo nv (UInt64.ofNat o) (UInt64.ofNat (advAt (decode env.w).ops o)) = true then
          ArxC.opTermV (H := Model env) (finS env t0 ρ lo) tb lo nv RB Z cw (UInt64.ofNat o) (UInt64.ofNat (advAt (decode env.w).ops o))
        else ArxC.opTerm (H := Model env) (finS env t0 ρ lo) tb lo nv RB cw (UInt64.ofNat o) (UInt64.ofNat (advAt (decode env.w).ops o)) : Model env) =
        ArxC.opTerm (H := Model env) (finS env t0 ρ lo) tb lo nv RB cw (UInt64.ofNat o) (UInt64.ofNat (advAt (decode env.w).ops o)) := by
      split
      · rename_i hf
        have hW := wdOf_pos env.w hok
        have hNw : (ArxC.nOps (Wd env.w)).toNat * wdOf env.w ≤ 2 ^ 24 * 64 := Nat.mul_le_mul (by omega) hW.2
        have hlF : (finS env t0 ρ lo).s.length = t0.s.length + (ArxC.nOps (Wd env.w)).toNat * wdOf env.w := by simp [finS]
        have huo : (UInt64.ofNat o).toNat = o := u_ofNat (by omega)
        have hua : (UInt64.ofNat (advAt (decode env.w).ops o)).toNat = advAt (decode env.w).ops o := u_ofNat (by omega)
        have hZF := hZ.app ((List.range ((ArxC.nOps (Wd env.w)).toNat * wdOf env.w)).map (tab env (xSlot ρ lo.toNat)))
        have hoW : o * wdOf env.w ≤ (ArxC.nOps (Wd env.w)).toNat * wdOf env.w := Nat.mul_le_mul_right _ (by omega)
        exact ArxCVec.opTermV_eq env (finS env t0 ρ lo) tb lo nv RB Z (UInt64.ofNat o) (UInt64.ofNat (advAt (decode env.w).ops o))
          hnv hlo (by rw [hlF]; have := hrb.le; omega) (by rw [hlF]; have := hZ.le; omega) hZF.get
          (by rw [hlF, huo, hRB]; omega) (by rw [hlF]; omega) (nAdv_small env.w hok)
          (by rw [huo]; change (ArxC.nIn (Wd env.w)).toNat + o < _; omega) (by rw [hua, huo]; exact hA) hW cw
          (by rw [hlF]; omega) ((wfacts env.w hok).2.2.2.2.2.2.1 o hoN) hf
      · rfl
    have hacc : (if ArxC.advised (Model env) (UInt64.ofNat o) == 0 then (sumTo (opTermS env t0 lo ρ base γ sk kv1) o : Model env)
        else ArxC.Ops.add (H := Model env) (sumTo (opTermS env t0 lo ρ base γ sk kv1) o)
          (ArxC.Ops.mul (H := Model env) (ArxC.Ops.eqIdx (H := Model env) (finS env t0 ρ lo) sk kv1 (UInt64.ofNat (advAt (decode env.w).ops o) >>> 1))
            (if ArxC.opFast (H := Model env) lo nv (UInt64.ofNat o) (UInt64.ofNat (advAt (decode env.w).ops o)) = true then
              ArxC.opTermV (H := Model env) (finS env t0 ρ lo) tb lo nv RB Z cw (UInt64.ofNat o) (UInt64.ofNat (advAt (decode env.w).ops o))
            else ArxC.opTerm (H := Model env) (finS env t0 ρ lo) tb lo nv RB cw (UInt64.ofNat o)
              (UInt64.ofNat (advAt (decode env.w).ops o))))) =
        sumTo (opTermS env t0 lo ρ base γ sk kv1) (o + 1) := by
      show _ = add (sumTo (opTermS env t0 lo ρ base γ sk kv1) o) (opTermS env t0 lo ρ base γ sk kv1 o)
      unfold opTermS
      rw [decode_getD env.w o hoN]
      by_cases ha : (opAt env.w o).advised = true
      · have hb : (ArxC.advised (Model env) (UInt64.ofNat o) == 0) = false := by
          rw [beq_eq_false_iff_ne]; intro h; have := congrArg UInt64.toNat h
          change (ArxC.advised (Wd env.w) (UInt64.ofNat o)).toNat = 0 at this
          rw [h1, if_pos ha] at this; omega
        rw [hb, if_pos ha]
        simp only [Bool.false_eq_true, ite_false]
        rw [hV, opTerm_eq env hok t0 tb lo nv RB cw hRB hlen ρ hrb hnv base γ hcw htw hoN ha, eqIdx_m]
        rw [vec_prefix _ _ _ _ hsk]
        congr 3
        rw [UInt64.toNat_shiftRight, u_ofNat (by omega), show (1 : UInt64).toNat % 64 = 1 from rfl, Nat.shiftRight_eq_div_pow, Nat.pow_one]
      · have hb : (ArxC.advised (Model env) (UInt64.ofNat o) == 0) = true := by
          rw [beq_iff_eq]; apply UInt64.toNat_inj.1
          change (ArxC.advised (Wd env.w) (UInt64.ofNat o)).toNat = 0
          rw [h1, if_neg ha]
        rw [hb, if_neg ha]
        simp only [ite_true]
        rw [add_zero]
    rw [hacc, hnext, hanext]
    exact ih (o + 1) (by omega) (by omega)

include hok hRB hlen hrb hnv hZ hlo hcw htw in
/-- **`runSum` after `regsFrom` is `ArxCSlots.runF`** of the decoded program over the slot
`xSlot ρ lo` (`ρ` laid out as `eq(ρ, ·)` from `tb`), at the constraint point `s` (the `kv1` entries
from `sk`), with the side tables at `cw`. -/
theorem runSum_run (sk kv1 : UInt64) (hsk : sk.toNat + kv1.toNat ≤ t0.s.length) :
    (ArxC.runSum (H := Model env) (finS env t0 ρ lo) tb lo nv RB Z cw sk kv1 : E) =
      runF (decode env.w) (posN env.w) base γ (vec t0.s sk.toNat kv1.toNat) (xSlot ρ lo.toNat) := by
  obtain ⟨hn, hN, hQ, _, _, _, _, houts⟩ := wfacts env.w hok
  obtain ⟨_, hwf, hin, _, hout⟩ := wordsOk_sound env.w hok
  have hW := wdOf_pos env.w hok
  have hA := nAdv_eq env.w hok
  have hAle : (decode env.w).adviceWords ≤ (ArxC.nOps (Wd env.w)).toNat := by
    rw [← advAt_length, decode_length]
    unfold advAt
    exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_take]; exact Nat.min_le_left _ _)
  have h0 : (ArxC.opsSum (H := Model env) (finS env t0 ρ lo) tb lo nv RB Z cw sk kv1 0 0 ArxC.zero : E) =
      sumTo (opTermS env t0 lo ρ base γ sk kv1) (ArxC.nOps (Wd env.w)).toNat :=
    opsSum_eq env hok t0 tb lo nv RB Z cw hRB hlen ρ hrb hnv hZ hlo base γ hcw htw sk kv1 hsk (ArxC.nOps (Wd env.w)).toNat 0
      (by omega) (by omega)
  have hNw : (ArxC.nOps (Wd env.w)).toNat * wdOf env.w ≤ 2 ^ 24 * 64 := Nat.mul_le_mul (by omega) hW.2
  have hlF : (finS env t0 ρ lo).s.length = t0.s.length + (ArxC.nOps (Wd env.w)).toNat * wdOf env.w := by simp [finS]
  have hZF := hZ.app ((List.range ((ArxC.nOps (Wd env.w)).toNat * wdOf env.w)).map (tab env (xSlot ρ lo.toNat)))
  unfold ArxC.runSum runF fSum
  rw [add_def, h0]
  have hdl := decode_length env.w
  rw [hdl]
  congr 1
  rw [sum_eq, show (ArxC.nOut (Model env)).toNat = (decode env.w).outputs.length from hout.symm]
  refine sumTo_congr _ fun q hq => ?_
  have hq' : q < 2 ^ 24 := by
    rw [hout] at hq; omega
  have hoq := houts q (by simpa [decode] using hq)
  have hoq' : (ArxC.outReg (Wd env.w) (UInt64.ofNat q)).toNat < (decode env.w).inputs + (ArxC.nOps (Wd env.w)).toNat := by
    have := UInt64.lt_iff_toNat_lt.1 hoq
    rw [u_add (by omega)] at this
    rw [hin]; exact this
  have hOV := ArxCVec.outV_eq env (finS env t0 ρ lo) tb lo nv RB Z (ArxC.nOps (Model env)) hnv hlo
    (by rw [hlF]; have := hrb.le; omega) (by rw [hlF]; have := hZ.le; omega) hZF.get (by rw [hlF, hRB]; exact Nat.le_refl _)
    (by rw [hlF]; omega) (nAdv_small env.w hok) (by change (ArxC.nIn (Wd env.w)).toNat + (ArxC.nOps (Wd env.w)).toNat < _; omega)
    hW cw (by rw [hlF]; omega) ((ArxC.nAdv (Model env) + UInt64.ofNat q) &&& 1)
    (ArxC.nIn (Model env) + ArxC.nAdv (Model env) + UInt64.ofNat q) (ArxC.outReg (Model env) (UInt64.ofNat q))
    (by rw [UInt64.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide))
    (by
      have h3 : (ArxC.nIn (Model env) + ArxC.nAdv (Model env) + UInt64.ofNat q).toNat =
          (decode env.w).inputs + (decode env.w).adviceWords + q := by
        change (ArxC.nIn (Wd env.w) + ArxC.nAdv (Wd env.w) + UInt64.ofNat q).toNat = _
        rw [u_add (by rw [u_add (by rw [hA]; omega), hA, u_ofNat (by omega)]; omega), u_add (by rw [hA]; omega), hA,
          u_ofNat (by omega), hin]
      rw [h3]; omega)
    (by change (ArxC.outReg (Wd env.w) (UInt64.ofNat q)).toNat < (ArxC.nIn (Wd env.w)).toNat + (ArxC.nOps (Wd env.w)).toNat
        rw [← hin]; exact hoq')
  dsimp only at hOV ⊢
  rw [hOV]
  simp only [nOut_m, nAdv_m, nIn_m, outReg_m, wOf_m]
  have hk : ArxC.nAdv (Wd env.w) + UInt64.ofNat q = UInt64.ofNat ((decode env.w).adviceWords + q) := by
    apply UInt64.toNat_inj.1
    rw [u_add (by rw [hA, u_ofNat (by omega)]; omega), hA, u_ofNat (by omega), u_ofNat (by omega)]
  have hk2 : ArxC.nIn (Wd env.w) + ArxC.nAdv (Wd env.w) + UInt64.ofNat q =
      UInt64.ofNat ((decode env.w).inputs + (decode env.w).adviceWords + q) := by
    apply UInt64.toNat_inj.1
    rw [u_add (by rw [u_add (by rw [hA]; omega), hA, u_ofNat (by omega)]; omega), u_add (by rw [hA]; omega), hA,
      u_ofNat (by omega), u_ofNat (by omega), hin]
  simp only [mul_def, eqIdx_m, hk, hk2]
  rw [vec_prefix _ _ _ _ hsk, sum_eq]
  have hj : (UInt64.ofNat ((decode env.w).adviceWords + q) &&& 1).toNat = ((decode env.w).adviceWords + q) % 2 := by
    rw [UInt64.toNat_and, u_ofNat (by omega), show (1 : UInt64).toNat = 1 from rfl, Nat.and_one_is_mod]
  congr 1
  · rw [UInt64.toNat_shiftRight, u_ofNat (by omega), show (1 : UInt64).toNat % 64 = 1 from rfl,
      Nat.shiftRight_eq_div_pow, Nat.pow_one]
  · unfold kSum
    refine sumTo_congr _ fun b hb => ?_
    change b < wdOf env.w at hb
    rw [tw_eq env hok t0 cw base γ hlen hcw htw _ 2 _ (by decide) (by rw [hj]; omega) b hb, hj,
      rbitU env hok t0 tb lo nv RB hRB hlen ρ hrb hnv _ hoq' b hb, xAt_app env t0 _ tb lo nv _ (by omega) ρ hrb (by omega)]
    have hgo : (decode env.w).outputs.getD q 0 = (ArxC.outReg (Wd env.w) (UInt64.ofNat q)).toNat := by
      simp [decode, List.getD_eq_getElem?_getD, show q < (ArxC.nOut (Wd env.w)).toNat by simpa [decode] using hq]
    simp only [runOut, hgo, sideC, sel3, tri, show ((2 : UInt64).toNat = 0) = False by decide,
      show ((2 : UInt64).toNat = 1) = False by decide, show (1 = 0) = False by decide, show (2 = 0) = False by decide,
      show (2 = 1) = False by decide, ite_true, ite_false, add_def, mul_def, show (2 : UInt64).toNat = 2 from rfl]
    unfold posN
    field_alg

theorem xSlot_sum (ρ : List E) (lo P : Nat) :
    xSlot ρ lo P = sumTo (fun j => mul (eqTab ρ j) (if P = lo + j then one else zero)) (2 ^ ρ.length) := by
  unfold xSlot
  by_cases hl : lo ≤ P
  · rw [sumTo_congr (g := fun j => mul (eqTab ρ j) (if P - lo = j then one else zero)) _ fun j _ => by
      congr 2; apply propext; omega, sumTo_delta]
    by_cases h : P - lo < 2 ^ ρ.length
    · rw [if_pos ⟨hl, by omega⟩, if_pos h]
    · rw [if_neg (by omega), if_neg h]
  · rw [if_neg (by omega)]
    exact (sumTo_eq_zero _ fun j _ => by rw [if_neg (by omega), mul_zero]).symm

include hok hRB hlen hrb hnv hZ hlo hcw htw in
/-- **The slot weight run equals the weights at `ρ`**: for a statement the compiled `wordsOk`
accepts, the positions check's weight `runSum` after `regsFrom` over the sub-slot at `lo` with
`nv` variables is `Σ_{pos < 2^nv} eq(ρ, pos) Wt(lo + pos)`, `Wt` the slot weight of
`ArxCSlots` for the decoded program at the receiver's slot positions, the bit weights `base`
and `γ` of the side tables at `cw`, and the constraint point `s` (the `kv1` entries from `sk`).
Hypotheses: the scratch list's layout (the table of `eq(ρ, ·)` at `tb`, `w` zeros at `Z`, `s` and
the side tables below its end, which `ArxC.receive` pushes before the call and
`ArxCPosTail.pos_tail` discharges), `nv ≤ 40`, `lo < 2^42`. -/
theorem runSum_eq (sk kv1 : UInt64) (hsk : sk.toNat + kv1.toNat ≤ t0.s.length) :
    (ArxC.runSum (H := Model env) (ArxC.regsFrom (H := Model env) t0 tb lo nv RB Z 0 0) tb lo nv RB Z cw sk kv1 : E) =
      sumTo (fun pos => mul (eqTab ρ pos)
        (Wt (decode env.w) (posN env.w) base γ (vec t0.s sk.toNat kv1.toNat) (lo.toNat + pos))) (2 ^ nv.toNat) := by
  obtain ⟨_, hwf, _⟩ := wordsOk_sound env.w hok
  rw [regsFrom_eq env hok t0 tb lo nv RB Z hRB hlen ρ hrb hZ hnv hlo]
  have h := runSum_run env hok t0 tb lo nv RB Z cw hRB hlen ρ hrb hnv hZ hlo base γ hcw htw sk kv1 hsk
  unfold finS at h
  rw [h]
  have hlen' : ρ.length = nv.toNat := hrb.len
  have hX : xSlot ρ lo.toNat = fun P =>
      sumTo (fun j => mul (eqTab ρ j) (if P = lo.toNat + j then one else zero)) (2 ^ nv.toNat) := by
    funext P; rw [xSlot_sum, hlen']
  rw [hX, runF_sum]
  exact sumTo_congr _ fun j _ => by rw [Wt_eq _ _ _ _ _ hwf]

end sums

#assert_std_axioms wfacts opAt_advised advSum nAdv_eq one_shl xAt_eq ofNat_add ofNat_sub1 testBit_eq linFold_range
  carry_eq sbit_eq opBit_eq vec_prefix rbit_eq regsFrom_eq rbit_fin abit_fin tw_eq rbitU carry_fin opTerm_eq
  opsSum_eq runSum_run xSlot_sum runSum_eq

end Dsig.Verifier.ArxCSlotsRun
