import Dsig.Compiler.SlabCircuit
import Dsig.Certs.RankedReasonsZk

/-! # `Dsig.Certs.RankedReasonsSlabEmit` — Verified `SlabCircuit` (`SLBC` v1) Emitters for `RankedReasonsZk`

Emits unified Law-#1 `SlabCircuit` (`SLBC` v1) circuits directly from Lean 4 for BOTH:
1. **2-Valued Gelfond–Lifschitz Stable Equilibria (`emitGlSlabCircuit`)**:
   - $O(|R|)$ rule pass checking closure (`fires → m[concl]`) and strict rank descent (`Ltu64`,
     2 `SlabAndRow`s per positive literal, zero prime-field wraparound);
   - Write-once `.witnessSlice` `SelfShout` rule-summary arena packing `(concl, validSupport)`;
   - $O(N)$ support queries verifying every `m[a] = 1` atom cites a valid supporting rule.
2. **3-Valued Van Gelder–Ross–Schlipf Well-Founded Fixpoints (`emitWfsSlabCircuit`)**:
   - $O(|R|)$ rule pass checking lower closure (`T(u, t) ⊆ t`), lex-decreasing `(stage, rankT)` +
     strict `stage` true-support (`validT`), strict `rankU` possible-support (`validU`), and
     universal `WFS-DualRank` stage blocker (`Leq64`) whenever `u[concl] = 0`;
   - Write-once `.witnessSlice` `SelfShout` rule-summary arena packing `(concl, validT, validU)`;
   - $O(N)$ support queries for both `t` and `u`.

Main verified theorems:
* `emitGlSlabCircuit_wf` & `emitWfsSlabCircuit_wf`: `SlabCircuit.WF`;
* `glSlabCircuit_sat_iff_isGlEquilibrium`: exact `↔` soundness & completeness with `IsGlEquilibrium`;
* `wfsSlabCircuit_sat_iff_wfStatus`: exact `↔` soundness & completeness with `wfStatusOf (wfPair P)`.
-/

namespace Dsig.Certs.RankedReasonsSlabEmit

open Dsig.Compiler.SlabCircuit
open Dsig.Certs.RankedReasonsZk

set_option autoImplicit false
attribute [local instance high] instBEqOfDecidableEq

/-! ## 1. `SlabLin` / `SlabAndRow` / `ShoutReadRow` Algebraic & Congruence Lemmas -/

private theorem list_all_congr {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem x hy)]

private theorem foldl_xor_acc (w : Nat → BitVec 64) :
    ∀ (ts : List (Nat × SlabShiftOp)) (acc : BitVec 64),
      ts.foldl (fun a t => a ^^^ t.2.eval (w t.1)) acc =
        acc ^^^ ts.foldl (fun a t => a ^^^ t.2.eval (w t.1)) 0#64
  | [], acc => by simp
  | t :: ts, acc => by
    simp only [List.foldl_cons, BitVec.zero_xor]
    rw [foldl_xor_acc w ts (acc ^^^ t.2.eval (w t.1)), foldl_xor_acc w ts (t.2.eval (w t.1)),
      BitVec.xor_assoc]

@[simp] private theorem slabLin_eval_zero (w : Nat → BitVec 64) : SlabLin.zero.eval w = 0#64 := rfl
@[simp] private theorem slabLin_eval_const (c : BitVec 64) (w : Nat → BitVec 64) :
    (SlabLin.const c).eval w = c := rfl
@[simp] private theorem slabLin_eval_word (idx : Nat) (w : Nat → BitVec 64) :
    (SlabLin.word idx).eval w = w idx := by simp [SlabLin.word, SlabLin.eval, SlabShiftOp.eval]
@[simp] private theorem slabLin_eval_shift (idx : Nat) (op : SlabShiftOp) (w : Nat → BitVec 64) :
    (SlabLin.shift idx op).eval w = op.eval (w idx) := by simp [SlabLin.shift, SlabLin.eval]

private theorem slabLin_eval_xor (x y : SlabLin) (w : Nat → BitVec 64) :
    (x.xor y).eval w = x.eval w ^^^ y.eval w := by
  simp only [SlabLin.xor, SlabLin.eval, List.foldl_append]
  rw [foldl_xor_acc w x.terms (x.constWord ^^^ y.constWord),
    foldl_xor_acc w x.terms x.constWord,
    foldl_xor_acc w y.terms (x.constWord ^^^ y.constWord ^^^ _),
    foldl_xor_acc w y.terms y.constWord]
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_xor]
  cases x.constWord.getLsbD i <;> cases y.constWord.getLsbD i <;>
    cases (x.terms.foldl (fun a t => a ^^^ t.2.eval (w t.1)) 0#64).getLsbD i <;>
    cases (y.terms.foldl (fun a t => a ^^^ t.2.eval (w t.1)) 0#64).getLsbD i <;> rfl

private theorem bitvec_xor_eq_zero_iff (a b : BitVec 64) : a ^^^ b = 0#64 ↔ a = b := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    have hi := congrArg (fun v => v.getLsbD i) h
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hi
    cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp [ha, hb] at hi ⊢
  · intro h; subst h; exact BitVec.xor_self

private theorem slabAndRow_sat_iff (row : SlabAndRow) (w : Nat → BitVec 64) :
    row.Sat w ↔ (row.a.eval w &&& row.b.eval w) = row.c.eval w :=
  bitvec_xor_eq_zero_iff _ _

private theorem slabAndRow_sat_eqLin_iff (lhs rhs : SlabLin) (w : Nat → BitVec 64) :
    (SlabAndRow.eqLin lhs rhs).Sat w ↔ lhs.eval w = rhs.eval w := by
  rw [slabAndRow_sat_iff]
  simp only [SlabAndRow.eqLin, slabLin_eval_zero, BitVec.zero_and, slabLin_eval_xor]
  constructor
  · intro h; exact (bitvec_xor_eq_zero_iff _ _).mp h.symm
  · intro h; exact ((bitvec_xor_eq_zero_iff _ _).mpr h).symm

private theorem slabLin_bounded_zero (n : Nat) : SlabLin.zero.Bounded n := fun _ h => nomatch h
private theorem slabLin_bounded_const (n : Nat) (c : BitVec 64) : (SlabLin.const c).Bounded n :=
  fun _ h => nomatch h
private theorem slabLin_bounded_word {n idx : Nat} (h : idx < n) : (SlabLin.word idx).Bounded n := by
  intro t ht; simp [SlabLin.word] at ht; subst ht; exact h
private theorem slabLin_bounded_shift {n idx : Nat} (op : SlabShiftOp) (h : idx < n) :
    (SlabLin.shift idx op).Bounded n := by
  intro t ht; simp [SlabLin.shift] at ht; subst ht; exact h
private theorem slabLin_bounded_xor {n : Nat} {x y : SlabLin}
    (hx : x.Bounded n) (hy : y.Bounded n) : (x.xor y).Bounded n := by
  intro t ht; simp only [SlabLin.xor, List.mem_append] at ht
  rcases ht with ht | ht; exact hx t ht; exact hy t ht
private theorem slabAndRow_bounded_eqLin {n : Nat} {lhs rhs : SlabLin}
    (hl : lhs.Bounded n) (hr : rhs.Bounded n) : (SlabAndRow.eqLin lhs rhs).Bounded n :=
  ⟨slabLin_bounded_zero n, slabLin_bounded_zero n, slabLin_bounded_xor hl hr⟩

private theorem slabLin_bounded_mono {m n : Nat} (hmn : m ≤ n) {lin : SlabLin} (hb : lin.Bounded m) :
    lin.Bounded n := fun t ht => Nat.lt_of_lt_of_le (hb t ht) hmn
private theorem slabAndRow_bounded_mono {m n : Nat} (hmn : m ≤ n) {row : SlabAndRow}
    (hb : row.Bounded m) : row.Bounded n :=
  ⟨slabLin_bounded_mono hmn hb.1, slabLin_bounded_mono hmn hb.2.1, slabLin_bounded_mono hmn hb.2.2⟩
private theorem shoutReadRow_bounded_mono {m n nt : Nat} (hmn : m ≤ n) {rd : ShoutReadRow}
    (hb : rd.Bounded m nt) : rd.Bounded n nt :=
  ⟨hb.1, slabLin_bounded_mono hmn hb.2.1, fun v hv => slabLin_bounded_mono hmn (hb.2.2 v hv)⟩

private theorem slabLin_eval_congr {n : Nat} {lin : SlabLin} (hb : lin.Bounded n)
    {w1 w2 : Nat → BitVec 64} (heq : ∀ k < n, w1 k = w2 k) :
    lin.eval w1 = lin.eval w2 := by
  unfold SlabLin.eval
  suffices ∀ (ts : List (Nat × SlabShiftOp)) (acc : BitVec 64),
      (∀ t ∈ ts, t.1 < n) →
      ts.foldl (fun a t => a ^^^ t.2.eval (w1 t.1)) acc =
        ts.foldl (fun a t => a ^^^ t.2.eval (w2 t.1)) acc from
    this lin.terms lin.constWord hb
  intro ts
  induction ts with
  | nil => intro _ _; rfl
  | cons t ts ih =>
    intro acc hts
    simp only [List.foldl_cons]
    rw [heq t.1 (hts t List.mem_cons_self)]
    exact ih _ (fun u hu => hts u (List.mem_cons_of_mem t hu))

private theorem slabAndRow_sat_congr {n : Nat} {row : SlabAndRow} (hb : row.Bounded n)
    {w1 w2 : Nat → BitVec 64} (heq : ∀ k < n, w1 k = w2 k) :
    row.Sat w1 ↔ row.Sat w2 := by
  simp only [SlabAndRow.Sat, slabLin_eval_congr hb.1 heq, slabLin_eval_congr hb.2.1 heq,
    slabLin_eval_congr hb.2.2 heq]

private theorem shoutReadRow_sat_congr {n : Nat} {tables : List ShoutTableDecl}
    (hTWf : ∀ t ∈ tables, t.WF n)
    {rd : ShoutReadRow} (hb : rd.Bounded n tables.length)
    {w1 w2 : Nat → BitVec 64} (heq : ∀ k < n, w1 k = w2 k) :
    rd.Sat tables w1 ↔ rd.Sat tables w2 := by
  have hAddr : rd.addr.eval w1 = rd.addr.eval w2 := slabLin_eval_congr hb.2.1 heq
  have hVal : ∀ (j : Nat) (hj : j < rd.vals.length),
      (rd.vals[j]'hj).eval w1 = (rd.vals[j]'hj).eval w2 := fun j hj =>
    slabLin_eval_congr (hb.2.2 (rd.vals[j]'hj) (List.getElem_mem hj)) heq
  have hEntry : ∀ decl, tables[rd.tableId]? = some decl → ∀ idx j,
      idx < 2 ^ decl.addrBits → j < decl.tupleWords →
      decl.entryWord w1 idx j = decl.entryWord w2 idx j := by
    intro decl hGet idx j hIdx hJ
    have hWf := hTWf decl (List.mem_of_getElem? hGet)
    cases hSrc : decl.source with
    | publicTable rows => simp [ShoutTableDecl.entryWord, hSrc]
    | witnessSlice off =>
      simp only [ShoutTableDecl.WF, hSrc] at hWf
      have hProd : idx * decl.tupleWords + j < (2 ^ decl.addrBits) * decl.tupleWords := by
        have h1 : (idx + 1) * decl.tupleWords ≤ (2 ^ decl.addrBits) * decl.tupleWords :=
          Nat.mul_le_mul_right decl.tupleWords hIdx
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      simp only [ShoutTableDecl.entryWord, hSrc]
      exact heq (off + idx * decl.tupleWords + j) (by omega)
  constructor
  · rintro ⟨decl, hGet, hLen, hLt, hVals⟩
    refine ⟨decl, hGet, hLen, by rw [← hAddr]; exact hLt, fun j hj => ?_⟩
    rw [← hVal j hj, ← hAddr, ← hEntry decl hGet _ j hLt (by omega)]
    exact hVals j hj
  · rintro ⟨decl, hGet, hLen, hLt, hVals⟩
    refine ⟨decl, hGet, hLen, by rw [hAddr]; exact hLt, fun j hj => ?_⟩
    rw [hVal j hj, hAddr, hEntry decl hGet _ j hLt (by omega)]
    exact hVals j hj

private def setW (w : Nat → BitVec 64) (idx : Nat) (v : BitVec 64) : Nat → BitVec 64 :=
  fun k => if k = idx then v else w k

private theorem setW_self (w : Nat → BitVec 64) (idx : Nat) (v : BitVec 64) :
    setW w idx v idx = v := by simp [setW]

private theorem setW_lt (w : Nat → BitVec 64) {idx k : Nat} (v : BitVec 64) (h : k < idx) :
    setW w idx v k = w k := by simp [setW, show k ≠ idx by omega]

/-! ## 2. 64-Bit BitVec Helpers (`bit0ToMask`, `or`, `bool`, `packGl`/`packWfs` XOR equivalence) -/

private theorem bv_bool_of_and_not1 {x : Word64} (h : (x &&& ~~~1#64) = 0#64) :
    x = 0#64 ∨ x = 1#64 := by
  have hGe1 : ∀ i, 1 ≤ i → i < 64 → x.getLsbD i = false := by
    intro i hi h64
    have hbi := congrArg (fun v => v.getLsbD i) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, h64, decide_true,
      Bool.true_and] at hbi
    have h1i : (1#64 : Word64).getLsbD i = false := by
      rw [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : 1 / 2 ^ i = 0 :=
        Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (show 1 < 2 ^ 1 by decide)
          (Nat.pow_le_pow_right (by decide) hi))
      simp [h64, hdiv]
    simp [h1i] at hbi
    exact hbi
  cases h0 : x.getLsbD 0
  · left
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    cases i with
    | zero => simpa using h0
    | succ j => simpa using hGe1 (j + 1) (by omega) hi
  · right
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    cases i with
    | zero => simpa using h0
    | succ j =>
      have h1 : (1#64 : Word64).getLsbD (j + 1) = false := by
        rw [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
        have hdiv : 1 / 2 ^ (j + 1) = 0 :=
          Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (show 1 < 2 ^ 1 by decide)
            (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [hi, hdiv]
      rw [hGe1 (j + 1) (by omega) hi, h1]

private theorem bv_bool_and_not1 (b : Bool) :
    ((if b then 1#64 else 0#64) &&& ~~~1#64) = 0#64 := by
  cases b <;> decide

private theorem bv_bit0_mask_sound {bit mask : Word64}
    (hb : bit = 0#64 ∨ bit = 1#64)
    (h : ((bit <<< 1) &&& (mask <<< 1)) ^^^ ((mask ^^^ bit) <<< 1) ^^^ (mask ^^^ bit) = 0#64) :
    mask = if bit = 1#64 then BitVec.allOnes 64 else 0#64 := by
  have hbit : ∀ i, i < 64 →
      (((bit <<< 1).getLsbD i && (mask <<< 1).getLsbD i) ^^
        ((mask ^^^ bit) <<< 1).getLsbD i ^^ (mask ^^^ bit).getLsbD i) = false := by
    intro i _
    have h0 := congrArg (fun v => v.getLsbD i) h
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero] at h0 ⊢
    exact h0
  rcases hb with rfl | rfl
  · simp only [show (0#64 : Word64) ≠ 1#64 by decide, ↓reduceIte]
    have hAll : ∀ i, i < 64 → mask.getLsbD i = false := by
      intro i
      induction i with
      | zero =>
        intro _; have h0 := hbit 0 (by decide)
        simpa [BitVec.getLsbD_shiftLeft] using h0
      | succ j ih =>
        intro hj
        have hj' := ih (by omega)
        have h1 := hbit (j + 1) hj
        simp only [BitVec.getLsbD_shiftLeft, hj, decide_true, Bool.true_and,
          show ¬ (j + 1 < 1) by omega, decide_false, Bool.not_false, Nat.add_sub_cancel,
          BitVec.getLsbD_xor, BitVec.getLsbD_zero, Bool.xor_false, Bool.false_and,
          Bool.false_xor, hj'] at h1
        exact h1
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hAll i hi]
  · simp only [↓reduceIte]
    have hAll : ∀ i, i < 64 → mask.getLsbD i = true := by
      intro i
      induction i with
      | zero =>
        intro _; have h0 := hbit 0 (by decide)
        simp only [BitVec.getLsbD_shiftLeft, show (0 : Nat) < 64 by decide, decide_true,
          Bool.true_and, show (0 : Nat) < 1 by decide, Bool.not_true, Bool.false_and,
          Bool.false_xor, BitVec.getLsbD_xor, show (1#64 : Word64).getLsbD 0 = true by decide] at h0
        cases hm : mask.getLsbD 0
        · rw [hm] at h0; cases h0
        · rfl
      | succ j ih =>
        intro hj
        have hj' := ih (by omega)
        have h1 := hbit (j + 1) hj
        simp only [BitVec.getLsbD_shiftLeft, hj, decide_true, Bool.true_and,
          show ¬ (j + 1 < 1) by omega, decide_false, Bool.not_false, Nat.add_sub_cancel,
          BitVec.getLsbD_xor, hj'] at h1
        have h1j1 : (1#64 : Word64).getLsbD (j + 1) = false := by
          rw [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : 1 / 2 ^ (j + 1) = 0 :=
            Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (show 1 < 2 ^ 1 by decide)
              (Nat.pow_le_pow_right (by decide) (by omega)))
          simp [hj, hdiv]
        rw [h1j1, Bool.xor_false] at h1
        cases h1j : (1#64 : Word64).getLsbD j <;> cases hm : mask.getLsbD (j + 1) <;>
          simp [h1j, hm] at h1 ⊢
    apply BitVec.eq_of_getLsbD_eq; intro i hi; rw [hAll i hi, BitVec.getLsbD_allOnes]; simp [hi]

private theorem bv_bit0_mask_complete (b : Bool) :
    let bit : Word64 := if b then 1#64 else 0#64
    let mask : Word64 := if b then BitVec.allOnes 64 else 0#64
    ((bit <<< 1) &&& (mask <<< 1)) ^^^ ((mask ^^^ bit) <<< 1) ^^^ (mask ^^^ bit) = 0#64 := by
  cases b <;> decide

private theorem bv_or_from_and (a b dst : Word64)
    (h : (a &&& b) ^^^ (dst ^^^ a ^^^ b) = 0#64) : dst = a ||| b := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  have hi := congrArg (fun v => v.getLsbD i) h
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero, BitVec.getLsbD_or] at hi ⊢
  revert hi
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases dst.getLsbD i <;> decide

private theorem bv_or_and_eq (a b : Word64) :
    (a &&& b) ^^^ ((a ||| b) ^^^ a ^^^ b) = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero]
  cases a.getLsbD i <;> cases b.getLsbD i <;> rfl

private theorem packGlRuleSummary_eq_xor (concl : AtomId) (valid : Bool) :
    packGlRuleSummary concl valid =
      BitVec.ofNat 64 concl.toNat ^^^ ((if valid then 1#64 else 0#64) <<< 32) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  cases valid
  · simp [packGlRuleSummary]
  · simp only [packGlRuleSummary, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_xor,
      BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
    by_cases h32 : i < 32
    · simp [h32]
    · have hC0 : (BitVec.ofNat 64 concl.toNat).getLsbD i = false := by
        rw [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
        have hdiv : concl.toNat / 2 ^ i = 0 :=
          Nat.div_eq_of_lt (Nat.lt_of_lt_of_le concl.toBitVec.isLt
            (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [hi, hdiv]
      simp [hC0]

private theorem packWfsRuleSummary_eq_xor (concl : AtomId) (vt vu : Bool) :
    packWfsRuleSummary concl vt vu =
      BitVec.ofNat 64 concl.toNat ^^^
        (((if vt then 1#64 else 0#64) <<< 32) ^^^ ((if vu then 1#64 else 0#64) <<< 33)) := by
  have hC0 : ∀ i, 32 ≤ i → i < 64 → (BitVec.ofNat 64 concl.toNat).getLsbD i = false := by
    intro i h32 hi
    rw [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : concl.toNat / 2 ^ i = 0 :=
      Nat.div_eq_of_lt (Nat.lt_of_lt_of_le concl.toBitVec.isLt
        (Nat.pow_le_pow_right (by decide) h32))
    simp [hi, hdiv]
  have hS32 : ∀ i, i < 64 → (1#64 <<< 32 : Word64).getLsbD i = decide (i = 32) := by
    intro i hi; rw [BitVec.getLsbD_shiftLeft]
    by_cases hlt : i < 32
    · simp [hi, hlt, show i ≠ 32 by omega]
    · by_cases heq : i = 32
      · subst heq; decide
      · have hdiv : 1 / 2 ^ (i - 32) = 0 :=
          Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (show 1 < 2 ^ 1 by decide)
            (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [hi, hlt, heq, BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq, hdiv]
  have hS33 : ∀ i, i < 64 → (1#64 <<< 33 : Word64).getLsbD i = decide (i = 33) := by
    intro i hi; rw [BitVec.getLsbD_shiftLeft]
    by_cases hlt : i < 33
    · simp [hi, hlt, show i ≠ 33 by omega]
    · by_cases heq : i = 33
      · subst heq; decide
      · have hdiv : 1 / 2 ^ (i - 33) = 0 :=
          Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (show 1 < 2 ^ 1 by decide)
            (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [hi, hlt, heq, BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq, hdiv]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  cases vt <;> cases vu
  · simp [packWfsRuleSummary]
  all_goals
    simp only [packWfsRuleSummary, Bool.false_eq_true, ↓reduceIte, BitVec.zero_shiftLeft,
      BitVec.or_zero, BitVec.xor_zero, BitVec.zero_xor, BitVec.getLsbD_or, BitVec.getLsbD_xor,
      hS32 i hi, hS33 i hi]
    by_cases h32 : i < 32
    · simp [show i ≠ 32 by omega, show i ≠ 33 by omega]
    · rw [hC0 i (by omega) hi]
      by_cases h32e : i = 32
      · subst h32e; decide
      · by_cases h33e : i = 33
        · subst h33e; decide
        · simp [h32e, h33e]

/-! ## 3. Monadic `SlabBuild` Builder & Verified 64-Bit Ranking / Comparison Gadgets -/

/-- Incremental builder accumulating `SlabAndRow` and `ShoutReadRow` constraints. -/
structure SlabBuild where
  nextWord : Nat
  revAndRows : List SlabAndRow := []
  revShoutReads : List ShoutReadRow := []
  deriving Repr

def SlabBuild.Sat (tables : List ShoutTableDecl) (st : SlabBuild) (w : Nat → Word64) : Prop :=
  (∀ r ∈ st.revAndRows, r.Sat w) ∧ (∀ rd ∈ st.revShoutReads, rd.Sat tables w)

def SlabBuild.Bounded (numTables : Nat) (st : SlabBuild) : Prop :=
  (∀ r ∈ st.revAndRows, r.Bounded st.nextWord) ∧
  (∀ rd ∈ st.revShoutReads, rd.Bounded st.nextWord numTables)

structure SlabStep (st1 st2 : SlabBuild) : Prop where
  le_next : st1.nextWord ≤ st2.nextWord
  sub_and : ∀ r ∈ st1.revAndRows, r ∈ st2.revAndRows
  sub_shout : ∀ rd ∈ st1.revShoutReads, rd ∈ st2.revShoutReads

private theorem SlabStep.refl (st : SlabBuild) : SlabStep st st :=
  ⟨Nat.le_refl _, fun _ h => h, fun _ h => h⟩

private theorem SlabStep.trans {s1 s2 s3 : SlabBuild} (h12 : SlabStep s1 s2) (h23 : SlabStep s2 s3) :
    SlabStep s1 s3 :=
  ⟨Nat.le_trans h12.le_next h23.le_next,
   fun r hr => h23.sub_and r (h12.sub_and r hr),
   fun rd hrd => h23.sub_shout rd (h12.sub_shout rd hrd)⟩

private theorem SlabStep.sat {tables : List ShoutTableDecl} {s1 s2 : SlabBuild} (h : SlabStep s1 s2)
    {w : Nat → Word64} (hsat : s2.Sat tables w) : s1.Sat tables w :=
  ⟨fun r hr => hsat.1 r (h.sub_and r hr), fun rd hrd => hsat.2 rd (h.sub_shout rd hrd)⟩

private theorem slabBuild_sat_congr {tables : List ShoutTableDecl} {st : SlabBuild}
    (hTWf : ∀ t ∈ tables, t.WF st.nextWord) (hb : st.Bounded tables.length)
    {w1 w2 : Nat → Word64} (heq : ∀ k < st.nextWord, w1 k = w2 k) :
    st.Sat tables w2 ↔ st.Sat tables w1 :=
  ⟨fun hs => ⟨fun r hr => (slabAndRow_sat_congr (hb.1 r hr) heq).mpr (hs.1 r hr),
      fun rd hrd => (shoutReadRow_sat_congr hTWf (hb.2 rd hrd) heq).mpr (hs.2 rd hrd)⟩,
   fun hs => ⟨fun r hr => (slabAndRow_sat_congr (hb.1 r hr) heq).mp (hs.1 r hr),
      fun rd hrd => (shoutReadRow_sat_congr hTWf (hb.2 rd hrd) heq).mp (hs.2 rd hrd)⟩⟩

private theorem shoutTable_wf_mono {m n : Nat} (h : m ≤ n) {t : ShoutTableDecl} (hwf : t.WF m) :
    t.WF n := by
  refine ⟨hwf.1, ?_⟩
  have h2 := hwf.2
  cases hSrc : t.source with
  | publicTable rows => simpa [hSrc] using h2
  | witnessSlice off => simp only [hSrc] at h2 ⊢; omega

private def pushAnd (row : SlabAndRow) (st : SlabBuild) : SlabBuild :=
  { st with revAndRows := row :: st.revAndRows }

private def pushShout (rd : ShoutReadRow) (st : SlabBuild) : SlabBuild :=
  { st with revShoutReads := rd :: st.revShoutReads }

private theorem pushAnd_step (row : SlabAndRow) (st : SlabBuild) : SlabStep st (pushAnd row st) :=
  ⟨Nat.le_refl _, fun _ h => List.mem_cons_of_mem _ h, fun _ h => h⟩

private theorem pushAnd_bounded {nt : Nat} {row : SlabAndRow} {st : SlabBuild}
    (hb : st.Bounded nt) (hr : row.Bounded st.nextWord) : (pushAnd row st).Bounded nt :=
  ⟨fun r h => by rcases List.mem_cons.mp h with rfl | hm; exact hr; exact hb.1 r hm, hb.2⟩

private theorem alloc_bounded {nt : Nat} {st : SlabBuild} (hb : st.Bounded nt) (k : Nat) :
    ({ st with nextWord := st.nextWord + k } : SlabBuild).Bounded nt :=
  ⟨fun r hr => slabAndRow_bounded_mono (by dsimp only; omega) (hb.1 r hr),
   fun rd hrd => shoutReadRow_bounded_mono (by dsimp only; omega) (hb.2 rd hrd)⟩

private def emitConst (c : Word64) (st : SlabBuild) : Nat × SlabBuild :=
  let out := st.nextWord
  (out, pushAnd (SlabAndRow.eqLin (SlabLin.word out) (SlabLin.const c)) { st with nextWord := out + 1 })

private def emitBit0ToMask (bit : Nat) (st : SlabBuild) : Nat × SlabBuild :=
  let dst := st.nextWord
  let st1 := { st with nextWord := dst + 1 }
  let x := SlabLin.shift bit (.sll 1)
  let y := SlabLin.shift dst (.sll 1)
  let dbs := (SlabLin.shift dst (.sll 1)).xor (SlabLin.shift bit (.sll 1))
  let db := (SlabLin.word dst).xor (SlabLin.word bit)
  (dst, pushAnd ⟨x, y, dbs.xor db⟩ st1)

private def emitAnd (a b : Nat) (st : SlabBuild) : Nat × SlabBuild :=
  let out := st.nextWord
  (out, pushAnd ⟨SlabLin.word a, SlabLin.word b, SlabLin.word out⟩ { st with nextWord := out + 1 })

private def emitOr (a b : Nat) (st : SlabBuild) : Nat × SlabBuild :=
  let out := st.nextWord
  let c := ((SlabLin.word out).xor (SlabLin.word a)).xor (SlabLin.word b)
  (out, pushAnd ⟨SlabLin.word a, SlabLin.word b, c⟩ { st with nextWord := out + 1 })

private def emitAndNot1 (a b : Nat) (st : SlabBuild) : Nat × SlabBuild :=
  let out := st.nextWord
  (out, pushAnd ⟨SlabLin.word a, (SlabLin.word b).xor (SlabLin.const 1#64), SlabLin.word out⟩
    { st with nextWord := out + 1 })

private def emitNotBit (src : Nat) (st : SlabBuild) : Nat × SlabBuild :=
  let out := st.nextWord
  (out, pushAnd (SlabAndRow.eqLin (SlabLin.word out) ((SlabLin.word src).xor (SlabLin.const 1#64)))
    { st with nextWord := out + 1 })

private def emitMaskConst (src : Nat) (mask : Word64) (st : SlabBuild) : Nat × SlabBuild :=
  let out := st.nextWord
  (out, pushAnd ⟨SlabLin.word src, SlabLin.const mask, SlabLin.word out⟩ { st with nextWord := out + 1 })

/-- 2-`SlabAndRow` strict unsigned 64-bit `<` (`a < b`). -/
private def emitLtu64 (a b : Nat) (st : SlabBuild) : Nat × SlabBuild :=
  let c := st.nextWord
  let res := st.nextWord + 1
  let st1 := { st with nextWord := st.nextWord + 2 }
  let x := SlabLin.word a
  let y := SlabLin.word b
  let cs1 := SlabLin.shift c (.sll 1)
  let r1 : SlabAndRow := ⟨x.xor y, y.xor cs1, cs1.xor (SlabLin.word c)⟩
  let r2 : SlabAndRow := SlabAndRow.eqLin (SlabLin.word res) (SlabLin.shift c (.srl 63))
  (res, pushAnd r2 (pushAnd r1 st1))

/-- 2-`SlabAndRow` unsigned 64-bit `≤` (`a ≤ b` iff `¬(b < a)`). -/
private def emitLeq64 (a b : Nat) (st : SlabBuild) : Nat × SlabBuild :=
  let c := st.nextWord
  let res := st.nextWord + 1
  let st1 := { st with nextWord := st.nextWord + 2 }
  let x := SlabLin.word b
  let y := SlabLin.word a
  let cs1 := SlabLin.shift c (.sll 1)
  let r1 : SlabAndRow := ⟨x.xor y, y.xor cs1, cs1.xor (SlabLin.word c)⟩
  let r2 : SlabAndRow := SlabAndRow.eqLin (SlabLin.word res)
    ((SlabLin.const 1#64).xor (SlabLin.shift c (.srl 63)))
  (res, pushAnd r2 (pushAnd r1 st1))

/-- 2-`SlabAndRow` 64-bit equality (`a = b` iff `¬(0 < (a ^^^ b))`). -/
private def emitEq64 (a b : Nat) (st : SlabBuild) : Nat × SlabBuild :=
  let c := st.nextWord
  let res := st.nextWord + 1
  let st1 := { st with nextWord := st.nextWord + 2 }
  let z := (SlabLin.word a).xor (SlabLin.word b)
  let cs1 := SlabLin.shift c (.sll 1)
  let r1 : SlabAndRow := ⟨z, z.xor cs1, cs1.xor (SlabLin.word c)⟩
  let r2 : SlabAndRow := SlabAndRow.eqLin (SlabLin.word res)
    ((SlabLin.const 1#64).xor (SlabLin.shift c (.srl 63)))
  (res, pushAnd r2 (pushAnd r1 st1))

/-- Strict lexicographic 64-bit comparison `(s1, r1) < (s2, r2)`. -/
private def emitLexLt64 (s1 r1 s2 r2 : Nat) (st : SlabBuild) : Nat × SlabBuild :=
  let (ltS, st1) := emitLtu64 s1 s2 st
  let (eqS, st2) := emitEq64 s1 s2 st1
  let (ltR, st3) := emitLtu64 r1 r2 st2
  let (eqAndLt, st4) := emitAnd eqS ltR st3
  emitOr ltS eqAndLt st4

private def assertBoolRow (w : Nat) : SlabAndRow :=
  ⟨SlabLin.word w, SlabLin.const (~~~1#64), SlabLin.zero⟩

private def assertImpliesBitRow (a b : Nat) : SlabAndRow :=
  ⟨SlabLin.word a, (SlabLin.word b).xor (SlabLin.const 1#64), SlabLin.zero⟩

private def assertOrBitsRow (a b : Nat) : SlabAndRow :=
  ⟨(SlabLin.word a).xor (SlabLin.const 1#64), (SlabLin.word b).xor (SlabLin.const 1#64), SlabLin.zero⟩

private def assertMaskedEqConstRow (mask val : Nat) (expected : Word64) : SlabAndRow :=
  ⟨SlabLin.word mask, (SlabLin.word val).xor (SlabLin.const expected), SlabLin.zero⟩

/-! ### Specs for Every Primitive -/

private theorem emitConst_spec {tables : List ShoutTableDecl}
    (c : Word64) (st : SlabBuild) (hTWf : ∀ t ∈ tables, t.WF st.nextWord) (hb : st.Bounded tables.length) :
    let (out, st') := emitConst c st
    SlabStep st st' ∧ st'.Bounded tables.length ∧ out < st'.nextWord ∧
    (∀ w, st'.Sat tables w → w out = c) ∧
    (∀ w, st.Sat tables w → ∃ w', (∀ k < st.nextWord, w' k = w k) ∧ st'.Sat tables w') := by
  dsimp only [emitConst]
  refine ⟨⟨by simp [pushAnd], fun _ h => List.mem_cons_of_mem _ h, fun _ h => h⟩,
    pushAnd_bounded (alloc_bounded hb 1) (slabAndRow_bounded_eqLin (slabLin_bounded_word (by dsimp only; omega)) (slabLin_bounded_const _ _)),
    by simp [pushAnd], ?_, ?_⟩
  · intro w hs; have hr := hs.1 _ List.mem_cons_self; rw [slabAndRow_sat_eqLin_iff] at hr; simpa using hr
  · intro w hs
    let w' := setW w st.nextWord c
    have hEq : ∀ k < st.nextWord, w' k = w k := fun k hk => setW_lt w c hk
    have hOld := (slabBuild_sat_congr hTWf hb hEq).mp hs
    refine ⟨w', hEq, fun r hr => ?_, hOld.2⟩
    rcases List.mem_cons.mp hr with rfl | hm
    · rw [slabAndRow_sat_eqLin_iff]; simp [w', setW_self]
    · exact hOld.1 r hm

private theorem emitBit0ToMask_spec {tables : List ShoutTableDecl} {st : SlabBuild}
    {bit : Nat} (hbi : bit < st.nextWord)
    (hTWf : ∀ t ∈ tables, t.WF st.nextWord) (hb : st.Bounded tables.length) :
    let (out, st') := emitBit0ToMask bit st
    SlabStep st st' ∧ st'.Bounded tables.length ∧ out < st'.nextWord ∧
    (∀ w, (w bit = 0#64 ∨ w bit = 1#64) → st'.Sat tables w →
      w out = if w bit = 1#64 then BitVec.allOnes 64 else 0#64) ∧
    (∀ w, (w bit = 0#64 ∨ w bit = 1#64) → st.Sat tables w →
      ∃ w', (∀ k < st.nextWord, w' k = w k) ∧ st'.Sat tables w') := by
  dsimp only [emitBit0ToMask]
  have hRowB : (SlabAndRow.mk (SlabLin.shift bit (.sll 1)) (SlabLin.shift st.nextWord (.sll 1))
      (((SlabLin.shift st.nextWord (.sll 1)).xor (SlabLin.shift bit (.sll 1))).xor
        ((SlabLin.word st.nextWord).xor (SlabLin.word bit)))).Bounded (st.nextWord + 1) :=
    ⟨slabLin_bounded_shift _ (by omega), slabLin_bounded_shift _ (by omega),
     slabLin_bounded_xor (slabLin_bounded_xor (slabLin_bounded_shift _ (by omega)) (slabLin_bounded_shift _ (by omega)))
       (slabLin_bounded_xor (slabLin_bounded_word (by omega)) (slabLin_bounded_word (by omega)))⟩
  refine ⟨⟨by simp [pushAnd], fun _ h => List.mem_cons_of_mem _ h, fun _ h => h⟩,
    pushAnd_bounded (alloc_bounded hb 1) hRowB, by simp [pushAnd], ?_, ?_⟩
  · intro w hBool hs
    have hr := hs.1 _ List.mem_cons_self
    dsimp only [SlabAndRow.Sat] at hr
    rw [slabLin_eval_xor, slabLin_eval_xor, slabLin_eval_xor, slabLin_eval_shift, slabLin_eval_shift,
      slabLin_eval_word, slabLin_eval_word] at hr
    simp only [SlabShiftOp.eval, show (1 : UInt8).toNat = 1 by decide,
      show ¬(1 ≥ 64) by decide, ↓reduceIte] at hr
    rw [← BitVec.shiftLeft_xor_distrib, ← BitVec.xor_assoc] at hr
    exact bv_bit0_mask_sound hBool hr
  · intro w hBool hs
    let b := decide (w bit = 1#64)
    let w' := setW w st.nextWord (if b then BitVec.allOnes 64 else 0#64)
    have hEq : ∀ k < st.nextWord, w' k = w k := fun k hk => setW_lt w _ hk
    have hOld := (slabBuild_sat_congr hTWf hb hEq).mp hs
    refine ⟨w', hEq, fun r hr => ?_, hOld.2⟩
    rcases List.mem_cons.mp hr with rfl | hm
    · dsimp only [SlabAndRow.Sat]
      rw [slabLin_eval_xor, slabLin_eval_xor, slabLin_eval_xor, slabLin_eval_shift, slabLin_eval_shift,
        slabLin_eval_word, slabLin_eval_word, hEq bit hbi]
      simp only [SlabShiftOp.eval, show (1 : UInt8).toNat = 1 by decide,
        show ¬(1 ≥ 64) by decide, ↓reduceIte]
      rw [← BitVec.shiftLeft_xor_distrib, ← BitVec.xor_assoc]
      have hBitEq : w bit = if b then 1#64 else 0#64 := by
        rcases hBool with h0 | h1; simp [b, h0]; simp [b, h1]
      rw [hBitEq]; dsimp only [w']; rw [setW_self]
      exact bv_bit0_mask_complete b
    · exact hOld.1 r hm

private theorem emitAnd_spec {tables : List ShoutTableDecl} {st : SlabBuild}
    {a b : Nat} (ha : a < st.nextWord) (hb_idx : b < st.nextWord)
    (hTWf : ∀ t ∈ tables, t.WF st.nextWord) (hb : st.Bounded tables.length) :
    let (out, st') := emitAnd a b st
    SlabStep st st' ∧ st'.Bounded tables.length ∧ out < st'.nextWord ∧
    (∀ w, st'.Sat tables w → w out = (w a &&& w b)) ∧
    (∀ w, st.Sat tables w → ∃ w', (∀ k < st.nextWord, w' k = w k) ∧ st'.Sat tables w') := by
  dsimp only [emitAnd]
  refine ⟨⟨by simp [pushAnd], fun _ h => List.mem_cons_of_mem _ h, fun _ h => h⟩,
    pushAnd_bounded (alloc_bounded hb 1)
      ⟨slabLin_bounded_word (by dsimp only; omega), slabLin_bounded_word (by dsimp only; omega),
       slabLin_bounded_word (by dsimp only; omega)⟩,
    by simp [pushAnd], ?_, ?_⟩
  · intro w hs; have hr := hs.1 _ List.mem_cons_self; rw [slabAndRow_sat_iff] at hr; simpa using hr.symm
  · intro w hs
    let w' := setW w st.nextWord (w a &&& w b)
    have hEq : ∀ k < st.nextWord, w' k = w k := fun k hk => setW_lt w _ hk
    have hOld := (slabBuild_sat_congr hTWf hb hEq).mp hs
    refine ⟨w', hEq, fun r hr => ?_, hOld.2⟩
    rcases List.mem_cons.mp hr with rfl | hm
    · rw [slabAndRow_sat_iff]; simp [w', hEq a ha, hEq b hb_idx, setW_self]
    · exact hOld.1 r hm

private theorem emitOr_spec {tables : List ShoutTableDecl} {st : SlabBuild}
    {a b : Nat} (ha : a < st.nextWord) (hb_idx : b < st.nextWord)
    (hTWf : ∀ t ∈ tables, t.WF st.nextWord) (hb : st.Bounded tables.length) :
    let (out, st') := emitOr a b st
    SlabStep st st' ∧ st'.Bounded tables.length ∧ out < st'.nextWord ∧
    (∀ w, st'.Sat tables w → w out = (w a ||| w b)) ∧
    (∀ w, st.Sat tables w → ∃ w', (∀ k < st.nextWord, w' k = w k) ∧ st'.Sat tables w') := by
  dsimp only [emitOr]
  refine ⟨⟨by simp [pushAnd], fun _ h => List.mem_cons_of_mem _ h, fun _ h => h⟩,
    pushAnd_bounded (alloc_bounded hb 1)
      ⟨slabLin_bounded_word (by dsimp only; omega), slabLin_bounded_word (by dsimp only; omega),
       slabLin_bounded_xor (slabLin_bounded_xor (slabLin_bounded_word (by dsimp only; omega))
         (slabLin_bounded_word (by dsimp only; omega))) (slabLin_bounded_word (by dsimp only; omega))⟩,
    by simp [pushAnd], ?_, ?_⟩
  · intro w hs; have hr := hs.1 _ List.mem_cons_self
    dsimp only [SlabAndRow.Sat] at hr
    rw [slabLin_eval_xor, slabLin_eval_xor, slabLin_eval_word, slabLin_eval_word, slabLin_eval_word] at hr
    exact bv_or_from_and _ _ _ hr
  · intro w hs
    let w' := setW w st.nextWord (w a ||| w b)
    have hEq : ∀ k < st.nextWord, w' k = w k := fun k hk => setW_lt w _ hk
    have hOld := (slabBuild_sat_congr hTWf hb hEq).mp hs
    refine ⟨w', hEq, fun r hr => ?_, hOld.2⟩
    rcases List.mem_cons.mp hr with rfl | hm
    · dsimp only [SlabAndRow.Sat]
      rw [slabLin_eval_xor, slabLin_eval_xor, slabLin_eval_word, slabLin_eval_word, slabLin_eval_word,
        hEq a ha, hEq b hb_idx]
      simpa [w', setW_self] using bv_or_and_eq (w a) (w b)
    · exact hOld.1 r hm

private theorem emitAndNot1_spec {tables : List ShoutTableDecl} {st : SlabBuild}
    {a b : Nat} (ha : a < st.nextWord) (hb_idx : b < st.nextWord)
    (hTWf : ∀ t ∈ tables, t.WF st.nextWord) (hb : st.Bounded tables.length) :
    let (out, st') := emitAndNot1 a b st
    SlabStep st st' ∧ st'.Bounded tables.length ∧ out < st'.nextWord ∧
    (∀ w, st'.Sat tables w → w out = (w a &&& (w b ^^^ 1#64))) ∧
    (∀ w, st.Sat tables w → ∃ w', (∀ k < st.nextWord, w' k = w k) ∧ st'.Sat tables w') := by
  dsimp only [emitAndNot1]
  refine ⟨⟨by simp [pushAnd], fun _ h => List.mem_cons_of_mem _ h, fun _ h => h⟩,
    pushAnd_bounded (alloc_bounded hb 1)
      ⟨slabLin_bounded_word (by dsimp only; omega),
       slabLin_bounded_xor (slabLin_bounded_word (by dsimp only; omega)) (slabLin_bounded_const _ _),
       slabLin_bounded_word (by dsimp only; omega)⟩,
    by simp [pushAnd], ?_, ?_⟩
  · intro w hs; have hr := hs.1 _ List.mem_cons_self
    rw [slabAndRow_sat_iff, slabLin_eval_xor, slabLin_eval_word, slabLin_eval_word,
      slabLin_eval_const, slabLin_eval_word] at hr; exact hr.symm
  · intro w hs
    let w' := setW w st.nextWord (w a &&& (w b ^^^ 1#64))
    have hEq : ∀ k < st.nextWord, w' k = w k := fun k hk => setW_lt w _ hk
    have hOld := (slabBuild_sat_congr hTWf hb hEq).mp hs
    refine ⟨w', hEq, fun r hr => ?_, hOld.2⟩
    rcases List.mem_cons.mp hr with rfl | hm
    · rw [slabAndRow_sat_iff, slabLin_eval_xor, slabLin_eval_word, slabLin_eval_word,
        slabLin_eval_const, slabLin_eval_word, hEq a ha, hEq b hb_idx]; simp [w', setW_self]
    · exact hOld.1 r hm

private theorem emitNotBit_spec {tables : List ShoutTableDecl} {st : SlabBuild}
    {src : Nat} (hsrc : src < st.nextWord)
    (hTWf : ∀ t ∈ tables, t.WF st.nextWord) (hb : st.Bounded tables.length) :
    let (out, st') := emitNotBit src st
    SlabStep st st' ∧ st'.Bounded tables.length ∧ out < st'.nextWord ∧
    (∀ w, st'.Sat tables w → w out = (w src ^^^ 1#64)) ∧
    (∀ w, st.Sat tables w → ∃ w', (∀ k < st.nextWord, w' k = w k) ∧ st'.Sat tables w') := by
  dsimp only [emitNotBit]
  refine ⟨⟨by simp [pushAnd], fun _ h => List.mem_cons_of_mem _ h, fun _ h => h⟩,
    pushAnd_bounded (alloc_bounded hb 1)
      (slabAndRow_bounded_eqLin (slabLin_bounded_word (by dsimp only; omega))
        (slabLin_bounded_xor (slabLin_bounded_word (by dsimp only; omega)) (slabLin_bounded_const _ _))),
    by simp [pushAnd], ?_, ?_⟩
  · intro w hs; have hr := hs.1 _ List.mem_cons_self
    rw [slabAndRow_sat_eqLin_iff, slabLin_eval_xor, slabLin_eval_word, slabLin_eval_word, slabLin_eval_const] at hr
    exact hr
  · intro w hs
    let w' := setW w st.nextWord (w src ^^^ 1#64)
    have hEq : ∀ k < st.nextWord, w' k = w k := fun k hk => setW_lt w _ hk
    have hOld := (slabBuild_sat_congr hTWf hb hEq).mp hs
    refine ⟨w', hEq, fun r hr => ?_, hOld.2⟩
    rcases List.mem_cons.mp hr with rfl | hm
    · rw [slabAndRow_sat_eqLin_iff, slabLin_eval_xor, slabLin_eval_word, slabLin_eval_word,
        slabLin_eval_const, hEq src hsrc]; simp [w', setW_self]
    · exact hOld.1 r hm

private theorem emitMaskConst_spec {tables : List ShoutTableDecl} {st : SlabBuild}
    {src : Nat} (hsrc : src < st.nextWord) (mask : Word64)
    (hTWf : ∀ t ∈ tables, t.WF st.nextWord) (hb : st.Bounded tables.length) :
    let (out, st') := emitMaskConst src mask st
    SlabStep st st' ∧ st'.Bounded tables.length ∧ out < st'.nextWord ∧
    (∀ w, st'.Sat tables w → w out = (w src &&& mask)) ∧
    (∀ w, st.Sat tables w → ∃ w', (∀ k < st.nextWord, w' k = w k) ∧ st'.Sat tables w') := by
  dsimp only [emitMaskConst]
  refine ⟨⟨by simp [pushAnd], fun _ h => List.mem_cons_of_mem _ h, fun _ h => h⟩,
    pushAnd_bounded (alloc_bounded hb 1)
      ⟨slabLin_bounded_word (by dsimp only; omega), slabLin_bounded_const _ _,
       slabLin_bounded_word (by dsimp only; omega)⟩,
    by simp [pushAnd], ?_, ?_⟩
  · intro w hs; have hr := hs.1 _ List.mem_cons_self
    rw [slabAndRow_sat_iff, slabLin_eval_word, slabLin_eval_const, slabLin_eval_word] at hr; exact hr.symm
  · intro w hs
    let w' := setW w st.nextWord (w src &&& mask)
    have hEq : ∀ k < st.nextWord, w' k = w k := fun k hk => setW_lt w _ hk
    have hOld := (slabBuild_sat_congr hTWf hb hEq).mp hs
    refine ⟨w', hEq, fun r hr => ?_, hOld.2⟩
    rcases List.mem_cons.mp hr with rfl | hm
    · rw [slabAndRow_sat_iff, slabLin_eval_word, slabLin_eval_const, slabLin_eval_word, hEq src hsrc]
      simp [w', setW_self]
    · exact hOld.1 r hm

private theorem emitLtu64_spec {tables : List ShoutTableDecl} {st : SlabBuild}
    {a b : Nat} (ha : a < st.nextWord) (hb_idx : b < st.nextWord)
    (hTWf : ∀ t ∈ tables, t.WF st.nextWord) (hb : st.Bounded tables.length) :
    let (out, st') := emitLtu64 a b st
    SlabStep st st' ∧ st'.Bounded tables.length ∧ out < st'.nextWord ∧
    (∀ w, st'.Sat tables w → w out = if (w a).toNat < (w b).toNat then 1#64 else 0#64) ∧
    (∀ w, st.Sat tables w → ∃ w', (∀ k < st.nextWord, w' k = w k) ∧ st'.Sat tables w') := by
  dsimp only [emitLtu64]
  have hr1B : (SlabAndRow.mk ((SlabLin.word a).xor (SlabLin.word b))
      ((SlabLin.word b).xor (SlabLin.shift st.nextWord (.sll 1)))
      ((SlabLin.shift st.nextWord (.sll 1)).xor (SlabLin.word st.nextWord))).Bounded (st.nextWord + 2) :=
    ⟨slabLin_bounded_xor (slabLin_bounded_word (by omega)) (slabLin_bounded_word (by omega)),
     slabLin_bounded_xor (slabLin_bounded_word (by omega)) (slabLin_bounded_shift _ (by omega)),
     slabLin_bounded_xor (slabLin_bounded_shift _ (by omega)) (slabLin_bounded_word (by omega))⟩
  have hr2B : (SlabAndRow.eqLin (SlabLin.word (st.nextWord + 1))
      (SlabLin.shift st.nextWord (.srl 63))).Bounded (st.nextWord + 2) :=
    slabAndRow_bounded_eqLin (slabLin_bounded_word (by omega)) (slabLin_bounded_shift _ (by omega))
  refine ⟨⟨by simp [pushAnd], fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h), fun _ h => h⟩,
    pushAnd_bounded (pushAnd_bounded (alloc_bounded hb 2) hr1B) hr2B, by simp [pushAnd], ?_, ?_⟩
  · intro w hs
    have hr2 := hs.1 _ List.mem_cons_self
    have hr1 := hs.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [slabAndRow_sat_eqLin_iff, slabLin_eval_word, slabLin_eval_shift] at hr2
    simp only [SlabShiftOp.eval, show (63 : UInt8).toNat = 63 by decide] at hr2
    simp only [SlabAndRow.Sat, slabLin_eval_xor, slabLin_eval_shift, slabLin_eval_word,
      SlabShiftOp.eval, show (1 : UInt8).toNat = 1 by decide,
      show ¬(1 ≥ 64) by decide, ↓reduceIte] at hr1
    have hG : Ltu64Gadget (w a) (w b) (w st.nextWord) (w (st.nextWord + 1)) := by
      refine ⟨hr1, ?_⟩
      unfold WordAndRowSat; rw [BitVec.zero_and, BitVec.zero_xor, bitvec_xor_eq_zero_iff]; exact hr2
    exact ltu64Gadget_sound hG
  · intro w hs
    let bw := borrowWord (w a) (w b)
    let rv := if (w a).toNat < (w b).toNat then 1#64 else 0#64
    let w' := setW (setW w st.nextWord bw) (st.nextWord + 1) rv
    have hEq : ∀ k < st.nextWord, w' k = w k := fun k hk => by
      dsimp only [w']; rw [setW_lt _ _ (by omega), setW_lt _ _ hk]
    have hOld := (slabBuild_sat_congr hTWf hb hEq).mp hs
    have hC : w' st.nextWord = bw := by dsimp only [w']; rw [setW_lt _ _ (by omega), setW_self]
    have hR : w' (st.nextWord + 1) = rv := setW_self _ _ _
    have ⟨hB, hEqR⟩ := ltu64Gadget_complete (w a) (w b)
    refine ⟨w', hEq, fun r hr => ?_, hOld.2⟩
    rcases List.mem_cons.mp hr with rfl | hr'
    · rw [slabAndRow_sat_eqLin_iff, slabLin_eval_word, slabLin_eval_shift, hR, hC]
      simp only [SlabShiftOp.eval, show (63 : UInt8).toNat = 63 by decide]
      simp only [WordAndRowSat, BitVec.zero_and, BitVec.zero_xor] at hEqR
      exact (bitvec_xor_eq_zero_iff _ _).mp hEqR
    · rcases List.mem_cons.mp hr' with rfl | hm
      · dsimp only [SlabAndRow.Sat]
        rw [slabLin_eval_xor, slabLin_eval_xor, slabLin_eval_xor, slabLin_eval_shift, slabLin_eval_word,
          slabLin_eval_word, slabLin_eval_word, hEq a ha, hEq b hb_idx, hC]
        simp only [SlabShiftOp.eval, show (1 : UInt8).toNat = 1 by decide]
        exact hB
      · exact hOld.1 r hm

private theorem emitLeq64_spec {tables : List ShoutTableDecl} {st : SlabBuild}
    {a b : Nat} (ha : a < st.nextWord) (hb_idx : b < st.nextWord)
    (hTWf : ∀ t ∈ tables, t.WF st.nextWord) (hb : st.Bounded tables.length) :
    let (out, st') := emitLeq64 a b st
    SlabStep st st' ∧ st'.Bounded tables.length ∧ out < st'.nextWord ∧
    (∀ w, st'.Sat tables w → w out = if (w a).toNat ≤ (w b).toNat then 1#64 else 0#64) ∧
    (∀ w, st.Sat tables w → ∃ w', (∀ k < st.nextWord, w' k = w k) ∧ st'.Sat tables w') := by
  dsimp only [emitLeq64]
  have hr1B : (SlabAndRow.mk ((SlabLin.word b).xor (SlabLin.word a))
      ((SlabLin.word a).xor (SlabLin.shift st.nextWord (.sll 1)))
      ((SlabLin.shift st.nextWord (.sll 1)).xor (SlabLin.word st.nextWord))).Bounded (st.nextWord + 2) :=
    ⟨slabLin_bounded_xor (slabLin_bounded_word (by omega)) (slabLin_bounded_word (by omega)),
     slabLin_bounded_xor (slabLin_bounded_word (by omega)) (slabLin_bounded_shift _ (by omega)),
     slabLin_bounded_xor (slabLin_bounded_shift _ (by omega)) (slabLin_bounded_word (by omega))⟩
  have hr2B : (SlabAndRow.eqLin (SlabLin.word (st.nextWord + 1))
      ((SlabLin.const 1#64).xor (SlabLin.shift st.nextWord (.srl 63)))).Bounded (st.nextWord + 2) :=
    slabAndRow_bounded_eqLin (slabLin_bounded_word (by omega))
      (slabLin_bounded_xor (slabLin_bounded_const _ _) (slabLin_bounded_shift _ (by omega)))
  refine ⟨⟨by simp [pushAnd], fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h), fun _ h => h⟩,
    pushAnd_bounded (pushAnd_bounded (alloc_bounded hb 2) hr1B) hr2B, by simp [pushAnd], ?_, ?_⟩
  · intro w hs
    have hr2 := hs.1 _ List.mem_cons_self
    have hr1 := hs.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [slabAndRow_sat_eqLin_iff, slabLin_eval_word, slabLin_eval_xor, slabLin_eval_const, slabLin_eval_shift] at hr2
    simp only [SlabShiftOp.eval, show (63 : UInt8).toNat = 63 by decide] at hr2
    simp only [SlabAndRow.Sat, slabLin_eval_xor, slabLin_eval_shift, slabLin_eval_word,
      SlabShiftOp.eval, show (1 : UInt8).toNat = 1 by decide,
      show ¬(1 ≥ 64) by decide, ↓reduceIte] at hr1
    have hG : Leq64Gadget (w a) (w b) (w st.nextWord) (w (st.nextWord + 1)) := by
      refine ⟨hr1, ?_⟩
      unfold WordAndRowSat; rw [BitVec.zero_and, BitVec.zero_xor, bitvec_xor_eq_zero_iff]; exact hr2
    exact leq64Gadget_sound hG
  · intro w hs
    let bw := borrowWord (w b) (w a)
    let rv := if (w a).toNat ≤ (w b).toNat then 1#64 else 0#64
    let w' := setW (setW w st.nextWord bw) (st.nextWord + 1) rv
    have hEq : ∀ k < st.nextWord, w' k = w k := fun k hk => by
      dsimp only [w']; rw [setW_lt _ _ (by omega), setW_lt _ _ hk]
    have hOld := (slabBuild_sat_congr hTWf hb hEq).mp hs
    have hC : w' st.nextWord = bw := by dsimp only [w']; rw [setW_lt _ _ (by omega), setW_self]
    have hR : w' (st.nextWord + 1) = rv := setW_self _ _ _
    have ⟨hB, hEqR⟩ := leq64Gadget_complete (w a) (w b)
    refine ⟨w', hEq, fun r hr => ?_, hOld.2⟩
    rcases List.mem_cons.mp hr with rfl | hr'
    · rw [slabAndRow_sat_eqLin_iff, slabLin_eval_word, slabLin_eval_xor, slabLin_eval_const,
        slabLin_eval_shift, hR, hC]
      simp only [SlabShiftOp.eval, show (63 : UInt8).toNat = 63 by decide]
      simp only [WordAndRowSat, BitVec.zero_and, BitVec.zero_xor] at hEqR
      exact (bitvec_xor_eq_zero_iff _ _).mp hEqR
    · rcases List.mem_cons.mp hr' with rfl | hm
      · dsimp only [SlabAndRow.Sat]
        rw [slabLin_eval_xor, slabLin_eval_xor, slabLin_eval_xor, slabLin_eval_shift, slabLin_eval_word,
          slabLin_eval_word, slabLin_eval_word, hEq a ha, hEq b hb_idx, hC]
        simp only [SlabShiftOp.eval, show (1 : UInt8).toNat = 1 by decide]
        exact hB
      · exact hOld.1 r hm

private theorem emitEq64_spec {tables : List ShoutTableDecl} {st : SlabBuild}
    {a b : Nat} (ha : a < st.nextWord) (hb_idx : b < st.nextWord)
    (hTWf : ∀ t ∈ tables, t.WF st.nextWord) (hb : st.Bounded tables.length) :
    let (out, st') := emitEq64 a b st
    SlabStep st st' ∧ st'.Bounded tables.length ∧ out < st'.nextWord ∧
    (∀ w, st'.Sat tables w → w out = if w a = w b then 1#64 else 0#64) ∧
    (∀ w, st.Sat tables w → ∃ w', (∀ k < st.nextWord, w' k = w k) ∧ st'.Sat tables w') := by
  dsimp only [emitEq64]
  have hz2 : ((SlabLin.word a).xor (SlabLin.word b)).Bounded (st.nextWord + 2) :=
    slabLin_bounded_xor (slabLin_bounded_word (by omega)) (slabLin_bounded_word (by omega))
  have hr1B : (SlabAndRow.mk ((SlabLin.word a).xor (SlabLin.word b))
      (((SlabLin.word a).xor (SlabLin.word b)).xor (SlabLin.shift st.nextWord (.sll 1)))
      ((SlabLin.shift st.nextWord (.sll 1)).xor (SlabLin.word st.nextWord))).Bounded (st.nextWord + 2) :=
    ⟨hz2, slabLin_bounded_xor hz2 (slabLin_bounded_shift _ (by omega)),
     slabLin_bounded_xor (slabLin_bounded_shift _ (by omega)) (slabLin_bounded_word (by omega))⟩
  have hr2B : (SlabAndRow.eqLin (SlabLin.word (st.nextWord + 1))
      ((SlabLin.const 1#64).xor (SlabLin.shift st.nextWord (.srl 63)))).Bounded (st.nextWord + 2) :=
    slabAndRow_bounded_eqLin (slabLin_bounded_word (by omega))
      (slabLin_bounded_xor (slabLin_bounded_const _ _) (slabLin_bounded_shift _ (by omega)))
  refine ⟨⟨by simp [pushAnd], fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h), fun _ h => h⟩,
    pushAnd_bounded (pushAnd_bounded (alloc_bounded hb 2) hr1B) hr2B, by simp [pushAnd], ?_, ?_⟩
  · intro w hs
    have hr2 := hs.1 _ List.mem_cons_self
    have hr1 := hs.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [slabAndRow_sat_eqLin_iff, slabLin_eval_word, slabLin_eval_xor, slabLin_eval_const, slabLin_eval_shift] at hr2
    simp only [SlabShiftOp.eval, show (63 : UInt8).toNat = 63 by decide] at hr2
    simp only [SlabAndRow.Sat, slabLin_eval_xor, slabLin_eval_shift, slabLin_eval_word,
      SlabShiftOp.eval, show (1 : UInt8).toNat = 1 by decide,
      show ¬(1 ≥ 64) by decide, ↓reduceIte] at hr1
    have hG : Eq64Gadget (w a) (w b) (w st.nextWord) (w (st.nextWord + 1)) := by
      refine ⟨by simpa [Borrow64Eq, WordAndRowSat] using hr1, ?_⟩
      unfold WordAndRowSat; rw [BitVec.zero_and, BitVec.zero_xor, bitvec_xor_eq_zero_iff]; exact hr2
    exact eq64Gadget_sound hG
  · intro w hs
    let bw := borrowWord 0#64 (w a ^^^ w b)
    let rv := if w a = w b then 1#64 else 0#64
    let w' := setW (setW w st.nextWord bw) (st.nextWord + 1) rv
    have hEq : ∀ k < st.nextWord, w' k = w k := fun k hk => by
      dsimp only [w']; rw [setW_lt _ _ (by omega), setW_lt _ _ hk]
    have hOld := (slabBuild_sat_congr hTWf hb hEq).mp hs
    have hC : w' st.nextWord = bw := by dsimp only [w']; rw [setW_lt _ _ (by omega), setW_self]
    have hR : w' (st.nextWord + 1) = rv := setW_self _ _ _
    have ⟨hB, hEqR⟩ := eq64Gadget_complete (w a) (w b)
    refine ⟨w', hEq, fun r hr => ?_, hOld.2⟩
    rcases List.mem_cons.mp hr with rfl | hr'
    · rw [slabAndRow_sat_eqLin_iff, slabLin_eval_word, slabLin_eval_xor, slabLin_eval_const,
        slabLin_eval_shift, hR, hC]
      simp only [SlabShiftOp.eval, show (63 : UInt8).toNat = 63 by decide]
      simp only [WordAndRowSat, BitVec.zero_and, BitVec.zero_xor] at hEqR
      exact (bitvec_xor_eq_zero_iff _ _).mp hEqR
    · rcases List.mem_cons.mp hr' with rfl | hm
      · simp only [SlabAndRow.Sat, slabLin_eval_xor, slabLin_eval_shift, slabLin_eval_word,
          hEq a ha, hEq b hb_idx, hC, SlabShiftOp.eval, show (1 : UInt8).toNat = 1 by decide,
          show ¬(1 ≥ 64) by decide, ↓reduceIte]
        simpa [Borrow64Eq, WordAndRowSat] using hB
      · exact hOld.1 r hm

private theorem emitLexLt64_spec {tables : List ShoutTableDecl} {st : SlabBuild}
    {s1 r1 s2 r2 : Nat} (hs1 : s1 < st.nextWord) (hr1 : r1 < st.nextWord)
    (hs2 : s2 < st.nextWord) (hr2 : r2 < st.nextWord)
    (hTWf : ∀ t ∈ tables, t.WF st.nextWord) (hb : st.Bounded tables.length) :
    let (out, st') := emitLexLt64 s1 r1 s2 r2 st
    SlabStep st st' ∧ st'.Bounded tables.length ∧ out < st'.nextWord ∧
    (∀ w, st'.Sat tables w →
      w out = if (w s1).toNat < (w s2).toNat ∨ (w s1 = w s2 ∧ (w r1).toNat < (w r2).toNat)
              then 1#64 else 0#64) ∧
    (∀ w, st.Sat tables w → ∃ w', (∀ k < st.nextWord, w' k = w k) ∧ st'.Sat tables w') := by
  have h1 := emitLtu64_spec hs1 hs2 hTWf hb
  simp only [emitLexLt64]
  rcases hE1 : emitLtu64 s1 s2 st with ⟨ltS, st1⟩
  rw [hE1] at h1; dsimp only at h1 ⊢
  obtain ⟨hSt1, hBnd1, hLtSB, hSnd1, hCmp1⟩ := h1
  have hTWf1 : ∀ t ∈ tables, t.WF st1.nextWord := fun t ht => shoutTable_wf_mono hSt1.le_next (hTWf t ht)
  have h2 := emitEq64_spec (Nat.lt_of_lt_of_le hs1 hSt1.le_next) (Nat.lt_of_lt_of_le hs2 hSt1.le_next) hTWf1 hBnd1
  rcases hE2 : emitEq64 s1 s2 st1 with ⟨eqS, st2⟩
  rw [hE2] at h2; dsimp only at h2 ⊢
  obtain ⟨hSt2, hBnd2, hEqSB, hSnd2, hCmp2⟩ := h2
  have hLe02 := Nat.le_trans hSt1.le_next hSt2.le_next
  have hTWf2 : ∀ t ∈ tables, t.WF st2.nextWord := fun t ht => shoutTable_wf_mono hLe02 (hTWf t ht)
  have h3 := emitLtu64_spec (Nat.lt_of_lt_of_le hr1 hLe02) (Nat.lt_of_lt_of_le hr2 hLe02) hTWf2 hBnd2
  rcases hE3 : emitLtu64 r1 r2 st2 with ⟨ltR, st3⟩
  rw [hE3] at h3; dsimp only at h3 ⊢
  obtain ⟨hSt3, hBnd3, hLtRB, hSnd3, hCmp3⟩ := h3
  have hLe03 := Nat.le_trans hLe02 hSt3.le_next
  have hTWf3 : ∀ t ∈ tables, t.WF st3.nextWord := fun t ht => shoutTable_wf_mono hLe03 (hTWf t ht)
  have h4 := emitAnd_spec (Nat.lt_of_lt_of_le hEqSB hSt3.le_next) hLtRB hTWf3 hBnd3
  rcases hE4 : emitAnd eqS ltR st3 with ⟨eqLt, st4⟩
  rw [hE4] at h4; dsimp only at h4 ⊢
  obtain ⟨hSt4, hBnd4, hEqLtB, hSnd4, hCmp4⟩ := h4
  have hLe04 := Nat.le_trans hLe03 hSt4.le_next
  have hTWf4 : ∀ t ∈ tables, t.WF st4.nextWord := fun t ht => shoutTable_wf_mono hLe04 (hTWf t ht)
  have h5 := emitOr_spec (Nat.lt_of_lt_of_le hLtSB (Nat.le_trans hSt2.le_next (Nat.le_trans hSt3.le_next hSt4.le_next)))
    hEqLtB hTWf4 hBnd4
  rcases hE5 : emitOr ltS eqLt st4 with ⟨out, st5⟩
  rw [hE5] at h5; dsimp only at h5 ⊢
  obtain ⟨hSt5, hBnd5, hOutB, hSnd5, hCmp5⟩ := h5
  refine ⟨hSt1.trans (hSt2.trans (hSt3.trans (hSt4.trans hSt5))), hBnd5, hOutB, ?_, ?_⟩
  · intro w hs5
    have hs4 := hSt5.sat hs5; have hs3 := hSt4.sat hs4; have hs2 := hSt3.sat hs3; have hs1 := hSt2.sat hs2
    rw [hSnd5 w hs5, hSnd4 w hs4, hSnd1 w hs1, hSnd2 w hs2, hSnd3 w hs3]
    by_cases hltS : (w s1).toNat < (w s2).toNat
    · by_cases heq : w s1 = w s2 <;> by_cases hltR : (w r1).toNat < (w r2).toNat <;> simp [hltS, heq, hltR]
    · by_cases heq : w s1 = w s2 <;> by_cases hltR : (w r1).toNat < (w r2).toNat <;> simp [hltS, heq, hltR]
  · intro w hs0
    obtain ⟨w1, he1, hs1⟩ := hCmp1 w hs0
    obtain ⟨w2, he2, hs2⟩ := hCmp2 w1 hs1
    obtain ⟨w3, he3, hs3⟩ := hCmp3 w2 hs2
    obtain ⟨w4, he4, hs4⟩ := hCmp4 w3 hs3
    obtain ⟨w5, he5, hs5⟩ := hCmp5 w4 hs4
    refine ⟨w5, fun k hk => ?_, hs5⟩
    have hk1 := Nat.lt_of_lt_of_le hk hSt1.le_next
    have hk2 := Nat.lt_of_lt_of_le hk1 hSt2.le_next
    have hk3 := Nat.lt_of_lt_of_le hk2 hSt3.le_next
    have hk4 := Nat.lt_of_lt_of_le hk3 hSt4.le_next
    rw [he5 k hk4, he4 k hk3, he3 k hk2, he2 k hk1, he1 k hk]

/-! ## 4. Arena Sizing Helper (`evenLog2AtLeast2`) -/

def evenLog2AtLeast2Aux (n : Nat) (k : Nat) : Nat → Nat
  | 0 => k
  | fuel + 1 => if n ≤ 2 ^ k then k else evenLog2AtLeast2Aux n (k + 2) fuel

def evenLog2AtLeast2 (n : Nat) : Nat :=
  evenLog2AtLeast2Aux n 2 n

private theorem pow2_ge_add (k : Nat) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

private theorem evenLog2AtLeast2Aux_le_pow (n k fuel : Nat) (h : n ≤ 2 ^ (k + 2 * fuel)) :
    n ≤ 2 ^ (evenLog2AtLeast2Aux n k fuel) := by
  induction fuel generalizing k with
  | zero => simpa [evenLog2AtLeast2Aux] using h
  | succ f ih =>
    unfold evenLog2AtLeast2Aux
    split
    · assumption
    · exact ih (k + 2) (by simpa [Nat.mul_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h)

theorem evenLog2AtLeast2_le_pow (n : Nat) : n ≤ 2 ^ (evenLog2AtLeast2 n) := by
  apply evenLog2AtLeast2Aux_le_pow
  have h1 := pow2_ge_add (2 + 2 * n); omega

/-! ## 5. Part B.1 — 2-Valued Gelfond–Lifschitz `SlabCircuit` (`emitGlSlabCircuit`) -/

/-- Canonical public I/O vector for `emitGlSlabCircuit`: `[M 0, ..., M (n - 1)]` as `0#64` / `1#64`. -/
def pubIoOfModel (n : Nat) (M : AtomSet) : List Word64 :=
  (List.range n).map fun a => if M (UInt32.ofNat a) then 1#64 else 0#64

private def emitGlNegFold (mWord : Nat → Nat) : List AtomId → Nat → SlabBuild → Nat × SlabBuild
  | [], acc, st => (acc, st)
  | d :: ds, acc, st =>
    let (acc', st1) := emitAndNot1 acc (mWord d.toNat) st
    emitGlNegFold mWord ds acc' st1

private def emitGlPosFold (mWord rankWord : Nat → Nat) (head : Nat) :
    List AtomId → Nat → Nat → SlabBuild → Nat × Nat × SlabBuild
  | [], fires, validSup, st => (fires, validSup, st)
  | b :: bs, fires, validSup, st =>
    let (fires', st1) := emitAnd fires (mWord b.toNat) st
    let (lt, st2) := emitLtu64 (rankWord b.toNat) (rankWord head) st1
    let (posOk, st3) := emitAnd (mWord b.toNat) lt st2
    let (validSup', st4) := emitAnd validSup posOk st3
    emitGlPosFold mWord rankWord head bs fires' validSup' st4

private def emitGlAtoms (n : Nat) : Nat → SlabBuild → SlabBuild
  | 0, st => st
  | k + 1, st =>
    let st1 := emitGlAtoms n k st
    let mW := k
    let suppAddrW := 2 * n + k
    let suppValW := 3 * n + k
    let st2 := pushAnd (assertBoolRow mW) st1
    let (mMask, st3) := emitBit0ToMask mW st2
    let expected := packGlRuleSummary (UInt32.ofNat k) true
    let st4 := pushAnd (assertMaskedEqConstRow mMask suppValW expected) st3
    pushShout ⟨0, SlabLin.word suppAddrW, [SlabLin.word suppValW]⟩ st4

private def emitGlRules (n arenaOffset oneW : Nat) :
    List NormalRule → Nat → SlabBuild → SlabBuild
  | [], _, st => st
  | r :: rs, i, st =>
    let head := r.concl.toNat
    let mWord := fun a => a
    let rankWord := fun a => n + a
    let (negOk, st1) := emitGlNegFold mWord r.neg oneW st
    let (fires, validSup, st2) := emitGlPosFold mWord rankWord head r.pos negOk negOk st1
    let st3 := pushAnd (assertImpliesBitRow fires (mWord head)) st2
    let packLin := (SlabLin.const (BitVec.ofNat 64 r.concl.toNat)).xor (SlabLin.shift validSup (.sll 32))
    let st4 := pushAnd (SlabAndRow.eqLin (SlabLin.word (arenaOffset + i)) packLin) st3
    emitGlRules n arenaOffset oneW rs (i + 1) st4

private def emitArenaZeroPad (arenaOffset startIdx : Nat) : Nat → SlabBuild → SlabBuild
  | 0, st => st
  | count + 1, st =>
    let st1 := emitArenaZeroPad arenaOffset startIdx count st
    pushAnd (SlabAndRow.eqLin (SlabLin.word (arenaOffset + startIdx + count)) SlabLin.zero) st1

/-- Emit the complete Law-#1 `SlabCircuit` (`SLBC` v1) verifying a 2-valued Gelfond–Lifschitz
    stable equilibrium for normal logic program `P`:
    * `0 .. n - 1`: `m[a]` (public I/O words `pubIoWords = List.range n`);
    * `n .. 2n - 1`: private `rankT[a]`;
    * `2n .. 3n - 1`: private `suppAddr[a]`;
    * `3n .. 4n - 1`: private `suppVal[a]`;
    * `4n .. 4n + arenaSize - 1`: write-once `.witnessSlice` `SelfShout` rule-summary arena! -/
def emitGlSlabCircuit (P : NormalProgram) : SlabCircuit :=
  let n := P.numAtoms
  let m := P.rules.length
  let arenaLogK := evenLog2AtLeast2 m
  let arenaSize := 2 ^ arenaLogK
  let arenaOffset := 4 * n
  let st0 : SlabBuild := { nextWord := arenaOffset + arenaSize }
  let st1 := emitGlAtoms n n st0
  let (oneW, st2) := emitConst 1#64 st1
  let st3 := emitGlRules n arenaOffset oneW P.rules 0 st2
  let st4 := emitArenaZeroPad arenaOffset m (arenaSize - m) st3
  { numWords := st4.nextWord
    pubIoWords := List.range n
    andRows := st4.revAndRows.reverse
    mulRows := []
    shoutTables := [⟨arenaLogK, 1, .witnessSlice arenaOffset⟩]
    shoutReads := st4.revShoutReads.reverse }

/-- Canonical `SLBC` v1 binary bytes for 2-valued Gelfond–Lifschitz verification of `P`. -/
def encodeGlSlabCircuitSlbc (P : NormalProgram) : ByteArray :=
  encodeSlabCircuitSlbc (emitGlSlabCircuit P)

/-! ### GL Sub-Builder Proofs -/

private theorem emitGlNegFold_spec {tables : List ShoutTableDecl} (n : Nat)
    (ds : List AtomId) (hDs : ∀ d ∈ ds, d.toNat < n)
    (acc : Nat) (st : SlabBuild) (hn : n ≤ st.nextWord) (hAcc : acc < st.nextWord)
    (hTWf : ∀ t ∈ tables, t.WF st.nextWord) (hb : st.Bounded tables.length) :
    let (out, st') := emitGlNegFold (fun a => a) ds acc st
    SlabStep st st' ∧ st'.Bounded tables.length ∧ out < st'.nextWord ∧
    (∀ w, (∀ a < n, w a = 0#64 ∨ w a = 1#64) → (w acc = 0#64 ∨ w acc = 1#64) → st'.Sat tables w →
      w out = if w acc = 1#64 ∧ ∀ d ∈ ds, w d.toNat = 0#64 then 1#64 else 0#64) ∧
    (∀ w, st.Sat tables w → ∃ w', (∀ k < st.nextWord, w' k = w k) ∧ st'.Sat tables w') := by
  induction ds generalizing acc st with
  | nil =>
    refine ⟨SlabStep.refl st, hb, hAcc, ?_, fun w hs => ⟨w, fun _ _ => rfl, hs⟩⟩
    intro w _ hAccB _
    rcases hAccB with h | h <;> simp [h]
  | cons d ds ih =>
    have hdLt : d.toNat < st.nextWord := Nat.lt_of_lt_of_le (hDs d List.mem_cons_self) hn
    have hStep1 := emitAndNot1_spec hAcc hdLt hTWf hb
    simp only [emitGlNegFold]
    rcases hE1 : emitAndNot1 acc d.toNat st with ⟨acc1, st1⟩
    rw [hE1] at hStep1; dsimp only at hStep1 ⊢
    obtain ⟨hSt1, hBnd1, hAcc1B, hSnd1, hCmp1⟩ := hStep1
    have hTWf1 : ∀ t ∈ tables, t.WF st1.nextWord := fun t ht => shoutTable_wf_mono hSt1.le_next (hTWf t ht)
    have hRest := ih (fun x hx => hDs x (List.mem_cons_of_mem d hx)) acc1 st1
      (Nat.le_trans hn hSt1.le_next) hAcc1B hTWf1 hBnd1
    rcases hE2 : emitGlNegFold (fun a => a) ds acc1 st1 with ⟨out, st2⟩
    rw [hE2] at hRest; dsimp only at hRest ⊢
    obtain ⟨hSt2, hBnd2, hOutB, hSnd2, hCmp2⟩ := hRest
    refine ⟨hSt1.trans hSt2, hBnd2, hOutB, ?_, ?_⟩
    · intro w hBool hAccB hs2
      have hAcc1Eq := hSnd1 w (hSt2.sat hs2)
      have hdB := hBool d.toNat (hDs d List.mem_cons_self)
      have hAcc1Bool : w acc1 = 0#64 ∨ w acc1 = 1#64 := by
        rw [hAcc1Eq]; rcases hAccB with h | h <;> rcases hdB with d | d <;> simp [h, d]
      rw [hSnd2 w hBool hAcc1Bool hs2, hAcc1Eq]
      rcases hAccB with h | h <;> rcases hdB with d | d <;> simp [h, d]
    · intro w hs0
      obtain ⟨w1, he1, hs1⟩ := hCmp1 w hs0
      obtain ⟨w2, he2, hs2⟩ := hCmp2 w1 hs1
      exact ⟨w2, fun k hk => (he2 k (Nat.lt_of_lt_of_le hk hSt1.le_next)).trans (he1 k hk), hs2⟩

private theorem emitGlPosFold_spec {tables : List ShoutTableDecl} (n head : Nat) (hHead : head < n)
    (bs : List AtomId) (hBs : ∀ b ∈ bs, b.toNat < n)
    (fires validSup : Nat) (st : SlabBuild) (h2n : 2 * n ≤ st.nextWord)
    (hF : fires < st.nextWord) (hV : validSup < st.nextWord)
    (hTWf : ∀ t ∈ tables, t.WF st.nextWord) (hb : st.Bounded tables.length) :
    let (fOut, vOut, st') := emitGlPosFold (fun a => a) (fun a => n + a) head bs fires validSup st
    SlabStep st st' ∧ st'.Bounded tables.length ∧ fOut < st'.nextWord ∧ vOut < st'.nextWord ∧
    (∀ w, (∀ a < n, w a = 0#64 ∨ w a = 1#64) →
      (w fires = 0#64 ∨ w fires = 1#64) → (w validSup = 0#64 ∨ w validSup = 1#64) →
      st'.Sat tables w →
      w fOut = (if w fires = 1#64 ∧ ∀ b ∈ bs, w b.toNat = 1#64 then 1#64 else 0#64) ∧
      w vOut = (if w validSup = 1#64 ∧ ∀ b ∈ bs, w b.toNat = 1#64 ∧ (w (n + b.toNat)).toNat < (w (n + head)).toNat
                then 1#64 else 0#64)) ∧
    (∀ w, st.Sat tables w → ∃ w', (∀ k < st.nextWord, w' k = w k) ∧ st'.Sat tables w') := by
  induction bs generalizing fires validSup st with
  | nil =>
    refine ⟨SlabStep.refl st, hb, hF, hV, ?_, fun w hs => ⟨w, fun _ _ => rfl, hs⟩⟩
    intro w _ hFB hVB _
    constructor
    · rcases hFB with h | h <;> simp [h]
    · rcases hVB with h | h <;> simp [h]
  | cons b bs ih =>
    have hbLt : b.toNat < n := hBs b List.mem_cons_self
    have h1 := emitAnd_spec hF (by omega : b.toNat < st.nextWord) hTWf hb
    simp only [emitGlPosFold]
    rcases hE1 : emitAnd fires b.toNat st with ⟨fires1, st1⟩
    rw [hE1] at h1; dsimp only at h1 ⊢
    obtain ⟨hSt1, hBnd1, hF1B, hSnd1, hCmp1⟩ := h1
    have hTWf1 : ∀ t ∈ tables, t.WF st1.nextWord := fun t ht => shoutTable_wf_mono hSt1.le_next (hTWf t ht)
    have h2 := emitLtu64_spec (a := n + b.toNat) (b := n + head)
      (by have := hSt1.le_next; omega) (by have := hSt1.le_next; omega) hTWf1 hBnd1
    rcases hE2 : emitLtu64 (n + b.toNat) (n + head) st1 with ⟨lt, st2⟩
    rw [hE2] at h2; dsimp only at h2 ⊢
    obtain ⟨hSt2, hBnd2, hLtB, hSnd2, hCmp2⟩ := h2
    have hLe02 := Nat.le_trans hSt1.le_next hSt2.le_next
    have hTWf2 : ∀ t ∈ tables, t.WF st2.nextWord := fun t ht => shoutTable_wf_mono hLe02 (hTWf t ht)
    have h3 := emitAnd_spec (by omega : b.toNat < st2.nextWord) hLtB hTWf2 hBnd2
    rcases hE3 : emitAnd b.toNat lt st2 with ⟨posOk, st3⟩
    rw [hE3] at h3; dsimp only at h3 ⊢
    obtain ⟨hSt3, hBnd3, hPosOkB, hSnd3, hCmp3⟩ := h3
    have hLe03 := Nat.le_trans hLe02 hSt3.le_next
    have hTWf3 : ∀ t ∈ tables, t.WF st3.nextWord := fun t ht => shoutTable_wf_mono hLe03 (hTWf t ht)
    have h4 := emitAnd_spec (Nat.lt_of_lt_of_le hV hLe03) hPosOkB hTWf3 hBnd3
    rcases hE4 : emitAnd validSup posOk st3 with ⟨valid1, st4⟩
    rw [hE4] at h4; dsimp only at h4 ⊢
    obtain ⟨hSt4, hBnd4, hV1B, hSnd4, hCmp4⟩ := h4
    have hLe04 := Nat.le_trans hLe03 hSt4.le_next
    have hTWf4 : ∀ t ∈ tables, t.WF st4.nextWord := fun t ht => shoutTable_wf_mono hLe04 (hTWf t ht)
    have hRest := ih (fun x hx => hBs x (List.mem_cons_of_mem b hx)) fires1 valid1 st4
      (Nat.le_trans h2n hLe04) (Nat.lt_of_lt_of_le hF1B (Nat.le_trans hSt2.le_next (Nat.le_trans hSt3.le_next hSt4.le_next)))
      hV1B hTWf4 hBnd4
    rcases hE5 : emitGlPosFold (fun a => a) (fun a => n + a) head bs fires1 valid1 st4 with ⟨fOut, vOut, st5⟩
    rw [hE5] at hRest; dsimp only at hRest ⊢
    obtain ⟨hSt5, hBnd5, hFOutB, hVOutB, hSnd5, hCmp5⟩ := hRest
    refine ⟨hSt1.trans (hSt2.trans (hSt3.trans (hSt4.trans hSt5))), hBnd5, hFOutB, hVOutB, ?_, ?_⟩
    · intro w hBool hFB hVB hs5
      have hs4 := hSt5.sat hs5; have hs3 := hSt4.sat hs4; have hs2 := hSt3.sat hs3; have hs1 := hSt2.sat hs2
      have hF1Eq := hSnd1 w hs1
      have hLtEq := hSnd2 w hs2
      have hPosEq := hSnd3 w hs3
      have hV1Eq := hSnd4 w hs4
      have hbB := hBool b.toNat hbLt
      have hF1Bool : w fires1 = 0#64 ∨ w fires1 = 1#64 := by
        rw [hF1Eq]; rcases hFB with h | h <;> rcases hbB with b | b <;> simp [h, b]
      have hV1Bool : w valid1 = 0#64 ∨ w valid1 = 1#64 := by
        rw [hV1Eq, hPosEq, hLtEq]
        by_cases hlt : (w (n + b.toNat)).toNat < (w (n + head)).toNat <;>
          rcases hVB with v | v <;> rcases hbB with b | b <;> simp [hlt, v, b]
      obtain ⟨hFS, hVS⟩ := hSnd5 w hBool hF1Bool hV1Bool hs5
      constructor
      · rw [hFS, hF1Eq]
        rcases hFB with h | h <;> rcases hbB with b | b <;> simp [h, b]
      · rw [hVS, hV1Eq, hPosEq, hLtEq]
        by_cases hlt : (w (n + b.toNat)).toNat < (w (n + head)).toNat <;>
          rcases hVB with v | v <;> rcases hbB with b | b <;> simp [hlt, v, b]
    · intro w hs0
      obtain ⟨w1, he1, hs1⟩ := hCmp1 w hs0
      obtain ⟨w2, he2, hs2⟩ := hCmp2 w1 hs1
      obtain ⟨w3, he3, hs3⟩ := hCmp3 w2 hs2
      obtain ⟨w4, he4, hs4⟩ := hCmp4 w3 hs3
      obtain ⟨w5, he5, hs5⟩ := hCmp5 w4 hs4
      refine ⟨w5, fun k hk => ?_, hs5⟩
      have hk1 := Nat.lt_of_lt_of_le hk hSt1.le_next
      have hk2 := Nat.lt_of_lt_of_le hk1 hSt2.le_next
      have hk3 := Nat.lt_of_lt_of_le hk2 hSt3.le_next
      have hk4 := Nat.lt_of_lt_of_le hk3 hSt4.le_next
      rw [he5 k hk4, he4 k hk3, he3 k hk2, he2 k hk1, he1 k hk]

private theorem emitGlAtoms_spec (n arenaLogK : Nat) :
    ∀ (k : Nat), k ≤ n →
    ∀ (st : SlabBuild),
      4 * n + 2 ^ arenaLogK ≤ st.nextWord →
      st.Bounded 1 →
      let tbl : ShoutTableDecl := ⟨arenaLogK, 1, .witnessSlice (4 * n)⟩
      let st' := emitGlAtoms n k st
      SlabStep st st' ∧ st'.Bounded 1 ∧
      (∀ w, st'.Sat [tbl] w →
        ∀ a < k,
          (w a = 0#64 ∨ w a = 1#64) ∧
          (w (2 * n + a)).toNat < 2 ^ arenaLogK ∧
          w (3 * n + a) = w (4 * n + (w (2 * n + a)).toNat) ∧
          (w a = 1#64 → w (3 * n + a) = packGlRuleSummary (UInt32.ofNat a) true)) ∧
      (∀ w, st.Sat [tbl] w →
        (∀ a < k,
          (w a = 0#64 ∨ w a = 1#64) ∧
          (w (2 * n + a)).toNat < 2 ^ arenaLogK ∧
          w (3 * n + a) = w (4 * n + (w (2 * n + a)).toNat) ∧
          (w a = 1#64 → w (3 * n + a) = packGlRuleSummary (UInt32.ofNat a) true)) →
        ∃ w', (∀ m < st.nextWord, w' m = w m) ∧ st'.Sat [tbl] w') := by
  intro k
  let tbl : ShoutTableDecl := ⟨arenaLogK, 1, .witnessSlice (4 * n)⟩
  induction k with
  | zero =>
    intro _ st _ hb
    exact ⟨SlabStep.refl st, hb, fun _ _ _ ha => (by omega), fun w hs _ => ⟨w, fun _ _ => rfl, hs⟩⟩
  | succ k ih =>
    intro hk st hSize hb
    have hPow : 0 < 2 ^ arenaLogK := Nat.two_pow_pos _
    have hPrev := ih (by omega) st hSize hb
    simp only [emitGlAtoms]
    generalize emitGlAtoms n k st = st1 at hPrev ⊢; dsimp only at hPrev ⊢
    obtain ⟨hSt1, hBnd1, hSnd1, hCmp1⟩ := hPrev
    have hSize1 : 4 * n + 2 ^ arenaLogK ≤ st1.nextWord := Nat.le_trans hSize hSt1.le_next
    have hTWf1 : ∀ t ∈ [tbl], t.WF st1.nextWord := by
      intro t ht; simp only [List.mem_singleton] at ht; subst ht
      exact ⟨Nat.zero_lt_one, by simp [tbl]; omega⟩
    let st2 := pushAnd (assertBoolRow k) st1
    have hSt12 : SlabStep st1 st2 := pushAnd_step _ st1
    have hBnd2 : st2.Bounded 1 := pushAnd_bounded hBnd1
      ⟨slabLin_bounded_word (by omega), slabLin_bounded_const _ _, slabLin_bounded_zero _⟩
    have hBM := emitBit0ToMask_spec (by have := hSt12.le_next; omega : k < st2.nextWord) hTWf1 hBnd2
    rcases hEbm : emitBit0ToMask k st2 with ⟨mMask, st3⟩
    rw [hEbm] at hBM; dsimp only at hBM ⊢
    obtain ⟨hSt23, hBnd3, hMaskB, hBmSnd, hBmCmp⟩ := hBM
    have hSize3 : 4 * n + 2 ^ arenaLogK ≤ st3.nextWord := Nat.le_trans hSize1 (Nat.le_trans hSt12.le_next hSt23.le_next)
    let expected := packGlRuleSummary (UInt32.ofNat k) true
    let st4 := pushAnd (assertMaskedEqConstRow mMask (3 * n + k) expected) st3
    have hSt34 : SlabStep st3 st4 := pushAnd_step _ st3
    have hBnd4 : st4.Bounded 1 := pushAnd_bounded hBnd3
      ⟨slabLin_bounded_word hMaskB,
       slabLin_bounded_xor (slabLin_bounded_word (by omega)) (slabLin_bounded_const _ _),
       slabLin_bounded_zero _⟩
    let st5 := pushShout ⟨0, SlabLin.word (2 * n + k), [SlabLin.word (3 * n + k)]⟩ st4
    have hSt45 : SlabStep st4 st5 :=
      ⟨Nat.le_refl _, fun _ h => h, fun _ h => List.mem_cons_of_mem _ h⟩
    have hBnd5 : st5.Bounded 1 := ⟨hBnd4.1, fun rd hrd => by
      rcases List.mem_cons.mp hrd with rfl | hm
      · refine ⟨Nat.zero_lt_one, slabLin_bounded_word (by have := hSt34.le_next; have := hSt45.le_next; omega), fun v hv => ?_⟩
        simp only [List.mem_singleton] at hv; subst hv
        exact slabLin_bounded_word (by have := hSt34.le_next; have := hSt45.le_next; omega)
      · exact hBnd4.2 rd hm⟩
    refine ⟨hSt1.trans (hSt12.trans (hSt23.trans (hSt34.trans hSt45))), hBnd5, ?_, ?_⟩
    · intro w hs5 a ha
      have hs4 := hSt45.sat hs5; have hs3 := hSt34.sat hs4; have hs2 := hSt23.sat hs3; have hs1 := hSt12.sat hs2
      by_cases hak : a < k
      · exact hSnd1 w hs1 a hak
      · have rflA : a = k := by omega
        subst rflA
        have hBoolR := hs2.1 _ List.mem_cons_self
        dsimp only [assertBoolRow] at hBoolR
        rw [slabAndRow_sat_iff, slabLin_eval_word, slabLin_eval_const, slabLin_eval_zero] at hBoolR
        have hBool := bv_bool_of_and_not1 hBoolR
        have hMaskEq := hBmSnd w hBool hs3
        have hEqR := hs4.1 _ List.mem_cons_self
        dsimp only [assertMaskedEqConstRow] at hEqR
        rw [slabAndRow_sat_iff, slabLin_eval_word, slabLin_eval_xor, slabLin_eval_word,
          slabLin_eval_const, slabLin_eval_zero] at hEqR
        have hRd := hs5.2 _ List.mem_cons_self
        rcases hRd with ⟨decl, hGetD, _, hLtA, hValA⟩
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hGetD
        subst hGetD
        have hV0 := hValA 0 (by simp)
        simp only [List.getElem_cons_zero, slabLin_eval_word, ShoutTableDecl.entryWord,
          Nat.mul_one, Nat.add_zero] at hV0 hLtA
        refine ⟨hBool, hLtA, hV0, fun hk1 => ?_⟩
        rw [hMaskEq, hk1] at hEqR
        simp only [↓reduceIte, BitVec.allOnes_and] at hEqR
        exact (bitvec_xor_eq_zero_iff _ _).mp hEqR
    · intro w hs0 hCond
      obtain ⟨w1, hEq01, hs1⟩ := hCmp1 w hs0 (fun a ha => hCond a (by omega))
      have hK := hCond k (by omega)
      have hEqK : w1 k = w k := hEq01 k (by omega)
      have hEqA : w1 (2 * n + k) = w (2 * n + k) := hEq01 (2 * n + k) (by omega)
      have hEqV : w1 (3 * n + k) = w (3 * n + k) := hEq01 (3 * n + k) (by omega)
      have hBool1 : w1 k = 0#64 ∨ w1 k = 1#64 := by rw [hEqK]; exact hK.1
      have hs2 : st2.Sat [tbl] w1 := by
        refine ⟨fun r hr => ?_, hs1.2⟩
        rcases List.mem_cons.mp hr with rfl | hm
        · dsimp only [assertBoolRow]
          rw [slabAndRow_sat_iff, slabLin_eval_word, slabLin_eval_const, slabLin_eval_zero]
          rcases hBool1 with h | h <;> simp [h]
        · exact hs1.1 r hm
      obtain ⟨w3, hEq13, hs3⟩ := hBmCmp w1 hBool1 hs2
      have hEq03 : ∀ m < st.nextWord, w3 m = w m := fun m hm =>
        (hEq13 m (Nat.lt_of_lt_of_le hm hSt1.le_next)).trans (hEq01 m hm)
      have hMaskEq := hBmSnd w3 (by rw [hEq03 k (by omega)]; exact hK.1) hs3
      have hs4 : st4.Sat [tbl] w3 := by
        refine ⟨fun r hr => ?_, hs3.2⟩
        rcases List.mem_cons.mp hr with rfl | hm
        · dsimp only [assertMaskedEqConstRow]
          rw [slabAndRow_sat_iff, slabLin_eval_word, slabLin_eval_xor, slabLin_eval_word,
            slabLin_eval_const, slabLin_eval_zero, hMaskEq, hEq03 k (by omega), hEq03 (3 * n + k) (by omega)]
          rcases hK.1 with h0 | h1
          · simp [h0]
          · simp [h1, hK.2.2.2 h1, expected]
        · exact hs3.1 r hm
      refine ⟨w3, hEq03, hs4.1, fun rd hrd => ?_⟩
      rcases List.mem_cons.mp hrd with rfl | hm
      · refine ⟨tbl, rfl, rfl, ?_, fun j hj => ?_⟩
        · simpa [slabLin_eval_word, hEq03 (2 * n + k) (by omega)] using hK.2.1
        · have hj0 : j = 0 := by simp at hj; omega
          subst hj0
          simp only [List.getElem_cons_zero, slabLin_eval_word, tbl, ShoutTableDecl.entryWord,
            Nat.mul_one, Nat.add_zero, hEq03 (3 * n + k) (by omega), hEq03 (2 * n + k) (by omega)]
          rw [hEq03 (4 * n + (w (2 * n + k)).toNat) (by have := hK.2.1; omega)]
          exact hK.2.2.1
      · exact hs4.2 rd hm

private theorem emitGlRules_spec (n arenaLogK oneW : Nat) :
    ∀ (rules : List NormalRule) (startIdx : Nat) (st : SlabBuild),
      4 * n + 2 ^ arenaLogK ≤ st.nextWord →
      startIdx + rules.length ≤ 2 ^ arenaLogK →
      oneW < st.nextWord →
      (∀ r ∈ rules, r.concl.toNat < n ∧ (∀ b ∈ r.pos, b.toNat < n) ∧ (∀ d ∈ r.neg, d.toNat < n)) →
      st.Bounded 1 →
      let tbl : ShoutTableDecl := ⟨arenaLogK, 1, .witnessSlice (4 * n)⟩
      let st' := emitGlRules n (4 * n) oneW rules startIdx st
      SlabStep st st' ∧ st'.Bounded 1 ∧
      (∀ w, w oneW = 1#64 → (∀ a < n, w a = 0#64 ∨ w a = 1#64) → st'.Sat [tbl] w →
        ∀ (k : Nat) (hk : k < rules.length),
          let r := rules[k]'hk
          let firesB := r.neg.all (fun d => decide (w d.toNat = 0#64)) &&
            r.pos.all (fun b => decide (w b.toNat = 1#64))
          let validB := r.neg.all (fun d => decide (w d.toNat = 0#64)) &&
            r.pos.all (fun b => decide (w b.toNat = 1#64) && decide ((w (n + b.toNat)).toNat < (w (n + r.concl.toNat)).toNat))
          (firesB = true → w r.concl.toNat = 1#64) ∧
          w (4 * n + (startIdx + k)) = packGlRuleSummary r.concl validB) ∧
      (∀ w, w oneW = 1#64 → (∀ a < n, w a = 0#64 ∨ w a = 1#64) → st.Sat [tbl] w →
        (∀ (k : Nat) (hk : k < rules.length),
          let r := rules[k]'hk
          let firesB := r.neg.all (fun d => decide (w d.toNat = 0#64)) &&
            r.pos.all (fun b => decide (w b.toNat = 1#64))
          let validB := r.neg.all (fun d => decide (w d.toNat = 0#64)) &&
            r.pos.all (fun b => decide (w b.toNat = 1#64) && decide ((w (n + b.toNat)).toNat < (w (n + r.concl.toNat)).toNat))
          (firesB = true → w r.concl.toNat = 1#64) ∧
          w (4 * n + (startIdx + k)) = packGlRuleSummary r.concl validB) →
        ∃ w', (∀ m < st.nextWord, w' m = w m) ∧ st'.Sat [tbl] w') := by
  intro rules
  let tbl : ShoutTableDecl := ⟨arenaLogK, 1, .witnessSlice (4 * n)⟩
  induction rules with
  | nil =>
    intro startIdx st _ _ _ _ hb
    exact ⟨SlabStep.refl st, hb, fun _ _ _ _ _ hk => (by simp at hk), fun w _ _ hs _ => ⟨w, fun _ _ => rfl, hs⟩⟩
  | cons r rs ih =>
    intro startIdx st hSize hFit hOne hRBounds hb
    have hPow : 0 < 2 ^ arenaLogK := Nat.two_pow_pos _
    have hR0 := hRBounds r List.mem_cons_self
    have hTWf0 : ∀ t ∈ [tbl], t.WF st.nextWord := by
      intro t ht; simp only [List.mem_singleton] at ht; subst ht
      exact ⟨Nat.zero_lt_one, by simp [tbl]; omega⟩
    have hNeg := emitGlNegFold_spec n r.neg hR0.2.2 oneW st (by omega) hOne hTWf0 hb
    simp only [emitGlRules]
    rcases hEn : emitGlNegFold (fun a => a) r.neg oneW st with ⟨negOk, st1⟩
    rw [hEn] at hNeg; dsimp only at hNeg ⊢
    obtain ⟨hSt1, hBnd1, hNegB, hNegSnd, hNegCmp⟩ := hNeg
    have hTWf1 : ∀ t ∈ [tbl], t.WF st1.nextWord := fun t ht => shoutTable_wf_mono hSt1.le_next (hTWf0 t ht)
    have hPos := emitGlPosFold_spec n r.concl.toNat hR0.1 r.pos hR0.2.1 negOk negOk st1
      (by have := hSt1.le_next; omega) hNegB hNegB hTWf1 hBnd1
    rcases hEp : emitGlPosFold (fun a => a) (fun a => n + a) r.concl.toNat r.pos negOk negOk st1 with ⟨fires, validSup, st2⟩
    rw [hEp] at hPos; dsimp only at hPos ⊢
    obtain ⟨hSt2, hBnd2, hFiresB, hValidB, hPosSnd, hPosCmp⟩ := hPos
    have hLe02 := Nat.le_trans hSt1.le_next hSt2.le_next
    let st3 := pushAnd (assertImpliesBitRow fires r.concl.toNat) st2
    have hSt23 : SlabStep st2 st3 := pushAnd_step _ st2
    have hBnd3 : st3.Bounded 1 := pushAnd_bounded hBnd2
      ⟨slabLin_bounded_word hFiresB,
       slabLin_bounded_xor (slabLin_bounded_word (by omega)) (slabLin_bounded_const _ _),
       slabLin_bounded_zero _⟩
    let packLin := (SlabLin.const (BitVec.ofNat 64 r.concl.toNat)).xor (SlabLin.shift validSup (.sll 32))
    let st4 := pushAnd (SlabAndRow.eqLin (SlabLin.word (4 * n + startIdx)) packLin) st3
    have hSt34 : SlabStep st3 st4 := pushAnd_step _ st3
    have hBnd4 : st4.Bounded 1 := pushAnd_bounded hBnd3
      (slabAndRow_bounded_eqLin (slabLin_bounded_word (by simp at hFit; have := hSt23.le_next; omega))
        (slabLin_bounded_xor (slabLin_bounded_const _ _) (slabLin_bounded_shift _ hValidB)))
    have hRest := ih (startIdx + 1) st4 (Nat.le_trans hSize hLe02) (by simp at hFit; omega)
      (Nat.lt_of_lt_of_le hOne hLe02) (fun x hx => hRBounds x (List.mem_cons_of_mem r hx)) hBnd4
    rcases hEr : emitGlRules n (4 * n) oneW rs (startIdx + 1) st4 with st5
    rw [hEr] at hRest; dsimp only at hRest ⊢
    obtain ⟨hSt45, hBnd5, hRestSnd, hRestCmp⟩ := hRest
    refine ⟨hSt1.trans (hSt2.trans (hSt23.trans (hSt34.trans hSt45))), hBnd5, ?_, ?_⟩
    · intro w hOne1 hBool hs5 k hk
      have hs4 := hSt45.sat hs5; have hs3 := hSt34.sat hs4; have hs2 := hSt23.sat hs3; have hs1 := hSt2.sat hs2
      cases k with
      | zero =>
        have hNegEq := hNegSnd w hBool (Or.inr hOne1) hs1
        have hNegBool : w negOk = 0#64 ∨ w negOk = 1#64 := by rw [hNegEq]; split <;> simp
        obtain ⟨hFEq, hVEq⟩ := hPosSnd w hBool hNegBool hNegBool hs2
        have hFiresEq : w fires =
            if (r.neg.all (fun d => decide (w d.toNat = 0#64)) &&
                r.pos.all (fun b => decide (w b.toNat = 1#64))) = true then 1#64 else 0#64 := by
          rw [hFEq, hNegEq]
          by_cases hn : ∀ d ∈ r.neg, w d.toNat = 0#64 <;>
            by_cases hp : ∀ b ∈ r.pos, w b.toNat = 1#64 <;>
            simp [hOne1, hn, hp, List.all_eq_true]
        have hValidEq : w validSup =
            if (r.neg.all (fun d => decide (w d.toNat = 0#64)) &&
                r.pos.all (fun b => decide (w b.toNat = 1#64) &&
                  decide ((w (n + b.toNat)).toNat < (w (n + r.concl.toNat)).toNat))) = true
            then 1#64 else 0#64 := by
          rw [hVEq, hNegEq]
          by_cases hn : ∀ d ∈ r.neg, w d.toNat = 0#64 <;>
            by_cases hp : ∀ b ∈ r.pos, w b.toNat = 1#64 ∧ (w (n + b.toNat)).toNat < (w (n + r.concl.toNat)).toNat <;>
            simp [hOne1, hn, hp, List.all_eq_true]
        have hImpR := hs3.1 _ List.mem_cons_self
        dsimp only [assertImpliesBitRow] at hImpR
        rw [slabAndRow_sat_iff, slabLin_eval_word, slabLin_eval_xor, slabLin_eval_word,
          slabLin_eval_const, slabLin_eval_zero, hFiresEq] at hImpR
        have hPackR := hs4.1 _ List.mem_cons_self
        dsimp only [packLin] at hPackR
        rw [slabAndRow_sat_eqLin_iff, slabLin_eval_word, slabLin_eval_xor, slabLin_eval_const,
          slabLin_eval_shift, hValidEq] at hPackR
        simp only [SlabShiftOp.eval, show (32 : UInt8).toNat = 32 by decide,
          show ¬(32 ≥ 64) by decide, ↓reduceIte] at hPackR
        refine ⟨fun hFireT => ?_, ?_⟩
        · simp only [List.getElem_cons_zero] at hFireT ⊢
          rw [hFireT] at hImpR; simp only [↓reduceIte] at hImpR
          rcases hBool r.concl.toNat hR0.1 with hc0 | hc1
          · simp [hc0] at hImpR
          · exact hc1
        · simpa [packGlRuleSummary_eq_xor] using hPackR
      | succ k' =>
        have h := hRestSnd w hOne1 hBool hs5 k' (by simp at hk; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 k'] using h
    · intro w hOne1 hBool hs0 hCond
      obtain ⟨w1, he1, hs1⟩ := hNegCmp w hs0
      obtain ⟨w2, he2, hs2⟩ := hPosCmp w1 hs1
      have hEq02 : ∀ m < st.nextWord, w2 m = w m := fun m hm =>
        (he2 m (Nat.lt_of_lt_of_le hm hSt1.le_next)).trans (he1 m hm)
      have hBool2 : ∀ a < n, w2 a = 0#64 ∨ w2 a = 1#64 := fun a ha => by
        rw [hEq02 a (by omega)]; exact hBool a ha
      have hOne2 : w2 oneW = 1#64 := by rw [hEq02 oneW hOne]; exact hOne1
      have hNegEq := hNegSnd w2 hBool2 (Or.inr hOne2) (hSt2.sat hs2)
      have hNegBool : w2 negOk = 0#64 ∨ w2 negOk = 1#64 := by rw [hNegEq]; split <;> simp
      obtain ⟨hFEq, hVEq⟩ := hPosSnd w2 hBool2 hNegBool hNegBool hs2
      have hC0 := hCond 0 (by simp)
      simp only [List.getElem_cons_zero, Nat.add_zero] at hC0
      have hFiresEq : w2 fires =
          if (r.neg.all (fun d => decide (w d.toNat = 0#64)) &&
              r.pos.all (fun b => decide (w b.toNat = 1#64))) = true then 1#64 else 0#64 := by
        rw [hFEq, hNegEq]
        have hN : (∀ d ∈ r.neg, w2 d.toNat = 0#64) ↔ (∀ d ∈ r.neg, w d.toNat = 0#64) :=
          forall₂_congr fun d hd => by rw [hEq02 d.toNat (by have := hR0.2.2 d hd; omega)]
        have hP : (∀ b ∈ r.pos, w2 b.toNat = 1#64) ↔ (∀ b ∈ r.pos, w b.toNat = 1#64) :=
          forall₂_congr fun b hb => by rw [hEq02 b.toNat (by have := hR0.2.1 b hb; omega)]
        simp only [hN, hP]
        by_cases hn : ∀ d ∈ r.neg, w d.toNat = 0#64 <;>
          by_cases hp : ∀ b ∈ r.pos, w b.toNat = 1#64 <;>
          simp [hOne2, hn, hp, List.all_eq_true]
      have hValidEq : w2 validSup =
          if (r.neg.all (fun d => decide (w d.toNat = 0#64)) &&
              r.pos.all (fun b => decide (w b.toNat = 1#64) &&
                decide ((w (n + b.toNat)).toNat < (w (n + r.concl.toNat)).toNat))) = true
          then 1#64 else 0#64 := by
        rw [hVEq, hNegEq]
        have hN : (∀ d ∈ r.neg, w2 d.toNat = 0#64) ↔ (∀ d ∈ r.neg, w d.toNat = 0#64) :=
          forall₂_congr fun d hd => by rw [hEq02 d.toNat (by have := hR0.2.2 d hd; omega)]
        have hP : (∀ b ∈ r.pos, w2 b.toNat = 1#64 ∧ (w2 (n + b.toNat)).toNat < (w2 (n + r.concl.toNat)).toNat) ↔
            (∀ b ∈ r.pos, w b.toNat = 1#64 ∧ (w (n + b.toNat)).toNat < (w (n + r.concl.toNat)).toNat) :=
          forall₂_congr fun b hb => by
            have := hR0.2.1 b hb
            rw [hEq02 b.toNat (by omega), hEq02 (n + b.toNat) (by omega), hEq02 (n + r.concl.toNat) (by omega)]
        simp only [hN, hP]
        by_cases hn : ∀ d ∈ r.neg, w d.toNat = 0#64 <;>
          by_cases hp : ∀ b ∈ r.pos, w b.toNat = 1#64 ∧ (w (n + b.toNat)).toNat < (w (n + r.concl.toNat)).toNat <;>
          simp [hOne2, hn, hp, List.all_eq_true]
      have hs3 : st3.Sat [tbl] w2 := by
        refine ⟨fun row hrow => ?_, hs2.2⟩
        rcases List.mem_cons.mp hrow with rfl | hm
        · dsimp only [assertImpliesBitRow]
          rw [slabAndRow_sat_iff, slabLin_eval_word, slabLin_eval_xor, slabLin_eval_word,
            slabLin_eval_const, slabLin_eval_zero, hFiresEq, hEq02 r.concl.toNat (by omega)]
          split
          · rename_i hf; simp [hC0.1 hf]
          · simp
        · exact hs2.1 row hm
      have hs4 : st4.Sat [tbl] w2 := by
        refine ⟨fun row hrow => ?_, hs3.2⟩
        rcases List.mem_cons.mp hrow with rfl | hm
        · dsimp only [packLin]
          rw [slabAndRow_sat_eqLin_iff, slabLin_eval_word, slabLin_eval_xor, slabLin_eval_const,
            slabLin_eval_shift, hEq02 (4 * n + startIdx) (by simp at hFit; omega), hValidEq]
          simp only [SlabShiftOp.eval, show (32 : UInt8).toNat = 32 by decide,
            show ¬(32 ≥ 64) by decide, ↓reduceIte, ← packGlRuleSummary_eq_xor]
          exact hC0.2
        · exact hs3.1 row hm
      have hCondRest : ∀ (k : Nat) (hk : k < rs.length),
          let r' := rs[k]'hk
          let firesB := r'.neg.all (fun d => decide (w2 d.toNat = 0#64)) &&
            r'.pos.all (fun b => decide (w2 b.toNat = 1#64))
          let validB := r'.neg.all (fun d => decide (w2 d.toNat = 0#64)) &&
            r'.pos.all (fun b => decide (w2 b.toNat = 1#64) &&
              decide ((w2 (n + b.toNat)).toNat < (w2 (n + r'.concl.toNat)).toNat))
          (firesB = true → w2 r'.concl.toNat = 1#64) ∧
          w2 (4 * n + (startIdx + 1 + k)) = packGlRuleSummary r'.concl validB := by
        intro k hk
        have hRk := hRBounds (rs[k]'hk) (List.mem_cons_of_mem r (List.getElem_mem hk))
        have hCk := hCond (k + 1) (by simp; omega)
        simp only [List.getElem_cons_succ] at hCk
        have hIdxEq : startIdx + 1 + k = startIdx + (k + 1) := by omega
        dsimp only
        rw [hIdxEq, hEq02 (4 * n + (startIdx + (k + 1))) (by simp at hFit; omega),
          hEq02 (rs[k]'hk).concl.toNat (by omega)]
        have hNegEqK : (rs[k]'hk).neg.all (fun d => decide (w2 d.toNat = 0#64)) =
            (rs[k]'hk).neg.all (fun d => decide (w d.toNat = 0#64)) := by
          apply list_all_congr; intro d hd
          rw [hEq02 d.toNat (by have := hRk.2.2 d hd; omega)]
        have hPosEqK : (rs[k]'hk).pos.all (fun b => decide (w2 b.toNat = 1#64)) =
            (rs[k]'hk).pos.all (fun b => decide (w b.toNat = 1#64)) := by
          apply list_all_congr; intro b hb
          rw [hEq02 b.toNat (by have := hRk.2.1 b hb; omega)]
        have hValEqK : (rs[k]'hk).pos.all (fun b => decide (w2 b.toNat = 1#64) &&
              decide ((w2 (n + b.toNat)).toNat < (w2 (n + (rs[k]'hk).concl.toNat)).toNat)) =
            (rs[k]'hk).pos.all (fun b => decide (w b.toNat = 1#64) &&
              decide ((w (n + b.toNat)).toNat < (w (n + (rs[k]'hk).concl.toNat)).toNat)) := by
          apply list_all_congr; intro b hb
          have := hRk.2.1 b hb
          rw [hEq02 b.toNat (by omega), hEq02 (n + b.toNat) (by omega), hEq02 (n + (rs[k]'hk).concl.toNat) (by omega)]
        rw [hNegEqK, hPosEqK, hValEqK]
        exact hCk
      obtain ⟨w5, he45, hs5⟩ := hRestCmp w2 hOne2 hBool2 hs4 hCondRest
      exact ⟨w5, fun m hm => (he45 m (Nat.lt_of_lt_of_le hm hLe02)).trans (hEq02 m hm), hs5⟩

private theorem emitArenaZeroPad_spec (arenaOffset arenaLogK startIdx : Nat) :
    ∀ (count : Nat) (st : SlabBuild),
      arenaOffset + 2 ^ arenaLogK ≤ st.nextWord →
      startIdx + count ≤ 2 ^ arenaLogK →
      st.Bounded 1 →
      let tbl : ShoutTableDecl := ⟨arenaLogK, 1, .witnessSlice arenaOffset⟩
      let st' := emitArenaZeroPad arenaOffset startIdx count st
      SlabStep st st' ∧ st'.Bounded 1 ∧
      (∀ w, st'.Sat [tbl] w ↔
        (st.Sat [tbl] w ∧ ∀ j < count, w (arenaOffset + startIdx + j) = 0#64)) := by
  intro count
  let tbl : ShoutTableDecl := ⟨arenaLogK, 1, .witnessSlice arenaOffset⟩
  induction count with
  | zero =>
    intro st _ _ hb
    exact ⟨SlabStep.refl st, hb, fun w => ⟨fun hs => ⟨hs, fun _ h => (by omega)⟩, fun h => h.1⟩⟩
  | succ c ih =>
    intro st hSize hFit hb
    have hPrev := ih st hSize (by omega) hb
    simp only [emitArenaZeroPad]
    generalize emitArenaZeroPad arenaOffset startIdx c st = st1 at hPrev ⊢; dsimp only at hPrev ⊢
    obtain ⟨hSt1, hBnd1, hIff1⟩ := hPrev
    have hSize1 : arenaOffset + 2 ^ arenaLogK ≤ st1.nextWord := Nat.le_trans hSize hSt1.le_next
    let st2 := pushAnd (SlabAndRow.eqLin (SlabLin.word (arenaOffset + startIdx + c)) SlabLin.zero) st1
    have hSt12 : SlabStep st1 st2 := pushAnd_step _ st1
    have hBnd2 : st2.Bounded 1 := pushAnd_bounded hBnd1
      (slabAndRow_bounded_eqLin (slabLin_bounded_word (by omega)) (slabLin_bounded_zero _))
    refine ⟨hSt1.trans hSt12, hBnd2, fun w => ?_⟩
    constructor
    · intro hs2
      have hZ := hs2.1 _ List.mem_cons_self
      rw [slabAndRow_sat_eqLin_iff, slabLin_eval_word, slabLin_eval_zero] at hZ
      obtain ⟨hs0, hPrevZ⟩ := (hIff1 w).mp (hSt12.sat hs2)
      refine ⟨hs0, fun j hj => ?_⟩
      by_cases hjc : j < c
      · exact hPrevZ j hjc
      · have : j = c := (by omega)
        subst this; exact hZ
    · rintro ⟨hs0, hAllZ⟩
      have hs1 := (hIff1 w).mpr ⟨hs0, fun j hj => hAllZ j (by omega)⟩
      refine ⟨fun r hr => ?_, hs1.2⟩
      rcases List.mem_cons.mp hr with rfl | hm
      · rw [slabAndRow_sat_eqLin_iff, slabLin_eval_word, slabLin_eval_zero]; exact hAllZ c (by omega)
      · exact hs1.1 r hm

/-- **Well-Formedness Theorem (`emitGlSlabCircuit_wf`)**:
    For every well-formed normal logic program `P`, `emitGlSlabCircuit P` satisfies `SlabCircuit.WF`. -/
theorem emitGlSlabCircuit_wf (P : NormalProgram) (hWf : P.wf = true) :
    (emitGlSlabCircuit P).WF := by
  let n := P.numAtoms
  let m := P.rules.length
  let arenaLogK := evenLog2AtLeast2 m
  let arenaSize := 2 ^ arenaLogK
  let st0 : SlabBuild := { nextWord := 4 * n + arenaSize }
  have hBnd0 : st0.Bounded 1 := ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  have hA := emitGlAtoms_spec n arenaLogK n (Nat.le_refl n) st0 (Nat.le_refl _) hBnd0
  simp only [emitGlSlabCircuit]
  generalize emitGlAtoms n n st0 = st1 at hA ⊢; dsimp only at hA ⊢
  obtain ⟨hSt1, hBnd1, _, _⟩ := hA
  have hTWf1 : ∀ t ∈ [ShoutTableDecl.mk arenaLogK 1 (.witnessSlice (4 * n))], t.WF st1.nextWord := by
    intro t ht; simp only [List.mem_singleton] at ht; subst ht
    exact ⟨Nat.zero_lt_one, by dsimp only [st0, arenaSize] at *; simp only [Nat.mul_one]; have := hSt1.le_next; omega⟩
  have hOne := emitConst_spec 1#64 st1 hTWf1 hBnd1
  rcases hE1 : emitConst 1#64 st1 with ⟨oneW, st2⟩
  rw [hE1] at hOne; dsimp only at hOne ⊢
  obtain ⟨hSt2, hBnd2, hOneB, _, _⟩ := hOne
  have hFit : 0 + P.rules.length ≤ 2 ^ arenaLogK := by simpa using evenLog2AtLeast2_le_pow m
  have hR := emitGlRules_spec n arenaLogK oneW P.rules 0 st2
    (Nat.le_trans (Nat.le_refl _) (Nat.le_trans hSt1.le_next hSt2.le_next))
    hFit hOneB (fun r hr => wf_rule_bounds hWf hr) hBnd2
  generalize emitGlRules n (4 * n) oneW P.rules 0 st2 = st3 at hR ⊢; dsimp only at hR ⊢
  obtain ⟨hSt3, hBnd3, _, _⟩ := hR
  have hP := emitArenaZeroPad_spec (4 * n) arenaLogK m (arenaSize - m) st3
    (Nat.le_trans (Nat.le_refl _) (Nat.le_trans hSt1.le_next (Nat.le_trans hSt2.le_next hSt3.le_next)))
    (by have : m ≤ arenaSize := evenLog2AtLeast2_le_pow m; omega) hBnd3
  generalize emitArenaZeroPad (4 * n) m (arenaSize - m) st3 = st4 at hP ⊢; dsimp only at hP ⊢
  obtain ⟨hSt4, hBnd4, _⟩ := hP
  have hLe04 : 4 * n + arenaSize ≤ st4.nextWord :=
    Nat.le_trans hSt1.le_next (Nat.le_trans hSt2.le_next (Nat.le_trans hSt3.le_next hSt4.le_next))
  have hPow : 0 < arenaSize := Nat.two_pow_pos _
  refine ⟨fun idx hi => by dsimp only; have := List.mem_range.mp hi; omega,
    fun r hr => hBnd4.1 r (List.mem_reverse.mp hr),
    fun _ h => (by cases h),
    fun t ht => by simp only [List.mem_singleton] at ht; subst ht; exact ⟨Nat.zero_lt_one, by dsimp only; simp only [Nat.mul_one]; omega⟩,
    fun rd hrd => hBnd4.2 rd (List.mem_reverse.mp hrd)⟩

/-- **Master GL `SlabCircuit` Soundness & Completeness (`glSlabCircuit_sat_iff_isGlEquilibrium`)**:
    For every well-formed normal logic program `P` (with `P.rules.length < 2^64`) and interpretation `M`
    vanishing outside `0 .. P.numAtoms - 1`, `emitGlSlabCircuit P` is satisfiable on `pubIoOfModel`
    IF AND ONLY IF `M` is a 2-valued Gelfond–Lifschitz stable equilibrium (`IsGlEquilibrium P M`)! -/
theorem glSlabCircuit_sat_iff_isGlEquilibrium (P : NormalProgram) (hWf : P.wf = true)
    (hRulesLt : P.rules.length < 2 ^ 64)
    (M : AtomSet) (hOut : ∀ a, P.numAtoms ≤ a.toNat → M a = false) :
    (∃ w, SlabCircuit.Sat (emitGlSlabCircuit P) (pubIoOfModel P.numAtoms M) w) ↔
      IsGlEquilibrium P M := by
  let n := P.numAtoms
  let m := P.rules.length
  let arenaLogK := evenLog2AtLeast2 m
  let arenaSize := 2 ^ arenaLogK
  let tbl : ShoutTableDecl := ⟨arenaLogK, 1, .witnessSlice (4 * n)⟩
  let st0 : SlabBuild := { nextWord := 4 * n + arenaSize }
  have hPow : 0 < arenaSize := Nat.two_pow_pos _
  have hBnd0 : st0.Bounded 1 := ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  have hNumLt32 : n < 2 ^ 32 := wf_numAtoms_lt hWf
  have hA := emitGlAtoms_spec n arenaLogK n (Nat.le_refl n) st0 (Nat.le_refl _) hBnd0
  simp only [emitGlSlabCircuit]
  generalize emitGlAtoms n n st0 = st1 at hA ⊢; dsimp only at hA ⊢
  obtain ⟨hSt1, hBnd1, hAtomSnd, hAtomCmp⟩ := hA
  have hTWf1 : ∀ t ∈ [tbl], t.WF st1.nextWord := by
    intro t ht; simp only [List.mem_singleton] at ht; subst ht
    exact ⟨Nat.zero_lt_one, by dsimp only [tbl, st0, arenaSize] at *; simp only [Nat.mul_one]; have := hSt1.le_next; omega⟩
  have hOne := emitConst_spec 1#64 st1 hTWf1 hBnd1
  rcases hE1 : emitConst 1#64 st1 with ⟨oneW, st2⟩
  rw [hE1] at hOne; dsimp only at hOne ⊢
  obtain ⟨hSt2, hBnd2, hOneB, hOneSnd, hOneCmp⟩ := hOne
  have hFit : 0 + P.rules.length ≤ 2 ^ arenaLogK := by simpa using evenLog2AtLeast2_le_pow m
  have hR := emitGlRules_spec n arenaLogK oneW P.rules 0 st2
    (Nat.le_trans (Nat.le_refl _) (Nat.le_trans hSt1.le_next hSt2.le_next))
    hFit hOneB (fun r hr => wf_rule_bounds hWf hr) hBnd2
  generalize emitGlRules n (4 * n) oneW P.rules 0 st2 = st3 at hR ⊢; dsimp only at hR ⊢
  obtain ⟨hSt3, hBnd3, hRuleSnd, hRuleCmp⟩ := hR
  have hP := emitArenaZeroPad_spec (4 * n) arenaLogK m (arenaSize - m) st3
    (Nat.le_trans (Nat.le_refl _) (Nat.le_trans hSt1.le_next (Nat.le_trans hSt2.le_next hSt3.le_next)))
    (by have := evenLog2AtLeast2_le_pow m; omega) hBnd3
  generalize emitArenaZeroPad (4 * n) m (arenaSize - m) st3 = st4 at hP ⊢; dsimp only at hP ⊢
  obtain ⟨hSt4, _, hPadIff⟩ := hP
  have hUint32Rt : ∀ a < n, (UInt32.ofNat a).toNat = a := fun a ha => by
    change (BitVec.ofNat 32 a).toNat = a
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  constructor
  · rintro ⟨w, hPubLen, hPubAll, hAnd, _, hSh⟩
    have hs4 : st4.Sat [tbl] w :=
      ⟨fun r hr => hAnd r (List.mem_reverse.mpr hr), fun rd hrd => hSh rd (List.mem_reverse.mpr hrd)⟩
    obtain ⟨hs3, hPadZ⟩ := (hPadIff w).mp hs4
    have hs2 := hSt3.sat hs3; have hs1 := hSt2.sat hs2
    have hOne1 : w oneW = 1#64 := hOneSnd w hs2
    have hAtAll := hAtomSnd w hs1
    have hBool : ∀ a < n, w a = 0#64 ∨ w a = 1#64 := fun a ha => (hAtAll a ha).1
    have hMWord : ∀ a : AtomId, a.toNat < n → w a.toNat = if M a then 1#64 else 0#64 := by
      intro a ha
      have hP := hPubAll a.toNat (by simp [pubIoOfModel]; exact ha) (by simp; exact ha)
      simp only [List.getElem_range, pubIoOfModel, List.getElem_map, UInt32.ofNat_toNat] at hP
      exact hP
    have hMWordNat : ∀ a < n, w a = if M (UInt32.ofNat a) then 1#64 else 0#64 := by
      intro a ha
      have := hMWord (UInt32.ofNat a) (by rw [hUint32Rt a ha]; exact ha)
      rwa [hUint32Rt a ha] at this
    have hRulesAll := hRuleSnd w hOne1 hBool hs3
    let rankFn : AtomId → Word64 := fun a => if a.toNat < n then w (n + a.toNat) else 0#64
    let suppFn : AtomId → Nat := fun a => if a.toNat < n then (w (2 * n + a.toNat)).toNat else 0
    let borrowFn : Nat → Nat → Word64 := fun i j =>
      match P.rules[i]? with
      | none => 0#64
      | some r =>
        match r.pos[j]? with
        | none => 0#64
        | some b => borrowWord (rankFn b) (rankFn r.concl)
    let validFn : Nat → Bool := fun i =>
      match P.rules[i]? with
      | none => false
      | some r =>
        r.neg.all (fun d => decide (w d.toNat = 0#64)) &&
        r.pos.all (fun b => decide (w b.toNat = 1#64) &&
          decide ((w (n + b.toNat)).toNat < (w (n + r.concl.toNat)).toNat))
    let arena : List Word64 := (List.range arenaSize).map fun i => w (4 * n + i)
    apply rankedReasonsZk_gl_sound (cert := ⟨rankFn, suppFn, borrowFn, validFn, arena⟩)
    refine ⟨hWf, hOut, ?_, ?_, ?_, ?_, ?_⟩
    · intro r hr
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hr
      have hRk := wf_rule_bounds hWf hr
      have hCl := (hRulesAll k hk).1
      unfold WordAndRowSat
      by_cases hf : fires M M (P.rules[k]'hk) = true
      · obtain ⟨hp, hn⟩ := fires_iff.mp hf
        have hFiresB : ((P.rules[k]'hk).neg.all (fun d => decide (w d.toNat = 0#64)) &&
            (P.rules[k]'hk).pos.all (fun b => decide (w b.toNat = 1#64))) = true := by
          simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
          exact ⟨fun d hd => by rw [hMWord d (hRk.2.2 d hd), hn d hd]; rfl,
            fun b hb => by rw [hMWord b (hRk.2.1 b hb), hp b hb]; rfl⟩
        have hHead1 := hCl hFiresB
        rw [hMWord _ hRk.1] at hHead1
        cases hMc : M (P.rules[k]'hk).concl
        · simp [hMc] at hHead1
        · simp [hf]
      · simp [hf]
    · simp only [arena, List.length_map, List.length_range]
      exact evenLog2AtLeast2_le_pow m
    · intro i hi
      have hRi := wf_rule_bounds hWf (List.getElem_mem hi)
      have hIltA : i < arenaSize := Nat.lt_of_lt_of_le hi (evenLog2AtLeast2_le_pow m)
      have hArenaI : arena[i]? = some (w (4 * n + i)) := by
        simp [arena, List.getElem?_map, List.getElem?_range hIltA]
      have hPackI := (hRulesAll i hi).2
      simp only [Nat.zero_add] at hPackI
      have hValDef : validFn i =
          ((P.rules[i]'hi).neg.all (fun d => decide (w d.toNat = 0#64)) &&
           (P.rules[i]'hi).pos.all (fun b => decide (w b.toNat = 1#64) &&
             decide ((w (n + b.toNat)).toNat < (w (n + (P.rules[i]'hi).concl.toNat)).toNat))) := by
        simp [validFn, List.getElem?_eq_getElem hi]
      refine ⟨by dsimp only; rw [hArenaI, hPackI, hValDef], fun hV => ?_⟩
      dsimp only at hV
      rw [hValDef] at hV
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hV
      refine ⟨fun d hd => ?_, fun j hj => ?_⟩
      · have h0 := hV.1 d hd
        rw [hMWord d (hRi.2.2 d hd)] at h0
        cases hMd : M d; rfl; simp [hMd] at h0
      · let hb := (P.rules[i]'hi).pos[j]'hj
        have hbMem : hb ∈ (P.rules[i]'hi).pos := List.getElem_mem hj
        obtain ⟨h1, hlt⟩ := hV.2 hb hbMem
        have hMb : M hb = true := by
          rw [hMWord hb (hRi.2.1 hb hbMem)] at h1
          cases hM : M hb; simp [hM] at h1; rfl
        refine ⟨hMb, ?_⟩
        dsimp only
        have hBDef : borrowFn i j = borrowWord (rankFn hb) (rankFn (P.rules[i]'hi).concl) := by
          simp [borrowFn, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, hb]
        rw [hBDef]
        have hLtR : (rankFn hb).toNat < (rankFn (P.rules[i]'hi).concl).toNat := by
          simpa [rankFn, n, hRi.2.1 hb hbMem, hRi.1] using hlt
        simpa [hLtR] using ltu64Gadget_complete (rankFn hb) (rankFn (P.rules[i]'hi).concl)
    · intro i hGe hLt
      dsimp only at hLt ⊢
      simp only [arena, List.length_map, List.length_range] at hLt
      rw [show arena[i]? = some (w (4 * n + i)) by simp [arena, List.getElem?_map, List.getElem?_range hLt]]
      have hZ := hPadZ (i - m) (by omega)
      have hIdx : 4 * n + m + (i - m) = 4 * n + i := by omega
      rw [hIdx] at hZ; rw [hZ]
    · intro a hMa
      have haLt : a.toNat < n := by
        by_cases hlt : a.toNat < n
        · exact hlt
        · have := hOut a (by omega); rw [hMa] at this; cases this
      obtain ⟨_, hLtA, hEqVal, hMatch⟩ := hAtAll a.toNat haLt
      have hSuppEq : suppFn a = (w (2 * n + a.toNat)).toNat := by simp [suppFn, haLt]
      dsimp only
      rw [hSuppEq]
      have hArGet : arena[(w (2 * n + a.toNat)).toNat]? = some (w (4 * n + (w (2 * n + a.toNat)).toNat)) := by
        simp [arena, arenaSize, List.getElem?_map, List.getElem?_range hLtA]
      rw [hArGet, ← hEqVal, hMatch (by rw [hMWord a haLt, hMa]; rfl), UInt32.ofNat_toNat]
  · intro hEq
    obtain ⟨cert, hValid⟩ := rankedReasonsZk_gl_complete hWf hEq
    rcases hValid with ⟨_, _, hCl, _, hRulesV, hPadV, hQueriesV⟩
    let validBool : Nat → Bool := fun i =>
      match P.rules[i]? with
      | none => false
      | some r =>
        r.neg.all (fun d => !M d) &&
        r.pos.all (fun b => M b && decide ((cert.rankT b).toNat < (cert.rankT r.concl).toNat))
    let arenaVal : Nat → Word64 := fun i =>
      match P.rules[i]? with
      | none => 0#64
      | some r => packGlRuleSummary r.concl (validBool i)
    let suppNat : Nat → Nat := fun a =>
      if M (UInt32.ofNat a) then cert.support (UInt32.ofNat a) else 0
    have hSuppLtM : ∀ a < n, M (UInt32.ofNat a) = true →
        cert.support (UInt32.ofNat a) < m ∧
        arenaVal (cert.support (UInt32.ofNat a)) = packGlRuleSummary (UInt32.ofNat a) true := by
      intro a ha hMa
      have hQ := hQueriesV (UInt32.ofNat a) hMa
      let idx := cert.support (UInt32.ofNat a)
      have hIdxLtA : idx < cert.ruleArena.length :=
        Decidable.byContradiction fun hge => by rw [List.getElem?_eq_none (by omega)] at hQ; cases hQ
      have hIdxLtM : idx < m := by
        by_cases hlt : idx < m
        · exact hlt
        · have hZ := hPadV idx (by omega) hIdxLtA
          rw [hZ, Option.some.injEq] at hQ
          exact False.elim (packGlRuleSummary_ne_zero _ hQ.symm)
      obtain ⟨hArenaI, hValI⟩ := hRulesV idx hIdxLtM
      rw [hArenaI, Option.some.injEq] at hQ
      obtain ⟨hHeadEq, hFlagT⟩ := packGlRuleSummary_bit32_eq_true hQ
      obtain ⟨hNegT, hPosT⟩ := hValI hFlagT
      have hValidBT : validBool idx = true := by
        simp only [validBool, List.getElem?_eq_getElem hIdxLtM, Bool.and_eq_true, List.all_eq_true,
          Bool.not_eq_true', decide_eq_true_eq]
        refine ⟨hNegT, fun b hb => ?_⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
        obtain ⟨hMb, hLtu⟩ := hPosT j hj
        have hLtuS := ltu64Gadget_sound hLtu
        refine ⟨hMb, ?_⟩
        by_cases hlt : (cert.rankT ((P.rules[idx]'hIdxLtM).pos[j]'hj)).toNat <
            (cert.rankT (P.rules[idx]'hIdxLtM).concl).toNat
        · exact hlt
        · simp [hlt] at hLtuS
      refine ⟨hIdxLtM, ?_⟩
      change arenaVal idx = _
      simp only [arenaVal, List.getElem?_eq_getElem hIdxLtM, hHeadEq, hValidBT]
    have hSuppLt : ∀ a < n, suppNat a < arenaSize ∧ suppNat a < 2 ^ 64 := by
      intro a ha
      dsimp only [suppNat]
      split
      · rename_i hMa
        have hlt := (hSuppLtM a ha hMa).1
        exact ⟨Nat.lt_of_lt_of_le hlt (evenLog2AtLeast2_le_pow m), Nat.lt_trans hlt hRulesLt⟩
      · exact ⟨Nat.two_pow_pos _, by decide⟩
    let w0 : Nat → Word64 := fun k =>
      if k < n then (if M (UInt32.ofNat k) then 1#64 else 0#64)
      else if k < 2 * n then cert.rankT (UInt32.ofNat (k - n))
      else if k < 3 * n then BitVec.ofNat 64 (suppNat (k - 2 * n))
      else if k < 4 * n then arenaVal (suppNat (k - 3 * n))
      else if k < 4 * n + arenaSize then arenaVal (k - 4 * n)
      else 0#64
    have hw0M : ∀ a < n, w0 a = if M (UInt32.ofNat a) then 1#64 else 0#64 := fun a ha => by
      simp [w0, ha]
    have hw0R : ∀ a < n, w0 (n + a) = cert.rankT (UInt32.ofNat a) := fun a ha => by
      simp [w0, show ¬ (n + a < n) by omega, show n + a < 2 * n by omega]
    have hw0SA : ∀ a < n, (w0 (2 * n + a)).toNat = suppNat a := fun a ha => by
      simp only [w0, show ¬ (2 * n + a < n) by omega, show ¬ (2 * n + a < 2 * n) by omega,
        show 2 * n + a < 3 * n by omega, ↓reduceIte, Nat.add_sub_cancel_left, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (hSuppLt a ha).2
    have hw0SV : ∀ a < n, w0 (3 * n + a) = arenaVal (suppNat a) := fun a ha => by
      simp [w0, show ¬ (3 * n + a < n) by omega, show ¬ (3 * n + a < 2 * n) by omega,
        show ¬ (3 * n + a < 3 * n) by omega, show 3 * n + a < 4 * n by omega]
    have hw0Ar : ∀ i < arenaSize, w0 (4 * n + i) = arenaVal i := fun i hi => by
      simp [w0, show ¬ (4 * n + i < n) by omega, show ¬ (4 * n + i < 2 * n) by omega,
        show ¬ (4 * n + i < 3 * n) by omega, show ¬ (4 * n + i < 4 * n) by omega,
        show 4 * n + i < 4 * n + arenaSize by omega]
    have hs0 : st0.Sat [tbl] w0 := ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
    have hAtomCond : ∀ a < n,
        (w0 a = 0#64 ∨ w0 a = 1#64) ∧ (w0 (2 * n + a)).toNat < 2 ^ arenaLogK ∧
        w0 (3 * n + a) = w0 (4 * n + (w0 (2 * n + a)).toNat) ∧
        (w0 a = 1#64 → w0 (3 * n + a) = packGlRuleSummary (UInt32.ofNat a) true) := by
      intro a ha
      have ⟨hSLtA, _⟩ := hSuppLt a ha
      refine ⟨by rw [hw0M a ha]; split <;> simp, by rw [hw0SA a ha]; exact hSLtA, ?_, ?_⟩
      · rw [hw0SA a ha, hw0SV a ha, hw0Ar (suppNat a) hSLtA]
      · intro h1
        rw [hw0M a ha] at h1
        cases hMa : M (UInt32.ofNat a)
        · simp [hMa] at h1
        · rw [hw0SV a ha]; simp only [suppNat, hMa, ↓reduceIte]; exact (hSuppLtM a ha hMa).2
    obtain ⟨w1, hEq01, hs1⟩ := hAtomCmp w0 hs0 hAtomCond
    obtain ⟨w2, hEq12, hs2⟩ := hOneCmp w1 hs1
    have hEq02 : ∀ k < st0.nextWord, w2 k = w0 k := fun k hk =>
      (hEq12 k (Nat.lt_of_lt_of_le hk hSt1.le_next)).trans (hEq01 k hk)
    have hOne2 : w2 oneW = 1#64 := hOneSnd w2 hs2
    have hBool2 : ∀ a < n, w2 a = 0#64 ∨ w2 a = 1#64 := fun a ha => by
      rw [hEq02 a (by dsimp only [st0]; omega), hw0M a ha]; split <;> simp
    have hM2 : ∀ a : AtomId, a.toNat < n → w2 a.toNat = if M a then 1#64 else 0#64 := fun a ha => by
      rw [hEq02 a.toNat (by dsimp only [st0]; omega), hw0M a.toNat ha, UInt32.ofNat_toNat]
    have hR2 : ∀ a : AtomId, a.toNat < n → w2 (n + a.toNat) = cert.rankT a := fun a ha => by
      rw [hEq02 (n + a.toNat) (by dsimp only [st0]; omega), hw0R a.toNat ha, UInt32.ofNat_toNat]
    have hRuleCond : ∀ (k : Nat) (hk : k < P.rules.length),
        let r := P.rules[k]'hk
        let firesB := r.neg.all (fun d => decide (w2 d.toNat = 0#64)) &&
          r.pos.all (fun b => decide (w2 b.toNat = 1#64))
        let validB := r.neg.all (fun d => decide (w2 d.toNat = 0#64)) &&
          r.pos.all (fun b => decide (w2 b.toNat = 1#64) &&
            decide ((w2 (n + b.toNat)).toNat < (w2 (n + r.concl.toNat)).toNat))
        (firesB = true → w2 r.concl.toNat = 1#64) ∧
        w2 (4 * n + (0 + k)) = packGlRuleSummary r.concl validB := by
      intro k hk
      have hRk := wf_rule_bounds hWf (List.getElem_mem hk)
      have hNegEq : (P.rules[k]'hk).neg.all (fun d => decide (w2 d.toNat = 0#64)) =
          (P.rules[k]'hk).neg.all (fun d => !M d) := by
        apply list_all_congr; intro d hd
        rw [hM2 d (hRk.2.2 d hd)]; cases M d <;> decide
      have hPosEq : (P.rules[k]'hk).pos.all (fun b => decide (w2 b.toNat = 1#64)) =
          (P.rules[k]'hk).pos.all M := by
        apply list_all_congr; intro b hb
        rw [hM2 b (hRk.2.1 b hb)]; cases M b <;> decide
      have hValEq : (P.rules[k]'hk).pos.all (fun b => decide (w2 b.toNat = 1#64) &&
            decide ((w2 (n + b.toNat)).toNat < (w2 (n + (P.rules[k]'hk).concl.toNat)).toNat)) =
          (P.rules[k]'hk).pos.all (fun b => M b &&
            decide ((cert.rankT b).toNat < (cert.rankT (P.rules[k]'hk).concl).toNat)) := by
        apply list_all_congr; intro b hb
        rw [hM2 b (hRk.2.1 b hb), hR2 b (hRk.2.1 b hb), hR2 _ hRk.1]
        cases M b <;> simp
      constructor
      · intro hF
        rw [hNegEq, hPosEq] at hF
        have hFires : fires M M (P.rules[k]'hk) = true := by
          simp only [fires, Bool.and_eq_true] at hF ⊢; exact ⟨hF.2, hF.1⟩
        have hClK := hCl (P.rules[k]'hk) (List.getElem_mem hk)
        simp only [hFires, ↓reduceIte, WordAndRowSat, BitVec.xor_zero] at hClK
        rw [hM2 _ hRk.1]
        cases hMc : M (P.rules[k]'hk).concl
        · simp [hMc] at hClK
        · rfl
      · simp only [Nat.zero_add]
        have hkLtA : k < arenaSize := Nat.lt_of_lt_of_le hk (evenLog2AtLeast2_le_pow m)
        rw [hEq02 (4 * n + k) (by dsimp only [st0]; omega), hw0Ar k hkLtA]
        simp only [arenaVal, validBool, List.getElem?_eq_getElem hk, hNegEq, hValEq]
    obtain ⟨w3, hEq23, hs3⟩ := hRuleCmp w2 hOne2 hBool2 hs2 hRuleCond
    have hEq03 : ∀ k < st0.nextWord, w3 k = w0 k := fun k hk =>
      (hEq23 k (Nat.lt_of_lt_of_le hk (Nat.le_trans hSt1.le_next hSt2.le_next))).trans (hEq02 k hk)
    have hs4 : st4.Sat [tbl] w3 := (hPadIff w3).mpr ⟨hs3, fun j hj => by
      have hIdx : 4 * n + m + j = 4 * n + (m + j) := by omega
      rw [hIdx, hEq03 (4 * n + (m + j)) (by dsimp only [st0]; omega), hw0Ar (m + j) (by omega)]
      simp [arenaVal, List.getElem?_eq_none (by omega : m ≤ m + j)]⟩
    refine ⟨w3, by simp [pubIoOfModel], fun k hk hkw => ?_,
      fun r hr => hs4.1 r (List.mem_reverse.mp hr), fun _ h => (by cases h),
      fun rd hrd => hs4.2 rd (List.mem_reverse.mp hrd)⟩
    have hkn : k < n := by simpa using hkw
    simp only [List.getElem_range, pubIoOfModel, List.getElem_map]
    rw [hEq03 k (by dsimp only [st0]; omega), hw0M k hkn]

/-! ## 6. Part B.2 — 3-Valued Van Gelder Well-Founded `SlabCircuit` (`emitWfsSlabCircuit`) -/

/-- Canonical public I/O vector for `emitWfsSlabCircuit`: `[t 0, u 0, t 1, u 1, ...]` as `0#64` / `1#64`. -/
def pubIoOfStatuses (n : Nat) (st : AtomId → WfStatus) : List Word64 :=
  (List.range n).flatMap fun a =>
    match st (UInt32.ofNat a) with
    | .supported   => [1#64, 1#64]
    | .undefined   => [0#64, 1#64]
    | .unsupported => [0#64, 0#64]

private theorem pubIoOfStatuses_length (n : Nat) (st : AtomId → WfStatus) :
    (pubIoOfStatuses n st).length = 2 * n := by
  unfold pubIoOfStatuses
  suffices ∀ (l : List Nat),
      (l.flatMap fun a => match st (UInt32.ofNat a) with
        | .supported => [1#64, 1#64] | .undefined => [0#64, 1#64] | .unsupported => [0#64, 0#64]).length =
      2 * l.length by
    simpa [List.length_range] using this (List.range n)
  intro l
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, ih, List.length_cons]
    cases st (UInt32.ofNat x) <;> simp <;> omega

private theorem pubIoOfStatuses_getElem (n : Nat) (st : AtomId → WfStatus) {a : Nat} (ha : a < n) :
    (pubIoOfStatuses n st)[2 * a]'(by rw [pubIoOfStatuses_length]; omega) =
      (if st (UInt32.ofNat a) == .supported then 1#64 else 0#64) ∧
    (pubIoOfStatuses n st)[2 * a + 1]'(by rw [pubIoOfStatuses_length]; omega) =
      (if st (UInt32.ofNat a) != .unsupported then 1#64 else 0#64) := by
  have hGen : ∀ (m : Nat) (ha' : a < m),
      let l := (List.range m).flatMap fun x =>
        match st (UInt32.ofNat x) with
        | .supported => [1#64, 1#64] | .undefined => [0#64, 1#64] | .unsupported => [0#64, 0#64]
      l[2 * a]? = some (if st (UInt32.ofNat a) == .supported then 1#64 else 0#64) ∧
      l[2 * a + 1]? = some (if st (UInt32.ofNat a) != .unsupported then 1#64 else 0#64) := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ m ih =>
      intro ha'
      have hLenM : ((List.range m).flatMap fun x =>
        match st (UInt32.ofNat x) with
        | .supported => [1#64, 1#64] | .undefined => [0#64, 1#64] | .unsupported => [0#64, 0#64]).length = 2 * m :=
        pubIoOfStatuses_length m st
      simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      by_cases hlt : a < m
      · obtain ⟨h1, h2⟩ := ih hlt
        rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
        exact ⟨h1, h2⟩
      · have rflA : a = m := by omega
        subst rflA
        rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hLenM,
          Nat.sub_self, show 2 * a + 1 - 2 * a = 1 by omega]
        cases st (UInt32.ofNat a) <;> simp
  obtain ⟨h1, h2⟩ := hGen n ha
  have hLenN := pubIoOfStatuses_length n st
  unfold pubIoOfStatuses at hLenN ⊢
  rw [List.getElem?_eq_getElem (by rw [hLenN]; omega), Option.some.injEq] at h1
  rw [List.getElem?_eq_getElem (by rw [hLenN]; omega), Option.some.injEq] at h2
  exact ⟨h1, h2⟩

private def emitWfsAtoms (n : Nat) : Nat → SlabBuild → SlabBuild
  | 0, st => st
  | k + 1, st =>
    let st1 := emitWfsAtoms n k st
    let tW := 2 * k
    let uW := 2 * k + 1
    let stAddr := 5 * n + k
    let stVal  := 6 * n + k
    let suAddr := 7 * n + k
    let suVal  := 8 * n + k
    let st2 := pushAnd (assertImpliesBitRow tW uW) (pushAnd (assertBoolRow uW) (pushAnd (assertBoolRow tW) st1))
    let (tMask, st3) := emitBit0ToMask tW st2
    let (uMask, st4) := emitBit0ToMask uW st3
    let (maskedT, st5) := emitMaskConst stVal 0x1_FFFFFFFF#64 st4
    let st6 := pushAnd (assertMaskedEqConstRow tMask maskedT (BitVec.ofNat 64 k ||| (1#64 <<< 32))) st5
    let (maskedU, st7) := emitMaskConst suVal 0x2_FFFFFFFF#64 st6
    let st8 := pushAnd (assertMaskedEqConstRow uMask maskedU (BitVec.ofNat 64 k ||| (1#64 <<< 33))) st7
    let st9 := pushShout ⟨0, SlabLin.word stAddr, [SlabLin.word stVal]⟩ st8
    pushShout ⟨0, SlabLin.word suAddr, [SlabLin.word suVal]⟩ st9

private def emitWfsPosFold (n head : Nat) :
    List AtomId → Nat → Nat → Nat → Nat → SlabBuild → Nat × Nat × Nat × Nat × SlabBuild
  | [], fires, vT, vU, blk, st => (fires, vT, vU, blk, st)
  | b :: bs, fires, vT, vU, blk, st =>
    let ba := b.toNat
    let (fires1, st1) := emitAnd fires (2 * ba) st
    let (lex, st2) := emitLexLt64 (2 * n + ba) (3 * n + ba) (2 * n + head) (3 * n + head) st1
    let (posTOk, st3) := emitAnd (2 * ba) lex st2
    let (vT1, st4) := emitAnd vT posTOk st3
    let (ltU, st5) := emitLtu64 (4 * n + ba) (4 * n + head) st4
    let (posUOk, st6) := emitAnd (2 * ba + 1) ltU st5
    let (vU1, st7) := emitAnd vU posUOk st6
    let (leS, st8) := emitLeq64 (2 * n + ba) (2 * n + head) st7
    let (notU, st9) := emitNotBit (2 * ba + 1) st8
    let (blkP, st10) := emitAnd notU leS st9
    let (blk1, st11) := emitOr blk blkP st10
    emitWfsPosFold n head bs fires1 vT1 vU1 blk1 st11

private def emitWfsNegFold (n head : Nat) :
    List AtomId → Nat → Nat → Nat → Nat → SlabBuild → Nat × Nat × Nat × Nat × SlabBuild
  | [], fires, vT, vU, blk, st => (fires, vT, vU, blk, st)
  | d :: ds, fires, vT, vU, blk, st =>
    let da := d.toNat
    let (fires1, st1) := emitAndNot1 fires (2 * da + 1) st
    let (ltS, st2) := emitLtu64 (2 * n + da) (2 * n + head) st1
    let (negTOk, st3) := emitAndNot1 ltS (2 * da + 1) st2
    let (vT1, st4) := emitAnd vT negTOk st3
    let (vU1, st5) := emitAndNot1 vU (2 * da) st4
    let (leS, st6) := emitLeq64 (2 * n + da) (2 * n + head) st5
    let (blkN, st7) := emitAnd (2 * da) leS st6
    let (blk1, st8) := emitOr blk blkN st7
    emitWfsNegFold n head ds fires1 vT1 vU1 blk1 st8

private def emitWfsRules (n arenaOffset zeroW oneW : Nat) :
    List NormalRule → Nat → SlabBuild → SlabBuild
  | [], _, st => st
  | r :: rs, i, st =>
    let head := r.concl.toNat
    let (f1, vt1, vu1, blk1, st1) := emitWfsPosFold n head r.pos oneW oneW oneW zeroW st
    let (f2, vt2, vu2, blk2, st2) := emitWfsNegFold n head r.neg f1 vt1 vu1 blk1 st1
    let st3 := pushAnd (assertImpliesBitRow f2 (2 * head)) st2
    let st4 := pushAnd (assertOrBitsRow (2 * head + 1) blk2) st3
    let packLin := (SlabLin.const (BitVec.ofNat 64 r.concl.toNat)).xor
      ((SlabLin.shift vt2 (.sll 32)).xor (SlabLin.shift vu2 (.sll 33)))
    let st5 := pushAnd (SlabAndRow.eqLin (SlabLin.word (arenaOffset + i)) packLin) st4
    emitWfsRules n arenaOffset zeroW oneW rs (i + 1) st5

/-- Emit the complete Law-#1 `SlabCircuit` (`SLBC` v1) verifying the unique 3-valued Van Gelder
    well-founded fixpoint for normal logic program `P`:
    * `2a`, `2a + 1` (`0 .. 2n - 1`): public `(t[a], u[a])` (`pubIoWords = List.range (2 * n)`);
    * `2n + a`, `3n + a`, `4n + a`: private `stage[a]`, `rankT[a]`, `rankU[a]`;
    * `5n + a`, `6n + a`, `7n + a`, `8n + a`: private `(suppTAddr, suppTVal, suppUAddr, suppUVal)`;
    * `9n .. 9n + arenaSize - 1`: write-once `.witnessSlice` `SelfShout` rule-summary arena! -/
def emitWfsSlabCircuit (P : NormalProgram) : SlabCircuit :=
  let n := P.numAtoms
  let m := P.rules.length
  let arenaLogK := evenLog2AtLeast2 m
  let arenaSize := 2 ^ arenaLogK
  let arenaOffset := 9 * n
  let st0 : SlabBuild := { nextWord := arenaOffset + arenaSize }
  let st1 := emitWfsAtoms n n st0
  let (zeroW, st2) := emitConst 0#64 st1
  let (oneW, st3) := emitConst 1#64 st2
  let st4 := emitWfsRules n arenaOffset zeroW oneW P.rules 0 st3
  let st5 := emitArenaZeroPad arenaOffset m (arenaSize - m) st4
  { numWords := st5.nextWord
    pubIoWords := List.range (2 * n)
    andRows := st5.revAndRows.reverse
    mulRows := []
    shoutTables := [⟨arenaLogK, 1, .witnessSlice arenaOffset⟩]
    shoutReads := st5.revShoutReads.reverse }

/-- Canonical `SLBC` v1 binary bytes for 3-valued Van Gelder well-founded verification of `P`. -/
def encodeWfsSlabCircuitSlbc (P : NormalProgram) : ByteArray :=
  encodeSlabCircuitSlbc (emitWfsSlabCircuit P)

/-! Exact costs of the three-column WFS emitter. The lookup table
here uses an even address width, unlike the dual and single emitters. -/
private def Grows (s t : SlabBuild) (words rows reads : Nat) : Prop :=
  t.nextWord = s.nextWord + words ∧ t.revAndRows.length = s.revAndRows.length + rows ∧
  t.revShoutReads.length = s.revShoutReads.length + reads

private theorem wfsAtomSize (n k : Nat) (s : SlabBuild) :
    Grows s (emitWfsAtoms n k s) (4*k) (9*k) (2*k) := by
  induction k with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ k ih =>
    rw [emitWfsAtoms]
    obtain ⟨a,b,c⟩ := ih
    simp only [Grows, pushAnd, pushShout, emitMaskConst, emitBit0ToMask, List.length_cons]
    omega

private theorem wfsPosSize (n h : Nat) (xs : List AtomId) (a b c d : Nat) (s : SlabBuild) :
    Grows s (emitWfsPosFold n h xs a b c d s).2.2.2.2 (20*xs.length) (20*xs.length) 0 := by
  induction xs generalizing a b c d s with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons x xs ih =>
    rw [emitWfsPosFold]
    simp only [Grows] at ih ⊢
    rw [(ih _ _ _ _ _).1, (ih _ _ _ _ _).2.1, (ih _ _ _ _ _).2.2]
    simp only [pushAnd, emitAnd, emitOr, emitNotBit, emitLexLt64, emitLtu64,
      emitEq64, emitLeq64, List.length_cons]
    refine ⟨?_,?_,True.intro⟩ <;> omega

private theorem wfsNegSize (n h : Nat) (xs : List AtomId) (a b c d : Nat) (s : SlabBuild) :
    Grows s (emitWfsNegFold n h xs a b c d s).2.2.2.2 (10*xs.length) (10*xs.length) 0 := by
  induction xs generalizing a b c d s with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons x xs ih =>
    rw [emitWfsNegFold]
    simp only [Grows] at ih ⊢
    rw [(ih _ _ _ _ _).1, (ih _ _ _ _ _).2.1, (ih _ _ _ _ _).2.2]
    simp only [pushAnd, emitAnd, emitOr, emitAndNot1, emitLtu64, emitLeq64,
      List.length_cons]
    refine ⟨?_,?_,True.intro⟩ <;> omega

private theorem wfsRuleSize (n off z o : Nat) (rs : List NormalRule) (i : Nat) (s : SlabBuild) :
    let cost := 20*(rs.map fun r => r.pos.length).sum + 10*(rs.map fun r => r.neg.length).sum
    Grows s (emitWfsRules n off z o rs i s) cost (cost+3*rs.length) 0 := by
  induction rs generalizing i s with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons r rs ih =>
    rw [emitWfsRules]
    dsimp only
    have hp := wfsPosSize n r.concl.toNat r.pos o o o z s
    generalize emitWfsPosFold n r.concl.toNat r.pos o o o z s = p at hp ⊢
    have hn := wfsNegSize n r.concl.toNat r.neg p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
    generalize emitWfsNegFold _ _ _ _ _ _ _ _ = q at hn ⊢
    simp only [Grows, List.length_cons, List.map_cons, List.sum_cons] at hp hn ih ⊢
    obtain ⟨hw,hr,hs⟩ := ih (i+1) (pushAnd (SlabAndRow.eqLin (SlabLin.word (off+i))
      ((SlabLin.const (BitVec.ofNat 64 r.concl.toNat)).xor
        ((SlabLin.shift q.2.1 (.sll 32)).xor (SlabLin.shift q.2.2.1 (.sll 33)))))
      (pushAnd (assertOrBitsRow (2*r.concl.toNat+1) q.2.2.2.1)
      (pushAnd (assertImpliesBitRow q.1 (2*r.concl.toNat)) q.2.2.2.2)))
    rw [hw,hr,hs]
    simp only [pushAnd,List.length_cons]
    omega

private theorem wfsPadSize (off m k : Nat) (s : SlabBuild) :
    Grows s (emitArenaZeroPad off m k s) 0 k 0 := by
  induction k with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ k ih =>
    rw [emitArenaZeroPad]
    obtain ⟨a,b,c⟩ := ih
    simp only [Grows, pushAnd, List.length_cons]
    omega

theorem emitWfsTripleRankCircuit_size (P : NormalProgram) :
    let c := emitWfsSlabCircuit P
    let m := P.rules.length
    let arena := 2 ^ evenLog2AtLeast2 m
    let lits := 20*(P.rules.map fun r => r.pos.length).sum + 10*(P.rules.map fun r => r.neg.length).sum
    c.numWords = 13*P.numAtoms + arena + 2 + lits ∧
    c.allAndRows.length = 9*P.numAtoms + 2 + lits + 3*m + (arena-m) ∧ c.mulRows = [] ∧
    c.allShoutReads.length = 2*P.numAtoms ∧ c.pubIoWords.length = 2*P.numAtoms := by
  let n := P.numAtoms
  let m := P.rules.length
  let size := 2 ^ evenLog2AtLeast2 m
  let s : SlabBuild := ⟨9*n+size,[],[]⟩
  let a := emitWfsAtoms n n s
  let z := emitConst 0#64 a
  let o := emitConst 1#64 z.2
  let r := emitWfsRules n (9*n) z.1 o.1 P.rules 0 o.2
  let b := emitArenaZeroPad (9*n) m (size-m) r
  have ha : Grows s a (4*n) (9*n) (2*n) := wfsAtomSize n n s
  have hz : Grows a o.2 2 2 0 := ⟨rfl,rfl,rfl⟩
  have hr := wfsRuleSize n (9*n) z.1 o.1 P.rules 0 o.2
  have hb : Grows r b 0 (size-m) 0 := wfsPadSize _ _ _ _
  let l := 20*(P.rules.map fun r => r.pos.length).sum + 10*(P.rules.map fun r => r.neg.length).sum
  change Grows o.2 r l (l+3*m) 0 at hr
  change b.nextWord = 13*n + size + 2 + l ∧ ([] ++ b.revAndRows.reverse).length =
    9*n + 2 + l + 3*m + (size-m) ∧ ([] : List SlabMul64Row) = [] ∧
    ([] ++ b.revShoutReads.reverse).length = 2*n ∧ (List.range (2*n)).length = 2*n
  simp only [Grows, s, List.length_nil, List.nil_append, List.length_reverse, List.length_range] at ha hz hr hb ⊢
  refine ⟨?_,?_,True.intro,?_,True.intro⟩ <;> omega

/-! ### WFS Sub-Builder Proofs -/

private theorem emitWfsAtoms_spec (n arenaLogK : Nat) :
    ∀ (k : Nat), k ≤ n →
    ∀ (st : SlabBuild),
      9 * n + 2 ^ arenaLogK ≤ st.nextWord →
      st.Bounded 1 →
      let tbl : ShoutTableDecl := ⟨arenaLogK, 1, .witnessSlice (9 * n)⟩
      let st' := emitWfsAtoms n k st
      SlabStep st st' ∧ st'.Bounded 1 ∧
      (∀ w, st'.Sat [tbl] w →
        ∀ a < k,
          (w (2 * a) = 0#64 ∨ w (2 * a) = 1#64) ∧
          (w (2 * a + 1) = 0#64 ∨ w (2 * a + 1) = 1#64) ∧
          (w (2 * a) = 1#64 → w (2 * a + 1) = 1#64) ∧
          (w (5 * n + a)).toNat < 2 ^ arenaLogK ∧
          w (6 * n + a) = w (9 * n + (w (5 * n + a)).toNat) ∧
          (w (2 * a) = 1#64 → (w (6 * n + a) &&& 0x1_FFFFFFFF#64) = (BitVec.ofNat 64 a ||| (1#64 <<< 32))) ∧
          (w (7 * n + a)).toNat < 2 ^ arenaLogK ∧
          w (8 * n + a) = w (9 * n + (w (7 * n + a)).toNat) ∧
          (w (2 * a + 1) = 1#64 → (w (8 * n + a) &&& 0x2_FFFFFFFF#64) = (BitVec.ofNat 64 a ||| (1#64 <<< 33)))) ∧
      (∀ w, st.Sat [tbl] w →
        (∀ a < k,
          (w (2 * a) = 0#64 ∨ w (2 * a) = 1#64) ∧
          (w (2 * a + 1) = 0#64 ∨ w (2 * a + 1) = 1#64) ∧
          (w (2 * a) = 1#64 → w (2 * a + 1) = 1#64) ∧
          (w (5 * n + a)).toNat < 2 ^ arenaLogK ∧
          w (6 * n + a) = w (9 * n + (w (5 * n + a)).toNat) ∧
          (w (2 * a) = 1#64 → (w (6 * n + a) &&& 0x1_FFFFFFFF#64) = (BitVec.ofNat 64 a ||| (1#64 <<< 32))) ∧
          (w (7 * n + a)).toNat < 2 ^ arenaLogK ∧
          w (8 * n + a) = w (9 * n + (w (7 * n + a)).toNat) ∧
          (w (2 * a + 1) = 1#64 → (w (8 * n + a) &&& 0x2_FFFFFFFF#64) = (BitVec.ofNat 64 a ||| (1#64 <<< 33)))) →
        ∃ w', (∀ m < st.nextWord, w' m = w m) ∧ st'.Sat [tbl] w') := by
  intro k
  let tbl : ShoutTableDecl := ⟨arenaLogK, 1, .witnessSlice (9 * n)⟩
  induction k with
  | zero =>
    intro _ st _ hb
    exact ⟨SlabStep.refl st, hb, fun _ _ _ ha => (by omega), fun w hs _ => ⟨w, fun _ _ => rfl, hs⟩⟩
  | succ k ih =>
    intro hk st hSize hb
    have hPow : 0 < 2 ^ arenaLogK := Nat.two_pow_pos _
    have hPrev := ih (by omega) st hSize hb
    simp only [emitWfsAtoms]
    generalize emitWfsAtoms n k st = st1 at hPrev ⊢; dsimp only at hPrev ⊢
    obtain ⟨hSt1, hBnd1, hSnd1, hCmp1⟩ := hPrev
    have hSize1 : 9 * n + 2 ^ arenaLogK ≤ st1.nextWord := Nat.le_trans hSize hSt1.le_next
    have hTWf1 : ∀ t ∈ [tbl], t.WF st1.nextWord := by
      intro t ht; simp only [List.mem_singleton] at ht; subst ht
      exact ⟨Nat.zero_lt_one, by simp [tbl]; omega⟩
    let st2 := pushAnd (assertImpliesBitRow (2 * k) (2 * k + 1))
      (pushAnd (assertBoolRow (2 * k + 1)) (pushAnd (assertBoolRow (2 * k)) st1))
    have hSt12 : SlabStep st1 st2 :=
      (pushAnd_step _ st1).trans ((pushAnd_step _ _).trans (pushAnd_step _ _))
    have hBnd2 : st2.Bounded 1 :=
      pushAnd_bounded (pushAnd_bounded (pushAnd_bounded hBnd1
        ⟨slabLin_bounded_word (by omega), slabLin_bounded_const _ _, slabLin_bounded_zero _⟩)
        ⟨slabLin_bounded_word (by dsimp only [pushAnd]; omega), slabLin_bounded_const _ _, slabLin_bounded_zero _⟩)
        ⟨slabLin_bounded_word (by dsimp only [pushAnd]; omega),
         slabLin_bounded_xor (slabLin_bounded_word (by dsimp only [pushAnd]; omega)) (slabLin_bounded_const _ _),
         slabLin_bounded_zero _⟩
    have hTM := emitBit0ToMask_spec (by have := hSt12.le_next; omega : 2 * k < st2.nextWord) hTWf1 hBnd2
    rcases hEtm : emitBit0ToMask (2 * k) st2 with ⟨tMask, st3⟩
    rw [hEtm] at hTM; dsimp only at hTM ⊢
    obtain ⟨hSt23, hBnd3, hTMaskB, hTmSnd, hTmCmp⟩ := hTM
    have hTWf3 : ∀ t ∈ [tbl], t.WF st3.nextWord := fun t ht => shoutTable_wf_mono hSt23.le_next (hTWf1 t ht)
    have hSize3 : 9 * n + 2 ^ arenaLogK ≤ st3.nextWord := Nat.le_trans hSize1 hSt23.le_next
    have hUM := emitBit0ToMask_spec (by omega : 2 * k + 1 < st3.nextWord) hTWf3 hBnd3
    rcases hEum : emitBit0ToMask (2 * k + 1) st3 with ⟨uMask, st4⟩
    rw [hEum] at hUM; dsimp only at hUM ⊢
    obtain ⟨hSt34, hBnd4, hUMaskB, hUmSnd, hUmCmp⟩ := hUM
    have hTWf4 : ∀ t ∈ [tbl], t.WF st4.nextWord := fun t ht => shoutTable_wf_mono hSt34.le_next (hTWf3 t ht)
    have hSize4 : 9 * n + 2 ^ arenaLogK ≤ st4.nextWord := Nat.le_trans hSize3 hSt34.le_next
    have hMT := emitMaskConst_spec (by omega : 6 * n + k < st4.nextWord) 0x1_FFFFFFFF#64 hTWf4 hBnd4
    rcases hEmt : emitMaskConst (6 * n + k) 0x1_FFFFFFFF#64 st4 with ⟨maskedT, st5⟩
    rw [hEmt] at hMT; dsimp only at hMT ⊢
    obtain ⟨hSt45, hBnd5, hMaskedTB, hMtSnd, hMtCmp⟩ := hMT
    have hSize5 : 9 * n + 2 ^ arenaLogK ≤ st5.nextWord := Nat.le_trans hSize4 hSt45.le_next
    let st6 := pushAnd (assertMaskedEqConstRow tMask maskedT (BitVec.ofNat 64 k ||| (1#64 <<< 32))) st5
    have hSt56 : SlabStep st5 st6 := pushAnd_step _ st5
    have hBnd6 : st6.Bounded 1 := pushAnd_bounded hBnd5
      ⟨slabLin_bounded_word (Nat.lt_of_lt_of_le hTMaskB (Nat.le_trans hSt34.le_next hSt45.le_next)),
       slabLin_bounded_xor (slabLin_bounded_word hMaskedTB) (slabLin_bounded_const _ _),
       slabLin_bounded_zero _⟩
    have hTWf6 : ∀ t ∈ [tbl], t.WF st6.nextWord := fun t ht => shoutTable_wf_mono hSt45.le_next (hTWf4 t ht)
    have hMU := emitMaskConst_spec (by have := hSt56.le_next; omega : 8 * n + k < st6.nextWord) 0x2_FFFFFFFF#64 hTWf6 hBnd6
    rcases hEmu : emitMaskConst (8 * n + k) 0x2_FFFFFFFF#64 st6 with ⟨maskedU, st7⟩
    rw [hEmu] at hMU; dsimp only at hMU ⊢
    obtain ⟨hSt67, hBnd7, hMaskedUB, hMuSnd, hMuCmp⟩ := hMU
    have hSize7 : 9 * n + 2 ^ arenaLogK ≤ st7.nextWord := Nat.le_trans hSize5 hSt67.le_next
    let st8 := pushAnd (assertMaskedEqConstRow uMask maskedU (BitVec.ofNat 64 k ||| (1#64 <<< 33))) st7
    have hSt78 : SlabStep st7 st8 := pushAnd_step _ st7
    have hBnd8 : st8.Bounded 1 := pushAnd_bounded hBnd7
      ⟨slabLin_bounded_word (Nat.lt_of_lt_of_le hUMaskB (Nat.le_trans hSt45.le_next hSt67.le_next)),
       slabLin_bounded_xor (slabLin_bounded_word hMaskedUB) (slabLin_bounded_const _ _),
       slabLin_bounded_zero _⟩
    let st9 := pushShout ⟨0, SlabLin.word (5 * n + k), [SlabLin.word (6 * n + k)]⟩ st8
    let st10 := pushShout ⟨0, SlabLin.word (7 * n + k), [SlabLin.word (8 * n + k)]⟩ st9
    have hSt810 : SlabStep st8 st10 :=
      ⟨Nat.le_refl _, fun _ h => h, fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)⟩
    have hBnd10 : st10.Bounded 1 := ⟨hBnd8.1, fun rd hrd => by
      rcases List.mem_cons.mp hrd with rfl | hrd'
      · refine ⟨Nat.zero_lt_one, slabLin_bounded_word (by have := hSt78.le_next; have := hSt810.le_next; omega), fun v hv => ?_⟩
        simp only [List.mem_singleton] at hv; subst hv
        exact slabLin_bounded_word (by have := hSt78.le_next; have := hSt810.le_next; omega)
      · rcases List.mem_cons.mp hrd' with rfl | hm
        · refine ⟨Nat.zero_lt_one, slabLin_bounded_word (by have := hSt78.le_next; have := hSt810.le_next; omega), fun v hv => ?_⟩
          simp only [List.mem_singleton] at hv; subst hv
          exact slabLin_bounded_word (by have := hSt78.le_next; have := hSt810.le_next; omega)
        · exact hBnd8.2 rd hm⟩
    refine ⟨hSt1.trans (hSt12.trans (hSt23.trans (hSt34.trans (hSt45.trans (hSt56.trans (hSt67.trans (hSt78.trans hSt810))))))),
      hBnd10, ?_, ?_⟩
    · intro w hs10 a ha
      have hs8 := hSt810.sat hs10; have hs7 := hSt78.sat hs8; have hs6 := hSt67.sat hs7
      have hs5 := hSt56.sat hs6; have hs4 := hSt45.sat hs5; have hs3 := hSt34.sat hs4
      have hs2 := hSt23.sat hs3; have hs1 := hSt12.sat hs2
      by_cases hak : a < k
      · exact hSnd1 w hs1 a hak
      · have rflA : a = k := by omega
        subst rflA
        have hImpR := hs2.1 _ List.mem_cons_self
        have hUBR := hs2.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
        have hTBR := hs2.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        dsimp only [assertBoolRow] at hTBR hUBR
        rw [slabAndRow_sat_iff, slabLin_eval_word, slabLin_eval_const, slabLin_eval_zero] at hTBR hUBR
        have hTB := bv_bool_of_and_not1 hTBR
        have hUB := bv_bool_of_and_not1 hUBR
        dsimp only [assertImpliesBitRow] at hImpR
        rw [slabAndRow_sat_iff, slabLin_eval_word, slabLin_eval_xor, slabLin_eval_word,
          slabLin_eval_const, slabLin_eval_zero] at hImpR
        have hImp : w (2 * a) = 1#64 → w (2 * a + 1) = 1#64 := by
          intro ht1; rw [ht1] at hImpR; rcases hUB with u0 | u1; simp [u0] at hImpR; exact u1
        have hTMaskEq := hTmSnd w hTB hs3
        have hUMaskEq := hUmSnd w hUB hs4
        have hMTVal := hMtSnd w hs5
        have hMUVal := hMuSnd w hs7
        have hEqTR := hs6.1 _ List.mem_cons_self
        have hEqUR := hs8.1 _ List.mem_cons_self
        dsimp only [assertMaskedEqConstRow] at hEqTR hEqUR
        rw [slabAndRow_sat_iff, slabLin_eval_word, slabLin_eval_xor, slabLin_eval_word,
          slabLin_eval_const, slabLin_eval_zero] at hEqTR hEqUR
        have hRdU := hs10.2 _ List.mem_cons_self
        have hRdT := hs10.2 _ (List.mem_cons_of_mem _ List.mem_cons_self)
        rcases hRdT with ⟨dT, hGetT, _, hLtT, hValT⟩
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hGetT; subst hGetT
        have hVT0 := hValT 0 (by simp)
        simp only [List.getElem_cons_zero, slabLin_eval_word, ShoutTableDecl.entryWord,
          Nat.mul_one, Nat.add_zero] at hVT0 hLtT
        rcases hRdU with ⟨dU, hGetU, _, hLtU, hValU⟩
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hGetU; subst hGetU
        have hVU0 := hValU 0 (by simp)
        simp only [List.getElem_cons_zero, slabLin_eval_word, ShoutTableDecl.entryWord,
          Nat.mul_one, Nat.add_zero] at hVU0 hLtU
        refine ⟨hTB, hUB, hImp, hLtT, hVT0, ?_, hLtU, hVU0, ?_⟩
        · intro ht1
          rw [hTMaskEq, ht1, hMTVal] at hEqTR
          simp only [↓reduceIte, BitVec.allOnes_and] at hEqTR
          exact (bitvec_xor_eq_zero_iff _ _).mp hEqTR
        · intro hu1
          rw [hUMaskEq, hu1, hMUVal] at hEqUR
          simp only [↓reduceIte, BitVec.allOnes_and] at hEqUR
          exact (bitvec_xor_eq_zero_iff _ _).mp hEqUR
    · intro w hs0 hCond
      obtain ⟨w1, hEq01, hs1⟩ := hCmp1 w hs0 (fun a ha => hCond a (by omega))
      obtain ⟨hTB, hUB, hImp, hLtT, hEqT, hMT, hLtU, hEqU, hMU⟩ := hCond k (by omega)
      have hTB1 : w1 (2 * k) = 0#64 ∨ w1 (2 * k) = 1#64 := by rw [hEq01 (2 * k) (by omega)]; exact hTB
      have hUB1 : w1 (2 * k + 1) = 0#64 ∨ w1 (2 * k + 1) = 1#64 := by rw [hEq01 (2 * k + 1) (by omega)]; exact hUB
      have hs2 : st2.Sat [tbl] w1 := by
        refine ⟨fun r hr => ?_, hs1.2⟩
        rcases List.mem_cons.mp hr with rfl | hr1
        · dsimp only [assertImpliesBitRow]
          rw [slabAndRow_sat_iff, slabLin_eval_word, slabLin_eval_xor, slabLin_eval_word,
            slabLin_eval_const, slabLin_eval_zero, hEq01 (2 * k) (by omega), hEq01 (2 * k + 1) (by omega)]
          rcases hTB with t0 | t1; simp [t0]; simp [t1, hImp t1]
        · rcases List.mem_cons.mp hr1 with rfl | hr2
          · dsimp only [assertBoolRow]
            rw [slabAndRow_sat_iff, slabLin_eval_word, slabLin_eval_const, slabLin_eval_zero]
            rcases hUB1 with u | u <;> simp [u]
          · rcases List.mem_cons.mp hr2 with rfl | hm
            · dsimp only [assertBoolRow]
              rw [slabAndRow_sat_iff, slabLin_eval_word, slabLin_eval_const, slabLin_eval_zero]
              rcases hTB1 with t | t <;> simp [t]
            · exact hs1.1 r hm
      obtain ⟨w3, hEq13, hs3⟩ := hTmCmp w1 hTB1 hs2
      have hUB3 : w3 (2 * k + 1) = 0#64 ∨ w3 (2 * k + 1) = 1#64 := by
        rw [hEq13 (2 * k + 1) (by have := hSt12.le_next; omega)]; exact hUB1
      obtain ⟨w4, hEq34, hs4⟩ := hUmCmp w3 hUB3 hs3
      obtain ⟨w5, hEq45, hs5⟩ := hMtCmp w4 hs4
      have hEq05 : ∀ m < st.nextWord, w5 m = w m := fun m hm => by
        have hm1 := Nat.lt_of_lt_of_le hm hSt1.le_next
        have hm3 := Nat.lt_of_lt_of_le hm1 hSt23.le_next
        have hm4 := Nat.lt_of_lt_of_le hm3 hSt34.le_next
        rw [hEq45 m hm4, hEq34 m hm3, hEq13 m hm1, hEq01 m hm]
      have hs6 : st6.Sat [tbl] w5 := by
        refine ⟨fun r hr => ?_, hs5.2⟩
        rcases List.mem_cons.mp hr with rfl | hm
        · dsimp only [assertMaskedEqConstRow]
          rw [slabAndRow_sat_iff, slabLin_eval_word, slabLin_eval_xor, slabLin_eval_word,
            slabLin_eval_const, slabLin_eval_zero]
          have hTM5 := hTmSnd w5 (by rw [hEq05 (2 * k) (by omega)]; exact hTB) (hSt34.sat (hSt45.sat hs5))
          have hMT5 := hMtSnd w5 hs5
          rw [hTM5, hMT5, hEq05 (2 * k) (by omega), hEq05 (6 * n + k) (by omega)]
          rcases hTB with t0 | t1; simp [t0]; simp [t1, hMT t1]
        · exact hs5.1 r hm
      obtain ⟨w7, hEq67, hs7⟩ := hMuCmp w5 hs6
      have hEq07 : ∀ m < st.nextWord, w7 m = w m := fun m hm =>
        (hEq67 m (Nat.lt_of_lt_of_le hm (Nat.le_trans hSt1.le_next (Nat.le_trans hSt23.le_next
          (Nat.le_trans hSt34.le_next hSt45.le_next))))).trans (hEq05 m hm)
      have hs8 : st8.Sat [tbl] w7 := by
        refine ⟨fun r hr => ?_, hs7.2⟩
        rcases List.mem_cons.mp hr with rfl | hm
        · dsimp only [assertMaskedEqConstRow]
          rw [slabAndRow_sat_iff, slabLin_eval_word, slabLin_eval_xor, slabLin_eval_word,
            slabLin_eval_const, slabLin_eval_zero]
          have hUM7 := hUmSnd w7 (by rw [hEq07 (2 * k + 1) (by omega)]; exact hUB)
            (hSt45.sat (hSt56.sat (hSt67.sat hs7)))
          have hMU7 := hMuSnd w7 hs7
          rw [hUM7, hMU7, hEq07 (2 * k + 1) (by omega), hEq07 (8 * n + k) (by omega)]
          rcases hUB with u0 | u1; simp [u0]; simp [u1, hMU u1]
        · exact hs7.1 r hm
      refine ⟨w7, hEq07, hs8.1, fun rd hrd => ?_⟩
      rcases List.mem_cons.mp hrd with rfl | hrd'
      · refine ⟨tbl, rfl, rfl, by simpa [slabLin_eval_word, hEq07 (7 * n + k) (by omega)] using hLtU, fun j hj => ?_⟩
        have hj0 : j = 0 := by simp at hj; omega
        subst hj0
        simp only [List.getElem_cons_zero, slabLin_eval_word, tbl, ShoutTableDecl.entryWord,
          Nat.mul_one, Nat.add_zero, hEq07 (8 * n + k) (by omega), hEq07 (7 * n + k) (by omega)]
        rw [hEq07 (9 * n + (w (7 * n + k)).toNat) (by omega)]
        exact hEqU
      · rcases List.mem_cons.mp hrd' with rfl | hm
        · refine ⟨tbl, rfl, rfl, by simpa [slabLin_eval_word, hEq07 (5 * n + k) (by omega)] using hLtT, fun j hj => ?_⟩
          have hj0 : j = 0 := by simp at hj; omega
          subst hj0
          simp only [List.getElem_cons_zero, slabLin_eval_word, tbl, ShoutTableDecl.entryWord,
            Nat.mul_one, Nat.add_zero, hEq07 (6 * n + k) (by omega), hEq07 (5 * n + k) (by omega)]
          rw [hEq07 (9 * n + (w (5 * n + k)).toNat) (by omega)]
          exact hEqT
        · exact hs8.2 rd hm

private theorem emitWfsPosFold_spec {tables : List ShoutTableDecl} (n head : Nat) (hHead : head < n)
    (bs : List AtomId) (hBs : ∀ b ∈ bs, b.toNat < n)
    (fires vT vU blk : Nat) (st : SlabBuild) (h5n : 5 * n ≤ st.nextWord)
    (hF : fires < st.nextWord) (hVT : vT < st.nextWord) (hVU : vU < st.nextWord) (hBlk : blk < st.nextWord)
    (hTWf : ∀ t ∈ tables, t.WF st.nextWord) (hb : st.Bounded tables.length) :
    let (fOut, vtOut, vuOut, blkOut, st') := emitWfsPosFold n head bs fires vT vU blk st
    SlabStep st st' ∧ st'.Bounded tables.length ∧
    fOut < st'.nextWord ∧ vtOut < st'.nextWord ∧ vuOut < st'.nextWord ∧ blkOut < st'.nextWord ∧
    (∀ w,
      (∀ a < n, (w (2 * a) = 0#64 ∨ w (2 * a) = 1#64) ∧ (w (2 * a + 1) = 0#64 ∨ w (2 * a + 1) = 1#64)) →
      (w fires = 0#64 ∨ w fires = 1#64) → (w vT = 0#64 ∨ w vT = 1#64) →
      (w vU = 0#64 ∨ w vU = 1#64) → (w blk = 0#64 ∨ w blk = 1#64) →
      st'.Sat tables w →
      w fOut = (if w fires = 1#64 ∧ ∀ b ∈ bs, w (2 * b.toNat) = 1#64 then 1#64 else 0#64) ∧
      w vtOut = (if w vT = 1#64 ∧ ∀ b ∈ bs, w (2 * b.toNat) = 1#64 ∧
          ((w (2 * n + b.toNat)).toNat < (w (2 * n + head)).toNat ∨
           (w (2 * n + b.toNat) = w (2 * n + head) ∧ (w (3 * n + b.toNat)).toNat < (w (3 * n + head)).toNat))
          then 1#64 else 0#64) ∧
      w vuOut = (if w vU = 1#64 ∧ ∀ b ∈ bs, w (2 * b.toNat + 1) = 1#64 ∧
          (w (4 * n + b.toNat)).toNat < (w (4 * n + head)).toNat then 1#64 else 0#64) ∧
      w blkOut = (if w blk = 1#64 ∨ ∃ b ∈ bs, w (2 * b.toNat + 1) = 0#64 ∧
          (w (2 * n + b.toNat)).toNat ≤ (w (2 * n + head)).toNat then 1#64 else 0#64)) ∧
    (∀ w, st.Sat tables w → ∃ w', (∀ k < st.nextWord, w' k = w k) ∧ st'.Sat tables w') := by
  induction bs generalizing fires vT vU blk st with
  | nil =>
    refine ⟨SlabStep.refl st, hb, hF, hVT, hVU, hBlk, ?_, fun w hs => ⟨w, fun _ _ => rfl, hs⟩⟩
    intro w _ hFB hVTB hVUB hBlkB _
    refine ⟨by rcases hFB with h | h <;> simp [h],
      by rcases hVTB with h | h <;> simp [h],
      by rcases hVUB with h | h <;> simp [h],
      by rcases hBlkB with h | h <;> simp [h]⟩
  | cons b bs ih =>
    have hbLt : b.toNat < n := hBs b List.mem_cons_self
    have h1 := emitAnd_spec hF (by omega : 2 * b.toNat < st.nextWord) hTWf hb
    simp only [emitWfsPosFold]
    rcases hE1 : emitAnd fires (2 * b.toNat) st with ⟨f1, st1⟩
    rw [hE1] at h1; dsimp only at h1 ⊢
    obtain ⟨hSt1, hBnd1, hF1B, hSnd1, hCmp1⟩ := h1
    have hTWf1 : ∀ t ∈ tables, t.WF st1.nextWord := fun t ht => shoutTable_wf_mono hSt1.le_next (hTWf t ht)
    have h2 := emitLexLt64_spec
      (s1 := 2 * n + b.toNat) (r1 := 3 * n + b.toNat) (s2 := 2 * n + head) (r2 := 3 * n + head)
      (by have := hSt1.le_next; omega) (by have := hSt1.le_next; omega)
      (by have := hSt1.le_next; omega) (by have := hSt1.le_next; omega) hTWf1 hBnd1
    rcases hE2 : emitLexLt64 (2 * n + b.toNat) (3 * n + b.toNat) (2 * n + head) (3 * n + head) st1 with ⟨lex, st2⟩
    rw [hE2] at h2; dsimp only at h2 ⊢
    obtain ⟨hSt2, hBnd2, hLexB, hSnd2, hCmp2⟩ := h2
    have hLe02 := Nat.le_trans hSt1.le_next hSt2.le_next
    have hTWf2 : ∀ t ∈ tables, t.WF st2.nextWord := fun t ht => shoutTable_wf_mono hLe02 (hTWf t ht)
    have h3 := emitAnd_spec (by omega : 2 * b.toNat < st2.nextWord) hLexB hTWf2 hBnd2
    rcases hE3 : emitAnd (2 * b.toNat) lex st2 with ⟨posTOk, st3⟩
    rw [hE3] at h3; dsimp only at h3 ⊢
    obtain ⟨hSt3, hBnd3, hPTB, hSnd3, hCmp3⟩ := h3
    have hLe03 := Nat.le_trans hLe02 hSt3.le_next
    have hTWf3 : ∀ t ∈ tables, t.WF st3.nextWord := fun t ht => shoutTable_wf_mono hLe03 (hTWf t ht)
    have h4 := emitAnd_spec (Nat.lt_of_lt_of_le hVT hLe03) hPTB hTWf3 hBnd3
    rcases hE4 : emitAnd vT posTOk st3 with ⟨vT1, st4⟩
    rw [hE4] at h4; dsimp only at h4 ⊢
    obtain ⟨hSt4, hBnd4, hVT1B, hSnd4, hCmp4⟩ := h4
    have hLe04 := Nat.le_trans hLe03 hSt4.le_next
    have hTWf4 : ∀ t ∈ tables, t.WF st4.nextWord := fun t ht => shoutTable_wf_mono hLe04 (hTWf t ht)
    have h5 := emitLtu64_spec (a := 4 * n + b.toNat) (b := 4 * n + head) (by omega) (by omega) hTWf4 hBnd4
    rcases hE5 : emitLtu64 (4 * n + b.toNat) (4 * n + head) st4 with ⟨ltU, st5⟩
    rw [hE5] at h5; dsimp only at h5 ⊢
    obtain ⟨hSt5, hBnd5, hLtUB, hSnd5, hCmp5⟩ := h5
    have hLe05 := Nat.le_trans hLe04 hSt5.le_next
    have hTWf5 : ∀ t ∈ tables, t.WF st5.nextWord := fun t ht => shoutTable_wf_mono hLe05 (hTWf t ht)
    have h6 := emitAnd_spec (by omega : 2 * b.toNat + 1 < st5.nextWord) hLtUB hTWf5 hBnd5
    rcases hE6 : emitAnd (2 * b.toNat + 1) ltU st5 with ⟨posUOk, st6⟩
    rw [hE6] at h6; dsimp only at h6 ⊢
    obtain ⟨hSt6, hBnd6, hPUB, hSnd6, hCmp6⟩ := h6
    have hLe06 := Nat.le_trans hLe05 hSt6.le_next
    have hTWf6 : ∀ t ∈ tables, t.WF st6.nextWord := fun t ht => shoutTable_wf_mono hLe06 (hTWf t ht)
    have h7 := emitAnd_spec (Nat.lt_of_lt_of_le hVU hLe06) hPUB hTWf6 hBnd6
    rcases hE7 : emitAnd vU posUOk st6 with ⟨vU1, st7⟩
    rw [hE7] at h7; dsimp only at h7 ⊢
    obtain ⟨hSt7, hBnd7, hVU1B, hSnd7, hCmp7⟩ := h7
    have hLe07 := Nat.le_trans hLe06 hSt7.le_next
    have hTWf7 : ∀ t ∈ tables, t.WF st7.nextWord := fun t ht => shoutTable_wf_mono hLe07 (hTWf t ht)
    have h8 := emitLeq64_spec (a := 2 * n + b.toNat) (b := 2 * n + head) (by omega) (by omega) hTWf7 hBnd7
    rcases hE8 : emitLeq64 (2 * n + b.toNat) (2 * n + head) st7 with ⟨leS, st8⟩
    rw [hE8] at h8; dsimp only at h8 ⊢
    obtain ⟨hSt8, hBnd8, hLeSB, hSnd8, hCmp8⟩ := h8
    have hLe08 := Nat.le_trans hLe07 hSt8.le_next
    have hTWf8 : ∀ t ∈ tables, t.WF st8.nextWord := fun t ht => shoutTable_wf_mono hLe08 (hTWf t ht)
    have h9 := emitNotBit_spec (by omega : 2 * b.toNat + 1 < st8.nextWord) hTWf8 hBnd8
    rcases hE9 : emitNotBit (2 * b.toNat + 1) st8 with ⟨notU, st9⟩
    rw [hE9] at h9; dsimp only at h9 ⊢
    obtain ⟨hSt9, hBnd9, hNotUB, hSnd9, hCmp9⟩ := h9
    have hLe09 := Nat.le_trans hLe08 hSt9.le_next
    have hTWf9 : ∀ t ∈ tables, t.WF st9.nextWord := fun t ht => shoutTable_wf_mono hLe09 (hTWf t ht)
    have h10 := emitAnd_spec hNotUB (Nat.lt_of_lt_of_le hLeSB hSt9.le_next) hTWf9 hBnd9
    rcases hE10 : emitAnd notU leS st9 with ⟨blkP, st10⟩
    rw [hE10] at h10; dsimp only at h10 ⊢
    obtain ⟨hSt10, hBnd10, hBlkPB, hSnd10, hCmp10⟩ := h10
    have hLe010 := Nat.le_trans hLe09 hSt10.le_next
    have hTWf10 : ∀ t ∈ tables, t.WF st10.nextWord := fun t ht => shoutTable_wf_mono hLe010 (hTWf t ht)
    have h11 := emitOr_spec (Nat.lt_of_lt_of_le hBlk hLe010) hBlkPB hTWf10 hBnd10
    rcases hE11 : emitOr blk blkP st10 with ⟨blk1, st11⟩
    rw [hE11] at h11; dsimp only at h11 ⊢
    obtain ⟨hSt11, hBnd11, hBlk1B, hSnd11, hCmp11⟩ := h11
    have hLe011 := Nat.le_trans hLe010 hSt11.le_next
    have hTWf11 : ∀ t ∈ tables, t.WF st11.nextWord := fun t ht => shoutTable_wf_mono hLe011 (hTWf t ht)
    have hStep011 : SlabStep st st11 :=
      hSt1.trans (hSt2.trans (hSt3.trans (hSt4.trans (hSt5.trans (hSt6.trans
        (hSt7.trans (hSt8.trans (hSt9.trans (hSt10.trans hSt11)))))))))
    have hRest := ih (fun x hx => hBs x (List.mem_cons_of_mem b hx)) f1 vT1 vU1 blk1 st11
      (Nat.le_trans h5n hLe011)
      (Nat.lt_of_lt_of_le hF1B (by
        have := hSt2.le_next; have := hSt3.le_next; have := hSt4.le_next
        have := hSt5.le_next; have := hSt6.le_next; have := hSt7.le_next; have := hSt8.le_next
        have := hSt9.le_next; have := hSt10.le_next; have := hSt11.le_next; omega))
      (Nat.lt_of_lt_of_le hVT1B (by
        have := hSt5.le_next; have := hSt6.le_next; have := hSt7.le_next
        have := hSt8.le_next; have := hSt9.le_next; have := hSt10.le_next; have := hSt11.le_next; omega))
      (Nat.lt_of_lt_of_le hVU1B (by
        have := hSt8.le_next; have := hSt9.le_next; have := hSt10.le_next
        have := hSt11.le_next; omega))
      hBlk1B hTWf11 hBnd11
    rcases hEr : emitWfsPosFold n head bs f1 vT1 vU1 blk1 st11 with ⟨fOut, vtOut, vuOut, blkOut, st12⟩
    rw [hEr] at hRest; dsimp only at hRest ⊢
    obtain ⟨hSt12, hBnd12, hFO, hVTO, hVUO, hBO, hSndR, hCmpR⟩ := hRest
    refine ⟨hStep011.trans hSt12, hBnd12, hFO, hVTO, hVUO, hBO, ?_, ?_⟩
    · intro w hBool hFB hVTB hVUB hBlkB hs12
      have hs11 := hSt12.sat hs12
      have hs10 := hSt11.sat hs11; have hs9 := hSt10.sat hs10; have hs8 := hSt9.sat hs9
      have hs7 := hSt8.sat hs8; have hs6 := hSt7.sat hs7; have hs5 := hSt6.sat hs6
      have hs4 := hSt5.sat hs5; have hs3 := hSt4.sat hs4; have hs2 := hSt3.sat hs3; have hs1 := hSt2.sat hs2
      obtain ⟨hBT, hBU⟩ := hBool b.toNat hbLt
      have hF1Eq := hSnd1 w hs1
      have hLexEq := hSnd2 w hs2
      have hPTEq := hSnd3 w hs3
      have hVT1Eq := hSnd4 w hs4
      have hLtUEq := hSnd5 w hs5
      have hPUEq := hSnd6 w hs6
      have hVU1Eq := hSnd7 w hs7
      have hLeSEq := hSnd8 w hs8
      have hNotUEq := hSnd9 w hs9
      have hBlkPEq := hSnd10 w hs10
      have hBlk1Eq := hSnd11 w hs11
      have hF1Bool : w f1 = 0#64 ∨ w f1 = 1#64 := by
        rw [hF1Eq]; rcases hFB with h | h <;> rcases hBT with t | t <;> simp [h, t]
      have hVT1Bool : w vT1 = 0#64 ∨ w vT1 = 1#64 := by
        rw [hVT1Eq, hPTEq, hLexEq]
        by_cases hl : (w (2 * n + b.toNat)).toNat < (w (2 * n + head)).toNat ∨
            (w (2 * n + b.toNat) = w (2 * n + head) ∧ (w (3 * n + b.toNat)).toNat < (w (3 * n + head)).toNat) <;>
          rcases hVTB with h | h <;> rcases hBT with t | t <;> simp [hl, h, t]
      have hVU1Bool : w vU1 = 0#64 ∨ w vU1 = 1#64 := by
        rw [hVU1Eq, hPUEq, hLtUEq]
        by_cases hl : (w (4 * n + b.toNat)).toNat < (w (4 * n + head)).toNat <;>
          rcases hVUB with h | h <;> rcases hBU with u | u <;> simp [hl, h, u]
      have hBlk1Bool : w blk1 = 0#64 ∨ w blk1 = 1#64 := by
        rw [hBlk1Eq, hBlkPEq, hNotUEq, hLeSEq]
        by_cases hl : (w (2 * n + b.toNat)).toNat ≤ (w (2 * n + head)).toNat <;>
          rcases hBlkB with h | h <;> rcases hBU with u | u <;> simp [hl, h, u]
      obtain ⟨hRF, hRVT, hRVU, hRBlk⟩ := hSndR w hBool hF1Bool hVT1Bool hVU1Bool hBlk1Bool hs12
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hRF, hF1Eq]; rcases hFB with h | h <;> rcases hBT with t | t <;> simp [h, t]
      · rw [hRVT, hVT1Eq, hPTEq, hLexEq]
        by_cases hl : (w (2 * n + b.toNat)).toNat < (w (2 * n + head)).toNat ∨
            (w (2 * n + b.toNat) = w (2 * n + head) ∧ (w (3 * n + b.toNat)).toNat < (w (3 * n + head)).toNat) <;>
          rcases hVTB with h | h <;> rcases hBT with t | t <;> simp [hl, h, t]
      · rw [hRVU, hVU1Eq, hPUEq, hLtUEq]
        by_cases hl : (w (4 * n + b.toNat)).toNat < (w (4 * n + head)).toNat <;>
          rcases hVUB with h | h <;> rcases hBU with u | u <;> simp [hl, h, u]
      · rw [hRBlk, hBlk1Eq, hBlkPEq, hNotUEq, hLeSEq]
        by_cases hl : (w (2 * n + b.toNat)).toNat ≤ (w (2 * n + head)).toNat <;>
          rcases hBlkB with h | h <;> rcases hBU with u | u <;> simp [hl, h, u]
    · intro w hs0
      obtain ⟨w1, e1, s1⟩ := hCmp1 w hs0
      obtain ⟨w2, e2, s2⟩ := hCmp2 w1 s1
      obtain ⟨w3, e3, s3⟩ := hCmp3 w2 s2
      obtain ⟨w4, e4, s4⟩ := hCmp4 w3 s3
      obtain ⟨w5, e5, s5⟩ := hCmp5 w4 s4
      obtain ⟨w6, e6, s6⟩ := hCmp6 w5 s5
      obtain ⟨w7, e7, s7⟩ := hCmp7 w6 s6
      obtain ⟨w8, e8, s8⟩ := hCmp8 w7 s7
      obtain ⟨w9, e9, s9⟩ := hCmp9 w8 s8
      obtain ⟨w10, e10, s10⟩ := hCmp10 w9 s9
      obtain ⟨w11, e11, s11⟩ := hCmp11 w10 s10
      obtain ⟨w12, e12, s12⟩ := hCmpR w11 s11
      refine ⟨w12, fun k hk => ?_, s12⟩
      have k1 := Nat.lt_of_lt_of_le hk hSt1.le_next
      have k2 := Nat.lt_of_lt_of_le k1 hSt2.le_next
      have k3 := Nat.lt_of_lt_of_le k2 hSt3.le_next
      have k4 := Nat.lt_of_lt_of_le k3 hSt4.le_next
      have k5 := Nat.lt_of_lt_of_le k4 hSt5.le_next
      have k6 := Nat.lt_of_lt_of_le k5 hSt6.le_next
      have k7 := Nat.lt_of_lt_of_le k6 hSt7.le_next
      have k8 := Nat.lt_of_lt_of_le k7 hSt8.le_next
      have k9 := Nat.lt_of_lt_of_le k8 hSt9.le_next
      have k10 := Nat.lt_of_lt_of_le k9 hSt10.le_next
      have k11 := Nat.lt_of_lt_of_le k10 hSt11.le_next
      rw [e12 k k11, e11 k k10, e10 k k9, e9 k k8, e8 k k7, e7 k k6, e6 k k5, e5 k k4, e4 k k3, e3 k k2, e2 k k1, e1 k hk]

private theorem emitWfsNegFold_spec {tables : List ShoutTableDecl} (n head : Nat) (hHead : head < n)
    (ds : List AtomId) (hDs : ∀ d ∈ ds, d.toNat < n)
    (fires vT vU blk : Nat) (st : SlabBuild) (h5n : 5 * n ≤ st.nextWord)
    (hF : fires < st.nextWord) (hVT : vT < st.nextWord) (hVU : vU < st.nextWord) (hBlk : blk < st.nextWord)
    (hTWf : ∀ t ∈ tables, t.WF st.nextWord) (hb : st.Bounded tables.length) :
    let (fOut, vtOut, vuOut, blkOut, st') := emitWfsNegFold n head ds fires vT vU blk st
    SlabStep st st' ∧ st'.Bounded tables.length ∧
    fOut < st'.nextWord ∧ vtOut < st'.nextWord ∧ vuOut < st'.nextWord ∧ blkOut < st'.nextWord ∧
    (∀ w,
      (∀ a < n, (w (2 * a) = 0#64 ∨ w (2 * a) = 1#64) ∧ (w (2 * a + 1) = 0#64 ∨ w (2 * a + 1) = 1#64)) →
      (w fires = 0#64 ∨ w fires = 1#64) → (w vT = 0#64 ∨ w vT = 1#64) →
      (w vU = 0#64 ∨ w vU = 1#64) → (w blk = 0#64 ∨ w blk = 1#64) →
      st'.Sat tables w →
      w fOut = (if w fires = 1#64 ∧ ∀ d ∈ ds, w (2 * d.toNat + 1) = 0#64 then 1#64 else 0#64) ∧
      w vtOut = (if w vT = 1#64 ∧ ∀ d ∈ ds, w (2 * d.toNat + 1) = 0#64 ∧
          (w (2 * n + d.toNat)).toNat < (w (2 * n + head)).toNat then 1#64 else 0#64) ∧
      w vuOut = (if w vU = 1#64 ∧ ∀ d ∈ ds, w (2 * d.toNat) = 0#64 then 1#64 else 0#64) ∧
      w blkOut = (if w blk = 1#64 ∨ ∃ d ∈ ds, w (2 * d.toNat) = 1#64 ∧
          (w (2 * n + d.toNat)).toNat ≤ (w (2 * n + head)).toNat then 1#64 else 0#64)) ∧
    (∀ w, st.Sat tables w → ∃ w', (∀ k < st.nextWord, w' k = w k) ∧ st'.Sat tables w') := by
  induction ds generalizing fires vT vU blk st with
  | nil =>
    refine ⟨SlabStep.refl st, hb, hF, hVT, hVU, hBlk, ?_, fun w hs => ⟨w, fun _ _ => rfl, hs⟩⟩
    intro w _ hFB hVTB hVUB hBlkB _
    refine ⟨by rcases hFB with h | h <;> simp [h],
      by rcases hVTB with h | h <;> simp [h],
      by rcases hVUB with h | h <;> simp [h],
      by rcases hBlkB with h | h <;> simp [h]⟩
  | cons d ds ih =>
    have hdLt : d.toNat < n := hDs d List.mem_cons_self
    have h1 := emitAndNot1_spec hF (by omega : 2 * d.toNat + 1 < st.nextWord) hTWf hb
    simp only [emitWfsNegFold]
    rcases hE1 : emitAndNot1 fires (2 * d.toNat + 1) st with ⟨f1, st1⟩
    rw [hE1] at h1; dsimp only at h1 ⊢
    obtain ⟨hSt1, hBnd1, hF1B, hSnd1, hCmp1⟩ := h1
    have hTWf1 : ∀ t ∈ tables, t.WF st1.nextWord := fun t ht => shoutTable_wf_mono hSt1.le_next (hTWf t ht)
    have h2 := emitLtu64_spec (a := 2 * n + d.toNat) (b := 2 * n + head)
      (by have := hSt1.le_next; omega) (by have := hSt1.le_next; omega) hTWf1 hBnd1
    rcases hE2 : emitLtu64 (2 * n + d.toNat) (2 * n + head) st1 with ⟨ltS, st2⟩
    rw [hE2] at h2; dsimp only at h2 ⊢
    obtain ⟨hSt2, hBnd2, hLtSB, hSnd2, hCmp2⟩ := h2
    have hLe02 := Nat.le_trans hSt1.le_next hSt2.le_next
    have hTWf2 : ∀ t ∈ tables, t.WF st2.nextWord := fun t ht => shoutTable_wf_mono hLe02 (hTWf t ht)
    have h3 := emitAndNot1_spec hLtSB (by omega : 2 * d.toNat + 1 < st2.nextWord) hTWf2 hBnd2
    rcases hE3 : emitAndNot1 ltS (2 * d.toNat + 1) st2 with ⟨negTOk, st3⟩
    rw [hE3] at h3; dsimp only at h3 ⊢
    obtain ⟨hSt3, hBnd3, hNTB, hSnd3, hCmp3⟩ := h3
    have hLe03 := Nat.le_trans hLe02 hSt3.le_next
    have hTWf3 : ∀ t ∈ tables, t.WF st3.nextWord := fun t ht => shoutTable_wf_mono hLe03 (hTWf t ht)
    have h4 := emitAnd_spec (Nat.lt_of_lt_of_le hVT hLe03) hNTB hTWf3 hBnd3
    rcases hE4 : emitAnd vT negTOk st3 with ⟨vT1, st4⟩
    rw [hE4] at h4; dsimp only at h4 ⊢
    obtain ⟨hSt4, hBnd4, hVT1B, hSnd4, hCmp4⟩ := h4
    have hLe04 := Nat.le_trans hLe03 hSt4.le_next
    have hTWf4 : ∀ t ∈ tables, t.WF st4.nextWord := fun t ht => shoutTable_wf_mono hLe04 (hTWf t ht)
    have h5 := emitAndNot1_spec (Nat.lt_of_lt_of_le hVU hLe04) (by omega : 2 * d.toNat < st4.nextWord) hTWf4 hBnd4
    rcases hE5 : emitAndNot1 vU (2 * d.toNat) st4 with ⟨vU1, st5⟩
    rw [hE5] at h5; dsimp only at h5 ⊢
    obtain ⟨hSt5, hBnd5, hVU1B, hSnd5, hCmp5⟩ := h5
    have hLe05 := Nat.le_trans hLe04 hSt5.le_next
    have hTWf5 : ∀ t ∈ tables, t.WF st5.nextWord := fun t ht => shoutTable_wf_mono hLe05 (hTWf t ht)
    have h6 := emitLeq64_spec (a := 2 * n + d.toNat) (b := 2 * n + head) (by omega) (by omega) hTWf5 hBnd5
    rcases hE6 : emitLeq64 (2 * n + d.toNat) (2 * n + head) st5 with ⟨leS, st6⟩
    rw [hE6] at h6; dsimp only at h6 ⊢
    obtain ⟨hSt6, hBnd6, hLeSB, hSnd6, hCmp6⟩ := h6
    have hLe06 := Nat.le_trans hLe05 hSt6.le_next
    have hTWf6 : ∀ t ∈ tables, t.WF st6.nextWord := fun t ht => shoutTable_wf_mono hLe06 (hTWf t ht)
    have h7 := emitAnd_spec (by omega : 2 * d.toNat < st6.nextWord) hLeSB hTWf6 hBnd6
    rcases hE7 : emitAnd (2 * d.toNat) leS st6 with ⟨blkN, st7⟩
    rw [hE7] at h7; dsimp only at h7 ⊢
    obtain ⟨hSt7, hBnd7, hBlkNB, hSnd7, hCmp7⟩ := h7
    have hLe07 := Nat.le_trans hLe06 hSt7.le_next
    have hTWf7 : ∀ t ∈ tables, t.WF st7.nextWord := fun t ht => shoutTable_wf_mono hLe07 (hTWf t ht)
    have h8 := emitOr_spec (Nat.lt_of_lt_of_le hBlk hLe07) hBlkNB hTWf7 hBnd7
    rcases hE8 : emitOr blk blkN st7 with ⟨blk1, st8⟩
    rw [hE8] at h8; dsimp only at h8 ⊢
    obtain ⟨hSt8, hBnd8, hBlk1B, hSnd8, hCmp8⟩ := h8
    have hLe08 := Nat.le_trans hLe07 hSt8.le_next
    have hTWf8 : ∀ t ∈ tables, t.WF st8.nextWord := fun t ht => shoutTable_wf_mono hLe08 (hTWf t ht)
    have hStep08 : SlabStep st st8 :=
      hSt1.trans (hSt2.trans (hSt3.trans (hSt4.trans (hSt5.trans (hSt6.trans (hSt7.trans hSt8))))))
    have hRest := ih (fun x hx => hDs x (List.mem_cons_of_mem d hx)) f1 vT1 vU1 blk1 st8
      (Nat.le_trans h5n hLe08)
      (Nat.lt_of_lt_of_le hF1B (by
        have := hSt2.le_next; have := hSt3.le_next; have := hSt4.le_next
        have := hSt5.le_next; have := hSt6.le_next; have := hSt7.le_next; have := hSt8.le_next; omega))
      (Nat.lt_of_lt_of_le hVT1B (by
        have := hSt5.le_next; have := hSt6.le_next; have := hSt7.le_next
        have := hSt8.le_next; omega))
      (Nat.lt_of_lt_of_le hVU1B (by
        have := hSt6.le_next; have := hSt7.le_next; have := hSt8.le_next; omega))
      hBlk1B hTWf8 hBnd8
    rcases hEr : emitWfsNegFold n head ds f1 vT1 vU1 blk1 st8 with ⟨fOut, vtOut, vuOut, blkOut, st9⟩
    rw [hEr] at hRest; dsimp only at hRest ⊢
    obtain ⟨hSt9, hBnd9, hFO, hVTO, hVUO, hBO, hSndR, hCmpR⟩ := hRest
    refine ⟨hStep08.trans hSt9, hBnd9, hFO, hVTO, hVUO, hBO, ?_, ?_⟩
    · intro w hBool hFB hVTB hVUB hBlkB hs9
      have hs8 := hSt9.sat hs9; have hs7 := hSt8.sat hs8; have hs6 := hSt7.sat hs7
      have hs5 := hSt6.sat hs6; have hs4 := hSt5.sat hs5; have hs3 := hSt4.sat hs4
      have hs2 := hSt3.sat hs3; have hs1 := hSt2.sat hs2
      obtain ⟨hDT, hDU⟩ := hBool d.toNat hdLt
      have hF1Eq := hSnd1 w hs1; have hLtSEq := hSnd2 w hs2; have hNTEq := hSnd3 w hs3
      have hVT1Eq := hSnd4 w hs4; have hVU1Eq := hSnd5 w hs5; have hLeSEq := hSnd6 w hs6
      have hBlkNEq := hSnd7 w hs7; have hBlk1Eq := hSnd8 w hs8
      have hF1Bool : w f1 = 0#64 ∨ w f1 = 1#64 := by
        rw [hF1Eq]; rcases hFB with h | h <;> rcases hDU with u | u <;> simp [h, u]
      have hVT1Bool : w vT1 = 0#64 ∨ w vT1 = 1#64 := by
        rw [hVT1Eq, hNTEq, hLtSEq]
        by_cases hl : (w (2 * n + d.toNat)).toNat < (w (2 * n + head)).toNat <;>
          rcases hVTB with h | h <;> rcases hDU with u | u <;> simp [hl, h, u]
      have hVU1Bool : w vU1 = 0#64 ∨ w vU1 = 1#64 := by
        rw [hVU1Eq]; rcases hVUB with h | h <;> rcases hDT with t | t <;> simp [h, t]
      have hBlk1Bool : w blk1 = 0#64 ∨ w blk1 = 1#64 := by
        rw [hBlk1Eq, hBlkNEq, hLeSEq]
        by_cases hl : (w (2 * n + d.toNat)).toNat ≤ (w (2 * n + head)).toNat <;>
          rcases hBlkB with h | h <;> rcases hDT with t | t <;> simp [hl, h, t]
      obtain ⟨hRF, hRVT, hRVU, hRBlk⟩ := hSndR w hBool hF1Bool hVT1Bool hVU1Bool hBlk1Bool hs9
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hRF, hF1Eq]; rcases hFB with h | h <;> rcases hDU with u | u <;> simp [h, u]
      · rw [hRVT, hVT1Eq, hNTEq, hLtSEq]
        by_cases hl : (w (2 * n + d.toNat)).toNat < (w (2 * n + head)).toNat <;>
          rcases hVTB with h | h <;> rcases hDU with u | u <;> simp [hl, h, u]
      · rw [hRVU, hVU1Eq]; rcases hVUB with h | h <;> rcases hDT with t | t <;> simp [h, t]
      · rw [hRBlk, hBlk1Eq, hBlkNEq, hLeSEq]
        by_cases hl : (w (2 * n + d.toNat)).toNat ≤ (w (2 * n + head)).toNat <;>
          rcases hBlkB with h | h <;> rcases hDT with t | t <;> simp [hl, h, t]
    · intro w hs0
      obtain ⟨w1, e1, s1⟩ := hCmp1 w hs0
      obtain ⟨w2, e2, s2⟩ := hCmp2 w1 s1
      obtain ⟨w3, e3, s3⟩ := hCmp3 w2 s2
      obtain ⟨w4, e4, s4⟩ := hCmp4 w3 s3
      obtain ⟨w5, e5, s5⟩ := hCmp5 w4 s4
      obtain ⟨w6, e6, s6⟩ := hCmp6 w5 s5
      obtain ⟨w7, e7, s7⟩ := hCmp7 w6 s6
      obtain ⟨w8, e8, s8⟩ := hCmp8 w7 s7
      obtain ⟨w9, e9, s9⟩ := hCmpR w8 s8
      refine ⟨w9, fun k hk => ?_, s9⟩
      have k1 := Nat.lt_of_lt_of_le hk hSt1.le_next
      have k2 := Nat.lt_of_lt_of_le k1 hSt2.le_next
      have k3 := Nat.lt_of_lt_of_le k2 hSt3.le_next
      have k4 := Nat.lt_of_lt_of_le k3 hSt4.le_next
      have k5 := Nat.lt_of_lt_of_le k4 hSt5.le_next
      have k6 := Nat.lt_of_lt_of_le k5 hSt6.le_next
      have k7 := Nat.lt_of_lt_of_le k6 hSt7.le_next
      have k8 := Nat.lt_of_lt_of_le k7 hSt8.le_next
      rw [e9 k k8, e8 k k7, e7 k k6, e6 k k5, e5 k k4, e4 k k3, e3 k k2, e2 k k1, e1 k hk]

private def wfsRuleFiresLowerB (r : NormalRule) (w : Nat → Word64) : Bool :=
  r.pos.all (fun b => decide (w (2 * b.toNat) = 1#64)) &&
  r.neg.all (fun d => decide (w (2 * d.toNat + 1) = 0#64))

private def wfsRuleValidTB (n : Nat) (r : NormalRule) (w : Nat → Word64) : Bool :=
  r.pos.all (fun b => decide (w (2 * b.toNat) = 1#64) &&
    decide ((w (2 * n + b.toNat)).toNat < (w (2 * n + r.concl.toNat)).toNat ∨
      (w (2 * n + b.toNat) = w (2 * n + r.concl.toNat) ∧
       (w (3 * n + b.toNat)).toNat < (w (3 * n + r.concl.toNat)).toNat))) &&
  r.neg.all (fun d => decide (w (2 * d.toNat + 1) = 0#64) &&
    decide ((w (2 * n + d.toNat)).toNat < (w (2 * n + r.concl.toNat)).toNat))

private def wfsRuleValidUB (n : Nat) (r : NormalRule) (w : Nat → Word64) : Bool :=
  r.pos.all (fun b => decide (w (2 * b.toNat + 1) = 1#64) &&
    decide ((w (4 * n + b.toNat)).toNat < (w (4 * n + r.concl.toNat)).toNat)) &&
  r.neg.all (fun d => decide (w (2 * d.toNat) = 0#64))

private def wfsRuleBlockedB (n : Nat) (r : NormalRule) (w : Nat → Word64) : Bool :=
  r.pos.any (fun b => decide (w (2 * b.toNat + 1) = 0#64) &&
    decide ((w (2 * n + b.toNat)).toNat ≤ (w (2 * n + r.concl.toNat)).toNat)) ||
  r.neg.any (fun d => decide (w (2 * d.toNat) = 1#64) &&
    decide ((w (2 * n + d.toNat)).toNat ≤ (w (2 * n + r.concl.toNat)).toNat))

private theorem emitWfsRules_spec (n arenaLogK zeroW oneW : Nat) :
    ∀ (rules : List NormalRule) (startIdx : Nat) (st : SlabBuild),
      9 * n + 2 ^ arenaLogK ≤ st.nextWord →
      startIdx + rules.length ≤ 2 ^ arenaLogK →
      zeroW < st.nextWord → oneW < st.nextWord →
      (∀ r ∈ rules, r.concl.toNat < n ∧ (∀ b ∈ r.pos, b.toNat < n) ∧ (∀ d ∈ r.neg, d.toNat < n)) →
      st.Bounded 1 →
      let tbl : ShoutTableDecl := ⟨arenaLogK, 1, .witnessSlice (9 * n)⟩
      let st' := emitWfsRules n (9 * n) zeroW oneW rules startIdx st
      SlabStep st st' ∧ st'.Bounded 1 ∧
      (∀ w, w zeroW = 0#64 → w oneW = 1#64 →
        (∀ a < n, (w (2 * a) = 0#64 ∨ w (2 * a) = 1#64) ∧ (w (2 * a + 1) = 0#64 ∨ w (2 * a + 1) = 1#64)) →
        st'.Sat [tbl] w →
        ∀ (k : Nat) (hk : k < rules.length),
          let r := rules[k]'hk
          (wfsRuleFiresLowerB r w = true → w (2 * r.concl.toNat) = 1#64) ∧
          (w (2 * r.concl.toNat + 1) = 0#64 → wfsRuleBlockedB n r w = true) ∧
          w (9 * n + (startIdx + k)) = packWfsRuleSummary r.concl (wfsRuleValidTB n r w) (wfsRuleValidUB n r w)) ∧
      (∀ w, w zeroW = 0#64 → w oneW = 1#64 →
        (∀ a < n, (w (2 * a) = 0#64 ∨ w (2 * a) = 1#64) ∧ (w (2 * a + 1) = 0#64 ∨ w (2 * a + 1) = 1#64)) →
        st.Sat [tbl] w →
        (∀ (k : Nat) (hk : k < rules.length),
          let r := rules[k]'hk
          (wfsRuleFiresLowerB r w = true → w (2 * r.concl.toNat) = 1#64) ∧
          (w (2 * r.concl.toNat + 1) = 0#64 → wfsRuleBlockedB n r w = true) ∧
          w (9 * n + (startIdx + k)) = packWfsRuleSummary r.concl (wfsRuleValidTB n r w) (wfsRuleValidUB n r w)) →
        ∃ w', (∀ m < st.nextWord, w' m = w m) ∧ st'.Sat [tbl] w') := by
  intro rules
  let tbl : ShoutTableDecl := ⟨arenaLogK, 1, .witnessSlice (9 * n)⟩
  induction rules with
  | nil =>
    intro startIdx st _ _ _ _ _ hb
    exact ⟨SlabStep.refl st, hb, fun _ _ _ _ _ _ hk => (by simp at hk), fun w _ _ _ hs _ => ⟨w, fun _ _ => rfl, hs⟩⟩
  | cons r rs ih =>
    intro startIdx st hSize hFit hZero hOne hRBounds hb
    have hPow : 0 < 2 ^ arenaLogK := Nat.two_pow_pos _
    have hR0 := hRBounds r List.mem_cons_self
    have hTWf0 : ∀ t ∈ [tbl], t.WF st.nextWord := by
      intro t ht; simp only [List.mem_singleton] at ht; subst ht
      exact ⟨Nat.zero_lt_one, by simp [tbl]; omega⟩
    have hPos := emitWfsPosFold_spec n r.concl.toNat hR0.1 r.pos hR0.2.1 oneW oneW oneW zeroW st
      (by omega) hOne hOne hOne hZero hTWf0 hb
    simp only [emitWfsRules]
    rcases hEp : emitWfsPosFold n r.concl.toNat r.pos oneW oneW oneW zeroW st with ⟨f1, vt1, vu1, blk1, st1⟩
    rw [hEp] at hPos; dsimp only at hPos ⊢
    obtain ⟨hSt1, hBnd1, hF1B, hVT1B, hVU1B, hBlk1B, hPosSnd, hPosCmp⟩ := hPos
    have hTWf1 : ∀ t ∈ [tbl], t.WF st1.nextWord := fun t ht => shoutTable_wf_mono hSt1.le_next (hTWf0 t ht)
    have hNeg := emitWfsNegFold_spec n r.concl.toNat hR0.1 r.neg hR0.2.2 f1 vt1 vu1 blk1 st1
      (by have := hSt1.le_next; omega) hF1B hVT1B hVU1B hBlk1B hTWf1 hBnd1
    rcases hEn : emitWfsNegFold n r.concl.toNat r.neg f1 vt1 vu1 blk1 st1 with ⟨f2, vt2, vu2, blk2, st2⟩
    rw [hEn] at hNeg; dsimp only at hNeg ⊢
    obtain ⟨hSt2, hBnd2, hF2B, hVT2B, hVU2B, hBlk2B, hNegSnd, hNegCmp⟩ := hNeg
    have hLe02 := Nat.le_trans hSt1.le_next hSt2.le_next
    let st3 := pushAnd (assertImpliesBitRow f2 (2 * r.concl.toNat)) st2
    let st4 := pushAnd (assertOrBitsRow (2 * r.concl.toNat + 1) blk2) st3
    let packLin := (SlabLin.const (BitVec.ofNat 64 r.concl.toNat)).xor
      ((SlabLin.shift vt2 (.sll 32)).xor (SlabLin.shift vu2 (.sll 33)))
    let st5 := pushAnd (SlabAndRow.eqLin (SlabLin.word (9 * n + startIdx)) packLin) st4
    have hSt23 : SlabStep st2 st3 := pushAnd_step _ st2
    have hSt34 : SlabStep st3 st4 := pushAnd_step _ st3
    have hSt45 : SlabStep st4 st5 := pushAnd_step _ st4
    have hBnd3 : st3.Bounded 1 := pushAnd_bounded hBnd2
      ⟨slabLin_bounded_word hF2B,
       slabLin_bounded_xor (slabLin_bounded_word (by omega)) (slabLin_bounded_const _ _),
       slabLin_bounded_zero _⟩
    have hBnd4 : st4.Bounded 1 := pushAnd_bounded hBnd3
      ⟨slabLin_bounded_xor (slabLin_bounded_word (by have := hSt23.le_next; omega)) (slabLin_bounded_const _ _),
       slabLin_bounded_xor (slabLin_bounded_word (Nat.lt_of_lt_of_le hBlk2B hSt23.le_next)) (slabLin_bounded_const _ _),
       slabLin_bounded_zero _⟩
    have hBnd5 : st5.Bounded 1 := pushAnd_bounded hBnd4
      (slabAndRow_bounded_eqLin (slabLin_bounded_word (by simp at hFit; have := hSt23.le_next; have := hSt34.le_next; omega))
        (slabLin_bounded_xor (slabLin_bounded_const _ _)
          (slabLin_bounded_xor (slabLin_bounded_shift _ (Nat.lt_of_lt_of_le hVT2B (Nat.le_trans hSt23.le_next hSt34.le_next)))
            (slabLin_bounded_shift _ (Nat.lt_of_lt_of_le hVU2B (Nat.le_trans hSt23.le_next hSt34.le_next))))))
    have hRest := ih (startIdx + 1) st5 (Nat.le_trans hSize hLe02) (by simp at hFit; omega)
      (Nat.lt_of_lt_of_le hZero hLe02) (Nat.lt_of_lt_of_le hOne hLe02)
      (fun x hx => hRBounds x (List.mem_cons_of_mem r hx)) hBnd5
    generalize emitWfsRules n (9 * n) zeroW oneW rs (startIdx + 1) st5 = st6 at hRest ⊢; dsimp only at hRest ⊢
    obtain ⟨hSt56, hBnd6, hRestSnd, hRestCmp⟩ := hRest
    have hEvalRule : ∀ w, w zeroW = 0#64 → w oneW = 1#64 →
        (∀ a < n, (w (2 * a) = 0#64 ∨ w (2 * a) = 1#64) ∧ (w (2 * a + 1) = 0#64 ∨ w (2 * a + 1) = 1#64)) →
        st2.Sat [tbl] w →
        w f2 = (if wfsRuleFiresLowerB r w then 1#64 else 0#64) ∧
        w vt2 = (if wfsRuleValidTB n r w then 1#64 else 0#64) ∧
        w vu2 = (if wfsRuleValidUB n r w then 1#64 else 0#64) ∧
        w blk2 = (if wfsRuleBlockedB n r w then 1#64 else 0#64) := by
      intro w hz h1 hBool hs2
      obtain ⟨hF1E, hVT1E, hVU1E, hB1E⟩ := hPosSnd w hBool (Or.inr h1) (Or.inr h1) (Or.inr h1) (Or.inl hz) (hSt2.sat hs2)
      have hF1B' : w f1 = 0#64 ∨ w f1 = 1#64 := by rw [hF1E]; split <;> simp
      have hVT1B' : w vt1 = 0#64 ∨ w vt1 = 1#64 := by rw [hVT1E]; split <;> simp
      have hVU1B' : w vu1 = 0#64 ∨ w vu1 = 1#64 := by rw [hVU1E]; split <;> simp
      have hB1B' : w blk1 = 0#64 ∨ w blk1 = 1#64 := by rw [hB1E]; split <;> simp
      obtain ⟨hF2E, hVT2E, hVU2E, hB2E⟩ := hNegSnd w hBool hF1B' hVT1B' hVU1B' hB1B' hs2
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hF2E, hF1E]; unfold wfsRuleFiresLowerB
        by_cases hp : ∀ b ∈ r.pos, w (2 * b.toNat) = 1#64 <;>
          by_cases hn : ∀ d ∈ r.neg, w (2 * d.toNat + 1) = 0#64 <;>
          simp [h1, hp, hn, List.all_eq_true]
      · rw [hVT2E, hVT1E]; unfold wfsRuleValidTB
        have hCond : ((if w oneW = 1#64 ∧ ∀ b ∈ r.pos, w (2 * b.toNat) = 1#64 ∧
              ((w (2 * n + b.toNat)).toNat < (w (2 * n + r.concl.toNat)).toNat ∨
               (w (2 * n + b.toNat) = w (2 * n + r.concl.toNat) ∧
                (w (3 * n + b.toNat)).toNat < (w (3 * n + r.concl.toNat)).toNat)) then 1#64 else 0#64) = 1#64 ∧
            ∀ d ∈ r.neg, w (2 * d.toNat + 1) = 0#64 ∧
              (w (2 * n + d.toNat)).toNat < (w (2 * n + r.concl.toNat)).toNat) ↔
          ((r.pos.all (fun b => decide (w (2 * b.toNat) = 1#64) &&
              decide ((w (2 * n + b.toNat)).toNat < (w (2 * n + r.concl.toNat)).toNat ∨
                (w (2 * n + b.toNat) = w (2 * n + r.concl.toNat) ∧
                 (w (3 * n + b.toNat)).toNat < (w (3 * n + r.concl.toNat)).toNat))) &&
            r.neg.all (fun d => decide (w (2 * d.toNat + 1) = 0#64) &&
              decide ((w (2 * n + d.toNat)).toNat < (w (2 * n + r.concl.toNat)).toNat))) = true) := by
          simp only [h1, true_and, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
          split
          · rename_i hp
            exact ⟨fun h => ⟨hp, h.2⟩, fun h => ⟨rfl, h.2⟩⟩
          · rename_i hp
            exact ⟨fun h => False.elim (by cases h.1), fun h => False.elim (hp h.1)⟩
        simp only [hCond]
      · rw [hVU2E, hVU1E]; unfold wfsRuleValidUB
        by_cases hp : ∀ b ∈ r.pos, w (2 * b.toNat + 1) = 1#64 ∧
            (w (4 * n + b.toNat)).toNat < (w (4 * n + r.concl.toNat)).toNat <;>
          by_cases hn : ∀ d ∈ r.neg, w (2 * d.toNat) = 0#64 <;>
          simp [h1, hp, hn, List.all_eq_true]
      · rw [hB2E, hB1E]; unfold wfsRuleBlockedB
        by_cases hp : ∃ b ∈ r.pos, w (2 * b.toNat + 1) = 0#64 ∧
            (w (2 * n + b.toNat)).toNat ≤ (w (2 * n + r.concl.toNat)).toNat <;>
          by_cases hn : ∃ d ∈ r.neg, w (2 * d.toNat) = 1#64 ∧
            (w (2 * n + d.toNat)).toNat ≤ (w (2 * n + r.concl.toNat)).toNat <;>
          simp [hz, hp, hn, List.any_eq_true]
    refine ⟨hSt1.trans (hSt2.trans (hSt23.trans (hSt34.trans (hSt45.trans hSt56)))), hBnd6, ?_, ?_⟩
    · intro w hz h1 hBool hs6 k hk
      have hs5 := hSt56.sat hs6; have hs4 := hSt45.sat hs5; have hs3 := hSt34.sat hs4; have hs2 := hSt23.sat hs3
      cases k with
      | zero =>
        obtain ⟨hF2E, hVT2E, hVU2E, hB2E⟩ := hEvalRule w hz h1 hBool hs2
        have hImpR := hs3.1 _ List.mem_cons_self
        have hOrR := hs4.1 _ List.mem_cons_self
        have hPackR := hs5.1 _ List.mem_cons_self
        dsimp only [assertImpliesBitRow] at hImpR
        rw [slabAndRow_sat_iff, slabLin_eval_word, slabLin_eval_xor, slabLin_eval_word,
          slabLin_eval_const, slabLin_eval_zero, hF2E] at hImpR
        simp only [assertOrBitsRow, slabAndRow_sat_iff, slabLin_eval_xor, slabLin_eval_word,
          slabLin_eval_const, slabLin_eval_zero, hB2E] at hOrR
        dsimp only [packLin] at hPackR
        rw [slabAndRow_sat_eqLin_iff, slabLin_eval_word, slabLin_eval_xor, slabLin_eval_xor,
          slabLin_eval_const, slabLin_eval_shift, slabLin_eval_shift, hVT2E, hVU2E] at hPackR
        simp only [SlabShiftOp.eval, show (32 : UInt8).toNat = 32 by decide,
          show (33 : UInt8).toNat = 33 by decide, show ¬(32 ≥ 64) by decide,
          show ¬(33 ≥ 64) by decide, ↓reduceIte] at hPackR
        refine ⟨fun hFT => ?_, fun hU0 => ?_, by simpa [packWfsRuleSummary_eq_xor] using hPackR⟩
        · simp only [List.getElem_cons_zero] at hFT ⊢
          rw [hFT] at hImpR; simp only [↓reduceIte] at hImpR
          rcases (hBool r.concl.toNat hR0.1).1 with t0 | t1; simp [t0] at hImpR; exact t1
        · simp only [List.getElem_cons_zero] at hU0 ⊢
          rw [hU0] at hOrR
          cases hBlkB : wfsRuleBlockedB n r w
          · simp [hBlkB] at hOrR
          · rfl
      | succ k' =>
        have h := hRestSnd w hz h1 hBool hs6 k' (by simp at hk; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 k'] using h
    · intro w hz h1 hBool hs0 hCond
      obtain ⟨w1, he1, hs1⟩ := hPosCmp w hs0
      obtain ⟨w2, he2, hs2⟩ := hNegCmp w1 hs1
      have hEq02 : ∀ m < st.nextWord, w2 m = w m := fun m hm =>
        (he2 m (Nat.lt_of_lt_of_le hm hSt1.le_next)).trans (he1 m hm)
      have hz2 : w2 zeroW = 0#64 := by rw [hEq02 zeroW hZero]; exact hz
      have h12 : w2 oneW = 1#64 := by rw [hEq02 oneW hOne]; exact h1
      have hBool2 : ∀ a < n, (w2 (2 * a) = 0#64 ∨ w2 (2 * a) = 1#64) ∧
          (w2 (2 * a + 1) = 0#64 ∨ w2 (2 * a + 1) = 1#64) := fun a ha => by
        rw [hEq02 (2 * a) (by omega), hEq02 (2 * a + 1) (by omega)]; exact hBool a ha
      have hCongrRule : ∀ r' : NormalRule,
          r'.concl.toNat < n ∧ (∀ b ∈ r'.pos, b.toNat < n) ∧ (∀ d ∈ r'.neg, d.toNat < n) →
          wfsRuleFiresLowerB r' w2 = wfsRuleFiresLowerB r' w ∧
          wfsRuleValidTB n r' w2 = wfsRuleValidTB n r' w ∧
          wfsRuleValidUB n r' w2 = wfsRuleValidUB n r' w ∧
          wfsRuleBlockedB n r' w2 = wfsRuleBlockedB n r' w := by
        intro r' hr'
        have hEqPos : ∀ b ∈ r'.pos,
            w2 (2 * b.toNat) = w (2 * b.toNat) ∧ w2 (2 * b.toNat + 1) = w (2 * b.toNat + 1) ∧
            w2 (2 * n + b.toNat) = w (2 * n + b.toNat) ∧ w2 (3 * n + b.toNat) = w (3 * n + b.toNat) ∧
            w2 (4 * n + b.toNat) = w (4 * n + b.toNat) := fun b hb => by
          have := hr'.2.1 b hb
          exact ⟨hEq02 _ (by omega), hEq02 _ (by omega), hEq02 _ (by omega), hEq02 _ (by omega), hEq02 _ (by omega)⟩
        have hEqNeg : ∀ d ∈ r'.neg,
            w2 (2 * d.toNat) = w (2 * d.toNat) ∧ w2 (2 * d.toNat + 1) = w (2 * d.toNat + 1) ∧
            w2 (2 * n + d.toNat) = w (2 * n + d.toNat) := fun d hd => by
          have := hr'.2.2 d hd
          exact ⟨hEq02 _ (by omega), hEq02 _ (by omega), hEq02 _ (by omega)⟩
        have hEqH1 : w2 (2 * n + r'.concl.toNat) = w (2 * n + r'.concl.toNat) := hEq02 _ (by omega)
        have hEqH2 : w2 (3 * n + r'.concl.toNat) = w (3 * n + r'.concl.toNat) := hEq02 _ (by omega)
        have hEqH3 : w2 (4 * n + r'.concl.toNat) = w (4 * n + r'.concl.toNat) := hEq02 _ (by omega)
        refine ⟨?_, ?_, ?_, ?_⟩
        · unfold wfsRuleFiresLowerB; congr 1
          · exact list_all_congr fun b hb => by rw [(hEqPos b hb).1]
          · exact list_all_congr fun d hd => by rw [(hEqNeg d hd).2.1]
        · unfold wfsRuleValidTB; congr 1
          · exact list_all_congr fun b hb => by obtain ⟨e1, _, e3, e4, _⟩ := hEqPos b hb; rw [e1, e3, e4, hEqH1, hEqH2]
          · exact list_all_congr fun d hd => by obtain ⟨_, e2, e3⟩ := hEqNeg d hd; rw [e2, e3, hEqH1]
        · unfold wfsRuleValidUB; congr 1
          · exact list_all_congr fun b hb => by obtain ⟨_, e2, _, _, e5⟩ := hEqPos b hb; rw [e2, e5, hEqH3]
          · exact list_all_congr fun d hd => by rw [(hEqNeg d hd).1]
        · unfold wfsRuleBlockedB
          have hAnyP : r'.pos.any (fun b => decide (w2 (2 * b.toNat + 1) = 0#64) &&
              decide ((w2 (2 * n + b.toNat)).toNat ≤ (w2 (2 * n + r'.concl.toNat)).toNat)) =
            r'.pos.any (fun b => decide (w (2 * b.toNat + 1) = 0#64) &&
              decide ((w (2 * n + b.toNat)).toNat ≤ (w (2 * n + r'.concl.toNat)).toNat)) := by
            rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
            constructor
            · rintro ⟨b, hb, h⟩; refine ⟨b, hb, ?_⟩; obtain ⟨_, e2, e3, _, _⟩ := hEqPos b hb
              rw [e2, e3, hEqH1] at h; exact h
            · rintro ⟨b, hb, h⟩; refine ⟨b, hb, ?_⟩; obtain ⟨_, e2, e3, _, _⟩ := hEqPos b hb
              rw [e2, e3, hEqH1]; exact h
          have hAnyN : r'.neg.any (fun d => decide (w2 (2 * d.toNat) = 1#64) &&
              decide ((w2 (2 * n + d.toNat)).toNat ≤ (w2 (2 * n + r'.concl.toNat)).toNat)) =
            r'.neg.any (fun d => decide (w (2 * d.toNat) = 1#64) &&
              decide ((w (2 * n + d.toNat)).toNat ≤ (w (2 * n + r'.concl.toNat)).toNat)) := by
            rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
            constructor
            · rintro ⟨d, hd, h⟩; refine ⟨d, hd, ?_⟩; obtain ⟨e1, _, e3⟩ := hEqNeg d hd
              rw [e1, e3, hEqH1] at h; exact h
            · rintro ⟨d, hd, h⟩; refine ⟨d, hd, ?_⟩; obtain ⟨e1, _, e3⟩ := hEqNeg d hd
              rw [e1, e3, hEqH1]; exact h
          rw [hAnyP, hAnyN]
      obtain ⟨hF2E, hVT2E, hVU2E, hB2E⟩ := hEvalRule w2 hz2 h12 hBool2 hs2
      obtain ⟨hCF, hCVT, hCVU, hCBlk⟩ := hCongrRule r hR0
      have hC0 := hCond 0 (by simp)
      simp only [List.getElem_cons_zero, Nat.add_zero] at hC0
      have hs3 : st3.Sat [tbl] w2 := by
        refine ⟨fun row hrow => ?_, hs2.2⟩
        rcases List.mem_cons.mp hrow with rfl | hm
        · dsimp only [assertImpliesBitRow]
          rw [slabAndRow_sat_iff, slabLin_eval_word, slabLin_eval_xor, slabLin_eval_word,
            slabLin_eval_const, slabLin_eval_zero, hF2E, hCF, hEq02 (2 * r.concl.toNat) (by omega)]
          cases hf : wfsRuleFiresLowerB r w
          · simp
          · simp [hC0.1 hf]
        · exact hs2.1 row hm
      have hs4 : st4.Sat [tbl] w2 := by
        refine ⟨fun row hrow => ?_, hs3.2⟩
        rcases List.mem_cons.mp hrow with rfl | hm
        · simp only [assertOrBitsRow, slabAndRow_sat_iff, slabLin_eval_xor, slabLin_eval_word,
            slabLin_eval_const, slabLin_eval_zero, hB2E, hCBlk,
            hEq02 (2 * r.concl.toNat + 1) (by omega)]
          rcases (hBool r.concl.toNat hR0.1).2 with u0 | u1
          · simp [u0, hC0.2.1 u0]
          · simp [u1]
        · exact hs3.1 row hm
      have hs5 : st5.Sat [tbl] w2 := by
        refine ⟨fun row hrow => ?_, hs4.2⟩
        rcases List.mem_cons.mp hrow with rfl | hm
        · dsimp only [packLin]
          rw [slabAndRow_sat_eqLin_iff, slabLin_eval_word, slabLin_eval_xor, slabLin_eval_xor,
            slabLin_eval_const, slabLin_eval_shift, slabLin_eval_shift,
            hEq02 (9 * n + startIdx) (by simp at hFit; omega), hVT2E, hVU2E, hCVT, hCVU]
          simp only [SlabShiftOp.eval, show (32 : UInt8).toNat = 32 by decide,
            show (33 : UInt8).toNat = 33 by decide, show ¬(32 ≥ 64) by decide,
            show ¬(33 ≥ 64) by decide, ↓reduceIte, ← packWfsRuleSummary_eq_xor]
          exact hC0.2.2
        · exact hs4.1 row hm
      have hCondRest : ∀ (k : Nat) (hk : k < rs.length),
          let r' := rs[k]'hk
          (wfsRuleFiresLowerB r' w2 = true → w2 (2 * r'.concl.toNat) = 1#64) ∧
          (w2 (2 * r'.concl.toNat + 1) = 0#64 → wfsRuleBlockedB n r' w2 = true) ∧
          w2 (9 * n + (startIdx + 1 + k)) =
            packWfsRuleSummary r'.concl (wfsRuleValidTB n r' w2) (wfsRuleValidUB n r' w2) := by
        intro k hk
        have hRk := hRBounds (rs[k]'hk) (List.mem_cons_of_mem r (List.getElem_mem hk))
        obtain ⟨cF, cVT, cVU, cBlk⟩ := hCongrRule (rs[k]'hk) hRk
        have hCk := hCond (k + 1) (by simp; omega)
        simp only [List.getElem_cons_succ] at hCk
        have hIdxEq : startIdx + 1 + k = startIdx + (k + 1) := by omega
        dsimp only
        rw [hIdxEq, cF, cVT, cVU, cBlk,
          hEq02 (2 * (rs[k]'hk).concl.toNat) (by omega),
          hEq02 (2 * (rs[k]'hk).concl.toNat + 1) (by omega),
          hEq02 (9 * n + (startIdx + (k + 1))) (by simp at hFit; omega)]
        exact hCk
      obtain ⟨w6, he56, hs6⟩ := hRestCmp w2 hz2 h12 hBool2 hs5 hCondRest
      exact ⟨w6, fun m hm => (he56 m (Nat.lt_of_lt_of_le hm hLe02)).trans (hEq02 m hm), hs6⟩

/-- **Well-Formedness Theorem (`emitWfsSlabCircuit_wf`)**:
    For every well-formed normal logic program `P`, `emitWfsSlabCircuit P` satisfies `SlabCircuit.WF`. -/
theorem emitWfsSlabCircuit_wf (P : NormalProgram) (hWf : P.wf = true) :
    (emitWfsSlabCircuit P).WF := by
  let n := P.numAtoms
  let m := P.rules.length
  let arenaLogK := evenLog2AtLeast2 m
  let arenaSize := 2 ^ arenaLogK
  let tbl : ShoutTableDecl := ⟨arenaLogK, 1, .witnessSlice (9 * n)⟩
  let st0 : SlabBuild := { nextWord := 9 * n + arenaSize }
  have hBnd0 : st0.Bounded 1 := ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  have hA := emitWfsAtoms_spec n arenaLogK n (Nat.le_refl n) st0 (Nat.le_refl _) hBnd0
  simp only [emitWfsSlabCircuit]
  generalize emitWfsAtoms n n st0 = st1 at hA ⊢; dsimp only at hA ⊢
  obtain ⟨hSt1, hBnd1, _, _⟩ := hA
  have hPow : 0 < arenaSize := Nat.two_pow_pos _
  have hTWf1 : ∀ t ∈ [tbl], t.WF st1.nextWord := by
    intro t ht; simp only [List.mem_singleton] at ht; subst ht
    exact ⟨Nat.zero_lt_one, by dsimp only [tbl, st0, arenaSize] at *; simp only [Nat.mul_one]; have := hSt1.le_next; omega⟩
  have hZ := emitConst_spec 0#64 st1 hTWf1 hBnd1
  rcases hEz : emitConst 0#64 st1 with ⟨zeroW, st2⟩
  rw [hEz] at hZ; dsimp only at hZ ⊢
  obtain ⟨hSt2, hBnd2, hZeroB, _, _⟩ := hZ
  have hTWf2 : ∀ t ∈ [tbl], t.WF st2.nextWord := fun t ht => shoutTable_wf_mono hSt2.le_next (hTWf1 t ht)
  have hO := emitConst_spec 1#64 st2 hTWf2 hBnd2
  rcases hEo : emitConst 1#64 st2 with ⟨oneW, st3⟩
  rw [hEo] at hO; dsimp only at hO ⊢
  obtain ⟨hSt3, hBnd3, hOneB, _, _⟩ := hO
  have hLe03 := Nat.le_trans hSt1.le_next (Nat.le_trans hSt2.le_next hSt3.le_next)
  have hR := emitWfsRules_spec n arenaLogK zeroW oneW P.rules 0 st3
    (Nat.le_trans (Nat.le_refl _) hLe03) (by simpa using evenLog2AtLeast2_le_pow m)
    (Nat.lt_of_lt_of_le hZeroB hSt3.le_next) hOneB (fun r hr => wf_rule_bounds hWf hr) hBnd3
  generalize emitWfsRules n (9 * n) zeroW oneW P.rules 0 st3 = st4 at hR ⊢; dsimp only at hR ⊢
  obtain ⟨hSt4, hBnd4, _, _⟩ := hR
  have hP := emitArenaZeroPad_spec (9 * n) arenaLogK m (arenaSize - m) st4
    (Nat.le_trans (Nat.le_refl _) (Nat.le_trans hLe03 hSt4.le_next))
    (by have : m ≤ arenaSize := evenLog2AtLeast2_le_pow m; omega) hBnd4
  generalize emitArenaZeroPad (9 * n) m (arenaSize - m) st4 = st5 at hP ⊢; dsimp only at hP ⊢
  obtain ⟨hSt5, hBnd5, _⟩ := hP
  have hLe05 : 9 * n + arenaSize ≤ st5.nextWord :=
    Nat.le_trans hLe03 (Nat.le_trans hSt4.le_next hSt5.le_next)
  refine ⟨fun idx hi => by dsimp only; have := List.mem_range.mp hi; omega,
    fun r hr => hBnd5.1 r (List.mem_reverse.mp hr),
    fun _ h => (by cases h),
    fun t ht => by simp only [List.mem_singleton] at ht; subst ht; exact ⟨Nat.zero_lt_one, by dsimp only; simp only [Nat.mul_one]; omega⟩,
    fun rd hrd => hBnd5.2 rd (List.mem_reverse.mp hrd)⟩

/-- **Master WFS `SlabCircuit` Soundness & Completeness (`wfsSlabCircuit_sat_iff_wfStatus`)**:
    For every well-formed normal logic program `P` (with `P.rules.length < 2^64`) and 3-valued
    status assignment `st : AtomId → WfStatus`, `emitWfsSlabCircuit P` is satisfiable on
    `pubIoOfStatuses P.numAtoms st` IF AND ONLY IF `st` matches the exact Van Gelder–Ross–Schlipf
    well-founded fixpoint `wfStatusOf (wfPair P).1 (wfPair P).2` on every atom `a < P.numAtoms`! -/
theorem wfsSlabCircuit_sat_iff_wfStatus (P : NormalProgram) (hWf : P.wf = true)
    (hRulesLt : P.rules.length < 2 ^ 64)
    (st : AtomId → WfStatus) :
    (∃ w, SlabCircuit.Sat (emitWfsSlabCircuit P) (pubIoOfStatuses P.numAtoms st) w) ↔
      (∀ a : AtomId, a.toNat < P.numAtoms → st a = wfStatusOf (wfPair P).1 (wfPair P).2 a) := by
  classical
  let n := P.numAtoms
  let m := P.rules.length
  let arenaLogK := evenLog2AtLeast2 m
  let arenaSize := 2 ^ arenaLogK
  let tbl : ShoutTableDecl := ⟨arenaLogK, 1, .witnessSlice (9 * n)⟩
  let st0 : SlabBuild := { nextWord := 9 * n + arenaSize }
  have hPow : 0 < arenaSize := Nat.two_pow_pos _
  have hBnd0 : st0.Bounded 1 := ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  have hNumLt32 : n < 2 ^ 32 := wf_numAtoms_lt hWf
  have hA := emitWfsAtoms_spec n arenaLogK n (Nat.le_refl n) st0 (Nat.le_refl _) hBnd0
  simp only [emitWfsSlabCircuit]
  generalize emitWfsAtoms n n st0 = st1 at hA ⊢; dsimp only at hA ⊢
  obtain ⟨hSt1, hBnd1, hAtomSnd, hAtomCmp⟩ := hA
  have hTWf1 : ∀ t ∈ [tbl], t.WF st1.nextWord := by
    intro t ht; simp only [List.mem_singleton] at ht; subst ht
    exact ⟨Nat.zero_lt_one, by dsimp only [tbl, st0, arenaSize] at *; simp only [Nat.mul_one]; have := hSt1.le_next; omega⟩
  have hZ := emitConst_spec 0#64 st1 hTWf1 hBnd1
  rcases hEz : emitConst 0#64 st1 with ⟨zeroW, st2⟩
  rw [hEz] at hZ; dsimp only at hZ ⊢
  obtain ⟨hSt2, hBnd2, hZeroB, hZeroSnd, hZeroCmp⟩ := hZ
  have hTWf2 : ∀ t ∈ [tbl], t.WF st2.nextWord := fun t ht => shoutTable_wf_mono hSt2.le_next (hTWf1 t ht)
  have hO := emitConst_spec 1#64 st2 hTWf2 hBnd2
  rcases hEo : emitConst 1#64 st2 with ⟨oneW, st3⟩
  rw [hEo] at hO; dsimp only at hO ⊢
  obtain ⟨hSt3, hBnd3, hOneB, hOneSnd, hOneCmp⟩ := hO
  have hLe03 := Nat.le_trans hSt1.le_next (Nat.le_trans hSt2.le_next hSt3.le_next)
  have hR := emitWfsRules_spec n arenaLogK zeroW oneW P.rules 0 st3
    (Nat.le_trans (Nat.le_refl _) hLe03) (by simpa using evenLog2AtLeast2_le_pow m)
    (Nat.lt_of_lt_of_le hZeroB hSt3.le_next) hOneB (fun r hr => wf_rule_bounds hWf hr) hBnd3
  generalize emitWfsRules n (9 * n) zeroW oneW P.rules 0 st3 = st4 at hR ⊢; dsimp only at hR ⊢
  obtain ⟨hSt4, hBnd4, hRuleSnd, hRuleCmp⟩ := hR
  have hP := emitArenaZeroPad_spec (9 * n) arenaLogK m (arenaSize - m) st4
    (Nat.le_trans (Nat.le_refl _) (Nat.le_trans hLe03 hSt4.le_next))
    (by have : m ≤ arenaSize := evenLog2AtLeast2_le_pow m; omega) hBnd4
  generalize emitArenaZeroPad (9 * n) m (arenaSize - m) st4 = st5 at hP ⊢; dsimp only at hP ⊢
  obtain ⟨hSt5, _, hPadIff⟩ := hP
  have hUint32Rt : ∀ a < n, (UInt32.ofNat a).toNat = a := fun a ha => by
    change (BitVec.ofNat 32 a).toNat = a
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  constructor
  · rintro ⟨w, hPubLen, hPubAll, hAnd, _, hSh⟩
    have hs5 : st5.Sat [tbl] w :=
      ⟨fun r hr => hAnd r (List.mem_reverse.mpr hr), fun rd hrd => hSh rd (List.mem_reverse.mpr hrd)⟩
    obtain ⟨hs4, hPadZ⟩ := (hPadIff w).mp hs5
    have hs3 := hSt4.sat hs4; have hs2 := hSt3.sat hs3; have hs1 := hSt2.sat hs2
    have hZ0 : w zeroW = 0#64 := hZeroSnd w hs2
    have hO1 : w oneW = 1#64 := hOneSnd w hs3
    have hAtAll := hAtomSnd w hs1
    have hBool : ∀ a < n, (w (2 * a) = 0#64 ∨ w (2 * a) = 1#64) ∧
        (w (2 * a + 1) = 0#64 ∨ w (2 * a + 1) = 1#64) := fun a ha =>
      ⟨(hAtAll a ha).1, (hAtAll a ha).2.1⟩
    let tSet : AtomSet := fun a => decide (a.toNat < n) && (st a == .supported)
    let uSet : AtomSet := fun a => decide (a.toNat < n) && (st a != .unsupported)
    have hTWord : ∀ a : AtomId, a.toNat < n → w (2 * a.toNat) = if tSet a then 1#64 else 0#64 := by
      intro a ha
      have hP := hPubAll (2 * a.toNat) (by rw [pubIoOfStatuses_length]; omega) (by simp; omega)
      simp only [List.getElem_range] at hP
      have hG := (pubIoOfStatuses_getElem n st ha).1
      rw [hP, hG, UInt32.ofNat_toNat]
      simp [tSet, ha]
    have hUWord : ∀ a : AtomId, a.toNat < n → w (2 * a.toNat + 1) = if uSet a then 1#64 else 0#64 := by
      intro a ha
      have hP := hPubAll (2 * a.toNat + 1) (by rw [pubIoOfStatuses_length]; omega) (by simp; omega)
      simp only [List.getElem_range] at hP
      have hG := (pubIoOfStatuses_getElem n st ha).2
      rw [hP, hG, UInt32.ofNat_toNat]
      simp [uSet, ha]
    have hRulesAll := hRuleSnd w hZ0 hO1 hBool hs4
    let stageFn : AtomId → Word64 := fun a => if a.toNat < n then w (2 * n + a.toNat) else 0#64
    let rankTFn : AtomId → Word64 := fun a => if a.toNat < n then w (3 * n + a.toNat) else 0#64
    let rankUFn : AtomId → Word64 := fun a => if a.toNat < n then w (4 * n + a.toNat) else 0#64
    let suppTFn : AtomId → Nat := fun a => if a.toNat < n then (w (5 * n + a.toNat)).toNat else 0
    let suppUFn : AtomId → Nat := fun a => if a.toNat < n then (w (7 * n + a.toNat)).toNat else 0
    let validTFn : Nat → Bool := fun i =>
      match P.rules[i]? with | none => false | some r => wfsRuleValidTB n r w
    let validUFn : Nat → Bool := fun i =>
      match P.rules[i]? with | none => false | some r => wfsRuleValidUB n r w
    let lexWitFn : Nat → Nat → Word64 × Word64 × Word64 × Word64 × Word64 × Word64 := fun i j =>
      match P.rules[i]? with
      | none => (0#64, 0#64, 0#64, 0#64, 0#64, 0#64)
      | some r => match r.pos[j]? with
        | none => (0#64, 0#64, 0#64, 0#64, 0#64, 0#64)
        | some b =>
          (borrowWord (stageFn b) (stageFn r.concl),
           borrowWord 0#64 (stageFn b ^^^ stageFn r.concl),
           borrowWord (rankTFn b) (rankTFn r.concl),
           if (stageFn b).toNat < (stageFn r.concl).toNat then 1#64 else 0#64,
           if stageFn b = stageFn r.concl then 1#64 else 0#64,
           if (rankTFn b).toNat < (rankTFn r.concl).toNat then 1#64 else 0#64)
    let negWitFn : Nat → Nat → Word64 := fun i j =>
      match P.rules[i]? with
      | none => 0#64
      | some r => match r.neg[j]? with
        | none => 0#64 | some d => borrowWord (stageFn d) (stageFn r.concl)
    let rankUWitFn : Nat → Nat → Word64 := fun i j =>
      match P.rules[i]? with
      | none => 0#64
      | some r => match r.pos[j]? with
        | none => 0#64 | some b => borrowWord (rankUFn b) (rankUFn r.concl)
    -- Constructive blocker extractor for any rule `i` with `uSet r.concl = false`!
    have hBlkEx : ∀ (i : Nat) (hi : i < P.rules.length), uSet (P.rules[i]'hi).concl = false →
        ∃ (p : Bool × Nat),
          if p.1 then
            ∃ (hj : p.2 < (P.rules[i]'hi).neg.length),
              let d := (P.rules[i]'hi).neg[p.2]'hj
              tSet d = true ∧ (stageFn d).toNat ≤ (stageFn (P.rules[i]'hi).concl).toNat
          else
            ∃ (hj : p.2 < (P.rules[i]'hi).pos.length),
              let b := (P.rules[i]'hi).pos[p.2]'hj
              uSet b = false ∧ (stageFn b).toNat ≤ (stageFn (P.rules[i]'hi).concl).toNat := by
      intro i hi huc
      have hRi := wf_rule_bounds hWf (List.getElem_mem hi)
      have hU0 : w (2 * (P.rules[i]'hi).concl.toNat + 1) = 0#64 := by
        rw [hUWord _ hRi.1, huc]; rfl
      have hBlk := (hRulesAll i hi).2.1 hU0
      simp only [wfsRuleBlockedB, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hBlk
      rcases hBlk with ⟨b, hb, hUb0, hLe⟩ | ⟨d, hd, hTd1, hLe⟩
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
        have hbLt := hRi.2.1 _ (List.getElem_mem hj)
        have hUbF : uSet ((P.rules[i]'hi).pos[j]'hj) = false := by
          rw [hUWord _ hbLt] at hUb0; cases hU : uSet ((P.rules[i]'hi).pos[j]'hj); rfl; simp [hU] at hUb0
        exact ⟨(false, j), hj, hUbF, by simpa [stageFn, n, hbLt, hRi.1] using hLe⟩
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hd
        have hdLt := hRi.2.2 _ (List.getElem_mem hj)
        have hTdT : tSet ((P.rules[i]'hi).neg[j]'hj) = true := by
          rw [hTWord _ hdLt] at hTd1; cases hT : tSet ((P.rules[i]'hi).neg[j]'hj); simp [hT] at hTd1; rfl
        exact ⟨(true, j), hj, hTdT, by simpa [stageFn, n, hdLt, hRi.1] using hLe⟩
    let blkPairFn : Nat → Bool × Nat := fun i =>
      if hi : i < P.rules.length then
        if hu : uSet (P.rules[i]'hi).concl = false then Classical.choose (hBlkEx i hi hu) else (false, 0)
      else (false, 0)
    let blkIsNegFn : Nat → Bool := fun i => (blkPairFn i).1
    let blkIdxFn : Nat → Nat := fun i => (blkPairFn i).2
    let blkLeqWitFn : Nat → Word64 := fun i =>
      if hi : i < P.rules.length then
        let r := P.rules[i]'hi
        if blkIsNegFn i then
          match r.neg[blkIdxFn i]? with | none => 0#64 | some d => borrowWord (stageFn r.concl) (stageFn d)
        else
          match r.pos[blkIdxFn i]? with | none => 0#64 | some b => borrowWord (stageFn r.concl) (stageFn b)
      else 0#64
    let arena : List Word64 := (List.range arenaSize).map fun i => w (9 * n + i)
    have hSound := rankedReasonsZk_wfs_sound (P := P) (t := tSet) (u := uSet) (cert := ⟨stageFn, rankTFn, rankUFn, suppTFn, suppUFn,
      validTFn, validUFn, lexWitFn, negWitFn, rankUWitFn, blkIsNegFn, blkIdxFn, blkLeqWitFn, arena⟩) ?_
    · intro a ha
      have hSt := hSound.2.2 a
      have hOwn : wfStatusOf tSet uSet a = st a := by
        unfold wfStatusOf tSet uSet
        cases hS : st a <;> simp [n, ha]
      exact hOwn.symm.trans hSt
    · refine ⟨hWf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro a hGe; simp [tSet, uSet, show ¬ (a.toNat < n) by omega]
      · intro a; unfold WordAndRowSat
        by_cases ha : a.toNat < n
        · cases hS : st a <;> simp [tSet, uSet, ha, hS]
        · simp [tSet, uSet, ha]
      · intro r hr
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hr
        have hRk := wf_rule_bounds hWf hr
        unfold WordAndRowSat
        by_cases hf : fires uSet tSet (P.rules[k]'hk) = true
        · obtain ⟨hp, hn⟩ := fires_iff.mp hf
          have hFL : wfsRuleFiresLowerB (P.rules[k]'hk) w = true := by
            simp only [wfsRuleFiresLowerB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
            exact ⟨fun b hb => by rw [hTWord b (hRk.2.1 b hb), hp b hb]; rfl,
              fun d hd => by rw [hUWord d (hRk.2.2 d hd), hn d hd]; rfl⟩
          have hT1 := (hRulesAll k hk).1 hFL
          rw [hTWord _ hRk.1] at hT1
          cases hTc : tSet (P.rules[k]'hk).concl
          · simp [hTc] at hT1
          · simp [hf]
        · simp [hf]
      · dsimp only; simp only [arena, List.length_map, List.length_range]; exact evenLog2AtLeast2_le_pow m
      · intro i hi
        have hRi := wf_rule_bounds hWf (List.getElem_mem hi)
        have hIltA : i < arenaSize := Nat.lt_of_lt_of_le hi (evenLog2AtLeast2_le_pow m)
        have hArenaI : arena[i]? = some (w (9 * n + i)) := by
          simp [arena, List.getElem?_map, List.getElem?_range hIltA]
        have hPackI := (hRulesAll i hi).2.2
        simp only [Nat.zero_add] at hPackI
        have hVTDef : validTFn i = wfsRuleValidTB n (P.rules[i]'hi) w := by
          simp [validTFn, List.getElem?_eq_getElem hi]
        have hVUDef : validUFn i = wfsRuleValidUB n (P.rules[i]'hi) w := by
          simp [validUFn, List.getElem?_eq_getElem hi]
        refine ⟨by dsimp only; rw [hArenaI, hPackI, hVTDef, hVUDef], ?_, ?_, ?_⟩
        · intro hVT
          dsimp only at hVT ⊢
          rw [hVTDef] at hVT
          simp only [wfsRuleValidTB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hVT
          refine ⟨fun j hj => ?_, fun j hj => ?_⟩
          · let b := (P.rules[i]'hi).pos[j]'hj
            have hbMem : b ∈ (P.rules[i]'hi).pos := List.getElem_mem hj
            have hbLt := hRi.2.1 b hbMem
            obtain ⟨hTb1, hLex⟩ := hVT.1 b hbMem
            have hTb : tSet b = true := by rw [hTWord b hbLt] at hTb1; cases h : tSet b; simp [h] at hTb1; rfl
            refine ⟨hTb, ?_⟩
            have hLex' : (stageFn b).toNat < (stageFn (P.rules[i]'hi).concl).toNat ∨
                (stageFn b = stageFn (P.rules[i]'hi).concl ∧ (rankTFn b).toNat < (rankTFn (P.rules[i]'hi).concl).toNat) := by
              simpa [stageFn, rankTFn, n, hbLt, hRi.1] using hLex
            dsimp only [lexWitFn]
            rw [List.getElem?_eq_getElem hi]; dsimp only; rw [List.getElem?_eq_getElem hj]; dsimp only
            refine ⟨ltu64Gadget_complete _ _, eq64Gadget_complete _ _, ltu64Gadget_complete _ _, ?_⟩
            unfold WordAndRowSat
            rcases hLex' with hlt | ⟨heq, hr'⟩
            · dsimp only [b] at hlt; simp [hlt]
            · dsimp only [b] at heq hr'; simp [heq, hr']
          · let d := (P.rules[i]'hi).neg[j]'hj
            have hdMem : d ∈ (P.rules[i]'hi).neg := List.getElem_mem hj
            have hdLt := hRi.2.2 d hdMem
            obtain ⟨hUd0, hLt⟩ := hVT.2 d hdMem
            have hUd : uSet d = false := by rw [hUWord d hdLt] at hUd0; cases h : uSet d; rfl; simp [h] at hUd0
            refine ⟨hUd, ?_⟩
            have hLt' : (stageFn d).toNat < (stageFn (P.rules[i]'hi).concl).toNat := by
              simpa [stageFn, n, hdLt, hRi.1] using hLt
            dsimp only [negWitFn]
            rw [List.getElem?_eq_getElem hi]; dsimp only; rw [List.getElem?_eq_getElem hj]; dsimp only
            simpa [hLt'] using ltu64Gadget_complete (stageFn d) (stageFn (P.rules[i]'hi).concl)
        · intro hVU
          dsimp only at hVU ⊢
          rw [hVUDef] at hVU
          simp only [wfsRuleValidUB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hVU
          refine ⟨fun d hd => ?_, fun j hj => ?_⟩
          · have hTd0 := hVU.2 d hd
            rw [hTWord d (hRi.2.2 d hd)] at hTd0; cases h : tSet d; rfl; simp [h] at hTd0
          · let b := (P.rules[i]'hi).pos[j]'hj
            have hbMem : b ∈ (P.rules[i]'hi).pos := List.getElem_mem hj
            have hbLt := hRi.2.1 b hbMem
            obtain ⟨hUb1, hLt⟩ := hVU.1 b hbMem
            have hUb : uSet b = true := by rw [hUWord b hbLt] at hUb1; cases h : uSet b; simp [h] at hUb1; rfl
            refine ⟨hUb, ?_⟩
            have hLt' : (rankUFn b).toNat < (rankUFn (P.rules[i]'hi).concl).toNat := by
              simpa [rankUFn, n, hbLt, hRi.1] using hLt
            dsimp only [rankUWitFn]
            rw [List.getElem?_eq_getElem hi]; dsimp only; rw [List.getElem?_eq_getElem hj]; dsimp only
            simpa [hLt'] using ltu64Gadget_complete (rankUFn b) (rankUFn (P.rules[i]'hi).concl)
        · intro huc
          have hPairEq : blkPairFn i = Classical.choose (hBlkEx i hi huc) := by simp [blkPairFn, hi, huc]
          have hSpec := Classical.choose_spec (hBlkEx i hi huc)
          rw [← hPairEq] at hSpec
          dsimp only [blkIsNegFn, blkIdxFn]
          by_cases hB : (blkPairFn i).1 = true
          · simp only [hB, ↓reduceIte] at hSpec ⊢
            obtain ⟨hj, htd, hLe⟩ := hSpec
            refine ⟨hj, htd, ?_⟩
            have hWit : blkLeqWitFn i = borrowWord (stageFn (P.rules[i]'hi).concl)
                (stageFn ((P.rules[i]'hi).neg[(blkPairFn i).2]'hj)) := by
              simp only [blkLeqWitFn, blkIsNegFn, blkIdxFn, hi, ↓reduceDIte, hB, ↓reduceIte,
                List.getElem?_eq_getElem hj]
            rw [hWit]
            simpa [hLe] using leq64Gadget_complete (stageFn ((P.rules[i]'hi).neg[(blkPairFn i).2]'hj))
              (stageFn (P.rules[i]'hi).concl)
          · have hBf : (blkPairFn i).1 = false := by
              cases h : (blkPairFn i).1
              · rfl
              · exact False.elim (hB h)
            simp only [hBf, Bool.false_eq_true, ↓reduceIte] at hSpec ⊢
            obtain ⟨hj, hub, hLe⟩ := hSpec
            refine ⟨hj, hub, ?_⟩
            have hWit : blkLeqWitFn i = borrowWord (stageFn (P.rules[i]'hi).concl)
                (stageFn ((P.rules[i]'hi).pos[(blkPairFn i).2]'hj)) := by
              simp only [blkLeqWitFn, blkIsNegFn, blkIdxFn, hi, ↓reduceDIte, hBf, Bool.false_eq_true, ↓reduceIte,
                List.getElem?_eq_getElem hj]
            rw [hWit]
            simpa [hLe] using leq64Gadget_complete (stageFn ((P.rules[i]'hi).pos[(blkPairFn i).2]'hj))
              (stageFn (P.rules[i]'hi).concl)
      · intro i hGe hLt
        dsimp only at hLt ⊢
        simp only [arena, List.length_map, List.length_range] at hLt
        rw [show arena[i]? = some (w (9 * n + i)) by simp [arena, List.getElem?_map, List.getElem?_range hLt]]
        have hZ := hPadZ (i - m) (by omega)
        have hIdx : 9 * n + m + (i - m) = 9 * n + i := by omega
        rw [hIdx] at hZ; rw [hZ]
      · intro a hta
        have haLt : a.toNat < n := by simp only [tSet, Bool.and_eq_true, decide_eq_true_eq] at hta; exact hta.1
        obtain ⟨_, _, _, hLtT, hEqT, hMT, _, _, _⟩ := hAtAll a.toNat haLt
        have hST : suppTFn a = (w (5 * n + a.toNat)).toNat := by simp [suppTFn, haLt]
        dsimp only
        rw [hST]
        refine ⟨w (6 * n + a.toNat), ?_, hMT (by rw [hTWord a haLt, hta]; rfl)⟩
        rw [show arena[(w (5 * n + a.toNat)).toNat]? = some (w (9 * n + (w (5 * n + a.toNat)).toNat)) by
          simp [arena, arenaSize, List.getElem?_map, List.getElem?_range hLtT], ← hEqT]
      · intro a hua
        have haLt : a.toNat < n := by simp only [uSet, Bool.and_eq_true, decide_eq_true_eq] at hua; exact hua.1
        obtain ⟨_, _, _, _, _, _, hLtU, hEqU, hMU⟩ := hAtAll a.toNat haLt
        have hSU : suppUFn a = (w (7 * n + a.toNat)).toNat := by simp [suppUFn, haLt]
        dsimp only
        rw [hSU]
        refine ⟨w (8 * n + a.toNat), ?_, hMU (by rw [hUWord a haLt, hua]; rfl)⟩
        rw [show arena[(w (7 * n + a.toNat)).toNat]? = some (w (9 * n + (w (7 * n + a.toNat)).toNat)) by
          simp [arena, arenaSize, List.getElem?_map, List.getElem?_range hLtU], ← hEqU]
  · intro hStEq
    obtain ⟨cert, hValid⟩ := rankedReasonsZk_wfs_complete hWf
    let t := (wfPair P).1
    let u := (wfPair P).2
    rcases hValid with ⟨_, _, hMono, hLowerCl, _, hRulesV, hPadV, hQTV, hQUV⟩
    have hSubTU : ∀ a, t a = true → u a = true := wf_supported_sub_possible hWf
    have hStMatchT : ∀ a < n, (st (UInt32.ofNat a) == .supported) = t (UInt32.ofNat a) := by
      intro a ha
      have hS := hStEq (UInt32.ofNat a) (by rw [hUint32Rt a ha]; exact ha)
      rw [hS]; unfold wfStatusOf; dsimp only [t, u]
      cases ht : (wfPair P).1 (UInt32.ofNat a) <;> cases hu : (wfPair P).2 (UInt32.ofNat a) <;> rfl
    have hStMatchU : ∀ a < n, (st (UInt32.ofNat a) != .unsupported) = u (UInt32.ofNat a) := by
      intro a ha
      have hS := hStEq (UInt32.ofNat a) (by rw [hUint32Rt a ha]; exact ha)
      rw [hS]; unfold wfStatusOf; dsimp only [t, u]
      cases ht : (wfPair P).1 (UInt32.ofNat a) with
      | true => have hu := hSubTU _ ht; dsimp only [u] at hu; simp [hu]
      | false => cases hu : (wfPair P).2 (UInt32.ofNat a) <;> rfl
    let validTB : Nat → Bool := fun i =>
      match P.rules[i]? with
      | none => false
      | some r =>
        r.pos.all (fun b => t b &&
          decide ((cert.stage b).toNat < (cert.stage r.concl).toNat ∨
            (cert.stage b = cert.stage r.concl ∧ (cert.rankT b).toNat < (cert.rankT r.concl).toNat))) &&
        r.neg.all (fun d => !u d && decide ((cert.stage d).toNat < (cert.stage r.concl).toNat))
    let validUB : Nat → Bool := fun i =>
      match P.rules[i]? with
      | none => false
      | some r =>
        r.pos.all (fun b => u b && decide ((cert.rankU b).toNat < (cert.rankU r.concl).toNat)) &&
        r.neg.all (fun d => !t d)
    let arenaVal : Nat → Word64 := fun i =>
      match P.rules[i]? with
      | none => 0#64
      | some r => packWfsRuleSummary r.concl (validTB i) (validUB i)
    let suppTNat : Nat → Nat := fun a => if t (UInt32.ofNat a) then cert.supportT (UInt32.ofNat a) else 0
    let suppUNat : Nat → Nat := fun a => if u (UInt32.ofNat a) then cert.supportU (UInt32.ofNat a) else 0
    have hSuppTInfo : ∀ a < n, t (UInt32.ofNat a) = true →
        cert.supportT (UInt32.ofNat a) < m ∧
        (arenaVal (cert.supportT (UInt32.ofNat a)) &&& 0x1_FFFFFFFF#64) = (BitVec.ofNat 64 a ||| (1#64 <<< 32)) := by
      intro a ha hta
      obtain ⟨wA, hAw, hMask⟩ := hQTV (UInt32.ofNat a) hta
      let idx := cert.supportT (UInt32.ofNat a)
      have hIdxLtA : idx < cert.ruleArena.length :=
        Decidable.byContradiction fun hge => by rw [List.getElem?_eq_none (by omega)] at hAw; cases hAw
      have hIdxLtM : idx < m := by
        by_cases hlt : idx < m
        · exact hlt
        · have hZ := hPadV idx (by omega) hIdxLtA
          rw [hZ, Option.some.injEq] at hAw; subst hAw
          have hb32 := congrArg (fun x => x.getLsbD 32) hMask; simp at hb32
      obtain ⟨hArenaI, hValT, _, _⟩ := hRulesV idx hIdxLtM
      rw [hArenaI, Option.some.injEq] at hAw; subst hAw
      -- Extract `concl = UInt32.ofNat a` and `validSupportTFlag idx = true` from `hMask`
      have hb32 := congrArg (fun x => x.getLsbD 32) hMask
      have hFlagT : cert.validSupportTFlag idx = true := by
        cases hF : cert.validSupportTFlag idx
        · have hc32 : (BitVec.ofNat 64 (P.rules[idx]'hIdxLtM).concl.toNat).getLsbD 32 = false := by
            rw [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
            have hdiv : (P.rules[idx]'hIdxLtM).concl.toNat / 2 ^ 32 = 0 :=
              Nat.div_eq_of_lt (P.rules[idx]'hIdxLtM).concl.toBitVec.isLt
            simp [hdiv]
          cases hU : cert.validSupportUFlag idx <;>
            simp only [packWfsRuleSummary, hF, hU, Bool.false_eq_true, ↓reduceIte, BitVec.or_zero,
              BitVec.getLsbD_and, BitVec.getLsbD_or, hc32,
              show (0x1_FFFFFFFF#64 : Word64).getLsbD 32 = true by decide,
              show (1#64 <<< 32 : Word64).getLsbD 32 = true by decide,
              show (1#64 <<< 33 : Word64).getLsbD 32 = false by decide,
              Bool.or_false, Bool.or_true, Bool.false_and] at hb32
        · rfl
      have hHeadNat : (P.rules[idx]'hIdxLtM).concl.toNat = a := by
        have hAnd := congrArg (fun x => x &&& 0xFFFFFFFF#64) hMask
        have hLowL : (packWfsRuleSummary (P.rules[idx]'hIdxLtM).concl (cert.validSupportTFlag idx)
            (cert.validSupportUFlag idx) &&& 0x1_FFFFFFFF#64) &&& 0xFFFFFFFF#64 =
            BitVec.ofNat 64 (P.rules[idx]'hIdxLtM).concl.toNat := by
          rw [BitVec.and_assoc, show (0x1_FFFFFFFF#64 &&& 0xFFFFFFFF#64) = 0xFFFFFFFF#64 by decide]
          apply BitVec.eq_of_getLsbD_eq; intro j hj
          simp only [packWfsRuleSummary, BitVec.getLsbD_and, BitVec.getLsbD_or]
          by_cases h32 : j < 32
          · have hM : (0xFFFFFFFF#64 : Word64).getLsbD j = true := by
              rw [BitVec.getLsbD_ofNat]; simp only [hj, decide_true, Bool.true_and]
              have : (0xFFFFFFFF : Nat) = 2 ^ 32 - 1 := by decide
              rw [this, Nat.testBit_two_pow_sub_one]; simp [h32]
            cases cert.validSupportTFlag idx <;> cases cert.validSupportUFlag idx <;>
              simp only [hM, Bool.and_true, Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_zero,
                BitVec.getLsbD_shiftLeft, hj, decide_true, Bool.true_and,
                h32, show j < 33 by omega, Bool.not_true, Bool.false_and, Bool.or_false]
          · have hM : (0xFFFFFFFF#64 : Word64).getLsbD j = false := by
              rw [BitVec.getLsbD_ofNat]; simp only [hj, decide_true, Bool.true_and]
              have : (0xFFFFFFFF : Nat) = 2 ^ 32 - 1 := by decide
              rw [this, Nat.testBit_two_pow_sub_one]; simp [h32]
            have hC : (BitVec.ofNat 64 (P.rules[idx]'hIdxLtM).concl.toNat).getLsbD j = false := by
              rw [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
              have hdiv : (P.rules[idx]'hIdxLtM).concl.toNat / 2 ^ j = 0 :=
                Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (P.rules[idx]'hIdxLtM).concl.toBitVec.isLt
                  (Nat.pow_le_pow_right (by decide) (by omega)))
              simp [hj, hdiv]
            simp only [hM, hC, Bool.and_false]
        have hLowR : (BitVec.ofNat 64 (UInt32.ofNat a).toNat ||| (1#64 <<< 32)) &&& 0xFFFFFFFF#64 =
            BitVec.ofNat 64 a := by
          rw [hUint32Rt a ha]
          apply BitVec.eq_of_getLsbD_eq; intro j hj
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
          by_cases h32 : j < 32
          · have hM : (0xFFFFFFFF#64 : Word64).getLsbD j = true := by
              rw [BitVec.getLsbD_ofNat]; simp only [hj, decide_true, Bool.true_and]
              have : (0xFFFFFFFF : Nat) = 2 ^ 32 - 1 := by decide
              rw [this, Nat.testBit_two_pow_sub_one]; simp [h32]
            simp only [hM, Bool.and_true, BitVec.getLsbD_shiftLeft, hj, decide_true,
              Bool.true_and, h32, Bool.not_true, Bool.false_and, Bool.or_false]
          · have hM : (0xFFFFFFFF#64 : Word64).getLsbD j = false := by
              rw [BitVec.getLsbD_ofNat]; simp only [hj, decide_true, Bool.true_and]
              have : (0xFFFFFFFF : Nat) = 2 ^ 32 - 1 := by decide
              rw [this, Nat.testBit_two_pow_sub_one]; simp [h32]
            have hA : (BitVec.ofNat 64 a).getLsbD j = false := by
              rw [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
              have hdiv : a / 2 ^ j = 0 :=
                Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (show a < 2 ^ 32 by omega)
                  (Nat.pow_le_pow_right (by decide) (by omega)))
              simp [hj, hdiv]
            simp only [hM, hA, Bool.and_false]
        rw [hLowL, hLowR] at hAnd
        have ht := congrArg BitVec.toNat hAnd
        simp only [BitVec.toNat_ofNat] at ht
        have h1 : (P.rules[idx]'hIdxLtM).concl.toNat < 2 ^ 64 := Nat.lt_trans (P.rules[idx]'hIdxLtM).concl.toBitVec.isLt (by decide)
        have h2 : a < 2 ^ 64 := by omega
        rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at ht; exact ht
      obtain ⟨hPosT, hNegT⟩ := hValT hFlagT
      have hVBT : validTB idx = true := by
        simp only [validTB, List.getElem?_eq_getElem hIdxLtM, Bool.and_eq_true, List.all_eq_true,
          Bool.not_eq_true', decide_eq_true_eq]
        refine ⟨fun b hb => ?_, fun d hd => ?_⟩
        · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
          obtain ⟨htb, hLex⟩ := hPosT j hj
          exact ⟨htb, (lexLt64Gadget_sound hLex).mp rfl⟩
        · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hd
          obtain ⟨hud, hLtu⟩ := hNegT j hj
          have hLtuS := ltu64Gadget_sound hLtu
          refine ⟨hud, ?_⟩
          by_cases hlt : (cert.stage ((P.rules[idx]'hIdxLtM).neg[j]'hj)).toNat <
              (cert.stage (P.rules[idx]'hIdxLtM).concl).toNat
          · exact hlt
          · simp [hlt] at hLtuS
      refine ⟨hIdxLtM, ?_⟩
      change (arenaVal idx &&& 0x1_FFFFFFFF#64) = _
      simp only [arenaVal, List.getElem?_eq_getElem hIdxLtM, hVBT]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [packWfsRuleSummary, ↓reduceIte, BitVec.getLsbD_and, BitVec.getLsbD_or, hHeadNat]
      by_cases h32 : j < 32
      · have hM : (0x1_FFFFFFFF#64 : Word64).getLsbD j = true := by
          rw [BitVec.getLsbD_ofNat]; simp only [hj, decide_true, Bool.true_and]
          have : (0x1_FFFFFFFF : Nat) = 2 ^ 33 - 1 := by decide
          rw [this, Nat.testBit_two_pow_sub_one]; simp [show j < 33 by omega]
        cases validUB idx <;> simp only [hM, Bool.and_true, Bool.false_eq_true, ↓reduceIte,
          BitVec.getLsbD_zero, BitVec.getLsbD_shiftLeft, hj, decide_true,
          Bool.true_and, h32, show j < 33 by omega, Bool.not_true, Bool.false_and, Bool.or_false]
      · by_cases hj32 : j = 32
        · subst hj32; cases validUB idx <;> simp only [Bool.false_eq_true, ↓reduceIte,
            BitVec.getLsbD_zero,
            show (1#64 <<< 32 : Word64).getLsbD 32 = true by decide,
            show (1#64 <<< 33 : Word64).getLsbD 32 = false by decide,
            show (0x1_FFFFFFFF#64 : Word64).getLsbD 32 = true by decide,
            Bool.or_true, Bool.or_false, Bool.true_and]
        · have hM : (0x1_FFFFFFFF#64 : Word64).getLsbD j = false := by
            rw [BitVec.getLsbD_ofNat]; simp only [hj, decide_true, Bool.true_and]
            have : (0x1_FFFFFFFF : Nat) = 2 ^ 33 - 1 := by decide
            rw [this, Nat.testBit_two_pow_sub_one]; simp [show ¬ j < 33 by omega]
          have hA : (BitVec.ofNat 64 a).getLsbD j = false := by
            rw [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
            have hdiv : a / 2 ^ j = 0 :=
              Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (show a < 2 ^ 32 by omega)
                (Nat.pow_le_pow_right (by decide) (by omega)))
            simp [hj, hdiv]
          have hS32 : (1#64 <<< 32 : Word64).getLsbD j = false := by
            rw [BitVec.getLsbD_shiftLeft]; simp only [hj, decide_true, Bool.true_and,
              show ¬ (j < 32) by omega, decide_false, Bool.not_false, BitVec.getLsbD_ofNat,
              show j - 32 < 64 by omega, Nat.testBit_eq_decide_div_mod_eq]
            have hdiv : 1 / 2 ^ (j - 32) = 0 :=
              Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (show 1 < 2 ^ 1 by decide)
                (Nat.pow_le_pow_right (by decide) (by omega)))
            simp [hdiv]
          simp only [hM, hA, hS32, Bool.and_false, Bool.false_or]
    have hSuppUInfo : ∀ a < n, u (UInt32.ofNat a) = true →
        cert.supportU (UInt32.ofNat a) < m ∧
        (arenaVal (cert.supportU (UInt32.ofNat a)) &&& 0x2_FFFFFFFF#64) = (BitVec.ofNat 64 a ||| (1#64 <<< 33)) := by
      intro a ha hua
      obtain ⟨wA, hAw, hMask⟩ := hQUV (UInt32.ofNat a) hua
      let idx := cert.supportU (UInt32.ofNat a)
      have hIdxLtA : idx < cert.ruleArena.length :=
        Decidable.byContradiction fun hge => by rw [List.getElem?_eq_none (by omega)] at hAw; cases hAw
      have hIdxLtM : idx < m := by
        by_cases hlt : idx < m
        · exact hlt
        · have hZ := hPadV idx (by omega) hIdxLtA
          rw [hZ, Option.some.injEq] at hAw; subst hAw
          have hb33 := congrArg (fun x => x.getLsbD 33) hMask; simp at hb33
      obtain ⟨hArenaI, _, hValU, _⟩ := hRulesV idx hIdxLtM
      rw [hArenaI, Option.some.injEq] at hAw; subst hAw
      have hb33 := congrArg (fun x => x.getLsbD 33) hMask
      have hFlagU : cert.validSupportUFlag idx = true := by
        cases hU : cert.validSupportUFlag idx
        · have hc33 : (BitVec.ofNat 64 (P.rules[idx]'hIdxLtM).concl.toNat).getLsbD 33 = false := by
            rw [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
            have hdiv : (P.rules[idx]'hIdxLtM).concl.toNat / 2 ^ 33 = 0 :=
              Nat.div_eq_of_lt (Nat.lt_trans (P.rules[idx]'hIdxLtM).concl.toBitVec.isLt (by decide))
            simp [hdiv]
          cases hF : cert.validSupportTFlag idx <;>
            simp only [packWfsRuleSummary, hF, hU, Bool.false_eq_true, ↓reduceIte, BitVec.or_zero,
              BitVec.getLsbD_and, BitVec.getLsbD_or, hc33,
              show (0x2_FFFFFFFF#64 : Word64).getLsbD 33 = true by decide,
              show (1#64 <<< 32 : Word64).getLsbD 33 = false by decide,
              show (1#64 <<< 33 : Word64).getLsbD 33 = true by decide,
              Bool.or_false, Bool.or_true, Bool.false_and] at hb33
        · rfl
      have hHeadNat : (P.rules[idx]'hIdxLtM).concl.toNat = a := by
        have hAnd := congrArg (fun x => x &&& 0xFFFFFFFF#64) hMask
        have hLowL : (packWfsRuleSummary (P.rules[idx]'hIdxLtM).concl (cert.validSupportTFlag idx)
            (cert.validSupportUFlag idx) &&& 0x2_FFFFFFFF#64) &&& 0xFFFFFFFF#64 =
            BitVec.ofNat 64 (P.rules[idx]'hIdxLtM).concl.toNat := by
          rw [BitVec.and_assoc, show (0x2_FFFFFFFF#64 &&& 0xFFFFFFFF#64) = 0xFFFFFFFF#64 by decide]
          apply BitVec.eq_of_getLsbD_eq; intro j hj
          simp only [packWfsRuleSummary, BitVec.getLsbD_and, BitVec.getLsbD_or]
          by_cases h32 : j < 32
          · have hM : (0xFFFFFFFF#64 : Word64).getLsbD j = true := by
              rw [BitVec.getLsbD_ofNat]; simp only [hj, decide_true, Bool.true_and]
              have : (0xFFFFFFFF : Nat) = 2 ^ 32 - 1 := by decide
              rw [this, Nat.testBit_two_pow_sub_one]; simp [h32]
            cases cert.validSupportTFlag idx <;> cases cert.validSupportUFlag idx <;>
              simp only [hM, Bool.and_true, Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_zero,
                BitVec.getLsbD_shiftLeft, hj, decide_true, Bool.true_and,
                h32, show j < 33 by omega, Bool.not_true, Bool.false_and, Bool.or_false]
          · have hM : (0xFFFFFFFF#64 : Word64).getLsbD j = false := by
              rw [BitVec.getLsbD_ofNat]; simp only [hj, decide_true, Bool.true_and]
              have : (0xFFFFFFFF : Nat) = 2 ^ 32 - 1 := by decide
              rw [this, Nat.testBit_two_pow_sub_one]; simp [h32]
            have hC : (BitVec.ofNat 64 (P.rules[idx]'hIdxLtM).concl.toNat).getLsbD j = false := by
              rw [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
              have hdiv : (P.rules[idx]'hIdxLtM).concl.toNat / 2 ^ j = 0 :=
                Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (P.rules[idx]'hIdxLtM).concl.toBitVec.isLt
                  (Nat.pow_le_pow_right (by decide) (by omega)))
              simp [hj, hdiv]
            simp only [hM, hC, Bool.and_false]
        have hLowR : (BitVec.ofNat 64 (UInt32.ofNat a).toNat ||| (1#64 <<< 33)) &&& 0xFFFFFFFF#64 =
            BitVec.ofNat 64 a := by
          rw [hUint32Rt a ha]
          apply BitVec.eq_of_getLsbD_eq; intro j hj
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
          by_cases h32 : j < 32
          · have hM : (0xFFFFFFFF#64 : Word64).getLsbD j = true := by
              rw [BitVec.getLsbD_ofNat]; simp only [hj, decide_true, Bool.true_and]
              have : (0xFFFFFFFF : Nat) = 2 ^ 32 - 1 := by decide
              rw [this, Nat.testBit_two_pow_sub_one]; simp [h32]
            simp only [hM, Bool.and_true, BitVec.getLsbD_shiftLeft, hj, decide_true,
              Bool.true_and, show j < 33 by omega, Bool.not_true, Bool.false_and, Bool.or_false]
          · have hM : (0xFFFFFFFF#64 : Word64).getLsbD j = false := by
              rw [BitVec.getLsbD_ofNat]; simp only [hj, decide_true, Bool.true_and]
              have : (0xFFFFFFFF : Nat) = 2 ^ 32 - 1 := by decide
              rw [this, Nat.testBit_two_pow_sub_one]; simp [h32]
            have hA : (BitVec.ofNat 64 a).getLsbD j = false := by
              rw [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
              have hdiv : a / 2 ^ j = 0 :=
                Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (show a < 2 ^ 32 by omega)
                  (Nat.pow_le_pow_right (by decide) (by omega)))
              simp [hj, hdiv]
            simp only [hM, hA, Bool.and_false]
        rw [hLowL, hLowR] at hAnd
        have ht := congrArg BitVec.toNat hAnd
        simp only [BitVec.toNat_ofNat] at ht
        have h1 : (P.rules[idx]'hIdxLtM).concl.toNat < 2 ^ 64 := Nat.lt_trans (P.rules[idx]'hIdxLtM).concl.toBitVec.isLt (by decide)
        have h2 : a < 2 ^ 64 := by omega
        rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at ht; exact ht
      obtain ⟨hNegU, hPosU⟩ := hValU hFlagU
      have hVBU : validUB idx = true := by
        simp only [validUB, List.getElem?_eq_getElem hIdxLtM, Bool.and_eq_true, List.all_eq_true,
          Bool.not_eq_true', decide_eq_true_eq]
        refine ⟨fun b hb => ?_, hNegU⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
        obtain ⟨hub, hLtu⟩ := hPosU j hj
        have hLtuS := ltu64Gadget_sound hLtu
        refine ⟨hub, ?_⟩
        by_cases hlt : (cert.rankU ((P.rules[idx]'hIdxLtM).pos[j]'hj)).toNat <
            (cert.rankU (P.rules[idx]'hIdxLtM).concl).toNat
        · exact hlt
        · simp [hlt] at hLtuS
      refine ⟨hIdxLtM, ?_⟩
      change (arenaVal idx &&& 0x2_FFFFFFFF#64) = _
      simp only [arenaVal, List.getElem?_eq_getElem hIdxLtM, hVBU]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [packWfsRuleSummary, ↓reduceIte, BitVec.getLsbD_and, BitVec.getLsbD_or, hHeadNat]
      by_cases h32 : j < 32
      · have hM : (0x2_FFFFFFFF#64 : Word64).getLsbD j = true := by
          rw [BitVec.getLsbD_ofNat]; simp only [hj, decide_true, Bool.true_and]
          have hEq : (0x2_FFFFFFFF : Nat) = (2 ^ 32 - 1) + 2 ^ j * (2 * 2 ^ (32 - j)) := by
            have h1 : 2 ^ j * (2 * 2 ^ (32 - j)) = 2 ^ 33 := by
              rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ j) 2, Nat.mul_assoc, ← Nat.pow_add,
                show j + (32 - j) = 32 by omega, ← Nat.pow_succ']
            rw [h1]
          rw [Nat.testBit_eq_decide_div_mod_eq, hEq, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j),
            Nat.add_mul_mod_self_left, ← Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_two_pow_sub_one]
          simp [h32]
        cases validTB idx <;> simp only [hM, Bool.and_true, Bool.false_eq_true, ↓reduceIte,
          BitVec.getLsbD_zero, BitVec.getLsbD_shiftLeft, hj, decide_true,
          Bool.true_and, h32, show j < 33 by omega, Bool.not_true, Bool.false_and, Bool.or_false]
      · by_cases hj32 : j = 32
        · subst hj32
          have hM : (0x2_FFFFFFFF#64 : Word64).getLsbD 32 = false := by decide
          have hA : (BitVec.ofNat 64 a).getLsbD 32 = false := by
            rw [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
            have hdiv : a / 2 ^ 32 = 0 := Nat.div_eq_of_lt (by omega)
            simp [hdiv]
          simp only [hM, hA, show (1#64 <<< 33 : Word64).getLsbD 32 = false by decide,
            Bool.and_false, Bool.false_or]
        · by_cases hj33 : j = 33
          · subst hj33; cases validTB idx <;> simp only [Bool.false_eq_true, ↓reduceIte,
              show (1#64 <<< 33 : Word64).getLsbD 33 = true by decide,
              show (0x2_FFFFFFFF#64 : Word64).getLsbD 33 = true by decide,
              Bool.or_true, Bool.true_and]
          · have hM : (0x2_FFFFFFFF#64 : Word64).getLsbD j = false := by
              rw [BitVec.getLsbD_ofNat]; simp only [hj, decide_true, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq]
              have hdiv : (0x2_FFFFFFFF : Nat) / 2 ^ j = 0 :=
                Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (show 0x2_FFFFFFFF < 2 ^ 34 by decide)
                  (Nat.pow_le_pow_right (by decide) (by omega)))
              simp [hdiv]
            have hA : (BitVec.ofNat 64 a).getLsbD j = false := by
              rw [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
              have hdiv : a / 2 ^ j = 0 :=
                Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (show a < 2 ^ 32 by omega)
                  (Nat.pow_le_pow_right (by decide) (by omega)))
              simp [hj, hdiv]
            have hS33 : (1#64 <<< 33 : Word64).getLsbD j = false := by
              rw [BitVec.getLsbD_shiftLeft]; simp only [hj, decide_true, Bool.true_and,
                show ¬ (j < 33) by omega, decide_false, Bool.not_false, BitVec.getLsbD_ofNat,
                show j - 33 < 64 by omega, Nat.testBit_eq_decide_div_mod_eq]
              have hdiv : 1 / 2 ^ (j - 33) = 0 :=
                Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (show 1 < 2 ^ 1 by decide)
                  (Nat.pow_le_pow_right (by decide) (by omega)))
              simp [hdiv]
            simp only [hM, hA, hS33, Bool.and_false, Bool.false_or]
    have hSuppTLt : ∀ a < n, suppTNat a < arenaSize ∧ suppTNat a < 2 ^ 64 := fun a ha => by
      dsimp only [suppTNat]; split
      · rename_i hta; have hlt := (hSuppTInfo a ha hta).1
        exact ⟨Nat.lt_of_lt_of_le hlt (evenLog2AtLeast2_le_pow m), Nat.lt_trans hlt hRulesLt⟩
      · exact ⟨Nat.two_pow_pos _, by decide⟩
    have hSuppULt : ∀ a < n, suppUNat a < arenaSize ∧ suppUNat a < 2 ^ 64 := fun a ha => by
      dsimp only [suppUNat]; split
      · rename_i hua; have hlt := (hSuppUInfo a ha hua).1
        exact ⟨Nat.lt_of_lt_of_le hlt (evenLog2AtLeast2_le_pow m), Nat.lt_trans hlt hRulesLt⟩
      · exact ⟨Nat.two_pow_pos _, by decide⟩
    let w0 : Nat → Word64 := fun k =>
      if k < 2 * n then
        if k % 2 = 0 then (if t (UInt32.ofNat (k / 2)) then 1#64 else 0#64)
        else (if u (UInt32.ofNat (k / 2)) then 1#64 else 0#64)
      else if k < 3 * n then cert.stage (UInt32.ofNat (k - 2 * n))
      else if k < 4 * n then cert.rankT (UInt32.ofNat (k - 3 * n))
      else if k < 5 * n then cert.rankU (UInt32.ofNat (k - 4 * n))
      else if k < 6 * n then BitVec.ofNat 64 (suppTNat (k - 5 * n))
      else if k < 7 * n then arenaVal (suppTNat (k - 6 * n))
      else if k < 8 * n then BitVec.ofNat 64 (suppUNat (k - 7 * n))
      else if k < 9 * n then arenaVal (suppUNat (k - 8 * n))
      else if k < 9 * n + arenaSize then arenaVal (k - 9 * n)
      else 0#64
    have hw0T : ∀ a < n, w0 (2 * a) = if t (UInt32.ofNat a) then 1#64 else 0#64 := fun a ha => by
      simp [w0, show 2 * a < 2 * n by omega, show (2 * a) / 2 = a by omega]
    have hw0U : ∀ a < n, w0 (2 * a + 1) = if u (UInt32.ofNat a) then 1#64 else 0#64 := fun a ha => by
      simp [w0, show 2 * a + 1 < 2 * n by omega, show (2 * a + 1) / 2 = a by omega]
    have hw0S : ∀ a < n, w0 (2 * n + a) = cert.stage (UInt32.ofNat a) := fun a ha => by
      simp [w0, show ¬ (2 * n + a < 2 * n) by omega, show 2 * n + a < 3 * n by omega]
    have hw0RT : ∀ a < n, w0 (3 * n + a) = cert.rankT (UInt32.ofNat a) := fun a ha => by
      simp [w0, show ¬ (3 * n + a < 2 * n) by omega, show ¬ (3 * n + a < 3 * n) by omega, show 3 * n + a < 4 * n by omega]
    have hw0RU : ∀ a < n, w0 (4 * n + a) = cert.rankU (UInt32.ofNat a) := fun a ha => by
      simp [w0, show ¬ (4 * n + a < 2 * n) by omega, show ¬ (4 * n + a < 3 * n) by omega,
        show ¬ (4 * n + a < 4 * n) by omega, show 4 * n + a < 5 * n by omega]
    have hw0STA : ∀ a < n, (w0 (5 * n + a)).toNat = suppTNat a := fun a ha => by
      simp only [w0, show ¬ (5 * n + a < 2 * n) by omega, show ¬ (5 * n + a < 3 * n) by omega,
        show ¬ (5 * n + a < 4 * n) by omega, show ¬ (5 * n + a < 5 * n) by omega,
        show 5 * n + a < 6 * n by omega, ↓reduceIte, Nat.add_sub_cancel_left, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (hSuppTLt a ha).2
    have hw0STV : ∀ a < n, w0 (6 * n + a) = arenaVal (suppTNat a) := fun a ha => by
      simp [w0, show ¬ (6 * n + a < 2 * n) by omega, show ¬ (6 * n + a < 3 * n) by omega,
        show ¬ (6 * n + a < 4 * n) by omega, show ¬ (6 * n + a < 5 * n) by omega,
        show ¬ (6 * n + a < 6 * n) by omega, show 6 * n + a < 7 * n by omega]
    have hw0SUA : ∀ a < n, (w0 (7 * n + a)).toNat = suppUNat a := fun a ha => by
      simp only [w0, show ¬ (7 * n + a < 2 * n) by omega, show ¬ (7 * n + a < 3 * n) by omega,
        show ¬ (7 * n + a < 4 * n) by omega, show ¬ (7 * n + a < 5 * n) by omega,
        show ¬ (7 * n + a < 6 * n) by omega, show ¬ (7 * n + a < 7 * n) by omega,
        show 7 * n + a < 8 * n by omega, ↓reduceIte, Nat.add_sub_cancel_left, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (hSuppULt a ha).2
    have hw0SUV : ∀ a < n, w0 (8 * n + a) = arenaVal (suppUNat a) := fun a ha => by
      simp [w0, show ¬ (8 * n + a < 2 * n) by omega, show ¬ (8 * n + a < 3 * n) by omega,
        show ¬ (8 * n + a < 4 * n) by omega, show ¬ (8 * n + a < 5 * n) by omega,
        show ¬ (8 * n + a < 6 * n) by omega, show ¬ (8 * n + a < 7 * n) by omega,
        show ¬ (8 * n + a < 8 * n) by omega, show 8 * n + a < 9 * n by omega]
    have hw0Ar : ∀ i < arenaSize, w0 (9 * n + i) = arenaVal i := fun i hi => by
      simp [w0, show ¬ (9 * n + i < 2 * n) by omega, show ¬ (9 * n + i < 3 * n) by omega,
        show ¬ (9 * n + i < 4 * n) by omega, show ¬ (9 * n + i < 5 * n) by omega,
        show ¬ (9 * n + i < 6 * n) by omega, show ¬ (9 * n + i < 7 * n) by omega,
        show ¬ (9 * n + i < 8 * n) by omega, show ¬ (9 * n + i < 9 * n) by omega,
        show 9 * n + i < 9 * n + arenaSize by omega]
    have hs0 : st0.Sat [tbl] w0 := ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
    have hAtomCond : ∀ a < n,
        (w0 (2 * a) = 0#64 ∨ w0 (2 * a) = 1#64) ∧
        (w0 (2 * a + 1) = 0#64 ∨ w0 (2 * a + 1) = 1#64) ∧
        (w0 (2 * a) = 1#64 → w0 (2 * a + 1) = 1#64) ∧
        (w0 (5 * n + a)).toNat < 2 ^ arenaLogK ∧
        w0 (6 * n + a) = w0 (9 * n + (w0 (5 * n + a)).toNat) ∧
        (w0 (2 * a) = 1#64 → (w0 (6 * n + a) &&& 0x1_FFFFFFFF#64) = (BitVec.ofNat 64 a ||| (1#64 <<< 32))) ∧
        (w0 (7 * n + a)).toNat < 2 ^ arenaLogK ∧
        w0 (8 * n + a) = w0 (9 * n + (w0 (7 * n + a)).toNat) ∧
        (w0 (2 * a + 1) = 1#64 → (w0 (8 * n + a) &&& 0x2_FFFFFFFF#64) = (BitVec.ofNat 64 a ||| (1#64 <<< 33))) := by
      intro a ha
      refine ⟨by rw [hw0T a ha]; split <;> simp, by rw [hw0U a ha]; split <;> simp, ?_,
        by rw [hw0STA a ha]; exact (hSuppTLt a ha).1,
        by rw [hw0STA a ha, hw0STV a ha, hw0Ar (suppTNat a) (hSuppTLt a ha).1], ?_,
        by rw [hw0SUA a ha]; exact (hSuppULt a ha).1,
        by rw [hw0SUA a ha, hw0SUV a ha, hw0Ar (suppUNat a) (hSuppULt a ha).1], ?_⟩
      · intro ht1; rw [hw0T a ha] at ht1; rw [hw0U a ha]
        cases ht : t (UInt32.ofNat a); simp [ht] at ht1; simp [hSubTU _ ht]
      · intro ht1; rw [hw0T a ha] at ht1; rw [hw0STV a ha]
        cases ht : t (UInt32.ofNat a); simp [ht] at ht1
        simp only [suppTNat, ht, ↓reduceIte]; exact (hSuppTInfo a ha ht).2
      · intro hu1; rw [hw0U a ha] at hu1; rw [hw0SUV a ha]
        cases hu : u (UInt32.ofNat a); simp [hu] at hu1
        simp only [suppUNat, hu, ↓reduceIte]; exact (hSuppUInfo a ha hu).2
    obtain ⟨w1, hEq01, hs1⟩ := hAtomCmp w0 hs0 hAtomCond
    obtain ⟨w2, hEq12, hs2⟩ := hZeroCmp w1 hs1
    obtain ⟨w3, hEq23, hs3⟩ := hOneCmp w2 hs2
    have hEq03 : ∀ k < st0.nextWord, w3 k = w0 k := fun k hk => by
      have k1 := Nat.lt_of_lt_of_le hk hSt1.le_next
      have k2 := Nat.lt_of_lt_of_le k1 hSt2.le_next
      rw [hEq23 k k2, hEq12 k k1, hEq01 k hk]
    have hZ3 : w3 zeroW = 0#64 := hZeroSnd w3 (hSt3.sat hs3)
    have hO3 : w3 oneW = 1#64 := hOneSnd w3 hs3
    have hBool3 : ∀ a < n, (w3 (2 * a) = 0#64 ∨ w3 (2 * a) = 1#64) ∧
        (w3 (2 * a + 1) = 0#64 ∨ w3 (2 * a + 1) = 1#64) := fun a ha => by
      rw [hEq03 (2 * a) (by dsimp only [st0]; omega), hEq03 (2 * a + 1) (by dsimp only [st0]; omega),
        hw0T a ha, hw0U a ha]
      exact ⟨by split <;> simp, by split <;> simp⟩
    have hT3 : ∀ a : AtomId, a.toNat < n → w3 (2 * a.toNat) = if t a then 1#64 else 0#64 := fun a ha => by
      rw [hEq03 (2 * a.toNat) (by dsimp only [st0]; omega), hw0T a.toNat ha, UInt32.ofNat_toNat]
    have hU3 : ∀ a : AtomId, a.toNat < n → w3 (2 * a.toNat + 1) = if u a then 1#64 else 0#64 := fun a ha => by
      rw [hEq03 (2 * a.toNat + 1) (by dsimp only [st0]; omega), hw0U a.toNat ha, UInt32.ofNat_toNat]
    have hS3 : ∀ a : AtomId, a.toNat < n → w3 (2 * n + a.toNat) = cert.stage a := fun a ha => by
      rw [hEq03 (2 * n + a.toNat) (by dsimp only [st0]; omega), hw0S a.toNat ha, UInt32.ofNat_toNat]
    have hRT3 : ∀ a : AtomId, a.toNat < n → w3 (3 * n + a.toNat) = cert.rankT a := fun a ha => by
      rw [hEq03 (3 * n + a.toNat) (by dsimp only [st0]; omega), hw0RT a.toNat ha, UInt32.ofNat_toNat]
    have hRU3 : ∀ a : AtomId, a.toNat < n → w3 (4 * n + a.toNat) = cert.rankU a := fun a ha => by
      rw [hEq03 (4 * n + a.toNat) (by dsimp only [st0]; omega), hw0RU a.toNat ha, UInt32.ofNat_toNat]
    have hRuleCond : ∀ (k : Nat) (hk : k < P.rules.length),
        let r := P.rules[k]'hk
        (wfsRuleFiresLowerB r w3 = true → w3 (2 * r.concl.toNat) = 1#64) ∧
        (w3 (2 * r.concl.toNat + 1) = 0#64 → wfsRuleBlockedB n r w3 = true) ∧
        w3 (9 * n + (0 + k)) = packWfsRuleSummary r.concl (wfsRuleValidTB n r w3) (wfsRuleValidUB n r w3) := by
      intro k hk
      have hRk := wf_rule_bounds hWf (List.getElem_mem hk)
      refine ⟨?_, ?_, ?_⟩
      · intro hFL
        simp only [wfsRuleFiresLowerB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hFL
        have hFires : fires u t (P.rules[k]'hk) = true := by
          rw [fires_iff]
          refine ⟨fun b hb => ?_, fun d hd => ?_⟩
          · have h1 := hFL.1 b hb; rw [hT3 b (hRk.2.1 b hb)] at h1; cases h : t b; simp [h] at h1; rfl
          · have h0 := hFL.2 d hd; rw [hU3 d (hRk.2.2 d hd)] at h0; cases h : u d; rfl; simp [h] at h0
        have hClK := hLowerCl (P.rules[k]'hk) (List.getElem_mem hk)
        dsimp only [t, u] at hFires
        simp only [hFires, ↓reduceIte, WordAndRowSat, BitVec.xor_zero] at hClK
        rw [hT3 _ hRk.1]
        cases hTc : t (P.rules[k]'hk).concl
        · dsimp only [t] at hTc; simp [hTc] at hClK
        · rfl
      · intro hU0
        have huc : u (P.rules[k]'hk).concl = false := by
          rw [hU3 _ hRk.1] at hU0; cases h : u (P.rules[k]'hk).concl; rfl; simp [h] at hU0
        have hBlk := (hRulesV k hk).2.2.2 huc
        simp only [wfsRuleBlockedB, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        split at hBlk
        · obtain ⟨hj, htd, hLeq⟩ := hBlk
          have hLeqS := leq64Gadget_sound hLeq
          have hLe : (cert.stage ((P.rules[k]'hk).neg[cert.blockerLitIdx k]'hj)).toNat ≤
              (cert.stage (P.rules[k]'hk).concl).toNat := by
            by_cases hle : (cert.stage ((P.rules[k]'hk).neg[cert.blockerLitIdx k]'hj)).toNat ≤
                (cert.stage (P.rules[k]'hk).concl).toNat
            · exact hle
            · simp [hle] at hLeqS
          refine Or.inr ⟨(P.rules[k]'hk).neg[cert.blockerLitIdx k]'hj, List.getElem_mem hj, ?_, ?_⟩
          · change t _ = true at htd
            rw [hT3 _ (hRk.2.2 _ (List.getElem_mem hj)), htd]; rfl
          · rw [hS3 _ (hRk.2.2 _ (List.getElem_mem hj)), hS3 _ hRk.1]; exact hLe
        · obtain ⟨hj, hub, hLeq⟩ := hBlk
          have hLeqS := leq64Gadget_sound hLeq
          have hLe : (cert.stage ((P.rules[k]'hk).pos[cert.blockerLitIdx k]'hj)).toNat ≤
              (cert.stage (P.rules[k]'hk).concl).toNat := by
            by_cases hle : (cert.stage ((P.rules[k]'hk).pos[cert.blockerLitIdx k]'hj)).toNat ≤
                (cert.stage (P.rules[k]'hk).concl).toNat
            · exact hle
            · simp [hle] at hLeqS
          refine Or.inl ⟨(P.rules[k]'hk).pos[cert.blockerLitIdx k]'hj, List.getElem_mem hj, ?_, ?_⟩
          · change u _ = false at hub
            rw [hU3 _ (hRk.2.1 _ (List.getElem_mem hj)), hub]; rfl
          · rw [hS3 _ (hRk.2.1 _ (List.getElem_mem hj)), hS3 _ hRk.1]; exact hLe
      · simp only [Nat.zero_add]
        have hkLtA : k < arenaSize := Nat.lt_of_lt_of_le hk (evenLog2AtLeast2_le_pow m)
        rw [hEq03 (9 * n + k) (by dsimp only [st0]; omega), hw0Ar k hkLtA]
        have hVTEq : wfsRuleValidTB n (P.rules[k]'hk) w3 = validTB k := by
          simp only [wfsRuleValidTB, validTB, List.getElem?_eq_getElem hk]
          congr 1
          · apply list_all_congr; intro b hb
            rw [hT3 b (hRk.2.1 b hb), hS3 b (hRk.2.1 b hb), hS3 _ hRk.1,
              hRT3 b (hRk.2.1 b hb), hRT3 _ hRk.1]
            cases t b <;> simp
          · apply list_all_congr; intro d hd
            rw [hU3 d (hRk.2.2 d hd), hS3 d (hRk.2.2 d hd), hS3 _ hRk.1]
            cases u d <;> simp
        have hVUEq : wfsRuleValidUB n (P.rules[k]'hk) w3 = validUB k := by
          simp only [wfsRuleValidUB, validUB, List.getElem?_eq_getElem hk]
          congr 1
          · apply list_all_congr; intro b hb
            rw [hU3 b (hRk.2.1 b hb), hRU3 b (hRk.2.1 b hb), hRU3 _ hRk.1]
            cases u b <;> simp
          · apply list_all_congr; intro d hd
            rw [hT3 d (hRk.2.2 d hd)]
            cases t d <;> decide
        simp only [arenaVal, List.getElem?_eq_getElem hk, hVTEq, hVUEq]
    obtain ⟨w4, hEq34, hs4⟩ := hRuleCmp w3 hZ3 hO3 hBool3 hs3 hRuleCond
    have hEq04 : ∀ k < st0.nextWord, w4 k = w0 k := fun k hk =>
      (hEq34 k (Nat.lt_of_lt_of_le hk hLe03)).trans (hEq03 k hk)
    have hs5 : st5.Sat [tbl] w4 := (hPadIff w4).mpr ⟨hs4, fun j hj => by
      have hIdx : 9 * n + m + j = 9 * n + (m + j) := by omega
      rw [hIdx, hEq04 (9 * n + (m + j)) (by dsimp only [st0]; omega), hw0Ar (m + j) (by omega)]
      simp [arenaVal, List.getElem?_eq_none (by omega : m ≤ m + j)]⟩
    refine ⟨w4, by simp [pubIoOfStatuses_length], fun k hk hkw => ?_,
      fun r hr => hs5.1 r (List.mem_reverse.mp hr), fun _ h => (by cases h),
      fun rd hrd => hs5.2 rd (List.mem_reverse.mp hrd)⟩
    have hkn : k < 2 * n := by simpa using hkw
    simp only [List.getElem_range]
    have hEvenOrOdd : k = 2 * (k / 2) ∨ k = 2 * (k / 2) + 1 := by omega
    have hDivLt : k / 2 < n := by omega
    rcases hEvenOrOdd with hEv | hOd
    · have hPub := (pubIoOfStatuses_getElem n st hDivLt).1
      rw [hEq04 k (by dsimp only [st0]; omega), show w0 k = w0 (2 * (k / 2)) from congrArg w0 hEv,
        hw0T (k / 2) hDivLt, ← hStMatchT (k / 2) hDivLt]
      simpa [← hEv] using hPub.symm
    · have hPub := (pubIoOfStatuses_getElem n st hDivLt).2
      rw [hEq04 k (by dsimp only [st0]; omega), show w0 k = w0 (2 * (k / 2) + 1) from congrArg w0 hOd,
        hw0U (k / 2) hDivLt, ← hStMatchU (k / 2) hDivLt]
      simpa [← hOd] using hPub.symm

/-! ## Pinned `SLBC` v1 Artifacts -/

/-- Canonical normal logic programs with pinned Lean-emitted `SLBC` v1 circuits. -/
def pinnedPrograms : List (String × NormalProgram) :=
  [("bushel_grant_active",
      NormalProgram.withFacts 4 [0] [⟨1, [0], []⟩, ⟨3, [1], [2]⟩]),
   ("bushel_grant_revoked",
      NormalProgram.withFacts 4 [0, 2] [⟨1, [0], []⟩, ⟨3, [1], [2]⟩]),
   ("positive_cycle",
      ⟨1, [⟨0, [0], []⟩]⟩),
   ("odd_loop",
      ⟨1, [⟨0, [], [0]⟩]⟩),
   ("even_neg_cycle",
      ⟨2, [⟨0, [], [1]⟩, ⟨1, [], [0]⟩]⟩),
   ("chain3",
      NormalProgram.withFacts 3 [0] [⟨1, [0], []⟩, ⟨2, [1], []⟩])]

/-- `SLBC` v1 bytes of the pinned `RankedReasons` GL and WFS circuits, by file name. -/
def slbcArtifacts : List (String × ByteArray) :=
  pinnedPrograms.flatMap fun (name, prog) =>
    [(s!"ranked_reasons_gl_{name}.slbc", encodeGlSlabCircuitSlbc prog),
     (s!"ranked_reasons_wfs_{name}.slbc", encodeWfsSlabCircuitSlbc prog)]

end Dsig.Certs.RankedReasonsSlabEmit
