-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.FieldRun
import Dsig.LastProof.Ext
import Dsig.Tactics.StdAxioms

/-!
# The field's functions compute in `Dsig.LastProof.Ext`

An element of `E = F_p[X]/(X^6 - 31)` lies in memory as six words of 32 bits, each below `p` (`Canon`), and is read by
`eltAt`. `productF_spec`, `addF_spec`, `subF_spec`: from canonical elements, `productF false`, `productF true`, `addF` and
`subF` leave at `r1` the canonical element `a b`, `d + a b`, `a + b`, `a - b`, and change nothing else of the memory.
-/

namespace SolanaLift.LastProof
open Trjitt.Sbpf SolanaLift.Asm Dsig.LastProof.Ext Dsig.Piop

set_option autoImplicit false

/-- Word `i` of the element at `a`. -/
def wd (b : UInt64 → UInt8) (a : UInt64) (i : Nat) : Nat := (get32 b (a + cOf i)).toNat

/-- The element at `a`. -/
def eltAt (b : UInt64 → UInt8) (a : UInt64) : Ext := ofWords (wd b a)

/-- Every word of the element at `a` is below `p`. -/
def Canon (b : UInt64 → UInt8) (a : UInt64) : Prop := ∀ i, i < 6 → wd b a i < p

theorem mulNat_congr {a a' b b' : Nat → Nat} (ha : ∀ i, i < 6 → a i = a' i) (hb : ∀ i, i < 6 → b i = b' i) (k : Nat)
    (hk : k < 6) : mulNat a b k = mulNat a' b' k := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [mulNat_0, mulNat_1, mulNat_2, mulNat_3, mulNat_4, mulNat_5, ha 0 (by decide), ha 1 (by decide),
    ha 2 (by decide), ha 3 (by decide), ha 4 (by decide), ha 5 (by decide), hb 0 (by decide), hb 1 (by decide),
    hb 2 (by decide), hb 3 (by decide), hb 4 (by decide), hb 5 (by decide)]

/-- The six expressions are the coefficients of the product. -/
theorem prodE_poly (k : Nat) (hk : k < 6) (y : Nat → Nat) :
    (prodE k).flat.n y = mulNat (fun i => y i) (fun j => y (6 + j)) k := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [prodE, WE.flat, WE.n, WE.m, mulNat_0, mulNat_1, mulNat_2, mulNat_3, mulNat_4, mulNat_5] <;>
  simp only [Nat.mul_comm (y _) (y _)] <;>
  omega

theorem prodEP_flat (plus : Bool) (k : Nat) (hk : k < 6) (y : Nat → Nat) :
    (prodEP plus k).flat.n y = (prodE k).flat.n y + (if plus then y (12 + k) else 0) := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;>
  cases plus <;> rfl

theorem atoms_lo (b : UInt64 → UInt8) (R1 R2 R3 : UInt64) (i : Nat) (hi : i < 6) :
    prodAtoms b R1 R2 R3 i = get32 b (R2 + cOf i) := by
  simp only [prodAtoms, hi, ↓reduceIte]

theorem atoms_mid (b : UInt64 → UInt8) (R1 R2 R3 : UInt64) (j : Nat) (hj : j < 6) :
    prodAtoms b R1 R2 R3 (6 + j) = get32 b (R3 + cOf j) := by
  simp only [prodAtoms, show ¬ 6 + j < 6 by omega, show 6 + j < 12 by omega, ↓reduceIte, Nat.add_sub_cancel_left]

theorem atoms_hi (b : UInt64 → UInt8) (R1 R2 R3 : UInt64) (j : Nat) (hj : j < 6) :
    prodAtoms b R1 R2 R3 (12 + j) = get32 b (R1 + cOf j) := by
  simp only [prodAtoms, show ¬ 12 + j < 6 by omega, show ¬ 12 + j < 12 by omega, show 12 + j < 18 by omega, ↓reduceIte,
    Nat.add_sub_cancel_left]

theorem p_eq : p = 2013265921 := rfl

/-- **The product**: `productF false` leaves `a b` at `r1`, `productF true` leaves `d + a b`, for the elements `a` at `r2`, `b`
at `r3` and `d` at `r1`, all canonical; the result is canonical, and no byte outside its 24 is changed. `r1` may be `r2`,
and is apart from `r3`. -/
theorem productF_spec {fs : List Code} {d : Nat} {plus : Bool} {s t : St} {n : Nat} (h : Exec fs d (productF plus) s n t)
    (hsep : ∀ z, z - s.reg 3 < 24 → ¬ (z - s.reg 1 < 24))
    (ha : Canon s.mem.byte (s.reg 2)) (hb : Canon s.mem.byte (s.reg 3)) (hd : plus = true → Canon s.mem.byte (s.reg 1)) :
    n = (if plus then 145 else 133) ∧ Canon t.mem.byte (s.reg 1) ∧
    eltAt t.mem.byte (s.reg 1) =
      (if plus then CommRingOps.add (eltAt s.mem.byte (s.reg 1)) else id)
        (CommRingOps.mul (eltAt s.mem.byte (s.reg 2)) (eltAt s.mem.byte (s.reg 3))) ∧
    (∀ z, ¬ (z - s.reg 1 < 24) → t.mem.byte z = s.mem.byte z) ∧
    t.mem.rd = s.mem.rd ∧ t.mem.wr = s.mem.wr ∧ t.reg 1 = s.reg 1 ∧ t.reg 3 = s.reg 3 ∧ t.reg 10 = s.reg 10 := by
  obtain ⟨hn, hw, hout, hrd, hwr, h1, h3, hf⟩ := productF_run h hsep
  let x := prodAtoms s.mem.byte (s.reg 1) (s.reg 2) (s.reg 3)
  have hx : ∀ i, i < (if plus then 18 else 12) → (x i).toNat < 2013265921 := by
    intro i hi
    by_cases h6 : i < 6
    · have := ha i h6; rw [← p_eq]; show (prodAtoms _ _ _ _ i).toNat < p; rw [atoms_lo _ _ _ _ i h6]; exact this
    by_cases h12 : i < 12
    · obtain ⟨j, rfl, hj⟩ : ∃ j, i = 6 + j ∧ j < 6 := ⟨i - 6, by omega, by omega⟩
      have := hb j hj; rw [← p_eq]; show (prodAtoms _ _ _ _ (6 + j)).toNat < p; rw [atoms_mid _ _ _ _ j hj]; exact this
    · cases plus with
      | false => simp at hi; omega
      | true =>
        simp only [ite_true] at hi
        obtain ⟨j, rfl, hj⟩ : ∃ j, i = 12 + j ∧ j < 6 := ⟨i - 12, by omega, by omega⟩
        have := hd rfl j hj; rw [← p_eq]; show (prodAtoms _ _ _ _ (12 + j)).toNat < p; rw [atoms_hi _ _ _ _ j hj]; exact this
  -- word `k` of the result, in whole numbers
  have word : ∀ k, k < 6 → wd t.mem.byte (s.reg 1) k =
      (mulNat (wd s.mem.byte (s.reg 2)) (wd s.mem.byte (s.reg 3)) k + (if plus then wd s.mem.byte (s.reg 1) k else 0)) % p := by
    intro k hk
    show (get32 t.mem.byte (s.reg 1 + cOf k)).toNat = _
    rw [hw k hk, prodEP_val plus k hk x hx, prodEP_flat plus k hk, prodE_poly k hk]
    rw [mulNat_congr (a' := wd s.mem.byte (s.reg 2)) (b' := wd s.mem.byte (s.reg 3))
      (fun i hi => by show (prodAtoms s.mem.byte (s.reg 1) (s.reg 2) (s.reg 3) i).toNat = _; rw [atoms_lo _ _ _ _ i hi]; rfl)
      (fun j hj => by show (prodAtoms s.mem.byte (s.reg 1) (s.reg 2) (s.reg 3) (6 + j)).toNat = _; rw [atoms_mid _ _ _ _ j hj]; rfl) k hk]
    cases plus with
    | false => rfl
    | true => show _ = (_ + (get32 s.mem.byte (s.reg 1 + cOf k)).toNat) % p; rw [← atoms_hi _ _ _ (s.reg 3) k hk]; rfl
  refine ⟨hn, fun k hk => by rw [word k hk]; exact Nat.mod_lt _ (by decide), ?_, hout, hrd, hwr, h1, h3, hf⟩
  unfold eltAt
  cases plus with
  | false =>
    simp only [Bool.false_eq_true, ite_false, id, ofWords_mul]
    exact ofWords_congr fun i hi => by rw [word i hi]; simp only [Bool.false_eq_true, ite_false, Nat.add_zero, Nat.mod_mod]
  | true =>
    simp only [ite_true, ofWords_mul, ofWords_add]
    exact ofWords_congr fun i hi => by rw [word i hi, Nat.mod_mod, Nat.add_comm]; simp only [ite_true]

/-! ## Sums and differences -/

/-- Word `k` of `addF` (`minus = false`) or `subF` (`minus = true`), at offset `o`. -/
def addB : Bool → Int16 → List Insn
  | false, o => [ld32 r0 r2 o, ld32 r4 r3 o, add r0 r4, modp r0, st32 r1 o r0]
  | true, o => [ld32 r0 r2 o, ld32 r4 r3 o, addi r0 P, sub r0 r4, modp r0, st32 r1 o r0]

def offW : Nat → Int16
  | 0 => 0
  | 1 => 4
  | 2 => 8
  | 3 => 12
  | 4 => 16
  | _ => 20

def wBlock (minus : Bool) (k : Nat) : List Insn := addB minus (offW k)

theorem addF_eq : addF = .ops (wBlock false 0 ++ wBlock false 1 ++ wBlock false 2 ++ wBlock false 3 ++ wBlock false 4 ++
    wBlock false 5) := rfl

theorem subF_eq : subF = .ops (wBlock true 0 ++ wBlock true 1 ++ wBlock true 2 ++ wBlock true 3 ++ wBlock true 4 ++
    wBlock true 5) := rfl

/-- What word `k` is made of. -/
def wF : Bool → UInt64 → UInt64 → UInt64
  | false, a, b => (a + b) % 2013265921
  | true, a, b => (a + 2013265921 - b) % 2013265921

theorem wBlock_mem (minus : Bool) (k : Nat) (hk : k < 6) (s : St) :
    (run (wBlock minus k) s).mem.byte =
      put32 s.mem.byte (s.reg 1 + cOf k) (wF minus (get32 s.mem.byte (s.reg 2 + cOf k)) (get32 s.mem.byte (s.reg 3 + cOf k))) := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;>
  cases minus <;>
  asm [wBlock, addB, offW, wF, cOf, ld32, st32, sub_next, modp_next, P_word]

theorem wBlock_keeps (minus : Bool) (k : Nat) (hk : k < 6) (q : Reg) (hq : q ≠ 0 ∧ q ≠ 4) :
    (wBlock minus k).all (fun i => i.dst != some q) = true := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases minus <;>
    simp [wBlock, addB, offW, Insn.dst, ld32, st32, sub, modp, add, addi, r0, r1, r2, r3, r4, hq.1.symm, hq.2.symm]

/-- The 24 bytes at `R` are those at `R1`, or apart from them. -/
def Beside (R R1 : UInt64) : Prop := R = R1 ∨ ∀ z, z - R < 24 → ¬ (z - R1 < 24)

theorem Beside.far {R R1 : UInt64} (h : Beside R R1) (j k : Nat) (hj : j < 6) (hk : k < 6) (hjk : j ≠ k) (i : UInt64)
    (hi : i < 4) : ¬ (R + cOf j + i - (R1 + cOf k) < 4) := by
  rcases h with rfl | h
  · exact cOf_far R k j hk hj (Ne.symm hjk) i hi
  · exact apart_far h (cOf_le k) (cOf_le j) i hi

/-- Between the words of `addF` or `subF`: `k` of them are made. -/
structure WMid (minus : Bool) (s : St) (k : Nat) (t : St) : Prop where
  r1 : t.reg 1 = s.reg 1
  r2 : t.reg 2 = s.reg 2
  r3 : t.reg 3 = s.reg 3
  fp : t.reg 10 = s.reg 10
  rd : t.mem.rd = s.mem.rd
  wr : t.mem.wr = s.mem.wr
  old : ∀ q, q = 1 ∨ q = 2 ∨ q = 3 → ∀ j, k ≤ j → j < 6 → get32 t.mem.byte (s.reg q + cOf j) = get32 s.mem.byte (s.reg q + cOf j)
  done : ∀ j, j < k → get32 t.mem.byte (s.reg 1 + cOf j) =
    wF minus (get32 s.mem.byte (s.reg 2 + cOf j)) (get32 s.mem.byte (s.reg 3 + cOf j)) &&& 0xffffffff
  out : ∀ z, ¬ (z - s.reg 1 < 24) → t.mem.byte z = s.mem.byte z

theorem wmid_step (minus : Bool) (s : St) (k : Nat) (hk : k < 6) (t : St) (h2 : Beside (s.reg 2) (s.reg 1))
    (h3 : Beside (s.reg 3) (s.reg 1)) (M : WMid minus s k t) : WMid minus s (k + 1) (run (wBlock minus k) t) := by
  have hm := wBlock_mem minus k hk t
  rw [M.r1, M.r2, M.r3, M.old 2 (.inr (.inl rfl)) k (Nat.le_refl _) hk, M.old 3 (.inr (.inr rfl)) k (Nat.le_refl _) hk] at hm
  have keep (q : Reg) (hq : q ≠ 0 ∧ q ≠ 4) : (run (wBlock minus k) t).reg q = t.reg q :=
    run_reg q _ t (wBlock_keeps minus k hk q hq)
  refine ⟨(keep 1 ⟨by decide, by decide⟩).trans M.r1, (keep 2 ⟨by decide, by decide⟩).trans M.r2,
    (keep 3 ⟨by decide, by decide⟩).trans M.r3, (keep 10 ⟨by decide, by decide⟩).trans M.fp,
    (run_rd _ t).trans M.rd, (run_wr _ t).trans M.wr, ?_, ?_, ?_⟩
  · intro q hq j hj hj6
    rw [hm]
    have far : ∀ i, i < 4 → ¬ (s.reg q + cOf j + i - (s.reg 1 + cOf k) < 4) := by
      rcases hq with rfl | rfl | rfl
      · exact cOf_far (s.reg 1) k j hk hj6 (by omega)
      · exact h2.far j k hj6 hk (by omega)
      · exact h3.far j k hj6 hk (by omega)
    rw [get32_put32_far far]
    exact M.old q hq j (by omega) hj6
  · intro j hj
    rw [hm]
    by_cases e : j = k
    · subst e; exact get32_put32 _ _ _
    · rw [get32_put32_far (cOf_far (s.reg 1) k j hk (by omega) (Ne.symm e))]
      exact M.done j (by omega)
  · intro z hz
    rw [hm, put32_apart _ (out_far (cOf_le k) hz)]
    exact M.out z hz

theorem wF_val (minus : Bool) (a b : UInt64) (ha : a.toNat < 2013265921) (hb : b.toNat < 2013265921) :
    (wF minus a b &&& 0xffffffff).toNat = (if minus then a.toNat + 2013265921 - b.toNat else a.toNat + b.toNat) % 2013265921 := by
  have lt : (wF minus a b).toNat < 2013265921 := by
    cases minus <;> simp only [wF] <;> rw [UInt64.toNat_mod] <;> exact Nat.mod_lt _ (by decide)
  rw [and_low _ (by omega)]
  cases minus with
  | false =>
    simp only [wF, Bool.false_eq_true, ite_false]
    rw [UInt64.toNat_mod, UInt64.toNat_add, show (2013265921 : UInt64).toNat = 2013265921 from rfl,
      Nat.mod_eq_of_lt (a := a.toNat + b.toNat) (by omega)]
  | true =>
    simp only [wF, ite_true]
    have hle : b ≤ a + 2013265921 := by
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, show (2013265921 : UInt64).toNat = 2013265921 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
    rw [UInt64.toNat_mod, UInt64.toNat_sub_of_le _ _ hle, UInt64.toNat_add,
      show (2013265921 : UInt64).toNat = 2013265921 from rfl, Nat.mod_eq_of_lt (a := a.toNat + 2013265921) (by omega)]

/-- **The sum and the difference**: `addF` leaves `a + b` and `subF` leaves `a - b` at `r1`, for the canonical elements `a`
at `r2` and `b` at `r3`; the result is canonical, and no byte outside its 24 is changed. `r1` may be `r2` or `r3`, or apart
from each. -/
theorem addSub_spec {fs : List Code} {d : Nat} {minus : Bool} {s t : St} {n : Nat}
    (h : Exec fs d (if minus then subF else addF) s n t)
    (h2 : Beside (s.reg 2) (s.reg 1)) (h3 : Beside (s.reg 3) (s.reg 1))
    (ha : Canon s.mem.byte (s.reg 2)) (hb : Canon s.mem.byte (s.reg 3)) :
    n = (if minus then 36 else 30) ∧ Canon t.mem.byte (s.reg 1) ∧
    eltAt t.mem.byte (s.reg 1) =
      (if minus then CommRingOps.sub else CommRingOps.add) (eltAt s.mem.byte (s.reg 2)) (eltAt s.mem.byte (s.reg 3)) ∧
    (∀ z, ¬ (z - s.reg 1 < 24) → t.mem.byte z = s.mem.byte z) ∧
    t.mem.rd = s.mem.rd ∧ t.mem.wr = s.mem.wr ∧ t.reg 1 = s.reg 1 ∧ t.reg 2 = s.reg 2 ∧ t.reg 3 = s.reg 3 ∧
    t.reg 10 = s.reg 10 := by
  have eq : (if minus then subF else addF) = .ops (wBlock minus 0 ++ wBlock minus 1 ++ wBlock minus 2 ++ wBlock minus 3 ++
      wBlock minus 4 ++ wBlock minus 5) := by cases minus <;> rfl
  rw [eq] at h
  obtain ⟨hn, ht⟩ := exec_ops h (fun k e => by have := congrArg List.length e; cases minus <;> simp [wBlock, addB] at this)
  have start : WMid minus s 0 s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ _ _ => rfl, fun j hj => absurd hj (Nat.not_lt_zero _),
    fun _ _ => rfl⟩
  have M := wmid_step minus s 5 (by decide) _ h2 h3 (wmid_step minus s 4 (by decide) _ h2 h3
    (wmid_step minus s 3 (by decide) _ h2 h3 (wmid_step minus s 2 (by decide) _ h2 h3
    (wmid_step minus s 1 (by decide) _ h2 h3 (wmid_step minus s 0 (by decide) _ h2 h3 start)))))
  simp only [run_append] at ht
  rw [← ht] at M
  have word : ∀ k, k < 6 → wd t.mem.byte (s.reg 1) k =
      (if minus then wd s.mem.byte (s.reg 2) k + p - wd s.mem.byte (s.reg 3) k
       else wd s.mem.byte (s.reg 2) k + wd s.mem.byte (s.reg 3) k) % p := by
    intro k hk
    show (get32 t.mem.byte (s.reg 1 + cOf k)).toNat = _
    rw [M.done k hk, wF_val minus _ _ (ha k hk) (hb k hk)]
    rfl
  refine ⟨by rw [hn]; cases minus <;> rfl, fun k hk => by rw [word k hk]; exact Nat.mod_lt _ (by decide), ?_, M.out, M.rd,
    M.wr, M.r1, M.r2, M.r3, M.fp⟩
  unfold eltAt
  cases minus with
  | false =>
    simp only [Bool.false_eq_true, ite_false, ofWords_add]
    exact ofWords_congr fun i hi => by rw [word i hi]; simp only [Bool.false_eq_true, ite_false, Nat.mod_mod]
  | true =>
    simp only [ite_true, ofWords_sub]
    exact ofWords_congr fun i hi => by
      rw [word i hi, Nat.mod_mod, Nat.mod_eq_of_lt (ha i hi), Nat.mod_eq_of_lt (hb i hi)]; simp only [ite_true]

end SolanaLift.LastProof

#assert_std_axioms SolanaLift.LastProof.productF_spec SolanaLift.LastProof.addSub_spec SolanaLift.LastProof.productF_run
