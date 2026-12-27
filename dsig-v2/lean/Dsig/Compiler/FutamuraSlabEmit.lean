import Dsig.Compiler.SlabCircuit
import Dsig.Compiler.FutamuraWordMembrane

/-! # Specialized policies as slab circuits

`compileResidualMembraneToSlab` turns a specialized policy (`FutamuraWordMembrane.ResidualCircuitVk`)
and its tables into a `SlabCircuit`; `encodeResidualMembraneSlbc` gives its `SLBC` v1 bytes, the
verifying key. The circuit computes, over 64-bit words, the outputs of the policy, the table lookups
on the arms taken (a lookup on the arm not taken reads slot 0), and the TurboSHAKE256 commitment to
the hidden words with 12 rounds, rate 136 bytes, domain byte `0x29` and 50 bytes of output.

* `compileResidualMembraneToSlab_wf`: the circuit is well formed.
* `futamuraSlabCircuit_sat_iff`: it has a witness for given public words exactly when some hidden
  words and salt open the commitment and give the outputs with every lookup in range.
* `futamuraSlabCircuit_sat_opens`: those hidden words and salt are the first words of the witness.
* `futamuraSlabCircuit_captured_sound`: against an owner's commitment, a witness shows the policy
  holding on the owner's words, or its own opening collides with the owner's.
* `residualSlab_serves_every_owner`: one circuit has a witness for every owner.
-/

namespace Dsig.Compiler.FutamuraSlabEmit

open Dsig.Compiler.SlabCircuit
open Dsig.Compiler.FutamuraWordMembrane
open Dsig.Compiler.WRegion

set_option autoImplicit false
set_option exponentiation.threshold 512
attribute [local instance high] instBEqOfDecidableEq

/-! ## 1. Linear combinations and rows -/

private theorem foldl_xor_acc (w : Nat → BitVec 64) :
    ∀ (ts : List (Nat × SlabShiftOp)) (acc : BitVec 64),
      ts.foldl (fun a t => a ^^^ t.2.eval (w t.1)) acc =
        acc ^^^ ts.foldl (fun a t => a ^^^ t.2.eval (w t.1)) 0#64
  | [], acc => by simp
  | t :: ts, acc => by
    simp only [List.foldl_cons, BitVec.zero_xor]
    rw [foldl_xor_acc w ts (acc ^^^ t.2.eval (w t.1)), foldl_xor_acc w ts (t.2.eval (w t.1)),
      BitVec.xor_assoc]

@[simp] theorem slabLin_eval_zero (w : Nat → BitVec 64) : SlabLin.zero.eval w = 0#64 := rfl

@[simp] theorem slabLin_eval_const (c : BitVec 64) (w : Nat → BitVec 64) :
    (SlabLin.const c).eval w = c := rfl

@[simp] theorem slabLin_eval_word (idx : Nat) (w : Nat → BitVec 64) :
    (SlabLin.word idx).eval w = w idx := by
  simp [SlabLin.word, SlabLin.eval, SlabShiftOp.eval]

@[simp] theorem slabLin_eval_shift (idx : Nat) (op : SlabShiftOp) (w : Nat → BitVec 64) :
    (SlabLin.shift idx op).eval w = op.eval (w idx) := by
  simp [SlabLin.shift, SlabLin.eval]

theorem slabLin_eval_xor (x y : SlabLin) (w : Nat → BitVec 64) :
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

theorem slabLin_eval_not (x : SlabLin) (w : Nat → BitVec 64) :
    x.not.eval w = ~~~(x.eval w) := by
  simp only [SlabLin.not, SlabLin.eval]
  rw [foldl_xor_acc w x.terms (x.constWord ^^^ BitVec.allOnes 64),
    foldl_xor_acc w x.terms x.constWord]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, BitVec.getLsbD_not, hi, decide_true]
  cases x.constWord.getLsbD i <;>
    cases (x.terms.foldl (fun a t => a ^^^ t.2.eval (w t.1)) 0#64).getLsbD i <;> rfl

private theorem bitvec_xor_eq_zero_iff (a b : BitVec 64) : a ^^^ b = 0#64 ↔ a = b := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    have hi := congrArg (fun v => v.getLsbD i) h
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hi
    cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp [ha, hb] at hi ⊢
  · intro h; subst h; exact BitVec.xor_self

theorem slabAndRow_sat_iff (row : SlabAndRow) (w : Nat → BitVec 64) :
    row.Sat w ↔ (row.a.eval w &&& row.b.eval w) = row.c.eval w :=
  bitvec_xor_eq_zero_iff _ _

theorem slabAndRow_sat_eqLin_iff (lhs rhs : SlabLin) (w : Nat → BitVec 64) :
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
  intro t ht
  simp only [SlabLin.xor, List.mem_append] at ht
  rcases ht with ht | ht
  · exact hx t ht
  · exact hy t ht
private theorem slabLin_bounded_not {n : Nat} {x : SlabLin} (hx : x.Bounded n) :
    x.not.Bounded n := hx
private theorem slabAndRow_bounded_eqLin {n : Nat} {lhs rhs : SlabLin}
    (hl : lhs.Bounded n) (hr : rhs.Bounded n) : (SlabAndRow.eqLin lhs rhs).Bounded n :=
  ⟨slabLin_bounded_zero n, slabLin_bounded_zero n, slabLin_bounded_xor hl hr⟩

private theorem slabLin_bounded_mono {m n : Nat} (hmn : m ≤ n) {lin : SlabLin} (hb : lin.Bounded m) :
    lin.Bounded n := fun t ht => Nat.lt_of_lt_of_le (hb t ht) hmn
private theorem slabAndRow_bounded_mono {m n : Nat} (hmn : m ≤ n) {row : SlabAndRow}
    (hb : row.Bounded m) : row.Bounded n :=
  ⟨slabLin_bounded_mono hmn hb.1, slabLin_bounded_mono hmn hb.2.1, slabLin_bounded_mono hmn hb.2.2⟩
private theorem slabMul64Row_bounded_mono {m n : Nat} (hmn : m ≤ n) {row : SlabMul64Row}
    (hb : row.Bounded m) : row.Bounded n :=
  ⟨slabLin_bounded_mono hmn hb.1, slabLin_bounded_mono hmn hb.2.1,
   slabLin_bounded_mono hmn hb.2.2.1, slabLin_bounded_mono hmn hb.2.2.2⟩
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

private theorem slabMul64Row_sat_congr {n : Nat} {row : SlabMul64Row} (hb : row.Bounded n)
    {w1 w2 : Nat → BitVec 64} (heq : ∀ k < n, w1 k = w2 k) :
    row.Sat w1 ↔ row.Sat w2 := by
  simp only [SlabMul64Row.Sat, slabLin_eval_congr hb.1 heq, slabLin_eval_congr hb.2.1 heq,
    slabLin_eval_congr hb.2.2.1 heq, slabLin_eval_congr hb.2.2.2 heq]

private theorem shoutReadRow_sat_congr_public {n : Nat} {tables : List ShoutTableDecl}
    (hPub : ∀ t ∈ tables, ∃ rows, t.source = .publicTable rows)
    {rd : ShoutReadRow} (hb : rd.Bounded n tables.length)
    {w1 w2 : Nat → BitVec 64} (heq : ∀ k < n, w1 k = w2 k) :
    rd.Sat tables w1 ↔ rd.Sat tables w2 := by
  have hAddr : rd.addr.eval w1 = rd.addr.eval w2 := slabLin_eval_congr hb.2.1 heq
  have hVal : ∀ (j : Nat) (hj : j < rd.vals.length),
      (rd.vals[j]'hj).eval w1 = (rd.vals[j]'hj).eval w2 := fun j hj =>
    slabLin_eval_congr (hb.2.2 (rd.vals[j]'hj) (List.getElem_mem hj)) heq
  have hEntry : ∀ decl, tables[rd.tableId]? = some decl → ∀ idx j,
      decl.entryWord w1 idx j = decl.entryWord w2 idx j := by
    intro decl hGet idx j
    have hMem : decl ∈ tables := List.mem_of_getElem? hGet
    obtain ⟨rows, hSrc⟩ := hPub decl hMem
    simp [ShoutTableDecl.entryWord, hSrc]
  constructor
  · rintro ⟨decl, hGet, hLen, hLt, hVals⟩
    refine ⟨decl, hGet, hLen, by rw [← hAddr]; exact hLt, fun j hj => ?_⟩
    rw [← hVal j hj, ← hAddr, ← hEntry decl hGet _ j]
    exact hVals j hj
  · rintro ⟨decl, hGet, hLen, hLt, hVals⟩
    refine ⟨decl, hGet, hLen, by rw [hAddr]; exact hLt, fun j hj => ?_⟩
    rw [hVal j hj, hAddr, hEntry decl hGet _ j]
    exact hVals j hj

private def setW (w : Nat → BitVec 64) (idx : Nat) (v : BitVec 64) : Nat → BitVec 64 :=
  fun k => if k = idx then v else w k

private theorem setW_self (w : Nat → BitVec 64) (idx : Nat) (v : BitVec 64) :
    setW w idx v idx = v := by simp [setW]

private theorem setW_lt (w : Nat → BitVec 64) {idx k : Nat} (v : BitVec 64) (h : k < idx) :
    setW w idx v k = w k := by
  simp [setW, show k ≠ idx by omega]

/-! ## 2. Word identities behind the rows -/

private def bitVec64OfFn (f : Nat → Bool) : BitVec 64 :=
  BitVec.ofNat 64 (BitVec.ofBoolListLE ((List.range 64).map f)).toNat

private theorem getLsbD_bitVec64OfFn (f : Nat → Bool) {i : Nat} (hi : i < 64) :
    (bitVec64OfFn f).getLsbD i = f i := by
  simp only [bitVec64OfFn, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
    BitVec.testBit_toNat, BitVec.getLsbD_ofBoolListLE]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  simp

private theorem getLsbD_ge_64 (x : BitVec 64) {i : Nat} (hi : 64 ≤ i) :
    x.getLsbD i = false := by
  rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
  have hdiv : x.toNat / 2 ^ i = 0 :=
    Nat.div_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hi))
  simp [hdiv]

private theorem nat_mod_two_pow_succ (n k : Nat) :
    n % 2 ^ (k + 1) = n % 2 ^ k + 2 ^ k * (n.testBit k).toNat := by
  have h1 : n % (2 ^ k * 2) = n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2) := by
    have hdm1 := Nat.div_add_mod n (2 ^ k)
    have hdm2 := Nat.div_add_mod (n / 2 ^ k) 2
    have hr1 : n % 2 ^ k < 2 ^ k := Nat.mod_lt n (Nat.two_pow_pos k)
    have hr2 : (n / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hdecomp : n = (n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2)) + (2 ^ k * 2) * (n / 2 ^ k / 2) := by
      have : 2 ^ k * (n / 2 ^ k) = (2 ^ k * 2) * (n / 2 ^ k / 2) + 2 ^ k * ((n / 2 ^ k) % 2) := by
        rw [Nat.mul_assoc, ← Nat.mul_add, hdm2]
      omega
    have hlt : n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2) < 2 ^ k * 2 := by
      have : 2 ^ k * ((n / 2 ^ k) % 2) ≤ 2 ^ k * 1 := Nat.mul_le_mul_left _ (by omega)
      omega
    calc
      n % (2 ^ k * 2) =
          ((n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2)) + (2 ^ k * 2) * (n / 2 ^ k / 2)) % (2 ^ k * 2) :=
        congrArg (· % (2 ^ k * 2)) hdecomp
      _ = (n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2)) % (2 ^ k * 2) := Nat.add_mul_mod_self_left _ _ _
      _ = n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2) := Nat.mod_eq_of_lt hlt
  have h2 : (n.testBit k).toNat = (n / 2 ^ k) % 2 := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hlt : (n / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
    cases h : (n / 2 ^ k) % 2 with
    | zero => simp
    | succ m =>
      have hm : m = 0 := by omega
      subst hm; simp
  rw [Nat.pow_succ, h1, h2]

private theorem bitvec_toNat_mod_succ (x : BitVec 64) {k : Nat} (_ : k < 64) :
    x.toNat % 2 ^ (k + 1) = x.toNat % 2 ^ k + 2 ^ k * (x.getLsbD k).toNat := by
  rw [← BitVec.testBit_toNat]
  exact nat_mod_two_pow_succ x.toNat k

private theorem full_add_bit (xb yb cb : Bool) :
    xb.toNat + yb.toNat + cb.toNat =
      (xb ^^ yb ^^ cb).toNat + 2 * (((xb ^^ cb) && (yb ^^ cb)) ^^ cb).toNat := by
  cases xb <;> cases yb <;> cases cb <;> rfl

private theorem full_sub_bit (xb yb bb : Bool) :
    xb.toNat + 2 * (((xb ^^ yb) && (yb ^^ bb)) ^^ bb).toNat =
      yb.toNat + bb.toNat + (xb ^^ yb ^^ bb).toNat := by
  cases xb <;> cases yb <;> cases bb <;> rfl

private theorem bool_eq_of_xor_false {a b : Bool} (h : (a ^^ b) = false) : b = a := by
  cases a <;> cases b <;> simp at h ⊢

private theorem bv_sub_of_add {a b c : BitVec 64} (h : c = a + b) : a = c - b := by
  apply BitVec.eq_of_toNat_eq
  have hto := congrArg BitVec.toNat h
  rw [BitVec.toNat_add] at hto
  rw [BitVec.toNat_sub, hto]
  have ha := a.isLt
  have hb := b.isLt
  by_cases hsum : a.toNat + b.toNat < 2 ^ 64
  · rw [Nat.mod_eq_of_lt hsum]
    have h1 : 2 ^ 64 - b.toNat + (a.toNat + b.toNat) = a.toNat + 2 ^ 64 := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  · have hmod : (a.toNat + b.toNat) % 2 ^ 64 = a.toNat + b.toNat - 2 ^ 64 := by
      have hlt2 : a.toNat + b.toNat - 2 ^ 64 < 2 ^ 64 := by omega
      have hde : a.toNat + b.toNat = (a.toNat + b.toNat - 2 ^ 64) + 2 ^ 64 := by omega
      calc
        (a.toNat + b.toNat) % 2 ^ 64 = ((a.toNat + b.toNat - 2 ^ 64) + 2 ^ 64) % 2 ^ 64 :=
          congrArg (· % 2 ^ 64) hde
        _ = (a.toNat + b.toNat - 2 ^ 64) % 2 ^ 64 := Nat.add_mod_right _ _
        _ = a.toNat + b.toNat - 2 ^ 64 := Nat.mod_eq_of_lt hlt2
    rw [hmod]
    have h1 : 2 ^ 64 - b.toNat + (a.toNat + b.toNat - 2 ^ 64) = a.toNat := by omega
    rw [h1, Nat.mod_eq_of_lt ha]

def Add64Eq (x y s : BitVec 64) : Prop :=
  let cin := x ^^^ y ^^^ s
  (((y ^^^ s) <<< 1) &&& ((x ^^^ s) <<< 1)) ^^^ (cin <<< 1) ^^^ cin = 0#64

private def addCarryBit (x y : BitVec 64) : Nat → Bool
  | 0 => false
  | i + 1 =>
    let c := addCarryBit x y i
    ((x.getLsbD i ^^ c) && (y.getLsbD i ^^ c)) ^^ c

theorem add64_sound {x y s : BitVec 64} (h : Add64Eq x y s) : s = x + y := by
  let cin := x ^^^ y ^^^ s
  have hbit : ∀ i, i < 64 →
      ((((y ^^^ s) <<< 1).getLsbD i && ((x ^^^ s) <<< 1).getLsbD i) ^^
        ((cin <<< 1).getLsbD i) ^^ cin.getLsbD i) = false := by
    intro i _
    have h0 := congrArg (fun v => v.getLsbD i) h
    simp only [cin, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero] at h0 ⊢
    exact h0
  have hcin0 : cin.getLsbD 0 = false := by
    have h0 := hbit 0 (by decide)
    simpa [BitVec.getLsbD_shiftLeft] using h0
  have hcin_step : ∀ i, i < 63 →
      cin.getLsbD (i + 1) =
        (((x.getLsbD i ^^ cin.getLsbD i) && (y.getLsbD i ^^ cin.getLsbD i)) ^^ cin.getLsbD i) := by
    intro i hi
    have h1 := hbit (i + 1) (by omega)
    have hs1 : ((y ^^^ s) <<< 1).getLsbD (i + 1) = (x.getLsbD i ^^ cin.getLsbD i) := by
      simp only [BitVec.getLsbD_shiftLeft, show i + 1 < 64 by omega, decide_true, Bool.true_and,
        show ¬ (i + 1 < 1) by omega, decide_false, Bool.not_false, Nat.add_sub_cancel,
        BitVec.getLsbD_xor, cin]
      cases x.getLsbD i <;> cases y.getLsbD i <;> cases s.getLsbD i <;> rfl
    have hs2 : ((x ^^^ s) <<< 1).getLsbD (i + 1) = (y.getLsbD i ^^ cin.getLsbD i) := by
      simp only [BitVec.getLsbD_shiftLeft, show i + 1 < 64 by omega, decide_true, Bool.true_and,
        show ¬ (i + 1 < 1) by omega, decide_false, Bool.not_false, Nat.add_sub_cancel,
        BitVec.getLsbD_xor, cin]
      cases x.getLsbD i <;> cases y.getLsbD i <;> cases s.getLsbD i <;> rfl
    have hs3 : (cin <<< 1).getLsbD (i + 1) = cin.getLsbD i := by
      simp only [BitVec.getLsbD_shiftLeft, show i + 1 < 64 by omega, decide_true, Bool.true_and,
        show ¬ (i + 1 < 1) by omega, decide_false, Bool.not_false, Nat.add_sub_cancel]
    rw [hs1, hs2, hs3] at h1
    exact bool_eq_of_xor_false h1
  let cout : Nat → Bool := fun k =>
    if k = 0 then false
    else if k < 64 then cin.getLsbD k
    else ((x.getLsbD 63 ^^ cin.getLsbD 63) && (y.getLsbD 63 ^^ cin.getLsbD 63)) ^^ cin.getLsbD 63
  have hinv : ∀ k, k ≤ 64 →
      x.toNat % 2 ^ k + y.toNat % 2 ^ k = s.toNat % 2 ^ k + 2 ^ k * (cout k).toNat := by
    intro k
    induction k with
    | zero => intro _; simp [cout, Nat.mod_one]
    | succ k ih =>
      intro hk
      have ihk := ih (by omega)
      have hck : cout k = cin.getLsbD k := by
        cases k with
        | zero => simp only [cout, ↓reduceIte, hcin0]
        | succ m => simp [cout, show m + 1 < 64 by omega]
      have hck1 : cout (k + 1) =
          (((x.getLsbD k ^^ cin.getLsbD k) && (y.getLsbD k ^^ cin.getLsbD k)) ^^ cin.getLsbD k) := by
        by_cases hlt : k + 1 < 64
        · simp only [cout, Nat.succ_ne_zero, ↓reduceIte, hlt]
          exact hcin_step k (by omega)
        · have hk63 : k = 63 := by omega
          subst hk63
          simp only [cout, show ¬ ((63 : Nat) + 1 = 0) by decide,
            show ¬ ((63 : Nat) + 1 < 64) by decide, ↓reduceIte]
      have hsbit : s.getLsbD k = (x.getLsbD k ^^ y.getLsbD k ^^ cin.getLsbD k) := by
        simp only [cin, BitVec.getLsbD_xor]
        cases x.getLsbD k <;> cases y.getLsbD k <;> cases s.getLsbD k <;> rfl
      rw [bitvec_toNat_mod_succ x (by omega), bitvec_toNat_mod_succ y (by omega),
        bitvec_toNat_mod_succ s (by omega), hck1, hsbit]
      rw [hck] at ihk
      have hscale := congrArg (2 ^ k * ·) (full_add_bit (x.getLsbD k) (y.getLsbD k) (cin.getLsbD k))
      simp only [Nat.mul_add, ← Nat.mul_assoc] at hscale
      rw [Nat.pow_succ]
      omega
  have h64 := hinv 64 (Nat.le_refl 64)
  rw [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt, Nat.mod_eq_of_lt s.isLt] at h64
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, h64, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.isLt]

theorem add64_complete (x y : BitVec 64) : Add64Eq x y (x + y) := by
  let s' : BitVec 64 := bitVec64OfFn fun i =>
    x.getLsbD i ^^ y.getLsbD i ^^ addCarryBit x y i
  have hcin : ∀ i, i < 64 → (x ^^^ y ^^^ s').getLsbD i = addCarryBit x y i := by
    intro i hi
    simp only [BitVec.getLsbD_xor, s', getLsbD_bitVec64OfFn _ hi]
    cases x.getLsbD i <;> cases y.getLsbD i <;> cases addCarryBit x y i <;> rfl
  have hEq : Add64Eq x y s' := by
    unfold Add64Eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero]
    cases i with
    | zero =>
      have h0 : (x.getLsbD 0 ^^ y.getLsbD 0 ^^ s'.getLsbD 0) = false := by
        simpa [BitVec.getLsbD_xor, addCarryBit] using hcin 0 (by decide)
      simp only [BitVec.getLsbD_shiftLeft, show (0 : Nat) < 64 by decide, decide_true, Bool.true_and,
        show (0 : Nat) < 1 by decide, Bool.not_true, Bool.false_and, Bool.false_xor, h0]
    | succ j =>
      have h1 : ((y ^^^ s') <<< 1).getLsbD (j + 1) = (x.getLsbD j ^^ addCarryBit x y j) := by
        simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and,
          show ¬ (j + 1 < 1) by omega, decide_false, Bool.not_false, Nat.add_sub_cancel,
          BitVec.getLsbD_xor, s', getLsbD_bitVec64OfFn _ (show j < 64 by omega)]
        cases x.getLsbD j <;> cases y.getLsbD j <;> cases addCarryBit x y j <;> rfl
      have h2 : ((x ^^^ s') <<< 1).getLsbD (j + 1) = (y.getLsbD j ^^ addCarryBit x y j) := by
        simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and,
          show ¬ (j + 1 < 1) by omega, decide_false, Bool.not_false, Nat.add_sub_cancel,
          BitVec.getLsbD_xor, s', getLsbD_bitVec64OfFn _ (show j < 64 by omega)]
        cases x.getLsbD j <;> cases y.getLsbD j <;> cases addCarryBit x y j <;> rfl
      have h3 : ((x ^^^ y ^^^ s') <<< 1).getLsbD (j + 1) = addCarryBit x y j := by
        simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and,
          show ¬ (j + 1 < 1) by omega, decide_false, Bool.not_false, Nat.add_sub_cancel]
        exact hcin j (by omega)
      have h4 : (x.getLsbD (j + 1) ^^ y.getLsbD (j + 1) ^^ s'.getLsbD (j + 1)) = addCarryBit x y (j + 1) := by
        simpa [BitVec.getLsbD_xor] using hcin (j + 1) hi
      rw [h1, h2, h3, h4]
      simp only [addCarryBit]
      cases x.getLsbD j <;> cases y.getLsbD j <;> cases addCarryBit x y j <;> rfl
  have hs' : s' = x + y := add64_sound hEq
  rwa [← hs']

private def Borrow64Eq (x y c : BitVec 64) : Prop :=
  ((x ^^^ y) &&& (y ^^^ (c <<< 1))) ^^^ (c <<< 1) ^^^ c = 0#64

private def borrowBit (x y : BitVec 64) : Nat → Bool
  | 0 => false
  | i + 1 =>
    let b := borrowBit x y i
    ((x.getLsbD i ^^ y.getLsbD i) && (y.getLsbD i ^^ b)) ^^ b

private def borrowWord (x y : BitVec 64) : BitVec 64 :=
  bitVec64OfFn fun i => borrowBit x y (i + 1)

private theorem borrow64_sound {x y c : BitVec 64} (h : Borrow64Eq x y c) :
    c.getLsbD 63 = decide (x.toNat < y.toNat) := by
  let d := x ^^^ y ^^^ (c <<< 1)
  have hbit : ∀ i, i < 64 →
      (((x.getLsbD i ^^ y.getLsbD i) && (y.getLsbD i ^^ (c <<< 1).getLsbD i)) ^^
        (c <<< 1).getLsbD i ^^ c.getLsbD i) = false := by
    intro i _
    have h0 := congrArg (fun v => v.getLsbD i) h
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero] at h0 ⊢
    exact h0
  have hstep : ∀ i, i < 64 →
      c.getLsbD i =
        (((x.getLsbD i ^^ y.getLsbD i) && (y.getLsbD i ^^ (c <<< 1).getLsbD i)) ^^ (c <<< 1).getLsbD i) :=
    fun i hi => bool_eq_of_xor_false (hbit i hi)
  let bin : Nat → Bool := fun k => if k = 0 then false else c.getLsbD (k - 1)
  have hinv : ∀ k, k ≤ 64 →
      x.toNat % 2 ^ k + 2 ^ k * (bin k).toNat = y.toNat % 2 ^ k + d.toNat % 2 ^ k := by
    intro k
    induction k with
    | zero => intro _; simp [bin, Nat.mod_one]
    | succ k ih =>
      intro hk
      have ihk := ih (by omega)
      have hsh : (c <<< 1).getLsbD k = bin k := by
        cases k with
        | zero => simp [bin]
        | succ m =>
          simp only [bin, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
            BitVec.getLsbD_shiftLeft, show m + 1 < 64 by omega, decide_true, Bool.true_and,
            show ¬ (m + 1 < 1) by omega, decide_false, Bool.not_false]
      have hbin1 : bin (k + 1) =
          (((x.getLsbD k ^^ y.getLsbD k) && (y.getLsbD k ^^ bin k)) ^^ bin k) := by
        simp only [bin, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [hstep k (by omega), hsh]
      have hdbit : d.getLsbD k = (x.getLsbD k ^^ y.getLsbD k ^^ bin k) := by
        simp only [d, BitVec.getLsbD_xor, hsh]
      rw [bitvec_toNat_mod_succ x (by omega), bitvec_toNat_mod_succ y (by omega),
        bitvec_toNat_mod_succ d (by omega), hbin1, hdbit]
      have hscale := congrArg (2 ^ k * ·) (full_sub_bit (x.getLsbD k) (y.getLsbD k) (bin k))
      simp only [Nat.mul_add, ← Nat.mul_assoc] at hscale
      rw [Nat.pow_succ]
      omega
  have h64 := hinv 64 (Nat.le_refl 64)
  rw [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt, Nat.mod_eq_of_lt d.isLt] at h64
  simp only [bin, show (64 : Nat) ≠ 0 by decide, ↓reduceIte] at h64
  have hdlt := d.isLt
  have hxlt := x.isLt
  have hylt := y.isLt
  cases hc : c.getLsbD 63
  · rw [hc] at h64; simp only [Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at h64
    by_cases hlt : x.toNat < y.toNat
    · omega
    · simp [hlt]
  · rw [hc] at h64; simp only [Bool.toNat_true, Nat.mul_one] at h64
    by_cases hlt : x.toNat < y.toNat
    · simp [hlt]
    · omega

private theorem borrow64_complete (x y : BitVec 64) : Borrow64Eq x y (borrowWord x y) := by
  unfold Borrow64Eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero]
  have hcur : (borrowWord x y).getLsbD i = borrowBit x y (i + 1) :=
    getLsbD_bitVec64OfFn _ hi
  have hprev : ((borrowWord x y) <<< 1).getLsbD i = borrowBit x y i := by
    cases i with
    | zero => simp [borrowBit]
    | succ j =>
      simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and,
        show ¬ (j + 1 < 1) by omega, decide_false, Bool.not_false, Nat.add_sub_cancel]
      exact getLsbD_bitVec64OfFn _ (by omega)
  rw [hcur, hprev]
  simp only [borrowBit]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases borrowBit x y i <;> rfl

private theorem srl63_eq_bit63 (c : BitVec 64) :
    c >>> 63 = if c.getLsbD 63 then 1#64 else 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight]
  cases i with
  | zero => cases hc : c.getLsbD 63 <;> simp
  | succ j =>
    have hdiv : 1 / 2 ^ (j + 1) = 0 :=
      Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by decide)
        (Nat.pow_le_pow_right (by decide) (show 1 ≤ j + 1 by omega)))
    have hge : c.getLsbD (63 + (j + 1)) = false := getLsbD_ge_64 c (by omega)
    cases hc : c.getLsbD 63 <;>
      simp [hge, BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq, hdiv]

private theorem borrow64_srl63 {x y c : BitVec 64} (h : Borrow64Eq x y c) :
    c >>> 63 = if x.ult y then 1#64 else 0#64 := by
  rw [srl63_eq_bit63, borrow64_sound h]
  simp only [BitVec.ult]

private theorem sar63_eq_mask (c : BitVec 64) :
    c.sshiftRight 63 = if c.getLsbD 63 then BitVec.allOnes 64 else 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_sshiftRight]
  have hnotge : ¬ (64 ≤ i) := by omega
  simp only [hnotge, decide_false, Bool.not_false, Bool.true_and]
  have hmsb : c.msb = c.getLsbD 63 := by rw [BitVec.msb_eq_getLsbD_last]
  by_cases hlt : 63 + i < 64
  · have hi0 : i = 0 := by omega
    subst hi0
    cases hc : c.getLsbD 63
    · simp
    · simp only [show (63 : Nat) + 0 < 64 by decide, ↓reduceIte]
      rw [BitVec.getLsbD_allOnes]; decide
  · simp only [hlt, ↓reduceIte, hmsb]
    cases hc : c.getLsbD 63
    · simp
    · simp only [↓reduceIte]
      rw [BitVec.getLsbD_allOnes]
      simp [hi]

private theorem orScan_sound_bit63 {z c : BitVec 64}
    (h : (z &&& (z ^^^ (c <<< 1))) ^^^ (c <<< 1) ^^^ c = 0#64) :
    c.getLsbD 63 = decide (z ≠ 0#64) := by
  have hb : Borrow64Eq 0#64 z c := by simpa [Borrow64Eq] using h
  have h1 := borrow64_sound hb
  have hiff : (0 < z.toNat) ↔ (z ≠ 0#64) := by
    constructor
    · intro hpos heq; subst heq; simp at hpos
    · intro hne
      by_cases hz : z.toNat = 0
      · exact absurd (BitVec.eq_of_toNat_eq hz) hne
      · omega
  rw [h1]
  by_cases hne : z ≠ 0#64
  · have : 0 < z.toNat := hiff.mpr hne; simp [hne, this]
  · have : ¬ (0 < z.toNat) := fun hp => hne (hiff.mp hp); simp [hne, this]

private theorem orScan_srl63 {z c : BitVec 64}
    (h : (z &&& (z ^^^ (c <<< 1))) ^^^ (c <<< 1) ^^^ c = 0#64) :
    c >>> 63 = if z ≠ 0#64 then 1#64 else 0#64 := by
  rw [srl63_eq_bit63, orScan_sound_bit63 h]
  by_cases hne : z ≠ 0#64 <;> simp [hne]

private theorem orScan_sar63 {z c : BitVec 64}
    (h : (z &&& (z ^^^ (c <<< 1))) ^^^ (c <<< 1) ^^^ c = 0#64) :
    c.sshiftRight 63 = if z ≠ 0#64 then BitVec.allOnes 64 else 0#64 := by
  rw [sar63_eq_mask, orScan_sound_bit63 h]
  by_cases hne : z ≠ 0#64 <;> simp [hne]

private theorem orScan_complete (z : BitVec 64) :
    (z &&& (z ^^^ ((borrowWord 0#64 z) <<< 1))) ^^^ ((borrowWord 0#64 z) <<< 1) ^^^ (borrowWord 0#64 z) = 0#64 := by
  simpa [Borrow64Eq] using borrow64_complete 0#64 z

private theorem bv_or_from_and (a b dst : BitVec 64)
    (h : (a &&& b) ^^^ (dst ^^^ a ^^^ b) = 0#64) : dst = a ||| b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  have hi := congrArg (fun v => v.getLsbD i) h
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero, BitVec.getLsbD_or] at hi ⊢
  revert hi
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases dst.getLsbD i <;> decide

private theorem bv_or_and_eq (a b : BitVec 64) :
    (a &&& b) ^^^ ((a ||| b) ^^^ a ^^^ b) = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero]
  cases a.getLsbD i <;> cases b.getLsbD i <;> rfl

private theorem bv_mux_sound {m t f dst : BitVec 64}
    (h : (m &&& (t ^^^ f)) ^^^ (dst ^^^ f) = 0#64) :
    (m = BitVec.allOnes 64 → dst = t) ∧ (m = 0#64 → dst = f) := by
  have heq := (bitvec_xor_eq_zero_iff _ _).mp h
  constructor
  · intro hm; subst hm
    simp only [BitVec.allOnes_and] at heq
    apply BitVec.eq_of_getLsbD_eq; intro i _
    have hi := congrArg (fun v => v.getLsbD i) heq
    simp only [BitVec.getLsbD_xor] at hi
    revert hi
    cases t.getLsbD i <;> cases f.getLsbD i <;> cases dst.getLsbD i <;> decide
  · intro hm; subst hm
    simp only [BitVec.zero_and] at heq
    exact (bitvec_xor_eq_zero_iff dst f).mp heq.symm

private theorem bv_mux_complete (cond : Bool) (t f : BitVec 64) :
    ((if cond then BitVec.allOnes 64 else 0#64) &&& (t ^^^ f)) ^^^
      ((if cond then t else f) ^^^ f) = 0#64 := by
  cases cond
  · simp
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [↓reduceIte, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_allOnes,
      BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
    cases t.getLsbD i <;> cases f.getLsbD i <;> rfl

private theorem bv_mul_sound {a b lo hi : BitVec 64}
    (h : a.toNat * b.toNat = lo.toNat + 2 ^ 64 * hi.toNat) : lo = a * b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lo.isLt]

private theorem bv_mul_complete (a b : BitVec 64) :
    a.toNat * b.toNat =
      (a * b).toNat + 2 ^ 64 * (BitVec.ofNat 64 (a.toNat * b.toNat / 2 ^ 64)).toNat := by
  have hprod : a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' a.isLt b.isLt
  have hdiv : a.toNat * b.toNat / 2 ^ 64 < 2 ^ 64 :=
    (Nat.div_lt_iff_lt_mul (by decide)).mpr hprod
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdiv]
  have hdm := Nat.div_add_mod (a.toNat * b.toNat) (2 ^ 64)
  omega

private theorem uint8_toNat_ofNat (n : Nat) : (UInt8.ofNat n).toNat = n % 256 := by
  change (BitVec.ofNat 8 n).toNat = n % 256
  exact BitVec.toNat_ofNat n 8

private theorem rotateRight_zero (x : BitVec 64) : x.rotateRight 0 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

private theorem getLsbD_rotateRight_mod (x : BitVec 64) (k j : Nat) (hj : j < 64) :
    (x.rotateRight k).getLsbD j = x.getLsbD ((j + k) % 64) := by
  rw [BitVec.getLsbD_rotateRight]
  simp only [hj, decide_true, Bool.true_and]
  by_cases hlt : j < 64 - k % 64
  · simp only [hlt, ↓reduceIte]; congr 1; omega
  · simp only [hlt, ↓reduceIte]; congr 1; omega

private theorem rotateLeft_eq_rotateRight (x : BitVec 64) (r : Nat) :
    x.rotateLeft r = x.rotateRight ((64 - r % 64) % 64) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_rotateLeft, getLsbD_rotateRight_mod x _ i hi]
  simp only [hi, decide_true, Bool.true_and]
  by_cases h1 : i < r % 64
  · simp only [h1, ↓reduceIte]; congr 1; omega
  · simp only [h1, ↓reduceIte]; congr 1; omega

private theorem rotateRight_rotateRight (x : BitVec 64) (a b : Nat) :
    (x.rotateRight a).rotateRight b = x.rotateRight ((a + b) % 64) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_rotateRight_mod _ b i hi,
    getLsbD_rotateRight_mod _ a ((i + b) % 64) (Nat.mod_lt _ (by decide)),
    getLsbD_rotateRight_mod _ ((a + b) % 64) i hi]
  congr 1; omega

private theorem rotateLeft_xor (x y : BitVec 64) (r : Nat) :
    (x ^^^ y).rotateLeft r = x.rotateLeft r ^^^ y.rotateLeft r := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_rotateLeft, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]
  by_cases h : i < r % 64 <;> simp [h]

private def IsRotOp (op : SlabShiftOp) : Prop :=
  op = .id ∨ ∃ k, op = .rotr64 k

private def rotlShiftOp (op : SlabShiftOp) (r : Nat) : SlabShiftOp :=
  let base := match op with
    | .rotr64 k => k.toNat % 64
    | _ => 0
  let sr := (base + (64 - r % 64)) % 64
  if sr == 0 then .id else .rotr64 (UInt8.ofNat sr)

private theorem rotlShiftOp_isRot (op : SlabShiftOp) (r : Nat) : IsRotOp (rotlShiftOp op r) := by
  cases op <;> (unfold rotlShiftOp; dsimp only; split; exact Or.inl rfl; exact Or.inr ⟨_, rfl⟩)

private theorem rotlShiftOp_eval {op : SlabShiftOp} (hRot : IsRotOp op) (r : Nat) (x : BitVec 64) :
    (rotlShiftOp op r).eval x = (op.eval x).rotateLeft r := by
  rw [rotateLeft_eq_rotateRight]
  rcases hRot with rfl | ⟨k, rfl⟩
  · simp only [rotlShiftOp, SlabShiftOp.eval, Nat.zero_add]
    by_cases h0 : (64 - r % 64) % 64 = 0
    · simp [h0, rotateRight_zero]
    · have hne : (((64 - r % 64) % 64) == 0) = false := beq_eq_false_iff_ne.mpr h0
      simp only [hne, Bool.false_eq_true, ↓reduceIte, uint8_toNat_ofNat]
      have hlt256 : (64 - r % 64) % 64 < 256 := by omega
      rw [Nat.mod_eq_of_lt hlt256, Nat.mod_mod]
  · simp only [rotlShiftOp, SlabShiftOp.eval]
    rw [rotateRight_rotateRight]
    have hEq : (k.toNat % 64 + (64 - r % 64) % 64) % 64 = (k.toNat % 64 + (64 - r % 64)) % 64 := by
      omega
    rw [hEq]
    by_cases h0 : (k.toNat % 64 + (64 - r % 64)) % 64 = 0
    · simp [h0, rotateRight_zero]
    · have hne : (((k.toNat % 64 + (64 - r % 64)) % 64) == 0) = false := beq_eq_false_iff_ne.mpr h0
      simp only [hne, Bool.false_eq_true, ↓reduceIte, uint8_toNat_ofNat]
      have hlt256 : (k.toNat % 64 + (64 - r % 64)) % 64 < 256 := by omega
      rw [Nat.mod_eq_of_lt hlt256, Nat.mod_mod]

/-- Apply a 64-bit left rotation by `r` directly to a `SlabLin` whose terms use `.id`/`.rotr64`. -/
def rotlSlabLin (lin : SlabLin) (r : Nat) : SlabLin :=
  ⟨lin.constWord.rotateLeft r, lin.terms.map fun (idx, op) => (idx, rotlShiftOp op r)⟩

private theorem rotlSlabLin_eval (lin : SlabLin) (hRot : ∀ t ∈ lin.terms, IsRotOp t.2)
    (r : Nat) (w : Nat → BitVec 64) :
    (rotlSlabLin lin r).eval w = (lin.eval w).rotateLeft r := by
  unfold rotlSlabLin SlabLin.eval
  suffices ∀ (ts : List (Nat × SlabShiftOp)) (acc : BitVec 64),
      (∀ t ∈ ts, IsRotOp t.2) →
      (ts.map fun (idx, op) => (idx, rotlShiftOp op r)).foldl (fun a t => a ^^^ t.2.eval (w t.1)) (acc.rotateLeft r) =
        (ts.foldl (fun a t => a ^^^ t.2.eval (w t.1)) acc).rotateLeft r from
    this lin.terms lin.constWord hRot
  intro ts
  induction ts with
  | nil => intro _ _; rfl
  | cons t ts ih =>
    intro acc hts
    simp only [List.map_cons, List.foldl_cons]
    have ht := hts t List.mem_cons_self
    rw [rotlShiftOp_eval ht r (w t.1), ← rotateLeft_xor]
    exact ih _ (fun u hu => hts u (List.mem_cons_of_mem t hu))

private theorem rotlSlabLin_bounded {n : Nat} {lin : SlabLin} (hb : lin.Bounded n) (r : Nat) :
    (rotlSlabLin lin r).Bounded n := by
  intro t ht
  rcases List.mem_map.mp ht with ⟨u, hu, rfl⟩
  exact hb u hu

private theorem rotlSlabLin_isRot (lin : SlabLin) (r : Nat) :
    ∀ t ∈ (rotlSlabLin lin r).terms, IsRotOp t.2 := by
  intro t ht
  rcases List.mem_map.mp ht with ⟨u, _, rfl⟩
  exact rotlShiftOp_isRot u.2 r

/-! ## 3. TurboSHAKE256 (RFC 9861), 50 bytes of output -/

/-- The domain byte of the hidden-word commitment. -/
def domainMembraneV1 : UInt8 := 0x29

/-- 25 lanes, lane `x + 5 * y` at that index. -/
abbrev KeccakState := Fin 25 → Word64

/-- The zero state. -/
def zeroKeccakState : KeccakState := fun _ => 0#64

/-- The last 12 round constants of Keccak-f[1600]. -/
def keccakRC12 : Nat → Word64
  | 0  => 0x000000008000808B#64
  | 1  => 0x800000000000008B#64
  | 2  => 0x8000000000008089#64
  | 3  => 0x8000000000008003#64
  | 4  => 0x8000000000008002#64
  | 5  => 0x8000000000000080#64
  | 6  => 0x000000000000800A#64
  | 7  => 0x800000008000000A#64
  | 8  => 0x8000000080008081#64
  | 9  => 0x8000000000008080#64
  | 10 => 0x0000000080000001#64
  | 11 => 0x8000000080008008#64
  | _  => 0#64

/-- The rotation of each lane. -/
def keccakRho : Nat → Nat
  | 0  => 0  | 1  => 1  | 2  => 62 | 3  => 28 | 4  => 27
  | 5  => 36 | 6  => 44 | 7  => 6  | 8  => 55 | 9  => 20
  | 10 => 3  | 11 => 10 | 12 => 43 | 13 => 25 | 14 => 39
  | 15 => 41 | 16 => 45 | 17 => 15 | 18 => 21 | 19 => 8
  | 20 => 18 | 21 => 2  | 22 => 61 | 23 => 56 | 24 => 14
  | _  => 0

/-- The lane that moves to position `i`: `(x + 3y) % 5 + 5x` for `i = x + 5y`. -/
def keccakPiSrc (i : Nat) : Nat :=
  (i % 5 + 3 * (i / 5)) % 5 + 5 * (i % 5)

private theorem keccakPiSrc_lt (i : Nat) : keccakPiSrc i < 25 := by
  unfold keccakPiSrc; omega

/-- One round of Keccak-f[1600]. -/
def keccakRound64 (a : KeccakState) (rc : Word64) : KeccakState :=
  let c : Nat → Word64 := fun x =>
    let x' := x % 5
    a ⟨x', by omega⟩ ^^^ a ⟨x' + 5, by omega⟩ ^^^ a ⟨x' + 10, by omega⟩ ^^^
      a ⟨x' + 15, by omega⟩ ^^^ a ⟨x' + 20, by omega⟩
  let d : Nat → Word64 := fun x =>
    c ((x + 4) % 5) ^^^ (c ((x + 1) % 5)).rotateLeft 1
  let th : Nat → Word64 := fun i =>
    a ⟨i % 25, by omega⟩ ^^^ d (i % 5)
  let b : Nat → Word64 := fun i =>
    let src := keccakPiSrc i
    (th src).rotateLeft (keccakRho src)
  fun i =>
    let x := i.val % 5
    let y := i.val / 5
    let i1 := (x + 1) % 5 + 5 * y
    let i2 := (x + 2) % 5 + 5 * y
    let iota := if i.val = 0 then rc else 0#64
    b i.val ^^^ (~~~(b i1) &&& b i2) ^^^ iota

/-- The first `n` of the last 12 rounds. -/
def keccakP12Loop (st : KeccakState) : Nat → KeccakState
  | 0 => st
  | r + 1 => keccakRound64 (keccakP12Loop st r) (keccakRC12 r)

/-- Keccak-p[1600, 12]. -/
def keccakP12 (st : KeccakState) : KeccakState :=
  keccakP12Loop st 12

/-- The number of 136-byte blocks of a padded message of `msgLen` bytes. -/
def turboShakeNumBlocks (msgLen : Nat) : Nat :=
  msgLen / 136 + 1

/-- Byte `i` of the padded message: the domain byte after the message, `0x80` in the last byte of the last
block. -/
def turboShakePadByte (domain : UInt8) (msg : List UInt8) (i : Nat) : UInt8 :=
  let totalBytes := turboShakeNumBlocks msg.length * 136
  (if i < msg.length then msg.getD i 0 else 0) ^^^
  (if i = msg.length then domain else 0) ^^^
  (if i = totalBytes - 1 then 0x80 else 0)

/-- The word with these 8 little-endian bytes. -/
def leBytes8ToWord64 (b : Nat → UInt8) : Word64 :=
  BitVec.ofNat 64
    ((b 0).toNat + 2 ^ 8 * (b 1).toNat + 2 ^ 16 * (b 2).toNat + 2 ^ 24 * (b 3).toNat +
     2 ^ 32 * (b 4).toNat + 2 ^ 40 * (b 5).toNat + 2 ^ 48 * (b 6).toNat + 2 ^ 56 * (b 7).toNat)

/-- Word `wordIdx` of the padded message. -/
def turboShakeRateWord (domain : UInt8) (msg : List UInt8) (wordIdx : Nat) : Word64 :=
  leBytes8ToWord64 fun k => turboShakePadByte domain msg (8 * wordIdx + k)

/-- The state after `k` blocks. -/
def turboShakeAbsorb (domain : UInt8) (msg : List UInt8) : Nat → KeccakState
  | 0 => zeroKeccakState
  | blk + 1 =>
    let prev := turboShakeAbsorb domain msg blk
    let absorbed : KeccakState := fun i =>
      if i.val < 17 then prev i ^^^ turboShakeRateWord domain msg (blk * 17 + i.val)
      else prev i
    keccakP12 absorbed

/-- TurboSHAKE256 of `msg` with the given domain byte, 50 bytes. -/
def turboShake12 (domain : UInt8) (msg : List UInt8) : Digest50 :=
  let st := turboShakeAbsorb domain msg (turboShakeNumBlocks msg.length)
  Dsig.Digest50.ofWords (st ⟨0, by decide⟩) (st ⟨1, by decide⟩) (st ⟨2, by decide⟩)
    (st ⟨3, by decide⟩) (st ⟨4, by decide⟩) (st ⟨5, by decide⟩) (st ⟨6, by decide⟩)

/-! A `KeccakState` is a function, so running the definitions above as written recomputes every
earlier round for each lane read. The compiled code keeps the state in an array instead. -/

private def keccakP12Array (v : Vector Word64 25) : Nat → Vector Word64 25
  | 0 => v
  | r + 1 =>
    let prev := keccakP12Array v r
    Vector.ofFn (keccakRound64 (fun i => prev[i]) (keccakRC12 r))

private theorem getElem_ofFn_state (st : KeccakState) :
    (fun i : Fin 25 => (Vector.ofFn st)[i]) = st := by
  funext i
  simp

private theorem keccakP12Array_eq (st : KeccakState) :
    ∀ n, keccakP12Array (Vector.ofFn st) n = Vector.ofFn (keccakP12Loop st n)
  | 0 => by rw [keccakP12Array, keccakP12Loop]
  | r + 1 => by
    rw [keccakP12Array, keccakP12Loop, keccakP12Array_eq st r]
    dsimp only
    rw [getElem_ofFn_state]

private def turboShakeAbsorbArray (domain : UInt8) (msg : List UInt8) : Nat → Vector Word64 25
  | 0 => Vector.replicate 25 0#64
  | blk + 1 =>
    let prev := turboShakeAbsorbArray domain msg blk
    keccakP12Array (Vector.ofFn fun i : Fin 25 =>
      if i.val < 17 then prev[i] ^^^ turboShakeRateWord domain msg (blk * 17 + i.val)
      else prev[i]) 12

private theorem turboShakeAbsorbArray_eq (domain : UInt8) (msg : List UInt8) :
    ∀ n, turboShakeAbsorbArray domain msg n = Vector.ofFn (turboShakeAbsorb domain msg n)
  | 0 => by
    apply Vector.ext
    intro i hi
    simp [turboShakeAbsorbArray, turboShakeAbsorb, zeroKeccakState]
  | blk + 1 => by
    have h : ∀ i : Fin 25, (Vector.ofFn (turboShakeAbsorb domain msg blk))[i] =
        turboShakeAbsorb domain msg blk i := congrFun (getElem_ofFn_state _)
    rw [turboShakeAbsorbArray, turboShakeAbsorb, turboShakeAbsorbArray_eq domain msg blk]
    dsimp only
    rw [keccakP12Array_eq, keccakP12]
    simp only [h]

private def turboShake12Array (domain : UInt8) (msg : List UInt8) : Digest50 :=
  let st := turboShakeAbsorbArray domain msg (turboShakeNumBlocks msg.length)
  Dsig.Digest50.ofWords st[0] st[1] st[2] st[3] st[4] st[5] st[6]

@[csimp] private theorem turboShake12_eq_array : @turboShake12 = @turboShake12Array := by
  funext domain msg
  simp only [turboShake12, turboShake12Array, turboShakeAbsorbArray_eq]
  simp

/-- The message `00 01 … FA 00 01 …` of the test vectors of RFC 9861. -/
private def rfcPattern (n : Nat) : List UInt8 :=
  (List.range n).map fun i => UInt8.ofNat (i % 0xFB)

-- The first 50 bytes of TurboSHAKE256 with domain byte 0x1F on the empty message (RFC 9861, section 5)
-- and on 289 bytes of the pattern, three blocks.
#guard turboShake12 0x1F [] ==
  0xba2f007fdd06df326beb60ea912ee1c0ed11dbe7f8189af53510c663662cdc9576c513ae05f967ec02781c87eaaf9d327a36#400
#guard turboShake12 0x1F (rfcPattern 289) ==
  0x2cfe166311805860784bebe6b7e8837b5ee3cacf0593cdd4b9be75dfc631de2f881057c9fd727384c0240478908edb10b866#400

/-- The hash of the hidden-word commitment. -/
def turboShake12Membrane (msg : List UInt8) : Digest50 :=
  turboShake12 domainMembraneV1 msg

private theorem wordsToDigest50_eq_iff (a0 a1 a2 a3 a4 a5 a6 d0 d1 d2 d3 d4 d5 d6 : Word64)
    (h6 : a6 &&& 0xFFFF#64 = a6) (hd6 : d6 &&& 0xFFFF#64 = d6) :
    Dsig.Digest50.ofWords a0 a1 a2 a3 a4 a5 a6 = Dsig.Digest50.ofWords d0 d1 d2 d3 d4 d5 d6 ↔
      a0 = d0 ∧ a1 = d1 ∧ a2 = d2 ∧ a3 = d3 ∧ a4 = d4 ∧ a5 = d5 ∧ a6 = d6 := by
  constructor
  · intro h
    have ha6lt : (a6 &&& 0xFFFF#64).toNat < 2 ^ 16 := Dsig.Digest50.and_0xFFFF_toNat_lt a6
    have hd6lt : (d6 &&& 0xFFFF#64).toNat < 2 ^ 16 := Dsig.Digest50.and_0xFFFF_toNat_lt d6
    have ht := congrArg BitVec.toNat h
    simp only [Dsig.Digest50.ofWords, BitVec.toNat_ofNat] at ht
    have hlt1 : a0.toNat + 2 ^ 64 * a1.toNat + 2 ^ 128 * a2.toNat + 2 ^ 192 * a3.toNat +
        2 ^ 256 * a4.toNat + 2 ^ 320 * a5.toNat + 2 ^ 384 * (a6 &&& 0xFFFF#64).toNat < 2 ^ 400 := by
      have := a0.isLt; have := a1.isLt; have := a2.isLt; have := a3.isLt
      have := a4.isLt; have := a5.isLt; omega
    have hlt2 : d0.toNat + 2 ^ 64 * d1.toNat + 2 ^ 128 * d2.toNat + 2 ^ 192 * d3.toNat +
        2 ^ 256 * d4.toNat + 2 ^ 320 * d5.toNat + 2 ^ 384 * (d6 &&& 0xFFFF#64).toNat < 2 ^ 400 := by
      have := d0.isLt; have := d1.isLt; have := d2.isLt; have := d3.isLt
      have := d4.isLt; have := d5.isLt; omega
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2, h6, hd6] at ht
    have h0 := a0.isLt; have h1 := a1.isLt; have h2 := a2.isLt; have h3 := a3.isLt
    have h4 := a4.isLt; have h5 := a5.isLt
    have g0 := d0.isLt; have g1 := d1.isLt; have g2 := d2.isLt; have g3 := d3.isLt
    have g4 := d4.isLt; have g5 := d5.isLt
    refine ⟨BitVec.eq_of_toNat_eq (by omega), BitVec.eq_of_toNat_eq (by omega),
      BitVec.eq_of_toNat_eq (by omega), BitVec.eq_of_toNat_eq (by omega),
      BitVec.eq_of_toNat_eq (by omega), BitVec.eq_of_toNat_eq (by omega),
      BitVec.eq_of_toNat_eq (by omega)⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl

private theorem digest50ToWords_roundtrip (d : Digest50) :
    let ws := Dsig.Digest50.toWords d
    Dsig.Digest50.ofWords (ws.getD 0 0#64) (ws.getD 1 0#64) (ws.getD 2 0#64) (ws.getD 3 0#64)
      (ws.getD 4 0#64) (ws.getD 5 0#64) (ws.getD 6 0#64) = d ∧
    (ws.getD 6 0#64 &&& 0xFFFF#64) = ws.getD 6 0#64 := by
  have hdlt : d.toNat < 2 ^ 400 := d.isLt
  have h6lt : d.toNat / 2 ^ 384 < 2 ^ 16 := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)
  have h6mask : BitVec.ofNat 64 (d.toNat / 2 ^ 384) &&& 0xFFFF#64 = BitVec.ofNat 64 (d.toNat / 2 ^ 384) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
    by_cases h16 : i < 16
    · have hM : (0xFFFF : Nat).testBit i = true := by
        have : 0xFFFF = 2 ^ 16 - 1 := by decide
        rw [this, Nat.testBit_two_pow_sub_one]; simp [h16]
      simp [hM]
    · have hZ : (d.toNat / 2 ^ 384).testBit i = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hdiv : (d.toNat / 2 ^ 384) / 2 ^ i = 0 :=
          Nat.div_eq_of_lt (Nat.lt_of_lt_of_le h6lt (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [hdiv]
      simp [hZ]
  refine ⟨?_, by simpa [Dsig.Digest50.toWords] using h6mask⟩
  simp only [Dsig.Digest50.toWords, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Dsig.Digest50.ofWords, h6mask]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  have hm0 : d.toNat % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have hm1 : d.toNat / 2 ^ 64 % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have hm2 : d.toNat / 2 ^ 128 % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have hm3 : d.toNat / 2 ^ 192 % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have hm4 : d.toNat / 2 ^ 256 % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have hm5 : d.toNat / 2 ^ 320 % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have hm6 : d.toNat / 2 ^ 384 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hm0, Nat.mod_eq_of_lt hm1, Nat.mod_eq_of_lt hm2, Nat.mod_eq_of_lt hm3,
    Nat.mod_eq_of_lt hm4, Nat.mod_eq_of_lt hm5, Nat.mod_eq_of_lt hm6]
  have hsum : d.toNat % 2 ^ 64 + 2 ^ 64 * (d.toNat / 2 ^ 64 % 2 ^ 64) +
      2 ^ 128 * (d.toNat / 2 ^ 128 % 2 ^ 64) + 2 ^ 192 * (d.toNat / 2 ^ 192 % 2 ^ 64) +
      2 ^ 256 * (d.toNat / 2 ^ 256 % 2 ^ 64) + 2 ^ 320 * (d.toNat / 2 ^ 320 % 2 ^ 64) +
      2 ^ 384 * (d.toNat / 2 ^ 384) = d.toNat := by omega
  rw [hsum, Nat.mod_eq_of_lt hdlt]

private theorem wordsToDigest50_eq_digest50_iff (a0 a1 a2 a3 a4 a5 a6 : Word64) (d : Digest50) :
    let ws := Dsig.Digest50.toWords d
    (a0 = ws.getD 0 0#64 ∧ a1 = ws.getD 1 0#64 ∧ a2 = ws.getD 2 0#64 ∧ a3 = ws.getD 3 0#64 ∧
     a4 = ws.getD 4 0#64 ∧ a5 = ws.getD 5 0#64 ∧ (a6 &&& 0xFFFF#64) = ws.getD 6 0#64) ↔
      Dsig.Digest50.ofWords a0 a1 a2 a3 a4 a5 a6 = d := by
  dsimp only
  have ⟨hRt, hMask⟩ := digest50ToWords_roundtrip d
  have hSelfMask : (a6 &&& 0xFFFF#64) &&& 0xFFFF#64 = a6 &&& 0xFFFF#64 := by
    rw [BitVec.and_assoc]; simp
  have hWrap : Dsig.Digest50.ofWords a0 a1 a2 a3 a4 a5 a6 =
      Dsig.Digest50.ofWords a0 a1 a2 a3 a4 a5 (a6 &&& 0xFFFF#64) := by
    simp [Dsig.Digest50.ofWords, hSelfMask]
  have hIff := (wordsToDigest50_eq_iff a0 a1 a2 a3 a4 a5 (a6 &&& 0xFFFF#64)
    ((Dsig.Digest50.toWords d).getD 0 0#64) ((Dsig.Digest50.toWords d).getD 1 0#64)
    ((Dsig.Digest50.toWords d).getD 2 0#64) ((Dsig.Digest50.toWords d).getD 3 0#64)
    ((Dsig.Digest50.toWords d).getD 4 0#64) ((Dsig.Digest50.toWords d).getD 5 0#64)
    ((Dsig.Digest50.toWords d).getD 6 0#64) hSelfMask hMask).symm
  rw [hRt, ← hWrap] at hIff
  exact hIff

/-! ### The padded preimage, word by word -/

private theorem mod256_testBit_eq (m : Nat) {r : Nat} (hr : r < 8) :
    (m % 256).testBit r = m.testBit r := by
  have : (256 : Nat) = 2 ^ 8 := by decide
  rw [this, Nat.testBit_mod_two_pow]; simp [hr]

private theorem getLsbD_leBytes8ToWord64 (b : Nat → UInt8) {i : Nat} (hi : i < 64) :
    (leBytes8ToWord64 b).getLsbD i = (b (i / 8)).toNat.testBit (i % 8) := by
  unfold leBytes8ToWord64
  rw [BitVec.getLsbD_ofNat]
  simp only [hi, decide_true, Bool.true_and]
  have hb0 : (b 0).toNat < 256 := (b 0).toBitVec.isLt
  have hb1 : (b 1).toNat < 256 := (b 1).toBitVec.isLt
  have hb2 : (b 2).toNat < 256 := (b 2).toBitVec.isLt
  have hb3 : (b 3).toNat < 256 := (b 3).toBitVec.isLt
  have hb4 : (b 4).toNat < 256 := (b 4).toBitVec.isLt
  have hb5 : (b 5).toNat < 256 := (b 5).toBitVec.isLt
  have hb6 : (b 6).toNat < 256 := (b 6).toBitVec.isLt
  have hb7 : (b 7).toNat < 256 := (b 7).toBitVec.isLt
  let v := (b 0).toNat + 2 ^ 8 * (b 1).toNat + 2 ^ 16 * (b 2).toNat + 2 ^ 24 * (b 3).toNat +
     2 ^ 32 * (b 4).toNat + 2 ^ 40 * (b 5).toNat + 2 ^ 48 * (b 6).toNat + 2 ^ 56 * (b 7).toNat
  change v.testBit i = (b (i / 8)).toNat.testBit (i % 8)
  have hShift : v.testBit i = ((v / 2 ^ (8 * (i / 8))) % 256).testBit (i % 8) := by
    rw [mod256_testBit_eq _ (Nat.mod_lt i (by decide)), Nat.testBit_eq_decide_div_mod_eq,
      Nat.testBit_eq_decide_div_mod_eq, Nat.div_div_eq_div_mul, ← Nat.pow_add,
      show 8 * (i / 8) + i % 8 = i by omega]
  rw [hShift]
  congr 1
  have hdiv8 : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 ∨
      i / 8 = 4 ∨ i / 8 = 5 ∨ i / 8 = 6 ∨ i / 8 = 7 := by omega
  rcases hdiv8 with hd | hd | hd | hd | hd | hd | hd | hd <;> (rw [hd]; dsimp only [v]; omega)

private theorem getD_word64ToLeBytes_testBit (x : Word64) {k r : Nat} (hk : k < 8) (hr : r < 8) :
    ((word64ToLeBytes x).getD k 0).toNat.testBit r = x.getLsbD (8 * k + r) := by
  rw [← BitVec.testBit_toNat]
  have hmod : ∀ n : Nat, (UInt8.ofNat (n % 256)).toNat = n % 256 := by
    intro n; change (BitVec.ofNat 8 (n % 256)).toNat = n % 256
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.mod_lt n (by decide))
  have hByte : ((word64ToLeBytes x).getD k 0).toNat = (x.toNat / 2 ^ (8 * k)) % 256 := by
    have h8 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [word64ToLeBytes, hmod]
  rw [hByte, mod256_testBit_eq _ hr, Nat.testBit_eq_decide_div_mod_eq,
    Nat.testBit_eq_decide_div_mod_eq, Nat.div_div_eq_div_mul, ← Nat.pow_add]

private theorem flatMap_word64ToLeBytes_len (ws : List Word64) :
    (ws.flatMap word64ToLeBytes).length = 8 * ws.length := by
  induction ws with
  | nil => simp
  | cons _ _ ih => simp [word64ToLeBytes, ih]; omega

private theorem flatMap_word64ToLeBytes_getD :
    ∀ (ws : List Word64) (m : Nat), m < 8 * ws.length →
      (ws.flatMap word64ToLeBytes).getD m 0 = (word64ToLeBytes (ws.getD (m / 8) 0#64)).getD (m % 8) 0
  | [], m, hm => by simp at hm
  | w :: ws, m, hm => by
    simp only [List.flatMap_cons, List.getD_eq_getElem?_getD]
    by_cases hlt8 : m < 8
    · have hd0 : m / 8 = 0 := by omega
      have hmod : m % 8 = m := Nat.mod_eq_of_lt hlt8
      rw [List.getElem?_append_left (by simp [word64ToLeBytes]; omega), hd0, hmod]
      simp
    · rw [List.getElem?_append_right (by simp [word64ToLeBytes]; omega)]
      have hlen : (word64ToLeBytes w).length = 8 := rfl
      rw [hlen]
      have hm' : m - 8 < 8 * ws.length := by simp at hm; omega
      have ih := flatMap_word64ToLeBytes_getD ws (m - 8) hm'
      simp only [List.getD_eq_getElem?_getD] at ih
      rw [ih]
      have hdiv : m / 8 = (m - 8) / 8 + 1 := by omega
      have hmod : (m - 8) % 8 = m % 8 := by omega
      rw [hdiv, hmod]
      simp

private theorem membraneTagBytes_val :
    membraneTagBytes = [0x4D, 0x45, 0x4D, 0x42, 0x52, 0x41, 0x4E, 0x45, 0x5F, 0x56, 0x31] := by
  have h : "MEMBRANE_V1" = String.ofList ['M', 'E', 'M', 'B', 'R', 'A', 'N', 'E', '_', 'V', '1'] := rfl
  unfold membraneTagBytes String.toUTF8
  rw [h, String.toByteArray_ofList, List.utf8Encode]
  have hf : (['M', 'E', 'M', 'B', 'R', 'A', 'N', 'E', '_', 'V', '1'].flatMap String.utf8EncodeChar) =
      [0x4D, 0x45, 0x4D, 0x42, 0x52, 0x41, 0x4E, 0x45, 0x5F, 0x56, 0x31] := by decide
  rw [hf]
  unfold ByteArray.toList
  show ByteArray.toList.loop (ByteArray.mk #[0x4D, 0x45, 0x4D, 0x42, 0x52, 0x41, 0x4E, 0x45, 0x5F, 0x56, 0x31]) 0 [] = _
  have hsz : (ByteArray.mk #[0x4D, 0x45, 0x4D, 0x42, 0x52, 0x41, 0x4E, 0x45, 0x5F, 0x56, 0x31]).size = 11 := rfl
  iterate 12 (rw [ByteArray.toList.loop.eq_1]; simp only [hsz, Nat.reduceLT, Nat.reduceAdd, ↓reduceIte])
  decide

private theorem encodeMembranePreimage_len (hid : List Word64) (salt : Vector Word64 4) :
    (encodeMembranePreimage hid salt).length = 11 + 8 * (hid.length + 4) := by
  unfold encodeMembranePreimage
  rw [List.length_append, List.length_append, membraneTagBytes_val,
    flatMap_word64ToLeBytes_len, flatMap_word64ToLeBytes_len, Vector.length_toList]
  simp; omega

/-- Word `wordIdx` of the padded preimage without the final `0x80`. The tag has 11 bytes, so each source
word is split between two rate words. -/
def membraneMsgWordBase (srcWords : List Nat) (wordIdx : Nat) : SlabLin :=
  let wLen := srcWords.length
  if wordIdx == 0 then
    SlabLin.const 0x454E4152424D454D#64
  else if wordIdx == 1 then
    (SlabLin.const 0x000000000031565F#64).xor
      (SlabLin.shift (srcWords.getD 0 0) (.sll 24))
  else if wordIdx ≤ wLen then
    (SlabLin.shift (srcWords.getD (wordIdx - 2) 0) (.srl 40)).xor
      (SlabLin.shift (srcWords.getD (wordIdx - 1) 0) (.sll 24))
  else if wordIdx == wLen + 1 then
    (SlabLin.shift (srcWords.getD (wLen - 1) 0) (.srl 40)).xor
      (SlabLin.const ((BitVec.ofNat 64 domainMembraneV1.toNat) <<< 24))
  else
    SlabLin.zero

/-- Word `wordIdx` of the padded preimage `"MEMBRANE_V1" || src || 0x29 || 0* || 0x80`, as a linear
combination of the source words. -/
def membraneMsgWordLin (srcWords : List Nat) (wordIdx : Nat) : SlabLin :=
  let totalRateWords := turboShakeNumBlocks (11 + 8 * srcWords.length) * 17
  let base := membraneMsgWordBase srcWords wordIdx
  if wordIdx + 1 == totalRateWords then
    base.xor (SlabLin.const (1#64 <<< 63))
  else
    base

private theorem membraneMsgWordBase_bounded {n : Nat} {srcWords : List Nat}
    (hSrc : ∀ idx ∈ srcWords, idx < n) (hNonEmpty : 0 < srcWords.length) (wordIdx : Nat) :
    (membraneMsgWordBase srcWords wordIdx).Bounded n := by
  have hGet : ∀ k < srcWords.length, srcWords.getD k 0 < n := fun k hk => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    exact hSrc _ (List.getElem_mem hk)
  unfold membraneMsgWordBase
  dsimp only
  by_cases h0 : wordIdx = 0
  · simp [h0]; exact slabLin_bounded_const n _
  · simp only [beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : wordIdx = 1
    · simp only [h1, beq_self_eq_true, ↓reduceIte]
      exact slabLin_bounded_xor (slabLin_bounded_const n _) (slabLin_bounded_shift _ (hGet 0 hNonEmpty))
    · simp only [beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte]
      by_cases hle : wordIdx ≤ srcWords.length
      · simp only [hle, ↓reduceIte]
        exact slabLin_bounded_xor (slabLin_bounded_shift _ (hGet (wordIdx - 2) (by omega)))
          (slabLin_bounded_shift _ (hGet (wordIdx - 1) (by omega)))
      · simp only [hle, ↓reduceIte]
        by_cases hlast : wordIdx = srcWords.length + 1
        · simp only [hlast, beq_self_eq_true, ↓reduceIte]
          exact slabLin_bounded_xor (slabLin_bounded_shift _ (hGet (srcWords.length - 1) (by omega)))
            (slabLin_bounded_const n _)
        · simp only [beq_eq_false_iff_ne.mpr hlast, Bool.false_eq_true, ↓reduceIte]
          exact slabLin_bounded_zero n

private theorem membraneMsgWordLin_bounded {n : Nat} {srcWords : List Nat}
    (hSrc : ∀ idx ∈ srcWords, idx < n) (hNonEmpty : 0 < srcWords.length) (wordIdx : Nat) :
    (membraneMsgWordLin srcWords wordIdx).Bounded n := by
  have hBase := membraneMsgWordBase_bounded hSrc hNonEmpty wordIdx
  unfold membraneMsgWordLin
  dsimp only
  split
  · exact slabLin_bounded_xor hBase (slabLin_bounded_const n _)
  · exact hBase

private theorem membraneMsgWordLin_eval_eq (hid : List Word64) (salt : Vector Word64 4)
    (srcWords : List Nat) (w : Nat → Word64)
    (hMap : srcWords.map w = hid ++ salt.toList)
    (wordIdx : Nat) (hIdx : wordIdx < turboShakeNumBlocks (11 + 8 * (hid.length + 4)) * 17) :
    (membraneMsgWordLin srcWords wordIdx).eval w =
      turboShakeRateWord domainMembraneV1 (encodeMembranePreimage hid salt) wordIdx := by
  let src := hid ++ salt.toList
  have hSrcLen : src.length = hid.length + 4 := by simp [src]
  have hWordsLen : srcWords.length = src.length := by dsimp only [src]; rw [← hMap, List.length_map]
  have hSrcPos : 0 < src.length := by omega
  have hGetSrc : ∀ k < src.length, w (srcWords.getD k 0) = src.getD k 0#64 := by
    intro k hk
    have hk' : k < srcWords.length := by omega
    have hMap' : srcWords.map w = src := hMap
    have hElem := congrArg (fun l => l[k]?) hMap'
    simp only [List.getElem?_map, List.getElem?_eq_getElem hk', List.getElem?_eq_getElem hk,
      Option.map_some, Option.some.injEq] at hElem
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', List.getElem?_eq_getElem hk,
      Option.getD_some]
    exact hElem
  have hMsgEq : encodeMembranePreimage hid salt = membraneTagBytes ++ src.flatMap word64ToLeBytes := by
    unfold encodeMembranePreimage
    rw [List.append_assoc, ← List.flatMap_append]
  have hMsgLen : (encodeMembranePreimage hid salt).length = 11 + 8 * src.length := by
    rw [encodeMembranePreimage_len, hSrcLen]
  have hMsgByte : ∀ m < 11 + 8 * src.length,
      (encodeMembranePreimage hid salt).getD m 0 =
        if m < 11 then membraneTagBytes.getD m 0
        else (word64ToLeBytes (src.getD ((m - 11) / 8) 0#64)).getD ((m - 11) % 8) 0 := by
    intro m hm
    rw [hMsgEq, List.getD_eq_getElem?_getD]
    by_cases h11 : m < 11
    · rw [List.getElem?_append_left (by rw [membraneTagBytes_val]; simp; omega)]
      simp [h11, List.getD_eq_getElem?_getD]
    · rw [List.getElem?_append_right (by rw [membraneTagBytes_val]; simp; omega)]
      have htlen : membraneTagBytes.length = 11 := by rw [membraneTagBytes_val]; rfl
      rw [htlen]
      simp only [h11, ↓reduceIte]
      have := flatMap_word64ToLeBytes_getD src (m - 11) (by omega)
      simpa [List.getD_eq_getElem?_getD] using this
  apply BitVec.eq_of_getLsbD_eq
  intro bit hbit
  rw [turboShakeRateWord, getLsbD_leBytes8ToWord64 _ hbit]
  unfold turboShakePadByte
  rw [hMsgLen]
  let m := 8 * wordIdx + bit / 8
  let r := bit % 8
  have hr : r < 8 := Nat.mod_lt bit (by decide)
  have hPadXor : ∀ a b c : UInt8, (a ^^^ b ^^^ c).toNat.testBit r =
      (a.toNat.testBit r ^^ b.toNat.testBit r ^^ c.toNat.testBit r) := by
    intro a b c
    change (a ^^^ b ^^^ c).toBitVec.getLsbD r =
      (a.toBitVec.getLsbD r ^^ b.toBitVec.getLsbD r ^^ c.toBitVec.getLsbD r)
    simp [UInt8.toBitVec_xor]
  rw [hPadXor]
  change _ =
    ((if m < 11 + 8 * src.length then (encodeMembranePreimage hid salt).getD m 0 else 0).toNat.testBit r ^^
     (if m = 11 + 8 * src.length then domainMembraneV1 else 0).toNat.testBit r ^^
     (if m = turboShakeNumBlocks (11 + 8 * src.length) * 136 - 1 then (0x80 : UInt8) else 0).toNat.testBit r)
  have hLastBit :
      (if m = turboShakeNumBlocks (11 + 8 * src.length) * 136 - 1 then (0x80 : UInt8) else 0).toNat.testBit r =
      (if wordIdx + 1 == turboShakeNumBlocks (11 + 8 * srcWords.length) * 17 then (1#64 <<< 63).getLsbD bit else false) := by
    rw [hWordsLen]
    by_cases hLastW : wordIdx + 1 = turboShakeNumBlocks (11 + 8 * src.length) * 17
    · simp only [hLastW, beq_self_eq_true, ↓reduceIte]
      by_cases h63 : bit = 63
      · subst h63
        have hmEq : m = turboShakeNumBlocks (11 + 8 * src.length) * 136 - 1 := by
          dsimp only [m]; omega
        simp only [hmEq, ↓reduceIte, r]
        decide
      · have hne : m ≠ turboShakeNumBlocks (11 + 8 * src.length) * 136 - 1 ∨ r ≠ 7 := by
          dsimp only [m, r]; omega
        have h1 : (1#64 <<< 63).getLsbD bit = false := by
          rw [BitVec.getLsbD_shiftLeft]; simp [hbit, show bit < 63 by omega]
        rw [h1]
        rcases hne with hmNe | hrNe
        · simp [hmNe]
        · by_cases hmEq : m = turboShakeNumBlocks (11 + 8 * src.length) * 136 - 1
          · simp only [hmEq, ↓reduceIte]
            have hr7 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
            rcases hr7 with h | h | h | h | h | h | h <;> (rw [h]; decide)
          · simp [hmEq]
    · have hIdx' : wordIdx < turboShakeNumBlocks (11 + 8 * src.length) * 17 := by
        rw [hSrcLen]; exact hIdx
      have hmNe : m ≠ turboShakeNumBlocks (11 + 8 * src.length) * 136 - 1 := by
        dsimp only [m]; omega
      simp [hmNe, beq_eq_false_iff_ne.mpr hLastW]
  have hOuter : ((membraneMsgWordLin srcWords wordIdx).eval w).getLsbD bit =
      (((membraneMsgWordBase srcWords wordIdx).eval w).getLsbD bit ^^
      (if wordIdx + 1 == turboShakeNumBlocks (11 + 8 * srcWords.length) * 17 then (1#64 <<< 63).getLsbD bit else false)) := by
    unfold membraneMsgWordLin; dsimp only
    split
    · simp only [*, slabLin_eval_xor, slabLin_eval_const, BitVec.getLsbD_xor]
    · simp [*]
  rw [hOuter, hLastBit]
  congr 1
  unfold membraneMsgWordBase; dsimp only
  rw [hWordsLen]
  by_cases hw0 : wordIdx = 0
  · subst hw0
    have hmLt : m < 11 + 8 * src.length := by dsimp only [m]; omega
    have hm11 : m < 11 := by dsimp only [m]; omega
    have hmNe : m ≠ 11 + 8 * src.length := by omega
    simp only [beq_self_eq_true, ↓reduceIte, slabLin_eval_const, hmLt, hmNe,
      show (0 : UInt8).toNat = 0 by decide, Nat.zero_testBit,
      Bool.xor_false, hMsgByte m hmLt, hm11, membraneTagBytes_val]
    have hm8 : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by dsimp only [m]; omega
    have hr8 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
    rcases hm8 with hm | hm | hm | hm | hm | hm | hm | hm <;>
      rcases hr8 with hr' | hr' | hr' | hr' | hr' | hr' | hr' | hr' <;>
      (have hbitVal : bit = 8 * m + r := by dsimp only [m, r]; omega;
       rw [hbitVal, hm, hr']; decide)
  · simp only [beq_eq_false_iff_ne.mpr hw0, Bool.false_eq_true, ↓reduceIte]
    by_cases hw1 : wordIdx = 1
    · subst hw1
      have hmLt : m < 11 + 8 * src.length := by dsimp only [m]; omega
      have hmNe : m ≠ 11 + 8 * src.length := by omega
      simp only [beq_self_eq_true, ↓reduceIte, slabLin_eval_xor, slabLin_eval_const, slabLin_eval_shift,
        SlabShiftOp.eval, show (24 : UInt8).toNat = 24 by decide, show ¬ (24 ≥ 64) by decide,
        BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
        hbit, decide_true, Bool.true_and, hmLt, hmNe,
        show (0 : UInt8).toNat = 0 by decide, Nat.zero_testBit, Bool.xor_false,
        hMsgByte m hmLt, hGetSrc 0 hSrcPos]
      by_cases h24 : bit < 24
      · have hm11 : m < 11 := by dsimp only [m]; omega
        simp only [h24, decide_true, Bool.not_true, Bool.false_and, Bool.xor_false, hm11, ↓reduceIte, membraneTagBytes_val]
        have hm3 : m = 8 ∨ m = 9 ∨ m = 10 := by dsimp only [m]; omega
        have hr8 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
        rcases hm3 with hm | hm | hm <;>
          rcases hr8 with hr' | hr' | hr' | hr' | hr' | hr' | hr' | hr' <;>
          (have hbitVal : bit = 8 * (m - 8) + r := by dsimp only [m, r]; omega;
           rw [hbitVal, hm, hr']; decide)
      · have hmGe11 : ¬ (m < 11) := by dsimp only [m]; omega
        have hTag0 : (0x000000000031565F#64).getLsbD bit = false := by
          rw [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (0x000000000031565F : Nat) / 2 ^ bit = 0 :=
            Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (show 0x000000000031565F < 2 ^ 24 by decide)
              (Nat.pow_le_pow_right (by decide) (by omega)))
          simp [hbit, hdiv]
        simp only [h24, decide_false, Bool.not_false, Bool.true_and, hTag0, Bool.false_xor, hmGe11, ↓reduceIte]
        have hSub : (m - 11) / 8 = 0 := by dsimp only [m]; omega
        have hMod : (m - 11) % 8 < 8 := Nat.mod_lt _ (by decide)
        rw [hSub, getD_word64ToLeBytes_testBit _ hMod hr]
        congr 1; dsimp only [m, r]; omega
    · simp only [beq_eq_false_iff_ne.mpr hw1, Bool.false_eq_true, ↓reduceIte]
      by_cases hle : wordIdx ≤ src.length
      · have hmLt : m < 11 + 8 * src.length := by dsimp only [m]; omega
        have hmNe : m ≠ 11 + 8 * src.length := by omega
        have hmGe11 : ¬ (m < 11) := by dsimp only [m]; omega
        simp only [hle, ↓reduceIte, slabLin_eval_xor, slabLin_eval_shift, SlabShiftOp.eval,
          show (40 : UInt8).toNat = 40 by decide, show ¬ (40 ≥ 64) by decide,
          show (24 : UInt8).toNat = 24 by decide, show ¬ (24 ≥ 64) by decide,
          BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
          hbit, decide_true, Bool.true_and, hmLt, hmNe,
          show (0 : UInt8).toNat = 0 by decide, Nat.zero_testBit, Bool.xor_false,
          hMsgByte m hmLt, hmGe11, hGetSrc (wordIdx - 2) (by omega), hGetSrc (wordIdx - 1) (by omega)]
        by_cases h24 : bit < 24
        · simp only [h24, decide_true, Bool.not_true, Bool.false_and, Bool.xor_false]
          have hSub : (m - 11) / 8 = wordIdx - 2 := by dsimp only [m]; omega
          have hMod : (m - 11) % 8 < 8 := Nat.mod_lt _ (by decide)
          rw [hSub, getD_word64ToLeBytes_testBit _ hMod hr]
          congr 1; dsimp only [m, r]; omega
        · have hGe64 : 64 ≤ 40 + bit := by omega
          rw [getLsbD_ge_64 _ hGe64]
          simp only [h24, decide_false, Bool.not_false, Bool.true_and, Bool.false_xor]
          have hSub : (m - 11) / 8 = wordIdx - 1 := by dsimp only [m]; omega
          have hMod : (m - 11) % 8 < 8 := Nat.mod_lt _ (by decide)
          rw [hSub, getD_word64ToLeBytes_testBit _ hMod hr]
          congr 1; dsimp only [m, r]; omega
      · simp only [hle, ↓reduceIte]
        by_cases hLast : wordIdx = src.length + 1
        · subst hLast
          simp only [beq_self_eq_true, ↓reduceIte, slabLin_eval_xor, slabLin_eval_shift,
            slabLin_eval_const, SlabShiftOp.eval,
            show (40 : UInt8).toNat = 40 by decide, show ¬ (40 ≥ 64) by decide,
            BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
            hbit, decide_true, Bool.true_and, hGetSrc (src.length - 1) (by omega)]
          by_cases h24 : bit < 24
          · have hmLt : m < 11 + 8 * src.length := by dsimp only [m]; omega
            have hmNe : m ≠ 11 + 8 * src.length := by omega
            have hmGe11 : ¬ (m < 11) := by dsimp only [m]; omega
            simp only [h24, decide_true, Bool.not_true, Bool.false_and, Bool.xor_false, hmLt, ↓reduceIte, hmNe,
              show (0 : UInt8).toNat = 0 by decide, Nat.zero_testBit, hMsgByte m hmLt, hmGe11]
            have hSub : (m - 11) / 8 = src.length - 1 := by dsimp only [m]; omega
            have hMod : (m - 11) % 8 < 8 := Nat.mod_lt _ (by decide)
            rw [hSub, getD_word64ToLeBytes_testBit _ hMod hr]
            congr 1; dsimp only [m, r]; omega
          · have hGe64 : 64 ≤ 40 + bit := by omega
            rw [getLsbD_ge_64 _ hGe64]
            simp only [h24, decide_false, Bool.not_false, Bool.true_and, Bool.false_xor]
            have hmGe : ¬ (m < 11 + 8 * src.length) := by dsimp only [m]; omega
            simp only [hmGe, ↓reduceIte, show (0 : UInt8).toNat = 0 by decide, Nat.zero_testBit, Bool.false_xor]
            by_cases h32 : bit < 32
            · have hmEq : m = 11 + 8 * src.length := by dsimp only [m]; omega
              simp only [hmEq, ↓reduceIte, BitVec.getLsbD_ofNat, show bit - 24 < 64 by omega,
                decide_true, Bool.true_and]
              congr 1; dsimp only [r]; omega
            · have hmNe : m ≠ 11 + 8 * src.length := by dsimp only [m]; omega
              simp only [hmNe, ↓reduceIte, show (0 : UInt8).toNat = 0 by decide,
                BitVec.getLsbD_ofNat, show bit - 24 < 64 by omega, decide_true, Bool.true_and,
                Nat.testBit_eq_decide_div_mod_eq]
              have hdiv : domainMembraneV1.toNat / 2 ^ (bit - 24) = 0 :=
                Nat.div_eq_of_lt (Nat.lt_of_lt_of_le domainMembraneV1.toBitVec.isLt
                  (Nat.pow_le_pow_right (by decide) (by omega)))
              simp [hdiv]
        · simp only [beq_eq_false_iff_ne.mpr hLast, Bool.false_eq_true, ↓reduceIte, slabLin_eval_zero,
            BitVec.getLsbD_zero]
          have hmGe : ¬ (m < 11 + 8 * src.length) := by dsimp only [m]; omega
          have hmNe : m ≠ 11 + 8 * src.length := by dsimp only [m]; omega
          simp [hmGe, hmNe]

/-! ## 4. The builder and its word operations -/

/-- A circuit under construction: the next free word and the rows so far, last first. -/
structure SlabBuild where
  nextWord : Nat
  revAndRows : List SlabAndRow := []
  revMulRows : List SlabMul64Row := []
  revShoutReads : List ShoutReadRow := []
  deriving Repr

def SlabBuild.Sat (tables : List ShoutTableDecl) (st : SlabBuild) (w : Nat → BitVec 64) : Prop :=
  (∀ r ∈ st.revAndRows, r.Sat w) ∧
  (∀ r ∈ st.revMulRows, r.Sat w) ∧
  (∀ rd ∈ st.revShoutReads, rd.Sat tables w)

def SlabBuild.Bounded (numTables : Nat) (st : SlabBuild) : Prop :=
  (∀ r ∈ st.revAndRows, r.Bounded st.nextWord) ∧
  (∀ r ∈ st.revMulRows, r.Bounded st.nextWord) ∧
  (∀ rd ∈ st.revShoutReads, rd.Bounded st.nextWord numTables)

structure SlabStep (st1 st2 : SlabBuild) : Prop where
  le_next : st1.nextWord ≤ st2.nextWord
  sub_and : ∀ r ∈ st1.revAndRows, r ∈ st2.revAndRows
  sub_mul : ∀ r ∈ st1.revMulRows, r ∈ st2.revMulRows
  sub_shout : ∀ rd ∈ st1.revShoutReads, rd ∈ st2.revShoutReads

private theorem SlabStep.refl (st : SlabBuild) : SlabStep st st :=
  ⟨Nat.le_refl _, fun _ h => h, fun _ h => h, fun _ h => h⟩

private theorem SlabStep.trans {s1 s2 s3 : SlabBuild} (h12 : SlabStep s1 s2) (h23 : SlabStep s2 s3) :
    SlabStep s1 s3 :=
  ⟨Nat.le_trans h12.le_next h23.le_next,
   fun r hr => h23.sub_and r (h12.sub_and r hr),
   fun r hr => h23.sub_mul r (h12.sub_mul r hr),
   fun rd hrd => h23.sub_shout rd (h12.sub_shout rd hrd)⟩

private theorem SlabStep.sat {tables : List ShoutTableDecl} {s1 s2 : SlabBuild} (h : SlabStep s1 s2)
    {w : Nat → BitVec 64} (hsat : s2.Sat tables w) : s1.Sat tables w :=
  ⟨fun r hr => hsat.1 r (h.sub_and r hr),
   fun r hr => hsat.2.1 r (h.sub_mul r hr),
   fun rd hrd => hsat.2.2 rd (h.sub_shout rd hrd)⟩

private theorem slabBuild_sat_congr {tables : List ShoutTableDecl}
    (hPub : ∀ t ∈ tables, ∃ rows, t.source = .publicTable rows)
    {st : SlabBuild} (hb : st.Bounded tables.length)
    {w1 w2 : Nat → BitVec 64} (heq : ∀ k < st.nextWord, w1 k = w2 k) :
    st.Sat tables w2 ↔ st.Sat tables w1 := by
  exact ⟨fun hs => ⟨fun r hr => (slabAndRow_sat_congr (hb.1 r hr) heq).mpr (hs.1 r hr),
      fun r hr => (slabMul64Row_sat_congr (hb.2.1 r hr) heq).mpr (hs.2.1 r hr),
      fun rd hrd => (shoutReadRow_sat_congr_public hPub (hb.2.2 rd hrd) heq).mpr (hs.2.2 rd hrd)⟩,
    fun hs => ⟨fun r hr => (slabAndRow_sat_congr (hb.1 r hr) heq).mp (hs.1 r hr),
      fun r hr => (slabMul64Row_sat_congr (hb.2.1 r hr) heq).mp (hs.2.1 r hr),
      fun rd hrd => (shoutReadRow_sat_congr_public hPub (hb.2.2 rd hrd) heq).mp (hs.2.2 rd hrd)⟩⟩

private def pushAnd (row : SlabAndRow) (st : SlabBuild) : SlabBuild :=
  { st with revAndRows := row :: st.revAndRows }

private def pushMul (row : SlabMul64Row) (st : SlabBuild) : SlabBuild :=
  { st with revMulRows := row :: st.revMulRows }

private def pushShout (rd : ShoutReadRow) (st : SlabBuild) : SlabBuild :=
  { st with revShoutReads := rd :: st.revShoutReads }

private theorem pushAnd_step (row : SlabAndRow) (st : SlabBuild) : SlabStep st (pushAnd row st) :=
  ⟨Nat.le_refl _, fun _ h => List.mem_cons_of_mem _ h, fun _ h => h, fun _ h => h⟩

private theorem pushAnd_bounded {nt : Nat} {row : SlabAndRow} {st : SlabBuild}
    (hb : st.Bounded nt) (hr : row.Bounded st.nextWord) : (pushAnd row st).Bounded nt :=
  ⟨fun r h => by rcases List.mem_cons.mp h with rfl | hm; exact hr; exact hb.1 r hm, hb.2.1, hb.2.2⟩

private theorem alloc_bounded {nt : Nat} {st : SlabBuild} (hb : st.Bounded nt) (k : Nat) :
    ({ st with nextWord := st.nextWord + k } : SlabBuild).Bounded nt :=
  ⟨fun r hr => slabAndRow_bounded_mono (by dsimp only; omega) (hb.1 r hr),
   fun r hr => slabMul64Row_bounded_mono (by dsimp only; omega) (hb.2.1 r hr),
   fun rd hrd => shoutReadRow_bounded_mono (by dsimp only; omega) (hb.2.2 rd hrd)⟩

private def emitConst (c : BitVec 64) (st : SlabBuild) : Nat × SlabBuild :=
  let out := st.nextWord
  let st1 := { st with nextWord := out + 1 }
  (out, pushAnd (SlabAndRow.eqLin (SlabLin.word out) (SlabLin.const c)) st1)

private def shiftLinId (lin : SlabLin) (op : SlabShiftOp) : SlabLin :=
  ⟨op.eval lin.constWord, lin.terms.map fun (idx, _) => (idx, op)⟩

private theorem shiftLinId_sll1_eval (lin : SlabLin) (hId : ∀ t ∈ lin.terms, t.2 = .id)
    (w : Nat → BitVec 64) :
    (shiftLinId lin (.sll 1)).eval w = (lin.eval w) <<< 1 := by
  have hSll1 : ∀ v : BitVec 64, (SlabShiftOp.sll 1).eval v = v <<< 1 := fun _ => by simp [SlabShiftOp.eval]
  have hIdEv : ∀ v : BitVec 64, SlabShiftOp.id.eval v = v := fun _ => rfl
  unfold shiftLinId SlabLin.eval
  suffices ∀ (ts : List (Nat × SlabShiftOp)) (acc : BitVec 64),
      (∀ t ∈ ts, t.2 = .id) →
      (ts.map fun (idx, _) => (idx, SlabShiftOp.sll 1)).foldl (fun a t => a ^^^ t.2.eval (w t.1)) (acc <<< 1) =
        (ts.foldl (fun a t => a ^^^ t.2.eval (w t.1)) acc) <<< 1 by
    simpa [hSll1] using this lin.terms lin.constWord hId
  intro ts
  induction ts with
  | nil => intro _ _; rfl
  | cons t ts ih =>
    intro acc hts
    simp only [List.map_cons, List.foldl_cons, hts t List.mem_cons_self, hSll1, hIdEv]
    rw [← BitVec.shiftLeft_xor_distrib]
    exact ih _ (fun u hu => hts u (List.mem_cons_of_mem t hu))

private theorem shiftLinId_bounded {n : Nat} {lin : SlabLin} (hb : lin.Bounded n) (op : SlabShiftOp) :
    (shiftLinId lin op).Bounded n := by
  intro t ht; rcases List.mem_map.mp ht with ⟨u, hu, rfl⟩; exact hb u hu

private def emitAdd64Lin (x y : SlabLin) (st : SlabBuild) : Nat × SlabBuild :=
  let s := st.nextWord
  let st1 := { st with nextWord := s + 1 }
  let sw := SlabLin.word s
  let xys := (x.xor y).xor sw
  let row : SlabAndRow :=
    ⟨shiftLinId (y.xor sw) (.sll 1),
     shiftLinId (x.xor sw) (.sll 1),
     (shiftLinId xys (.sll 1)).xor xys⟩
  (s, pushAnd row st1)

private def emitAdd64 (a b : Nat) (st : SlabBuild) : Nat × SlabBuild :=
  emitAdd64Lin (SlabLin.word a) (SlabLin.word b) st

private def emitAdd64Const (a : Nat) (k : BitVec 64) (st : SlabBuild) : Nat × SlabBuild :=
  emitAdd64Lin (SlabLin.word a) (SlabLin.const k) st

/-- `dst = a - b`, stated as the addition `a = dst + b`; one row. -/
private def emitSub64 (a b : Nat) (st : SlabBuild) : Nat × SlabBuild :=
  let dst := st.nextWord
  let st1 := { st with nextWord := dst + 1 }
  let x := SlabLin.word dst
  let y := SlabLin.word b
  let s := SlabLin.word a
  let xys := (x.xor y).xor s
  let row : SlabAndRow :=
    ⟨shiftLinId (y.xor s) (.sll 1),
     shiftLinId (x.xor s) (.sll 1),
     (shiftLinId xys (.sll 1)).xor xys⟩
  (dst, pushAnd row st1)

private def emitMul64 (a b : Nat) (st : SlabBuild) : Nat × SlabBuild :=
  let lo := st.nextWord
  let hi := st.nextWord + 1
  let st1 := { st with nextWord := st.nextWord + 2 }
  let row : SlabMul64Row := ⟨SlabLin.word a, SlabLin.word b, SlabLin.word lo, SlabLin.word hi⟩
  (lo, pushMul row st1)

private def emitAnd64 (a b : Nat) (st : SlabBuild) : Nat × SlabBuild :=
  let out := st.nextWord
  let st1 := { st with nextWord := out + 1 }
  (out, pushAnd ⟨SlabLin.word a, SlabLin.word b, SlabLin.word out⟩ st1)

private def emitOr64 (a b : Nat) (st : SlabBuild) : Nat × SlabBuild :=
  let out := st.nextWord
  let st1 := { st with nextWord := out + 1 }
  let c := ((SlabLin.word out).xor (SlabLin.word a)).xor (SlabLin.word b)
  (out, pushAnd ⟨SlabLin.word a, SlabLin.word b, c⟩ st1)

private def emitXor64 (a b : Nat) (st : SlabBuild) : Nat × SlabBuild :=
  let out := st.nextWord
  let st1 := { st with nextWord := out + 1 }
  (out, pushAnd (SlabAndRow.eqLin (SlabLin.word out) ((SlabLin.word a).xor (SlabLin.word b))) st1)

private def emitShift64 (op : WordLcnfShiftOp) (a amt : Nat) (st : SlabBuild) : Nat × SlabBuild :=
  let out := st.nextWord
  let st1 := { st with nextWord := out + 1 }
  let s := UInt8.ofNat (amt % 64)
  let sop : SlabShiftOp := match op with
    | .shl64 => .sll s
    | .lsr64 => .srl s
  (out, pushAnd (SlabAndRow.eqLin (SlabLin.word out) (SlabLin.shift a sop)) st1)

private def emitLtu64Lin (x y : SlabLin) (st : SlabBuild) : Nat × SlabBuild :=
  let c := st.nextWord
  let res := st.nextWord + 1
  let st1 := { st with nextWord := st.nextWord + 2 }
  let cs1 := SlabLin.shift c (.sll 1)
  let r1 : SlabAndRow := ⟨x.xor y, y.xor cs1, cs1.xor (SlabLin.word c)⟩
  let r2 : SlabAndRow := SlabAndRow.eqLin (SlabLin.word res) (SlabLin.shift c (.srl 63))
  (res, pushAnd r2 (pushAnd r1 st1))

private def emitLtu64 (a b : Nat) (st : SlabBuild) : Nat × SlabBuild :=
  emitLtu64Lin (SlabLin.word a) (SlabLin.word b) st

private def emitLtu64Const (a : Nat) (k : BitVec 64) (st : SlabBuild) : Nat × SlabBuild :=
  emitLtu64Lin (SlabLin.word a) (SlabLin.const k) st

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

private def emitNonzeroBitAndMask (cond : Nat) (st : SlabBuild) : Nat × Nat × SlabBuild :=
  let c := st.nextWord
  let nzBit := st.nextWord + 1
  let nzMask := st.nextWord + 2
  let st1 := { st with nextWord := st.nextWord + 3 }
  let z := SlabLin.word cond
  let cs1 := SlabLin.shift c (.sll 1)
  let r1 : SlabAndRow := ⟨z, z.xor cs1, cs1.xor (SlabLin.word c)⟩
  let r2 : SlabAndRow := SlabAndRow.eqLin (SlabLin.word nzBit) (SlabLin.shift c (.srl 63))
  let r3 : SlabAndRow := SlabAndRow.eqLin (SlabLin.word nzMask) (SlabLin.shift c (.sar 63))
  (nzBit, nzMask, pushAnd r3 (pushAnd r2 (pushAnd r1 st1)))

/-- All ones if `bit` is 1 and zero if it is 0, stated as `0 = dst + bit`; one row. -/
private def emitBit0ToMask (bit : Nat) (st : SlabBuild) : Nat × SlabBuild :=
  let dst := st.nextWord
  let st1 := { st with nextWord := dst + 1 }
  let x := SlabLin.word dst
  let y := SlabLin.word bit
  let xys := x.xor y
  let row : SlabAndRow :=
    ⟨shiftLinId y (.sll 1),
     shiftLinId x (.sll 1),
     (shiftLinId xys (.sll 1)).xor xys⟩
  (dst, pushAnd row st1)

private def emitMux (mask ifOne ifZero : Nat) (st : SlabBuild) : Nat × SlabBuild :=
  let out := st.nextWord
  let st1 := { st with nextWord := out + 1 }
  let row : SlabAndRow :=
    ⟨SlabLin.word mask,
     (SlabLin.word ifOne).xor (SlabLin.word ifZero),
     (SlabLin.word out).xor (SlabLin.word ifZero)⟩
  (out, pushAnd row st1)

private def emitNotBit (src : Nat) (st : SlabBuild) : Nat × SlabBuild :=
  let out := st.nextWord
  let st1 := { st with nextWord := out + 1 }
  (out, pushAnd (SlabAndRow.eqLin (SlabLin.word out) ((SlabLin.word src).xor (SlabLin.const 1#64))) st1)

private def emitAndNotBit (a b : Nat) (st : SlabBuild) : Nat × SlabBuild :=
  let out := st.nextWord
  let st1 := { st with nextWord := out + 1 }
  (out, pushAnd ⟨SlabLin.word a, (SlabLin.word b).xor (SlabLin.const 1#64), SlabLin.word out⟩ st1)

private def emitMaskLow16 (src : Nat) (st : SlabBuild) : Nat × SlabBuild :=
  let out := st.nextWord
  let st1 := { st with nextWord := out + 1 }
  (out, pushAnd ⟨SlabLin.word src, SlabLin.const 0xFFFF#64, SlabLin.word out⟩ st1)

/-! ### What each operation forces, and that it can be satisfied -/

private theorem emitConst_spec {tables : List ShoutTableDecl}
    (hPub : ∀ t ∈ tables, ∃ rows, t.source = .publicTable rows)
    (c : BitVec 64) (st : SlabBuild) (hb : st.Bounded tables.length) :
    let (out, st') := emitConst c st
    SlabStep st st' ∧ st'.Bounded tables.length ∧ out < st'.nextWord ∧
    (∀ w, st'.Sat tables w → w out = c) ∧
    (∀ w, st.Sat tables w → ∃ w', (∀ k < st.nextWord, w' k = w k) ∧ st'.Sat tables w') := by
  dsimp only [emitConst]
  refine ⟨⟨by simp [pushAnd], fun _ h => List.mem_cons_of_mem _ h, fun _ h => h, fun _ h => h⟩,
    pushAnd_bounded (alloc_bounded hb 1) (slabAndRow_bounded_eqLin (slabLin_bounded_word (by dsimp only; omega)) (slabLin_bounded_const _ _)),
    by simp [pushAnd], ?_, ?_⟩
  · intro w hsat
    have hr := hsat.1 _ List.mem_cons_self
    rw [slabAndRow_sat_eqLin_iff] at hr
    simpa using hr
  · intro w hsat
    let w' := setW w st.nextWord c
    have hEq : ∀ k < st.nextWord, w' k = w k := fun k hk => setW_lt w c hk
    have hOld := (slabBuild_sat_congr hPub hb hEq).mp hsat
    refine ⟨w', hEq, ?_, hOld.2.1, hOld.2.2⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hm
    · rw [slabAndRow_sat_eqLin_iff]; simp [w', setW_self]
    · exact hOld.1 r hm

private theorem emitAdd64Lin_spec {tables : List ShoutTableDecl} {st : SlabBuild}
    (hPub : ∀ t ∈ tables, ∃ rows, t.source = .publicTable rows)
    (x y : SlabLin) (hx : x.Bounded st.nextWord) (hy : y.Bounded st.nextWord)
    (hxId : ∀ t ∈ x.terms, t.2 = .id) (hyId : ∀ t ∈ y.terms, t.2 = .id)
    (hb : st.Bounded tables.length) :
    let (out, st') := emitAdd64Lin x y st
    SlabStep st st' ∧ st'.Bounded tables.length ∧ out < st'.nextWord ∧
    (∀ w, st'.Sat tables w → w out = x.eval w + y.eval w) ∧
    (∀ w, st.Sat tables w → ∃ w', (∀ k < st.nextWord, w' k = w k) ∧ st'.Sat tables w') := by
  dsimp only [emitAdd64Lin]
  have hx1 : x.Bounded (st.nextWord + 1) := slabLin_bounded_mono (by omega) hx
  have hy1 : y.Bounded (st.nextWord + 1) := slabLin_bounded_mono (by omega) hy
  have hs1 : (SlabLin.word st.nextWord).Bounded (st.nextWord + 1) := slabLin_bounded_word (by omega)
  have hRowB : (SlabAndRow.mk (shiftLinId (y.xor (SlabLin.word st.nextWord)) (.sll 1))
      (shiftLinId (x.xor (SlabLin.word st.nextWord)) (.sll 1))
      ((shiftLinId ((x.xor y).xor (SlabLin.word st.nextWord)) (.sll 1)).xor
        ((x.xor y).xor (SlabLin.word st.nextWord)))).Bounded (st.nextWord + 1) :=
    ⟨shiftLinId_bounded (slabLin_bounded_xor hy1 hs1) _,
     shiftLinId_bounded (slabLin_bounded_xor hx1 hs1) _,
     slabLin_bounded_xor (shiftLinId_bounded (slabLin_bounded_xor (slabLin_bounded_xor hx1 hy1) hs1) _)
       (slabLin_bounded_xor (slabLin_bounded_xor hx1 hy1) hs1)⟩
  have hIdYS : ∀ t ∈ (y.xor (SlabLin.word st.nextWord)).terms, t.2 = .id := by
    intro t ht; simp only [SlabLin.xor, List.mem_append, SlabLin.word, List.mem_singleton] at ht
    rcases ht with ht | rfl; exact hyId t ht; rfl
  have hIdXS : ∀ t ∈ (x.xor (SlabLin.word st.nextWord)).terms, t.2 = .id := by
    intro t ht; simp only [SlabLin.xor, List.mem_append, SlabLin.word, List.mem_singleton] at ht
    rcases ht with ht | rfl; exact hxId t ht; rfl
  have hIdXYS : ∀ t ∈ ((x.xor y).xor (SlabLin.word st.nextWord)).terms, t.2 = .id := by
    intro t ht; simp only [SlabLin.xor, List.mem_append, SlabLin.word, List.mem_singleton] at ht
    rcases ht with (ht | ht) | rfl; exact hxId t ht; exact hyId t ht; rfl
  refine ⟨⟨by simp [pushAnd], fun _ h => List.mem_cons_of_mem _ h, fun _ h => h, fun _ h => h⟩,
    pushAnd_bounded (alloc_bounded hb 1) hRowB, by simp [pushAnd], ?_, ?_⟩
  · intro w hsat
    have hr := hsat.1 _ List.mem_cons_self
    dsimp only [SlabAndRow.Sat] at hr
    simp only [shiftLinId_sll1_eval _ hIdYS, shiftLinId_sll1_eval _ hIdXS, slabLin_eval_xor,
      shiftLinId_sll1_eval _ hIdXYS, slabLin_eval_word] at hr
    rw [← BitVec.xor_assoc] at hr
    exact add64_sound hr
  · intro w hsat
    let w' := setW w st.nextWord (x.eval w + y.eval w)
    have hEq : ∀ k < st.nextWord, w' k = w k := fun k hk => setW_lt w _ hk
    have hOld := (slabBuild_sat_congr hPub hb hEq).mp hsat
    refine ⟨w', hEq, ?_, hOld.2.1, hOld.2.2⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hm
    · dsimp only [SlabAndRow.Sat]
      simp only [shiftLinId_sll1_eval _ hIdYS, shiftLinId_sll1_eval _ hIdXS, slabLin_eval_xor,
        shiftLinId_sll1_eval _ hIdXYS, slabLin_eval_word,
        slabLin_eval_congr hx hEq, slabLin_eval_congr hy hEq]
      rw [← BitVec.xor_assoc]
      rw [show w' st.nextWord = x.eval w + y.eval w from setW_self _ _ _]
      exact add64_complete (x.eval w) (y.eval w)
    · exact hOld.1 r hm

private theorem emitSub64_spec {tables : List ShoutTableDecl} {st : SlabBuild}
    (hPub : ∀ t ∈ tables, ∃ rows, t.source = .publicTable rows)
    {a b : Nat} (ha : a < st.nextWord) (hb_idx : b < st.nextWord)
    (hb : st.Bounded tables.length) :
    let (out, st') := emitSub64 a b st
    SlabStep st st' ∧ st'.Bounded tables.length ∧ out < st'.nextWord ∧
    (∀ w, st'.Sat tables w → w out = w a - w b) ∧
    (∀ w, st.Sat tables w → ∃ w', (∀ k < st.nextWord, w' k = w k) ∧ st'.Sat tables w') := by
  dsimp only [emitSub64]
  have ha1 : (SlabLin.word a).Bounded (st.nextWord + 1) := slabLin_bounded_word (by omega)
  have hb1 : (SlabLin.word b).Bounded (st.nextWord + 1) := slabLin_bounded_word (by omega)
  have hd1 : (SlabLin.word st.nextWord).Bounded (st.nextWord + 1) := slabLin_bounded_word (by omega)
  have hRowB : (SlabAndRow.mk (shiftLinId ((SlabLin.word b).xor (SlabLin.word a)) (.sll 1))
      (shiftLinId ((SlabLin.word st.nextWord).xor (SlabLin.word a)) (.sll 1))
      ((shiftLinId (((SlabLin.word st.nextWord).xor (SlabLin.word b)).xor (SlabLin.word a)) (.sll 1)).xor
        (((SlabLin.word st.nextWord).xor (SlabLin.word b)).xor (SlabLin.word a)))).Bounded (st.nextWord + 1) :=
    ⟨shiftLinId_bounded (slabLin_bounded_xor hb1 ha1) _,
     shiftLinId_bounded (slabLin_bounded_xor hd1 ha1) _,
     slabLin_bounded_xor (shiftLinId_bounded (slabLin_bounded_xor (slabLin_bounded_xor hd1 hb1) ha1) _)
       (slabLin_bounded_xor (slabLin_bounded_xor hd1 hb1) ha1)⟩
  have hIdBA : ∀ t ∈ ((SlabLin.word b).xor (SlabLin.word a)).terms, t.2 = .id := by
    intro t ht; simp [SlabLin.xor, SlabLin.word] at ht; rcases ht with rfl | rfl <;> rfl
  have hIdDA : ∀ t ∈ ((SlabLin.word st.nextWord).xor (SlabLin.word a)).terms, t.2 = .id := by
    intro t ht; simp [SlabLin.xor, SlabLin.word] at ht; rcases ht with rfl | rfl <;> rfl
  have hIdDBA : ∀ t ∈ (((SlabLin.word st.nextWord).xor (SlabLin.word b)).xor (SlabLin.word a)).terms, t.2 = .id := by
    intro t ht; simp only [SlabLin.xor, SlabLin.word, List.mem_append, List.mem_singleton] at ht
    rcases ht with (rfl | rfl) | rfl <;> rfl
  refine ⟨⟨by simp [pushAnd], fun _ h => List.mem_cons_of_mem _ h, fun _ h => h, fun _ h => h⟩,
    pushAnd_bounded (alloc_bounded hb 1) hRowB, by simp [pushAnd], ?_, ?_⟩
  · intro w hsat
    have hr := hsat.1 _ List.mem_cons_self
    dsimp only [SlabAndRow.Sat] at hr
    simp only [shiftLinId_sll1_eval _ hIdBA, shiftLinId_sll1_eval _ hIdDA, slabLin_eval_xor,
      shiftLinId_sll1_eval _ hIdDBA, slabLin_eval_word] at hr
    rw [← BitVec.xor_assoc] at hr
    exact bv_sub_of_add (add64_sound hr)
  · intro w hsat
    let w' := setW w st.nextWord (w a - w b)
    have hEq : ∀ k < st.nextWord, w' k = w k := fun k hk => setW_lt w _ hk
    have hOld := (slabBuild_sat_congr hPub hb hEq).mp hsat
    refine ⟨w', hEq, ?_, hOld.2.1, hOld.2.2⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hm
    · dsimp only [SlabAndRow.Sat]
      simp only [shiftLinId_sll1_eval _ hIdBA, shiftLinId_sll1_eval _ hIdDA, slabLin_eval_xor,
        shiftLinId_sll1_eval _ hIdDBA, slabLin_eval_word, hEq a ha, hEq b hb_idx]
      rw [← BitVec.xor_assoc]
      have hSum : (w a - w b) + w b = w a := by
        apply BitVec.eq_of_toNat_eq
        have ha' := (w a).isLt; have hb' := (w b).isLt
        simp [BitVec.toNat_add]; omega
      have hc := add64_complete (w a - w b) (w b)
      rw [hSum] at hc
      rw [show w' st.nextWord = w a - w b from setW_self _ _ _]
      exact hc
    · exact hOld.1 r hm

private theorem emitMul64_spec {tables : List ShoutTableDecl} {st : SlabBuild}
    (hPub : ∀ t ∈ tables, ∃ rows, t.source = .publicTable rows)
    {a b : Nat} (ha : a < st.nextWord) (hb_idx : b < st.nextWord)
    (hb : st.Bounded tables.length) :
    let (out, st') := emitMul64 a b st
    SlabStep st st' ∧ st'.Bounded tables.length ∧ out < st'.nextWord ∧
    (∀ w, st'.Sat tables w → w out = w a * w b) ∧
    (∀ w, st.Sat tables w → ∃ w', (∀ k < st.nextWord, w' k = w k) ∧ st'.Sat tables w') := by
  dsimp only [emitMul64]
  have hRowB : (SlabMul64Row.mk (SlabLin.word a) (SlabLin.word b)
      (SlabLin.word st.nextWord) (SlabLin.word (st.nextWord + 1))).Bounded (st.nextWord + 2) :=
    ⟨slabLin_bounded_word (by omega), slabLin_bounded_word (by omega),
     slabLin_bounded_word (by omega), slabLin_bounded_word (by omega)⟩
  have hBnd : (pushMul ⟨SlabLin.word a, SlabLin.word b, SlabLin.word st.nextWord,
      SlabLin.word (st.nextWord + 1)⟩ { st with nextWord := st.nextWord + 2 }).Bounded tables.length := by
    have hb2 := alloc_bounded hb 2
    refine ⟨hb2.1, fun r hr => ?_, hb2.2.2⟩
    rcases List.mem_cons.mp hr with rfl | hm
    · exact hRowB
    · exact hb2.2.1 r hm
  refine ⟨⟨by simp [pushMul], fun _ h => h, fun _ h => List.mem_cons_of_mem _ h, fun _ h => h⟩,
    hBnd, by simp [pushMul], ?_, ?_⟩
  · intro w hsat
    have hr := hsat.2.1 _ List.mem_cons_self
    simp only [SlabMul64Row.Sat, slabLin_eval_word] at hr
    exact bv_mul_sound hr
  · intro w hsat
    let hiVal := BitVec.ofNat 64 ((w a).toNat * (w b).toNat / 2 ^ 64)
    let w' := setW (setW w st.nextWord (w a * w b)) (st.nextWord + 1) hiVal
    have hEq : ∀ k < st.nextWord, w' k = w k := fun k hk => by
      dsimp only [w']; rw [setW_lt _ _ (by omega), setW_lt _ _ hk]
    have hOld := (slabBuild_sat_congr hPub hb hEq).mp hsat
    refine ⟨w', hEq, hOld.1, ?_, hOld.2.2⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hm
    · simp only [SlabMul64Row.Sat, slabLin_eval_word, hEq a ha, hEq b hb_idx]
      have hLo : w' st.nextWord = w a * w b := by
        dsimp only [w']; rw [setW_lt _ _ (by omega), setW_self]
      have hHi : w' (st.nextWord + 1) = hiVal := setW_self _ _ _
      rw [hLo, hHi]
      exact bv_mul_complete (w a) (w b)
    · exact hOld.2.1 r hm

private theorem emitAnd64_spec {tables : List ShoutTableDecl} {st : SlabBuild}
    (hPub : ∀ t ∈ tables, ∃ rows, t.source = .publicTable rows)
    {a b : Nat} (ha : a < st.nextWord) (hb_idx : b < st.nextWord)
    (hb : st.Bounded tables.length) :
    let (out, st') := emitAnd64 a b st
    SlabStep st st' ∧ st'.Bounded tables.length ∧ out < st'.nextWord ∧
    (∀ w, st'.Sat tables w → w out = (w a &&& w b)) ∧
    (∀ w, st.Sat tables w → ∃ w', (∀ k < st.nextWord, w' k = w k) ∧ st'.Sat tables w') := by
  dsimp only [emitAnd64]
  refine ⟨⟨by simp [pushAnd], fun _ h => List.mem_cons_of_mem _ h, fun _ h => h, fun _ h => h⟩,
    pushAnd_bounded (alloc_bounded hb 1)
      ⟨slabLin_bounded_word (by dsimp only; omega), slabLin_bounded_word (by dsimp only; omega),
       slabLin_bounded_word (by dsimp only; omega)⟩,
    by simp [pushAnd], ?_, ?_⟩
  · intro w hsat
    have hr := hsat.1 _ List.mem_cons_self
    rw [slabAndRow_sat_iff] at hr; simpa using hr.symm
  · intro w hsat
    let w' := setW w st.nextWord (w a &&& w b)
    have hEq : ∀ k < st.nextWord, w' k = w k := fun k hk => setW_lt w _ hk
    have hOld := (slabBuild_sat_congr hPub hb hEq).mp hsat
    refine ⟨w', hEq, ?_, hOld.2.1, hOld.2.2⟩
    intro r hr; rcases List.mem_cons.mp hr with rfl | hm
    · rw [slabAndRow_sat_iff]; simp [w', hEq a ha, hEq b hb_idx, setW_self]
    · exact hOld.1 r hm

private theorem emitOr64_spec {tables : List ShoutTableDecl} {st : SlabBuild}
    (hPub : ∀ t ∈ tables, ∃ rows, t.source = .publicTable rows)
    {a b : Nat} (ha : a < st.nextWord) (hb_idx : b < st.nextWord)
    (hb : st.Bounded tables.length) :
    let (out, st') := emitOr64 a b st
    SlabStep st st' ∧ st'.Bounded tables.length ∧ out < st'.nextWord ∧
    (∀ w, st'.Sat tables w → w out = (w a ||| w b)) ∧
    (∀ w, st.Sat tables w → ∃ w', (∀ k < st.nextWord, w' k = w k) ∧ st'.Sat tables w') := by
  dsimp only [emitOr64]
  refine ⟨⟨by simp [pushAnd], fun _ h => List.mem_cons_of_mem _ h, fun _ h => h, fun _ h => h⟩,
    pushAnd_bounded (alloc_bounded hb 1)
      ⟨slabLin_bounded_word (by dsimp only; omega), slabLin_bounded_word (by dsimp only; omega),
       slabLin_bounded_xor (slabLin_bounded_xor (slabLin_bounded_word (by dsimp only; omega))
         (slabLin_bounded_word (by dsimp only; omega))) (slabLin_bounded_word (by dsimp only; omega))⟩,
    by simp [pushAnd], ?_, ?_⟩
  · intro w hsat
    have hr := hsat.1 _ List.mem_cons_self
    dsimp only [SlabAndRow.Sat] at hr
    rw [slabLin_eval_xor, slabLin_eval_xor, slabLin_eval_word, slabLin_eval_word, slabLin_eval_word] at hr
    exact bv_or_from_and _ _ _ hr
  · intro w hsat
    let w' := setW w st.nextWord (w a ||| w b)
    have hEq : ∀ k < st.nextWord, w' k = w k := fun k hk => setW_lt w _ hk
    have hOld := (slabBuild_sat_congr hPub hb hEq).mp hsat
    refine ⟨w', hEq, ?_, hOld.2.1, hOld.2.2⟩
    intro r hr; rcases List.mem_cons.mp hr with rfl | hm
    · dsimp only [SlabAndRow.Sat]
      rw [slabLin_eval_xor, slabLin_eval_xor, slabLin_eval_word, slabLin_eval_word, slabLin_eval_word,
        hEq a ha, hEq b hb_idx]
      simpa [w', setW_self] using bv_or_and_eq (w a) (w b)
    · exact hOld.1 r hm

private theorem emitXor64_spec {tables : List ShoutTableDecl} {st : SlabBuild}
    (hPub : ∀ t ∈ tables, ∃ rows, t.source = .publicTable rows)
    {a b : Nat} (ha : a < st.nextWord) (hb_idx : b < st.nextWord)
    (hb : st.Bounded tables.length) :
    let (out, st') := emitXor64 a b st
    SlabStep st st' ∧ st'.Bounded tables.length ∧ out < st'.nextWord ∧
    (∀ w, st'.Sat tables w → w out = (w a ^^^ w b)) ∧
    (∀ w, st.Sat tables w → ∃ w', (∀ k < st.nextWord, w' k = w k) ∧ st'.Sat tables w') := by
  dsimp only [emitXor64]
  refine ⟨⟨by simp [pushAnd], fun _ h => List.mem_cons_of_mem _ h, fun _ h => h, fun _ h => h⟩,
    pushAnd_bounded (alloc_bounded hb 1)
      (slabAndRow_bounded_eqLin (slabLin_bounded_word (by dsimp only; omega))
        (slabLin_bounded_xor (slabLin_bounded_word (by dsimp only; omega)) (slabLin_bounded_word (by dsimp only; omega)))),
    by simp [pushAnd], ?_, ?_⟩
  · intro w hsat
    have hr := hsat.1 _ List.mem_cons_self
    rw [slabAndRow_sat_eqLin_iff, slabLin_eval_xor, slabLin_eval_word, slabLin_eval_word, slabLin_eval_word] at hr
    exact hr
  · intro w hsat
    let w' := setW w st.nextWord (w a ^^^ w b)
    have hEq : ∀ k < st.nextWord, w' k = w k := fun k hk => setW_lt w _ hk
    have hOld := (slabBuild_sat_congr hPub hb hEq).mp hsat
    refine ⟨w', hEq, ?_, hOld.2.1, hOld.2.2⟩
    intro r hr; rcases List.mem_cons.mp hr with rfl | hm
    · rw [slabAndRow_sat_eqLin_iff, slabLin_eval_xor, slabLin_eval_word, slabLin_eval_word,
        slabLin_eval_word, hEq a ha, hEq b hb_idx]; simp [w', setW_self]
    · exact hOld.1 r hm

private theorem emitShift64_spec {tables : List ShoutTableDecl} {st : SlabBuild}
    (hPub : ∀ t ∈ tables, ∃ rows, t.source = .publicTable rows)
    (op : WordLcnfShiftOp) {a : Nat} (ha : a < st.nextWord) (amt : Nat)
    (hb : st.Bounded tables.length) :
    let (out, st') := emitShift64 op a amt st
    SlabStep st st' ∧ st'.Bounded tables.length ∧ out < st'.nextWord ∧
    (∀ w, st'.Sat tables w → w out = op.eval (w a) amt) ∧
    (∀ w, st.Sat tables w → ∃ w', (∀ k < st.nextWord, w' k = w k) ∧ st'.Sat tables w') := by
  dsimp only [emitShift64]
  have hlt64 : amt % 64 < 64 := Nat.mod_lt amt (by decide)
  have hU8 : (UInt8.ofNat (amt % 64)).toNat = amt % 64 := by
    rw [uint8_toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hOpEval : ∀ x : Word64,
      (match op with | .shl64 => SlabShiftOp.sll (UInt8.ofNat (amt % 64))
                     | .lsr64 => SlabShiftOp.srl (UInt8.ofNat (amt % 64))).eval x = op.eval x amt := by
    intro x; cases op <;> simp [SlabShiftOp.eval, WordLcnfShiftOp.eval, hU8, show ¬ (amt % 64 ≥ 64) by omega]
  refine ⟨⟨by simp [pushAnd], fun _ h => List.mem_cons_of_mem _ h, fun _ h => h, fun _ h => h⟩,
    pushAnd_bounded (alloc_bounded hb 1)
      (slabAndRow_bounded_eqLin (slabLin_bounded_word (by dsimp only; omega)) (slabLin_bounded_shift _ (by dsimp only; omega))),
    by simp [pushAnd], ?_, ?_⟩
  · intro w hsat
    have hr := hsat.1 _ List.mem_cons_self
    rw [slabAndRow_sat_eqLin_iff, slabLin_eval_word, slabLin_eval_shift, hOpEval] at hr
    exact hr
  · intro w hsat
    let w' := setW w st.nextWord (op.eval (w a) amt)
    have hEq : ∀ k < st.nextWord, w' k = w k := fun k hk => setW_lt w _ hk
    have hOld := (slabBuild_sat_congr hPub hb hEq).mp hsat
    refine ⟨w', hEq, ?_, hOld.2.1, hOld.2.2⟩
    intro r hr; rcases List.mem_cons.mp hr with rfl | hm
    · rw [slabAndRow_sat_eqLin_iff, slabLin_eval_word, slabLin_eval_shift, hEq a ha, hOpEval]
      simp [w', setW_self]
    · exact hOld.1 r hm

private theorem emitLtu64Lin_spec {tables : List ShoutTableDecl} {st : SlabBuild}
    (hPub : ∀ t ∈ tables, ∃ rows, t.source = .publicTable rows)
    (x y : SlabLin) (hx : x.Bounded st.nextWord) (hy : y.Bounded st.nextWord)
    (hb : st.Bounded tables.length) :
    let (out, st') := emitLtu64Lin x y st
    SlabStep st st' ∧ st'.Bounded tables.length ∧ out < st'.nextWord ∧
    (∀ w, st'.Sat tables w → w out = if (x.eval w).ult (y.eval w) then 1#64 else 0#64) ∧
    (∀ w, st.Sat tables w → ∃ w', (∀ k < st.nextWord, w' k = w k) ∧ st'.Sat tables w') := by
  dsimp only [emitLtu64Lin]
  have hx2 := slabLin_bounded_mono (by omega : st.nextWord ≤ st.nextWord + 2) hx
  have hy2 := slabLin_bounded_mono (by omega : st.nextWord ≤ st.nextWord + 2) hy
  have hc2 : (SlabLin.word st.nextWord).Bounded (st.nextWord + 2) := slabLin_bounded_word (by omega)
  have hcs2 : (SlabLin.shift st.nextWord (.sll 1)).Bounded (st.nextWord + 2) := slabLin_bounded_shift _ (by omega)
  have hr1B : (SlabAndRow.mk (x.xor y) (y.xor (SlabLin.shift st.nextWord (.sll 1)))
      ((SlabLin.shift st.nextWord (.sll 1)).xor (SlabLin.word st.nextWord))).Bounded (st.nextWord + 2) :=
    ⟨slabLin_bounded_xor hx2 hy2, slabLin_bounded_xor hy2 hcs2, slabLin_bounded_xor hcs2 hc2⟩
  have hr2B : (SlabAndRow.eqLin (SlabLin.word (st.nextWord + 1))
      (SlabLin.shift st.nextWord (.srl 63))).Bounded (st.nextWord + 2) :=
    slabAndRow_bounded_eqLin (slabLin_bounded_word (by omega)) (slabLin_bounded_shift _ (by omega))
  refine ⟨⟨by simp [pushAnd],
      fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h), fun _ h => h, fun _ h => h⟩,
    pushAnd_bounded (pushAnd_bounded (alloc_bounded hb 2) hr1B) hr2B, by simp [pushAnd], ?_, ?_⟩
  · intro w hsat
    have hr2 := hsat.1 _ List.mem_cons_self
    have hr1 := hsat.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [slabAndRow_sat_eqLin_iff, slabLin_eval_word, slabLin_eval_shift] at hr2
    simp only [SlabShiftOp.eval, show (63 : UInt8).toNat = 63 by decide,
      show ¬ (63 ≥ 64) by decide, ↓reduceIte] at hr2
    dsimp only [SlabAndRow.Sat] at hr1
    rw [slabLin_eval_xor, slabLin_eval_xor, slabLin_eval_xor, slabLin_eval_shift, slabLin_eval_word] at hr1
    simp only [SlabShiftOp.eval, show (1 : UInt8).toNat = 1 by decide,
      show ¬ (1 ≥ 64) by decide, ↓reduceIte] at hr1
    rw [← BitVec.xor_assoc] at hr1
    rw [hr2, borrow64_srl63 hr1]
  · intro w hsat
    let bw := borrowWord (x.eval w) (y.eval w)
    let resVal := if (x.eval w).ult (y.eval w) then 1#64 else 0#64
    let w' := setW (setW w st.nextWord bw) (st.nextWord + 1) resVal
    have hEq : ∀ k < st.nextWord, w' k = w k := fun k hk => by
      dsimp only [w']; rw [setW_lt _ _ (by omega), setW_lt _ _ hk]
    have hOld := (slabBuild_sat_congr hPub hb hEq).mp hsat
    have hC : w' st.nextWord = bw := by dsimp only [w']; rw [setW_lt _ _ (by omega), setW_self]
    have hRes : w' (st.nextWord + 1) = resVal := setW_self _ _ _
    refine ⟨w', hEq, ?_, hOld.2.1, hOld.2.2⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr'
    · rw [slabAndRow_sat_eqLin_iff, slabLin_eval_word, slabLin_eval_shift, hRes, hC]
      simp only [SlabShiftOp.eval, show (63 : UInt8).toNat = 63 by decide,
        show ¬ (63 ≥ 64) by decide, ↓reduceIte]
      exact (borrow64_srl63 (borrow64_complete (x.eval w) (y.eval w))).symm
    · rcases List.mem_cons.mp hr' with rfl | hm
      · dsimp only [SlabAndRow.Sat]
        rw [slabLin_eval_xor, slabLin_eval_xor, slabLin_eval_xor, slabLin_eval_shift, slabLin_eval_word,
          slabLin_eval_congr hx hEq, slabLin_eval_congr hy hEq, hC]
        simp only [SlabShiftOp.eval, show (1 : UInt8).toNat = 1 by decide,
          show ¬ (1 ≥ 64) by decide, ↓reduceIte, ← BitVec.xor_assoc]
        exact borrow64_complete (x.eval w) (y.eval w)
      · exact hOld.1 r hm

private theorem emitEq64_spec {tables : List ShoutTableDecl} {st : SlabBuild}
    (hPub : ∀ t ∈ tables, ∃ rows, t.source = .publicTable rows)
    {a b : Nat} (ha : a < st.nextWord) (hb_idx : b < st.nextWord)
    (hb : st.Bounded tables.length) :
    let (out, st') := emitEq64 a b st
    SlabStep st st' ∧ st'.Bounded tables.length ∧ out < st'.nextWord ∧
    (∀ w, st'.Sat tables w → w out = if w a == w b then 1#64 else 0#64) ∧
    (∀ w, st.Sat tables w → ∃ w', (∀ k < st.nextWord, w' k = w k) ∧ st'.Sat tables w') := by
  dsimp only [emitEq64]
  have hz2 : ((SlabLin.word a).xor (SlabLin.word b)).Bounded (st.nextWord + 2) :=
    slabLin_bounded_xor (slabLin_bounded_word (by omega)) (slabLin_bounded_word (by omega))
  have hc2 : (SlabLin.word st.nextWord).Bounded (st.nextWord + 2) := slabLin_bounded_word (by omega)
  have hcs2 : (SlabLin.shift st.nextWord (.sll 1)).Bounded (st.nextWord + 2) := slabLin_bounded_shift _ (by omega)
  have hr1B : (SlabAndRow.mk ((SlabLin.word a).xor (SlabLin.word b))
      (((SlabLin.word a).xor (SlabLin.word b)).xor (SlabLin.shift st.nextWord (.sll 1)))
      ((SlabLin.shift st.nextWord (.sll 1)).xor (SlabLin.word st.nextWord))).Bounded (st.nextWord + 2) :=
    ⟨hz2, slabLin_bounded_xor hz2 hcs2, slabLin_bounded_xor hcs2 hc2⟩
  have hr2B : (SlabAndRow.eqLin (SlabLin.word (st.nextWord + 1))
      ((SlabLin.const 1#64).xor (SlabLin.shift st.nextWord (.srl 63)))).Bounded (st.nextWord + 2) :=
    slabAndRow_bounded_eqLin (slabLin_bounded_word (by omega))
      (slabLin_bounded_xor (slabLin_bounded_const _ _) (slabLin_bounded_shift _ (by omega)))
  refine ⟨⟨by simp [pushAnd],
      fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h), fun _ h => h, fun _ h => h⟩,
    pushAnd_bounded (pushAnd_bounded (alloc_bounded hb 2) hr1B) hr2B, by simp [pushAnd], ?_, ?_⟩
  · intro w hsat
    have hr2 := hsat.1 _ List.mem_cons_self
    have hr1 := hsat.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [slabAndRow_sat_eqLin_iff, slabLin_eval_word, slabLin_eval_xor, slabLin_eval_const, slabLin_eval_shift] at hr2
    simp only [SlabShiftOp.eval, show (63 : UInt8).toNat = 63 by decide,
      show ¬ (63 ≥ 64) by decide, ↓reduceIte] at hr2
    dsimp only [SlabAndRow.Sat] at hr1
    simp only [slabLin_eval_xor, slabLin_eval_shift, slabLin_eval_word, SlabShiftOp.eval,
      show (1 : UInt8).toNat = 1 by decide, show ¬ (1 ≥ 64) by decide, ↓reduceIte] at hr1
    rw [← BitVec.xor_assoc] at hr1
    rw [hr2, orScan_srl63 hr1]
    by_cases heq : w a = w b
    · rw [heq]; simp
    · have hne : w a ^^^ w b ≠ 0#64 := fun h0 => heq ((bitvec_xor_eq_zero_iff _ _).mp h0)
      simp [hne, beq_eq_false_iff_ne.mpr heq]
  · intro w hsat
    let bw := borrowWord 0#64 (w a ^^^ w b)
    let resVal := if w a == w b then 1#64 else 0#64
    let w' := setW (setW w st.nextWord bw) (st.nextWord + 1) resVal
    have hEq : ∀ k < st.nextWord, w' k = w k := fun k hk => by
      dsimp only [w']; rw [setW_lt _ _ (by omega), setW_lt _ _ hk]
    have hOld := (slabBuild_sat_congr hPub hb hEq).mp hsat
    have hC : w' st.nextWord = bw := by dsimp only [w']; rw [setW_lt _ _ (by omega), setW_self]
    have hRes : w' (st.nextWord + 1) = resVal := setW_self _ _ _
    refine ⟨w', hEq, ?_, hOld.2.1, hOld.2.2⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr'
    · rw [slabAndRow_sat_eqLin_iff, slabLin_eval_word, slabLin_eval_xor, slabLin_eval_const,
        slabLin_eval_shift, hRes, hC]
      simp only [SlabShiftOp.eval, show (63 : UInt8).toNat = 63 by decide,
        show ¬ (63 ≥ 64) by decide, ↓reduceIte]
      dsimp only [bw]
      rw [orScan_srl63 (orScan_complete (w a ^^^ w b))]
      by_cases heq : w a = w b
      · simp [resVal, heq]
      · have hne : w a ^^^ w b ≠ 0#64 := fun h0 => heq ((bitvec_xor_eq_zero_iff _ _).mp h0)
        simp [resVal, hne, beq_eq_false_iff_ne.mpr heq]
    · rcases List.mem_cons.mp hr' with rfl | hm
      · dsimp only [SlabAndRow.Sat]
        simp only [slabLin_eval_xor, slabLin_eval_shift, slabLin_eval_word, hEq a ha, hEq b hb_idx, hC,
          SlabShiftOp.eval, show (1 : UInt8).toNat = 1 by decide, show ¬ (1 ≥ 64) by decide, ↓reduceIte]
        rw [← BitVec.xor_assoc]
        exact orScan_complete (w a ^^^ w b)
      · exact hOld.1 r hm

private theorem emitNonzeroBitAndMask_spec {tables : List ShoutTableDecl} {st : SlabBuild}
    (hPub : ∀ t ∈ tables, ∃ rows, t.source = .publicTable rows)
    {cond : Nat} (hc : cond < st.nextWord)
    (hb : st.Bounded tables.length) :
    let (nzBit, nzMask, st') := emitNonzeroBitAndMask cond st
    SlabStep st st' ∧ st'.Bounded tables.length ∧ nzBit < st'.nextWord ∧ nzMask < st'.nextWord ∧
    (∀ w, st'.Sat tables w →
      w nzBit = (if w cond ≠ 0#64 then 1#64 else 0#64) ∧
      w nzMask = (if w cond ≠ 0#64 then BitVec.allOnes 64 else 0#64)) ∧
    (∀ w, st.Sat tables w → ∃ w', (∀ k < st.nextWord, w' k = w k) ∧ st'.Sat tables w') := by
  dsimp only [emitNonzeroBitAndMask]
  have hr1B : (SlabAndRow.mk (SlabLin.word cond)
      ((SlabLin.word cond).xor (SlabLin.shift st.nextWord (.sll 1)))
      ((SlabLin.shift st.nextWord (.sll 1)).xor (SlabLin.word st.nextWord))).Bounded (st.nextWord + 3) :=
    ⟨slabLin_bounded_word (by omega),
     slabLin_bounded_xor (slabLin_bounded_word (by omega)) (slabLin_bounded_shift _ (by omega)),
     slabLin_bounded_xor (slabLin_bounded_shift _ (by omega)) (slabLin_bounded_word (by omega))⟩
  have hr2B : (SlabAndRow.eqLin (SlabLin.word (st.nextWord + 1))
      (SlabLin.shift st.nextWord (.srl 63))).Bounded (st.nextWord + 3) :=
    slabAndRow_bounded_eqLin (slabLin_bounded_word (by omega)) (slabLin_bounded_shift _ (by omega))
  have hr3B : (SlabAndRow.eqLin (SlabLin.word (st.nextWord + 2))
      (SlabLin.shift st.nextWord (.sar 63))).Bounded (st.nextWord + 3) :=
    slabAndRow_bounded_eqLin (slabLin_bounded_word (by omega)) (slabLin_bounded_shift _ (by omega))
  refine ⟨⟨by simp [pushAnd],
      fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)),
      fun _ h => h, fun _ h => h⟩,
    pushAnd_bounded (pushAnd_bounded (pushAnd_bounded (alloc_bounded hb 3) hr1B) hr2B) hr3B,
    by simp [pushAnd], by simp [pushAnd], ?_, ?_⟩
  · intro w hsat
    have hr3 := hsat.1 _ List.mem_cons_self
    have hr2 := hsat.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hr1 := hsat.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    rw [slabAndRow_sat_eqLin_iff, slabLin_eval_word, slabLin_eval_shift] at hr2 hr3
    simp only [SlabShiftOp.eval, show (63 : UInt8).toNat = 63 by decide,
      show ¬ (63 ≥ 64) by decide, ↓reduceIte, show min 63 63 = 63 by decide] at hr2 hr3
    dsimp only [SlabAndRow.Sat] at hr1
    rw [slabLin_eval_xor, slabLin_eval_xor, slabLin_eval_shift, slabLin_eval_word, slabLin_eval_word] at hr1
    simp only [SlabShiftOp.eval, show (1 : UInt8).toNat = 1 by decide,
      show ¬ (1 ≥ 64) by decide, ↓reduceIte, ← BitVec.xor_assoc] at hr1
    exact ⟨by rw [hr2, orScan_srl63 hr1], by rw [hr3, orScan_sar63 hr1]⟩
  · intro w hsat
    let bw := borrowWord 0#64 (w cond)
    let bitV := if w cond ≠ 0#64 then 1#64 else 0#64
    let maskV := if w cond ≠ 0#64 then BitVec.allOnes 64 else 0#64
    let w' := setW (setW (setW w st.nextWord bw) (st.nextWord + 1) bitV) (st.nextWord + 2) maskV
    have hEq : ∀ k < st.nextWord, w' k = w k := fun k hk => by
      dsimp only [w']; rw [setW_lt _ _ (by omega), setW_lt _ _ (by omega), setW_lt _ _ hk]
    have hOld := (slabBuild_sat_congr hPub hb hEq).mp hsat
    have hC : w' st.nextWord = bw := by dsimp only [w']; rw [setW_lt _ _ (by omega), setW_lt _ _ (by omega), setW_self]
    have hB : w' (st.nextWord + 1) = bitV := by dsimp only [w']; rw [setW_lt _ _ (by omega), setW_self]
    have hM : w' (st.nextWord + 2) = maskV := setW_self _ _ _
    refine ⟨w', hEq, ?_, hOld.2.1, hOld.2.2⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr'
    · rw [slabAndRow_sat_eqLin_iff, slabLin_eval_word, slabLin_eval_shift, hM, hC]
      simp only [SlabShiftOp.eval, show min (63 : UInt8).toNat 63 = 63 by decide]
      exact (orScan_sar63 (orScan_complete (w cond))).symm
    · rcases List.mem_cons.mp hr' with rfl | hr''
      · rw [slabAndRow_sat_eqLin_iff, slabLin_eval_word, slabLin_eval_shift, hB, hC]
        simp only [SlabShiftOp.eval, show (63 : UInt8).toNat = 63 by decide,
          show ¬ (63 ≥ 64) by decide, ↓reduceIte]
        exact (orScan_srl63 (orScan_complete (w cond))).symm
      · rcases List.mem_cons.mp hr'' with rfl | hm
        · dsimp only [SlabAndRow.Sat]
          rw [slabLin_eval_xor, slabLin_eval_xor, slabLin_eval_shift, slabLin_eval_word,
            slabLin_eval_word, hEq cond hc, hC]
          simp only [SlabShiftOp.eval, show (1 : UInt8).toNat = 1 by decide,
            show ¬ (1 ≥ 64) by decide, ↓reduceIte, ← BitVec.xor_assoc]
          exact orScan_complete (w cond)
        · exact hOld.1 r hm

private theorem emitBit0ToMask_spec {tables : List ShoutTableDecl} {st : SlabBuild}
    (hPub : ∀ t ∈ tables, ∃ rows, t.source = .publicTable rows)
    {bit : Nat} (hbi : bit < st.nextWord)
    (hb : st.Bounded tables.length) :
    let (out, st') := emitBit0ToMask bit st
    SlabStep st st' ∧ st'.Bounded tables.length ∧ out < st'.nextWord ∧
    (∀ w, st'.Sat tables w → w out = 0#64 - w bit) ∧
    (∀ w, st.Sat tables w → ∃ w', (∀ k < st.nextWord, w' k = w k) ∧ st'.Sat tables w') := by
  dsimp only [emitBit0ToMask]
  have hd1 : (SlabLin.word st.nextWord).Bounded (st.nextWord + 1) := slabLin_bounded_word (by omega)
  have hb1 : (SlabLin.word bit).Bounded (st.nextWord + 1) := slabLin_bounded_word (by omega)
  have hRowB : (SlabAndRow.mk (shiftLinId (SlabLin.word bit) (.sll 1))
      (shiftLinId (SlabLin.word st.nextWord) (.sll 1))
      ((shiftLinId ((SlabLin.word st.nextWord).xor (SlabLin.word bit)) (.sll 1)).xor
        ((SlabLin.word st.nextWord).xor (SlabLin.word bit)))).Bounded (st.nextWord + 1) :=
    ⟨shiftLinId_bounded hb1 _, shiftLinId_bounded hd1 _,
     slabLin_bounded_xor (shiftLinId_bounded (slabLin_bounded_xor hd1 hb1) _) (slabLin_bounded_xor hd1 hb1)⟩
  have hIdB : ∀ t ∈ (SlabLin.word bit).terms, t.2 = .id := by
    intro t ht; simp [SlabLin.word] at ht; subst ht; rfl
  have hIdD : ∀ t ∈ (SlabLin.word st.nextWord).terms, t.2 = .id := by
    intro t ht; simp [SlabLin.word] at ht; subst ht; rfl
  have hIdDB : ∀ t ∈ ((SlabLin.word st.nextWord).xor (SlabLin.word bit)).terms, t.2 = .id := by
    intro t ht; simp [SlabLin.xor, SlabLin.word] at ht; rcases ht with rfl | rfl <;> rfl
  refine ⟨⟨by simp [pushAnd], fun _ h => List.mem_cons_of_mem _ h, fun _ h => h, fun _ h => h⟩,
    pushAnd_bounded (alloc_bounded hb 1) hRowB, by simp [pushAnd], ?_, ?_⟩
  · intro w hsat
    have hr := hsat.1 _ List.mem_cons_self
    dsimp only [SlabAndRow.Sat] at hr
    rw [shiftLinId_sll1_eval _ hIdB, shiftLinId_sll1_eval _ hIdD, slabLin_eval_xor,
      shiftLinId_sll1_eval _ hIdDB, slabLin_eval_xor, slabLin_eval_word, slabLin_eval_word,
      ← BitVec.xor_assoc] at hr
    have hAdd : Add64Eq (w st.nextWord) (w bit) 0#64 := by
      unfold Add64Eq; simpa using hr
    exact bv_sub_of_add (add64_sound hAdd)
  · intro w hsat
    let w' := setW w st.nextWord (0#64 - w bit)
    have hEq : ∀ k < st.nextWord, w' k = w k := fun k hk => setW_lt w _ hk
    have hOld := (slabBuild_sat_congr hPub hb hEq).mp hsat
    refine ⟨w', hEq, ?_, hOld.2.1, hOld.2.2⟩
    intro r hr; rcases List.mem_cons.mp hr with rfl | hm
    · dsimp only [SlabAndRow.Sat]
      rw [shiftLinId_sll1_eval _ hIdB, shiftLinId_sll1_eval _ hIdD, slabLin_eval_xor,
        shiftLinId_sll1_eval _ hIdDB, slabLin_eval_xor, slabLin_eval_word, slabLin_eval_word,
        hEq bit hbi, ← BitVec.xor_assoc]
      have hc := add64_complete (0#64 - w bit) (w bit)
      have hSum : (0#64 - w bit) + w bit = 0#64 := by
        apply BitVec.eq_of_toNat_eq
        have hlt := (w bit).isLt
        simp [BitVec.toNat_add]
        omega
      rw [hSum] at hc
      unfold Add64Eq at hc
      simpa [w', setW_self] using hc
    · exact hOld.1 r hm

private theorem emitMux_spec {tables : List ShoutTableDecl} {st : SlabBuild}
    (hPub : ∀ t ∈ tables, ∃ rows, t.source = .publicTable rows)
    {m t f : Nat} (hm : m < st.nextWord) (ht : t < st.nextWord) (hf : f < st.nextWord)
    (hb : st.Bounded tables.length) :
    let (out, st') := emitMux m t f st
    SlabStep st st' ∧ st'.Bounded tables.length ∧ out < st'.nextWord ∧
    (∀ w, st'.Sat tables w → (w m = BitVec.allOnes 64 → w out = w t) ∧ (w m = 0#64 → w out = w f)) ∧
    (∀ w, st.Sat tables w → (w m = BitVec.allOnes 64 ∨ w m = 0#64) →
      ∃ w', (∀ k < st.nextWord, w' k = w k) ∧ st'.Sat tables w') := by
  dsimp only [emitMux]
  refine ⟨⟨by simp [pushAnd], fun _ h => List.mem_cons_of_mem _ h, fun _ h => h, fun _ h => h⟩,
    pushAnd_bounded (alloc_bounded hb 1)
      ⟨slabLin_bounded_word (by dsimp only; omega),
       slabLin_bounded_xor (slabLin_bounded_word (by dsimp only; omega)) (slabLin_bounded_word (by dsimp only; omega)),
       slabLin_bounded_xor (slabLin_bounded_word (by dsimp only; omega)) (slabLin_bounded_word (by dsimp only; omega))⟩,
    by simp [pushAnd], ?_, ?_⟩
  · intro w hsat
    have hr := hsat.1 _ List.mem_cons_self
    dsimp only [SlabAndRow.Sat] at hr
    rw [slabLin_eval_xor, slabLin_eval_xor, slabLin_eval_word, slabLin_eval_word,
      slabLin_eval_word, slabLin_eval_word] at hr
    exact bv_mux_sound hr
  · intro w hsat hMask
    let cond := decide (w m = BitVec.allOnes 64)
    let w' := setW w st.nextWord (if cond then w t else w f)
    have hEq : ∀ k < st.nextWord, w' k = w k := fun k hk => setW_lt w _ hk
    have hOld := (slabBuild_sat_congr hPub hb hEq).mp hsat
    refine ⟨w', hEq, ?_, hOld.2.1, hOld.2.2⟩
    intro r hr; rcases List.mem_cons.mp hr with rfl | hmem
    · dsimp only [SlabAndRow.Sat]
      rw [slabLin_eval_xor, slabLin_eval_xor, slabLin_eval_word, slabLin_eval_word,
        slabLin_eval_word, slabLin_eval_word, hEq m hm, hEq t ht, hEq f hf]
      have hmEq : w m = if cond then BitVec.allOnes 64 else 0#64 := by
        rcases hMask with h1 | h0
        · simp [cond, h1]
        · simp [cond, h0]
      rw [hmEq]; simpa [w', setW_self] using bv_mux_complete cond (w t) (w f)
    · exact hOld.1 r hmem

private theorem emitNotBit_spec {tables : List ShoutTableDecl} {st : SlabBuild}
    (hPub : ∀ t ∈ tables, ∃ rows, t.source = .publicTable rows)
    {src : Nat} (hs : src < st.nextWord)
    (hb : st.Bounded tables.length) :
    let (out, st') := emitNotBit src st
    SlabStep st st' ∧ st'.Bounded tables.length ∧ out < st'.nextWord ∧
    (∀ w, st'.Sat tables w → w out = (w src ^^^ 1#64)) ∧
    (∀ w, st.Sat tables w → ∃ w', (∀ k < st.nextWord, w' k = w k) ∧ st'.Sat tables w') := by
  dsimp only [emitNotBit]
  refine ⟨⟨by simp [pushAnd], fun _ h => List.mem_cons_of_mem _ h, fun _ h => h, fun _ h => h⟩,
    pushAnd_bounded (alloc_bounded hb 1)
      (slabAndRow_bounded_eqLin (slabLin_bounded_word (by dsimp only; omega))
        (slabLin_bounded_xor (slabLin_bounded_word (by dsimp only; omega)) (slabLin_bounded_const _ _))),
    by simp [pushAnd], ?_, ?_⟩
  · intro w hsat
    have hr := hsat.1 _ List.mem_cons_self
    rw [slabAndRow_sat_eqLin_iff, slabLin_eval_xor, slabLin_eval_word, slabLin_eval_word, slabLin_eval_const] at hr
    exact hr
  · intro w hsat
    let w' := setW w st.nextWord (w src ^^^ 1#64)
    have hEq : ∀ k < st.nextWord, w' k = w k := fun k hk => setW_lt w _ hk
    have hOld := (slabBuild_sat_congr hPub hb hEq).mp hsat
    refine ⟨w', hEq, ?_, hOld.2.1, hOld.2.2⟩
    intro r hr; rcases List.mem_cons.mp hr with rfl | hm
    · rw [slabAndRow_sat_eqLin_iff, slabLin_eval_xor, slabLin_eval_word, slabLin_eval_word,
        slabLin_eval_const, hEq src hs]; simp [w', setW_self]
    · exact hOld.1 r hm

private theorem emitAndNotBit_spec {tables : List ShoutTableDecl} {st : SlabBuild}
    (hPub : ∀ t ∈ tables, ∃ rows, t.source = .publicTable rows)
    {a b : Nat} (ha : a < st.nextWord) (hb_idx : b < st.nextWord)
    (hb : st.Bounded tables.length) :
    let (out, st') := emitAndNotBit a b st
    SlabStep st st' ∧ st'.Bounded tables.length ∧ out < st'.nextWord ∧
    (∀ w, st'.Sat tables w → w out = (w a &&& (w b ^^^ 1#64))) ∧
    (∀ w, st.Sat tables w → ∃ w', (∀ k < st.nextWord, w' k = w k) ∧ st'.Sat tables w') := by
  dsimp only [emitAndNotBit]
  refine ⟨⟨by simp [pushAnd], fun _ h => List.mem_cons_of_mem _ h, fun _ h => h, fun _ h => h⟩,
    pushAnd_bounded (alloc_bounded hb 1)
      ⟨slabLin_bounded_word (by dsimp only; omega),
       slabLin_bounded_xor (slabLin_bounded_word (by dsimp only; omega)) (slabLin_bounded_const _ _),
       slabLin_bounded_word (by dsimp only; omega)⟩,
    by simp [pushAnd], ?_, ?_⟩
  · intro w hsat
    have hr := hsat.1 _ List.mem_cons_self
    rw [slabAndRow_sat_iff, slabLin_eval_xor, slabLin_eval_word, slabLin_eval_word,
      slabLin_eval_const, slabLin_eval_word] at hr
    exact hr.symm
  · intro w hsat
    let w' := setW w st.nextWord (w a &&& (w b ^^^ 1#64))
    have hEq : ∀ k < st.nextWord, w' k = w k := fun k hk => setW_lt w _ hk
    have hOld := (slabBuild_sat_congr hPub hb hEq).mp hsat
    refine ⟨w', hEq, ?_, hOld.2.1, hOld.2.2⟩
    intro r hr; rcases List.mem_cons.mp hr with rfl | hm
    · rw [slabAndRow_sat_iff, slabLin_eval_xor, slabLin_eval_word, slabLin_eval_word,
        slabLin_eval_const, slabLin_eval_word, hEq a ha, hEq b hb_idx]; simp [w', setW_self]
    · exact hOld.1 r hm

private theorem emitMaskLow16_spec {tables : List ShoutTableDecl} {st : SlabBuild}
    (hPub : ∀ t ∈ tables, ∃ rows, t.source = .publicTable rows)
    {src : Nat} (hs : src < st.nextWord)
    (hb : st.Bounded tables.length) :
    let (out, st') := emitMaskLow16 src st
    SlabStep st st' ∧ st'.Bounded tables.length ∧ out < st'.nextWord ∧
    (∀ w, st'.Sat tables w → w out = (w src &&& 0xFFFF#64)) ∧
    (∀ w, st.Sat tables w → ∃ w', (∀ k < st.nextWord, w' k = w k) ∧ st'.Sat tables w') := by
  dsimp only [emitMaskLow16]
  refine ⟨⟨by simp [pushAnd], fun _ h => List.mem_cons_of_mem _ h, fun _ h => h, fun _ h => h⟩,
    pushAnd_bounded (alloc_bounded hb 1)
      ⟨slabLin_bounded_word (by dsimp only; omega), slabLin_bounded_const _ _, slabLin_bounded_word (by dsimp only; omega)⟩,
    by simp [pushAnd], ?_, ?_⟩
  · intro w hsat
    have hr := hsat.1 _ List.mem_cons_self
    rw [slabAndRow_sat_iff, slabLin_eval_word, slabLin_eval_const, slabLin_eval_word] at hr
    exact hr.symm
  · intro w hsat
    let w' := setW w st.nextWord (w src &&& 0xFFFF#64)
    have hEq : ∀ k < st.nextWord, w' k = w k := fun k hk => setW_lt w _ hk
    have hOld := (slabBuild_sat_congr hPub hb hEq).mp hsat
    refine ⟨w', hEq, ?_, hOld.2.1, hOld.2.2⟩
    intro r hr; rcases List.mem_cons.mp hr with rfl | hm
    · rw [slabAndRow_sat_iff, slabLin_eval_word, slabLin_eval_const, slabLin_eval_word, hEq src hs]
      simp [w', setW_self]
    · exact hOld.1 r hm

/-! ## 5. The commitment in the circuit -/

/-- Lane `i` after the linear part of a round, as a linear combination of the lanes before it. -/
private def keccakLaneB (cur : Fin 25 → Nat) (i : Nat) : SlabLin :=
  let cLin : Nat → SlabLin := fun x =>
    let x' := x % 5
    ((((SlabLin.word (cur ⟨x', by omega⟩)).xor (SlabLin.word (cur ⟨x' + 5, by omega⟩))).xor
       (SlabLin.word (cur ⟨x' + 10, by omega⟩))).xor
       (SlabLin.word (cur ⟨x' + 15, by omega⟩))).xor
       (SlabLin.word (cur ⟨x' + 20, by omega⟩))
  let dLin : Nat → SlabLin := fun x =>
    (cLin ((x + 4) % 5)).xor (rotlSlabLin (cLin ((x + 1) % 5)) 1)
  let src := keccakPiSrc i
  let thLin := (SlabLin.word (cur ⟨src, keccakPiSrc_lt i⟩)).xor (dLin (src % 5))
  rotlSlabLin thLin (keccakRho src)

private theorem keccakLaneB_bounded {n : Nat} {cur : Fin 25 → Nat} (hCur : ∀ j : Fin 25, cur j < n)
    (i : Nat) : (keccakLaneB cur i).Bounded n := by
  unfold keccakLaneB
  apply rotlSlabLin_bounded
  apply slabLin_bounded_xor (slabLin_bounded_word (hCur _))
  apply slabLin_bounded_xor
  · repeat apply slabLin_bounded_xor
    all_goals exact slabLin_bounded_word (hCur _)
  · apply rotlSlabLin_bounded
    repeat apply slabLin_bounded_xor
    all_goals exact slabLin_bounded_word (hCur _)

private theorem keccakLaneB_eval (cur : Fin 25 → Nat) (w : Nat → Word64) (i : Nat) :
    let a : KeccakState := fun j => w (cur j)
    let c : Nat → Word64 := fun x =>
      let x' := x % 5
      a ⟨x', by omega⟩ ^^^ a ⟨x' + 5, by omega⟩ ^^^ a ⟨x' + 10, by omega⟩ ^^^
        a ⟨x' + 15, by omega⟩ ^^^ a ⟨x' + 20, by omega⟩
    let d : Nat → Word64 := fun x => c ((x + 4) % 5) ^^^ (c ((x + 1) % 5)).rotateLeft 1
    let src := keccakPiSrc i
    (keccakLaneB cur i).eval w = (a ⟨src, keccakPiSrc_lt i⟩ ^^^ d (src % 5)).rotateLeft (keccakRho src) := by
  have hWordRot : ∀ idx, ∀ t ∈ (SlabLin.word idx).terms, IsRotOp t.2 := by
    intro idx t ht; simp [SlabLin.word] at ht; subst ht; exact Or.inl rfl
  have hXorRot : ∀ l1 l2 : SlabLin,
      (∀ t ∈ l1.terms, IsRotOp t.2) → (∀ t ∈ l2.terms, IsRotOp t.2) →
      ∀ t ∈ (l1.xor l2).terms, IsRotOp t.2 := by
    intro l1 l2 h1 h2 t ht
    simp only [SlabLin.xor, List.mem_append] at ht
    rcases ht with ht | ht; exact h1 t ht; exact h2 t ht
  have hCRot : ∀ x, ∀ t ∈ (((((SlabLin.word (cur ⟨x % 5, by omega⟩)).xor (SlabLin.word (cur ⟨x % 5 + 5, by omega⟩))).xor
      (SlabLin.word (cur ⟨x % 5 + 10, by omega⟩))).xor (SlabLin.word (cur ⟨x % 5 + 15, by omega⟩))).xor
      (SlabLin.word (cur ⟨x % 5 + 20, by omega⟩))).terms, IsRotOp t.2 := by
    intro x
    exact hXorRot _ _ (hXorRot _ _ (hXorRot _ _ (hXorRot _ _ (hWordRot _) (hWordRot _)) (hWordRot _)) (hWordRot _)) (hWordRot _)
  unfold keccakLaneB
  rw [rotlSlabLin_eval]
  · simp only [slabLin_eval_xor, slabLin_eval_word]
    rw [rotlSlabLin_eval _ (hCRot _)]
    simp only [slabLin_eval_xor, slabLin_eval_word]
  · exact hXorRot _ _ (hWordRot _) (hXorRot _ _ (hCRot _) (rotlSlabLin_isRot _ 1))

/-- One round: 25 new words and 25 rows. -/
private def emitKeccakRound (cur : Fin 25 → Nat) (rc : Word64) (st : SlabBuild) :
    (Fin 25 → Nat) × SlabBuild :=
  let base := st.nextWord
  let next : Fin 25 → Nat := fun i => base + i.val
  let st1 : SlabBuild := { st with nextWord := base + 25 }
  let rows := (List.range 25).map fun i =>
    let x := i % 5
    let y := i / 5
    let i1 := (x + 1) % 5 + 5 * y
    let i2 := (x + 2) % 5 + 5 * y
    let iota := if i == 0 then rc else 0#64
    SlabAndRow.mk
      (keccakLaneB cur i1).not
      (keccakLaneB cur i2)
      (((SlabLin.word (base + i)).xor (keccakLaneB cur i)).xor (SlabLin.const iota))
  (next, { st1 with revAndRows := rows ++ st1.revAndRows })

private theorem emitKeccakRound_spec {tables : List ShoutTableDecl} {st : SlabBuild}
    (hPub : ∀ t ∈ tables, ∃ rows, t.source = .publicTable rows)
    (cur : Fin 25 → Nat) (hCur : ∀ j : Fin 25, cur j < st.nextWord)
    (rc : Word64) (hb : st.Bounded tables.length) :
    let (next, st') := emitKeccakRound cur rc st
    SlabStep st st' ∧ st'.Bounded tables.length ∧ (∀ j : Fin 25, next j < st'.nextWord) ∧
    (∀ w, st'.Sat tables w →
      (fun j => w (next j)) = keccakRound64 (fun j => w (cur j)) rc) ∧
    (∀ w, st.Sat tables w → ∃ w', (∀ k < st.nextWord, w' k = w k) ∧ st'.Sat tables w') := by
  dsimp only [emitKeccakRound]
  have hCur' : ∀ j : Fin 25, cur j < st.nextWord + 25 := fun j => Nat.lt_of_lt_of_le (hCur j) (by omega)
  let rows : List SlabAndRow := (List.range 25).map fun i =>
    SlabAndRow.mk
      (keccakLaneB cur ((i % 5 + 1) % 5 + 5 * (i / 5))).not
      (keccakLaneB cur ((i % 5 + 2) % 5 + 5 * (i / 5)))
      (((SlabLin.word (st.nextWord + i)).xor (keccakLaneB cur i)).xor
        (SlabLin.const (if i == 0 then rc else 0#64)))
  let st' : SlabBuild := { st with nextWord := st.nextWord + 25, revAndRows := rows ++ st.revAndRows }
  have hStep : SlabStep st st' :=
    ⟨by dsimp only [st']; omega, fun r hr => List.mem_append_right _ hr, fun _ h => h, fun _ h => h⟩
  have hBnd : st'.Bounded tables.length := by
    have hb25 := alloc_bounded hb 25
    refine ⟨fun r hr => ?_, hb25.2.1, hb25.2.2⟩
    rcases List.mem_append.mp hr with hNew | hOld
    · rcases List.mem_map.mp hNew with ⟨i, hi, rfl⟩
      have hi25 : i < 25 := List.mem_range.mp hi
      dsimp only [st']
      exact ⟨slabLin_bounded_not (keccakLaneB_bounded hCur' _),
        keccakLaneB_bounded hCur' _,
        slabLin_bounded_xor (slabLin_bounded_xor (slabLin_bounded_word (by omega)) (keccakLaneB_bounded hCur' i))
          (slabLin_bounded_const _ _)⟩
    · exact hb25.1 r hOld
  refine ⟨hStep, hBnd, fun j => by omega, ?_, ?_⟩
  · intro w hsat
    funext j
    have hMem :
        SlabAndRow.mk
          (keccakLaneB cur ((j.val % 5 + 1) % 5 + 5 * (j.val / 5))).not
          (keccakLaneB cur ((j.val % 5 + 2) % 5 + 5 * (j.val / 5)))
          (((SlabLin.word (st.nextWord + j.val)).xor (keccakLaneB cur j.val)).xor
            (SlabLin.const (if j.val == 0 then rc else 0#64))) ∈
        ((List.range 25).map fun i =>
          SlabAndRow.mk
            (keccakLaneB cur ((i % 5 + 1) % 5 + 5 * (i / 5))).not
            (keccakLaneB cur ((i % 5 + 2) % 5 + 5 * (i / 5)))
            (((SlabLin.word (st.nextWord + i)).xor (keccakLaneB cur i)).xor
              (SlabLin.const (if i == 0 then rc else 0#64)))) ++ st.revAndRows :=
      List.mem_append_left _ (List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, rfl⟩)
    have hr := hsat.1 _ hMem
    rw [slabAndRow_sat_iff, slabLin_eval_not, slabLin_eval_xor, slabLin_eval_xor,
      slabLin_eval_word, slabLin_eval_const] at hr
    have hXorSolve : ∀ (u v x y : Word64), u = (x ^^^ v) ^^^ y → x = (v ^^^ u) ^^^ y := by
      intro u v x y h
      apply BitVec.eq_of_getLsbD_eq; intro k _
      have hk := congrArg (fun z => z.getLsbD k) h
      simp only [BitVec.getLsbD_xor] at hk ⊢
      revert hk
      cases u.getLsbD k <;> cases v.getLsbD k <;> cases x.getLsbD k <;> cases y.getLsbD k <;> decide
    have hOut := hXorSolve _ _ _ _ hr
    rw [hOut]
    unfold keccakRound64
    simp only [keccakLaneB_eval, beq_iff_eq]
    have hMod25 : ∀ i, keccakPiSrc i % 25 = keccakPiSrc i := fun i => Nat.mod_eq_of_lt (keccakPiSrc_lt i)
    simp only [hMod25]
  · intro w hsat
    let nextState := keccakRound64 (fun j => w (cur j)) rc
    let w' : Nat → Word64 := fun k =>
      if h : st.nextWord ≤ k ∧ k < st.nextWord + 25 then
        nextState ⟨k - st.nextWord, by omega⟩
      else w k
    have hEq : ∀ k < st.nextWord, w' k = w k := fun k hk => by
      simp [w', show ¬ (st.nextWord ≤ k ∧ k < st.nextWord + 25) by omega]
    have hOld := (slabBuild_sat_congr hPub hb hEq).mp hsat
    refine ⟨w', hEq, ?_, hOld.2.1, hOld.2.2⟩
    intro r hr
    rcases List.mem_append.mp hr with hNew | hOldR
    · rcases List.mem_map.mp hNew with ⟨i, hi, rfl⟩
      have hi25 : i < 25 := List.mem_range.mp hi
      have hLane : w' (st.nextWord + i) = nextState ⟨i, hi25⟩ := by
        simp [w', hi25]
      have hBCon : ∀ idx, (keccakLaneB cur idx).eval w' = (keccakLaneB cur idx).eval w := fun idx =>
        slabLin_eval_congr (keccakLaneB_bounded hCur idx) hEq
      rw [slabAndRow_sat_iff, slabLin_eval_not, slabLin_eval_xor, slabLin_eval_xor,
        slabLin_eval_word, slabLin_eval_const, hLane, hBCon, hBCon, hBCon]
      unfold nextState keccakRound64
      simp only [keccakLaneB_eval, beq_iff_eq]
      have hMod25 : ∀ m, keccakPiSrc m % 25 = keccakPiSrc m := fun m => Nat.mod_eq_of_lt (keccakPiSrc_lt m)
      simp only [hMod25]
      have hXorCheck : ∀ (u v y : Word64), u = (((v ^^^ u) ^^^ y) ^^^ v) ^^^ y := by
        intro u v y
        apply BitVec.eq_of_getLsbD_eq; intro k _
        simp only [BitVec.getLsbD_xor]
        cases u.getLsbD k <;> cases v.getLsbD k <;> cases y.getLsbD k <;> rfl
      exact hXorCheck _ _ _
    · exact hOld.1 r hOldR

/-- Emit `r` rounds of `Keccak-p[1600, 12]`. -/
private def emitKeccakP12Loop (cur : Fin 25 → Nat) (st : SlabBuild) :
    Nat → (Fin 25 → Nat) × SlabBuild
  | 0 => (cur, st)
  | r + 1 =>
    let (mid, st1) := emitKeccakP12Loop cur st r
    emitKeccakRound mid (keccakRC12 r) st1

private theorem emitKeccakP12Loop_spec {tables : List ShoutTableDecl} {st : SlabBuild}
    (hPub : ∀ t ∈ tables, ∃ rows, t.source = .publicTable rows)
    (cur : Fin 25 → Nat) (hCur : ∀ j : Fin 25, cur j < st.nextWord)
    (hb : st.Bounded tables.length) :
    ∀ r,
      let (out, st') := emitKeccakP12Loop cur st r
      SlabStep st st' ∧ st'.Bounded tables.length ∧ (∀ j : Fin 25, out j < st'.nextWord) ∧
      (∀ w, st'.Sat tables w → (fun j => w (out j)) = keccakP12Loop (fun j => w (cur j)) r) ∧
      (∀ w, st.Sat tables w → ∃ w', (∀ k < st.nextWord, w' k = w k) ∧ st'.Sat tables w')
  | 0 => ⟨SlabStep.refl st, hb, hCur, fun _ _ => rfl, fun w hs => ⟨w, fun _ _ => rfl, hs⟩⟩
  | r + 1 => by
    have ih := emitKeccakP12Loop_spec hPub cur hCur hb r
    simp only [emitKeccakP12Loop]
    rcases hL : emitKeccakP12Loop cur st r with ⟨mid, st1⟩
    rw [hL] at ih; dsimp only at ih ⊢
    obtain ⟨hSt1, hBnd1, hMidB, hSnd1, hCmp1⟩ := ih
    have hRd := emitKeccakRound_spec hPub mid hMidB (keccakRC12 r) hBnd1
    rcases hR : emitKeccakRound mid (keccakRC12 r) st1 with ⟨out, st2⟩
    rw [hR] at hRd; dsimp only at hRd ⊢
    obtain ⟨hSt2, hBnd2, hOutB, hSnd2, hCmp2⟩ := hRd
    refine ⟨hSt1.trans hSt2, hBnd2, hOutB, ?_, ?_⟩
    · intro w hsat
      rw [hSnd2 w hsat, hSnd1 w (hSt2.sat hsat)]; rfl
    · intro w hsat
      obtain ⟨w1, hEq1, hSat1⟩ := hCmp1 w hsat
      obtain ⟨w2, hEq2, hSat2⟩ := hCmp2 w1 hSat1
      exact ⟨w2, fun k hk => (hEq2 k (Nat.lt_of_lt_of_le hk hSt1.le_next)).trans (hEq1 k hk), hSat2⟩

/-- Emit block `blk` absorption (`inState` XOR + 12 rounds of `Keccak-p[1600, 12]`). -/
private def emitSpongeAbsorb (srcWords : List Nat) (st : SlabBuild) :
    Nat → Option (Fin 25 → Nat) × SlabBuild
  | 0 => (none, st)
  | blk + 1 =>
    let (prevOpt, st1) := emitSpongeAbsorb srcWords st blk
    let inBase := st1.nextWord
    let inState : Fin 25 → Nat := fun i => inBase + i.val
    let st2 : SlabBuild := { st1 with nextWord := inBase + 25 }
    let inRows := (List.range 25).map fun i =>
      let msgLin := if i < 17 then membraneMsgWordLin srcWords (blk * 17 + i) else SlabLin.zero
      let rhs := match prevOpt with
        | none => msgLin
        | some po => msgLin.xor (SlabLin.word (po ⟨i % 25, by omega⟩))
      SlabAndRow.eqLin (SlabLin.word (inBase + i)) rhs
    let st3 : SlabBuild := { st2 with revAndRows := inRows ++ st2.revAndRows }
    let (outState, st4) := emitKeccakP12Loop inState st3 12
    (some outState, st4)

private theorem emitSpongeAbsorb_spec {tables : List ShoutTableDecl} {st : SlabBuild}
    (hPub : ∀ t ∈ tables, ∃ rows, t.source = .publicTable rows)
    (srcWords : List Nat) (hSrc : ∀ idx ∈ srcWords, idx < st.nextWord)
    (hNonEmpty : 0 < srcWords.length)
    (hb : st.Bounded tables.length) :
    ∀ k,
      let (outOpt, st') := emitSpongeAbsorb srcWords st k
      SlabStep st st' ∧ st'.Bounded tables.length ∧
      (∀ f, outOpt = some f → ∀ j : Fin 25, f j < st'.nextWord) ∧
      (k > 0 → outOpt.isSome = true) ∧
      (∀ (hid : List Word64) (salt : Vector Word64 4),
        k ≤ turboShakeNumBlocks (11 + 8 * (hid.length + 4)) →
        (∀ w, srcWords.map w = hid ++ salt.toList → st'.Sat tables w →
          (match outOpt with
           | none => zeroKeccakState
           | some f => fun j => w (f j)) =
          turboShakeAbsorb domainMembraneV1 (encodeMembranePreimage hid salt) k) ∧
        (∀ w, srcWords.map w = hid ++ salt.toList → st.Sat tables w →
          ∃ w', (∀ m < st.nextWord, w' m = w m) ∧ st'.Sat tables w'))
  | 0 => ⟨SlabStep.refl st, hb, (fun _ h => nomatch h), (fun h => nomatch h),
      fun _ _ _ => ⟨fun _ _ _ => rfl, fun w _ hs => ⟨w, fun _ _ => rfl, hs⟩⟩⟩
  | blk + 1 => by
    have ih := emitSpongeAbsorb_spec hPub srcWords hSrc hNonEmpty hb blk
    simp only [emitSpongeAbsorb]
    rcases hPrev : emitSpongeAbsorb srcWords st blk with ⟨prevOpt, st1⟩
    rw [hPrev] at ih; dsimp only at ih ⊢
    obtain ⟨hSt1, hBnd1, hPrevB, _, hSem1⟩ := ih
    let inBase := st1.nextWord
    let inState : Fin 25 → Nat := fun i => inBase + i.val
    let inRows := (List.range 25).map fun i =>
      let msgLin := if i < 17 then membraneMsgWordLin srcWords (blk * 17 + i) else SlabLin.zero
      let rhs := match (generalizing := false) prevOpt with
        | none => msgLin
        | some po => msgLin.xor (SlabLin.word (po ⟨i % 25, by omega⟩))
      SlabAndRow.eqLin (SlabLin.word (inBase + i)) rhs
    let st3 : SlabBuild := { st1 with nextWord := inBase + 25, revAndRows := inRows ++ st1.revAndRows }
    have hSt13 : SlabStep st1 st3 :=
      ⟨by dsimp only [st3, inBase]; omega, fun r hr => List.mem_append_right _ hr, fun _ h => h, fun _ h => h⟩
    have hSrc1 : ∀ idx ∈ srcWords, idx < st1.nextWord :=
      fun idx hi => Nat.lt_of_lt_of_le (hSrc idx hi) hSt1.le_next
    have hBnd3 : st3.Bounded tables.length := by
      have hb25 := alloc_bounded hBnd1 25
      refine ⟨fun r hr => ?_, hb25.2.1, hb25.2.2⟩
      rcases List.mem_append.mp hr with hNew | hOld
      · rcases List.mem_map.mp hNew with ⟨i, hi, rfl⟩
        have hi25 : i < 25 := List.mem_range.mp hi
        dsimp only [st3, inBase]
        apply slabAndRow_bounded_eqLin (slabLin_bounded_word (by omega))
        have hMsgB : (if i < 17 then membraneMsgWordLin srcWords (blk * 17 + i) else SlabLin.zero).Bounded (st1.nextWord + 25) := by
          split
          · exact slabLin_bounded_mono (by omega) (membraneMsgWordLin_bounded hSrc1 hNonEmpty _)
          · exact slabLin_bounded_zero _
        cases hP : prevOpt with
        | none => exact hMsgB
        | some po =>
          exact slabLin_bounded_xor hMsgB (slabLin_bounded_word (Nat.lt_of_lt_of_le (hPrevB po hP _) (by omega)))
      · exact hb25.1 r hOld
    have hInB : ∀ j : Fin 25, inState j < st3.nextWord := fun j => by dsimp only [inState, st3, inBase]; omega
    have hP12 := emitKeccakP12Loop_spec hPub inState hInB hBnd3 12
    rcases hLoop : emitKeccakP12Loop inState st3 12 with ⟨outState, st4⟩
    rw [hLoop] at hP12; dsimp only at hP12 ⊢
    obtain ⟨hSt34, hBnd4, hOutB, hSnd4, hCmp4⟩ := hP12
    refine ⟨hSt1.trans (hSt13.trans hSt34), hBnd4, fun f hf => by cases hf; exact hOutB, fun _ => rfl, ?_⟩
    intro hid salt hkLe
    obtain ⟨hPrevSnd, hPrevCmp⟩ := hSem1 hid salt (by omega)
    constructor
    · intro w hMap hSat4
      have hSat3 := hSt34.sat hSat4
      have hSat1 := hSt13.sat hSat3
      have hPrevEq := hPrevSnd w hMap hSat1
      have hInEq : (fun j : Fin 25 => w (inState j)) =
          (fun j : Fin 25 =>
            if j.val < 17 then
              turboShakeAbsorb domainMembraneV1 (encodeMembranePreimage hid salt) blk j ^^^
                turboShakeRateWord domainMembraneV1 (encodeMembranePreimage hid salt) (blk * 17 + j.val)
            else turboShakeAbsorb domainMembraneV1 (encodeMembranePreimage hid salt) blk j) := by
        funext j
        have hMem : SlabAndRow.eqLin (SlabLin.word (inBase + j.val))
            (match (generalizing := false) prevOpt with
             | none => if j.val < 17 then membraneMsgWordLin srcWords (blk * 17 + j.val) else SlabLin.zero
             | some po => (if j.val < 17 then membraneMsgWordLin srcWords (blk * 17 + j.val) else SlabLin.zero).xor
                 (SlabLin.word (po ⟨j.val % 25, by omega⟩))) ∈ st3.revAndRows :=
          List.mem_append_left _ (List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, rfl⟩)
        have hr := hSat3.1 _ hMem
        rw [slabAndRow_sat_eqLin_iff, slabLin_eval_word] at hr
        have hPrevJ : (match (generalizing := false) prevOpt with | none => 0#64 | some po => w (po ⟨j.val % 25, by omega⟩)) =
            turboShakeAbsorb domainMembraneV1 (encodeMembranePreimage hid salt) blk j := by
          have hjMod : (⟨j.val % 25, by omega⟩ : Fin 25) = j := by
            ext; exact Nat.mod_eq_of_lt j.isLt
          cases hP : prevOpt with
          | none => rw [hP] at hPrevEq; exact congrFun hPrevEq j
          | some po => rw [hP] at hPrevEq; rw [hjMod]; exact congrFun hPrevEq j
        by_cases h17 : j.val < 17
        · have hRate := membraneMsgWordLin_eval_eq hid salt srcWords w hMap (blk * 17 + j.val)
            (by have : (blk + 1) * 17 ≤ turboShakeNumBlocks (11 + 8 * (hid.length + 4)) * 17 :=
                  Nat.mul_le_mul_right 17 hkLe
                omega)
          simp only [h17, ↓reduceIte, inState] at hr ⊢
          cases hP : prevOpt with
          | none =>
            rw [hP] at hr hPrevJ
            rw [hr, hRate, ← hPrevJ, BitVec.zero_xor]
          | some po =>
            rw [hP] at hr hPrevJ
            dsimp only at hPrevJ
            rw [slabLin_eval_xor, slabLin_eval_word] at hr
            rw [hr, hRate, hPrevJ, BitVec.xor_comm]
        · simp only [h17, ↓reduceIte, inState] at hr ⊢
          cases hP : prevOpt with
          | none =>
            rw [hP] at hr hPrevJ
            rw [hr, slabLin_eval_zero, ← hPrevJ]
          | some po =>
            rw [hP] at hr hPrevJ
            dsimp only at hPrevJ
            rw [slabLin_eval_xor, slabLin_eval_zero, slabLin_eval_word, BitVec.zero_xor] at hr
            rw [hr, hPrevJ]
      rw [hSnd4 w hSat4, hInEq]
      rfl
    · intro w hMap hSat0
      obtain ⟨w1, hEq1, hSat1⟩ := hPrevCmp w hMap hSat0
      let w3 : Nat → Word64 := fun m =>
        if h : inBase ≤ m ∧ m < inBase + 25 then
          let i := m - inBase
          let msgLin := if i < 17 then membraneMsgWordLin srcWords (blk * 17 + i) else SlabLin.zero
          let rhs := match (generalizing := false) prevOpt with
            | none => msgLin
            | some po => msgLin.xor (SlabLin.word (po ⟨i % 25, by omega⟩))
          rhs.eval w1
        else w1 m
      have hEq13 : ∀ m < st1.nextWord, w3 m = w1 m := fun m hm => by
        simp [w3, inBase, show ¬ (st1.nextWord ≤ m ∧ m < st1.nextWord + 25) by omega]
      have hOld1 := (slabBuild_sat_congr hPub hBnd1 hEq13).mp hSat1
      have hSat3 : st3.Sat tables w3 := by
        refine ⟨fun r hr => ?_, hOld1.2.1, hOld1.2.2⟩
        rcases List.mem_append.mp hr with hNew | hOldR
        · rcases List.mem_map.mp hNew with ⟨i, hi, rfl⟩
          have hi25 : i < 25 := List.mem_range.mp hi
          rw [slabAndRow_sat_eqLin_iff, slabLin_eval_word]
          have hW3 : w3 (inBase + i) =
              (match (generalizing := false) prevOpt with
               | none => if i < 17 then membraneMsgWordLin srcWords (blk * 17 + i) else SlabLin.zero
               | some po => (if i < 17 then membraneMsgWordLin srcWords (blk * 17 + i) else SlabLin.zero).xor
                   (SlabLin.word (po ⟨i % 25, by omega⟩))).eval w1 := by
            simp [w3, hi25]
          rw [hW3]
          have hRhsB : (match (generalizing := false) prevOpt with
              | none => if i < 17 then membraneMsgWordLin srcWords (blk * 17 + i) else SlabLin.zero
              | some po => (if i < 17 then membraneMsgWordLin srcWords (blk * 17 + i) else SlabLin.zero).xor
                  (SlabLin.word (po ⟨i % 25, by omega⟩))).Bounded st1.nextWord := by
            have hMB : (if i < 17 then membraneMsgWordLin srcWords (blk * 17 + i) else SlabLin.zero).Bounded st1.nextWord := by
              split; exact membraneMsgWordLin_bounded hSrc1 hNonEmpty _; exact slabLin_bounded_zero _
            cases hP : prevOpt with
            | none => exact hMB
            | some po => exact slabLin_bounded_xor hMB (slabLin_bounded_word (hPrevB po hP _))
          exact (slabLin_eval_congr hRhsB hEq13).symm
        · exact hOld1.1 r hOldR
      obtain ⟨w4, hEq34, hSat4⟩ := hCmp4 w3 hSat3
      refine ⟨w4, fun m hm => ?_, hSat4⟩
      have hm1 : m < st1.nextWord := Nat.lt_of_lt_of_le hm hSt1.le_next
      have hm3 : m < st3.nextWord := Nat.lt_of_lt_of_le hm1 hSt13.le_next
      rw [hEq34 m hm3, hEq13 m hm1, hEq1 m hm]

/-- The commitment to `hidden ++ salt`, as 7 words, the last one 16 bits. -/
def emitMembraneCommitmentSponge (hiddenWords saltWords : List Nat) (st : SlabBuild) :
    List Nat × SlabBuild :=
  let srcWords := hiddenWords ++ saltWords
  let numBlocks := turboShakeNumBlocks (11 + 8 * srcWords.length)
  let (outOpt, st1) := emitSpongeAbsorb srcWords st numBlocks
  match outOpt with
  | none => ([], st1)
  | some finalState =>
    let (w6Masked, st2) := emitMaskLow16 (finalState ⟨6, by decide⟩) st1
    ([finalState ⟨0, by decide⟩, finalState ⟨1, by decide⟩, finalState ⟨2, by decide⟩,
      finalState ⟨3, by decide⟩, finalState ⟨4, by decide⟩, finalState ⟨5, by decide⟩,
      w6Masked], st2)

private theorem emitMembraneCommitmentSponge_spec {tables : List ShoutTableDecl} {st : SlabBuild}
    (hPub : ∀ t ∈ tables, ∃ rows, t.source = .publicTable rows)
    (hiddenWords saltWords : List Nat)
    (hHid : ∀ idx ∈ hiddenWords, idx < st.nextWord)
    (hSalt : ∀ idx ∈ saltWords, idx < st.nextWord)
    (hSaltLen : saltWords.length = 4)
    (hb : st.Bounded tables.length) :
    let (commitWords, st') := emitMembraneCommitmentSponge hiddenWords saltWords st
    SlabStep st st' ∧ st'.Bounded tables.length ∧
    commitWords.length = 7 ∧ (∀ idx ∈ commitWords, idx < st'.nextWord) ∧
    (∀ (hid : List Word64) (salt : Vector Word64 4),
      hid.length = hiddenWords.length →
      (∀ w, hiddenWords.map w = hid → saltWords.map w = salt.toList → st'.Sat tables w →
        commitWords.map w = Dsig.Digest50.toWords (commitMembraneState turboShake12Membrane hid salt)) ∧
      (∀ w, hiddenWords.map w = hid → saltWords.map w = salt.toList → st.Sat tables w →
        ∃ w', (∀ m < st.nextWord, w' m = w m) ∧ st'.Sat tables w')) := by
  let srcWords := hiddenWords ++ saltWords
  have hSrc : ∀ idx ∈ srcWords, idx < st.nextWord := by
    intro idx hi; rcases List.mem_append.mp hi with h | h; exact hHid idx h; exact hSalt idx h
  have hNonEmpty : 0 < srcWords.length := by simp [srcWords, hSaltLen]
  let numBlocks := turboShakeNumBlocks (11 + 8 * srcWords.length)
  have hNumPos : 0 < numBlocks := by unfold numBlocks turboShakeNumBlocks; omega
  have hAbs := emitSpongeAbsorb_spec hPub srcWords hSrc hNonEmpty hb numBlocks
  simp only [emitMembraneCommitmentSponge]
  rcases hA : emitSpongeAbsorb srcWords st numBlocks with ⟨outOpt, st1⟩
  rw [hA] at hAbs; dsimp only at hAbs ⊢
  obtain ⟨hSt1, hBnd1, hOutB, hIsSome, hSem1⟩ := hAbs
  cases hO : outOpt with
  | none =>
    have := hIsSome hNumPos; rw [hO] at this; cases this
  | some finalState =>
    dsimp only
    have hFSB : ∀ j : Fin 25, finalState j < st1.nextWord := hOutB finalState hO
    have hMask := emitMaskLow16_spec hPub (hFSB ⟨6, by decide⟩) hBnd1
    rcases hM : emitMaskLow16 (finalState ⟨6, by decide⟩) st1 with ⟨w6Masked, st2⟩
    rw [hM] at hMask; dsimp only at hMask ⊢
    obtain ⟨hSt2, hBnd2, hW6B, hMaskSnd, hMaskCmp⟩ := hMask
    refine ⟨hSt1.trans hSt2, hBnd2, rfl, ?_, ?_⟩
    · intro idx hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Nat.lt_of_lt_of_le (hFSB ⟨0, by decide⟩) hSt2.le_next
      · exact Nat.lt_of_lt_of_le (hFSB ⟨1, by decide⟩) hSt2.le_next
      · exact Nat.lt_of_lt_of_le (hFSB ⟨2, by decide⟩) hSt2.le_next
      · exact Nat.lt_of_lt_of_le (hFSB ⟨3, by decide⟩) hSt2.le_next
      · exact Nat.lt_of_lt_of_le (hFSB ⟨4, by decide⟩) hSt2.le_next
      · exact Nat.lt_of_lt_of_le (hFSB ⟨5, by decide⟩) hSt2.le_next
      · exact hW6B
    · intro hid salt hHidLen
      have hSrcLen : srcWords.length = hid.length + 4 := by
        simp [srcWords, hHidLen, hSaltLen]
      have hBlocksEq : numBlocks = turboShakeNumBlocks (11 + 8 * (hid.length + 4)) := by
        simp [numBlocks, hSrcLen]
      obtain ⟨hAbsSnd, hAbsCmp⟩ := hSem1 hid salt (by omega)
      constructor
      · intro w hHMap hSMap hSat2
        have hSrcMap : srcWords.map w = hid ++ salt.toList := by
          simp [srcWords, List.map_append, hHMap, hSMap]
        have hSat1 := hSt2.sat hSat2
        have hStEq := hAbsSnd w hSrcMap hSat1
        rw [hO] at hStEq
        have hW6 := hMaskSnd w hSat2
        let d := commitMembraneState turboShake12Membrane hid salt
        have hMsgLen : (encodeMembranePreimage hid salt).length = 11 + 8 * (hid.length + 4) :=
          encodeMembranePreimage_len hid salt
        have hDEq : Dsig.Digest50.ofWords (w (finalState ⟨0, by decide⟩)) (w (finalState ⟨1, by decide⟩))
            (w (finalState ⟨2, by decide⟩)) (w (finalState ⟨3, by decide⟩))
            (w (finalState ⟨4, by decide⟩)) (w (finalState ⟨5, by decide⟩))
            (w (finalState ⟨6, by decide⟩)) = d := by
          unfold d commitMembraneState turboShake12Membrane turboShake12
          rw [hMsgLen, ← hBlocksEq]
          simp only [← congrFun hStEq]
        have hWords := (wordsToDigest50_eq_digest50_iff _ _ _ _ _ _ _ d).mpr hDEq
        rcases hWords with ⟨h0, h1, h2, h3, h4, h5, h6⟩
        simp only [List.map_cons, List.map_nil]
        rw [h0, h1, h2, h3, h4, h5, hW6, h6]
        unfold Dsig.Digest50.toWords; rfl
      · intro w hHMap hSMap hSat0
        have hSrcMap : srcWords.map w = hid ++ salt.toList := by
          simp [srcWords, List.map_append, hHMap, hSMap]
        obtain ⟨w1, hEq1, hSat1⟩ := hAbsCmp w hSrcMap hSat0
        obtain ⟨w2, hEq2, hSat2⟩ := hMaskCmp w1 hSat1
        exact ⟨w2, fun m hm => (hEq2 m (Nat.lt_of_lt_of_le hm hSt1.le_next)).trans (hEq1 m hm), hSat2⟩

/-! ## 6. Tables and expressions -/

/-- The first of `k, k + 2, …` with `n ≤ 2 ^ k`, within `fuel` steps. -/
def evenLog2AtLeast2Aux (n : Nat) (k : Nat) : Nat → Nat
  | 0 => k
  | fuel + 1 => if n ≤ 2 ^ k then k else evenLog2AtLeast2Aux n (k + 2) fuel

/-- The least even `k ≥ 2` with `n ≤ 2 ^ k`. Lookup addresses are read in base-4 digits. -/
def evenLog2AtLeast2 (n : Nat) : Nat :=
  evenLog2AtLeast2Aux n 2 n

private theorem evenLog2AtLeast2Aux_ge2 (n k fuel : Nat) (hk : 2 ≤ k) :
    2 ≤ evenLog2AtLeast2Aux n k fuel := by
  induction fuel generalizing k with
  | zero => exact hk
  | succ f ih =>
    unfold evenLog2AtLeast2Aux
    split
    · exact hk
    · exact ih (k + 2) (by omega)

private theorem evenLog2AtLeast2Aux_even (n k fuel : Nat) (hk : k % 2 = 0) :
    evenLog2AtLeast2Aux n k fuel % 2 = 0 := by
  induction fuel generalizing k with
  | zero => exact hk
  | succ f ih =>
    unfold evenLog2AtLeast2Aux
    split
    · exact hk
    · exact ih (k + 2) (by omega)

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
  have h1 := pow2_ge_add (2 + 2 * n)
  omega

theorem evenLog2AtLeast2_ge2 (n : Nat) : 2 ≤ evenLog2AtLeast2 n :=
  evenLog2AtLeast2Aux_ge2 n 2 n (Nat.le_refl 2)

theorem evenLog2AtLeast2_even (n : Nat) : evenLog2AtLeast2 n % 2 = 0 :=
  evenLog2AtLeast2Aux_even n 2 n rfl

/-- All tables in one array of `2 ^ lutLogK` words, with the offset and length of each. -/
structure FlatTableInfo where
  offsets : List Nat
  lengths : List Nat
  flatPadded : List Word64
  lutLogK : Nat
  deriving DecidableEq, Repr

private def flattenAux (accOff : Nat) : List (List Word64) → List Nat × List Nat × List Word64
  | [] => ([], [], [])
  | t :: ts =>
    let (offs, lens, flat) := flattenAux (accOff + t.length) ts
    (accOff :: offs, t.length :: lens, t ++ flat)

/-- Concatenate the tables and pad with zeros. -/
def flattenTables (tables : List (List Word64)) : FlatTableInfo :=
  let (offs, lens, flat) := flattenAux 0 tables
  let logK := evenLog2AtLeast2 flat.length
  let padded := flat ++ List.replicate (2 ^ logK - flat.length) 0#64
  ⟨offs, lens, padded, logK⟩

/-- The lookup table of the circuit. -/
def FlatTableInfo.toShoutDecl (info : FlatTableInfo) : ShoutTableDecl :=
  ⟨info.lutLogK, 1, .publicTable (info.flatPadded.map fun v => [v])⟩

private theorem flattenAux_spec :
    ∀ (tables : List (List Word64)) (accOff : Nat),
      let (offs, lens, flat) := flattenAux accOff tables
      offs.length = tables.length ∧
      lens.length = tables.length ∧
      (∀ tid, tid < tables.length →
        lens.getD tid 0 = (tables[tid]?.getD []).length ∧
        offs.getD tid 0 + lens.getD tid 0 ≤ accOff + flat.length ∧
        accOff ≤ offs.getD tid 0 ∧
        ∀ idx < (tables[tid]?.getD []).length,
          flat.getD (offs.getD tid 0 - accOff + idx) 0#64 = (tables[tid]?.getD []).getD idx 0#64) ∧
      (∀ tid, tables.length ≤ tid → lens.getD tid 0 = 0 ∧ offs.getD tid 0 = 0)
  | [], accOff => by
    refine ⟨rfl, rfl, (fun tid ht => nomatch ht), fun tid _ => ⟨rfl, rfl⟩⟩
  | t :: ts, accOff => by
    have ih := flattenAux_spec ts (accOff + t.length)
    simp only [flattenAux]
    rcases hF : flattenAux (accOff + t.length) ts with ⟨offs, lens, flat⟩
    rw [hF] at ih; dsimp only at ih ⊢
    obtain ⟨hOL, hLL, hIn, hOut⟩ := ih
    refine ⟨by simp [hOL], by simp [hLL], ?_, ?_⟩
    · intro tid htid
      cases tid with
      | zero =>
        refine ⟨rfl, by simp, Nat.le_refl _, fun idx hidx => ?_⟩
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
          Nat.sub_self, Nat.zero_add] at hidx ⊢
        rw [List.getElem?_append_left hidx]
      | succ k =>
        have hk : k < ts.length := by simp at htid; omega
        obtain ⟨hLenK, hBoundK, hGeK, hReadK⟩ := hIn k hk
        refine ⟨hLenK, ?_, ?_, fun idx hidx => ?_⟩
        · simp only [List.length_append, List.getD, List.getElem?_cons_succ] at hBoundK ⊢; omega
        · simp only [List.getD, List.getElem?_cons_succ] at hGeK ⊢; omega
        · have hOffEq : (accOff :: offs).getD (k + 1) 0 = offs.getD k 0 := rfl
          have hTblEq : (t :: ts)[k + 1]?.getD [] = ts[k]?.getD [] := rfl
          rw [hTblEq] at hidx ⊢
          rw [hOffEq]
          have hSub : offs.getD k 0 - accOff + idx = t.length + (offs.getD k 0 - (accOff + t.length) + idx) := by
            omega
          rw [hSub, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
            Nat.add_sub_cancel_left]
          simpa [List.getD_eq_getElem?_getD] using hReadK idx hidx
    · intro tid htid
      cases tid with
      | zero => simp at htid
      | succ k => exact hOut k (by simp at htid; omega)

private theorem flattenTables_spec (tables : List (List Word64)) :
    let info := flattenTables tables
    info.flatPadded.length = 2 ^ info.lutLogK ∧
    info.toShoutDecl.WF 0 ∧
    (∀ tid, info.offsets.getD tid 0 + info.lengths.getD tid 0 ≤ 2 ^ info.lutLogK) ∧
    (∀ tid (k : Word64),
      lutInBounds tables tid k = decide (k.toNat < info.lengths.getD tid 0)) ∧
    (∀ tid (k : Word64), k.toNat < info.lengths.getD tid 0 →
      info.flatPadded.getD (info.offsets.getD tid 0 + k.toNat) 0#64 = lutRead tables tid k) := by
  have hAux := flattenAux_spec tables 0
  rcases hF : flattenAux 0 tables with ⟨offs, lens, flat⟩
  simp only [flattenTables, FlatTableInfo.toShoutDecl, hF] at hAux ⊢
  obtain ⟨_, _, hIn, hOut⟩ := hAux
  have hPow : flat.length ≤ 2 ^ evenLog2AtLeast2 flat.length := evenLog2AtLeast2_le_pow flat.length
  have hPadLen : (flat ++ List.replicate (2 ^ evenLog2AtLeast2 flat.length - flat.length) 0#64).length =
      2 ^ evenLog2AtLeast2 flat.length := by
    simp [List.length_append, List.length_replicate]; omega
  refine ⟨hPadLen, ⟨by dsimp only; decide, by simp only [List.length_map]; exact hPadLen, fun r hr => by
      rcases List.mem_map.mp hr with ⟨_, _, rfl⟩; rfl⟩, ?_, ?_, ?_⟩
  · intro tid
    by_cases ht : tid < tables.length
    · have hB := (hIn tid ht).2.1; omega
    · have ⟨hL, hO⟩ := hOut tid (by omega); omega
  · intro tid k
    by_cases ht : tid < tables.length
    · have hLen := (hIn tid ht).1
      simp only [lutInBounds, List.getElem?_eq_getElem ht, Option.getD_some] at hLen ⊢
      rw [hLen]
    · have hLen := (hOut tid (by omega)).1
      have hNone : tables[tid]? = none := List.getElem?_eq_none (by omega)
      rw [hLen]
      simp [lutInBounds, hNone]
  · intro tid k hk
    by_cases ht : tid < tables.length
    · obtain ⟨hLen, hBnd, _, hRead⟩ := hIn tid ht
      have hk' : k.toNat < (tables[tid]?.getD []).length := by omega
      have hSumLt : offs.getD tid 0 + k.toNat < flat.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hSumLt]
      have hR := hRead k.toNat hk'
      simp only [Nat.sub_zero, List.getD_eq_getElem?_getD] at hR ⊢
      rw [hR]
      simp [lutRead, List.getElem?_eq_getElem ht]
    · have hL := (hOut tid (by omega)).1
      omega

/-- Emit an expression and return the word holding its value. `enWord` is a bit that is 1 when the
expression is on the arms taken; a lookup is range-checked only then, and reads slot 0 otherwise. -/
def emitMembraneExpr (info : FlatTableInfo) (hiddenWords holeWords : List Nat)
    (enWord : Option Nat) : MembraneExpr → SlabBuild → Nat × SlabBuild
  | .pubStatic _, st => emitConst 0#64 st
  | .hiddenState i, st =>
    match hiddenWords[i]? with
    | some wIdx => (wIdx, st)
    | none => emitConst 0#64 st
  | .hole i, st =>
    match holeWords[i]? with
    | some wIdx => (wIdx, st)
    | none => emitConst 0#64 st
  | .const64 v, st => emitConst v st
  | .binOp op a b, st =>
    let (wa, st1) := emitMembraneExpr info hiddenWords holeWords enWord a st
    let (wb, st2) := emitMembraneExpr info hiddenWords holeWords enWord b st1
    match op with
    | .add64 => emitAdd64 wa wb st2
    | .sub64 => emitSub64 wa wb st2
    | .mul64 => emitMul64 wa wb st2
    | .and64 => emitAnd64 wa wb st2
    | .or64 => emitOr64 wa wb st2
    | .xor64 => emitXor64 wa wb st2
    | .ltu64 => emitLtu64 wa wb st2
    | .eq64 => emitEq64 wa wb st2
  | .shiftOp op a k, st =>
    let (wa, st1) := emitMembraneExpr info hiddenWords holeWords enWord a st
    emitShift64 op wa k st1
  | .gamma c t f, st =>
    let (wc, st1) := emitMembraneExpr info hiddenWords holeWords enWord c st
    let (nzBit, nzMask, st2) := emitNonzeroBitAndMask wc st1
    let (enT, enF, st3) := match enWord with
      | none =>
        let (nf, st2a) := emitNotBit nzBit st2
        (nzBit, nf, st2a)
      | some en =>
        let (et, st2a) := emitAnd64 en nzBit st2
        let (ef, st2b) := emitAndNotBit en nzBit st2a
        (et, ef, st2b)
    let (wt, st4) := emitMembraneExpr info hiddenWords holeWords (some enT) t st3
    let (wf, st5) := emitMembraneExpr info hiddenWords holeWords (some enF) f st4
    emitMux nzMask wt wf st5
  | .lutLookup tid idx, st =>
    let (wIdx, st1) := emitMembraneExpr info hiddenWords holeWords enWord idx st
    let tblLen := info.lengths.getD tid 0
    let tblOff := info.offsets.getD tid 0
    let (inBounds, st2) := emitLtu64Const wIdx (BitVec.ofNat 64 tblLen) st1
    let st3 := match enWord with
      | none => pushAnd (SlabAndRow.eqLin (SlabLin.word inBounds) (SlabLin.const 1#64)) st2
      | some en => pushAnd ⟨SlabLin.word en, (SlabLin.word inBounds).xor (SlabLin.const 1#64), SlabLin.zero⟩ st2
    let (globalAddr, st4) := emitAdd64Const wIdx (BitVec.ofNat 64 tblOff) st3
    let (effAddr, st5) := match enWord with
      | none => (globalAddr, st4)
      | some en =>
        let (mask, st4a) := emitBit0ToMask en st4
        let (zeroW, st4b) := emitConst 0#64 st4a
        emitMux mask globalAddr zeroW st4b
    let valW := st5.nextWord
    let st6 : SlabBuild := { st5 with nextWord := valW + 1 }
    let st7 := pushShout ⟨0, SlabLin.word effAddr, [SlabLin.word valW]⟩ st6
    (valW, st7)

private def EnActive (enWord : Option Nat) (w : Nat → Word64) : Prop :=
  match enWord with
  | none => True
  | some en => w en = 1#64

private def EnIsBool (enWord : Option Nat) (w : Nat → Word64) : Prop :=
  match enWord with
  | none => True
  | some en => w en = 0#64 ∨ w en = 1#64

private def EnBounded (enWord : Option Nat) (n : Nat) : Prop :=
  match enWord with
  | none => True
  | some en => en < n

/-- The two arms reuse the nonzero bit and a fresh negation, or allocate
two fresh conjunctions. Neither allocation depends on the parent bit's value. -/
private theorem gamma_enables_bounded (cond : Nat) (st : SlabBuild) (parent : Option Nat) :
    let (nz, _, st₂) := emitNonzeroBitAndMask cond st
    let (et, ef, st₃) := match parent with
      | none =>
        let (nf, st') := emitNotBit nz st₂
        (nz, nf, st')
      | some en =>
        let (t, st') := emitAnd64 en nz st₂
        let (f, st'') := emitAndNotBit en nz st'
        (t, f, st'')
    EnBounded (some et) st₃.nextWord ∧ EnBounded (some ef) st₃.nextWord := by
  cases parent <;>
    simp only [emitNonzeroBitAndMask, emitNotBit, emitAnd64, emitAndNotBit, pushAnd, EnBounded] <;>
    constructor <;> omega

private theorem enBounded_mono {enWord : Option Nat} {m n : Nat} (h : m ≤ n) (hb : EnBounded enWord m) :
    EnBounded enWord n := by
  cases enWord with
  | none => trivial
  | some en => exact Nat.lt_of_lt_of_le hb h

private theorem emitMembraneExpr_spec (tables : List (List Word64))
    (hLogK : (flattenTables tables).lutLogK < 64)
    (hiddenWords holeWords : List Nat) :
    let info := flattenTables tables
    let shoutTbls := [info.toShoutDecl]
    ∀ (e : MembraneExpr) (enWord : Option Nat) (st : SlabBuild),
      (∀ idx ∈ hiddenWords, idx < st.nextWord) →
      (∀ idx ∈ holeWords, idx < st.nextWord) →
      EnBounded enWord st.nextWord →
      st.Bounded 1 →
      let (out, st') := emitMembraneExpr info hiddenWords holeWords enWord e st
      SlabStep st st' ∧ st'.Bounded 1 ∧ out < st'.nextWord ∧
      (∀ (hid holes : List Word64) (w : Nat → Word64),
        hiddenWords.map w = hid → holeWords.map w = holes →
        EnIsBool enWord w → st'.Sat shoutTbls w →
        EnActive enWord w →
          w out = evalMembraneExpr tables [] hid holes e ∧
          membraneLutSafe tables [] hid holes e = true) ∧
      (∀ (hid holes : List Word64) (w : Nat → Word64),
        hiddenWords.map w = hid → holeWords.map w = holes →
        EnIsBool enWord w → st.Sat shoutTbls w →
        (EnActive enWord w → membraneLutSafe tables [] hid holes e = true) →
        ∃ w', (∀ k < st.nextWord, w' k = w k) ∧ st'.Sat shoutTbls w') := by
  intro info shoutTbls e
  have hPub : ∀ t ∈ shoutTbls, ∃ rows, t.source = .publicTable rows := by
    intro t ht; simp [shoutTbls, FlatTableInfo.toShoutDecl] at ht; subst ht; exact ⟨_, rfl⟩
  have hFlat : info.flatPadded.length = 2 ^ info.lutLogK ∧
      info.toShoutDecl.WF 0 ∧
      (∀ tid, info.offsets.getD tid 0 + info.lengths.getD tid 0 ≤ 2 ^ info.lutLogK) ∧
      (∀ tid (k : Word64), lutInBounds tables tid k = decide (k.toNat < info.lengths.getD tid 0)) ∧
      (∀ tid (k : Word64), k.toNat < info.lengths.getD tid 0 →
        info.flatPadded.getD (info.offsets.getD tid 0 + k.toNat) 0#64 = lutRead tables tid k) :=
    flattenTables_spec tables
  obtain ⟨hPadLen, _, hOffLenLe, hLutBnd, hFlatRead⟩ := hFlat
  have hPowLt64 : 2 ^ info.lutLogK < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hLogK
  induction e with
  | pubStatic i =>
    intro enWord st _ _ _ hb
    have hC := emitConst_spec hPub 0#64 st hb
    rcases hEc : emitConst 0#64 st with ⟨out, st'⟩
    rw [hEc] at hC; simp only [emitMembraneExpr, hEc]
    obtain ⟨hSt, hBnd, hOut, hSnd, hCmp⟩ := hC
    exact ⟨hSt, hBnd, hOut, fun _ _ w _ _ _ hSat _ => ⟨hSnd w hSat, rfl⟩,
      fun _ _ w _ _ _ hSat _ => hCmp w hSat⟩
  | const64 v =>
    intro enWord st _ _ _ hb
    have hC := emitConst_spec hPub v st hb
    rcases hEc : emitConst v st with ⟨out, st'⟩
    rw [hEc] at hC; simp only [emitMembraneExpr, hEc]
    obtain ⟨hSt, hBnd, hOut, hSnd, hCmp⟩ := hC
    exact ⟨hSt, hBnd, hOut, fun _ _ w _ _ _ hSat _ => ⟨hSnd w hSat, rfl⟩,
      fun _ _ w _ _ _ hSat _ => hCmp w hSat⟩
  | hiddenState i =>
    intro enWord st hHid _ _ hb
    simp only [emitMembraneExpr]
    cases hGet : hiddenWords[i]? with
    | some wIdx =>
      have hi : i < hiddenWords.length :=
        Decidable.byContradiction fun hge => by rw [List.getElem?_eq_none (by omega)] at hGet; cases hGet
      have hwIdxB : wIdx < st.nextWord := hHid wIdx (List.mem_of_getElem? hGet)
      refine ⟨SlabStep.refl st, hb, hwIdxB, ?_, fun _ _ w _ _ _ hSat _ => ⟨w, fun _ _ => rfl, hSat⟩⟩
      intro hid holes w hHMap _ _ _ _
      have hElem := congrArg (fun l => l[i]?) hHMap
      rw [List.getElem?_map, hGet, Option.map_some] at hElem
      simp [evalMembraneExpr, membraneLutSafe, ← hElem]
    | none =>
      have hi : hiddenWords.length ≤ i :=
        Decidable.byContradiction fun hlt => by rw [List.getElem?_eq_getElem (by omega)] at hGet; cases hGet
      have hC := emitConst_spec hPub 0#64 st hb
      rcases hEc : emitConst 0#64 st with ⟨out, st'⟩
      rw [hEc] at hC; dsimp only at hC ⊢
      obtain ⟨hSt, hBnd, hOut, hSnd, hCmp⟩ := hC
      refine ⟨hSt, hBnd, hOut, ?_, fun _ _ w _ _ _ hSat _ => hCmp w hSat⟩
      intro hid holes w hHMap _ _ hSat _
      have hLen : hid.length = hiddenWords.length := by rw [← hHMap, List.length_map]
      simp [evalMembraneExpr, membraneLutSafe, List.getElem?_eq_none (by omega : hid.length ≤ i), hSnd w hSat]
  | hole i =>
    intro enWord st _ hHole _ hb
    simp only [emitMembraneExpr]
    cases hGet : holeWords[i]? with
    | some wIdx =>
      have hwIdxB : wIdx < st.nextWord := hHole wIdx (List.mem_of_getElem? hGet)
      refine ⟨SlabStep.refl st, hb, hwIdxB, ?_, fun _ _ w _ _ _ hSat _ => ⟨w, fun _ _ => rfl, hSat⟩⟩
      intro hid holes w _ hHoleMap _ _ _
      have hElem := congrArg (fun l => l[i]?) hHoleMap
      rw [List.getElem?_map, hGet, Option.map_some] at hElem
      simp [evalMembraneExpr, membraneLutSafe, ← hElem]
    | none =>
      have hi : holeWords.length ≤ i :=
        Decidable.byContradiction fun hlt => by rw [List.getElem?_eq_getElem (by omega)] at hGet; cases hGet
      have hC := emitConst_spec hPub 0#64 st hb
      rcases hEc : emitConst 0#64 st with ⟨out, st'⟩
      rw [hEc] at hC; dsimp only at hC ⊢
      obtain ⟨hSt, hBnd, hOut, hSnd, hCmp⟩ := hC
      refine ⟨hSt, hBnd, hOut, ?_, fun _ _ w _ _ _ hSat _ => hCmp w hSat⟩
      intro hid holes w _ hHoleMap _ hSat _
      have hLen : holes.length = holeWords.length := by rw [← hHoleMap, List.length_map]
      simp [evalMembraneExpr, membraneLutSafe, List.getElem?_eq_none (by omega : holes.length ≤ i), hSnd w hSat]
  | binOp op a b iha ihb =>
    intro enWord st hHid hHole hEnB hb
    have hA := iha enWord st hHid hHole hEnB hb
    simp only [emitMembraneExpr]
    rcases hEa : emitMembraneExpr info hiddenWords holeWords enWord a st with ⟨wa, st1⟩
    rw [hEa] at hA; dsimp only at hA ⊢
    obtain ⟨hSt1, hBnd1, hWaB, hSndA, hCmpA⟩ := hA
    have hHid1 : ∀ idx ∈ hiddenWords, idx < st1.nextWord := fun idx hi => Nat.lt_of_lt_of_le (hHid idx hi) hSt1.le_next
    have hHole1 : ∀ idx ∈ holeWords, idx < st1.nextWord := fun idx hi => Nat.lt_of_lt_of_le (hHole idx hi) hSt1.le_next
    have hEnB1 : EnBounded enWord st1.nextWord := enBounded_mono hSt1.le_next hEnB
    have hB := ihb enWord st1 hHid1 hHole1 hEnB1 hBnd1
    rcases hEb : emitMembraneExpr info hiddenWords holeWords enWord b st1 with ⟨wb, st2⟩
    rw [hEb] at hB; dsimp only at hB ⊢
    obtain ⟨hSt2, hBnd2, hWbB, hSndB, hCmpB⟩ := hB
    have hWaB2 : wa < st2.nextWord := Nat.lt_of_lt_of_le hWaB hSt2.le_next
    have hMapPreserve : ∀ {stX : SlabBuild} {l : List Nat} {w1 w2 : Nat → Word64},
        (∀ idx ∈ l, idx < stX.nextWord) → (∀ k < stX.nextWord, w2 k = w1 k) → l.map w2 = l.map w1 :=
      fun hL hEq => List.map_congr_left fun idx hi => hEq idx (hL idx hi)
    have hEnPreserve : ∀ {stX : SlabBuild} {w1 w2 : Nat → Word64},
        EnBounded enWord stX.nextWord → (∀ k < stX.nextWord, w2 k = w1 k) →
        (EnIsBool enWord w1 → EnIsBool enWord w2) ∧ (EnActive enWord w2 → EnActive enWord w1) := by
      intro stX w1 w2 hEB hEq
      cases enWord with
      | none => exact ⟨fun _ => trivial, fun _ => trivial⟩
      | some en => simp only [EnIsBool, EnActive, hEq en hEB]; exact ⟨id, id⟩
    -- Factor out the 8 binary operations cleanly via one shared lemma.
    have hOp :
        let (out, st3) := match (generalizing := false) op with
          | .add64 => emitAdd64 wa wb st2
          | .sub64 => emitSub64 wa wb st2
          | .mul64 => emitMul64 wa wb st2
          | .and64 => emitAnd64 wa wb st2
          | .or64  => emitOr64 wa wb st2
          | .xor64 => emitXor64 wa wb st2
          | .ltu64 => emitLtu64 wa wb st2
          | .eq64  => emitEq64 wa wb st2
        SlabStep st2 st3 ∧ st3.Bounded 1 ∧ out < st3.nextWord ∧
        (∀ w, st3.Sat shoutTbls w → w out = op.eval (w wa) (w wb)) ∧
        (∀ w, st2.Sat shoutTbls w → ∃ w', (∀ k < st2.nextWord, w' k = w k) ∧ st3.Sat shoutTbls w') := by
      cases op with
      | add64 =>
        have h := emitAdd64Lin_spec hPub (SlabLin.word wa) (SlabLin.word wb)
          (slabLin_bounded_word hWaB2) (slabLin_bounded_word hWbB)
          (fun _ ht => by simp [SlabLin.word] at ht; subst ht; rfl)
          (fun _ ht => by simp [SlabLin.word] at ht; subst ht; rfl) hBnd2
        simpa [shoutTbls, emitAdd64, WordLcnfBinOp.eval] using h
      | sub64 => simpa [shoutTbls, WordLcnfBinOp.eval] using emitSub64_spec hPub hWaB2 hWbB hBnd2
      | mul64 => simpa [shoutTbls, WordLcnfBinOp.eval] using emitMul64_spec hPub hWaB2 hWbB hBnd2
      | and64 => simpa [shoutTbls, WordLcnfBinOp.eval] using emitAnd64_spec hPub hWaB2 hWbB hBnd2
      | or64  => simpa [shoutTbls, WordLcnfBinOp.eval] using emitOr64_spec hPub hWaB2 hWbB hBnd2
      | xor64 => simpa [shoutTbls, WordLcnfBinOp.eval] using emitXor64_spec hPub hWaB2 hWbB hBnd2
      | ltu64 =>
        have h := emitLtu64Lin_spec hPub (SlabLin.word wa) (SlabLin.word wb)
          (slabLin_bounded_word hWaB2) (slabLin_bounded_word hWbB) hBnd2
        simpa [shoutTbls, emitLtu64, WordLcnfBinOp.eval] using h
      | eq64  => simpa [shoutTbls, WordLcnfBinOp.eval] using emitEq64_spec hPub hWaB2 hWbB hBnd2
    have hPost : ∀ (out : Nat) (st3 : SlabBuild),
        SlabStep st2 st3 → st3.Bounded 1 → out < st3.nextWord →
        (∀ w, st3.Sat shoutTbls w → w out = op.eval (w wa) (w wb)) →
        (∀ w, st2.Sat shoutTbls w → ∃ w', (∀ k < st2.nextWord, w' k = w k) ∧ st3.Sat shoutTbls w') →
        SlabStep st st3 ∧ st3.Bounded 1 ∧ out < st3.nextWord ∧
        (∀ (hid holes : List Word64) (w : Nat → Word64),
          hiddenWords.map w = hid → holeWords.map w = holes →
          EnIsBool enWord w → st3.Sat shoutTbls w → EnActive enWord w →
            w out = evalMembraneExpr tables [] hid holes (.binOp op a b) ∧
            membraneLutSafe tables [] hid holes (.binOp op a b) = true) ∧
        (∀ (hid holes : List Word64) (w : Nat → Word64),
          hiddenWords.map w = hid → holeWords.map w = holes →
          EnIsBool enWord w → st.Sat shoutTbls w →
          (EnActive enWord w → membraneLutSafe tables [] hid holes (.binOp op a b) = true) →
          ∃ w', (∀ k < st.nextWord, w' k = w k) ∧ st3.Sat shoutTbls w') := by
      intro out st3 hSt3 hBnd3 hOutB hOpSnd hOpCmp
      refine ⟨hSt1.trans (hSt2.trans hSt3), hBnd3, hOutB, ?_, ?_⟩
      · intro hid holes w hHMap hHoleMap hBool hSat3 hAct
        have hSat2 := hSt3.sat hSat3
        have hSat1 := hSt2.sat hSat2
        obtain ⟨hEvalA, hSafeA⟩ := hSndA hid holes w hHMap hHoleMap hBool hSat1 hAct
        obtain ⟨hEvalB, hSafeB⟩ := hSndB hid holes w hHMap hHoleMap hBool hSat2 hAct
        exact ⟨by rw [hOpSnd w hSat3, hEvalA, hEvalB]; rfl,
          by simp [membraneLutSafe, hSafeA, hSafeB]⟩
      · intro hid holes w hHMap hHoleMap hBool hSat0 hSafe
        have hSafeA : EnActive enWord w → membraneLutSafe tables [] hid holes a = true := by
          intro hAct; have := hSafe hAct; simp [membraneLutSafe] at this; exact this.1
        obtain ⟨w1, hEq1, hSat1⟩ := hCmpA hid holes w hHMap hHoleMap hBool hSat0 hSafeA
        have ⟨hBool1, hAct1⟩ := hEnPreserve hEnB hEq1
        have hHMap1 : hiddenWords.map w1 = hid := (hMapPreserve hHid hEq1).trans hHMap
        have hHoleMap1 : holeWords.map w1 = holes := (hMapPreserve hHole hEq1).trans hHoleMap
        have hSafeB : EnActive enWord w1 → membraneLutSafe tables [] hid holes b = true := by
          intro hAct; have := hSafe (hAct1 hAct); simp [membraneLutSafe] at this; exact this.2
        obtain ⟨w2, hEq2, hSat2⟩ := hCmpB hid holes w1 hHMap1 hHoleMap1 (hBool1 hBool) hSat1 hSafeB
        obtain ⟨w3, hEq3, hSat3⟩ := hOpCmp w2 hSat2
        refine ⟨w3, fun k hk => ?_, hSat3⟩
        have hk1 := Nat.lt_of_lt_of_le hk hSt1.le_next
        have hk2 := Nat.lt_of_lt_of_le hk1 hSt2.le_next
        rw [hEq3 k hk2, hEq2 k hk1, hEq1 k hk]
    cases op
    all_goals
      dsimp only at hOp ⊢
      obtain ⟨hSt3, hBnd3, hOutB, hOpSnd, hOpCmp⟩ := hOp
      exact hPost _ _ hSt3 hBnd3 hOutB hOpSnd hOpCmp
  | shiftOp op a k iha =>
    intro enWord st hHid hHole hEnB hb
    have hA := iha enWord st hHid hHole hEnB hb
    simp only [emitMembraneExpr]
    rcases hEa : emitMembraneExpr info hiddenWords holeWords enWord a st with ⟨wa, st1⟩
    rw [hEa] at hA; dsimp only at hA ⊢
    obtain ⟨hSt1, hBnd1, hWaB, hSndA, hCmpA⟩ := hA
    have hSh := emitShift64_spec hPub op hWaB k hBnd1
    rcases hEs : emitShift64 op wa k st1 with ⟨out, st2⟩
    rw [hEs] at hSh; dsimp only at hSh ⊢
    obtain ⟨hSt2, hBnd2, hOutB, hShSnd, hShCmp⟩ := hSh
    refine ⟨hSt1.trans hSt2, hBnd2, hOutB, ?_, ?_⟩
    · intro hid holes w hHMap hHoleMap hBool hSat2 hAct
      obtain ⟨hEvalA, hSafeA⟩ := hSndA hid holes w hHMap hHoleMap hBool (hSt2.sat hSat2) hAct
      exact ⟨by rw [hShSnd w hSat2, hEvalA]; rfl, hSafeA⟩
    · intro hid holes w hHMap hHoleMap hBool hSat0 hSafe
      obtain ⟨w1, hEq1, hSat1⟩ := hCmpA hid holes w hHMap hHoleMap hBool hSat0 hSafe
      obtain ⟨w2, hEq2, hSat2⟩ := hShCmp w1 hSat1
      exact ⟨w2, fun m hm => (hEq2 m (Nat.lt_of_lt_of_le hm hSt1.le_next)).trans (hEq1 m hm), hSat2⟩
  | gamma c t f ihc iht ihf =>
    intro enWord st hHid hHole hEnB hb
    have hC := ihc enWord st hHid hHole hEnB hb
    simp only [emitMembraneExpr]
    rcases hEc : emitMembraneExpr info hiddenWords holeWords enWord c st with ⟨wc, st1⟩
    rw [hEc] at hC; dsimp only at hC ⊢
    obtain ⟨hSt1, hBnd1, hWcB, hSndC, hCmpC⟩ := hC
    have hNZ := emitNonzeroBitAndMask_spec hPub hWcB hBnd1
    rcases hEnz : emitNonzeroBitAndMask wc st1 with ⟨nzBit, nzMask, st2⟩
    rw [hEnz] at hNZ; dsimp only at hNZ ⊢
    obtain ⟨hSt2, hBnd2, hNzBitB, hNzMaskB, hNzSnd, hNzCmp⟩ := hNZ
    have hEnB2 : EnBounded enWord st2.nextWord := enBounded_mono (Nat.le_trans hSt1.le_next hSt2.le_next) hEnB
    have hBounds := gamma_enables_bounded wc st1 enWord
    rw [hEnz] at hBounds
    have hGuard :
        let (enT, enF, st3) := match (generalizing := false) enWord with
          | none =>
            let (nf, st2a) := emitNotBit nzBit st2
            (nzBit, nf, st2a)
          | some en =>
            let (et, st2a) := emitAnd64 en nzBit st2
            let (ef, st2b) := emitAndNotBit en nzBit st2a
            (et, ef, st2b)
        SlabStep st2 st3 ∧ st3.Bounded 1 ∧
        (∀ w, EnIsBool enWord w → st3.Sat shoutTbls w →
          (w enT = 0#64 ∨ w enT = 1#64) ∧ (w enF = 0#64 ∨ w enF = 1#64) ∧
          (EnActive enWord w →
            (w wc ≠ 0#64 → w enT = 1#64 ∧ w enF = 0#64) ∧
            (w wc = 0#64 → w enT = 0#64 ∧ w enF = 1#64)) ∧
          (¬ EnActive enWord w → w enT = 0#64 ∧ w enF = 0#64)) ∧
        (∀ w, st2.Sat shoutTbls w → ∃ w', (∀ k < st2.nextWord, w' k = w k) ∧ st3.Sat shoutTbls w') := by
      cases enWord with
      | none =>
        dsimp only
        have hNot := emitNotBit_spec hPub hNzBitB hBnd2
        rcases hEn : emitNotBit nzBit st2 with ⟨nf, st2a⟩
        rw [hEn] at hNot; dsimp only at hNot ⊢
        obtain ⟨hSt2a, hBnd2a, -, hNotSnd, hNotCmp⟩ := hNot
        refine ⟨hSt2a, hBnd2a, ?_, hNotCmp⟩
        intro w _ hSat2a
        have ⟨hBitEq, _⟩ := hNzSnd w (hSt2a.sat hSat2a)
        have hNfEq := hNotSnd w hSat2a
        by_cases hnz : w wc ≠ 0#64
        · simp [hBitEq, hNfEq, hnz, EnActive]
        · simp [hBitEq, hNfEq, hnz, EnActive]
      | some en =>
        dsimp only
        have hEnLt : en < st2.nextWord := hEnB2
        have hAnd := emitAnd64_spec hPub hEnLt hNzBitB hBnd2
        rcases hEa : emitAnd64 en nzBit st2 with ⟨et, st2a⟩
        rw [hEa] at hAnd; dsimp only at hAnd ⊢
        obtain ⟨hSt2a, hBnd2a, -, hAndSnd, hAndCmp⟩ := hAnd
        have hAN := emitAndNotBit_spec hPub (Nat.lt_of_lt_of_le hEnLt hSt2a.le_next)
          (Nat.lt_of_lt_of_le hNzBitB hSt2a.le_next) hBnd2a
        rcases hEan : emitAndNotBit en nzBit st2a with ⟨ef, st2b⟩
        rw [hEan] at hAN; dsimp only at hAN ⊢
        obtain ⟨hSt2b, hBnd2b, -, hAnSnd, hAnCmp⟩ := hAN
        refine ⟨hSt2a.trans hSt2b, hBnd2b, ?_, ?_⟩
        · intro w hBool hSat2b
          have hSat2a := hSt2b.sat hSat2b
          have ⟨hBitEq, _⟩ := hNzSnd w (hSt2a.sat hSat2a)
          have hEtEq := hAndSnd w hSat2a
          have hEfEq := hAnSnd w hSat2b
          rcases hBool with h0 | h1
          · simp [EnActive, h0, hBitEq, hEtEq, hEfEq]
          · by_cases hnz : w wc ≠ 0#64 <;> simp [EnActive, h1, hBitEq, hEtEq, hEfEq, hnz]
        · intro w hSat2
          obtain ⟨w1, hEq1, hSat2a⟩ := hAndCmp w hSat2
          obtain ⟨w2, hEq2, hSat2b⟩ := hAnCmp w1 hSat2a
          exact ⟨w2, fun k hk => (hEq2 k (Nat.lt_of_lt_of_le hk hSt2a.le_next)).trans (hEq1 k hk), hSat2b⟩
    have hPost : ∀ (enT enF : Nat) (st3 : SlabBuild),
        SlabStep st2 st3 → st3.Bounded 1 →
        EnBounded (some enT) st3.nextWord → EnBounded (some enF) st3.nextWord →
        (∀ w, EnIsBool enWord w → st3.Sat shoutTbls w →
          (w enT = 0#64 ∨ w enT = 1#64) ∧ (w enF = 0#64 ∨ w enF = 1#64) ∧
          (EnActive enWord w →
            (w wc ≠ 0#64 → w enT = 1#64 ∧ w enF = 0#64) ∧
            (w wc = 0#64 → w enT = 0#64 ∧ w enF = 1#64)) ∧
          (¬ EnActive enWord w → w enT = 0#64 ∧ w enF = 0#64)) →
        (∀ w, st2.Sat shoutTbls w → ∃ w', (∀ k < st2.nextWord, w' k = w k) ∧ st3.Sat shoutTbls w') →
        let (wt, st4) := emitMembraneExpr info hiddenWords holeWords (some enT) t st3
        let (wf, st5) := emitMembraneExpr info hiddenWords holeWords (some enF) f st4
        let (out, st6) := emitMux nzMask wt wf st5
        SlabStep st st6 ∧ st6.Bounded 1 ∧ out < st6.nextWord ∧
        (∀ (hid holes : List Word64) (w : Nat → Word64),
          hiddenWords.map w = hid → holeWords.map w = holes →
          EnIsBool enWord w → st6.Sat shoutTbls w → EnActive enWord w →
            w out = evalMembraneExpr tables [] hid holes (.gamma c t f) ∧
            membraneLutSafe tables [] hid holes (.gamma c t f) = true) ∧
        (∀ (hid holes : List Word64) (w : Nat → Word64),
          hiddenWords.map w = hid → holeWords.map w = holes →
          EnIsBool enWord w → st.Sat shoutTbls w →
          (EnActive enWord w → membraneLutSafe tables [] hid holes (.gamma c t f) = true) →
          ∃ w', (∀ k < st.nextWord, w' k = w k) ∧ st6.Sat shoutTbls w') := by
      intro enT enF st3 hSt3 hBnd3 hEnTB hEnFB hGuardSnd hGuardCmp
      have hLe03 : st.nextWord ≤ st3.nextWord := Nat.le_trans hSt1.le_next (Nat.le_trans hSt2.le_next hSt3.le_next)
      have hHid3 : ∀ idx ∈ hiddenWords, idx < st3.nextWord := fun idx hi => Nat.lt_of_lt_of_le (hHid idx hi) hLe03
      have hHole3 : ∀ idx ∈ holeWords, idx < st3.nextWord := fun idx hi => Nat.lt_of_lt_of_le (hHole idx hi) hLe03
      have hT := iht (some enT) st3 hHid3 hHole3 hEnTB hBnd3
      rcases hEt : emitMembraneExpr info hiddenWords holeWords (some enT) t st3 with ⟨wt, st4⟩
      rw [hEt] at hT; dsimp only at hT ⊢
      obtain ⟨hSt4, hBnd4, hWtB, hSndT, hCmpT⟩ := hT
      have hHid4 : ∀ idx ∈ hiddenWords, idx < st4.nextWord := fun idx hi => Nat.lt_of_lt_of_le (hHid3 idx hi) hSt4.le_next
      have hHole4 : ∀ idx ∈ holeWords, idx < st4.nextWord := fun idx hi => Nat.lt_of_lt_of_le (hHole3 idx hi) hSt4.le_next
      have hF := ihf (some enF) st4 hHid4 hHole4 (enBounded_mono hSt4.le_next hEnFB) hBnd4
      rcases hEf : emitMembraneExpr info hiddenWords holeWords (some enF) f st4 with ⟨wf, st5⟩
      rw [hEf] at hF; dsimp only at hF ⊢
      obtain ⟨hSt5, hBnd5, hWfB, hSndF, hCmpF⟩ := hF
      have hLe25 : st2.nextWord ≤ st5.nextWord := Nat.le_trans hSt3.le_next (Nat.le_trans hSt4.le_next hSt5.le_next)
      have hMx := emitMux_spec hPub (Nat.lt_of_lt_of_le hNzMaskB hLe25)
        (Nat.lt_of_lt_of_le hWtB hSt5.le_next) hWfB hBnd5
      rcases hEm : emitMux nzMask wt wf st5 with ⟨out, st6⟩
      rw [hEm] at hMx; dsimp only at hMx ⊢
      obtain ⟨hSt6, hBnd6, hOutB, hMxSnd, hMxCmp⟩ := hMx
      refine ⟨hSt1.trans (hSt2.trans (hSt3.trans (hSt4.trans (hSt5.trans hSt6)))), hBnd6, hOutB, ?_, ?_⟩
      · intro hid holes w hHMap hHoleMap hBool hSat6 hAct
        have hSat5 := hSt6.sat hSat6
        have hSat4 := hSt5.sat hSat5
        have hSat3 := hSt4.sat hSat4
        have hSat2 := hSt3.sat hSat3
        have hSat1 := hSt2.sat hSat2
        obtain ⟨hEvalC, hSafeC⟩ := hSndC hid holes w hHMap hHoleMap hBool hSat1 hAct
        obtain ⟨_, hMaskEq⟩ := hNzSnd w hSat2
        obtain ⟨hBoolT, hBoolF, hActG, _⟩ := hGuardSnd w hBool hSat3
        have ⟨hMx1, hMx0⟩ := hMxSnd w hSat6
        by_cases hnz : w wc ≠ 0#64
        · have ⟨hT1, _⟩ := (hActG hAct).1 hnz
          obtain ⟨hEvalT, hSafeT⟩ := hSndT hid holes w hHMap hHoleMap hBoolT hSat4 hT1
          have hBne : (evalMembraneExpr tables [] hid holes c != 0#64) = true := by
            rw [← hEvalC]; exact bne_iff_ne.mpr hnz
          refine ⟨?_, ?_⟩
          · simp only [evalMembraneExpr, hBne, ↓reduceIte]
            rw [hMx1 (by rw [hMaskEq]; simp [hnz]), hEvalT]
          · simp [membraneLutSafe, hSafeC, hBne, hSafeT]
        · have hZero : w wc = 0#64 := Classical.byContradiction hnz
          have ⟨_, hF1⟩ := (hActG hAct).2 hZero
          obtain ⟨hEvalF, hSafeF⟩ := hSndF hid holes w hHMap hHoleMap hBoolF hSat5 hF1
          have hBne : (evalMembraneExpr tables [] hid holes c != 0#64) = false := by
            rw [← hEvalC, hZero]; rfl
          refine ⟨?_, ?_⟩
          · simp only [evalMembraneExpr, hBne, Bool.false_eq_true, ↓reduceIte]
            rw [hMx0 (by rw [hMaskEq]; simp [hZero]), hEvalF]
          · simp [membraneLutSafe, hSafeC, hBne, hSafeF]
      · intro hid holes w hHMap hHoleMap hBool hSat0 hSafe
        have hSafeC : EnActive enWord w → membraneLutSafe tables [] hid holes c = true := by
          intro hAct; have := hSafe hAct; simp [membraneLutSafe] at this; exact this.1
        obtain ⟨w1, hEq1, hSat1⟩ := hCmpC hid holes w hHMap hHoleMap hBool hSat0 hSafeC
        obtain ⟨w2, hEq2, hSat2⟩ := hNzCmp w1 hSat1
        obtain ⟨w3, hEq3, hSat3⟩ := hGuardCmp w2 hSat2
        have hEq03 : ∀ k < st.nextWord, w3 k = w k := fun k hk => by
          have hk1 := Nat.lt_of_lt_of_le hk hSt1.le_next
          have hk2 := Nat.lt_of_lt_of_le hk1 hSt2.le_next
          rw [hEq3 k hk2, hEq2 k hk1, hEq1 k hk]
        have hHMap3 : hiddenWords.map w3 = hid :=
          (List.map_congr_left fun idx hi => hEq03 idx (hHid idx hi)).trans hHMap
        have hHoleMap3 : holeWords.map w3 = holes :=
          (List.map_congr_left fun idx hi => hEq03 idx (hHole idx hi)).trans hHoleMap
        have hBool3 : EnIsBool enWord w3 := by
          cases enWord with
          | none => trivial
          | some en => simpa [EnIsBool, hEq03 en hEnB] using hBool
        have hAct3Iff : EnActive enWord w3 ↔ EnActive enWord w := by
          cases enWord with
          | none => exact Iff.rfl
          | some en => simp [EnActive, hEq03 en hEnB]
        obtain ⟨hBoolT3, hBoolF3, hActG3, hInactG3⟩ := hGuardSnd w3 hBool3 hSat3
        have hSafeT : EnActive (some enT) w3 → membraneLutSafe tables [] hid holes t = true := by
          intro hEnT1
          dsimp only [EnActive] at hEnT1
          have hActW : EnActive enWord w := by
            apply Classical.byContradiction; intro hNo
            have hNo3 : ¬ EnActive enWord w3 := fun ha => hNo (hAct3Iff.mp ha)
            have h0 := (hInactG3 hNo3).1
            rw [h0] at hEnT1; exact (by decide : (0#64 : Word64) ≠ 1#64) hEnT1
          have hAct3 := hAct3Iff.mpr hActW
          have hWcEq := (hSndC hid holes w3 hHMap3 hHoleMap3 hBool3 (hSt2.sat (hSt3.sat hSat3)) hAct3).1
          have hnz : w3 wc ≠ 0#64 := by
            intro hz
            have h0 := ((hActG3 hAct3).2 hz).1
            rw [h0] at hEnT1; exact (by decide : (0#64 : Word64) ≠ 1#64) hEnT1
          have hBne : (evalMembraneExpr tables [] hid holes c != 0#64) = true := by
            rw [← hWcEq]; exact bne_iff_ne.mpr hnz
          have hS := hSafe hActW
          simp only [membraneLutSafe, hBne, ↓reduceIte, Bool.and_eq_true] at hS
          exact hS.2
        obtain ⟨w4, hEq4, hSat4⟩ := hCmpT hid holes w3 hHMap3 hHoleMap3 hBoolT3 hSat3 hSafeT
        have hEq04 : ∀ k < st.nextWord, w4 k = w k := fun k hk =>
          (hEq4 k (Nat.lt_of_lt_of_le hk hLe03)).trans (hEq03 k hk)
        have hHMap4 : hiddenWords.map w4 = hid :=
          (List.map_congr_left fun idx hi => hEq04 idx (hHid idx hi)).trans hHMap
        have hHoleMap4 : holeWords.map w4 = holes :=
          (List.map_congr_left fun idx hi => hEq04 idx (hHole idx hi)).trans hHoleMap
        have hBoolF4 : EnIsBool (some enF) w4 := by
          simpa [EnIsBool, hEq4 enF hEnFB] using hBoolF3
        have hSafeF : EnActive (some enF) w4 → membraneLutSafe tables [] hid holes f = true := by
          intro hEnF1
          have hEnF1' : w3 enF = 1#64 := by rw [← hEq4 enF hEnFB]; exact hEnF1
          have hActW : EnActive enWord w := by
            apply Classical.byContradiction; intro hNo
            have hNo3 : ¬ EnActive enWord w3 := fun ha => hNo (hAct3Iff.mp ha)
            have h0 := (hInactG3 hNo3).2
            rw [h0] at hEnF1'; exact (by decide : (0#64 : Word64) ≠ 1#64) hEnF1'
          have hAct3 := hAct3Iff.mpr hActW
          have hWcEq := (hSndC hid holes w3 hHMap3 hHoleMap3 hBool3 (hSt2.sat (hSt3.sat hSat3)) hAct3).1
          have hz : w3 wc = 0#64 := by
            apply Classical.byContradiction; intro hnz
            have h0 := ((hActG3 hAct3).1 hnz).2
            rw [h0] at hEnF1'; exact (by decide : (0#64 : Word64) ≠ 1#64) hEnF1'
          have hBne : (evalMembraneExpr tables [] hid holes c != 0#64) = false := by
            rw [← hWcEq, hz]; rfl
          have hS := hSafe hActW
          simp only [membraneLutSafe, hBne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hS
          exact hS.2
        obtain ⟨w5, hEq5, hSat5⟩ := hCmpF hid holes w4 hHMap4 hHoleMap4 hBoolF4 hSat4 hSafeF
        have hMask5 : w5 nzMask = BitVec.allOnes 64 ∨ w5 nzMask = 0#64 := by
          have hSat2_5 := hSt3.sat (hSt4.sat (hSt5.sat hSat5))
          have ⟨_, hm⟩ := hNzSnd w5 hSat2_5
          rw [hm]; split; exact Or.inl rfl; exact Or.inr rfl
        obtain ⟨w6, hEq6, hSat6⟩ := hMxCmp w5 hSat5 hMask5
        refine ⟨w6, fun k hk => ?_, hSat6⟩
        have hk3 := Nat.lt_of_lt_of_le hk hLe03
        have hk4 := Nat.lt_of_lt_of_le hk3 hSt4.le_next
        have hk5 := Nat.lt_of_lt_of_le hk4 hSt5.le_next
        rw [hEq6 k hk5, hEq5 k hk4, hEq4 k hk3, hEq03 k hk]
    cases enWord
    all_goals
      dsimp only at hGuard hBounds ⊢
      obtain ⟨hEnTB, hEnFB⟩ := hBounds
      obtain ⟨hSt3, hBnd3, hGuardSnd, hGuardCmp⟩ := hGuard
      exact hPost _ _ _ hSt3 hBnd3 hEnTB hEnFB hGuardSnd hGuardCmp
  | lutLookup tid idx ihi =>
    intro enWord st hHid hHole hEnB hb
    have hI := ihi enWord st hHid hHole hEnB hb
    simp only [emitMembraneExpr]
    rcases hEi : emitMembraneExpr info hiddenWords holeWords enWord idx st with ⟨wIdx, st1⟩
    rw [hEi] at hI; dsimp only at hI ⊢
    obtain ⟨hSt1, hBnd1, hWIdxB, hSndI, hCmpI⟩ := hI
    let tblLen := info.lengths.getD tid 0
    let tblOff := info.offsets.getD tid 0
    have hLenLt64 : tblLen < 2 ^ 64 := by have := hOffLenLe tid; omega
    have hOffLt64 : tblOff < 2 ^ 64 := by have := hOffLenLe tid; omega
    have hLenToNat : (BitVec.ofNat 64 tblLen).toNat = tblLen := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLenLt64]
    have hOffToNat : (BitVec.ofNat 64 tblOff).toNat = tblOff := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hOffLt64]
    have hLtu := emitLtu64Lin_spec hPub (SlabLin.word wIdx) (SlabLin.const (BitVec.ofNat 64 tblLen))
      (slabLin_bounded_word hWIdxB) (slabLin_bounded_const _ _) hBnd1
    rcases hEl : emitLtu64Const wIdx (BitVec.ofNat 64 tblLen) st1 with ⟨inBounds, st2⟩
    have hEl' : emitLtu64Lin (SlabLin.word wIdx) (SlabLin.const (BitVec.ofNat 64 tblLen)) st1 = (inBounds, st2) := hEl
    rw [hEl'] at hLtu; dsimp only at hLtu ⊢
    obtain ⟨hSt2, hBnd2, hInBndB, hLtuSnd, hLtuCmp⟩ := hLtu
    have hEnB2 : EnBounded enWord st2.nextWord := enBounded_mono (Nat.le_trans hSt1.le_next hSt2.le_next) hEnB
    let st3 := match (generalizing := false) enWord with
      | none => pushAnd (SlabAndRow.eqLin (SlabLin.word inBounds) (SlabLin.const 1#64)) st2
      | some en => pushAnd ⟨SlabLin.word en, (SlabLin.word inBounds).xor (SlabLin.const 1#64), SlabLin.zero⟩ st2
    have hSt23 : SlabStep st2 st3 := by cases enWord <;> exact pushAnd_step _ st2
    have hBnd3 : st3.Bounded 1 := by
      cases enWord with
      | none => exact pushAnd_bounded hBnd2 (slabAndRow_bounded_eqLin (slabLin_bounded_word hInBndB) (slabLin_bounded_const _ _))
      | some en => exact pushAnd_bounded hBnd2 ⟨slabLin_bounded_word hEnB2,
          slabLin_bounded_xor (slabLin_bounded_word hInBndB) (slabLin_bounded_const _ _), slabLin_bounded_zero _⟩
    have hAdd := emitAdd64Lin_spec hPub (SlabLin.word wIdx) (SlabLin.const (BitVec.ofNat 64 tblOff))
      (slabLin_bounded_word (Nat.lt_of_lt_of_le hWIdxB (Nat.le_trans hSt2.le_next hSt23.le_next)))
      (slabLin_bounded_const _ _)
      (fun _ ht => by simp [SlabLin.word] at ht; subst ht; rfl)
      (fun _ ht => nomatch ht) hBnd3
    rcases hEa : emitAdd64Const wIdx (BitVec.ofNat 64 tblOff) st3 with ⟨globalAddr, st4⟩
    have hEa' : emitAdd64Lin (SlabLin.word wIdx) (SlabLin.const (BitVec.ofNat 64 tblOff)) st3 = (globalAddr, st4) := hEa
    rw [hEa'] at hAdd; dsimp only at hAdd ⊢
    obtain ⟨hSt4, hBnd4, hGlobB, hAddSnd, hAddCmp⟩ := hAdd
    have hEff :
        let (effAddr, st5) := match (generalizing := false) enWord with
          | none => (globalAddr, st4)
          | some en =>
            let (mask, st4a) := emitBit0ToMask en st4
            let (zeroW, st4b) := emitConst 0#64 st4a
            emitMux mask globalAddr zeroW st4b
        SlabStep st4 st5 ∧ st5.Bounded 1 ∧ effAddr < st5.nextWord ∧
        (∀ w, EnIsBool enWord w → st5.Sat shoutTbls w →
          (EnActive enWord w → w effAddr = w globalAddr) ∧
          (¬ EnActive enWord w → w effAddr = 0#64)) ∧
        (∀ w, EnIsBool enWord w → st4.Sat shoutTbls w →
          ∃ w', (∀ k < st4.nextWord, w' k = w k) ∧ st5.Sat shoutTbls w') := by
      cases enWord with
      | none => exact ⟨SlabStep.refl st4, hBnd4, hGlobB, fun _ _ _ => ⟨fun _ => rfl, fun h => False.elim (h trivial)⟩,
          fun w _ hs => ⟨w, fun _ _ => rfl, hs⟩⟩
      | some en =>
        dsimp only
        have hEn4 : en < st4.nextWord := Nat.lt_of_lt_of_le hEnB2 (Nat.le_trans hSt23.le_next hSt4.le_next)
        have hBM := emitBit0ToMask_spec hPub hEn4 hBnd4
        rcases hEbm : emitBit0ToMask en st4 with ⟨mask, st4a⟩
        rw [hEbm] at hBM; dsimp only at hBM ⊢
        obtain ⟨hSt4a, hBnd4a, hMaskB, hBmSnd, hBmCmp⟩ := hBM
        have hZ := emitConst_spec hPub 0#64 st4a hBnd4a
        rcases hEz : emitConst 0#64 st4a with ⟨zeroW, st4b⟩
        rw [hEz] at hZ; dsimp only at hZ ⊢
        obtain ⟨hSt4b, hBnd4b, hZeroB, hZSnd, hZCmp⟩ := hZ
        have hMx := emitMux_spec hPub (Nat.lt_of_lt_of_le hMaskB hSt4b.le_next)
          (Nat.lt_of_lt_of_le hGlobB (Nat.le_trans hSt4a.le_next hSt4b.le_next)) hZeroB hBnd4b
        rcases hEm : emitMux mask globalAddr zeroW st4b with ⟨effAddr, st5⟩
        rw [hEm] at hMx; dsimp only at hMx ⊢
        obtain ⟨hSt5, hBnd5, hEffB, hMxSnd, hMxCmp⟩ := hMx
        refine ⟨hSt4a.trans (hSt4b.trans hSt5), hBnd5, hEffB, ?_, ?_⟩
        · intro w hBool hSat5
          have hSat4b := hSt5.sat hSat5
          have hSat4a := hSt4b.sat hSat4b
          have hMaskEq := hBmSnd w hSat4a
          have hZeroEq := hZSnd w hSat4b
          have ⟨hM1, hM0⟩ := hMxSnd w hSat5
          constructor
          · intro hAct
            have hAll : w mask = BitVec.allOnes 64 := by rw [hMaskEq, hAct]; decide
            exact hM1 hAll
          · intro hNo
            have h0 : w en = 0#64 := by rcases hBool with h | h; exact h; exact False.elim (hNo h)
            have hZ0 : w mask = 0#64 := by rw [hMaskEq, h0]; decide
            rw [hM0 hZ0, hZeroEq]
        · intro w hBool hSat4
          obtain ⟨w1, hEq1, hSat4a⟩ := hBmCmp w hSat4
          obtain ⟨w2, hEq2, hSat4b⟩ := hZCmp w1 hSat4a
          have hEn2 : w2 en = w en := by rw [hEq2 en (Nat.lt_of_lt_of_le hEn4 hSt4a.le_next), hEq1 en hEn4]
          have hMask2 : w2 mask = BitVec.allOnes 64 ∨ w2 mask = 0#64 := by
            have hM := hBmSnd w2 (hSt4b.sat hSat4b)
            rw [hM, hEn2]; rcases hBool with h0 | h1
            · rw [h0]; exact Or.inr (by decide)
            · rw [h1]; exact Or.inl (by decide)
          obtain ⟨w3, hEq3, hSat5⟩ := hMxCmp w2 hSat4b hMask2
          refine ⟨w3, fun k hk => ?_, hSat5⟩
          have hk1 := Nat.lt_of_lt_of_le hk hSt4a.le_next
          have hk2 := Nat.lt_of_lt_of_le hk1 hSt4b.le_next
          rw [hEq3 k hk2, hEq2 k hk1, hEq1 k hk]
    have hPost : ∀ (effAddr : Nat) (st5 : SlabBuild),
        SlabStep st4 st5 → st5.Bounded 1 → effAddr < st5.nextWord →
        (∀ w, EnIsBool enWord w → st5.Sat shoutTbls w →
          (EnActive enWord w → w effAddr = w globalAddr) ∧
          (¬ EnActive enWord w → w effAddr = 0#64)) →
        (∀ w, EnIsBool enWord w → st4.Sat shoutTbls w →
          ∃ w', (∀ k < st4.nextWord, w' k = w k) ∧ st5.Sat shoutTbls w') →
        let valW := st5.nextWord
        let st7 := pushShout ⟨0, SlabLin.word effAddr, [SlabLin.word valW]⟩ { st5 with nextWord := valW + 1 }
        SlabStep st st7 ∧ st7.Bounded 1 ∧ valW < st7.nextWord ∧
        (∀ (hid holes : List Word64) (w : Nat → Word64),
          hiddenWords.map w = hid → holeWords.map w = holes →
          EnIsBool enWord w → st7.Sat shoutTbls w → EnActive enWord w →
            w valW = evalMembraneExpr tables [] hid holes (.lutLookup tid idx) ∧
            membraneLutSafe tables [] hid holes (.lutLookup tid idx) = true) ∧
        (∀ (hid holes : List Word64) (w : Nat → Word64),
          hiddenWords.map w = hid → holeWords.map w = holes →
          EnIsBool enWord w → st.Sat shoutTbls w →
          (EnActive enWord w → membraneLutSafe tables [] hid holes (.lutLookup tid idx) = true) →
          ∃ w', (∀ k < st.nextWord, w' k = w k) ∧ st7.Sat shoutTbls w') := by
      intro effAddr st5 hSt5 hBnd5 hEffB hEffSnd hEffCmp
      let valW := st5.nextWord
      let st7 := pushShout ⟨0, SlabLin.word effAddr, [SlabLin.word valW]⟩ { st5 with nextWord := valW + 1 }
      have hSt57 : SlabStep st5 st7 :=
        ⟨by simp [st7, pushShout, valW], fun _ h => h, fun _ h => h, fun _ h => List.mem_cons_of_mem _ h⟩
      have hBnd7 : st7.Bounded 1 := by
        have hb1 := alloc_bounded hBnd5 1
        refine ⟨hb1.1, hb1.2.1, fun rd hrd => ?_⟩
        rcases List.mem_cons.mp hrd with rfl | hm
        · refine ⟨by dsimp only; decide, slabLin_bounded_word (by dsimp only [st7, pushShout, valW]; omega), fun v hv => ?_⟩
          simp only [List.mem_singleton] at hv; subst hv
          exact slabLin_bounded_word (by dsimp only [st7, pushShout, valW]; omega)
        · exact hb1.2.2 rd hm
      refine ⟨hSt1.trans (hSt2.trans (hSt23.trans (hSt4.trans (hSt5.trans hSt57)))), hBnd7,
        by dsimp only [st7, pushShout, valW]; omega, ?_, ?_⟩
      · intro hid holes w hHMap hHoleMap hBool hSat7 hAct
        have hSat5 := hSt57.sat hSat7
        have hSat4 := hSt5.sat hSat5
        have hSat3 := hSt4.sat hSat4
        have hSat2 := hSt23.sat hSat3
        have hSat1 := hSt2.sat hSat2
        obtain ⟨hEvalI, hSafeI⟩ := hSndI hid holes w hHMap hHoleMap hBool hSat1 hAct
        have hInBndEq : w inBounds = if (w wIdx).ult (BitVec.ofNat 64 tblLen) then 1#64 else 0#64 := by
          simpa using hLtuSnd w hSat2
        have hInBnd1 : w inBounds = 1#64 := by
          cases enWord with
          | none =>
            have hr := hSat3.1 _ List.mem_cons_self
            rw [slabAndRow_sat_eqLin_iff] at hr; simpa using hr
          | some en =>
            have hr := hSat3.1 _ List.mem_cons_self
            rw [slabAndRow_sat_iff, slabLin_eval_word, slabLin_eval_xor, slabLin_eval_word,
              slabLin_eval_const, slabLin_eval_zero, hAct] at hr
            rw [hInBndEq] at hr ⊢
            split at hr <;> simp_all
        have hIdxLt : (w wIdx).toNat < tblLen := by
          rw [hInBndEq] at hInBnd1
          by_cases hlt : (w wIdx).toNat < tblLen
          · exact hlt
          · have hUlt : (w wIdx).ult (BitVec.ofNat 64 tblLen) = false := by
              simp [BitVec.ult, hLenToNat, hlt]
            simp [hUlt] at hInBnd1
        have hGlobEq : w globalAddr = w wIdx + BitVec.ofNat 64 tblOff := by
          simpa using hAddSnd w hSat4
        have hEffEq : w effAddr = w globalAddr := (hEffSnd w hBool hSat5).1 hAct
        have hRd := hSat7.2.2 _ List.mem_cons_self
        rcases hRd with ⟨decl, hGetDecl, _, _, hReadVal⟩
        simp only [shoutTbls, List.getElem?_cons_zero, Option.some.injEq] at hGetDecl
        subst hGetDecl
        have hVal0 := hReadVal 0 (by simp)
        simp only [List.getElem_cons_zero, slabLin_eval_word, FlatTableInfo.toShoutDecl,
          ShoutTableDecl.entryWord] at hVal0
        have hAddrNat : (w effAddr).toNat = tblOff + (w wIdx).toNat := by
          rw [hEffEq, hGlobEq, BitVec.toNat_add, hOffToNat]
          have hSum : (w wIdx).toNat + tblOff < 2 ^ 64 := by have := hOffLenLe tid; omega
          rw [Nat.mod_eq_of_lt hSum]; omega
        have hGetDMap : ((info.flatPadded.map fun v => [v]).getD (tblOff + (w wIdx).toNat) []).getD 0 0#64 =
            info.flatPadded.getD (tblOff + (w wIdx).toNat) 0#64 := by
          have hInR : tblOff + (w wIdx).toNat < info.flatPadded.length := by
            rw [hPadLen]; have := hOffLenLe tid; omega
          simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hInR]
        dsimp only [tblOff] at hAddrNat hGetDMap
        dsimp only [tblLen] at hIdxLt
        rw [hAddrNat, hGetDMap, hFlatRead tid (w wIdx) hIdxLt, hEvalI] at hVal0
        refine ⟨hVal0, ?_⟩
        simp only [membraneLutSafe, hSafeI, Bool.true_and, hLutBnd, ← hEvalI, hIdxLt, decide_true]
      · intro hid holes w hHMap hHoleMap hBool hSat0 hSafe
        have hSafeI : EnActive enWord w → membraneLutSafe tables [] hid holes idx = true := by
          intro hAct; have := hSafe hAct; simp [membraneLutSafe] at this; exact this.1
        obtain ⟨w1, hEq1, hSat1⟩ := hCmpI hid holes w hHMap hHoleMap hBool hSat0 hSafeI
        obtain ⟨w2, hEq2, hSat2⟩ := hLtuCmp w1 hSat1
        have hEq02 : ∀ k < st.nextWord, w2 k = w k := fun k hk =>
          (hEq2 k (Nat.lt_of_lt_of_le hk hSt1.le_next)).trans (hEq1 k hk)
        have hHMap2 : hiddenWords.map w2 = hid :=
          (List.map_congr_left fun m hm => hEq02 m (hHid m hm)).trans hHMap
        have hHoleMap2 : holeWords.map w2 = holes :=
          (List.map_congr_left fun m hm => hEq02 m (hHole m hm)).trans hHoleMap
        have hBool2 : EnIsBool enWord w2 := by
          cases enWord with
          | none => trivial
          | some en => simpa [EnIsBool, hEq02 en hEnB] using hBool
        have hAct2Iff : EnActive enWord w2 ↔ EnActive enWord w := by
          cases enWord with
          | none => exact Iff.rfl
          | some en => simp [EnActive, hEq02 en hEnB]
        have hSat3 : st3.Sat shoutTbls w2 := by
          cases enWord with
          | none =>
            refine ⟨fun r hr => ?_, hSat2.2.1, hSat2.2.2⟩
            rcases List.mem_cons.mp hr with rfl | hm
            · rw [slabAndRow_sat_eqLin_iff, slabLin_eval_word, slabLin_eval_const]
              have hS := hSafe trivial
              simp only [membraneLutSafe, Bool.and_eq_true, hLutBnd, decide_eq_true_eq] at hS
              have hEvalI := (hSndI hid holes w2 hHMap2 hHoleMap2 trivial (hSt2.sat hSat2) trivial).1
              have hLt : (w2 wIdx).toNat < tblLen := by rw [hEvalI]; exact hS.2
              have hUlt : (w2 wIdx).ult (BitVec.ofNat 64 tblLen) = true := by
                simp [BitVec.ult, hLenToNat, hLt]
              simpa [hUlt] using hLtuSnd w2 hSat2
            · exact hSat2.1 r hm
          | some en =>
            refine ⟨fun r hr => ?_, hSat2.2.1, hSat2.2.2⟩
            rcases List.mem_cons.mp hr with rfl | hm
            · rw [slabAndRow_sat_iff, slabLin_eval_word, slabLin_eval_xor, slabLin_eval_word,
                slabLin_eval_const, slabLin_eval_zero]
              rcases hBool2 with h0 | h1
              · simp [h0]
              · have hActW : EnActive (some en) w := hAct2Iff.mp h1
                have hS := hSafe hActW
                simp only [membraneLutSafe, Bool.and_eq_true, hLutBnd, decide_eq_true_eq] at hS
                have hEvalI := (hSndI hid holes w2 hHMap2 hHoleMap2 (Or.inr h1) (hSt2.sat hSat2) h1).1
                have hLt : (w2 wIdx).toNat < tblLen := by rw [hEvalI]; exact hS.2
                have hUlt : (w2 wIdx).ult (BitVec.ofNat 64 tblLen) = true := by
                  simp [BitVec.ult, hLenToNat, hLt]
                have hIB : w2 inBounds = 1#64 := by simpa [hUlt] using hLtuSnd w2 hSat2
                simp [h1, hIB]
            · exact hSat2.1 r hm
        obtain ⟨w4, hEq4, hSat4⟩ := hAddCmp w2 hSat3
        have hBool4 : EnIsBool enWord w4 := by
          cases enWord with
          | none => trivial
          | some en => simpa [EnIsBool, hEq4 en (Nat.lt_of_lt_of_le hEnB2 hSt23.le_next)] using hBool2
        obtain ⟨w5, hEq5, hSat5⟩ := hEffCmp w4 hBool4 hSat4
        have hEq05 : ∀ k < st.nextWord, w5 k = w k := fun k hk => by
          have hk2 := Nat.lt_of_lt_of_le hk (Nat.le_trans hSt1.le_next hSt2.le_next)
          have hk3 := Nat.lt_of_lt_of_le hk2 hSt23.le_next
          have hk4 := Nat.lt_of_lt_of_le hk3 hSt4.le_next
          rw [hEq5 k hk4, hEq4 k hk3, hEq02 k hk]
        have hBool5 : EnIsBool enWord w5 := by
          cases enWord with
          | none => trivial
          | some en => simpa [EnIsBool, hEq05 en hEnB] using hBool
        have hEffLt : (w5 effAddr).toNat < 2 ^ info.lutLogK := by
          by_cases hAct5 : EnActive enWord w5
          · have hActW : EnActive enWord w := by
              cases enWord with
              | none => trivial
              | some en => simpa [EnActive, hEq05 en hEnB] using hAct5
            have hS := hSafe hActW
            simp only [membraneLutSafe, Bool.and_eq_true, hLutBnd, decide_eq_true_eq] at hS
            have hHMap5 : hiddenWords.map w5 = hid :=
              (List.map_congr_left fun m hm => hEq05 m (hHid m hm)).trans hHMap
            have hHoleMap5 : holeWords.map w5 = holes :=
              (List.map_congr_left fun m hm => hEq05 m (hHole m hm)).trans hHoleMap
            have hEvalI := (hSndI hid holes w5 hHMap5 hHoleMap5 hBool5
              (hSt2.sat (hSt23.sat (hSt4.sat (hSt5.sat hSat5)))) hAct5).1
            have hLt : (w5 wIdx).toNat < tblLen := by rw [hEvalI]; exact hS.2
            have hEffEq := (hEffSnd w5 hBool5 hSat5).1 hAct5
            have hGlobEq : w5 globalAddr = w5 wIdx + BitVec.ofNat 64 tblOff := by
              simpa using hAddSnd w5 (hSt5.sat hSat5)
            rw [hEffEq, hGlobEq, BitVec.toNat_add, hOffToNat]
            have hBound := hOffLenLe tid
            have hSum64 : (w5 wIdx).toNat + tblOff < 2 ^ 64 := by omega
            rw [Nat.mod_eq_of_lt hSum64]; omega
          · have hEff0 := (hEffSnd w5 hBool5 hSat5).2 hAct5
            rw [hEff0]; exact Nat.two_pow_pos _
        let valVal := info.flatPadded.getD (w5 effAddr).toNat 0#64
        let w7 := setW w5 valW valVal
        have hEq57 : ∀ k < st5.nextWord, w7 k = w5 k := fun k hk => setW_lt w5 valVal hk
        have hOld5 := (slabBuild_sat_congr hPub hBnd5 hEq57).mp hSat5
        refine ⟨w7, fun k hk => ?_, hOld5.1, hOld5.2.1, ?_⟩
        · have hk5 : k < st5.nextWord :=
            Nat.lt_of_lt_of_le hk (Nat.le_trans hSt1.le_next (Nat.le_trans hSt2.le_next
              (Nat.le_trans hSt23.le_next (Nat.le_trans hSt4.le_next hSt5.le_next))))
          rw [hEq57 k hk5, hEq05 k hk]
        · intro rd hrd
          rcases List.mem_cons.mp hrd with rfl | hm
          · refine ⟨info.toShoutDecl, rfl, rfl, ?_, fun j hj => ?_⟩
            · simpa [slabLin_eval_word, hEq57 effAddr hEffB, FlatTableInfo.toShoutDecl] using hEffLt
            · have hj0 : j = 0 := by simp at hj; omega
              subst hj0
              simp only [List.getElem_cons_zero, slabLin_eval_word, FlatTableInfo.toShoutDecl,
                ShoutTableDecl.entryWord]
              rw [hEq57 effAddr hEffB]
              simp only [w7, valW, setW_self]
              have hInR : (w5 effAddr).toNat < info.flatPadded.length := by rw [hPadLen]; exact hEffLt
              simp [valVal, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hInR]
          · exact hOld5.2.2 rd hm
    cases enWord
    all_goals
      dsimp only at hEff ⊢
      obtain ⟨hSt5, hBnd5, hEffB, hEffSnd, hEffCmp⟩ := hEff
      exact hPost _ _ hSt5 hBnd5 hEffB hEffSnd hEffCmp

/-- Emit every output, always on. -/
def emitMembraneOutputs (info : FlatTableInfo) (hiddenWords holeWords : List Nat) :
    List MembraneExpr → SlabBuild → List Nat × SlabBuild
  | [], st => ([], st)
  | e :: es, st =>
    let (wOut, st1) := emitMembraneExpr info hiddenWords holeWords none e st
    let (wRest, st2) := emitMembraneOutputs info hiddenWords holeWords es st1
    (wOut :: wRest, st2)

private theorem emitMembraneOutputs_spec (tables : List (List Word64))
    (hLogK : (flattenTables tables).lutLogK < 64)
    (hiddenWords holeWords : List Nat) :
    ∀ (outs : List MembraneExpr) (st : SlabBuild),
      (∀ idx ∈ hiddenWords, idx < st.nextWord) →
      (∀ idx ∈ holeWords, idx < st.nextWord) →
      st.Bounded 1 →
      let (outWords, st') := emitMembraneOutputs (flattenTables tables) hiddenWords holeWords outs st
      SlabStep st st' ∧ st'.Bounded 1 ∧
      outWords.length = outs.length ∧ (∀ idx ∈ outWords, idx < st'.nextWord) ∧
      (∀ (hid holes : List Word64) (w : Nat → Word64),
        hiddenWords.map w = hid → holeWords.map w = holes → st'.Sat [(flattenTables tables).toShoutDecl] w →
          outWords.map w = evalMembraneOutputs tables [] hid holes outs ∧
          membraneOutputsLutSafe tables [] hid holes outs = true) ∧
      (∀ (hid holes : List Word64) (w : Nat → Word64),
        hiddenWords.map w = hid → holeWords.map w = holes → st.Sat [(flattenTables tables).toShoutDecl] w →
        membraneOutputsLutSafe tables [] hid holes outs = true →
        ∃ w', (∀ k < st.nextWord, w' k = w k) ∧ st'.Sat [(flattenTables tables).toShoutDecl] w')
  | [], st, _, _, hb =>
    ⟨SlabStep.refl st, hb, rfl, (fun _ h => nomatch h),
     fun _ _ _ _ _ _ => ⟨rfl, rfl⟩,
     fun _ _ w _ _ hs _ => ⟨w, fun _ _ => rfl, hs⟩⟩
  | e :: es, st, hHid, hHole, hb => by
    have hE := emitMembraneExpr_spec tables hLogK hiddenWords holeWords e none st hHid hHole trivial hb
    dsimp only at hE
    simp only [emitMembraneOutputs]
    rcases hEe : emitMembraneExpr (flattenTables tables) hiddenWords holeWords none e st with ⟨wOut, st1⟩
    rw [hEe] at hE; dsimp only at hE ⊢
    obtain ⟨hSt1, hBnd1, hOutB, hSndE, hCmpE⟩ := hE
    have hHid1 : ∀ idx ∈ hiddenWords, idx < st1.nextWord := fun idx hi => Nat.lt_of_lt_of_le (hHid idx hi) hSt1.le_next
    have hHole1 : ∀ idx ∈ holeWords, idx < st1.nextWord := fun idx hi => Nat.lt_of_lt_of_le (hHole idx hi) hSt1.le_next
    have hRest := emitMembraneOutputs_spec tables hLogK hiddenWords holeWords es st1 hHid1 hHole1 hBnd1
    rcases hEr : emitMembraneOutputs (flattenTables tables) hiddenWords holeWords es st1 with ⟨wRest, st2⟩
    rw [hEr] at hRest; dsimp only at hRest ⊢
    obtain ⟨hSt2, hBnd2, hLenR, hRestB, hSndR, hCmpR⟩ := hRest
    refine ⟨hSt1.trans hSt2, hBnd2, by simp [hLenR], ?_, ?_, ?_⟩
    · intro idx hi
      rcases List.mem_cons.mp hi with rfl | hm
      · exact Nat.lt_of_lt_of_le hOutB hSt2.le_next
      · exact hRestB idx hm
    · intro hid holes w hHMap hHoleMap hSat2
      obtain ⟨hEvalE, hSafeE⟩ := hSndE hid holes w hHMap hHoleMap trivial (hSt2.sat hSat2) trivial
      obtain ⟨hEvalR, hSafeR⟩ := hSndR hid holes w hHMap hHoleMap hSat2
      exact ⟨by simp [evalMembraneOutputs, hEvalE, hEvalR],
        by simpa [membraneOutputsLutSafe, hSafeE] using hSafeR⟩
    · intro hid holes w hHMap hHoleMap hSat0 hSafe
      simp only [membraneOutputsLutSafe, List.all_cons, Bool.and_eq_true] at hSafe
      obtain ⟨w1, hEq1, hSat1⟩ := hCmpE hid holes w hHMap hHoleMap trivial hSat0 (fun _ => hSafe.1)
      have hHMap1 : hiddenWords.map w1 = hid :=
        (List.map_congr_left fun m hm => hEq1 m (hHid m hm)).trans hHMap
      have hHoleMap1 : holeWords.map w1 = holes :=
        (List.map_congr_left fun m hm => hEq1 m (hHole m hm)).trans hHoleMap
      obtain ⟨w2, hEq2, hSat2⟩ := hCmpR hid holes w1 hHMap1 hHoleMap1 hSat1 hSafe.2
      exact ⟨w2, fun k hk => (hEq2 k (Nat.lt_of_lt_of_le hk hSt1.le_next)).trans (hEq1 k hk), hSat2⟩

/-! ## 7. The circuit of a specialized policy -/

/-- A specialized policy with its tables. -/
structure ResidualMembrane where
  tables : List (List Word64)
  vkResidual : ResidualCircuitVk
  deriving DecidableEq, Repr

/-- The circuit. Words `0 .. n - 1` are the hidden words, the next 4 the salt, then the holes. The public
words are the holes, the 7 words of the commitment, and the outputs. -/
def compileResidualMembraneToSlab (rm : ResidualMembrane) : SlabCircuit :=
  let nHid := rm.vkResidual.numHiddenState
  let nHole := rm.vkResidual.numHoles
  let hiddenWords := List.range nHid
  let saltWords := (List.range 4).map (· + nHid)
  let holeWords := (List.range nHole).map (· + (nHid + 4))
  let st0 : SlabBuild := { nextWord := nHid + 4 + nHole }
  let (commitWords, st1) := emitMembraneCommitmentSponge hiddenWords saltWords st0
  let info := flattenTables rm.tables
  let (outputWords, st2) := emitMembraneOutputs info hiddenWords holeWords rm.vkResidual.residualOutputs st1
  let shoutReads := st2.revShoutReads.reverse
  let shoutTables := if shoutReads.isEmpty then [] else [info.toShoutDecl]
  { numWords := st2.nextWord
    pubIoWords := holeWords ++ commitWords ++ outputWords
    andRows := st2.revAndRows.reverse
    mulRows := st2.revMulRows.reverse
    shoutTables := shoutTables
    shoutReads := shoutReads }

/-- The `SLBC` v1 bytes of the circuit, the verifying key. -/
def encodeResidualMembraneSlbc (rm : ResidualMembrane) : ByteArray :=
  encodeSlabCircuitSlbc (compileResidualMembraneToSlab rm)

/-- The public words: holes, commitment, outputs. -/
def encodeMembranePubIo (holes : List Word64) (cMembrane : Digest50) (outs : List Word64) : List Word64 :=
  holes ++ Dsig.Digest50.toWords cMembrane ++ outs

/-- `outs` are the policy's outputs on the owner's words, with every lookup in range. -/
def ValidMembraneFill (tables : List (List Word64)) (spec : BushelMembraneSpec)
    (pub hidOwner holes outs : List Word64) : Prop :=
  outs = evalMembraneOutputs tables pub hidOwner holes spec.outputs ∧
  membraneOutputsLutSafe tables pub hidOwner holes spec.outputs = true

private theorem pubIo_map_eq_iff (pubIoWords : List Nat) (pubIo : List Word64) (w : Nat → Word64) :
    (pubIo.length = pubIoWords.length ∧
     ∀ (k : Nat) (hk : k < pubIo.length) (hkw : k < pubIoWords.length),
       w (pubIoWords[k]'hkw) = pubIo[k]'hk) ↔
    pubIoWords.map w = pubIo := by
  constructor
  · rintro ⟨hLen, hAll⟩
    apply List.ext_getElem
    · simp [hLen]
    · intro k hk1 hk2
      have hkw : k < pubIoWords.length := by simp at hk1; exact hk1
      simpa [List.getElem_map] using hAll k hk2 hkw
  · intro hMap
    have hLen : pubIo.length = pubIoWords.length := by rw [← hMap, List.length_map]
    refine ⟨hLen, fun k hk hkw => ?_⟩
    have := congrArg (fun l => l[k]?) hMap
    simpa [List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hkw] using this

/-- The circuit is well formed when the padded tables have fewer than `2 ^ 64` entries. -/
theorem compileResidualMembraneToSlab_wf (rm : ResidualMembrane)
    (hLogK : (flattenTables rm.tables).lutLogK < 64) :
    (compileResidualMembraneToSlab rm).WF := by
  let nHid := rm.vkResidual.numHiddenState
  let nHole := rm.vkResidual.numHoles
  let hiddenWords := List.range nHid
  let saltWords := (List.range 4).map (· + nHid)
  let holeWords := (List.range nHole).map (· + (nHid + 4))
  let st0 : SlabBuild := { nextWord := nHid + 4 + nHole }
  let info := flattenTables rm.tables
  let shoutTbls : List ShoutTableDecl := [info.toShoutDecl]
  have hPub : ∀ t ∈ shoutTbls, ∃ rows, t.source = .publicTable rows := by
    intro t ht; simp [shoutTbls, FlatTableInfo.toShoutDecl] at ht; subst ht; exact ⟨_, rfl⟩
  have hHid0 : ∀ idx ∈ hiddenWords, idx < st0.nextWord := fun idx hi => by
    have := List.mem_range.mp hi; dsimp only [st0]; omega
  have hSalt0 : ∀ idx ∈ saltWords, idx < st0.nextWord := fun idx hi => by
    rcases List.mem_map.mp hi with ⟨j, hj, rfl⟩
    have := List.mem_range.mp hj; dsimp only [st0]; omega
  have hHole0 : ∀ idx ∈ holeWords, idx < st0.nextWord := fun idx hi => by
    rcases List.mem_map.mp hi with ⟨j, hj, rfl⟩
    have := List.mem_range.mp hj; dsimp only [st0]; omega
  have hBnd0 : st0.Bounded 1 := ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  have hSp := emitMembraneCommitmentSponge_spec hPub hiddenWords saltWords hHid0 hSalt0 (by simp [saltWords]) hBnd0
  simp only [compileResidualMembraneToSlab]
  rcases hEs : emitMembraneCommitmentSponge hiddenWords saltWords st0 with ⟨commitWords, st1⟩
  rw [hEs] at hSp; dsimp only at hSp ⊢
  obtain ⟨hSt1, hBnd1, _, hCommitB, _⟩ := hSp
  have hHid1 : ∀ idx ∈ hiddenWords, idx < st1.nextWord := fun idx hi => Nat.lt_of_lt_of_le (hHid0 idx hi) hSt1.le_next
  have hHole1 : ∀ idx ∈ holeWords, idx < st1.nextWord := fun idx hi => Nat.lt_of_lt_of_le (hHole0 idx hi) hSt1.le_next
  have hOut := emitMembraneOutputs_spec rm.tables hLogK hiddenWords holeWords rm.vkResidual.residualOutputs st1 hHid1 hHole1 hBnd1
  rcases hEo : emitMembraneOutputs (flattenTables rm.tables) hiddenWords holeWords rm.vkResidual.residualOutputs st1 with ⟨outputWords, st2⟩
  rw [hEo] at hOut; dsimp only at hOut ⊢
  obtain ⟨hSt2, hBnd2, _, hOutB, _, _⟩ := hOut
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro idx hi
    rcases List.mem_append.mp hi with hHC | hO
    · rcases List.mem_append.mp hHC with hHl | hCm
      · exact Nat.lt_of_lt_of_le (hHole1 idx hHl) hSt2.le_next
      · exact Nat.lt_of_lt_of_le (hCommitB idx hCm) hSt2.le_next
    · exact hOutB idx hO
  · intro r hr; exact hBnd2.1 r (List.mem_reverse.mp hr)
  · intro r hr; exact hBnd2.2.1 r (List.mem_reverse.mp hr)
  · intro t ht
    split at ht
    · cases ht
    · simp only [List.mem_singleton] at ht; subst ht
      exact (flattenTables_spec rm.tables).2.1
  · intro rd hrd
    have hMem : rd ∈ st2.revShoutReads := List.mem_reverse.mp hrd
    have hNonEmpty : st2.revShoutReads.reverse.isEmpty = false := by
      cases hR : st2.revShoutReads.reverse with
      | nil => rw [hR] at hrd; cases hrd
      | cons _ _ => rfl
    simpa [hNonEmpty] using hBnd2.2.2 rd hMem

/-- The hidden words of a witness. -/
def witnessHidden (rm : ResidualMembrane) (w : Nat → Word64) : List Word64 :=
  (List.range rm.vkResidual.numHiddenState).map w

/-- The salt of a witness. -/
def witnessSalt (rm : ResidualMembrane) (w : Nat → Word64) : Vector Word64 4 :=
  ⟨(((List.range 4).map (· + rm.vkResidual.numHiddenState)).map w).toArray, by simp⟩

private theorem futamuraSlabCircuit_sat_aux (rm : ResidualMembrane)
    (hLogK : (flattenTables rm.tables).lutLogK < 64)
    (holes outs : List Word64) (cMembrane : Digest50)
    (hHoles : holes.length = rm.vkResidual.numHoles) :
    (∀ w, SlabCircuit.Sat (compileResidualMembraneToSlab rm)
        (encodeMembranePubIo holes cMembrane outs) w →
      commitMembraneState turboShake12Membrane (witnessHidden rm w) (witnessSalt rm w) = cMembrane ∧
      evalMembraneOutputs rm.tables [] (witnessHidden rm w) holes rm.vkResidual.residualOutputs = outs ∧
      membraneOutputsLutSafe rm.tables [] (witnessHidden rm w) holes rm.vkResidual.residualOutputs = true) ∧
    (∀ (hid : List Word64) (salt : Vector Word64 4),
      hid.length = rm.vkResidual.numHiddenState →
      commitMembraneState turboShake12Membrane hid salt = cMembrane →
      evalMembraneOutputs rm.tables [] hid holes rm.vkResidual.residualOutputs = outs →
      membraneOutputsLutSafe rm.tables [] hid holes rm.vkResidual.residualOutputs = true →
      ∃ w, SlabCircuit.Sat (compileResidualMembraneToSlab rm)
        (encodeMembranePubIo holes cMembrane outs) w) := by
  let nHid := rm.vkResidual.numHiddenState
  let nHole := rm.vkResidual.numHoles
  let hiddenWords := List.range nHid
  let saltWords := (List.range 4).map (· + nHid)
  let holeWords := (List.range nHole).map (· + (nHid + 4))
  let st0 : SlabBuild := { nextWord := nHid + 4 + nHole }
  let info := flattenTables rm.tables
  let shoutTbls : List ShoutTableDecl := [info.toShoutDecl]
  have hPub : ∀ t ∈ shoutTbls, ∃ rows, t.source = .publicTable rows := by
    intro t ht; simp [shoutTbls, FlatTableInfo.toShoutDecl] at ht; subst ht; exact ⟨_, rfl⟩
  have hHid0 : ∀ idx ∈ hiddenWords, idx < st0.nextWord := fun idx hi => by
    have := List.mem_range.mp hi; dsimp only [st0]; omega
  have hSalt0 : ∀ idx ∈ saltWords, idx < st0.nextWord := fun idx hi => by
    rcases List.mem_map.mp hi with ⟨j, hj, rfl⟩
    have := List.mem_range.mp hj; dsimp only [st0]; omega
  have hHole0 : ∀ idx ∈ holeWords, idx < st0.nextWord := fun idx hi => by
    rcases List.mem_map.mp hi with ⟨j, hj, rfl⟩
    have := List.mem_range.mp hj; dsimp only [st0]; omega
  have hBnd0 : st0.Bounded 1 := ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  have hSp := emitMembraneCommitmentSponge_spec hPub hiddenWords saltWords hHid0 hSalt0 (by simp [saltWords]) hBnd0
  simp only [compileResidualMembraneToSlab]
  rcases hEs : emitMembraneCommitmentSponge hiddenWords saltWords st0 with ⟨commitWords, st1⟩
  rw [hEs] at hSp; dsimp only at hSp ⊢
  obtain ⟨hSt1, hBnd1, hCommitLen, _, hSpSem⟩ := hSp
  have hHid1 : ∀ idx ∈ hiddenWords, idx < st1.nextWord := fun idx hi => Nat.lt_of_lt_of_le (hHid0 idx hi) hSt1.le_next
  have hHole1 : ∀ idx ∈ holeWords, idx < st1.nextWord := fun idx hi => Nat.lt_of_lt_of_le (hHole0 idx hi) hSt1.le_next
  have hOut := emitMembraneOutputs_spec rm.tables hLogK hiddenWords holeWords rm.vkResidual.residualOutputs st1 hHid1 hHole1 hBnd1
  rcases hEo : emitMembraneOutputs (flattenTables rm.tables) hiddenWords holeWords rm.vkResidual.residualOutputs st1 with ⟨outputWords, st2⟩
  rw [hEo] at hOut; dsimp only at hOut ⊢
  obtain ⟨hSt2, hBnd2, hOutLen, _, hOutSnd, hOutCmp⟩ := hOut
  have hShoutBridge : ∀ w,
      (∀ rd ∈ st2.revShoutReads.reverse,
        rd.Sat (if st2.revShoutReads.reverse.isEmpty then [] else [info.toShoutDecl]) w) ↔
      (∀ rd ∈ st2.revShoutReads, rd.Sat shoutTbls w) := by
    intro w
    cases hR : st2.revShoutReads.reverse with
    | nil =>
      have hNil : st2.revShoutReads = [] := by
        simpa using congrArg List.reverse hR
      simp [hNil]
    | cons x xs =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro h rd hrd
        have : rd ∈ x :: xs := hR ▸ List.mem_reverse.mpr hrd
        exact h rd this
      · intro h rd hrd
        have : rd ∈ st2.revShoutReads := List.mem_reverse.mp (hR ▸ hrd)
        exact h rd this
  have hSatBridge : ∀ w,
      (∀ r ∈ st2.revAndRows.reverse, r.Sat w) ∧
      (∀ r ∈ st2.revMulRows.reverse, r.Sat w) ∧
      (∀ rd ∈ st2.revShoutReads.reverse,
        rd.Sat (if st2.revShoutReads.reverse.isEmpty then [] else [info.toShoutDecl]) w) ↔
      st2.Sat shoutTbls w := by
    intro w
    constructor
    · rintro ⟨ha, hm, hs⟩
      exact ⟨fun r hr => ha r (List.mem_reverse.mpr hr),
        fun r hr => hm r (List.mem_reverse.mpr hr),
        (hShoutBridge w).mp hs⟩
    · rintro ⟨ha, hm, hs⟩
      exact ⟨fun r hr => ha r (List.mem_reverse.mp hr),
        fun r hr => hm r (List.mem_reverse.mp hr),
        (hShoutBridge w).mpr hs⟩
  have hSplitMap : ∀ w,
      (holeWords ++ commitWords ++ outputWords).map w = encodeMembranePubIo holes cMembrane outs ↔
      (holeWords.map w = holes ∧ commitWords.map w = Dsig.Digest50.toWords cMembrane ∧ outputWords.map w = outs) := by
    intro w
    unfold encodeMembranePubIo
    simp only [List.map_append]
    have hL1 : (holeWords.map w).length = holes.length := by simp [holeWords, nHole, hHoles]
    have hL2 : (commitWords.map w).length = (Dsig.Digest50.toWords cMembrane).length := by
      simp [hCommitLen, Dsig.Digest50.toWords_length]
    constructor
    · intro hEq
      have h12 : holeWords.map w ++ commitWords.map w = holes ++ Dsig.Digest50.toWords cMembrane ∧
          outputWords.map w = outs := by
        have hLen12 : (holeWords.map w ++ commitWords.map w).length =
            (holes ++ Dsig.Digest50.toWords cMembrane).length := by simp [hL1, hL2]
        exact List.append_inj hEq hLen12
      exact ⟨(List.append_inj h12.1 hL1).1, (List.append_inj h12.1 hL1).2, h12.2⟩
    · rintro ⟨h1, h2, h3⟩; rw [h1, h2, h3]
  constructor
  · rintro w ⟨hPubLen, hPubAll, hAnd, hMul, hSh⟩
    have hMap := (pubIo_map_eq_iff _ _ w).mp ⟨hPubLen, hPubAll⟩
    obtain ⟨hHoleMap, hCommitMap, hOutMap⟩ := (hSplitMap w).mp hMap
    have hSat2 : st2.Sat shoutTbls w := (hSatBridge w).mp ⟨hAnd, hMul, hSh⟩
    have hSat1 : st1.Sat shoutTbls w := hSt2.sat hSat2
    let hid := hiddenWords.map w
    let salt : Vector Word64 4 := ⟨(saltWords.map w).toArray, by simp [saltWords]⟩
    have hSaltMap : saltWords.map w = salt.toList := by simp [salt]
    have hSpCommit := (hSpSem hid salt (by simp [hid])).1 w rfl hSaltMap hSat1
    rw [hCommitMap] at hSpCommit
    have hCommitEq : commitMembraneState turboShake12Membrane hid salt = cMembrane := by
      have hRt1 := (digest50ToWords_roundtrip (commitMembraneState turboShake12Membrane hid salt)).1
      have hRt2 := (digest50ToWords_roundtrip cMembrane).1
      rw [← hRt1, ← hSpCommit, hRt2]
    obtain ⟨hOutEval, hOutSafe⟩ := hOutSnd hid holes w rfl hHoleMap hSat2
    rw [hOutMap] at hOutEval
    exact ⟨hCommitEq, hOutEval.symm, hOutSafe⟩
  · intro hid salt hHidLen hCommitEq hEvalEq hSafeEq
    let w0 : Nat → Word64 := fun k =>
      if k < nHid then hid.getD k 0#64
      else if k < nHid + 4 then salt.toList.getD (k - nHid) 0#64
      else if k < nHid + 4 + nHole then holes.getD (k - (nHid + 4)) 0#64
      else 0#64
    have hHidMap0 : hiddenWords.map w0 = hid := by
      apply List.ext_getElem
      · simp [hiddenWords, nHid, hHidLen]
      · intro i hi1 hi2
        have hi : i < nHid := by simp [hiddenWords] at hi1; exact hi1
        simp [hiddenWords, w0, hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]
    have hSaltMap0 : saltWords.map w0 = salt.toList := by
      apply List.ext_getElem
      · simp [saltWords]
      · intro i hi1 hi2
        have hi : i < 4 := by simp [saltWords] at hi1; exact hi1
        simp only [saltWords, List.getElem_map, List.getElem_range, w0,
          show ¬ (i + nHid < nHid) by omega, show i + nHid < nHid + 4 by omega,
          ↓reduceIte, Nat.add_sub_cancel, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2,
          Option.getD_some]
    have hHoleMap0 : holeWords.map w0 = holes := by
      apply List.ext_getElem
      · simp [holeWords, nHole, hHoles]
      · intro i hi1 hi2
        have hi : i < nHole := by simp [holeWords] at hi1; exact hi1
        simp only [holeWords, List.getElem_map, List.getElem_range, w0,
          show ¬ (i + (nHid + 4) < nHid) by omega, show ¬ (i + (nHid + 4) < nHid + 4) by omega,
          show i + (nHid + 4) < nHid + 4 + nHole by omega, ↓reduceIte, Nat.add_sub_cancel,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]
    have hSat0 : st0.Sat shoutTbls w0 := ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    obtain ⟨w1, hEq01, hSat1⟩ := (hSpSem hid salt (by simp [hiddenWords, nHid, hHidLen])).2 w0 hHidMap0 hSaltMap0 hSat0
    have hHidMap1 : hiddenWords.map w1 = hid :=
      (List.map_congr_left fun k hk => hEq01 k (hHid0 k hk)).trans hHidMap0
    have hHoleMap1 : holeWords.map w1 = holes :=
      (List.map_congr_left fun k hk => hEq01 k (hHole0 k hk)).trans hHoleMap0
    obtain ⟨w2, hEq12, hSat2⟩ := hOutCmp hid holes w1 hHidMap1 hHoleMap1 hSat1 hSafeEq
    have hEq02 : ∀ k < st0.nextWord, w2 k = w0 k := fun k hk =>
      (hEq12 k (Nat.lt_of_lt_of_le hk hSt1.le_next)).trans (hEq01 k hk)
    have hHidMap2 : hiddenWords.map w2 = hid :=
      (List.map_congr_left fun k hk => hEq02 k (hHid0 k hk)).trans hHidMap0
    have hSaltMap2 : saltWords.map w2 = salt.toList :=
      (List.map_congr_left fun k hk => hEq02 k (hSalt0 k hk)).trans hSaltMap0
    have hHoleMap2 : holeWords.map w2 = holes :=
      (List.map_congr_left fun k hk => hEq02 k (hHole0 k hk)).trans hHoleMap0
    have hCommitMap2 : commitWords.map w2 = Dsig.Digest50.toWords cMembrane := by
      rw [← hCommitEq]
      exact (hSpSem hid salt (by simp [hiddenWords, nHid, hHidLen])).1 w2 hHidMap2 hSaltMap2 (hSt2.sat hSat2)
    have hOutMap2 : outputWords.map w2 = outs := by
      rw [← hEvalEq]
      exact (hOutSnd hid holes w2 hHidMap2 hHoleMap2 hSat2).1
    have ⟨hPubLen, hPubAll⟩ := (pubIo_map_eq_iff _ _ w2).mpr ((hSplitMap w2).mpr ⟨hHoleMap2, hCommitMap2, hOutMap2⟩)
    have ⟨hAnd, hMul, hSh⟩ := (hSatBridge w2).mpr hSat2
    exact ⟨w2, hPubLen, hPubAll, hAnd, hMul, hSh⟩

/-- The first words of a witness are hidden words and a salt that open the commitment and give the
outputs, with every lookup in range. -/
theorem futamuraSlabCircuit_sat_opens (rm : ResidualMembrane)
    (hLogK : (flattenTables rm.tables).lutLogK < 64)
    (holes outs : List Word64) (cMembrane : Digest50)
    (hHoles : holes.length = rm.vkResidual.numHoles) (w : Nat → Word64)
    (hSat : SlabCircuit.Sat (compileResidualMembraneToSlab rm)
      (encodeMembranePubIo holes cMembrane outs) w) :
    commitMembraneState turboShake12Membrane (witnessHidden rm w) (witnessSalt rm w) = cMembrane ∧
    evalMembraneOutputs rm.tables [] (witnessHidden rm w) holes rm.vkResidual.residualOutputs = outs ∧
    membraneOutputsLutSafe rm.tables [] (witnessHidden rm w) holes rm.vkResidual.residualOutputs = true :=
  (futamuraSlabCircuit_sat_aux rm hLogK holes outs cMembrane hHoles).1 w hSat

/-- The circuit has a witness for the public words `(holes, cMembrane, outs)` exactly when some hidden
words and salt open `cMembrane` and give `outs` on `holes` with every lookup in range. -/
theorem futamuraSlabCircuit_sat_iff (rm : ResidualMembrane)
    (hLogK : (flattenTables rm.tables).lutLogK < 64)
    (holes outs : List Word64) (cMembrane : Digest50)
    (hHoles : holes.length = rm.vkResidual.numHoles) :
    (∃ w, SlabCircuit.Sat (compileResidualMembraneToSlab rm)
      (encodeMembranePubIo holes cMembrane outs) w) ↔
    ∃ (hid : List Word64) (salt : Vector Word64 4),
      hid.length = rm.vkResidual.numHiddenState ∧
      commitMembraneState turboShake12Membrane hid salt = cMembrane ∧
      evalMembraneOutputs rm.tables [] hid holes rm.vkResidual.residualOutputs = outs ∧
      membraneOutputsLutSafe rm.tables [] hid holes rm.vkResidual.residualOutputs = true := by
  have h := futamuraSlabCircuit_sat_aux rm hLogK holes outs cMembrane hHoles
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨witnessHidden rm w, witnessSalt rm w, by simp [witnessHidden], h.1 w hw⟩
  · rintro ⟨hid, salt, hLen, hC, hE, hS⟩
    exact h.2 hid salt hLen hC hE hS

/-- A witness for the public words with an owner's commitment: the outputs are the policy's outputs on
the owner's words with every lookup in range, or the witness's own opening collides with the owner's. -/
theorem futamuraSlabCircuit_captured_sound
    (tables : List (List Word64)) (spec : BushelMembraneSpec)
    (pub hidOwner holes outs : List Word64) (saltOwner : Vector Word64 4)
    (hLogK : (flattenTables tables).lutLogK < 64)
    (hHoles : holes.length = spec.numHoles)
    (w : Nat → Word64)
    (hSat : SlabCircuit.Sat
      (compileResidualMembraneToSlab ⟨tables, buildResidualVk tables spec pub⟩)
      (encodeMembranePubIo holes (commitMembraneState turboShake12Membrane hidOwner saltOwner) outs) w) :
    ValidMembraneFill tables spec pub hidOwner holes outs ∨
    OpeningCollision turboShake12Membrane
      (witnessHidden ⟨tables, buildResidualVk tables spec pub⟩ w)
      (witnessSalt ⟨tables, buildResidualVk tables spec pub⟩ w) hidOwner saltOwner := by
  obtain ⟨hCommit, hEval, hSafe⟩ :=
    futamuraSlabCircuit_sat_opens ⟨tables, buildResidualVk tables spec pub⟩ hLogK holes outs _ hHoles w hSat
  rcases membraneFill_verified_sound turboShake12Membrane tables spec pub hidOwner _ holes outs
      saltOwner _ hCommit hEval hSafe with ⟨_, _, hOutEq, hSafeOrig⟩ | hColl
  · exact Or.inl ⟨hOutEq, hSafeOrig⟩
  · exact Or.inr hColl

/-- One circuit, built from the policy and its public parameters, serves every owner: for any hidden
words, salt and holes on which the policy's lookups are in range, it has a witness for the owner's
commitment and the policy's outputs. -/
theorem residualSlab_serves_every_owner (tables : List (List Word64)) (spec : BushelMembraneSpec)
    (pub : List Word64) (hLogK : (flattenTables tables).lutLogK < 64)
    (hid holes : List Word64) (salt : Vector Word64 4)
    (hHid : hid.length = spec.numHiddenState) (hHoles : holes.length = spec.numHoles)
    (hSafe : membraneOutputsLutSafe tables pub hid holes spec.outputs = true) :
    ∃ w, SlabCircuit.Sat (compileResidualMembraneToSlab ⟨tables, buildResidualVk tables spec pub⟩)
      (encodeMembranePubIo holes (commitMembraneState turboShake12Membrane hid salt)
        (evalMembraneOutputs tables pub hid holes spec.outputs)) w :=
  (futamuraSlabCircuit_sat_iff ⟨tables, buildResidualVk tables spec pub⟩ hLogK holes _ _ hHoles).mpr
    ⟨hid, salt, hHid, rfl,
      futamuraMembrane_eval_eq turboShake12Membrane tables spec pub hid holes salt,
      (futamuraMembrane_lutSafe_preserved turboShake12Membrane tables spec pub hid holes salt).trans hSafe⟩

/-! ## 8. The circuits written by `futamura-emit` -/

/-- A fee table and a multiplier table. -/
def vaultCaveatTables : List (List Word64) :=
  [[5#64, 10#64, 25#64, 50#64], [1#64, 2#64, 3#64, 5#64]]

/-- A withdrawal limit: `hole 0`, times a multiplier looked up by the owner's tier, plus an optional looked-up
fee, must stay below the balance less half a public floor. A public parameter of 0 disables the arm
with a lookup out of range. -/
def vaultCaveatSpec : BushelMembraneSpec :=
  let maskedTier := MembraneExpr.binOp .and64 (.hiddenState 1) (.pubStatic 1)
  let mult := MembraneExpr.lutLookup 1 maskedTier
  let dynFee := MembraneExpr.gamma (.hole 1) (.lutLookup 0 (.hole 2)) (.const64 0#64)
  let scaledReq := MembraneExpr.binOp .mul64 (.hole 0) mult
  let debit := MembraneExpr.binOp .add64 scaledReq dynFee
  let halfFloor := MembraneExpr.shiftOp .lsr64 (.pubStatic 2) 1
  let avail := MembraneExpr.binOp .sub64 (.hiddenState 0) halfFloor
  let ok := MembraneExpr.binOp .ltu64 debit avail
  let deadArm := MembraneExpr.binOp .xor64 (.lutLookup 0 (.const64 999#64)) (.hiddenState 0)
  let policyOut := MembraneExpr.gamma (.pubStatic 0) deadArm ok
  { numPubStatic := 3
    numHiddenState := 2
    numHoles := 3
    outputs := [policyOut, debit] }

/-- `vaultCaveatSpec` with public parameters `[0, 3, 100]`. -/
def vaultCaveatActiveResidual : ResidualMembrane :=
  ⟨vaultCaveatTables, buildResidualVk vaultCaveatTables vaultCaveatSpec [0#64, 3#64, 100#64]⟩

/-- `vaultCaveatSpec` with public parameters `[0, 3, 200]`. -/
def vaultCaveatFloor200Residual : ResidualMembrane :=
  ⟨vaultCaveatTables, buildResidualVk vaultCaveatTables vaultCaveatSpec [0#64, 3#64, 200#64]⟩

/-- `hidden 0 ⊕ hole 0` equals a public word. The 14 hidden words make the commitment's preimage 155 bytes,
two blocks. -/
def lcnfMultiblockXorEqSpec : BushelMembraneSpec :=
  { numPubStatic := 1
    numHiddenState := 14
    numHoles := 1
    outputs := [.binOp .eq64 (.binOp .xor64 (.hiddenState 0) (.hole 0)) (.pubStatic 0)] }

/-- `lcnfMultiblockXorEqSpec` with the public word `0x1000000000000000 ⊕ 0xDEADBEEFCAFEBABE`. -/
def lcnfMultiblockXorEqResidual : ResidualMembrane :=
  ⟨[], buildResidualVk [] lcnfMultiblockXorEqSpec [0x1000000000000000#64 ^^^ 0xDEADBEEFCAFEBABE#64]⟩

/-- The bytes of the three circuits, by file name. -/
def slbcArtifacts : List (String × ByteArray) :=
  [("futamura_membrane_vault_caveat_active.slbc", encodeResidualMembraneSlbc vaultCaveatActiveResidual),
   ("futamura_membrane_vault_caveat_floor200.slbc", encodeResidualMembraneSlbc vaultCaveatFloor200Residual),
   ("futamura_membrane_lcnf_multiblock_xor_eq.slbc", encodeResidualMembraneSlbc lcnfMultiblockXorEqResidual)]

#assert_std_axioms compileResidualMembraneToSlab_wf futamuraSlabCircuit_sat_iff
  futamuraSlabCircuit_captured_sound residualSlab_serves_every_owner

end Dsig.Compiler.FutamuraSlabEmit
