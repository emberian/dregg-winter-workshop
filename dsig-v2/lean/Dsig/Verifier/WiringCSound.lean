import Dsig.Verifier.WiringC
import Dsig.Verifier.WiringSums
import Dsig.Verifier.WiringSumsSplit

/-! # The compiled wiring kernels against their sums

`Dsig.Verifier.WiringC` is the scalar code `dsig-slab` links; its operations
act on handles and on tokens of a scratch list. Here they act on a field `F`
itself and on a `List F` (`Model`): the field operations, a zero test that
answers true only for zero (`Env.isZ`, `Env.isZ_ok`; `mulz_def`: a product
skipped for a zero factor is the product), the coordinates of a point, `eq` as `eqVec` of the coordinates it
names, and the scratch list
with `push` appending and `get` reading an entry (zero past the end). That
the Rust operations compute these (products and sums of `GF(2^320)`, tables
of `eq`, a list that refuses a stale token, `sw_is_zero` true only for zero)
is outside the proof, as in `PanZk.Zkvm.KeyWeightCSound`. Every theorem holds
for every such zero test, so it holds both for the Rust's and for the
constant `false` of the recording instance (`Dsig.Verifier.WiringCRecord`),
whose program is the unskipped one.

The kernels equal their sums for every input:

* `strideSum_eq`: the last entry `strideSum` pushes is `WiringSums.strideSum` of
  the vectors it reads, for `n ≤ 64` coordinates of `w` (positions are computed
  in `UInt64`; `eq` on at most 64 coordinates reads them modulo `2 ^ 64`).
* `bitRun_cells`: the last row of `bitRun` holds `WiringSums.bitRun` in block 0
  and block 1.
* `stridedSide_eq`: the last entry `stridedSide` pushes is `WiringSums.stridedSide`.

Each appends a bounded tail to the scratch list (`2 ^ 41`, `6 (B + 1)`,
`2 ^ 43` entries) and needs the list below `2 ^ 62` (`2 ^ 61` for
`stridedSide_eq`), so kernels compose on one list. The route: `run_cells` says
the last row of the carry automaton is `pathSum`, the sum over instances with a
given carry and class (`nextN_pathSum`, the code's pull step against
`UniformRowBlockSound.affine_path`); `affine_sum` closes the carries against the
high coordinates; `Dsig.Verifier.WiringSumsSplit` factors the stride's power of
two out and splits a strided side at its block boundary.
-/

namespace Dsig.Verifier.WiringCSound

open Dsig.Verifier.WiringC
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Compiler.UniformRowBlockSound

set_option autoImplicit false

/-! ## Loops -/

theorem loop_from {α : Type} (n : UInt64) (f : α → UInt64 → α) (i : UInt64) (acc : α) :
    loop n f i acc =
      (List.range' i.toNat (n.toNat - i.toNat)).foldl (fun a k => f a (UInt64.ofNat k)) acc := by
  induction i, acc using loop.induct n f with
  | case1 i acc h ih =>
    rw [loop, dite_eq_left_of_eq_true (eq_true h), ih]
    have h' : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.1 h
    have hn : n.toNat < 2 ^ 64 := n.toNat_lt
    have hi : (i + 1).toNat = i.toNat + 1 := by
      rw [UInt64.toNat_add]; simp; omega
    rw [hi, show n.toNat - i.toNat = (n.toNat - (i.toNat + 1)) + 1 by omega, List.range'_succ]
    simp [UInt64.ofNat_toNat]
  | case2 i acc h =>
    rw [loop, dite_eq_right_of_eq_false (eq_false h)]
    have : n.toNat ≤ i.toNat := by
      have := mt UInt64.lt_iff_toNat_lt.2 h; omega
    simp [show n.toNat - i.toNat = 0 by omega]

/-- A loop from zero is the fold over its indices. -/
theorem loop_eq {α : Type} (n : UInt64) (f : α → UInt64 → α) (acc : α) :
    loop n f 0 acc = (List.range n.toNat).foldl (fun a k => f a (UInt64.ofNat k)) acc := by
  rw [loop_from]; simp [List.range_eq_range']

/-! ## The model: the operations on `F` and on `List F` -/

variable {F : Type} [LawfulCommRing F]

/-- A point, the words of an encoded statement, and the zero test the instance runs. -/
structure Env (F : Type) [CommRingOps F] where
  x : List F
  w : UInt64 → UInt64
  /-- `isZero`: equality with zero at the Rust kernels, `false` at the recording instance. -/
  isZ : F → Bool
  /-- The contract of `isZero`: true only for zero (`sw_is_zero` discharges it in the Rust). -/
  isZ_ok : ∀ v, isZ v = true → v = CommRingOps.zero

/-- Field elements of the model: `F`, with the operations of `env`. -/
abbrev Model (_ : Env F) : Type := F

/-- Coordinates `b + u` for `u < n`, zero past the point. -/
def vec (x : List F) (b n : UInt64) : List F :=
  (List.range n.toNat).map fun u => x.getD (b + UInt64.ofNat u).toNat zero

noncomputable instance instModel (env : Env F) : Ops (Model env) (List F) where
  mul a b := (mul a b : F)
  add a b := (add a b : F)
  zero := (zero : F)
  one := (one : F)
  coord i := env.x.getD i.toNat (zero : F)
  eq b n i := (eqVec (vec env.x b n) i.toNat : F)
  word := env.w
  push t h := t ++ [h]
  get t i := t.getD i.toNat (zero : F)
  len t := UInt64.ofNat t.length
  isZero v := env.isZ v
  addEqMul a h b n i := (add a (mul h (eqVec (vec env.x b n) i.toNat)) : F)

section model

variable {env : Env F}

@[simp] theorem add_def (a b : Model env) : (Ops.add a b : Model env) = (add (a : F) b : F) := rfl
@[simp] theorem mul_def (a b : Model env) : (Ops.mul a b : Model env) = (mul (a : F) b : F) := rfl
@[simp] theorem zero_def : (WiringC.zero : Model env) = (zero : F) := rfl
@[simp] theorem one_def : (WiringC.one : Model env) = (one : F) := rfl
@[simp] theorem coord_def (i : UInt64) : (Ops.coord i : Model env) = env.x.getD i.toNat (zero : F) := rfl
@[simp] theorem eq_def (b n i : UInt64) :
    (Ops.eq b n i : Model env) = (eqVec (vec env.x b n) i.toNat : F) := rfl
@[simp] theorem push_def (t : List F) (h : Model env) : Ops.push t h = t ++ [(h : F)] := rfl
@[simp] theorem get_def (t : List F) (i : UInt64) :
    (Ops.get t i : Model env) = t.getD i.toNat (zero : F) := rfl
@[simp] theorem len_def (t : List F) : Ops.len (H := Model env) t = UInt64.ofNat t.length := rfl
@[simp] theorem addEqMul_def (a h : Model env) (b n i : UInt64) :
    (Ops.addEqMul a h b n i : Model env) = (add (a : F) (mul (h : F) (eqVec (vec env.x b n) i.toNat)) : F) := rfl
theorem isZero_def (a : Model env) : Ops.isZero a = env.isZ a := rfl

/-- A product the code skips for a zero first factor is the product. -/
@[simp] theorem mulz_def (a b : Model env) : (mulz a b : Model env) = (mul (a : F) b : F) := by
  unfold mulz
  split
  · next h => rw [env.isZ_ok _ h]; exact (LawfulCommRing.zero_mul _).symm
  · rfl

end model

/-! ## `UInt64` arithmetic without wrap -/

theorem u_add {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

theorem u_sub {a b : UInt64} (h : b.toNat ≤ a.toNat) : (a - b).toNat = a.toNat - b.toNat :=
  UInt64.toNat_sub_of_le a b (UInt64.le_iff_toNat_le.2 h)

theorem u_mul {a b : UInt64} (h : a.toNat * b.toNat < 2 ^ 64) : (a * b).toNat = a.toNat * b.toNat := by
  rw [UInt64.toNat_mul, Nat.mod_eq_of_lt h]

theorem u_ofNat {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n :=
  UInt64.toNat_ofNat_of_lt' h

theorem u_shr (x l : UInt64) (hl : l.toNat < 64) : (x >>> l).toNat = x.toNat / 2 ^ l.toNat := by
  rw [UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hl, Nat.shiftRight_eq_div_pow]

theorem pow2_toNat (l : UInt64) (hl : l.toNat < 64) : (pow2 l).toNat = 2 ^ l.toNat := by
  have h2 : 2 ^ l.toNat < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hl
  rw [pow2, UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt hl, Nat.shiftLeft_eq]
  simp only [UInt64.reduceToNat, Nat.one_mul]
  exact Nat.mod_eq_of_lt h2

theorem low_toNat (x l : UInt64) (hl : l.toNat < 64) : (low x l).toNat = x.toNat % 2 ^ l.toNat := by
  have h2 : 1 ≤ (pow2 l).toNat := by rw [pow2_toNat l hl]; exact Nat.one_le_two_pow
  rw [low, UInt64.toNat_and, u_sub (by simpa using h2), pow2_toNat l hl]
  simp only [UInt64.reduceToNat]
  exact Nat.and_two_pow_sub_one_eq_mod _ _

theorem bit_eq (x : UInt64) (k : Nat) (hk : k < 64) : bit x (UInt64.ofNat k) = x.toNat.testBit k := by
  have hk' : (UInt64.ofNat k).toNat = k := u_ofNat (by omega)
  have hlt : (UInt64.ofNat k < 64) = True := by
    simp only [eq_iff_iff, iff_true]; exact UInt64.lt_iff_toNat_lt.2 (by rw [hk']; exact hk)
  have hv : ((x >>> UInt64.ofNat k) &&& 1).toNat = x.toNat / 2 ^ k % 2 := by
    rw [UInt64.toNat_and, u_shr _ _ (by rw [hk']; exact hk), hk']
    simp only [UInt64.reduceToNat]
    exact Nat.and_one_is_mod _
  rw [Nat.testBit_eq_decide_div_mod_eq, bit]
  simp only [hlt, decide_true, Bool.true_and, Bool.beq_eq_decide_eq, ← UInt64.toNat_inj, hv,
    UInt64.reduceToNat]

theorem b2u_toNat (b : Bool) : (b2u b).toNat = boolNat b := by cases b <;> rfl

/-! ## Scratch lists, sums and the last entry -/

/-- A loop whose step appends one entry, a function of the entries below the
old length that does not depend on them, appends those entries. -/
theorem loop_append {α : Type} (n : UInt64) (f : List α → UInt64 → List α) (t : List α)
    (v : Nat → α)
    (hf : ∀ k, k < n.toNat → ∀ pre : List α, pre.length = k →
      f (t ++ pre) (UInt64.ofNat k) = t ++ pre ++ [v k]) :
    loop n f 0 t = t ++ (List.range n.toNat).map v := by
  rw [loop_eq]
  suffices h : ∀ m, m ≤ n.toNat →
      (List.range m).foldl (fun a k => f a (UInt64.ofNat k)) t = t ++ (List.range m).map v from
    h _ (Nat.le_refl _)
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    rw [List.range_succ, List.foldl_append, ih (by omega)]
    simp only [List.foldl_cons, List.foldl_nil, List.map_append, List.map_cons, List.map_nil]
    rw [hf m (by omega) _ (by simp), List.append_assoc]

theorem getD_append_left (l l' : List F) (n : Nat) (h : n < l.length) :
    (l ++ l').getD n zero = l.getD n zero := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_right (l l' : List F) (n : Nat) :
    (l ++ l').getD (l.length + n) zero = l'.getD n zero := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem getD_range_map (v : Nat → F) (L k : Nat) (h : k < L) :
    ((List.range L).map v).getD k zero = v k := by
  simp [h]

section model2

variable {env : Env F}

theorem sum_eq (n : UInt64) (f : UInt64 → Model env) :
    (sum n f : Model env) = sumTo (fun k => (f (UInt64.ofNat k) : F)) n.toNat := by
  unfold sum
  rw [loop_eq]
  suffices h : ∀ m, (List.range m).foldl (fun a k => (Ops.add a (f (UInt64.ofNat k)) : Model env))
      (WiringC.zero : Model env) = sumTo (fun k => (f (UInt64.ofNat k) : F)) m from h _
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [ih]
    rfl

theorem top_append (t : List F) (v : F) (h : t.length + 1 < 2 ^ 64) :
    (top (H := Model env) (t ++ [v]) : F) = v := by
  simp only [top, get_def, len_def, List.length_append, List.length_singleton]
  have h1 : (UInt64.ofNat (t.length + 1) - 1).toNat = t.length := by
    rw [u_sub (by rw [u_ofNat h]; simp), u_ofNat h]; simp
  rw [h1]
  simp [List.getD_eq_getElem?_getD]

theorem eqBit_def (x : Model env) (b : Bool) :
    (eqBit x b : Model env) = rowBitWeight (x : F) b := by
  cases b <;> rfl

end model2

/-! ## One row of the automaton

`RowIs t row L W`: in the `2 L` entries of `t` from `row`, cell `c < L` of class
`cmp` (class `true` first) is `W cmp c`. `srcN`, `termN`, `nextN` are `src`,
`term`, `next` on such a row, in `Nat`. -/

/-- The cells of the row of `2 L` entries at `row` are `W`. -/
def RowIs (t : List F) (row L : Nat) (W : Bool → Nat → F) : Prop :=
  ∀ cmp c, c < L → t.getD (row + (if cmp then c else L + c)) zero = W cmp c

theorem RowIs.append {t : List F} {row L : Nat} {W : Bool → Nat → F} (h : RowIs t row L W)
    (hr : row + 2 * L ≤ t.length) (pre : List F) : RowIs (t ++ pre) row L W := by
  intro cmp c hc
  rw [getD_append_left _ _ _ (by cases cmp <;> simp <;> omega)]
  exact h cmp c hc

/-- `src` on a row `W`. -/
def srcN (W : Bool → Nat → F) (cb u ncmp : Bool) (c : Nat) : F :=
  if u = cb then W ncmp c else if ncmp = u then add (W true c) (W false c) else zero

/-- `term` on a row `W`, with `L` carries and odd part `s`. -/
def termN (W : Bool → Nat → F) (L s : Nat) (bb cb ncmp : Bool) (nc : Nat) (u e : Bool) (p : F) : F :=
  if boolNat bb + (if u then s else 0) ≤ 2 * nc + boolNat e ∧
      2 * nc + boolNat e - (boolNat bb + (if u then s else 0)) < L then
    mul p (srcN W cb u ncmp (2 * nc + boolNat e - (boolNat bb + (if u then s else 0))))
  else zero

/-- `next` on a row `W`, with the weights `p u e = rowBitWeight zk u · rowBitWeight wk e`. -/
def nextN (W : Bool → Nat → F) (L s : Nat) (bb cb ncmp : Bool) (zk wk : F) (nc : Nat) : F :=
  add (add (add
    (termN W L s bb cb ncmp nc false false (mul (rowBitWeight zk false) (rowBitWeight wk false)))
    (termN W L s bb cb ncmp nc false true (mul (rowBitWeight zk false) (rowBitWeight wk true))))
    (termN W L s bb cb ncmp nc true false (mul (rowBitWeight zk true) (rowBitWeight wk false))))
    (termN W L s bb cb ncmp nc true true (mul (rowBitWeight zk true) (rowBitWeight wk true)))

section row

variable {env : Env F}

theorem cell_W {t : List F} {row L : UInt64} {W : Bool → Nat → F} (hW : RowIs t row.toNat L.toNat W)
    (hb : row.toNat + 2 * L.toNat < 2 ^ 64) (cmp : Bool) (c : UInt64) (hc : c.toNat < L.toNat) :
    (cell (H := Model env) t row L cmp c : F) = W cmp c.toNat := by
  rw [← hW cmp c.toNat hc]
  cases cmp
  · simp only [cell, get_def, Bool.false_eq_true, ite_false]
    rw [u_add (by rw [u_add (by omega)]; omega), u_add (by omega), Nat.add_assoc]
  · simp only [cell, get_def, ite_true]
    rw [u_add (by omega)]

theorem src_W {t : List F} {row L : UInt64} {W : Bool → Nat → F} (hW : RowIs t row.toNat L.toNat W)
    (hb : row.toNat + 2 * L.toNat < 2 ^ 64) (cb u ncmp : Bool) (c : UInt64) (hc : c.toNat < L.toNat) :
    (src (H := Model env) t row L cb u ncmp c : F) = srcN W cb u ncmp c.toNat := by
  simp only [src, srcN, Bool.beq_eq_decide_eq, decide_eq_true_eq, add_def, zero_def,
    cell_W hW hb _ c hc]

theorem term_W {t : List F} {row L s : UInt64} {W : Bool → Nat → F}
    (hW : RowIs t row.toNat L.toNat W) (hb : row.toNat + 2 * L.toNat < 2 ^ 64)
    (hL : L.toNat = s.toNat + 2) (hs : s.toNat < 2 ^ 32) (bb cb ncmp : Bool) (nc : UInt64)
    (hnc : nc.toNat < L.toNat) (u e : Bool) (p : F) :
    (term (H := Model env) t row L s bb cb ncmp nc u e p : F) =
      termN W L.toNat s.toNat bb cb ncmp nc.toNat u e p := by
  have hbb : boolNat bb ≤ 1 := by cases bb <;> decide
  have hee : boolNat e ≤ 1 := by cases e <;> decide
  have h2 : (2 * nc).toNat = 2 * nc.toNat := u_mul (by simp only [UInt64.reduceToNat]; omega)
  have htt : (2 * nc + b2u e).toNat = 2 * nc.toNat + boolNat e := by
    rw [u_add (by rw [h2, b2u_toNat]; omega), h2, b2u_toNat]
  have hm : (b2u bb + (if u then s else 0)).toNat = boolNat bb + (if u then s.toNat else 0) := by
    cases u <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;>
      rw [u_add, b2u_toNat] <;> simp only [UInt64.reduceToNat, b2u_toNat] <;> omega
  simp only [term, termN]
  have hcond : ((b2u bb + (if u then s else 0) ≤ 2 * nc + b2u e &&
      decide (2 * nc + b2u e - (b2u bb + (if u then s else 0)) < L)) = true) ↔
      (boolNat bb + (if u then s.toNat else 0) ≤ 2 * nc.toNat + boolNat e ∧
        2 * nc.toNat + boolNat e - (boolNat bb + (if u then s.toNat else 0)) < L.toNat) := by
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, UInt64.le_iff_toNat_le, htt, hm]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [UInt64.lt_iff_toNat_lt, u_sub (by rw [htt, hm]; exact h1), htt, hm] at h2
      exact h2
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [UInt64.lt_iff_toNat_lt, u_sub (by rw [htt, hm]; exact h1), htt, hm]
      exact h2
  have hif : (if u then s.toNat else 0) = (if u then s else (0 : UInt64)).toNat := by
    cases u <;> rfl
  by_cases h : boolNat bb + (if u then s.toNat else 0) ≤ 2 * nc.toNat + boolNat e ∧
      2 * nc.toNat + boolNat e - (boolNat bb + (if u then s.toNat else 0)) < L.toNat
  · have hc : (2 * nc + b2u e - (b2u bb + if u = true then s else 0)).toNat =
        2 * nc.toNat + boolNat e - (boolNat bb + (if u then s.toNat else 0)) := by
      rw [u_sub (by rw [htt, hm]; exact h.1), htt, hm]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (hcond.2 h)), ite_eq_left_of_eq_true _ _ (eq_true h), mulz_def, src_W hW hb _ _ _ _ (by rw [hc]; exact h.2), hc]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h' => h (hcond.1 h'))),
      ite_eq_right_of_eq_false _ _ (eq_false h), zero_def]

theorem next_W {t : List F} {row L s : UInt64} {W : Bool → Nat → F}
    (hW : RowIs t row.toNat L.toNat W) (hb : row.toNat + 2 * L.toNat < 2 ^ 64)
    (hL : L.toNat = s.toNat + 2) (hs : s.toNat < 2 ^ 32) (bb cb ncmp : Bool) (zk wk : F)
    (nc : UInt64) (hnc : nc.toNat < L.toNat) :
    (next (H := Model env) t row L s bb cb ncmp
        (Ops.mul (eqBit (H := Model env) zk false) (eqBit (H := Model env) wk false))
        (Ops.mul (eqBit (H := Model env) zk false) (eqBit (H := Model env) wk true))
        (Ops.mul (eqBit (H := Model env) zk true) (eqBit (H := Model env) wk false))
        (Ops.mul (eqBit (H := Model env) zk true) (eqBit (H := Model env) wk true)) nc : F) =
      nextN W L.toNat s.toNat bb cb ncmp zk wk nc.toNat := by
  simp only [next, add_def, mul_def, eqBit_def, term_W hW hb hL hs _ _ _ nc hnc, nextN]

theorem step_W {t : List F} {row L s : UInt64} {W : Bool → Nat → F}
    (hW : RowIs t row.toNat L.toNat W) (hr : row.toNat + 2 * L.toNat ≤ t.length)
    (ht : t.length + 2 * L.toNat < 2 ^ 64) (hL : L.toNat = s.toNat + 2) (hs : s.toNat < 2 ^ 32)
    (bb cb full : Bool) (zk wk : F) :
    step (H := Model env) t row L s bb cb full zk wk =
      t ++ (List.range L.toNat).map (fun nc => nextN W L.toNat s.toNat bb cb true zk wk nc) ++
        (List.range L.toNat).map (fun nc =>
          if full then (zero : F) else nextN W L.toNat s.toNat bb cb false zk wk nc) := by
  have hb : row.toNat + 2 * L.toNat < 2 ^ 64 := by omega
  simp only [step]
  rw [loop_append L _ t (fun nc => nextN W L.toNat s.toNat bb cb true zk wk nc)]
  · rw [loop_append L _ _ (fun nc =>
      if full then (zero : F) else nextN W L.toNat s.toNat bb cb false zk wk nc)]
    intro k hk pre hpre
    have hk' : (UInt64.ofNat k).toNat = k := u_ofNat (by omega)
    have hW' : RowIs (t ++ (List.range L.toNat).map
        (fun nc => nextN W L.toNat s.toNat bb cb true zk wk nc) ++ pre) row.toNat L.toNat W := by
      rw [List.append_assoc]; exact hW.append hr _
    rw [push_def]
    cases full
    · simp only [Bool.false_eq_true, ite_false]
      rw [next_W hW' hb hL hs _ _ _ _ _ _ (by rw [hk']; exact hk), hk']
    · rfl
  · intro k hk pre hpre
    have hk' : (UInt64.ofNat k).toNat = k := u_ofNat (by omega)
    rw [push_def, next_W (hW.append hr pre) hb hL hs _ _ _ _ _ _ (by rw [hk']; exact hk), hk']

end row

/-! ## The pull form of the automaton

A cell of the next row pulls from the cells `2 nc + e - bb - u s` of the current
one (`nextN`); `affineStep` pushes each cell to `(bb + c + u s) / 2`. On the row of
path sums `pathSum` (the cells of `affineRun` with one start offset) the pull
gives the next row of path sums: `nextN_pathSum`. -/

theorem ite_t {α : Type} {p : Prop} [Decidable p] (a b : α) (h : p) : (if p then a else b) = a := by
  simp [h]

theorem ite_f {α : Type} {p : Prop} [Decidable p] (a b : α) (h : ¬p) : (if p then a else b) = b := by
  simp [h]

/-- The cell of carry `c` and class `cmp` after `k` bits: the sum over the instances
`r < 2 ^ k` with that carry and comparison of `eq(z, r) · eq(w, base + r s)` on the
low `k` bits. -/
def pathSum (z w : List F) (base cnt s k : Nat) (cmp : Bool) (c : Nat) : F :=
  sumTo (fun r => affineRow [one] z w base cnt s k 0 r c cmp) (2 ^ k)

/-- With one start offset every carry is below `s + 2`. -/
theorem carry_lt (base s r : Nat) : ∀ k, affineCarry base s 0 r k < s + 2
  | 0 => by simp [affineCarry]
  | k + 1 => by
    have ih := carry_lt base s r k
    have hb : boolNat (base.testBit k) ≤ 1 := by cases base.testBit k <;> decide
    simp only [affineCarry]
    cases r.testBit k <;> simp only [boolNat_false, boolNat_true, Nat.zero_mul, Nat.one_mul] <;> omega

theorem srcN_sum (V : Nat → Bool → Nat → F) (n : Nat) (cb u ncmp : Bool) (c : Nat) :
    srcN (fun cmp c => sumTo (fun r => V r cmp c) n) cb u ncmp c =
      sumTo (fun r => srcN (V r) cb u ncmp c) n := by
  unfold srcN
  by_cases h1 : u = cb
  · simp only [h1, ite_true]
  · by_cases h2 : ncmp = u
    · simp only [h1, h2, ite_false, ite_true]
      exact (sumTo_add _ _ n).symm
    · simp only [h1, h2, ite_false]
      exact (sumTo_eq_zero n (fun _ _ => rfl)).symm

theorem termN_sum (V : Nat → Bool → Nat → F) (n L s : Nat) (bb cb ncmp : Bool) (nc : Nat)
    (u e : Bool) (p : F) :
    termN (fun cmp c => sumTo (fun r => V r cmp c) n) L s bb cb ncmp nc u e p =
      sumTo (fun r => termN (V r) L s bb cb ncmp nc u e p) n := by
  unfold termN
  rw [sumTo_ite, srcN_sum, sumTo_mul_left]

theorem nextN_sum (V : Nat → Bool → Nat → F) (n L s : Nat) (bb cb ncmp : Bool) (zk wk : F)
    (nc : Nat) :
    nextN (fun cmp c => sumTo (fun r => V r cmp c) n) L s bb cb ncmp zk wk nc =
      sumTo (fun r => nextN (V r) L s bb cb ncmp zk wk nc) n := by
  unfold nextN
  simp only [termN_sum, sumTo_add]

theorem srcN_single (cr : Nat) (q : Bool) (E : F) (cb u ncmp : Bool) (c : Nat) :
    srcN (fun cmp c => if cr = c ∧ q = cmp then E else zero) cb u ncmp c =
      if cr = c ∧ cmpStep cb u q = ncmp then E else zero := by
  by_cases hc : cr = c <;> cases u <;> cases cb <;> cases q <;> cases ncmp <;>
    simp [srcN, cmpStep, hc, add_zero, zero_add]

theorem termN_single (cr : Nat) (q : Bool) (E : F) (L s : Nat) (hcr : cr < L) (bb cb ncmp : Bool)
    (nc : Nat) (u e : Bool) (p : F) :
    termN (fun cmp c => if cr = c ∧ q = cmp then E else zero) L s bb cb ncmp nc u e p =
      if boolNat bb + (if u then s else 0) + cr = 2 * nc + boolNat e ∧ cmpStep cb u q = ncmp then
        mul p E else zero := by
  unfold termN
  rw [srcN_single]
  generalize boolNat bb + (if u then s else 0) = m
  by_cases h1 : m + cr = 2 * nc + boolNat e
  · rw [ite_t _ _ (⟨by omega, by omega⟩ : m ≤ 2 * nc + boolNat e ∧ 2 * nc + boolNat e - m < L)]
    have c2 : cr = 2 * nc + boolNat e - m := by omega
    by_cases h2 : cmpStep cb u q = ncmp
    · rw [ite_t _ _ ⟨c2, h2⟩, ite_t _ _ ⟨h1, h2⟩]
    · rw [ite_f _ _ (fun h => h2 h.2), ite_f _ _ (fun h => h2 h.2), mul_zero]
  · have hr : ¬ (m + cr = 2 * nc + boolNat e ∧ cmpStep cb u q = ncmp) := fun h => h1 h.1
    by_cases c1 : m ≤ 2 * nc + boolNat e ∧ 2 * nc + boolNat e - m < L
    · rw [ite_t _ _ c1, ite_f _ _ (show ¬ (cr = 2 * nc + boolNat e - m ∧ cmpStep cb u q = ncmp) from
        fun h => h1 (by have := h.1; omega)), mul_zero, ite_f _ _ hr]
    · rw [ite_f _ _ c1, ite_f _ _ hr]

theorem termN_pair (cr : Nat) (q : Bool) (E : F) (L s : Nat) (hcr : cr < L) (bb cb ncmp : Bool)
    (nc : Nat) (u : Bool) (P : Bool → F) :
    add (termN (fun cmp c => if cr = c ∧ q = cmp then E else zero) L s bb cb ncmp nc u false
        (P false))
      (termN (fun cmp c => if cr = c ∧ q = cmp then E else zero) L s bb cb ncmp nc u true
        (P true)) =
      if (boolNat bb + (if u then s else 0) + cr) / 2 = nc ∧ cmpStep cb u q = ncmp then
        mul (P (decide ((boolNat bb + (if u then s else 0) + cr) % 2 = 1))) E else zero := by
  rw [termN_single cr q E L s hcr, termN_single cr q E L s hcr]
  simp only [boolNat_false, boolNat_true, Nat.add_zero]
  generalize boolNat bb + (if u then s else 0) = m
  by_cases h2 : cmpStep cb u q = ncmp
  · simp only [h2, and_true]
    rcases Nat.mod_two_eq_zero_or_one (m + cr) with hp | hp
    · rw [ite_f _ _ (show ¬ m + cr = 2 * nc + 1 by omega), add_zero]
      by_cases hB : (m + cr) / 2 = nc
      · rw [ite_t _ _ (show m + cr = 2 * nc by omega), ite_t _ _ hB, hp]
        rfl
      · rw [ite_f _ _ (show ¬ m + cr = 2 * nc by omega), ite_f _ _ hB]
    · rw [ite_f _ _ (show ¬ m + cr = 2 * nc by omega), zero_add]
      by_cases hB : (m + cr) / 2 = nc
      · rw [ite_t _ _ (show m + cr = 2 * nc + 1 by omega), ite_t _ _ hB, hp]
        rfl
      · rw [ite_f _ _ (show ¬ m + cr = 2 * nc + 1 by omega), ite_f _ _ hB]
  · simp only [h2, and_false, ite_false, add_zero]

theorem nextN_single (cr : Nat) (q : Bool) (E : F) (s : Nat) (hcr : cr < s + 2) (bb cb ncmp : Bool)
    (zk wk : F) (nc : Nat) :
    nextN (fun cmp c => if cr = c ∧ q = cmp then E else zero) (s + 2) s bb cb ncmp zk wk nc =
      boolSum (fun u => if affineNext bb cr u s = nc ∧ cmpStep cb u q = ncmp then
        mul (affineBitWeight zk wk bb cr u s) E else zero) := by
  unfold nextN
  rw [add_assoc]
  have hmu : ∀ u : Bool, boolNat bb + (if u then s else 0) + cr = boolNat bb + cr + boolNat u * s := by
    intro u; cases u <;> simp only [boolNat_false, boolNat_true, ite_true, Bool.false_eq_true,
      ite_false] <;> omega
  have h0 := termN_pair cr q E (s + 2) s hcr bb cb ncmp nc false
    (fun e => mul (rowBitWeight zk false) (rowBitWeight wk e))
  have h1 := termN_pair cr q E (s + 2) s hcr bb cb ncmp nc true
    (fun e => mul (rowBitWeight zk true) (rowBitWeight wk e))
  rw [hmu] at h0 h1
  rw [h0, h1]
  rfl

theorem boolSum_sel (c cr : Nat) (q : Bool) (X : F) :
    boolSum (fun cmp => if c = cr ∧ cmp = q then X else zero) = if c = cr then X else zero := by
  by_cases h : c = cr <;> cases q <;> simp [boolSum, h, zero_add, add_zero]

/-- **The pull step.** Pulling each cell of the next row from the row of path sums after
`k` bits gives the row of path sums after `k + 1` bits. -/
theorem nextN_pathSum (z w : List F) (base cnt s k : Nat) (hk : k < z.length) (hkw : k < w.length)
    (ncmp : Bool) (nc : Nat) :
    nextN (pathSum z w base cnt s k) (s + 2) s (base.testBit k) (cnt.testBit k) ncmp z[k] w[k] nc =
      pathSum z w base cnt s (k + 1) ncmp nc := by
  unfold pathSum
  rw [nextN_sum, sumTo_high_bit]
  apply sumTo_congr
  intro r hr
  have hcr := carry_lt base s r k
  rw [← affine_path [(one : F)] z w base cnt s (s + 2) k 0 r hr hk hkw hcr nc ncmp]
  simp only [affine_path_term, boolSum_ite, boolSum_sel]
  rw [sumTo_unique _ _ _ hcr (fun i _ hi => ite_f _ _ hi), ite_t _ _ rfl]
  exact (nextN_single _ _ _ s hcr _ _ ncmp _ _ nc).trans (by
    unfold boolSum affineActualPathValue
    congr 1 <;> simp only [affineRow, and_self, ite_true, eq_comm])

/-! ## The rows of `run` -/

/-- A loop invariant: `I k` before step `k`, carried by each step. -/
theorem loop_inv {α : Type} (n : UInt64) (f : α → UInt64 → α) (a : α) (I : Nat → α → Prop)
    (h0 : I 0 a) (hs : ∀ k b, k < n.toNat → I k b → I (k + 1) (f b (UInt64.ofNat k))) :
    I n.toNat (loop n f 0 a) := by
  rw [loop_eq]
  suffices h : ∀ m, m ≤ n.toNat → I m ((List.range m).foldl (fun b k => f b (UInt64.ofNat k)) a) from
    h _ (Nat.le_refl _)
  intro m
  induction m with
  | zero => intro _; exact h0
  | succ m ih =>
    intro hm
    rw [List.range_succ, List.foldl_append]
    exact hs m _ (by omega) (ih (by omega))

theorem vec_length (x : List F) (b n : UInt64) : (vec x b n).length = n.toNat := by simp [vec]

theorem vec_getElem (x : List F) (b n : UInt64) (k : Nat) (hk : k < (vec x b n).length) :
    (vec x b n)[k] = x.getD (b + UInt64.ofNat k).toNat zero := by
  simp [vec]

theorem pathSum_zero (z w : List F) (base cnt s : Nat) (cmp : Bool) (c : Nat) :
    pathSum z w base cnt s 0 cmp c = if cmp then (if c = 0 then (one : F) else zero) else zero := by
  unfold pathSum
  rw [Nat.pow_zero, affine_base_row]
  cases cmp
  · rfl
  · by_cases hc : c = 0
    · subst hc; rfl
    · simp only [ite_true, hc, ite_false]
      exact ite_f _ _ (Ne.symm hc)

/-- With a count of zero every instance is at or past it: class `false` is empty. -/
theorem pathSum_cnt_zero (z w : List F) (base s k : Nat) (c : Nat) :
    pathSum z w base 0 s k false c = (zero : F) := by
  unfold pathSum
  apply sumTo_eq_zero
  intro r _
  have h : cmpAt 0 r k = true := by simp [cmpAt_eq_decide]
  simp [affineRow, h]

section run

variable {env : Env F}

/-- **The rows of `run`.** After `run` with `L = s + 2` cells per class, the last row of
`2 L` entries holds the path sums after `K` bits. -/
theorem run_cells (t : List F) (zb wb K L s base cnt : UInt64) (full : Bool) (hK : K.toNat < 64)
    (hL : L.toNat = s.toNat + 2) (hs : s.toNat < 2 ^ 32) (ht : t.length < 2 ^ 62)
    (hfull : full = true → cnt = 0) :
    ∃ tail : List F, run (H := Model env) t zb wb K L s base cnt full = t ++ tail ∧
      tail.length = 2 * L.toNat * (K.toNat + 1) ∧
      RowIs (t ++ tail) (t.length + 2 * L.toNat * K.toNat) L.toNat
        (pathSum (vec env.x zb K) (vec env.x wb K) base.toNat cnt.toNat s.toNat K.toNat) := by
  have hLb : L.toNat < 2 ^ 32 + 2 := by omega
  have hprod : ∀ m, m ≤ 65 → 2 * L.toNat * m ≤ 2 * (2 ^ 32 + 2) * 65 := fun m hm =>
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.le_of_lt hLb)) hm
  unfold run
  simp only []
  rw [loop_append L _ t (fun c => if c = 0 then (one : F) else zero)]
  · rw [loop_append L _ _ (fun _ => (zero : F))]
    · apply loop_inv K _ _ (fun m a => ∃ tail : List F, a = t ++ tail ∧
        tail.length = 2 * L.toNat * (m + 1) ∧
        RowIs (t ++ tail) (t.length + 2 * L.toNat * m) L.toNat
          (pathSum (vec env.x zb K) (vec env.x wb K) base.toNat cnt.toNat s.toNat m))
      · refine ⟨_, List.append_assoc _ _ _, by simp; omega, ?_⟩
        intro cmp c hc
        rw [pathSum_zero, Nat.mul_zero, Nat.add_zero, getD_append_right]
        cases cmp
        · simp only [Bool.false_eq_true, ite_false]
          rw [show L.toNat + c = ((List.range L.toNat).map
              (fun c => if c = 0 then (one : F) else zero)).length + c by simp,
            getD_append_right, getD_range_map _ _ _ hc]
        · simp only [ite_true]
          rw [getD_append_left _ _ _ (by simp; exact hc), getD_range_map _ _ _ hc]
      · rintro m a hm ⟨tail, rfl, hlen, hW⟩
        have hm64 : m < 64 := by omega
        have hp1 := hprod (m + 1) (by omega)
        have hp2 := hprod (m + 2) (by omega)
        have hsucc : 2 * L.toNat * (m + 1 + 1) = 2 * L.toNat * (m + 1) + 2 * L.toNat :=
          Nat.mul_succ _ _
        have hsucc' : 2 * L.toNat * (m + 1) = 2 * L.toNat * m + 2 * L.toNat := Nat.mul_succ _ _
        have hlenA : (t ++ tail).length = t.length + tail.length := List.length_append
        have hrow : (Ops.len (H := Model env) (t ++ tail) - 2 * L).toNat =
            t.length + 2 * L.toNat * m := by
          have h2L : (2 * L).toNat = 2 * L.toNat := u_mul (by simp only [UInt64.reduceToNat]; omega)
          rw [len_def, u_sub (by rw [h2L, u_ofNat (by omega)]; omega), h2L, u_ofNat (by omega)]
          omega
        have hz : (Ops.coord (zb + UInt64.ofNat m) : Model env) = (vec env.x zb K)[m]'(by
            rw [vec_length]; omega) := by rw [coord_def, vec_getElem]
        have hw : (Ops.coord (wb + UInt64.ofNat m) : Model env) = (vec env.x wb K)[m]'(by
            rw [vec_length]; omega) := by rw [coord_def, vec_getElem]
        rw [bit_eq _ _ hm64, bit_eq _ _ hm64, hz, hw,
          step_W (by rw [hrow]; exact hW) (by rw [hrow]; simp; omega) (by simp; omega) hL hs]
        refine ⟨tail ++ _ ++ _, by simp only [List.append_assoc]; rfl, ?_, ?_⟩
        · simp only [List.length_append, List.length_map, List.length_range]; omega
        intro cmp c hc
        have hpos : t.length + 2 * L.toNat * (m + 1) = (t ++ tail).length := by simp; omega
        rw [hpos, ← List.append_assoc, ← List.append_assoc, List.append_assoc (t ++ tail),
          getD_append_right]
        have hk1 : m < (vec env.x zb K).length := by rw [vec_length]; omega
        have hk2 : m < (vec env.x wb K).length := by rw [vec_length]; omega
        cases cmp
        · simp only [Bool.false_eq_true, ite_false]
          rw [show L.toNat + c = ((List.range L.toNat).map (fun nc =>
              nextN (pathSum (vec env.x zb K) (vec env.x wb K) base.toNat cnt.toNat s.toNat m)
                L.toNat s.toNat (base.toNat.testBit m) (cnt.toNat.testBit m) true
                (vec env.x zb K)[m] (vec env.x wb K)[m] nc)).length + c by simp,
            getD_append_right, getD_range_map _ _ _ hc]
          cases full
          · simp only [Bool.false_eq_true, ite_false]
            rw [hL]
            exact nextN_pathSum _ _ _ _ _ _ hk1 hk2 false c
          · rw [hfull rfl]
            exact (pathSum_cnt_zero _ _ _ _ _ _).symm
        · simp only [ite_true]
          rw [getD_append_left _ _ _ (by simp; exact hc), getD_range_map _ _ _ hc, hL]
          exact nextN_pathSum _ _ _ _ _ _ hk1 hk2 true c
    · intro k hk pre _
      rfl
  · intro k hk pre _
    have hk' : (UInt64.ofNat k == 0) = decide (k = 0) := by
      rw [Bool.beq_eq_decide_eq]
      congr 1
      apply propext
      rw [← UInt64.toNat_inj, u_ofNat (by omega)]
      rfl
    rw [push_def, hk']
    by_cases h : k = 0 <;> simp [h]

end run

/-! ## `bitRun` -/

/-- With `count ≤ 2 ^ K`, a full count run as zero and class `count = 2 ^ K`, the class of
an instance `r < 2 ^ K` is the kernel's class exactly when `r < count`. -/
theorem cmpAt_full (K count r : Nat) (hr : r < 2 ^ K) (hc : count ≤ 2 ^ K) :
    cmpAt (if count = 2 ^ K then 0 else count) r K = decide (count = 2 ^ K) ↔ r < count := by
  rw [cmpAt_eq_decide]
  by_cases hf : count = 2 ^ K
  · simp [hf, hr]
  · have hlt : count < 2 ^ K := Nat.lt_of_le_of_ne hc hf
    simp only [hf, ite_false, decide_false, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hr,
      decide_eq_false_iff_not, Nat.not_le]

/-- With stride one from `lo < 2 ^ B`, the path sums after `B` bits of the instances below
`width ≤ 2 ^ B` are the parts of the bit run in each block. -/
theorem pathSum_bitRun (rb ρlo : List F) (B lo width : Nat) (hrb : rb.length = B)
    (hρ : ρlo.length = B) (hlo : lo < 2 ^ B) (hw : width ≤ 2 ^ B) (c : Nat) :
    pathSum rb ρlo lo (if width = 2 ^ B then 0 else width) 1 B (decide (width = 2 ^ B)) c =
      WiringSums.bitRun rb ρlo lo width c := by
  unfold pathSum WiringSums.bitRun
  rw [hrb, ← sumTo_ite_lt _ width (2 ^ B) hw]
  apply sumTo_congr
  intro r hr
  have hcarry : affineCarry lo 1 0 r B = (lo + r) / 2 ^ B := by
    have h := affineCarry_spec lo 1 0 r B
    rw [Nat.div_eq_of_lt hlo, Nat.div_eq_of_lt hr] at h
    simp only [Nat.add_zero, Nat.mul_one, Nat.zero_add] at h
    exact h.symm
  have hcmp := cmpAt_full B width r hr hw
  have ht1 : rb.take B = rb := by rw [← hrb]; exact List.take_length
  have ht2 : ρlo.take B = ρlo := by rw [← hρ]; exact List.take_length
  simp only [affineRow]
  by_cases hrw : r < width
  · rw [ite_t _ _ hrw]
    by_cases hc : (lo + r) / 2 ^ B = c
    · rw [ite_t _ _ ⟨by rw [hcarry]; exact hc, hcmp.2 hrw⟩, ite_t _ _ hc, ht1, ht2]
      simp [one_mul]
    · rw [ite_f _ _ (fun h => hc (hcarry ▸ h.1)), ite_f _ _ hc]
  · rw [ite_f _ _ hrw, ite_f _ _ (fun h => hrw (hcmp.1 h.2))]

section kernels

variable (env : Env F) (t : List F)

/-- The last row of the compiled bit run holds the run's part in each block. -/
theorem bitRun_cells (rbb wb B lo width : UInt64) (ht : t.length < 2 ^ 62) (hB : B.toNat < 64)
    (hlo : lo.toNat < 2 ^ B.toNat) (hw' : width.toNat ≤ 2 ^ B.toNat) :
    ∃ tail : List F,
      bitRun (H := Model env) t rbb wb B lo width = t ++ tail ∧ tail.length = 6 * (B.toNat + 1) ∧
      ∀ c : UInt64, c.toNat < 2 →
        cell (H := Model env) (t ++ tail) (UInt64.ofNat (t.length + tail.length) - 6) 3
            (width == pow2 B) c =
          WiringSums.bitRun (vec env.x rbb B) (vec env.x wb B) lo.toNat width.toNat c.toNat := by
  have hfull : (width == pow2 B) = decide (width.toNat = 2 ^ B.toNat) := by
    rw [Bool.beq_eq_decide_eq]
    exact decide_eq_decide.2 (by rw [← UInt64.toNat_inj, pow2_toNat B hB])
  unfold bitRun
  simp only []
  obtain ⟨tail, h1, h2, h3⟩ := run_cells (env := env) t rbb wb B 3 1 lo
    (if (width == pow2 B) = true then 0 else width) (width == pow2 B) hB rfl (by decide) ht
    (fun h => by simp only [h, ite_true])
  refine ⟨tail, h1, by rw [h2]; rfl, ?_⟩
  intro c hc
  have hB6 : 6 * B.toNat ≤ 6 * 63 := Nat.mul_le_mul_left 6 (by omega)
  have h3' : RowIs (t ++ tail) (UInt64.ofNat (t.length + tail.length) - 6).toNat (3 : UInt64).toNat
      (pathSum (vec env.x rbb B) (vec env.x wb B) lo.toNat
        (if (width == pow2 B) = true then 0 else width).toNat (1 : UInt64).toNat B.toNat) := by
    have hrow : (UInt64.ofNat (t.length + tail.length) - 6).toNat =
        t.length + 2 * (3 : UInt64).toNat * B.toNat := by
      have h2' : tail.length = 6 * B.toNat + 6 := by rw [h2]; rfl
      rw [u_sub (by rw [u_ofNat (by omega)]; simp only [UInt64.reduceToNat]; omega),
        u_ofNat (by omega)]
      simp only [UInt64.reduceToNat]
      omega
    rw [hrow]
    exact h3
  rw [cell_W h3' (by
      have h2' : tail.length = 6 * B.toNat + 6 := by rw [h2]; rfl
      rw [u_sub (by rw [u_ofNat (by omega)]; simp only [UInt64.reduceToNat]; omega),
        u_ofNat (by omega)]
      simp only [UInt64.reduceToNat]; omega) _ c (by simp only [UInt64.reduceToNat]; omega)]
  have hcnt : (if (width == pow2 B) = true then (0 : UInt64) else width).toNat =
      if width.toNat = 2 ^ B.toNat then 0 else width.toNat := by
    rw [hfull]; by_cases h : width.toNat = 2 ^ B.toNat <;> simp [h]
  rw [hcnt, hfull]
  exact pathSum_bitRun _ _ _ _ _ (vec_length _ _ _) (vec_length _ _ _) hlo hw' _

end kernels

/-! ## `affine`, `strideSum`, `stridedSide` -/

theorem vec_take (x : List F) (b n k : UInt64) (hk : k.toNat ≤ n.toNat) :
    (vec x b n).take k.toNat = vec x b k := by
  apply List.ext_getElem
  · simp [vec_length, Nat.min_eq_left hk]
  · intro i h1 h2
    simp [vec]

theorem vec_drop (x : List F) (b n k : UInt64) (hk : k.toNat ≤ n.toNat) :
    (vec x b n).drop k.toNat = vec x (b + k) (n - k) := by
  apply List.ext_getElem
  · simp [vec_length, u_sub hk]
  · intro i h1 h2
    simp only [vec, List.getElem_drop, List.getElem_map, List.getElem_range]
    rw [UInt64.ofNat_add, UInt64.ofNat_toNat, UInt64.add_assoc]

theorem pathSum_take (z w : List F) (base cnt s k : Nat) :
    pathSum z (w.take k) base cnt s k = pathSum z w base cnt s k := by
  funext cmp c
  simp [pathSum, affineRow, List.take_take]

/-- The automaton's last row against the high coordinates of `ρ`: the strided sum. -/
theorem affine_sum (z ρ : List F) (base s count : Nat) (hzρ : z.length ≤ ρ.length)
    (hc : count ≤ 2 ^ z.length) :
    sumTo (fun c => mul (pathSum z ρ base (if count = 2 ^ z.length then 0 else count) s z.length
        (decide (count = 2 ^ z.length)) c) (eqVec (ρ.drop z.length) (base / 2 ^ z.length + c)))
      (s + 2) = WiringSums.strideSum z ρ base s count := by
  unfold pathSum WiringSums.strideSum
  simp only [← sumTo_mul_right_local]
  rw [sumTo_comm_local, ← sumTo_ite_lt _ count (2 ^ z.length) hc]
  apply sumTo_congr
  intro r hr
  have hcr := carry_lt base s r z.length
  rw [sumTo_unique _ _ _ hcr (fun i _ hi => by
    simp only [affineRow]
    rw [ite_f _ _ (fun h => hi h.1.symm), zero_mul])]
  have hcmp := cmpAt_full z.length count r hr hc
  by_cases hrc : r < count
  · rw [affineRow, ite_t _ _ ⟨rfl, hcmp.2 hrc⟩, ite_t _ _ hrc,
      affine_tail_identity [(one : F)] z ρ base s 0 r hr hzρ]
    simp [one_mul]
  · rw [affineRow, ite_f _ _ (fun h => hrc (hcmp.1 h.2)), zero_mul, ite_f _ _ hrc]

theorem tzFrom_le (x k : UInt64) : (tzFrom x k).toNat ≤ 63 := by
  fun_induction tzFrom x k with
  | case1 k h hb =>
    have := UInt64.lt_iff_toNat_lt.1 h; simp only [UInt64.reduceToNat] at this; omega
  | case2 k h hb ih => exact ih
  | case3 k h => decide

theorem append4 {α : Type} (t a b c d : List α) : t ++ a ++ b ++ c ++ d = t ++ (a ++ b ++ c ++ d) := by
  simp only [List.append_assoc]

/-- A position `base + k · stride` computed in `UInt64` wraps modulo `2 ^ 64`. -/
theorem toNat_add_mul (base stride : UInt64) (k : Nat) (hk : k < 2 ^ 64) :
    (base + UInt64.ofNat k * stride).toNat = (base.toNat + k * stride.toNat) % 2 ^ 64 := by
  rw [UInt64.toNat_add, UInt64.toNat_mul, u_ofNat hk, Nat.add_mod_mod]

section kernels2

variable (env : Env F) (t : List F)

/-- The compiled automaton sum is the strided sum with an odd part `s`. -/
theorem affine_eq (zb K wb n base s count : UInt64) (ht : t.length < 2 ^ 62)
    (hK : K.toNat < 64) (hKn : K.toNat ≤ n.toNat) (hc : count.toNat ≤ 2 ^ K.toNat)
    (hb : base.toNat < 2 ^ 62) (hs : s.toNat < 2 ^ 32) :
    ∃ tail : List F, affine (H := Model env) t zb K wb n base s count = t ++ tail ∧
      tail.length = 2 * (s.toNat + 2) * (K.toNat + 1) + 1 ∧
      top (H := Model env) (t ++ tail) =
        WiringSums.strideSum (vec env.x zb K) (vec env.x wb n) base.toNat s.toNat count.toNat := by
  have hL : (s + 2).toNat = s.toNat + 2 := u_add (by simp only [UInt64.reduceToNat]; omega)
  have hfull : (count == pow2 K) = decide (count.toNat = 2 ^ K.toNat) := by
    rw [Bool.beq_eq_decide_eq]
    exact decide_eq_decide.2 (by rw [← UInt64.toNat_inj, pow2_toNat K hK])
  have hprod : 2 * (s.toNat + 2) * (K.toNat + 1) ≤ 2 * (2 ^ 32 + 2) * 64 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) (by omega)
  have hprod' : 2 * (s.toNat + 2) * K.toNat ≤ 2 * (2 ^ 32 + 2) * 64 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) (by omega)
  have hsucc : 2 * (s.toNat + 2) * (K.toNat + 1) = 2 * (s.toNat + 2) * K.toNat + 2 * (s.toNat + 2) :=
    Nat.mul_succ _ _
  unfold affine
  simp only []
  obtain ⟨tail, h1, h2, h3⟩ := run_cells (env := env) t zb wb K (s + 2) s base
    (if (count == pow2 K) = true then 0 else count) (count == pow2 K) hK hL hs ht
    (fun h => by simp only [h, ite_true])
  rw [hL] at h2 h3
  rw [h1]
  refine ⟨tail ++ [_], by rw [push_def, List.append_assoc], by simp [h2], ?_⟩
  rw [← List.append_assoc, top_append _ _ (by simp; omega), sum_eq, hL]
  have hrow : (Ops.len (H := Model env) (t ++ tail) - 2 * (s + 2)).toNat =
      t.length + 2 * (s.toNat + 2) * K.toNat := by
    have h2L : (2 * (s + 2)).toNat = 2 * (s.toNat + 2) :=
      by rw [u_mul (by simp only [UInt64.reduceToNat]; omega), hL]; rfl
    rw [len_def, u_sub (by rw [h2L, u_ofNat (by simp; omega)]; simp; omega), h2L,
      u_ofNat (by simp; omega)]
    simp; omega
  have hW : RowIs (t ++ tail) (Ops.len (H := Model env) (t ++ tail) - 2 * (s + 2)).toNat
      (s + 2).toNat (pathSum (vec env.x zb K) (vec env.x wb K) base.toNat
        (if (count == pow2 K) = true then 0 else count).toNat s.toNat K.toNat) := by
    rw [hrow, hL]; exact h3
  have hcnt : (if (count == pow2 K) = true then (0 : UInt64) else count).toNat =
      if count.toNat = 2 ^ K.toNat then 0 else count.toNat := by
    rw [hfull]; by_cases h : count.toNat = 2 ^ K.toNat <;> simp [h]
  have hz : K.toNat = (vec env.x zb K).length := (vec_length _ _ _).symm
  have key := affine_sum (vec env.x zb K) (vec env.x wb n) base.toNat s.toNat count.toNat
    (by rw [vec_length, vec_length]; exact hKn) (by rw [vec_length]; exact hc)
  rw [vec_length] at key
  rw [← key]
  apply sumTo_congr
  intro c hc'
  have hc64 : (UInt64.ofNat c).toNat = c := u_ofNat (by omega)
  rw [mulz_def, cell_W hW (by rw [hrow, hL]; simp; omega) _ _ (by rw [hc64, hL]; exact hc'), eq_def,
    hc64, hcnt, hfull, ← vec_take env.x wb n K hKn, pathSum_take, ← vec_drop env.x wb n K hKn,
    u_add (by rw [u_shr _ _ hK, hc64]; have := Nat.div_le_self base.toNat (2 ^ K.toNat); omega),
    u_shr _ _ hK, hc64]

/-- The compiled strided sum is the sum. -/
theorem strideSum_eq (zb K wb n base stride count : UInt64) (ht : t.length < 2 ^ 62)
    (hn : n.toNat ≤ 64) :
    ∃ tail : List F,
      strideSum (H := Model env) t zb K wb n base stride count = t ++ tail ∧ tail.length ≤ 2 ^ 41 ∧
      top (H := Model env) (t ++ tail) =
        WiringSums.strideSum (vec env.x zb K) (vec env.x wb n) base.toNat stride.toNat
          count.toNat := by
  have htz63 : (if (stride == 0) = true then (0 : UInt64) else tzOf stride).toNat ≤ 63 := by
    split
    · decide
    · exact tzFrom_le _ _
  unfold strideSum
  simp only []
  generalize (if (stride == 0) = true then (0 : UInt64) else tzOf stride) = tz at htz63 ⊢
  have htz : tz.toNat < 64 := by omega
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hK, -⟩, htzn⟩, hKn⟩, hsh⟩, hc⟩, hb⟩, hs⟩, -⟩ := h
    have hK' : K.toNat < 64 := UInt64.lt_iff_toNat_lt.1 hK
    have htzn' : tz.toNat ≤ n.toNat := UInt64.le_iff_toNat_le.1 htzn
    have hKn' : K.toNat ≤ (n - tz).toNat := UInt64.le_iff_toNat_le.1 hKn
    have hc' : count.toNat ≤ 2 ^ K.toNat := by
      rw [← pow2_toNat K hK']; exact UInt64.le_iff_toNat_le.1 hc
    have hb' : (base >>> tz).toNat < 2 ^ 62 := by
      have := UInt64.lt_iff_toNat_lt.1 hb
      rw [pow2_toNat 62 (by decide)] at this
      rw [u_shr _ _ htz]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) this
    have hs' : (stride >>> tz).toNat < 2 ^ 32 := by
      have := UInt64.lt_iff_toNat_lt.1 hs
      rwa [pow2_toNat 32 (by decide)] at this
    have hdvd : 2 ^ tz.toNat ∣ stride.toNat := by
      have h1 := congrArg UInt64.toNat hsh
      rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt htz, Nat.shiftLeft_eq, u_shr _ _ htz] at h1
      have hle : stride.toNat / 2 ^ tz.toNat * 2 ^ tz.toNat ≤ stride.toNat := Nat.div_mul_le_self _ _
      rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hle stride.toNat_lt)] at h1
      exact ⟨stride.toNat / 2 ^ tz.toNat, by rw [Nat.mul_comm]; exact h1.symm⟩
    obtain ⟨tail, h1, h2, h3⟩ := affine_eq env t zb K (wb + tz) (n - tz) (base >>> tz)
      (stride >>> tz) count ht hK' hKn' hc' hb' hs'
    rw [h1]
    refine ⟨tail ++ [_], by rw [push_def, List.append_assoc], ?_, ?_⟩
    · have hprod : 2 * ((stride >>> tz).toNat + 2) * (K.toNat + 1) ≤ 2 * (2 ^ 32 + 2) * 64 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) (by omega)
      simp only [List.length_append, List.length_singleton]; omega
    · have hprod : 2 * ((stride >>> tz).toNat + 2) * (K.toNat + 1) ≤ 2 * (2 ^ 32 + 2) * 64 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) (by omega)
      rw [← List.append_assoc, top_append _ _ (by simp; omega), mul_def, eq_def, h3,
        WiringSumsSplit.strideSum_factor (vec env.x zb K) (vec env.x wb n) base.toNat stride.toNat
          count.toNat tz.toNat (by rw [vec_length]; exact htzn') hdvd,
        vec_take env.x wb n tz htzn', vec_drop env.x wb n tz htzn', u_shr _ _ htz, u_shr _ _ htz]
  · refine ⟨[_], rfl, by simp, ?_⟩
    rw [top_append _ _ (by omega), sum_eq]
    unfold WiringSums.strideSum
    apply sumTo_congr
    intro k hk
    have hk64 : k < 2 ^ 64 := Nat.lt_trans hk count.toNat_lt
    rw [mulz_def, eq_def, eq_def, u_ofNat hk64, toNat_add_mul _ _ _ hk64,
      WiringSumsSplit.eqVec_mod64 _ (by rw [vec_length]; exact hn)]
    exact LawfulCommRing.mul_comm _ _

/-- The strided side's automaton and term-by-term branches compute the sum. -/
theorem stridedSideCore_eq (rkb K rbb B wb n start stride count width : UInt64)
    (ht : t.length < 2 ^ 61) (hn : n.toNat ≤ 64) :
    ∃ tail : List F,
      stridedSideCore (H := Model env) t rkb K rbb B wb n start stride count width = t ++ tail ∧
      tail.length ≤ 2 ^ 43 ∧
      top (H := Model env) (t ++ tail) =
        WiringSums.stridedSide (vec env.x rkb K) (vec env.x rbb B) (vec env.x wb n)
          start.toNat stride.toNat count.toNat width.toNat := by
  unfold stridedSideCore
  simp only []
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hB, hBn⟩, -⟩, hlow⟩, -⟩, hw⟩, hst⟩ := h
    have hB' : B.toNat < 64 := UInt64.lt_iff_toNat_lt.1 hB
    have hBn' : B.toNat ≤ n.toNat := UInt64.le_iff_toNat_le.1 hBn
    have hp : 0 < 2 ^ B.toNat := Nat.two_pow_pos _
    have hpow : 2 ^ B.toNat ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
    have hw' : width.toNat ≤ 2 ^ B.toNat := by
      rw [← pow2_toNat B hB']; exact UInt64.le_iff_toNat_le.1 hw
    have hst' : start.toNat < 2 ^ 62 := by
      have := UInt64.lt_iff_toNat_lt.1 hst; rwa [pow2_toNat 62 (by decide)] at this
    have hdvd : 2 ^ B.toNat ∣ stride.toNat := by
      have := congrArg UInt64.toNat hlow
      rw [low_toNat _ _ hB'] at this
      exact Nat.dvd_of_mod_eq_zero this
    have hlo : (low start B).toNat = start.toNat % 2 ^ B.toNat := low_toNat _ _ hB'
    have hlo' : (low start B).toNat < 2 ^ B.toNat := by rw [hlo]; exact Nat.mod_lt _ hp
    have hnB : (n - B).toNat ≤ 64 := by rw [u_sub hBn']; omega
    have hsplit := WiringSumsSplit.stridedSide_split (vec env.x rkb K) (vec env.x rbb B)
      (vec env.x wb n) start.toNat stride.toNat count.toNat width.toNat B.toNat (vec_length _ _ _)
      (by rw [vec_length]; exact hBn') hdvd hw'
    rw [vec_take env.x wb n B hBn', vec_drop env.x wb n B hBn'] at hsplit
    obtain ⟨tail1, e1, l1, c1⟩ := bitRun_cells env t rbb wb B (low start B) width (by omega) hB'
      hlo' hw'
    have hB6 : 6 * (B.toNat + 1) ≤ 6 * 64 := Nat.mul_le_mul_left 6 (by omega)
    have hlen1 : (t ++ tail1).length < 2 ^ 62 := by simp only [List.length_append]; omega
    have hd : ∀ c : UInt64, c.toNat < 2 →
        cell (H := Model env) (t ++ tail1) (Ops.len (H := Model env) (t ++ tail1) - 6) 3
          (width == pow2 B) c =
        WiringSums.bitRun (vec env.x rbb B) (vec env.x wb B) (start.toNat % 2 ^ B.toNat)
          width.toNat c.toNat := by
      intro c hc
      rw [len_def, List.length_append, c1 c hc, hlo]
    have hd0 := hd 0 (by decide)
    have hd1 := hd 1 (by decide)
    simp only [UInt64.reduceToNat] at hd0 hd1
    obtain ⟨tail2, e2, l2, c2⟩ := strideSum_eq env (t ++ tail1) rkb K (wb + B) (n - B)
      (start >>> B) (stride >>> B) count hlen1 hnB
    rw [u_shr _ _ hB', u_shr _ _ hB'] at c2
    rw [e1, e2]
    have hcond : (low start B + width ≤ pow2 B) ↔
        start.toNat % 2 ^ B.toNat + width.toNat ≤ 2 ^ B.toNat := by
      rw [UInt64.le_iff_toNat_le, u_add (by omega), hlo, pow2_toNat B hB']
    by_cases hc : low start B + width ≤ pow2 B
    · rw [ite_t _ _ hc]
      simp only [push_def, zero_def]
      refine ⟨_, append4 _ _ _ _ _, ?_, ?_⟩
      · simp only [List.length_append, List.length_singleton]; omega
      · have hz : top (H := Model env) (t ++ tail1 ++ tail2 ++ [(zero : F)]) = (zero : F) :=
          top_append _ _ (by simp only [List.length_append]; omega)
        rw [← append4, top_append _ _ (by simp only [List.length_append, List.length_singleton]; omega),
          hz, add_def, mul_def, mul_def, hd0, hd1, c2, hsplit,
          WiringSumsSplit.bitRun_one_eq_zero _ _ _ _ (by rw [vec_length]; exact hcond.1 hc)]
        simp only [zero_mul]
    · rw [ite_f _ _ hc]
      have hlen2 : (t ++ tail1 ++ tail2).length < 2 ^ 62 := by
        simp only [List.length_append]; omega
      obtain ⟨tail3, e3, l3, c3⟩ := strideSum_eq env (t ++ tail1 ++ tail2) rkb K (wb + B) (n - B)
        ((start >>> B) + 1) (stride >>> B) count hlen2 hnB
      have hs1 : ((start >>> B) + 1).toNat = start.toNat / 2 ^ B.toNat + 1 := by
        have := Nat.div_le_self start.toNat (2 ^ B.toNat)
        rw [u_add (by rw [u_shr _ _ hB']; simp only [UInt64.reduceToNat]; omega), u_shr _ _ hB']
        rfl
      rw [hs1, u_shr _ _ hB'] at c3
      rw [e3]
      simp only [push_def]
      refine ⟨_, append4 _ _ _ _ _, ?_, ?_⟩
      · simp only [List.length_append, List.length_singleton]; omega
      · rw [← append4, top_append _ _ (by simp only [List.length_append]; omega),
          add_def, mul_def, mul_def, hd0, hd1, c2, c3, hsplit]
  · refine ⟨[_], rfl, by simp, ?_⟩
    rw [top_append _ _ (by omega), sum_eq]
    unfold WiringSums.stridedSide
    apply sumTo_congr
    intro k hk
    have hk64 : k < 2 ^ 64 := Nat.lt_trans hk count.toNat_lt
    rw [sum_eq]
    apply sumTo_congr
    intro b hb
    have hb64 : b < 2 ^ 64 := Nat.lt_trans hb width.toNat_lt
    have hidx : (start + UInt64.ofNat k * stride + UInt64.ofNat b).toNat =
        (start.toNat + k * stride.toNat + b) % 2 ^ 64 := by
      rw [UInt64.toNat_add, toNat_add_mul _ _ _ hk64, u_ofNat hb64, Nat.mod_add_mod]
    rw [mulz_def, mul_def, eq_def, eq_def, eq_def, u_ofNat hk64, u_ofNat hb64, hidx,
      WiringSumsSplit.eqVec_mod64 _ (by rw [vec_length]; exact hn)]
    exact LawfulCommRing.mul_comm _ _

/-- A strided side whose positions all share their bits from `h` on with `start`, at a point
whose coordinates from `h` on give that common part the factor zero, sums to zero. -/
theorem stridedSide_far (ρ rk rb : List F) (start stride count width h : Nat) (hh : h ≤ ρ.length)
    (hc : 0 < count) (hw : 0 < width)
    (hlast : (start + (count - 1) * stride + (width - 1)) / 2 ^ h = start / 2 ^ h)
    (hz : eqVec (ρ.drop h) (start / 2 ^ h) = (CommRingOps.zero : F)) :
    WiringSums.stridedSide rk rb ρ start stride count width = CommRingOps.zero := by
  unfold WiringSums.stridedSide
  rw [← sumTo_zero (F := F) count]
  apply sumTo_congr
  intro k hk
  rw [← sumTo_zero (F := F) width]
  apply sumTo_congr
  intro b hb
  have hk' : k * stride ≤ (count - 1) * stride := Nat.mul_le_mul_right _ (by omega)
  have hlo : start / 2 ^ h ≤ (start + k * stride + b) / 2 ^ h := Nat.div_le_div_right (by omega)
  have hhi : (start + k * stride + b) / 2 ^ h ≤ start / 2 ^ h := by
    rw [← hlast]; exact Nat.div_le_div_right (by omega)
  rw [WiringSumsSplit.eqVec_split ρ h _ hh, show (start + k * stride + b) / 2 ^ h = start / 2 ^ h by omega,
    hz, mul_zero, mul_zero]

/-- The compiled strided side is the sum: `stridedSideCore_eq`, or zero by `stridedSide_far` where
the code skips it. -/
theorem stridedSide_eq (rkb K rbb B wb n start stride count width : UInt64)
    (ht : t.length < 2 ^ 61) (hn : n.toNat ≤ 64) :
    ∃ tail : List F,
      stridedSide (H := Model env) t rkb K rbb B wb n start stride count width = t ++ tail ∧
      tail.length ≤ 2 ^ 43 ∧
      top (H := Model env) (t ++ tail) =
        WiringSums.stridedSide (vec env.x rkb K) (vec env.x rbb B) (vec env.x wb n)
          start.toNat stride.toNat count.toNat width.toNat := by
  unfold stridedSide
  simp only []
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hc, hw⟩, hst⟩, hsd⟩, hct⟩, hwd⟩, hh64⟩, hhn⟩, hsh⟩, hz⟩ := h
    refine ⟨[_], rfl, by simp, ?_⟩
    rw [top_append _ _ (by omega)]
    generalize hH : bitLen (start ^^^ (start + (count - 1) * stride + (width - 1))) = H at hh64 hhn hsh hz
    have hH' : H.toNat < 64 := UInt64.lt_iff_toNat_lt.1 hh64
    have hHn : H.toNat ≤ n.toNat := UInt64.le_iff_toNat_le.1 hhn
    have hc' : 0 < count.toNat := by
      rcases Nat.eq_zero_or_pos count.toNat with e | e
      · exact absurd (UInt64.toNat_inj.mp (by rw [e]; rfl)) hc
      · exact e
    have hw' : 0 < width.toNat := by
      rcases Nat.eq_zero_or_pos width.toNat with e | e
      · exact absurd (UInt64.toNat_inj.mp (by rw [e]; rfl)) hw
      · exact e
    have hst' : start.toNat < 2 ^ 62 := by
      have := UInt64.lt_iff_toNat_lt.1 hst; rwa [pow2_toNat 62 (by decide)] at this
    have hsd' : stride.toNat < 2 ^ 30 := by
      have := UInt64.lt_iff_toNat_lt.1 hsd; rwa [pow2_toNat 30 (by decide)] at this
    have hct' : count.toNat ≤ 2 ^ 30 := by
      have := UInt64.le_iff_toNat_le.1 hct; rwa [pow2_toNat 30 (by decide)] at this
    have hwd' : width.toNat ≤ 2 ^ 30 := by
      have := UInt64.le_iff_toNat_le.1 hwd; rwa [pow2_toNat 30 (by decide)] at this
    have hc1 : (count - 1).toNat = count.toNat - 1 := u_sub (by simp only [UInt64.reduceToNat]; omega)
    have hw1 : (width - 1).toNat = width.toNat - 1 := u_sub (by simp only [UInt64.reduceToNat]; omega)
    have hm : (count.toNat - 1) * stride.toNat ≤ 2 ^ 30 * 2 ^ 30 :=
      Nat.mul_le_mul (by omega) (by omega)
    have hmul : ((count - 1) * stride).toNat = (count.toNat - 1) * stride.toNat := by
      rw [u_mul (by rw [hc1]; omega), hc1]
    have hlast : (start + (count - 1) * stride + (width - 1)).toNat =
        start.toNat + (count.toNat - 1) * stride.toNat + (width.toNat - 1) := by
      rw [u_add (by rw [u_add (by rw [hmul]; omega), hmul, hw1]; omega), u_add (by rw [hmul]; omega),
        hmul, hw1]
    have hsh' := congrArg UInt64.toNat hsh
    rw [u_shr _ _ hH', u_shr _ _ hH', hlast] at hsh'
    rw [isZero_def] at hz
    have hz := env.isZ_ok _ hz
    rw [eq_def, u_shr _ _ hH', ← vec_drop env.x wb n H hHn] at hz
    exact (stridedSide_far _ _ _ _ _ _ _ _ (by rw [vec_length]; exact hHn) hc' hw' hsh'.symm hz).symm
  · exact stridedSideCore_eq env _ _ _ _ _ _ _ _ _ _ _ ht hn

end kernels2

end Dsig.Verifier.WiringCSound
