/- SPDX-License-Identifier: AGPL-3.0-or-later -/
import PanZk.Zkvm.TransparentVmSpec
import Dsig.Sheetpan.Shift

/-! # The bilinear form of a word shift, by quadrants

A shift reads bit `src(dst)` for bit `dst`. A verifier of word rows needs its form
`Σ_dst eq(x, dst) eq(y, src(dst))` at two drawn points of six coordinates. That is the
multilinear extension of a `64 × 64` matrix of bits, and shifts are regular: split in
quadrants again and again, a shift's matrix has few distinct blocks. `form` computes a block
from its quadrants, each distinct block once, over all the shifts of a region: the identity
costs five products, where the sum over `dst` costs sixty-four and the tables of `eq` more.

`form_spec` is that the register `form` returns holds the form (`mat`), and `mat_eq_sum` that
the form is the sum over `dst`. -/

namespace PanZk.Zkvm.TransparentShift

open PanZk.Zkvm.TransparentRun PanZk.Zkvm.TransparentVm PanZk.Zkvm.TransparentVmSpec
open Dsig.BinField
open Dsig.Sheetpan (srcBit)

set_option autoImplicit false

variable {F : ChallengeField}

/-! ## The matrix -/

/-- A matrix of `2^n` rows with at most one bit a row: each row's column. -/
abbrev Block := List (Option Nat)

/-- The columns of half `j`, counted from its first. -/
def half (n : Nat) (j : Bool) (e : Option Nat) : Option Nat :=
  match e with
  | some s => if s.testBit n = j then some (s % 2 ^ n) else none
  | none => none

/-- Quadrant `(i, j)` of a block of `2^(n + 1)` rows. -/
def quad (n : Nat) (b : Block) (i j : Bool) : Block :=
  (if i then b.drop (2 ^ n) else b.take (2 ^ n)).map (half n j)

/-- The factor of `eq` at a coordinate and a bit. -/
def sel (x : F.E) (i : Bool) : F.E := if i then x else 1 + x

/-- The multilinear extension of a block at `(x, y)`, coordinate `k` the bit `k` of an index. -/
def mat (x y : Nat → F.E) : Nat → Block → F.E
  | 0, b => if b = [some 0] then 1 else 0
  | n + 1, b =>
    sel (x n) false * sel (y n) false * mat x y n (quad n b false false)
      + sel (x n) false * sel (y n) true * mat x y n (quad n b false true)
      + sel (x n) true * sel (y n) false * mat x y n (quad n b true false)
      + sel (x n) true * sel (y n) true * mat x y n (quad n b true true)

theorem mat_succ (x y : Nat → F.E) (n : Nat) (b : Block) :
    mat x y (n + 1) b =
      sel (x n) false * sel (y n) false * mat x y n (quad n b false false)
        + sel (x n) false * sel (y n) true * mat x y n (quad n b false true)
        + sel (x n) true * sel (y n) false * mat x y n (quad n b true false)
        + sel (x n) true * sel (y n) true * mat x y n (quad n b true true) := rfl

/-! ## The computation -/

/-- What is known of a block's form: a bit, or the register that holds it. -/
inductive Term where
  | bit (b : Bool)
  | reg (v : V)
  deriving DecidableEq, Repr

/-- A sum of some of `1`, `x`, `y` and `x y`. -/
structure Mask where
  one : Bool
  x : Bool
  y : Bool
  xy : Bool
  deriving DecidableEq, Repr

def Mask.add (a b : Mask) : Mask := ⟨a.one != b.one, a.x != b.x, a.y != b.y, a.xy != b.xy⟩

/-- `sel x i * sel y j`. -/
def Mask.sel : Bool → Bool → Mask
  | false, false => ⟨true, true, true, true⟩
  | false, true => ⟨false, false, true, true⟩
  | true, false => ⟨false, true, false, true⟩
  | true, true => ⟨false, false, false, true⟩

/-- Add `m` to the coefficient of `t`. -/
def collect (t : Term) (m : Mask) : List (Term × Mask) → List (Term × Mask)
  | [] => [(t, m)]
  | (t', m') :: l => if t = t' then (t, m.add m') :: l else (t', m') :: collect t m l

/-- The registers that a mask sums. -/
def Mask.regs (m : Mask) (rx ry rp : V) : List V :=
  (if m.x then [rx] else []) ++ (if m.y then [ry] else []) ++ (if m.xy then [rp] else [])

/-- The registers whose sum, with a bit, is the sum of the coefficients times their terms. -/
def combine (rx ry rp : V) : List (Term × Mask) → VM F (Bool × List V)
  | [] => return (false, [])
  | (.bit false, _) :: l => combine rx ry rp l
  | (.bit true, m) :: l => do
    let (c, vs) ← combine rx ry rp l
    return (m.one != c, m.regs rx ry rp ++ vs)
  | (.reg v, m) :: l => do
    let k ← lin (if m.one then 1 else 0) ((m.regs rx ry rp).map fun r => (r, 1))
    let q ← mul k v
    let (c, vs) ← combine rx ry rp l
    return (c, q :: vs)

/-- Blocks whose forms registers hold. -/
abbrev Known := List ((Nat × Block) × V)

/-- The form of a block of `2^n` rows, and what is known after it. `rx`, `ry` and `rp` are the registers of the coordinates and
of their products. -/
def form (rx ry rp : Nat → V) : Nat → Block → Known → VM F (Term × Known)
  | 0, b, known => return (.bit (b = [some 0]), known)
  | n + 1, b, known =>
    if b.all (·.isNone) then return (.bit false, known) else
    match known.lookup (n + 1, b) with
    | some v => return (.reg v, known)
    | none => do
      let (t00, known) ← form rx ry rp n (quad n b false false) known
      let (t01, known) ← form rx ry rp n (quad n b false true) known
      let (t10, known) ← form rx ry rp n (quad n b true false) known
      let (t11, known) ← form rx ry rp n (quad n b true true) known
      let (c, vs) ← combine (rx n) (ry n) (rp n)
        (collect t00 (.sel false false) (collect t01 (.sel false true)
          (collect t10 (.sel true false) (collect t11 (.sel true true) []))))
      let v ← lin (if c then 1 else 0) (vs.map fun r => (r, 1))
      return (.reg v, ((n + 1, b), v) :: known)

/-- The matrix of the shift packed as `op`. -/
def block (op : Nat) : Block := (List.range 64).map (srcBit op)

/-- The form of the shift packed as `op` at two points of six coordinates, and what is known after it. -/
def shift (rx ry rp : Nat → V) (op : Nat) (known : Known) : VM F (V × Known) := do
  match ← form rx ry rp 6 (block op) known with
  | (.reg v, known) => return (v, known)
  | (.bit b, known) => return (← const (if b then 1 else 0), known)

/-! ## What it computes -/

variable {S : Streams}

/-- The value of a term. -/
def Term.Is (S : Streams) (s : St F) (t : Term) (e : F.E) : Prop :=
  match t with
  | .bit b => e = if b then 1 else 0
  | .reg v => Holds S s v e

theorem Term.Is.mono {s s' : St F} {c : Prop} {t : Term} {e : F.E} (h : Ext S s s' c) (ht : t.Is S s e) : t.Is S s' e := by
  cases t with
  | bit b => exact ht
  | reg v => exact Holds.mono h ht

def Mask.val (x y : F.E) (m : Mask) : F.E :=
  (if m.one then 1 else 0) + (if m.x then x else 0) + (if m.y then y else 0) + (if m.xy then x * y else 0)

theorem Mask.val_add (x y : F.E) (a b : Mask) : (a.add b).val x y = a.val x y + b.val x y := by
  obtain ⟨a1, a2, a3, a4⟩ := a
  obtain ⟨b1, b2, b3, b4⟩ := b
  cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
    simp only [Mask.add, Mask.val, bne_self_eq_false, Bool.true_bne, Bool.false_bne, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte] <;> grind

theorem Mask.val_sel (x y : F.E) (i j : Bool) :
    (Mask.sel i j).val x y = TransparentShift.sel x i * TransparentShift.sel y j := by
  cases i <;> cases j <;> simp only [Mask.sel, Mask.val, TransparentShift.sel, Bool.false_eq_true, ↓reduceIte] <;> grind

/-- Every register of a list holds its value. -/
inductive HoldsAll (S : Streams) (s : St F) : List V → List F.E → Prop
  | nil : HoldsAll S s [] []
  | cons {v : V} {e : F.E} {vs : List V} {es : List F.E} : Holds S s v e → HoldsAll S s vs es → HoldsAll S s (v :: vs) (e :: es)

theorem HoldsAll.mono {s s' : St F} {c : Prop} {vs : List V} {es : List F.E} (h : Ext S s s' c) (hv : HoldsAll S s vs es) :
    HoldsAll S s' vs es := by
  induction hv with
  | nil => exact .nil
  | cons h1 _ ih => exact .cons (h1.mono h) ih

theorem HoldsAll.append {s : St F} {vs ws : List V} {es fs : List F.E} (h : HoldsAll S s vs es) (h' : HoldsAll S s ws fs) :
    HoldsAll S s (vs ++ ws) (es ++ fs) := by
  induction h with
  | nil => exact h'
  | cons h1 _ ih => exact .cons h1 ih

def total (es : List F.E) : F.E := es.foldr (· + ·) 0

theorem total_append (a b : List F.E) : total (a ++ b) = total a + total b := by
  induction a with
  | nil => show total b = 0 + total b; grind
  | cons x a ih => show x + total (a ++ b) = x + total a + total b; rw [ih]; grind

theorem lin_total {s : St F} {vs : List V} {es : List F.E} (h : HoldsAll S s vs es) (c : F.E) :
    (vs.map fun r => (r, (1 : F.E))).foldl (fun acc t => acc + t.2 * (den S s).x t.1) c = c + total es := by
  induction h generalizing c with
  | nil => show c = c + 0; grind
  | cons h1 _ ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [ih, h1.2]
    show _ = c + (_ + total _)
    grind

/-- A sum of registers and a bit. -/
theorem linSum_spec {s : St F} (h : Inv S s) {vs : List V} {es : List F.E} (hv : HoldsAll S s vs es) (c : F.E) :
    Spec S s (lin c (vs.map fun r => (r, 1))) True (Val S s (c + total es)) := by
  rw [← lin_total hv c]
  exact value_spec h rfl

theorem mask_regs {s : St F} {rx ry rp : V} {x y : F.E} (hx : Holds S s rx x) (hy : Holds S s ry y) (hp : Holds S s rp (x * y))
    (m : Mask) : ∃ es, HoldsAll S s (m.regs rx ry rp) es ∧ (if m.one then 1 else 0) + total es = m.val x y := by
  obtain ⟨m1, m2, m3, m4⟩ := m
  refine ⟨(if m2 then [x] else []) ++ (if m3 then [y] else []) ++ (if m4 then [x * y] else []), ?_, ?_⟩
  · cases m2 <;> cases m3 <;> cases m4 <;>
      simp only [Mask.regs, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil, List.cons_append] <;>
      first
        | exact .nil
        | exact .cons ‹_› .nil
        | exact .cons ‹_› (.cons ‹_› .nil)
        | exact .cons hx (.cons hy (.cons hp .nil))
        | exact .cons hx .nil
        | exact .cons hy .nil
        | exact .cons hp .nil
        | exact .cons hx (.cons hy .nil)
        | exact .cons hx (.cons hp .nil)
        | exact .cons hy (.cons hp .nil)
  · cases m1 <;> cases m2 <;> cases m3 <;> cases m4 <;>
      simp only [Mask.val, total, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil, List.cons_append,
        List.foldr_cons, List.foldr_nil] <;> grind

/-- `l` pairs terms with values and coefficients: the sum of the products. -/
inductive Sums (S : Streams) (s : St F) (x y : F.E) : List (Term × Mask) → F.E → Prop
  | nil : Sums S s x y [] 0
  | cons {t : Term} {m : Mask} {l : List (Term × Mask)} {e r : F.E} :
      t.Is S s e → Sums S s x y l r → Sums S s x y ((t, m) :: l) (m.val x y * e + r)

theorem Sums.mono {s s' : St F} {c : Prop} {x y : F.E} {l : List (Term × Mask)} {r : F.E} (h : Ext S s s' c)
    (hl : Sums S s x y l r) : Sums S s' x y l r := by
  induction hl with
  | nil => exact .nil
  | cons h1 _ ih => exact .cons (h1.mono h) ih

/-- A term has one value. -/
theorem Term.Is.unique {s : St F} {t : Term} {a b : F.E} (ha : t.Is S s a) (hb : t.Is S s b) : a = b := by
  cases t with
  | bit v => exact Eq.trans ha (Eq.symm hb)
  | reg v => exact ha.2.symm.trans hb.2

theorem collect_sums {s : St F} {x y : F.E} {t : Term} {e : F.E} (m : Mask) (ht : t.Is S s e) :
    ∀ {l : List (Term × Mask)} {r : F.E}, Sums S s x y l r → Sums S s x y (collect t m l) (m.val x y * e + r)
  | [], _, .nil => .cons ht .nil
  | (t', m') :: l, _, .cons (e := e') (r := r') h1 h2 => by
    unfold collect
    split
    · next he =>
      subst he
      have hee : e' = e := h1.unique ht
      subst hee
      have := Sums.cons (m := m.add m') h1 h2
      rw [Mask.val_add] at this
      have hr : (m.val x y + m'.val x y) * e' + r' = m.val x y * e' + (m'.val x y * e' + r') := by grind
      rw [← hr]; exact this
    · have := Sums.cons (m := m') h1 (collect_sums m ht h2)
      have hr : m'.val x y * e' + (m.val x y * e + r') = m.val x y * e + (m'.val x y * e' + r') := by grind
      rw [← hr]; exact this

theorem combine_spec {x y : F.E} {rx ry rp : V} :
    ∀ {l : List (Term × Mask)} {r : F.E} {s : St F}, Inv S s → Holds S s rx x → Holds S s ry y → Holds S s rp (x * y) →
      Sums S s x y l r → Spec S s (combine rx ry rp l) True (fun o s' =>
        (∃ es, HoldsAll S s' o.2 es ∧ (if o.1 then 1 else 0) + total es = r) ∧ Same s s')
  | [], _, s, hs, _, _, _, .nil => by
    unfold combine
    exact Spec.pure hs _ ⟨⟨[], .nil, by simp only [total, List.foldr_nil, Bool.false_eq_true, ↓reduceIte]; grind⟩, rfl, rfl⟩
  | (.bit false, m) :: l, _, s, hs, hx, hy, hp, .cons (r := r') h1 h2 => by
    unfold combine
    have h1 : _ = (0 : F.E) := h1
    subst h1
    refine (combine_spec hs hx hy hp h2).conseq Iff.rfl ?_
    rintro o s' _ ⟨⟨es, he, ht⟩, hsame⟩
    exact ⟨⟨es, he, by rw [ht]; grind⟩, hsame⟩
  | (.bit true, m) :: l, _, s, hs, hx, hy, hp, .cons (r := r') h1 h2 => by
    unfold combine
    have h1 : _ = (1 : F.E) := h1
    subst h1
    refine Spec.bindT (combine_spec hs hx hy hp h2) ?_
    rintro ⟨c, vs⟩ s' hE ⟨⟨es, he, ht⟩, hsame⟩
    obtain ⟨ms, hm, hmv⟩ := mask_regs (hx.mono hE) (hy.mono hE) (hp.mono hE) m
    refine Spec.pure hE.inv _ ⟨⟨ms ++ es, hm.append he, ?_⟩, hsame⟩
    simp only at ht ⊢
    rw [total_append, ← ht, ← hmv]
    cases m.one <;> cases c <;> simp only [bne_self_eq_false, Bool.true_bne, Bool.false_bne, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte] <;> grind
  | (.reg v, m) :: l, _, s, hs, hx, hy, hp, .cons (e := e) (r := r') h1 h2 => by
    unfold combine
    obtain ⟨ms, hm, hmv⟩ := mask_regs hx hy hp m
    refine Spec.bindT (linSum_spec hs hm _) ?_
    rintro k s1 hE1 ⟨hk, hc1, he1⟩
    rw [hmv] at hk
    refine Spec.bindT (mul_spec hE1.inv hk (Holds.mono hE1 h1)) ?_
    rintro q s2 hE2 ⟨hq, hc2, he2⟩
    have hE := hE1.trans hE2
    refine Spec.bindT (combine_spec hE2.inv (hx.mono hE) (hy.mono hE) (hp.mono hE) (h2.mono hE)) ?_
    rintro ⟨c, vs⟩ s3 hE3 ⟨⟨es, he, ht⟩, hc3, he3⟩
    show Spec S s3 (pure (c, q :: vs)) True _
    refine Spec.pure hE3.inv _
      ⟨⟨_ :: es, .cons (hq.mono hE3) he, ?_⟩, by rw [hc3, hc2, hc1], by rw [he3, he2, he1]⟩
    show _ + (m.val _ _ * e + total es) = _
    rw [← ht]; grind

/-- What is known is so. -/
def Known.Ok (S : Streams) (s : St F) (x y : Nat → F.E) (known : Known) : Prop :=
  ∀ n b v, known.lookup (n, b) = some v → Holds S s v (mat x y n b)

theorem Known.Ok.mono {s s' : St F} {c : Prop} {x y : Nat → F.E} {known : Known} (h : Ext S s s' c)
    (hk : known.Ok S s x y) : known.Ok S s' x y := fun n b v hv => (hk n b v hv).mono h

theorem Known.ok_nil (s : St F) (x y : Nat → F.E) : Known.Ok S s x y [] := fun _ _ _ h => by simp at h

theorem quad_none {n : Nat} {b : Block} (h : b.all (·.isNone) = true) (i j : Bool) :
    (quad n b i j).all (·.isNone) = true := by
  rw [List.all_eq_true] at h ⊢
  intro e he
  unfold quad at he
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
  have : a ∈ b := by cases i <;> first | exact List.mem_of_mem_take ha | exact List.mem_of_mem_drop ha
  have := h a this
  cases a <;> simp_all [half]

theorem mat_none (x y : Nat → F.E) : ∀ (n : Nat) (b : Block), b.all (·.isNone) = true → mat x y n b = 0
  | 0, b, h => by
    unfold mat
    split
    · next hb => subst hb; simp at h
    · rfl
  | n + 1, b, h => by
    rw [mat_succ]
    simp only [mat_none x y n _ (quad_none h _ _)]
    grind

/-- **`form` holds the form.** The registers `rx k`, `ry k` and `rp k` holding `x_k`, `y_k` and `x_k y_k` for `k < n`, the result is
the form of the block at `(x, y)`; nothing is checked and no word read. -/
theorem form_spec {x y : Nat → F.E} {rx ry rp : Nat → V} :
    ∀ (n : Nat) (b : Block) (known : Known) (s : St F), Inv S s →
      (∀ k, k < n → Holds S s (rx k) (x k) ∧ Holds S s (ry k) (y k) ∧ Holds S s (rp k) (x k * y k)) →
      known.Ok S s x y →
      Spec S s (form rx ry rp n b known) True (fun o s' => (o.1.Is S s' (mat x y n b) ∧ o.2.Ok S s' x y) ∧ Same s s')
  | 0, b, known, s, hs, _, hk => by
    unfold form
    refine Spec.pure hs _ ⟨⟨?_, hk⟩, rfl, rfl⟩
    show mat x y 0 b = _
    unfold mat
    by_cases h : b = [some 0] <;> simp [h]
  | n + 1, b, known, s, hs, hr, hk => by
    unfold form
    split
    · next hb => exact Spec.pure hs _ ⟨⟨by show mat x y (n + 1) b = _; rw [mat_none x y _ b hb]; rfl, hk⟩, rfl, rfl⟩
    split
    · next v hv => exact Spec.pure hs _ ⟨⟨hk _ _ _ hv, hk⟩, rfl, rfl⟩
    have hr' : ∀ s', Ext S s s' True → ∀ k, k < n + 1 →
        Holds S s' (rx k) (x k) ∧ Holds S s' (ry k) (y k) ∧ Holds S s' (rp k) (x k * y k) :=
      fun s' hE k hk => ⟨(hr k hk).1.mono hE, (hr k hk).2.1.mono hE, (hr k hk).2.2.mono hE⟩
    have tr : ∀ {a b c : St F}, Ext S a b True → Ext S b c True → Ext S a c True :=
      fun h1 h2 => (h1.trans h2).congr (by simp)
    refine Spec.bindT (form_spec n _ known s hs (fun k h => hr k (by omega)) hk) ?_
    rintro ⟨t00, k0⟩ s0 h0 ⟨⟨i00, o0⟩, c0, e0⟩
    refine Spec.bindT (form_spec n _ k0 s0 h0.inv (fun k h => hr' _ h0 k (by omega)) o0) ?_
    rintro ⟨t01, k1⟩ s1 h1 ⟨⟨i01, o1⟩, c1, e1⟩
    have h1' := tr h0 h1
    refine Spec.bindT (form_spec n _ k1 s1 h1.inv (fun k h => hr' _ h1' k (by omega)) o1) ?_
    rintro ⟨t10, k2⟩ s2 h2 ⟨⟨i10, o2⟩, c2, e2⟩
    have h2' := tr h1' h2
    refine Spec.bindT (form_spec n _ k2 s2 h2.inv (fun k h => hr' _ h2' k (by omega)) o2) ?_
    rintro ⟨t11, k3⟩ s3 h3 ⟨⟨i11, o3⟩, c3, e3⟩
    have h3' := tr h2' h3
    obtain ⟨px, py, pp⟩ := hr' _ h3' n (Nat.lt_succ_self n)
    have hsum := collect_sums (.sel false false) (i00.mono (tr h1 (tr h2 h3))) <|
      collect_sums (.sel false true) (i01.mono (tr h2 h3)) <|
      collect_sums (.sel true false) (i10.mono h3) <|
      collect_sums (.sel true true) i11 (.nil (x := x n) (y := y n))
    refine Spec.bindT (combine_spec h3.inv px py pp hsum) ?_
    rintro ⟨c, vs⟩ s4 h4 ⟨⟨es, he, ht⟩, c4, e4⟩
    refine Spec.bindT (linSum_spec h4.inv he _) ?_
    rintro v s5 h5 ⟨hv, c5, e5⟩
    have hval : Holds S s5 v (mat x y (n + 1) b) := by
      have : mat x y (n + 1) b = (if c then 1 else 0) + total es := by
        simp only at ht
        rw [ht, mat_succ]
        simp only [Mask.val_sel]
        grind
      rw [this]; exact hv
    refine Spec.pure h5.inv _ ⟨⟨hval, ?_⟩, by rw [c5, c4, c3, c2, c1, c0], by rw [e5, e4, e3, e2, e1, e0]⟩
    intro m b' w hw
    rw [List.lookup_cons] at hw
    split at hw
    · next heq =>
      have heq := beq_iff_eq.mp heq
      cases heq; cases hw; exact hval
    · exact (o3.mono (tr h4 h5)) m b' w hw

/-! ## The form is the sum over the bits -/

/-- `eq` of a point and the low `n` bits of `i`. -/
def eqBits (x : Nat → F.E) : Nat → Nat → F.E
  | 0, _ => 1
  | n + 1, i => sel (x n) (i.testBit n) * eqBits x n i

theorem eqBits_succ (x : Nat → F.E) (n i : Nat) : eqBits x (n + 1) i = sel (x n) (i.testBit n) * eqBits x n i := rfl

/-- `Σ_d eq(x, d) eq(y, b(d))` over the rows `d, d + 1, ..` of a list, each with its column. -/
def rows (x y : Nat → F.E) (n : Nat) : Nat → Block → F.E
  | _, [] => 0
  | d, some s :: b => eqBits x n d * eqBits y n s + rows x y n (d + 1) b
  | d, none :: b => rows x y n (d + 1) b

theorem rows_append (x y : Nat → F.E) (n : Nat) :
    ∀ (a b : Block) (d : Nat), rows x y n d (a ++ b) = rows x y n d a + rows x y n (d + a.length) b
  | [], b, d => by show rows x y n d b = 0 + rows x y n (d + 0) b; rw [Nat.add_zero]; grind
  | e :: a, b, d => by
    have ih := rows_append x y n a b (d + 1)
    have hl : d + 1 + a.length = d + (e :: a).length := by simp only [List.length_cons]; omega
    rw [hl] at ih
    cases e with
    | none => exact ih
    | some s =>
      show eqBits x n d * eqBits y n s + rows x y n (d + 1) (a ++ b) = eqBits x n d * eqBits y n s + rows x y n (d + 1) a + _
      rw [ih]; grind

theorem eqBits_congr (x : Nat → F.E) : ∀ (n i j : Nat), (∀ k, k < n → i.testBit k = j.testBit k) → eqBits x n i = eqBits x n j
  | 0, _, _, _ => rfl
  | n + 1, i, j, h => by
    rw [eqBits_succ, eqBits_succ, h n (Nat.lt_succ_self n), eqBits_congr x n i j fun k hk => h k (Nat.lt_succ_of_lt hk)]

theorem eqBits_mod (x : Nat → F.E) (n i : Nat) : eqBits x n (i % 2 ^ n) = eqBits x n i :=
  eqBits_congr x n _ _ fun k hk => by rw [Nat.testBit_mod_two_pow]; simp [hk]

/-- The rows of half `i`, from the two quadrants of that half. -/
theorem rows_half (x y : Nat → F.E) (n : Nat) (i : Bool) :
    ∀ (b : Block) (d : Nat), d + b.length ≤ 2 ^ n →
      rows x y (n + 1) ((if i then 2 ^ n else 0) + d) b =
        sel (x n) i * (sel (y n) false * rows x y n d (b.map (half n false))
          + sel (y n) true * rows x y n d (b.map (half n true)))
  | [], d, _ => by
    show (0 : F.E) = sel (x n) i * (sel (y n) false * 0 + sel (y n) true * 0)
    grind
  | e :: b, d, h => by
    have hd : d < 2 ^ n := by simp only [List.length_cons] at h; omega
    have ih := rows_half x y n i b (d + 1) (by simp only [List.length_cons] at h; omega)
    rw [← Nat.add_assoc] at ih
    have hx : eqBits x (n + 1) ((if i then 2 ^ n else 0) + d) = sel (x n) i * eqBits x n d := by
      rw [eqBits_succ]
      have h1 : ((if i then 2 ^ n else 0) + d).testBit n = i := by
        cases i
        · simp [Nat.testBit_lt_two_pow hd]
        · simp [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hd]
      have h2 : eqBits x n ((if i then 2 ^ n else 0) + d) = eqBits x n d := by
        rw [← eqBits_mod x n ((if i then 2 ^ n else 0) + d)]
        congr 1
        cases i
        · simp [Nat.mod_eq_of_lt hd]
        · simp [Nat.mod_eq_of_lt hd]
      rw [h1, h2]
    cases e with
    | none => exact ih
    | some s =>
      have hy : eqBits y (n + 1) s = sel (y n) (s.testBit n) * eqBits y n (s % 2 ^ n) := by
        rw [eqBits_mod]; rfl
      cases hb : s.testBit n
      · have e0 : (some s :: b).map (half n false) = some (s % 2 ^ n) :: b.map (half n false) := by simp [half, hb]
        have e1 : (some s :: b).map (half n true) = none :: b.map (half n true) := by simp [half, hb]
        rw [e0, e1]
        show eqBits x (n + 1) _ * eqBits y (n + 1) s + rows x y (n + 1) _ b =
          sel (x n) i * (sel (y n) false * (eqBits x n d * eqBits y n (s % 2 ^ n) + rows x y n (d + 1) _)
            + sel (y n) true * rows x y n (d + 1) _)
        rw [ih, hx, hy, hb]; grind
      · have e0 : (some s :: b).map (half n false) = none :: b.map (half n false) := by simp [half, hb]
        have e1 : (some s :: b).map (half n true) = some (s % 2 ^ n) :: b.map (half n true) := by simp [half, hb]
        rw [e0, e1]
        show eqBits x (n + 1) _ * eqBits y (n + 1) s + rows x y (n + 1) _ b =
          sel (x n) i * (sel (y n) false * rows x y n (d + 1) _
            + sel (y n) true * (eqBits x n d * eqBits y n (s % 2 ^ n) + rows x y n (d + 1) _))
        rw [ih, hx, hy, hb]; grind

/-- **The form is the sum over the rows.** -/
theorem mat_eq_rows (x y : Nat → F.E) :
    ∀ (n : Nat) (b : Block), b.length = 2 ^ n → (∀ s, some s ∈ b → s < 2 ^ n) → mat x y n b = rows x y n 0 b
  | 0, b, hl, hs => by
    match b, hl with
    | [none], _ => show (if ([none] : Block) = [some 0] then (1 : F.E) else 0) = 0; simp
    | [some s], _ =>
      have : s = 0 := by have := hs s (List.mem_singleton.mpr rfl); omega
      subst this
      show (if ([some 0] : Block) = [some 0] then (1 : F.E) else 0) = 1 * 1 + 0
      rw [ite_eq_left rfl]; grind
  | n + 1, b, hl, hs => by
    have h2 : (2 : Nat) ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
    have hq : ∀ i j, (quad n b i j).length = 2 ^ n ∧ ∀ s, some s ∈ quad n b i j → s < 2 ^ n := by
      intro i j
      constructor
      · cases i <;> simp [quad, hl] <;> omega
      · intro s hm
        unfold quad at hm
        obtain ⟨a, _, ha⟩ := List.mem_map.mp hm
        cases a with
        | none => simp [half] at ha
        | some t =>
          simp only [half] at ha
          split at ha
          · cases ha; exact Nat.mod_lt _ (Nat.two_pow_pos n)
          · cases ha
    have key : ∀ i, rows x y (n + 1) ((if i then 2 ^ n else 0) + 0) (if i then b.drop (2 ^ n) else b.take (2 ^ n)) =
        sel (x n) i * (sel (y n) false * mat x y n (quad n b i false) + sel (y n) true * mat x y n (quad n b i true)) := by
      intro i
      rw [mat_eq_rows x y n _ (hq i false).1 (hq i false).2, mat_eq_rows x y n _ (hq i true).1 (hq i true).2]
      exact rows_half x y n i _ 0 (by cases i <;> simp [hl] <;> omega)
    have hsplit := rows_append x y (n + 1) (b.take (2 ^ n)) (b.drop (2 ^ n)) 0
    rw [List.take_append_drop] at hsplit
    have hlen : (b.take (2 ^ n)).length = 2 ^ n := by simp [hl]; omega
    have k0 := key false
    have k1 := key true
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at k0 k1
    rw [hlen, Nat.zero_add, k0, k1] at hsplit
    rw [hsplit, mat_succ]; grind

theorem srcBit_lt (op dst s : Nat) (hd : dst < 64) (h : srcBit op dst = some s) : s < 64 := by
  unfold srcBit at h
  simp only at h
  split at h <;> (repeat' split at h) <;>
    first
      | exact Dsig.Sheetpan.rsmSrc_lt h
      | (simp only [Option.some.injEq, reduceCtorEq] at h; done)
      | (simp only [Option.some.injEq] at h; omega)
      | (simp only [Option.some.injEq] at h
         simp only [Bool.and_eq_true, decide_eq_true_eq] at *
         omega)

/-- **The form of a shift**: `Σ_(dst < 64) eq(x, dst) eq(y, src(dst))`, no term where the shift supplies zero. -/
theorem mat_block (x y : Nat → F.E) (op : Nat) : mat x y 6 (block op) = rows x y 6 0 (block op) :=
  mat_eq_rows x y 6 _ (by simp [block]) fun s h => by
    obtain ⟨d, hd, he⟩ := List.mem_map.mp h
    exact srcBit_lt op d s (List.mem_range.mp hd) he

/-- **`shift` holds the form of the shift**, checks nothing and reads no word. -/
theorem shift_spec {S : Streams} {x y : Nat → F.E} {rx ry rp : Nat → V} (op : Nat) (known : Known) {s : St F} (hs : Inv S s)
    (hr : ∀ k, k < 6 → Holds S s (rx k) (x k) ∧ Holds S s (ry k) (y k) ∧ Holds S s (rp k) (x k * y k))
    (hk : known.Ok S s x y) :
    Spec S s (shift rx ry rp op known) True
      (fun o s' => (Holds S s' o.1 (rows x y 6 0 (block op)) ∧ o.2.Ok S s' x y) ∧ Same s s') := by
  unfold shift
  refine Spec.bindT (form_spec 6 (block op) known s hs hr hk) ?_
  rintro ⟨t, k⟩ s1 h1 ⟨⟨ht, ho⟩, hc, he⟩
  rw [mat_block] at ht
  cases t with
  | reg v => exact Spec.pure h1.inv (v, k) ⟨⟨ht, ho⟩, hc, he⟩
  | bit b =>
    refine Spec.bindT (const_spec h1.inv _) ?_
    rintro v s2 h2 ⟨hv, hc2, he2⟩
    refine Spec.pure h2.inv (v, k) ⟨⟨?_, ho.mono h2⟩, by rw [hc2, hc], by rw [he2, he]⟩
    have ht : rows x y 6 0 (block op) = if b then 1 else 0 := ht
    rw [ht]; exact hv

end PanZk.Zkvm.TransparentShift
