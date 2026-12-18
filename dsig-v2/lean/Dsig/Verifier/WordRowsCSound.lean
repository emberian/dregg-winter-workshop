import Dsig.Verifier.WordRowsC
import Dsig.Verifier.WordRowsBlocks
import Dsig.Verifier.WiringCSound

/-! # The compiled word-row kernels against their sums

`Dsig.Verifier.WordRowsC` is the scalar code `dsig-slab` links. Here its operations act on a
field `F` and a `List F` (`instModel`): the operations of `Dsig.Verifier.WiringCSound`'s model
(its `Env`: a point, the statement's words, a zero test that answers true only for zero), and
`strideSum` as the environment's `Env.ss`, any function that only appends to the scratch list
and, below `2 ^ 62` entries, leaves `WiringSums.strideSum` on top (`Env.ss_ok`). Two
environments supply it:

* `Env.plain e`: `ss` the compiled `WiringC.strideSum` at the wiring's model, whose facts are
  `strideSum_ext` and `WiringCSound.strideSum_eq`; this is the instance the Rust kernels compute
  (`wr_stride_sum` calls `sw_stride_sum` on the same arena);
* the receiver's focused point (`WordRowsCRun.focusEnv`): `ss` the `Focus` instance's
  `focusStrideSum`, which reads shifted coordinates of the run's point.

The weight theorems hold for every such environment. That the Rust operations compute these is
outside the proof, as for `WiringC` (`src/lean_arena.rs` states the contract).

The kernels equal the sums of `WordRowsSpec` and `WordRowsBlocks` for every input:

* `srcBit_val`: the code's shift reading is `Dsig.Sheetpan.srcBit` (`64` for none);
* `kernelAt_eq`: a shift's kernel is `WordRowsSpec.kernel` at `r_j`, `ρ_j`;
* `bitsOf_eq`: a constant's bits are `opBits 0`;
* `srcWAt_eq`: a shift's bit profile is `WordRowsBlocks.srcW`;
* `eqPrefix_eq`: the prefix sum is `UniformRowBlockSound.eqPrefixSum`.
-/

namespace Dsig.Verifier.WordRowsCSound

open Dsig.Verifier.WordRowsC hiding zero one bitsOf
open Dsig.Verifier.WordRowsSpec (kernel opBits srcW)
open Dsig.Verifier.WiringCSound (vec u_add u_sub u_ofNat u_shr vec_length)
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Compiler.UniformRowBlockSound (eqVec eqPrefixRun eqPrefixSum)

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

theorem loop_eq {α : Type} (n : UInt64) (f : α → UInt64 → α) (acc : α) :
    loop n f 0 acc = (List.range n.toNat).foldl (fun a k => f a (UInt64.ofNat k)) acc := by
  rw [loop_from]; simp [List.range_eq_range']

/-- A loop whose steps from `i` on leave the accumulator as it is returns it. -/
theorem loop_idle {α : Type} (n : UInt64) (f : α → UInt64 → α) (i : UInt64) (acc : α)
    (h : ∀ j : UInt64, i ≤ j → j < n → f acc j = acc) : loop n f i acc = acc := by
  induction i, acc using loop.induct n f with
  | case1 i acc hi ih =>
    have e1 := h i (UInt64.le_refl i) hi
    have hi' : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.1 hi
    have hn : n.toNat < 2 ^ 64 := n.toNat_lt
    have e : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    rw [loop, dite_eq_left_of_eq_true (eq_true hi), ih (fun j hj hjn => by
      rw [e1]; exact h j (UInt64.le_iff_toNat_le.2 (by have := UInt64.le_iff_toNat_le.1 hj; omega)) hjn), e1]
  | case2 i acc hi => rw [loop, dite_eq_right_of_eq_false (eq_false hi)]

/-- **`loopWhile` is the loop that skips the indices `p` refuses**, when `p` holds of every index
below one it holds of: past the first index `p` refuses there is none it accepts. -/
theorem loopWhile_eq {α : Type} (n : UInt64) (p : UInt64 → Bool) (f : α → UInt64 → α) (i : UInt64) (acc : α)
    (hp : ∀ j k : UInt64, j ≤ k → k < n → p k = true → p j = true) :
    loopWhile n p f i acc = loop n (fun a k => if p k then f a k else a) i acc := by
  induction i, acc using loopWhile.induct n p f with
  | case1 i acc hi hpi ih =>
    rw [loopWhile, dite_eq_left_of_eq_true (eq_true hi), ite_eq_left_iff.mpr (fun h => absurd hpi h), ih]
    conv => rhs; rw [loop]
    simp only [hi, ↓reduceDIte, hpi, ↓reduceIte]
  | case2 i acc hi hpi =>
    rw [loopWhile, dite_eq_left_of_eq_true (eq_true hi)]
    conv => rhs; rw [loop]
    simp only [hi, ↓reduceDIte, hpi, Bool.false_eq_true, ↓reduceIte]
    refine (loop_idle n _ (i + 1) acc fun j hj hjn => ?_).symm
    have hi' : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.1 hi
    have hn : n.toNat < 2 ^ 64 := n.toNat_lt
    have e : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    have hij : i ≤ j := UInt64.le_iff_toNat_le.2 (by have := UInt64.le_iff_toNat_le.1 hj; omega)
    have hpj : p j ≠ true := fun hpj => hpi (hp i j hij hjn hpj)
    simp only [hpj, Bool.false_eq_true, ↓reduceIte]
  | case3 i acc hi =>
    rw [loopWhile, dite_eq_right_of_eq_false (eq_false hi), loop, dite_eq_right_of_eq_false (eq_false hi)]

/-! ## The compiled strided sum only appends -/

variable {F : Type} [LawfulCommRing F]

section ext

variable {env : WiringCSound.Env F}

omit [LawfulCommRing F] in
/-- A loop whose steps append at most `m` entries each appends at most `(n - i) m`. -/
theorem wloop_ext {F : Type} (n : UInt64) (f : List F → UInt64 → List F) (m : Nat)
    (hf : ∀ t i, ∃ tl, f t i = t ++ tl ∧ tl.length ≤ m) (i : UInt64) (t : List F) :
    ∃ tl, WiringC.loop n f i t = t ++ tl ∧ tl.length ≤ (n.toNat - i.toNat) * m := by
  rw [WiringCSound.loop_from]
  suffices h : ∀ (l : List Nat) (t : List F),
      ∃ tl, l.foldl (fun a k => f a (UInt64.ofNat k)) t = t ++ tl ∧ tl.length ≤ l.length * m by
    obtain ⟨tl, e, hle⟩ := h _ t
    exact ⟨tl, e, by simpa using hle⟩
  intro l
  induction l with
  | nil => intro t; exact ⟨[], by simp, by simp⟩
  | cons k l ih =>
    intro t
    simp only [List.foldl_cons]
    obtain ⟨tl1, e1, l1⟩ := hf t (UInt64.ofNat k)
    obtain ⟨tl2, e2, l2⟩ := ih (f t (UInt64.ofNat k))
    refine ⟨tl1 ++ tl2, by rw [e2, e1]; simp, ?_⟩
    simp only [List.length_append, List.length_cons, Nat.succ_mul]; omega

omit [LawfulCommRing F] in
theorem ext_trans {α : Type} {t x y : List α} {m₁ m₂ : Nat} (h1 : ∃ tl, x = t ++ tl ∧ tl.length ≤ m₁)
    (h2 : ∃ tl, y = x ++ tl ∧ tl.length ≤ m₂) : ∃ tl, y = t ++ tl ∧ tl.length ≤ m₁ + m₂ := by
  obtain ⟨a, rfl, ha⟩ := h1; obtain ⟨b, rfl, hb⟩ := h2
  exact ⟨a ++ b, by simp, by simp; omega⟩

theorem wloop_push_ext (n : UInt64) (g : List F → UInt64 → WiringCSound.Model env) (t : List F) :
    ∃ tl, WiringC.loop n (fun b k => WiringC.Ops.push (H := WiringCSound.Model env) b (g b k)) 0 t = t ++ tl ∧
      tl.length ≤ n.toNat := by
  obtain ⟨tl, e, h⟩ := wloop_ext n _ 1 (fun t' k => ⟨[(g t' k : F)], rfl, by simp⟩) 0 t
  exact ⟨tl, e, by simpa using h⟩

theorem wpush_ext {t x : List F} {m : Nat} (h : ∃ tl, x = t ++ tl ∧ tl.length ≤ m) (v : WiringCSound.Model env) :
    ∃ tl, WiringC.Ops.push (H := WiringCSound.Model env) x v = t ++ tl ∧ tl.length ≤ m + 1 := by
  obtain ⟨a, rfl, ha⟩ := h; exact ⟨a ++ [v], by simp, by simp; omega⟩

theorem step_ext (t : List F) (row L s : UInt64) (bb cb full : Bool) (zk wk : WiringCSound.Model env) :
    ∃ tl, WiringC.step (H := WiringCSound.Model env) t row L s bb cb full zk wk = t ++ tl ∧
      tl.length ≤ 2 * L.toNat := by
  unfold WiringC.step
  obtain ⟨tl, e, h⟩ := ext_trans (wloop_push_ext L _ t) (wloop_push_ext L _ _)
  exact ⟨tl, e, by omega⟩

theorem run_ext (t : List F) (zb wb K L s base cnt : UInt64) (full : Bool) :
    ∃ tl, WiringC.run (H := WiringCSound.Model env) t zb wb K L s base cnt full = t ++ tl ∧
      tl.length ≤ 2 * L.toNat * (K.toNat + 1) := by
  unfold WiringC.run
  obtain ⟨tl, e, h⟩ := ext_trans (ext_trans (wloop_push_ext L _ t) (wloop_push_ext L _ _))
    (wloop_ext K _ _ (fun b j => step_ext b _ _ _ _ _ _ _ _) 0 _)
  refine ⟨tl, e, ?_⟩
  simp only [UInt64.toNat_zero, Nat.sub_zero] at h
  rw [Nat.mul_succ, Nat.mul_comm (2 * L.toNat)]
  omega

theorem affine_ext (t : List F) (zb K wb n base s count : UInt64) :
    ∃ tl, WiringC.affine (H := WiringCSound.Model env) t zb K wb n base s count = t ++ tl ∧
      tl.length ≤ 2 * (s + 2).toNat * (K.toNat + 1) + 1 := by
  unfold WiringC.affine
  exact wpush_ext (run_ext t _ _ _ _ _ _ _ _) _

/-- **The compiled strided sum only appends, fewer than `2 ^ 40` entries**, whatever the list
it is given: the automaton runs only for fewer than `64` instance bits and an odd stride part
below `2 ^ 32` (`2 (s + 2) (K + 1) + 2` entries), the term-by-term sum pushes one. -/
theorem strideSum_ext (t : List F) (zb K wb n base stride count : UInt64) :
    ∃ tl, WiringC.strideSum (H := WiringCSound.Model env) t zb K wb n base stride count = t ++ tl ∧
      tl.length ≤ 2 ^ 40 := by
  unfold WiringC.strideSum
  dsimp only
  generalize (if stride == 0 then (0 : UInt64) else WiringC.tzOf stride) = tz
  split
  · next hc =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hK : K.toNat < 64 := UInt64.lt_iff_toNat_lt.1 hc.1.1.1.1.1.1.1.1
    have hs := UInt64.lt_iff_toNat_lt.1 hc.1.2
    rw [show (WiringC.pow2 32 : UInt64).toNat = 2 ^ 32 from rfl] at hs
    obtain ⟨tl, e, h⟩ := wpush_ext (affine_ext t _ _ _ _ _ _ _) _
    refine ⟨tl, e, ?_⟩
    have h2 : (stride >>> tz + 2).toNat = (stride >>> tz).toNat + 2 := by
      rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
    rw [h2] at h
    have hm : 2 * ((stride >>> tz).toNat + 2) * (K.toNat + 1) ≤ 2 * (2 ^ 32 + 1) * 64 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    omega
  · exact ⟨_, rfl, by simp⟩

/-- The wiring model's `top` of a list below `2 ^ 64` entries is its last entry. -/
theorem wtop_last (l : List F) (h : l.length < 2 ^ 64) :
    (WiringC.top (H := WiringCSound.Model env) l : F) = l.getD (l.length - 1) zero := by
  show l.getD (UInt64.ofNat l.length - 1).toNat zero = _
  by_cases h0 : l.length = 0
  · simp [h0]
  · rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by
      rw [UInt64.toNat_ofNat_of_lt' h]; simp; omega)), UInt64.toNat_ofNat_of_lt' h]
    simp

end ext

/-! ## The model -/

/-- The model's environment: the wiring model's (`x` the point, `w` the words, the zero test)
and the strided sum `ss`, with what the weight proofs use of it (`ss_ok`): it only appends to the
scratch list, at most `2 ^ 40` entries, and on a list below `2 ^ 62` entries, for at most 64
position coordinates, the last entry it leaves is `WiringSums.strideSum` of the coordinates
`zb .. zb + K` and `wb .. wb + n`. `Env.plain` discharges `ss_ok` for the compiled
`WiringC.strideSum`; `WordRowsCRun.focusEnv` for the receiver's focused point. -/
structure Env (F : Type) [LawfulCommRing F] extends WiringCSound.Env F where
  ss : List F → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → List F
  ss_ok : ∀ t zb K wb n base stride count, ∃ tl, ss t zb K wb n base stride count = t ++ tl ∧
    tl.length ≤ 2 ^ 40 ∧ (t.length < 2 ^ 62 → n.toNat ≤ 64 →
      (t ++ tl).getD ((t ++ tl).length - 1) zero =
        WiringSums.strideSum (vec x zb K) (vec x wb n) base.toNat stride.toNat count.toNat)

/-- **The environment of the compiled strided sum**: `ss` is `WiringC.strideSum` at the wiring's
model at `e` (`strideSum_ext`, `WiringCSound.strideSum_eq`). -/
noncomputable def Env.plain (e : WiringCSound.Env F) : Env F where
  toEnv := e
  ss := WiringC.strideSum (H := WiringCSound.Model e)
  ss_ok t zb K wb n base stride count := by
    obtain ⟨tl, e1, l1⟩ := strideSum_ext (env := e) t zb K wb n base stride count
    refine ⟨tl, e1, l1, fun ht hn => ?_⟩
    obtain ⟨tail, et, lt, vt⟩ := WiringCSound.strideSum_eq (env := e) (t := t) zb K wb n base stride count ht hn
    rw [e1] at et
    have etl : tl = tail := List.append_cancel_left et
    subst etl
    rw [← wtop_last (env := e) _ (by simp only [List.length_append]; omega)]
    exact vt

/-- Field elements of the model: `F`, with the operations of `env`. -/
abbrev Model (_ : Env F) : Type := F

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
  strideSum := env.ss

section model

variable {env : Env F}

@[simp] theorem add_def (a b : Model env) : (Ops.add a b : Model env) = (add (a : F) b : F) := rfl
@[simp] theorem mul_def (a b : Model env) : (Ops.mul a b : Model env) = (mul (a : F) b : F) := rfl
@[simp] theorem zero_def : (WordRowsC.zero : Model env) = (zero : F) := rfl
@[simp] theorem one_def : (WordRowsC.one : Model env) = (one : F) := rfl
@[simp] theorem coord_def (i : UInt64) : (Ops.coord i : Model env) = env.x.getD i.toNat (zero : F) := rfl
@[simp] theorem eq_def (b n i : UInt64) :
    (Ops.eq b n i : Model env) = (eqVec (vec env.x b n) i.toNat : F) := rfl
@[simp] theorem push_def (t : List F) (h : Model env) : Ops.push t h = t ++ [(h : F)] := rfl
@[simp] theorem get_def (t : List F) (i : UInt64) :
    (Ops.get t i : Model env) = t.getD i.toNat (zero : F) := rfl
@[simp] theorem len_def (t : List F) : Ops.len (H := Model env) t = UInt64.ofNat t.length := rfl
@[simp] theorem addEqMul_def (a h : Model env) (b n i : UInt64) :
    (Ops.addEqMul a h b n i : Model env) =
      (add (a : F) (mul (h : F) (eqVec (vec env.x b n) i.toNat)) : F) := rfl
@[simp] theorem word_def (i : UInt64) : Ops.word (Model env) i = env.w i := rfl

/-- A product the code skips for a zero first factor is the product. -/
@[simp] theorem mulz_def (a b : Model env) : (mulz a b : Model env) = (mul (a : F) b : F) := by
  unfold mulz
  split
  · next h => rw [env.isZ_ok _ h]; exact (LawfulCommRing.zero_mul _).symm
  · rfl

theorem sum_eq (n : UInt64) (f : UInt64 → Model env) :
    (sum n f : Model env) = sumTo (fun k => (f (UInt64.ofNat k) : F)) n.toNat := by
  unfold sum
  rw [loop_eq]
  suffices h : ∀ m, (List.range m).foldl (fun a k => (Ops.add a (f (UInt64.ofNat k)) : Model env))
      (WordRowsC.zero : Model env) = sumTo (fun k => (f (UInt64.ofNat k) : F)) m from h _
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [ih]
    rfl

theorem sumIf_eq (n : UInt64) (p : UInt64 → Bool) (f : UInt64 → Model env) :
    (sumIf n p f : Model env) =
      sumTo (fun k => if p (UInt64.ofNat k) then (f (UInt64.ofNat k) : F) else (zero : F)) n.toNat := by
  unfold sumIf
  rw [loop_eq]
  suffices h : ∀ m, (List.range m).foldl (fun a k => if p (UInt64.ofNat k) then
      (Ops.add a (f (UInt64.ofNat k)) : Model env) else a) (WordRowsC.zero : Model env) =
      sumTo (fun k => if p (UInt64.ofNat k) then (f (UInt64.ofNat k) : F) else (zero : F)) m from h _
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [ih]
    show _ = add _ (if p (UInt64.ofNat m) = true then (f (UInt64.ofNat m) : F) else (zero : F))
    cases p (UInt64.ofNat m)
    · exact (add_zero _).symm
    · rfl

/-- The fused sum `sumEq` is `Σ_k g k · eq(bV .. bV + kV, k)`. -/
theorem sumEq_eq (n bV kV : UInt64) (g : UInt64 → Model env) :
    (sumEq n bV kV g : Model env) =
      sumTo (fun k => mul (g (UInt64.ofNat k) : F) (eqVec (vec env.x bV kV) (UInt64.ofNat k).toNat))
        n.toNat := by
  unfold sumEq
  rw [loop_eq]
  suffices h : ∀ m, (List.range m).foldl (fun a k => (Ops.addEqMul a (g (UInt64.ofNat k)) bV kV
      (UInt64.ofNat k) : Model env)) (WordRowsC.zero : Model env) =
      sumTo (fun k => mul (g (UInt64.ofNat k) : F) (eqVec (vec env.x bV kV) (UInt64.ofNat k).toNat)) m
    from h _
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [ih]
    rfl

end model

/-! ## Shifts and bits -/

theorem pow2_toNat (l : UInt64) (hl : l.toNat < 64) : (pow2 l).toNat = 2 ^ l.toNat :=
  WiringCSound.pow2_toNat l hl

theorem bit_same (x u : UInt64) : WordRowsC.bit x u = WiringC.bit x u := rfl

theorem bit_eq (x : UInt64) (k : Nat) (hk : k < 64) : bit x (UInt64.ofNat k) = x.toNat.testBit k := by
  rw [bit_same]; exact WiringCSound.bit_eq x k hk

theorem bit_toNat (x u : UInt64) (hu : u.toNat < 64) : bit x u = x.toNat.testBit u.toNat := by
  have := bit_eq x u.toNat hu
  rwa [UInt64.ofNat_toNat] at this

theorem beq_toNat (a b : UInt64) : (a == b) = (a.toNat == b.toNat) := by
  rw [Bool.eq_iff_iff]; simp [UInt64.toNat_inj]

theorem min_toNat (a b : UInt64) : (min a b).toNat = min a.toNat b.toNat := by
  rw [UInt64.min_def]
  by_cases h : a ≤ b
  · simp only [h, ite_true, Nat.min_eq_left (UInt64.le_iff_toNat_le.1 h)]
  · have h' := mt UInt64.le_iff_toNat_le.2 h
    simp only [h, ite_false, Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_le h'))]

theorem rsm_sub_toNat (dst op : UInt64) (hd : dst.toNat < 64) :
    (dst + 64 - op / 1048576 % 64).toNat = dst.toNat + 64 - op.toNat / 1048576 % 64 := by
  have hx : (op / 1048576 % 64).toNat = op.toNat / 1048576 % 64 := by
    rw [UInt64.toNat_mod, UInt64.toNat_div]; rfl
  have h64 : op.toNat / 1048576 % 64 < 64 := Nat.mod_lt _ (by decide)
  have hadd : (dst + 64).toNat = dst.toNat + 64 := by
    rw [UInt64.toNat_add]; simp; omega
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hx, hadd]; omega), hadd, hx]

/-- The compiled `rsmSrc` reads as the spec's, for a destination bit below 64. -/
theorem rsmSrc_val (op dst p : UInt64) (hd : dst.toNat < 64) :
    (rsmSrc op dst p).toNat = (Dsig.Sheetpan.rsmSrc op.toNat dst.toNat p.toNat).getD 64 := by
  have hl : (op / 67108864 % 64).toNat = op.toNat / 67108864 % 64 := by
    rw [UInt64.toNat_mod, UInt64.toNat_div]; rfl
  have hc : ((dst + 64 - op / 1048576 % 64) % p ≤ op / 67108864 % 64) ↔
      ((dst.toNat + 64 - op.toNat / 1048576 % 64) % p.toNat ≤ op.toNat / 67108864 % 64) := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_mod, rsm_sub_toNat dst op hd, hl]
  unfold rsmSrc Dsig.Sheetpan.rsmSrc
  by_cases h : (dst.toNat + 64 - op.toNat / 1048576 % 64) % p.toNat ≤ op.toNat / 67108864 % 64
  · rw [if_pos (hc.2 h), if_pos h, Option.getD_some]
    have ha : (op / 16384 % 64).toNat = op.toNat / 16384 % 64 := by
      rw [UInt64.toNat_mod, UInt64.toNat_div]; rfl
    have hr : (op / 256 % 64).toNat = op.toNat / 256 % 64 := by
      rw [UInt64.toNat_mod, UInt64.toNat_div]; rfl
    have hm : (min (dst + op / 16384 % 64) 63).toNat = min (dst.toNat + op.toNat / 16384 % 64) 63 := by
      have : (dst + op / 16384 % 64).toNat = dst.toNat + op.toNat / 16384 % 64 := by
        rw [UInt64.toNat_add, ha]; have := Nat.mod_lt (op.toNat / 16384) (show 0 < 64 by decide); omega
      rw [min_toNat, this]; rfl
    rw [UInt64.toNat_mod, UInt64.toNat_add, hm, hr]
    simp
  · rw [if_neg (fun h' => h (hc.1 h')), if_neg h]; rfl

/-- The block length of an `Rsm` tag `128 + k`, `k ≤ 6`, is `2 ^ k`. -/
theorem shl_period (op : UInt64) (T : Nat) (hr : 128 ≤ T ∧ T ≤ 134) (ht : (op % 256).toNat = T) :
    ((1 : UInt64) <<< (op % 256 - 128)).toNat = 2 ^ (T - 128) := by
  have hk : (op % 256 - 128).toNat = T - 128 := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, ht]; simp; omega), ht]; simp
  rw [UInt64.toNat_shiftLeft, hk, Nat.mod_eq_of_lt (show T - 128 < 64 by omega)]
  have h6 : 2 ^ (T - 128) ≤ 64 := by
    calc 2 ^ (T - 128) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 64 := by decide
  simp [Nat.shiftLeft_eq]
  omega

/-- **The code's shift reading is `Dsig.Sheetpan.srcBit`**, with `64` for no source. -/
theorem srcBit_val (op dst : UInt64) (hd : dst.toNat < 64) :
    (srcBit op dst).toNat = (Dsig.Sheetpan.srcBit op.toNat dst.toNat).getD 64 := by
  unfold srcBit Dsig.Sheetpan.srcBit
  have ht : (op % 256).toNat = op.toNat % 256 := UInt64.toNat_mod _ _
  have hh : (op / 65536).toNat = op.toNat / 65536 := UInt64.toNat_div _ _
  generalize hsU : op / 256 % 256 = s
  have hs : s.toNat = op.toNat / 256 % 256 := by rw [← hsU, UInt64.toNat_mod, UInt64.toNat_div]; rfl
  have hs256 : s.toNat < 256 := by rw [hs]; exact Nat.mod_lt _ (by decide)
  rw [← hs]
  have hbit : ∀ (x : UInt64) (u : UInt64), u.toNat < 64 → bit x u = x.toNat.testBit u.toNat :=
    fun x u hu => bit_toNat x u hu
  simp only [beq_toNat, ht, hh, hbit _ _ (by decide : (1 : UInt64).toNat < 64),
    hbit _ _ (by decide : (2 : UInt64).toNat < 64), hbit _ _ (by decide : (0 : UInt64).toNat < 64),
    UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, ge_iff_le, UInt64.toNat_zero, UInt64.reduceToNat]
  generalize hT : op.toNat % 256 = T
  generalize op.toNat / 65536 = Hh
  by_cases hgen : 9 ≤ T ∧ (T < 128 ∨ 134 < T)
  · have hne : ∀ k, k < 9 → (T == k) = false := fun k hk => by simp; omega
    simp only [hne 0 (by decide), hne 1 (by decide), hne 2 (by decide), hne 3 (by decide),
      hne 4 (by decide), hne 5 (by decide), hne 6 (by decide), hne 7 (by decide), hne 8 (by decide),
      Bool.false_eq_true, ite_false]
    (repeat' split) <;> (try simp_all) <;> omega
  by_cases hr : 128 ≤ T ∧ T ≤ 134
  · obtain ⟨u, rfl⟩ : ∃ u, T = u + 9 := ⟨T - 9, by omega⟩
    have hT' : (op % 256).toNat = u + 9 := ht.trans hT
    have hne : ∀ k, k < 9 → (u + 9 == k) = false := fun k hk => by simp; omega
    simp only [hne 0 (by decide), hne 1 (by decide), hne 2 (by decide), hne 3 (by decide),
      hne 4 (by decide), hne 5 (by decide), hne 6 (by decide), hne 7 (by decide), hne 8 (by decide),
      Bool.false_eq_true, ite_false]
    try dsimp only
    by_cases hop : op.toNat < 4294967296
    · simp only [decide_eq_true hr.1, decide_eq_true hr.2, decide_eq_true hop, Bool.and_self,
        ite_true, hr.1, hr.2, hop, and_self]
      simp only [decide_true, ite_true]
      rw [rsmSrc_val op dst _ hd, shl_period op (u + 9) hr hT']
    · simp only [decide_eq_false hop, Bool.and_false, Bool.false_eq_true, ite_false, hop, and_false,
        Option.getD_none, decide_false]
      rfl
  have e : T = 0 ∨ T = 1 ∨ T = 2 ∨ T = 3 ∨ T = 4 ∨ T = 5 ∨ T = 6 ∨ T = 7 ∨ T = 8 := by omega
  rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try simp only [Nat.reduceBEq, ite_true, ite_false, Bool.false_eq_true]
  all_goals (repeat' split) <;>
    (try simp_all [UInt64.toNat_add, UInt64.toNat_sub, UInt64.toNat_mul, UInt64.toNat_div,
      UInt64.toNat_mod, min_toNat, Decidable.imp_iff_not_or]) <;> omega

section kernels

variable {env : Env F}

theorem srcBit_zero (dst : Nat) : Dsig.Sheetpan.srcBit 0 dst = some dst := by
  simp [Dsig.Sheetpan.srcBit]

theorem ofNat_lt64 (k : Nat) (hk : k ≤ 64) : (UInt64.ofNat k).toNat = k := u_ofNat (by omega)

/-- **A shift's kernel is `WordRowsSpec.kernel`** at `r_j` (coordinates `0 .. 6`) and `ρ_j`
(`hb .. hb + 6`). -/
theorem kernelAt_eq (op hb : UInt64) :
    (kernelAt (H := Model env) op hb : F) = kernel op.toNat (vec env.x 0 6) (vec env.x hb 6) := by
  unfold kernelAt kernel
  rw [sumIf_eq, show (64 : UInt64).toNat = 64 from rfl]
  apply sumTo_congr
  intro k hk
  have hk' := ofNat_lt64 k (by omega)
  have hv := srcBit_val op (UInt64.ofNat k) (by rw [hk']; exact hk)
  rw [hk'] at hv
  cases hs : Dsig.Sheetpan.srcBit op.toNat k with
  | none =>
    rw [hs] at hv
    have : ¬ srcBit op (UInt64.ofNat k) < 64 := by
      rw [UInt64.lt_iff_toNat_lt, hv]; decide
    simp only [this, decide_false, Bool.false_eq_true, ite_false]
  | some v =>
    rw [hs, Option.getD_some] at hv
    have hv64 := WordRowsSpec.srcBit_lt hk hs
    have : srcBit op (UInt64.ofNat k) < 64 := by
      rw [UInt64.lt_iff_toNat_lt, hv]; exact hv64
    simp only [this, decide_true, ite_true, mul_def, eq_def, hk', hv]

/-- **A constant's bits are `opBits 0`.** -/
theorem bitsOf_eq (v : UInt64) :
    (WordRowsC.bitsOf (H := Model env) v : F) = opBits 0 v.toNat (vec env.x 0 6) := by
  unfold WordRowsC.bitsOf opBits
  rw [sumIf_eq, show (64 : UInt64).toNat = 64 from rfl]
  apply sumTo_congr
  intro k hk
  rw [bit_eq v k hk, srcBit_zero]
  simp only [eq_def, ofNat_lt64 k (by omega)]

/-- **A shift's bit profile is `WordRowsBlocks.srcW`.** -/
theorem srcWAt_eq (op src : UInt64) (hs : src.toNat < 64) :
    (srcWAt (H := Model env) op src : F) = srcW op.toNat src.toNat (vec env.x 0 6) := by
  unfold srcWAt srcW
  rw [sumIf_eq, show (64 : UInt64).toNat = 64 from rfl]
  apply sumTo_congr
  intro k hk
  have hk' := ofNat_lt64 k (by omega)
  have hv := srcBit_val op (UInt64.ofNat k) (by rw [hk']; exact hk)
  rw [hk'] at hv
  have hiff : (srcBit op (UInt64.ofNat k) == src) = true ↔
      Dsig.Sheetpan.srcBit op.toNat k = some src.toNat := by
    rw [beq_iff_eq, ← UInt64.toNat_inj, hv]
    cases Dsig.Sheetpan.srcBit op.toNat k with
    | none => simp only [Option.getD_none, reduceCtorEq, iff_false]; omega
    | some w => simp
  by_cases h : Dsig.Sheetpan.srcBit op.toNat k = some src.toNat
  · rw [ite_eq_left (hiff.2 h), ite_eq_left h]; simp only [eq_def, hk']
  · rw [ite_eq_right (fun e => h (hiff.1 e)), ite_eq_right h]

/-- `eqPrefixRun` of a list with one more coordinate on top. -/
theorem eqPrefixRun_append (z : F) : ∀ (l : List F) (c : Nat),
    eqPrefixRun (l ++ [z]) c =
      (mul (if c.testBit l.length then z else add one z) (eqPrefixRun l c).1,
        add (if c.testBit l.length then add one z else zero)
          (mul (if c.testBit l.length then z else add one z) (eqPrefixRun l c).2))
  | [], c => by
    simp only [List.nil_append, List.length_nil, Nat.testBit_zero]
    show (if c % 2 = 1 then (mul one z, add zero (mul one (add one z))) else (mul one (add one z), zero)) = _
    by_cases h : c % 2 = 1
    · simp only [h, ite_true]
      show (mul one z, add zero (mul one (add one z))) = (mul z one, add (add one z) (mul z zero))
      rw [one_mul, mul_one, zero_add, one_mul, mul_zero, add_zero]
    · simp only [h, ite_false]
      show (mul one (add one z), (zero : F)) = (mul (add one z) one, add zero (mul (add one z) zero))
      rw [one_mul, mul_one, mul_zero, add_zero]
  | y :: l, c => by
    have ih := eqPrefixRun_append z l (c / 2)
    have hb : (c / 2).testBit l.length = c.testBit (l.length + 1) := by
      rw [Nat.testBit_div_two]
    simp only [List.cons_append, List.length_cons]
    show (let p := eqPrefixRun (l ++ [z]) (c / 2)
      if c % 2 = 1 then (mul p.1 y, add p.2 (mul p.1 (add one y))) else (mul p.1 (add one y), p.2)) = _
    rw [ih, hb]
    show _ = (mul _ (let p := eqPrefixRun l (c / 2)
      if c % 2 = 1 then (mul p.1 y, add p.2 (mul p.1 (add one y))) else (mul p.1 (add one y), p.2)).1,
      add _ (mul _ (let p := eqPrefixRun l (c / 2)
      if c % 2 = 1 then (mul p.1 y, add p.2 (mul p.1 (add one y))) else (mul p.1 (add one y), p.2)).2))
    by_cases h : c % 2 = 1
    · simp only [h, ite_true]
      refine Prod.ext ?_ ?_
      · dsimp only; rw [mul_assoc]
      · dsimp only; field_alg
    · simp only [h, ite_false]
      refine Prod.ext ?_ ?_
      · dsimp only; rw [mul_assoc]
      · rfl

theorem vec_succ (x : List F) (b : UInt64) (n : Nat) (hn : n < 64) :
    vec x b (UInt64.ofNat (n + 1)) = vec x b (UInt64.ofNat n) ++ [x.getD (b + UInt64.ofNat n).toNat zero] := by
  unfold vec
  rw [ofNat_lt64 (n + 1) (by omega), ofNat_lt64 n (by omega), List.range_succ, List.map_append]
  rfl

theorem prefRun_eq (zb count : UInt64) : ∀ (n : Nat), n ≤ 64 → ∀ (pre acc : Model env),
    (prefRun (H := Model env) zb count (UInt64.ofNat n) pre acc : F) =
      add (acc : F) (mul (pre : F) (eqPrefixRun (vec env.x zb (UInt64.ofNat n)) count.toNat).2)
  | 0, _, pre, acc => by
    rw [prefRun, dite_eq_right (by decide)]
    show acc = add acc (mul pre zero)
    rw [mul_zero, add_zero]
  | n + 1, hn, pre, acc => by
    have hpos : (0 : UInt64) < UInt64.ofNat (n + 1) := by
      rw [UInt64.lt_iff_toNat_lt, ofNat_lt64 _ (by omega)]; simp
    have hsub : UInt64.ofNat (n + 1) - 1 = UInt64.ofNat n := by
      apply UInt64.toNat_inj.1
      rw [u_sub (by rw [ofNat_lt64 _ (by omega)]; simp), ofNat_lt64 _ (by omega), ofNat_lt64 _ (by omega)]
      simp
    rw [prefRun, dite_eq_left hpos]
    simp only [hsub]
    rw [vec_succ _ _ _ (by omega), eqPrefixRun_append, (vec_length env.x zb (UInt64.ofNat n)),
      ofNat_lt64 n (by omega), bit_eq count n (by omega)]
    generalize hz : env.x.getD (zb + UInt64.ofNat n).toNat zero = z
    have hc : (Ops.coord (zb + UInt64.ofNat n) : Model env) = z := by rw [coord_def, hz]
    by_cases hb : count.toNat.testBit n
    · simp only [hb, ite_true]
      rw [prefRun_eq zb count n (by omega)]
      simp only [mul_def, add_def, one_def, hc]
      field_alg
    · simp only [hb, ite_false, Bool.false_eq_true]
      rw [prefRun_eq zb count n (by omega)]
      simp only [mul_def, add_def, one_def, hc]
      field_alg

/-- **The prefix sum over instances is `eqPrefixSum`** of the `iv` coordinates from `zb`. -/
theorem eqPrefix_eq (zb iv count : UInt64) (hiv : iv.toNat < 64) :
    (eqPrefix (H := Model env) zb iv count : F) = eqPrefixSum (vec env.x zb iv) count.toNat := by
  unfold eqPrefix eqPrefixSum
  rw [vec_length]
  by_cases h0 : count = 0
  · subst h0; rfl
  have h0' : count.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.1 e)
  rw [ite_eq_right (by simpa using h0), ite_eq_right h0']
  by_cases hf : count.toNat = 2 ^ iv.toNat
  · have : count = pow2 iv := UInt64.toNat_inj.1 (by rw [pow2_toNat iv hiv]; exact hf)
    rw [ite_eq_left (by simp [this]), ite_eq_left hf]; rfl
  · have : ¬ count = pow2 iv := fun e => hf (by rw [e, pow2_toNat iv hiv])
    rw [ite_eq_right (by simpa using this), ite_eq_right hf]
    have := prefRun_eq (env := env) zb count iv.toNat (by omega) (WordRowsC.one) (WordRowsC.zero)
    rw [UInt64.ofNat_toNat] at this
    rw [this]
    show add zero (mul one _) = _
    rw [zero_add, one_mul]

end kernels

end Dsig.Verifier.WordRowsCSound
