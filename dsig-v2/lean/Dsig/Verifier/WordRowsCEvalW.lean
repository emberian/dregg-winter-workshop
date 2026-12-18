import Dsig.Verifier.WordRowsCEval

/-! # The compiled step weight is the specification's

`Dsig.Verifier.WordRowsC.weightAt` at the model instance (`WordRowsCSound.instModel`), over the
words `w` of a statement: what it pushes is `WordRowsSpec.WordSys.weight` of the word system
`decode w`, and so the multilinear extension of that system's entry matrix.

* `weightAt_eq`: at the point `r_j ++ r_i ++ ρ_j ++ ρ_w ++ sides` (`PointW`), `weightAt` pushes
  `(decode w).weight sides (r_j ++ r_i) (ρ_j ++ ρ_w)`, for every number of word coordinates
  `wv ≤ 64`.
* `weightAt_mle`: at the word variables the export `wr_weight` uses (`wordVarsOf`, which is
  `WordSys.wordVars`), that value is `mle (fun x => mle (fun y => matrix (decode w).entries sides
  y x) r) ρ`, in characteristic two.

The route: `kernels` pushes every listed shift's kernel (`kernels_eq`); `rowFold_eq` reads a row
of a table as `WordRowsBlocks.rowSum`; `flatWeight` is `flatAt`; `refCoeff` is one pass over its
code's entries (`groupFold_eq`), which is `Block.refCoeff` (`blockAt_refCoeff`,
`WordRowsCEval.templ_rows_sum`); `blockWeight` is `Block.weightAt` (its instances through the
environment's `Env.ss_ok`); `walkAll_eq` and
`WordSys.weight_eq_items` assemble them over `WordSys.placed`.

Scratch lengths: each theorem says its function extends the scratch list it is given, and that
the pushed value is the specification's when the list it leaves has fewer than `2 ^ 58` entries
(`blockRefs` stops its strided sums there). `weightAt_grow` bounds what it leaves: fewer than
`max len 2 ^ 58 + 2 ^ 42` entries for every word system `wordsOk` admits.
`WordRowsC.receive` refuses a run whose scratch list reaches `2 ^ 58` entries after the step
weight, so its soundness needs no hypothesis on lengths; for the export `wr_weight` the Rust
arena's scratch is a `Vec<u64>`, which cannot hold `2 ^ 58` entries. -/

namespace Dsig.Verifier.WordRowsCEvalW

open Dsig.Verifier.WordRowsC hiding zero one
open Dsig.Verifier.WordRowsSpec
open Dsig.Verifier.WiringCSound (vec u_add u_sub u_ofNat u_shr vec_length)
open Dsig.Verifier.WordRowsCSound
open Dsig.Verifier.WordRowsCWords
open Dsig.Verifier.WordRowsCEval
open Dsig.Verifier.WiringSpec (ceilLog2 le_pow_ceilLog2 sumList)
open Dsig.Compiler.UniformRowBlockSound (eqVec)
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Verifier.WiringCWords (ite_eq_left_of ite_eq_right_of_not)

set_option autoImplicit false

variable {F : Type} [LawfulCommRing F] {env : Env F}

/-! ## Loops that push -/

omit [LawfulCommRing F] in
theorem ext_append {α : Type} {t x : List α} (tl : List α) (h : ∃ a, x = t ++ a) : ∃ a, x ++ tl = t ++ a := by
  obtain ⟨a, rfl⟩ := h; exact ⟨a ++ tl, by simp⟩

/-- A loop that pushes `g i` at step `i` appends `g 0, …, g (n - 1)`. -/
theorem loopPush_eq (n : UInt64) (g : UInt64 → Model env) (t : List F) :
    loop n (fun (t' : List F) i => Ops.push t' (g i)) 0 t =
      t ++ (List.range n.toNat).map fun k => (g (UInt64.ofNat k) : F) := by
  rw [loop_eq]
  generalize n.toNat = m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, List.map_append, List.map_cons, List.map_nil, push_def,
      List.append_assoc]

/-! ## Reading the words -/

section words

variable (hw : WordsOk env.w)
include hw

/-- The kernels of the listed shifts sit at `kb ..` of the scratch list. -/
def KernAt (t : List F) (kb : Nat) (rJ ρJ : List F) : Prop :=
  kb + wd env.w 1 ≤ t.length ∧
    ∀ o < wd env.w 1, t.getD (kb + o) zero = kernel (wd env.w (wd env.w 4 + o)) rJ ρJ

omit hw in
theorem KernAt.append {t : List F} {kb : Nat} {rJ ρJ : List F} (h : KernAt (env := env) t kb rJ ρJ)
    (tl : List F) : KernAt (env := env) (t ++ tl) kb rJ ρJ := by
  refine ⟨by simp; have := h.1; omega, fun o ho => ?_⟩
  rw [WiringCSound.getD_append_left _ _ _ (by have := h.1; omega), h.2 o ho]

/-- **`kernels` pushes every listed shift's kernel** at `r_j` (coordinates `0 .. 6`) and `ρ_j`
(`hb .. hb + 6`). -/
theorem kernels_eq (t : List F) (hb : UInt64) (rJ ρJ : List F) (hJ : vec env.x 0 6 = rJ)
    (hρ : vec env.x hb 6 = ρJ) :
    ∃ K : List F, kernels (H := Model env) t hb = t ++ K ∧ K.length = wd env.w 1 ∧
      KernAt (env := env) (t ++ K) t.length rJ ρJ := by
  unfold kernels
  rw [loopPush_eq]
  refine ⟨_, rfl, by simp [rd_toNat 1 1 rfl], ?_⟩
  refine ⟨by simp [rd_toNat 1 1 rfl], fun o ho => ?_⟩
  have h1 := rd_toNat (env := env) 1 1 rfl
  rw [WiringCSound.getD_append_right]
  rw [WiringCSound.getD_range_map _ _ _ (by rw [h1]; exact ho)]
  have h4 := rd_toNat (env := env) 4 4 rfl
  have hx : (UInt64.ofNat o).toNat = o := u_ofNat (by have := hw.1; omega)
  rw [kernelAt_eq, hJ, hρ, rd_toNat _ (wd env.w 4 + o) (by rw [u_add (by rw [h4, hx]; have := hw.2.2.1; have := hw.1; omega), h4, hx])]

/-- The sides at `sb ..` of the point. -/
def SidesAt (sb : Nat) (sides : List F) : Prop :=
  sb + 3 < 2 ^ 64 ∧ ∀ s < 3, env.x.getD (sb + s) zero = sides.getD s zero

omit hw in
/-- **A row of a table, folded by the code, is `WordRowsBlocks.rowSum`** of the decoded row, for
a step that adds `g` of the term it reads (its word or code, and the packed shift its index
names). -/
theorem rowFold_eq (sides : List F) (sb : UInt64) (hS : SidesAt (env := env) sb.toNat sides)
    (nOps nW : Nat) (a i : UInt64) (an n : Nat) (ha : a.toNat = an) (hT : TableOk env.w nOps nW an n)
    (hi : i.toNat < n) (step : Model env → UInt64 → Model env) (g : Nat × Nat → F)
    (hstep : ∀ (acc : F) (k : UInt64) (idx : Nat) (u : Nat × Nat),
      (termWord (Model env) a k).toNat = u.1 → (termOp (Model env) a k).toNat = idx → idx < nOps →
      wd env.w (wd env.w 4 + idx) = u.2 → u.1 < nW → (step acc k : F) = add acc (g u)) :
    (rowFold (H := Model env) sb a i step : F) = rowSum sides (rowAt env.w an i.toNat) g := by
  have han : an < 2 ^ 40 := hT.1
  have hn : n < 2 ^ 40 := hT.2.1
  unfold rowFold
  rw [sum_eq, show (3 : UInt64).toNat = 3 from rfl]
  unfold rowSum
  apply sumTo_congr
  intro s hs3
  have xs : (UInt64.ofNat s).toNat = s := u_ofNat (by omega)
  simp only [mulz_def, coord_def]
  rw [u_add (by rw [xs]; have := hS.1; omega), xs, hS.2 s hs3]
  unfold sideW
  congr 1
  have hside : (rowAt env.w an i.toNat).side s = sideAt env.w an i.toNat s := by
    rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with rfl | rfl | rfl <;> rfl
  rw [hside]
  simp only [sideAt, termsAt]
  obtain ⟨hle, hhi, hks⟩ := hT.2.2.2.2.2 i.toNat hi s hs3
  have e2 : (a + 2).toNat = an + 2 := by rw [u_add (by simp; omega), ha]; rfl
  have e3 : (a + 3).toNat = an + 3 := by rw [u_add (by simp; omega), ha]; rfl
  have b2 := hT.2.2.2.1
  have b3 := hT.2.2.2.2.1
  have eo : (rd (Model env) (a + 2) + 3 * i + UInt64.ofNat s).toNat = wd env.w (an + 2) + 3 * i.toNat + s := by
    have := rd_toNat (env := env) _ _ e2
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, this, xs]; omega
  have eo1 : (rd (Model env) (a + 2) + 3 * i + UInt64.ofNat s + 1).toNat = wd env.w (an + 2) + 3 * i.toNat + s + 1 := by
    rw [UInt64.toNat_add, eo]; simp only [UInt64.reduceToNat]; omega
  unfold sideFold
  dsimp only
  rw [loop_eq]
  generalize hLo : wd env.w (wd env.w (an + 2) + 3 * i.toNat + s) = lo at hle hks
  generalize hHi : wd env.w (wd env.w (an + 2) + 3 * i.toNat + s + 1) = hiN at hle hhi hks
  have hloU := rd_toNat (env := env) _ _ eo
  have hhiU := rd_toNat (env := env) _ _ eo1
  rw [hLo] at hloU
  rw [hHi] at hhiU
  have hlen : (rd (Model env) (rd (Model env) (a + 2) + 3 * i + UInt64.ofNat s + 1) -
      rd (Model env) (rd (Model env) (a + 2) + 3 * i + UInt64.ofNat s)).toNat = hiN - lo := by
    rw [u_sub (by rw [hloU, hhiU]; exact hle), hloU, hhiU]
  rw [hlen, List.map_map, sumList_range]
  have h3U := rd_toNat (env := env) _ _ e3
  suffices h : ∀ m, m ≤ hiN - lo →
      (List.range m).foldl (fun acc k => step acc (rd (Model env) (rd (Model env) (a + 2) + 3 * i + UInt64.ofNat s) +
        UInt64.ofNat k)) (WordRowsC.zero : Model env) =
      sumTo (g ∘ fun k => (wd env.w (wd env.w (an + 3) + 2 * (lo + k)),
        wd env.w (wd env.w 4 + wd env.w (wd env.w (an + 3) + 2 * (lo + k) + 1)))) m from h _ (Nat.le_refl _)
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    rw [List.range_succ, List.foldl_append, ih (by omega)]
    simp only [List.foldl_cons, List.foldl_nil]
    have xm : (UInt64.ofNat m).toNat = m := u_ofNat (by omega)
    have ek : (rd (Model env) (rd (Model env) (a + 2) + 3 * i + UInt64.ofNat s) + UInt64.ofNat m).toNat = lo + m := by
      rw [u_add (by rw [hloU, xm]; omega), hloU, xm]
    obtain ⟨hop, hword⟩ := hks m (by omega)
    apply hstep _ _ (wd env.w (wd env.w (an + 3) + 2 * (lo + m) + 1))
    · unfold termWord
      apply rd_toNat
      simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, h3U, ek]; omega
    · unfold termOp
      apply rd_toNat
      simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, h3U, ek]; omega
    · exact hop
    · rfl
    · exact hword

end words

/-! ## The point -/

/-- Coordinates of a segment `B` of the point `A ++ B ++ C`. -/
theorem vec_mid (x A B C : List F) (hx : x = A ++ B ++ C) (b n : UInt64) (bn nn : Nat)
    (hb : b.toNat = A.length + bn) (hn : n.toNat = nn) (h : bn + nn ≤ B.length) (hlen : x.length < 2 ^ 63) :
    vec x b n = (B.drop bn).take nn := by
  have hxl : x.length = A.length + B.length + C.length := by rw [hx]; simp [Nat.add_assoc]
  rw [vec_slice x b n (by omega) (by omega), hb, hn, hx, List.append_assoc, List.drop_append,
    List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.add_sub_cancel_left,
    List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

/-- The step weight's point, as `WordRowsC`'s module doc lays it out: `r_j`, `r_i` (the decoded
system's `rowVars` coordinates), `ρ_j`, `ρ_w` (`wv` coordinates), the three side weights. -/
def PointW (rJ rI ρJ ρW sides : List F) (wv : Nat) : Prop :=
  env.x = rJ ++ rI ++ ρJ ++ ρW ++ sides ∧ rJ.length = 6 ∧ rI.length = (decode env.w).rowVars ∧
    ρJ.length = 6 ∧ ρW.length = wv ∧ sides.length = 3

section point

variable {rJ rI ρJ ρW sides : List F} {wv : Nat} (hp : PointW (env := env) rJ rI ρJ ρW sides wv)
  (hR56 : (decode env.w).rowVars ≤ 56) (hwv : wv ≤ 64)
include hp hR56 hwv

theorem PointW.len : env.x.length < 2 ^ 63 := by
  obtain ⟨hx, h1, h2, h3, h4, h5⟩ := hp; rw [hx]; simp only [List.length_append]; omega

theorem PointW.sliceJ : vec env.x 0 6 = rJ := by
  have hl := hp.len hR56 hwv
  obtain ⟨hx, h1, h2, h3, h4, h5⟩ := hp
  rw [vec_mid env.x [] rJ (rI ++ ρJ ++ ρW ++ sides) (by rw [hx]; simp [List.append_assoc]) 0 6 0 6 rfl rfl (by omega) hl]
  simp [List.take_of_length_le, h1]

theorem PointW.sliceI (b n : UInt64) (bn nn : Nat) (hb : b.toNat = 6 + bn) (hn : n.toNat = nn)
    (h : bn + nn ≤ (decode env.w).rowVars) : vec env.x b n = (rI.drop bn).take nn := by
  have hl := hp.len hR56 hwv
  obtain ⟨hx, h1, h2, h3, h4, h5⟩ := hp
  exact vec_mid env.x rJ rI (ρJ ++ ρW ++ sides) (by rw [hx]; simp [List.append_assoc]) b n bn nn (by rw [hb, h1]) hn (by omega) hl

theorem PointW.sliceρJ (b : UInt64) (hb : b.toNat = 6 + (decode env.w).rowVars) : vec env.x b 6 = ρJ := by
  have hl := hp.len hR56 hwv
  obtain ⟨hx, h1, h2, h3, h4, h5⟩ := hp
  rw [vec_mid env.x (rJ ++ rI) ρJ (ρW ++ sides) (by rw [hx]; simp [List.append_assoc]) b 6 0 6 (by simp; omega) rfl (by omega) hl]
  simp [List.take_of_length_le, h3]

theorem PointW.sliceρW (b n : UInt64) (hb : b.toNat = 12 + (decode env.w).rowVars) (hn : n.toNat = wv) :
    vec env.x b n = ρW := by
  have hl := hp.len hR56 hwv
  obtain ⟨hx, h1, h2, h3, h4, h5⟩ := hp
  rw [vec_mid env.x (rJ ++ rI ++ ρJ) ρW sides (by rw [hx]) b n 0 wv (by simp; omega) hn (by omega) hl]
  simp [List.take_of_length_le, h4]

theorem PointW.sidesAt (sb : Nat) (hsb : sb = 12 + (decode env.w).rowVars + wv) :
    SidesAt (env := env) sb sides := by
  obtain ⟨hx, h1, h2, h3, h4, h5⟩ := hp
  refine ⟨by omega, fun s hs => ?_⟩
  have : sb + s = (rJ ++ rI ++ ρJ ++ ρW).length + s := by simp; omega
  rw [this, hx, WiringCSound.getD_append_right]

end point

/-! ## The flat rows -/

section items

variable (hw : WordsOk env.w) (hrv : (rowVarsOf (Model env)).toNat < 64)
include hw hrv

theorem rv_facts : (rowVarsOf (Model env)).toNat = (decode env.w).rowVars ∧ (decode env.w).rowVars ≤ 56 := by
  obtain ⟨hR, h56, -⟩ := rowVarsOf_eq hw hrv
  exact ⟨hR, ceilLog2_le _ _ h56⟩

/-- **The flat rows' compiled step weight is `flatAt`** of the flat rows placed at `c`, read with
the kernels at `kb ..` of the scratch list. -/
theorem flatWeight_eq (rJ rI ρJ ρW sides : List F) (wv : UInt64) (hwv : wv.toNat ≤ 64)
    (hp : PointW (env := env) rJ rI ρJ ρW sides wv.toNat) (t : List F) (ht : t.length < 2 ^ 62)
    (kb : UInt64) (hK : KernAt (env := env) t kb.toNat rJ ρJ) (c : UInt64) (it : Item)
    (hit : itemAt (decode env.w) 0 = some it) :
    (flatWeight (H := Model env) t kb (rowVarsOf (Model env)) (12 + rowVarsOf (Model env)) wv
      (12 + rowVarsOf (Model env) + wv) c : F) =
      flatAt (decode env.w) ⟨it.kind, it.tv, it.iv, c.toNat⟩ sides rJ rI ρJ ρW := by
  obtain ⟨hR, hR56⟩ := rv_facts hw hrv
  have hvr := vars_le_rowVars (env := env) 0 it (by omega) hit
  unfold itemAt at hit
  simp only [↓reduceIte] at hit
  split at hit
  · exact absurd hit (by simp)
  cases hit
  simp only [Item.vars, Nat.add_zero] at hvr
  have h2 := rd_toNat (env := env) 2 2 rfl
  have htv : (clog (rd (Model env) 2)).toNat = ceilLog2 (decode env.w).flat.length := by
    rw [clog_toNat, h2, decode_flat_length]
  generalize hT : ceilLog2 (decode env.w).flat.length = tv at htv hvr
  have hT0 := hw.2.2.2.2.1
  have h12 : (12 + rowVarsOf (Model env)).toNat = 12 + (decode env.w).rowVars := by
    rw [u_add (by simp only [UInt64.reduceToNat]; omega), hR]; rfl
  have hsb : (12 + rowVarsOf (Model env) + wv).toNat = 12 + (decode env.w).rowVars + wv.toNat := by
    rw [u_add (by rw [h12]; omega), h12]
  have h6tv : (6 + clog (rd (Model env) 2)).toNat = 6 + tv := by
    rw [u_add (by simp only [UInt64.reduceToNat]; omega), htv]; rfl
  unfold flatWeight flatAt
  dsimp only
  rw [mulz_def, eq_def, sumEq_eq]
  congr 1
  · rw [hp.sliceI hR56 hwv _ _ tv ((decode env.w).rowVars - tv) h6tv
      (by rw [u_sub (by omega), hR, htv]) (by omega), u_shr _ _ (by omega), htv]
    simp only [Placed.hi, Placed.vars, Nat.add_zero]
    rw [List.take_of_length_le (by simp; have := hp.2.2.1; omega)]
  · rw [h2, ← decode_flat_length (w := env.w)]
    apply sumTo_congr
    intro k hk
    have hk2 : k < wd env.w 2 := by rw [← decode_flat_length (w := env.w)]; exact hk
    have xk : (UInt64.ofNat k).toNat = k := u_ofNat (by have := hT0.2.1; omega)
    rw [mul_comm, xk, hp.sliceI hR56 hwv _ _ 0 tv (by rfl) htv (by omega)]
    simp only [Placed.rT, List.drop_zero]
    congr 1
    have hrow : (decode env.w).flat.getD k {} = rowAt env.w (wd env.w 5) k := by
      simp [decode, tableAt, hk2]
    rw [hrow]
    refine Eq.trans (rowFold_eq sides _ (hp.sidesAt hR56 hwv _ hsb) _ _ (rd (Model env) 5) (UInt64.ofNat k)
      (wd env.w 5) (wd env.w 2) (rd_toNat 5 5 rfl) hT0 (by rw [xk]; exact hk2) _ _ ?_) (by rw [xk])
    intro acc kk idx u hw1 ho hidx hu2 _
    simp only [addEqMul_def, get_def]
    have hkb := hK.1
    rw [u_add (by rw [ho]; omega), ho, hK.2 idx hidx, hu2, hw1, hp.sliceρW hR56 hwv _ _ h12 rfl, mul_comm]

/-! ## The blocks -/

omit hw hrv in
theorem sumTo_shift (f : Nat → F) :
    ∀ n, sumTo f (n + 1) = add (f 0) (sumTo (fun k => f (k + 1)) n)
  | 0 => by show add zero (f 0) = add (f 0) zero; rw [zero_add, add_zero]
  | n + 1 => by
    show add (sumTo f (n + 1)) (f (n + 1)) = add (f 0) (add (sumTo (fun k => f (k + 1)) n) (f (n + 1)))
    rw [sumTo_shift f n, add_assoc]

omit hw hrv in
theorem top_same (l : List F) (h : l.length < 2 ^ 64) :
    (WordRowsC.top (H := Model env) l : F) = l.getD (l.length - 1) zero :=
  wtop_last (env := env.toEnv) l h

omit hrv in
/-- The record of block `b` at `w[6] + 5 b`. -/
theorem recAt (b : Nat) (hb : b < wd env.w 3) (bU : UInt64) (hbU : bU.toNat = b) :
    (rd (Model env) 6 + 5 * bU).toNat = wd env.w 6 + 5 * b := by
  have h6 := rd_toNat (env := env) 6 6 rfl
  have := hw.2.1; have := hw.2.2.2.1
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, h6, hbU]; omega

omit hw hrv in
/-- **A template's coefficient of code `c` is the sum over that code's entries.** -/
theorem blockAt_refCoeff (w : UInt64 → UInt64) (b c : Nat) (hc : c < wd w (wd w 6 + 5 * b + 2))
    (hE : ∀ c < wd w (wd w 6 + 5 * b + 2), ∀ e ∈ groupAt w (wd w (wd w 6 + 5 * b + 4)) c,
      e.1 < wd w (wd w (wd w 6 + 5 * b + 4)) ∧ e.2.1 < 3)
    (sides rJ ρJ rT : List F) :
    (blockAt w b).refCoeff sides rJ ρJ rT c =
      sumList ((groupAt w (wd w (wd w 6 + 5 * b + 4)) c).map fun e =>
        mul (eqVec rT e.1) (mul (sideW sides e.2.1) (kernel e.2.2 rJ ρJ))) := by
  unfold Block.refCoeff
  simp only [blockAt]
  rw [templAt_length, templ_rows_sum w _ _ _ hE, Dsig.Compiler.UniformRowBlockSound.sumTo_unique _ _ c hc]
  · simp
  · intro i _ hi
    simp only [hi, ↓reduceIte, mul_zero]
    exact sumList_zeros _

omit hw hrv in
/-- **`groupFold` adds the steps over the entries of code `c`**, entry `k` at its address. -/
theorem groupFold_eq (a c : UInt64) (an : Nat) (ha : a.toNat = an) {nOps N n : Nat}
    (hT : TemplOk env.w nOps N an n) (hc : c.toNat < N) (hN : N < 2 ^ 40)
    (step : Model env → UInt64 → Model env) (g : Nat → F)
    (hstep : ∀ (acc : F) (e : UInt64) (k : Nat),
      k < wd env.w (wd env.w (an + 2) + c.toNat + 1) - wd env.w (wd env.w (an + 2) + c.toNat) →
      e.toNat = entryAt env.w an c.toNat k → (step acc e : F) = add acc (g k)) (acc : F) :
    (groupFold (H := Model env) a c step acc : F) =
      add acc (sumTo g (wd env.w (wd env.w (an + 2) + c.toNat + 1) - wd env.w (wd env.w (an + 2) + c.toNat))) := by
  have han : an < 2 ^ 40 := hT.1
  obtain ⟨hle, hhi, -⟩ := hT.2.2.2.2.2 c.toNat hc
  have b2 := hT.2.2.2.1
  have b3 := hT.2.2.2.2.1
  have e2 : (a + 2).toNat = an + 2 := by rw [u_add (by simp; omega), ha]; rfl
  have e3 : (a + 3).toNat = an + 3 := by rw [u_add (by simp; omega), ha]; rfl
  have h2U := rd_toNat (env := env) _ _ e2
  have h3U := rd_toNat (env := env) _ _ e3
  have eo : (rd (Model env) (a + 2) + c).toNat = wd env.w (an + 2) + c.toNat := by
    rw [u_add (by rw [h2U]; omega), h2U]
  have eo1 : (rd (Model env) (a + 2) + c + 1).toNat = wd env.w (an + 2) + c.toNat + 1 := by
    rw [UInt64.toNat_add, eo]; simp only [UInt64.reduceToNat]; omega
  have hloU := rd_toNat (env := env) _ _ eo
  have hhiU := rd_toNat (env := env) _ _ eo1
  unfold groupFold
  dsimp only
  rw [loop_eq]
  generalize hLo : wd env.w (wd env.w (an + 2) + c.toNat) = lo at hle hhi hloU hstep
  generalize hHi : wd env.w (wd env.w (an + 2) + c.toNat + 1) = hiN at hle hhi hhiU hstep
  have hlen : (rd (Model env) (rd (Model env) (a + 2) + c + 1) - rd (Model env) (rd (Model env) (a + 2) + c)).toNat =
      hiN - lo := by rw [u_sub (by rw [hloU, hhiU]; exact hle), hloU, hhiU]
  rw [hlen]
  suffices h : ∀ m, m ≤ hiN - lo →
      (List.range m).foldl (fun acc k => step acc (rd (Model env) (a + 3) +
        3 * (rd (Model env) (rd (Model env) (a + 2) + c) + UInt64.ofNat k))) acc = add acc (sumTo g m) from
    h _ (Nat.le_refl _)
  intro m
  induction m with
  | zero => intro _; exact (add_zero _).symm
  | succ m ih =>
    intro hm
    rw [List.range_succ, List.foldl_append, ih (by omega)]
    simp only [List.foldl_cons, List.foldl_nil]
    have xm : (UInt64.ofNat m).toNat = m := u_ofNat (by omega)
    rw [hstep _ _ m (by omega) (by
      unfold entryAt
      rw [hLo]
      simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, h3U, hloU, xm]; omega)]
    exact add_assoc _ _ _

/-- **A block's compiled reference coefficient is `Block.refCoeff`.** -/
theorem refCoeff_eq (rJ rI ρJ ρW sides : List F) (wv : UInt64) (hwv : wv.toNat ≤ 64)
    (hp : PointW (env := env) rJ rI ρJ ρW sides wv.toNat) (t : List F) (ht : t.length < 2 ^ 62)
    (kb : UInt64) (hK : KernAt (env := env) t kb.toNat rJ ρJ) (b : Nat) (hb : b < wd env.w 3)
    (a tv : UInt64) (ha : a.toNat = wd env.w (wd env.w 6 + 5 * b + 4))
    (hvr : tv.toNat ≤ (decode env.w).rowVars) (c : UInt64) (hc : c.toNat < wd env.w (wd env.w 6 + 5 * b + 2)) :
    (refCoeff (H := Model env) t kb (12 + rowVarsOf (Model env) + wv) a tv c : F) =
      (blockAt env.w b).refCoeff sides rJ ρJ (rI.take tv.toNat) c.toNat := by
  obtain ⟨hR, hR56⟩ := rv_facts hw hrv
  have hB := hw.2.2.2.2.2 b hb
  have hT0 := hB.2.2.2.2.1
  have h12 : (12 + rowVarsOf (Model env)).toNat = 12 + (decode env.w).rowVars := by
    rw [u_add (by simp only [UInt64.reduceToNat]; omega), hR]; rfl
  have hsb : (12 + rowVarsOf (Model env) + wv).toNat = 12 + (decode env.w).rowVars + wv.toNat := by
    rw [u_add (by rw [h12]; omega), h12]
  have hS := hp.sidesAt hR56 hwv _ hsb
  rw [blockAt_refCoeff env.w b c.toNat hc (fun c hc => templOk_entries hT0 c hc)]
  unfold refCoeff
  rw [groupFold_eq a c _ ha hT0 hc hB.2.1 _ (fun k => mul (eqVec (rI.take tv.toNat)
      (wd env.w (entryAt env.w (wd env.w (wd env.w 6 + 5 * b + 4)) c.toNat k)))
      (mul (sideW sides (wd env.w (entryAt env.w (wd env.w (wd env.w 6 + 5 * b + 4)) c.toNat k + 1)))
        (kernel (wd env.w (wd env.w 4 + wd env.w (entryAt env.w (wd env.w (wd env.w 6 + 5 * b + 4)) c.toNat k + 2)))
          rJ ρJ))) ?_, zero_def, zero_add]
  · unfold groupAt
    rw [List.map_map, sumList_range]
    rfl
  · intro acc e k hk he
    obtain ⟨hrow, hside, hop⟩ := (hT0.2.2.2.2.2 c.toNat hc).2.2 k hk
    have hE := hT0.2.2.2.2.1
    have hkb := hK.1
    have er : (rd (Model env) e).toNat = wd env.w (entryAt env.w (wd env.w (wd env.w 6 + 5 * b + 4)) c.toNat k) :=
      rd_toNat _ _ he
    have e1 : (e + 1).toNat = entryAt env.w (wd env.w (wd env.w 6 + 5 * b + 4)) c.toNat k + 1 := by
      rw [UInt64.toNat_add, he]; unfold entryAt at he ⊢; simp only [UInt64.reduceToNat]
      have := hT0.2.2.2.2.2 c.toNat hc; omega
    have e2 : (e + 2).toNat = entryAt env.w (wd env.w (wd env.w 6 + 5 * b + 4)) c.toNat k + 2 := by
      rw [UInt64.toNat_add, he]; unfold entryAt at he ⊢; simp only [UInt64.reduceToNat]
      have := hT0.2.2.2.2.2 c.toNat hc; omega
    have es := rd_toNat (env := env) _ _ e1
    have eop := rd_toNat (env := env) _ _ e2
    unfold entryAdd
    simp only [addEqMul_def, mul_def, coord_def, get_def]
    rw [u_add (by rw [es]; have := hS.1; omega), es, hS.2 _ hside,
      u_add (by rw [eop]; omega), eop, hK.2 _ hop, er,
      hp.sliceI hR56 hwv _ _ 0 tv.toNat (by rfl) rfl (by omega)]
    simp only [List.drop_zero, sideW]
    rw [mul_comm]

omit hw hrv in
/-- The guard of `blockRefs` and `receive` reads the scratch list's length exactly below `2 ^ 64`. -/
theorem ofNat_lt_pow58 (n : Nat) (h : n < 2 ^ 64) : UInt64.ofNat n < WordRowsC.pow2 58 ↔ n < 2 ^ 58 := by
  rw [UInt64.lt_iff_toNat_lt, u_ofNat h, show (WordRowsC.pow2 58).toNat = 2 ^ 58 from rfl]

omit hw hrv in
theorem len_guard (t : List F) (h : t.length < 2 ^ 64) :
    Ops.len (H := Model env) t < WordRowsC.pow2 58 ↔ t.length < 2 ^ 58 := by
  rw [len_def]; exact ofNat_lt_pow58 _ h

/-- **A block's compiled reference sum** from code `c` on: it appends a tail, and when the list
it leaves is below `2 ^ 58` entries its last entry is `acc` plus `refCoeff c' · refSum c'` over
the codes `c' ≥ c` (`Block.weightAt`'s sum), the instances' sums through the environment's
`Env.ss_ok`. -/
theorem blockRefs_eq (rJ rI ρJ ρW sides : List F) (wv : UInt64) (hwv : wv.toNat ≤ 64)
    (hp : PointW (env := env) rJ rI ρJ ρW sides wv.toNat) (kb : UInt64) (b : Nat) (hb : b < wd env.w 3)
    (r a tv iv : UInt64) (hr : r.toNat = wd env.w 6 + 5 * b)
    (ha : a.toNat = wd env.w (wd env.w 6 + 5 * b + 4))
    (htv : tv.toNat = ceilLog2 (wd env.w (wd env.w (wd env.w 6 + 5 * b + 4))))
    (hiv : iv.toNat = ceilLog2 (wd env.w (wd env.w 6 + 5 * b)))
    (hvr : tv.toNat + iv.toNat ≤ (decode env.w).rowVars) :
    ∀ (n : Nat) (c : UInt64) (t : List F) (acc : F), c.toNat + n = wd env.w (wd env.w 6 + 5 * b + 2) →
      ∃ tl, blockRefs (H := Model env) t kb (12 + rowVarsOf (Model env)) wv (12 + rowVarsOf (Model env) + wv)
          r a tv iv (rd (Model env) r) (rd (Model env) (r + 2)) (rd (Model env) (r + 3)) c acc = t ++ tl ∧
        tl.length ≤ n * 2 ^ 131 + 1 ∧
        (KernAt (env := env) t kb.toNat rJ ρJ → (t ++ tl).length < 2 ^ 58 →
          (top (H := Model env) (t ++ tl) : F) = add acc (sumTo (fun k =>
            mul ((blockAt env.w b).refCoeff sides rJ ρJ (rI.take tv.toNat) (c.toNat + k))
              ((blockAt env.w b).refSum ((rI.drop tv.toNat).take iv.toNat) ρW (c.toNat + k))) n)) := by
  obtain ⟨hR, hR56⟩ := rv_facts hw hrv
  have hB := hw.2.2.2.2.2 b hb
  have h12 : (12 + rowVarsOf (Model env)).toNat = 12 + (decode env.w).rowVars := by
    rw [u_add (by simp only [UInt64.reduceToNat]; omega), hR]; rfl
  have hrN : ∀ m : UInt64, m.toNat < 5 → (r + m).toNat = wd env.w 6 + 5 * b + m.toNat := fun m hm => by
    have := hw.2.1; have := hw.2.2.2.1; rw [u_add (by omega), hr]
  have hnR := rd_toNat (env := env) _ _ (hrN 2 (by decide))
  have hoR := rd_toNat (env := env) _ _ (hrN 3 (by decide))
  have hcnt := rd_toNat (env := env) _ _ hr
  simp only [UInt64.reduceToNat] at hnR hoR
  intro n
  induction n with
  | zero =>
    intro c t acc hc
    have hlt : ¬ c < rd (Model env) (r + 2) := by
      rw [UInt64.lt_iff_toNat_lt, hnR]; omega
    rw [blockRefs, dite_eq_right hlt, push_def]
    refine ⟨[acc], rfl, by simp, fun _ hl => ?_⟩
    rw [top_append _ _ (by simp only [List.length_append, List.length_singleton] at hl; omega)]
    exact (add_zero _).symm
  | succ n ih =>
    intro c t acc hc
    have hlt : c < rd (Model env) (r + 2) := by
      rw [UInt64.lt_iff_toNat_lt, hnR]; omega
    have hc1 : (c + 1).toNat = c.toNat + 1 := by rw [u_add (by simp; omega)]; rfl
    have hcN : c.toNat < wd env.w (wd env.w 6 + 5 * b + 2) := by omega
    have ek : ∀ m : UInt64, m.toNat < 3 →
        (rd (Model env) (r + 3) + 3 * c + m).toNat = wd env.w (wd env.w 6 + 5 * b + 3) + 3 * c.toNat + m.toNat := by
      intro m hm
      have := hB.2.2.1; have := hB.2.1
      simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, hoR]; omega
    have ek0 : (rd (Model env) (r + 3) + 3 * c).toNat = wd env.w (wd env.w 6 + 5 * b + 3) + 3 * c.toNat := by
      have := ek 0 (by decide); simpa using this
    have hkind := rd_toNat (env := env) _ _ ek0
    have href : (blockAt env.w b).refs[c.toNat]? =
        some (refAt env.w (wd env.w (wd env.w 6 + 5 * b + 3)) c.toNat) := by
      simp [blockAt, hcN]
    rw [blockRefs, dite_eq_left hlt]
    by_cases hz : (rd (Model env) (rd (Model env) (r + 3) + 3 * c) == 0) = true
    · rw [ite_eq_left_of hz]
      by_cases hg : Ops.len (H := Model env) t < WordRowsC.pow2 58
      rotate_left
      · rw [ite_eq_right_of_not hg, push_def]
        refine ⟨[acc], rfl, by simp, fun _ hl => absurd ((len_guard t (by simp at hl; omega)).2
          (by simp at hl; omega)) hg⟩
      rw [ite_eq_left_of hg]
      dsimp only
      have hz' : wd env.w (wd env.w (wd env.w 6 + 5 * b + 3) + 3 * c.toNat) = 0 := by
        rw [← hkind]; rw [beq_iff_eq] at hz; rw [hz]; rfl
      obtain ⟨tl1, e1, l1, v1⟩ := env.ss_ok t (6 + tv) iv (12 + rowVarsOf (Model env)) wv
        (rd (Model env) (rd (Model env) (r + 3) + 3 * c + 1)) (rd (Model env) (rd (Model env) (r + 3) + 3 * c + 2))
        (rd (Model env) r)
      have e1' : (Ops.strideSum (H := Model env) t (6 + tv) iv (12 + rowVarsOf (Model env)) wv
          (rd (Model env) (rd (Model env) (r + 3) + 3 * c + 1)) (rd (Model env) (rd (Model env) (r + 3) + 3 * c + 2))
          (rd (Model env) r) : List F) = t ++ tl1 := e1
      rw [e1']
      obtain ⟨tl2, e2, l2, v2⟩ := ih (c + 1) (t ++ tl1) _ (by rw [hc1]; omega)
      rw [e2]
      refine ⟨tl1 ++ tl2, by simp, by simp only [List.length_append]; rw [Nat.succ_mul]; omega, fun hK hl => ?_⟩
      rw [show t ++ (tl1 ++ tl2) = t ++ tl1 ++ tl2 by simp] at hl ⊢
      have hl1 : (t ++ tl1).length < 2 ^ 62 := by simp only [List.length_append] at hl ⊢; omega
      rw [v2 (hK.append tl1) hl]
      -- the instances' sum
      have vt := v1 (by simp only [List.length_append] at hl1; omega) hwv
      simp only [add_def, mulz_def]
      rw [top_same _ (by omega), vt, refCoeff_eq hw hrv rJ rI ρJ ρW sides wv hwv hp (t ++ tl1) hl1 kb (hK.append tl1) b hb a tv ha
        (by omega) c hcN]
      have h6tv : (6 + tv).toNat = 6 + tv.toNat := by
        rw [u_add (by simp only [UInt64.reduceToNat]; omega)]; rfl
      rw [hp.sliceI hR56 hwv _ _ tv.toNat iv.toNat h6tv rfl hvr, hp.sliceρW hR56 hwv _ _ h12 rfl,
        rd_toNat _ _ (ek 1 (by decide)), rd_toNat _ _ (ek 2 (by decide)), hcnt]
      simp only [UInt64.reduceToNat]
      rw [sumTo_shift, ← add_assoc]
      simp only [Nat.add_zero]
      have hrs : (blockAt env.w b).refSum ((rI.drop tv.toNat).take iv.toNat) ρW c.toNat =
          WiringSums.strideSum ((rI.drop tv.toNat).take iv.toNat) ρW
            (wd env.w (wd env.w (wd env.w 6 + 5 * b + 3) + 3 * c.toNat + 1))
            (wd env.w (wd env.w (wd env.w 6 + 5 * b + 3) + 3 * c.toNat + 2)) (wd env.w (wd env.w 6 + 5 * b)) := by
        unfold Block.refSum
        rw [href]
        simp only [refAt, hz', ↓reduceIte, blockAt]
      rw [hrs, mul_comm (WiringSums.strideSum _ _ _ _ _)]
      congr 2
      first
      | (funext k; rw [hc1, Nat.add_assoc, Nat.add_comm 1 k])
      | (apply sumTo_congr; intro k _; rw [hc1, Nat.add_assoc, Nat.add_comm 1 k])
    · rw [ite_eq_right_of_not hz]
      have hz' : wd env.w (wd env.w (wd env.w 6 + 5 * b + 3) + 3 * c.toNat) ≠ 0 := by
        rw [← hkind]; intro e; apply hz; rw [beq_iff_eq]; exact UInt64.toNat_inj.mp e
      obtain ⟨tl, e2, l2, v2⟩ := ih (c + 1) t acc (by rw [hc1]; omega)
      rw [e2]
      refine ⟨tl, rfl, Nat.le_trans l2 (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_succ n)) 1), fun hK hl => ?_⟩
      rw [v2 hK hl, sumTo_shift]
      simp only [Nat.add_zero]
      have hrs : (blockAt env.w b).refSum ((rI.drop tv.toNat).take iv.toNat) ρW c.toNat = zero := by
        unfold Block.refSum
        rw [href]
        simp only [refAt, hz', ↓reduceIte]
      rw [hrs, mul_zero, zero_add]
      congr 1
      first
      | (funext k; rw [hc1, Nat.add_assoc, Nat.add_comm 1 k])
      | (apply sumTo_congr; intro k _; rw [hc1, Nat.add_assoc, Nat.add_comm 1 k])

/-- **A block's compiled step weight is `Block.weightAt`** of the block placed at `c`: it
appends a tail, and when the list it leaves is below `2 ^ 58` entries its last entry is the
closed form. -/
theorem blockWeight_eq (rJ rI ρJ ρW sides : List F) (wv : UInt64) (hwv : wv.toNat ≤ 64)
    (hp : PointW (env := env) rJ rI ρJ ρW sides wv.toNat) (kb bU : UInt64) (b : Nat) (hbU : bU.toNat = b)
    (hb : b < wd env.w 3) (it : Item) (hit : itemAt (decode env.w) (b + 1) = some it) (c : UInt64)
    (t : List F) :
    ∃ tl, blockWeight (H := Model env) t kb (rowVarsOf (Model env)) (12 + rowVarsOf (Model env)) wv
        (12 + rowVarsOf (Model env) + wv) bU c = t ++ tl ∧ tl.length ≤ 2 ^ 180 ∧
      (KernAt (env := env) t kb.toNat rJ ρJ → (t ++ tl).length < 2 ^ 58 →
        (top (H := Model env) (t ++ tl) : F) =
          (decode env.w).itemAt sides rJ rI ρJ ρW ⟨it.kind, it.tv, it.iv, c.toNat⟩) := by
  obtain ⟨hR, hR56⟩ := rv_facts hw hrv
  have hvr := vars_le_rowVars (env := env) (b + 1) it (by omega) hit
  have hB := hw.2.2.2.2.2 b hb
  unfold itemAt at hit
  simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at hit
  rw [decode_block b hb] at hit
  dsimp only at hit
  split at hit
  · exact absurd hit (by simp)
  cases hit
  simp only [Item.vars, blockAt, templAt, List.length_map, List.length_range] at hvr ⊢
  have hgb : (decode env.w).blocks.getD b default = blockAt env.w b := by
    rw [List.getD_eq_getElem?_getD, decode_block b hb]; rfl
  simp only [WordSys.itemAt, hgb]
  have hr := recAt hw b hb bU hbU
  have hr4 : (rd (Model env) 6 + 5 * bU + 4).toNat = wd env.w 6 + 5 * b + 4 := by
    have := hw.2.1; have := hw.2.2.2.1; rw [u_add (by simp only [UInt64.reduceToNat]; omega), hr]; rfl
  have ha := rd_toNat (env := env) _ _ hr4
  have hn := rd_toNat (env := env) _ _ ha
  have hcnt := rd_toNat (env := env) _ _ hr
  have htv : (clog (rd (Model env) (rd (Model env) (rd (Model env) 6 + 5 * bU + 4)))).toNat =
      ceilLog2 (wd env.w (wd env.w (wd env.w 6 + 5 * b + 4))) := by rw [clog_toNat, hn]
  have hiv : (clog (rd (Model env) (rd (Model env) 6 + 5 * bU))).toNat = ceilLog2 (wd env.w (wd env.w 6 + 5 * b)) := by
    rw [clog_toNat, hcnt]
  have htl := ceilLog2_lt40 _ hB.2.2.2.2.1.2.1
  have hil := ceilLog2_lt40 _ hB.1
  unfold blockWeight
  dsimp only
  generalize hTV : clog (rd (Model env) (rd (Model env) (rd (Model env) 6 + 5 * bU + 4))) = tv at htv ⊢
  generalize hIV : clog (rd (Model env) (rd (Model env) 6 + 5 * bU)) = iv at hiv ⊢
  have hvv : (tv + iv).toNat = tv.toNat + iv.toNat := by rw [u_add (by omega)]
  have h6 : (6 + tv + iv).toNat = 6 + (tv.toNat + iv.toNat) := by
    rw [u_add (by rw [u_add (by simp only [UInt64.reduceToNat]; omega)]; simp only [UInt64.reduceToNat]; omega),
      u_add (by simp only [UInt64.reduceToNat]; omega)]; simp only [UInt64.reduceToNat]; omega
  have hhi : (Ops.eq (6 + tv + iv) (rowVarsOf (Model env) - (tv + iv)) (c >>> (tv + iv)) : Model env) =
      Placed.hi ⟨.block b, tv.toNat, iv.toNat, c.toNat⟩ rI := by
    rw [eq_def, hp.sliceI hR56 hwv _ _ (tv.toNat + iv.toNat) ((decode env.w).rowVars - (tv.toNat + iv.toNat)) h6
      (by rw [u_sub (by rw [hvv]; omega), hR, hvv]) (by omega), u_shr _ _ (by rw [hvv]; omega), hvv]
    simp only [Placed.hi, Placed.vars]
    rw [List.take_of_length_le (by simp; have := hp.2.2.1; omega)]
  rw [← htv, ← hiv]
  by_cases hz : Ops.isZero (Ops.eq (6 + tv + iv) (rowVarsOf (Model env) - (tv + iv)) (c >>> (tv + iv)) : Model env) = true
  · rw [ite_eq_left_of hz, push_def]
    refine ⟨[_], rfl, by simp, fun _ hl => ?_⟩
    rw [top_append _ _ (by simp only [List.length_append, List.length_singleton] at hl; omega)]
    have h0 := env.isZ_ok _ hz
    rw [hhi] at h0
    unfold Block.weightAt
    rw [h0, zero_mul]; rfl
  · rw [ite_eq_right_of_not hz]
    obtain ⟨tl1, e1, l1, v1⟩ := blockRefs_eq hw hrv rJ rI ρJ ρW sides wv hwv hp kb b hb
      (rd (Model env) 6 + 5 * bU) (rd (Model env) (rd (Model env) 6 + 5 * bU + 4)) tv iv hr ha htv hiv (by omega)
      (wd env.w (wd env.w 6 + 5 * b + 2)) 0 t (WordRowsC.zero : Model env) (by simp)
    rw [e1, push_def]
    refine ⟨tl1 ++ [(Ops.mul (Ops.eq (6 + tv + iv) (rowVarsOf (Model env) - (tv + iv)) (c >>> (tv + iv)))
      (top (H := Model env) (t ++ tl1)) : Model env)], by simp only [List.append_assoc], ?_, fun hK hl => ?_⟩
    · simp only [List.length_append, List.length_singleton]
      have := hB.2.1
      have : wd env.w (wd env.w 6 + 5 * b + 2) * 2 ^ 131 ≤ 2 ^ 40 * 2 ^ 131 := Nat.mul_le_mul_right _ (by omega)
      omega
    rw [← List.append_assoc] at hl ⊢
    rw [top_append _ _ (by simp only [List.length_append, List.length_singleton] at hl ⊢; omega), mul_def, hhi,
      v1 hK (by simp only [List.length_append, List.length_singleton] at hl ⊢; omega), zero_def, zero_add]
    unfold Block.weightAt
    simp only [Placed.rT, Placed.rK, blockAt, List.length_map, List.length_range, Nat.zero_add,
      UInt64.toNat_zero]

/-! ## The step weight -/

/-- **The compiled step weight is `WordSys.weight`**: at the point `r_j ++ r_i ++ ρ_j ++ ρ_w ++
sides` (`PointW`, `ρ_w` of `wv ≤ 64` coordinates), `weightAt` extends the scratch list, and when the
list it leaves has fewer than `2 ^ 58` entries its last entry is `(decode w).weight sides (r_j ++
r_i) (ρ_j ++ ρ_w)`. Who discharges the hypotheses: `hw` the compiled `wordsOk`
(`wordsOk_sound`), `hrv` `WordRowsEval::new` (it refuses `rv ≥ 64`), `hp` `WordRowsEval::step_weight`
(it refuses slices of other lengths; `rv` is `rowVars` by `rowVarsOf_eq`), `ht` the scratch list
the evaluation starts from (empty in the Rust), the bound on the list it leaves the arena (a
`Vec<u64>`, read only at its length by `Arena::result`). -/
theorem weightAt_eq (rJ rI ρJ ρW sides : List F) (wv : UInt64) (hwv : wv.toNat ≤ 64)
    (hp : PointW (env := env) rJ rI ρJ ρW sides wv.toNat) (t : List F) (ht : t.length < 2 ^ 62) :
    ∃ tl, weightAt (H := Model env) t (rowVarsOf (Model env)) wv = t ++ tl ∧
      ((t ++ tl).length < 2 ^ 58 →
        (top (H := Model env) (t ++ tl) : F) = (decode env.w).weight sides (rJ ++ rI) (ρJ ++ ρW)) := by
  obtain ⟨hR, hR56⟩ := rv_facts hw hrv
  have hx6 : (6 + rowVarsOf (Model env)).toNat = 6 + (decode env.w).rowVars := by
    rw [u_add (by simp only [UInt64.reduceToNat]; omega), hR]; rfl
  unfold weightAt
  dsimp only
  have hkb : (Ops.len (H := Model env) t).toNat = t.length := by rw [len_def, u_ofNat (by omega)]
  obtain ⟨K, eK, hKl, hK⟩ := kernels_eq hw t (6 + rowVarsOf (Model env)) rJ ρJ (hp.sliceJ hR56 hwv)
    (hp.sliceρJ hR56 hwv _ hx6)
  rw [eK]
  rw [← hkb] at hK
  obtain ⟨tl, e1, -, e2⟩ := walkAll_eq hw hrv (t ++ K)
    (fun t' j c => if j == 0 then Ops.push t' (flatWeight (H := Model env) t' (Ops.len (H := Model env) t)
        (rowVarsOf (Model env)) (12 + rowVarsOf (Model env)) wv (12 + rowVarsOf (Model env) + wv) c : Model env)
      else blockWeight (H := Model env) t' (Ops.len (H := Model env) t) (rowVarsOf (Model env))
        (12 + rowVarsOf (Model env)) wv (12 + rowVarsOf (Model env) + wv) (j - 1) c)
    ((decode env.w).itemAt sides rJ rI ρJ ρW) (2 ^ 180) (2 ^ 58)
    (by decide) (fun pre j c it hj hit => by
      by_cases h0 : j = 0
      · subst h0
        rw [ite_eq_left_of (by rfl)]
        have hk := itemAt_kind _ _ _ hit
        refine ⟨[(flatWeight (H := Model env) (t ++ K ++ pre) (Ops.len (H := Model env) t) (rowVarsOf (Model env))
          (12 + rowVarsOf (Model env)) wv (12 + rowVarsOf (Model env) + wv) c : F)], rfl, by simp, fun hl => ?_⟩
        rw [top_append _ _ (by simp only [List.length_append, List.length_singleton] at hl ⊢; omega),
          flatWeight_eq hw hrv rJ rI ρJ ρW sides wv hwv hp (t ++ K ++ pre)
            (by simp only [List.length_append, List.length_singleton] at hl ⊢; omega) _ (hK.append pre) c it hit]
        cases hki : it.kind with
        | flat => rfl
        | block i => rw [hki] at hk; simp [kindIdx] at hk
      · rw [ite_eq_right_of_not (by simpa using h0)]
        have hj0 : j.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp (by simpa using e))
        have hjb : (j - 1).toNat = j.toNat - 1 := by rw [u_sub (by simp; omega)]; rfl
        obtain ⟨tl, e, l, v⟩ := blockWeight_eq hw hrv rJ rI ρJ ρW sides wv hwv hp _ (j - 1) (j.toNat - 1) hjb
          (by omega) it (by rw [show j.toNat - 1 + 1 = j.toNat by omega]; exact hit) c (t ++ K ++ pre)
        exact ⟨tl, e, l, fun hl => v (hK.append pre) hl⟩)
  refine ⟨K ++ tl, by rw [e1]; simp, fun hl => ?_⟩
  rw [show t ++ (K ++ tl) = t ++ K ++ tl by simp] at hl ⊢
  rw [e2 hl, WordSys.weight_eq_items _ _ _ _ (by simp [hp.2.1, hp.2.2.1])]
  have h1 := hp.2.1
  have h3 := hp.2.2.2.1
  simp [h1, h3]

/-- **What the running step weight pushes is the multilinear extension of the decoded system's
entry matrix**: at the word variables the export `wr_weight` passes (`wordVarsOf`), `weightAt`'s
last entry is `mle (fun x => mle (fun y => matrix (decode w).entries sides y x) r) ρ`
(`WordSys.weight_eq_mle`), at `r = r_j ++ r_i`, `ρ = ρ_j ++ ρ_w`. Who discharges the hypotheses:
`h2` the field (`GF(2^k)`); the rest as in `weightAt_eq`, `WordSys.ok` coming from `hw`
(`WordsOk.ok`). -/
theorem weightAt_mle (h2 : Char2 F) (rJ rI ρJ ρW sides : List F)
    (hp : PointW (env := env) rJ rI ρJ ρW sides (decode env.w).wordVars) (t : List F) (ht : t.length < 2 ^ 62) :
    ∃ tl, weightAt (H := Model env) t (rowVarsOf (Model env)) (wordVarsOf (Model env)) = t ++ tl ∧
      ((t ++ tl).length < 2 ^ 58 →
        (top (H := Model env) (t ++ tl) : F) =
          mle (fun x => mle (fun y => matrix (decode env.w).entries sides y x) (rJ ++ rI)) (ρJ ++ ρW)) := by
  have hwv : (wordVarsOf (Model env)).toNat ≤ 64 := by
    rw [wordVarsOf_toNat]; exact WiringCWords.ceilLog2_le_64 _ (wd_lt _ _)
  obtain ⟨tl, e1, e2⟩ := weightAt_eq hw hrv rJ rI ρJ ρW sides _ hwv (by rw [wordVarsOf_toNat]; exact hp) t ht
  refine ⟨tl, e1, fun hl => ?_⟩
  rw [e2 hl, WordSys.weight_eq_mle h2 _ hw.ok _ _ _ (by simp [hp.2.1, hp.2.2.1])
    (by simp [hp.2.2.2.1, hp.2.2.2.2.1])]

/-! ## The scratch list the step weight leaves

The strided sums append at most `2 ^ 40` entries each (`Env.ss_ok`) and `blockRefs` runs one only
below `2 ^ 58` entries, so the step weight leaves fewer than `max len 2 ^ 58 + 2 ^ 42` entries,
whatever the words `wordsOk` admits. -/

omit hw hrv in
/-- **A block's reference sum stops at `2 ^ 58` entries**: from a list below `2 ^ 63` entries it
leaves at most `max len (2 ^ 58 + 2 ^ 40) + 1`. -/
theorem blockRefs_grow (kb wb wv sb r a tv iv count nRefs oRefs : UInt64) :
    ∀ (n : Nat) (c : UInt64) (t : List F) (acc : F), c.toNat + n = nRefs.toNat → t.length < 2 ^ 63 →
      ∃ tl, blockRefs (H := Model env) t kb wb wv sb r a tv iv count nRefs oRefs c acc = t ++ tl ∧
        (t ++ tl).length ≤ max t.length (2 ^ 58 + 2 ^ 40) + 1 := by
  intro n
  induction n with
  | zero =>
    intro c t acc hc _
    have hlt : ¬ c < nRefs := by rw [UInt64.lt_iff_toNat_lt]; omega
    rw [blockRefs, dite_eq_right hlt, push_def]
    exact ⟨[acc], rfl, by simp; omega⟩
  | succ n ih =>
    intro c t acc hc ht
    have hn := nRefs.toNat_lt
    have hlt : c < nRefs := by rw [UInt64.lt_iff_toNat_lt]; omega
    have hc1 : (c + 1).toNat = c.toNat + 1 := by rw [u_add (by simp; omega)]; rfl
    rw [blockRefs, dite_eq_left hlt]
    split
    · split
      · next hg =>
        have hg' := (len_guard t (by omega)).1 hg
        obtain ⟨tl1, e1, l1, -⟩ := env.ss_ok t (6 + tv) iv wb wv (rd (Model env) (oRefs + 3 * c + 1))
          (rd (Model env) (oRefs + 3 * c + 2)) count
        have e1' : (Ops.strideSum (H := Model env) t (6 + tv) iv wb wv (rd (Model env) (oRefs + 3 * c + 1))
            (rd (Model env) (oRefs + 3 * c + 2)) count : List F) = t ++ tl1 := e1
        dsimp only
        rw [e1']
        obtain ⟨tl2, e2, l2⟩ := ih (c + 1) (t ++ tl1) _ (by rw [hc1]; omega) (by simp; omega)
        rw [e2]
        refine ⟨tl1 ++ tl2, by simp, ?_⟩
        simp only [List.length_append] at l2 ⊢
        omega
      · rw [push_def]
        exact ⟨[acc], rfl, by simp; omega⟩
    · exact ih (c + 1) t acc (by rw [hc1]; omega) ht

omit hw hrv in
/-- A block's step weight leaves at most `max len (2 ^ 58 + 2 ^ 40) + 2` entries. -/
theorem blockWeight_grow (t : List F) (kb rv wb wv sb bU c : UInt64) (ht : t.length < 2 ^ 63) :
    ∃ tl, blockWeight (H := Model env) t kb rv wb wv sb bU c = t ++ tl ∧
      (t ++ tl).length ≤ max t.length (2 ^ 58 + 2 ^ 40) + 2 := by
  unfold blockWeight
  dsimp only
  split
  · rw [push_def]
    exact ⟨[_], rfl, by simp; omega⟩
  · obtain ⟨tl, e, l⟩ := blockRefs_grow (env := env) kb wb wv sb (rd (Model env) 6 + 5 * bU)
      (rd (Model env) (rd (Model env) 6 + 5 * bU + 4)) (clog (rd (Model env) (rd (Model env) (rd (Model env) 6 + 5 * bU + 4))))
      (clog (rd (Model env) (rd (Model env) 6 + 5 * bU))) (rd (Model env) (rd (Model env) 6 + 5 * bU))
      (rd (Model env) (rd (Model env) 6 + 5 * bU + 2)) (rd (Model env) (rd (Model env) 6 + 5 * bU + 3))
      (rd (Model env) (rd (Model env) 6 + 5 * bU + 2)).toNat 0 t (WordRowsC.zero : Model env) (by simp) ht
    rw [e, push_def]
    exact ⟨_, List.append_assoc _ _ _, by simp only [List.length_append, List.length_singleton] at l ⊢; omega⟩

omit hw hrv in
/-- **The walk's scratch growth**: for an item function that, from a list below `B` entries,
leaves at most `max len A + m`, the walk leaves at most `max len A + visits · m + 1`. -/
theorem walk_grow (nI : UInt64) (item : List F → UInt64 → UInt64 → List F) (A m B : Nat)
    (hG : ∀ (t : List F) (j c : UInt64), t.length < B →
      ∃ tl, item t j c = t ++ tl ∧ (t ++ tl).length ≤ max t.length A + m)
    (v j nxt c : UInt64) (acc : F) (t : List F)
    (hB : max t.length A + (WiringCWords.visits (itemVars (Model env)) nI v j nxt).length * m < B) :
    ∃ tl, walk (H := Model env) nI item t v j nxt c acc = t ++ tl ∧
      (t ++ tl).length ≤ max t.length A + (WiringCWords.visits (itemVars (Model env)) nI v j nxt).length * m + 1 := by
  by_cases h : j < nI
  · by_cases hvj : itemVars (Model env) j == v
    · have hvis : WiringCWords.visits (itemVars (Model env)) nI v j nxt =
          j :: WiringCWords.visits (itemVars (Model env)) nI v (j + 1) nxt := by
        rw [WiringCWords.visits, dite_eq_left h, ite_eq_left_of hvj]
      rw [hvis, List.length_cons, Nat.succ_mul] at hB ⊢
      rw [walk, dite_eq_left h]
      dsimp only
      rw [ite_eq_left_of hvj]
      obtain ⟨tl1, e1, l1⟩ := hG t j c (by omega)
      rw [e1]
      obtain ⟨tl2, e2, l2⟩ := walk_grow nI item A m B hG v (j + 1) nxt (c + pow2 v)
        (Ops.add (acc : Model env) (top (H := Model env) (t ++ tl1)) : Model env) (t ++ tl1) (by omega)
      rw [e2]
      refine ⟨tl1 ++ tl2, by simp, ?_⟩
      rw [← List.append_assoc]
      omega
    · have hvis : WiringCWords.visits (itemVars (Model env)) nI v j nxt =
          WiringCWords.visits (itemVars (Model env)) nI v (j + 1) (WiringC.nextLevel v (itemVars (Model env) j) nxt) := by
        rw [WiringCWords.visits, dite_eq_left h, ite_eq_right_of_not hvj]
      rw [hvis] at hB ⊢
      rw [walk, dite_eq_left h]
      dsimp only
      rw [ite_eq_right_of_not hvj, nextLevel_same]
      exact walk_grow nI item A m B hG v (j + 1) _ c acc t hB
  · by_cases hlv : nxt < v
    · have hvis : WiringCWords.visits (itemVars (Model env)) nI v j nxt =
          WiringCWords.visits (itemVars (Model env)) nI nxt 0 nxt := by
        rw [WiringCWords.visits, dite_eq_right h, dite_eq_left hlv]
      rw [hvis] at hB ⊢
      rw [walk, dite_eq_right h, dite_eq_left hlv]
      exact walk_grow nI item A m B hG nxt 0 nxt c acc t hB
    · rw [walk, dite_eq_right h, dite_eq_right hlv, push_def]
      exact ⟨[acc], rfl, by simp; omega⟩
termination_by (v.toNat, (nI - j).toNat)
decreasing_by
  · exact Prod.Lex.right _ (sub_succ_lt h)
  · exact Prod.Lex.right _ (sub_succ_lt h)
  · exact Prod.Lex.left _ _ (UInt64.lt_iff_toNat_lt.1 hlv)

omit hrv in
/-- **The step weight leaves fewer than `max len 2 ^ 58 + 2 ^ 42` entries**, from a list below
`2 ^ 62`, for every word system `wordsOk` admits: the kernels add fewer than `2 ^ 40`, every item
at most `max len (2 ^ 58 + 2 ^ 40) + 2` (`blockWeight_grow`), and there are at most `1 + nB`
items (`WiringCWords.visits_length`). -/
theorem weightAt_grow (t : List F) (rv wv : UInt64) (ht : t.length < 2 ^ 62) :
    ∃ tl, weightAt (H := Model env) t rv wv = t ++ tl ∧ (t ++ tl).length ≤ max t.length (2 ^ 58) + 2 ^ 42 := by
  unfold weightAt
  dsimp only
  have hK : ∃ K : List F, kernels (H := Model env) t (6 + rv) = t ++ K ∧ K.length = wd env.w 1 := by
    unfold kernels
    rw [loopPush_eq]
    exact ⟨_, rfl, by simp [rd_toNat 1 1 rfl]⟩
  obtain ⟨K, eK, hKl⟩ := hK
  rw [eK]
  have hI : WiringCWords.LevelInv (itemVars (Model env)) (maxLevel (Model env)) 0 (maxLevel (Model env)) :=
    ⟨Nat.le_refl _, fun i hi => absurd hi (by simp)⟩
  have hvl := WiringCWords.visits_length (itemVars (Model env)) (1 + rd (Model env) 3) (maxLevel (Model env)) 0
    (maxLevel (Model env)) hI
  rw [nI_toNat hw] at hvl
  have h1 := hw.1
  have h3 := hw.2.1
  have hm : (WiringCWords.visits (itemVars (Model env)) (1 + rd (Model env) 3) (maxLevel (Model env)) 0
      (maxLevel (Model env))).length * 2 ≤ (1 + 2 ^ 40) * 2 := Nat.mul_le_mul_right 2 (by omega)
  obtain ⟨tl, e, l⟩ := walk_grow (1 + rd (Model env) 3)
    (fun t' j c => if j == 0 then Ops.push t' (flatWeight (H := Model env) t' (Ops.len (H := Model env) t) rv
        (12 + rv) wv (12 + rv + wv) c : Model env)
      else blockWeight (H := Model env) t' (Ops.len (H := Model env) t) rv (12 + rv) wv (12 + rv + wv) (j - 1) c)
    (2 ^ 58 + 2 ^ 40) 2 (2 ^ 63) (fun t' j c ht' => by
      split
      · rw [push_def]; exact ⟨[_], rfl, by simp; omega⟩
      · obtain ⟨tl, e, l⟩ := blockWeight_grow t' (Ops.len (H := Model env) t) rv (12 + rv) wv (12 + rv + wv)
          (j - 1) c ht'
        exact ⟨tl, e, by omega⟩)
    (maxLevel (Model env)) 0 (maxLevel (Model env)) 0 (WordRowsC.zero : Model env) (t ++ K)
    (by simp only [List.length_append]; omega)
  refine ⟨K ++ tl, ?_, ?_⟩
  · exact e.trans (List.append_assoc _ _ _)
  · rw [← List.append_assoc]
    simp only [List.length_append] at l ⊢
    omega

end items

end Dsig.Verifier.WordRowsCEvalW
