import Dsig.Verifier.WiringCWords

/-! # The compiled wiring weight and target are `WiringSpec`'s

`WiringC.evalAt` evaluates a slab key's wiring weight `W~(ρ)` (`tgt = false`) and target
(`tgt = true`) from the statement's words. At the model instance and for words `w` with
`WordsOk w` (checked by the receiver on the words) and `(decode w).ok` (what `validate_bounds`
and the placement require), with `μ = muOf` (`WiringCWords.muOf_eq`):

* `evalAt_target_eq`: the pushed target is `(decode w).target r`, `r` the first `μ`
  coordinates of the point;
* `evalAt_weight_eq`: the pushed weight is `(decode w).weightAt r ρ`, `ρ` the `bitVars`
  coordinates after them.

With `WiringSpec.weightAt_eq_mle` and `WiringSpec.target_eq` these say the code `dsig-slab`
runs computes the multilinear extension at `ρ` of the expanded constraint list's weights, and its
target.

The route: `walk_eq` says `walk` pushes the sum over the items it visits (`WiringCWords.visits`)
of each block's pushed value, and `sumVis_layout` with `WiringCWords.visits_plan` turns that
sum into the sum over `layoutFrom 0 W.plan`, the placed blocks. -/

namespace Dsig.Verifier.WiringCEval

open Dsig.Verifier.WiringC Dsig.Verifier.WiringCSound Dsig.Verifier.WiringSpec
open Dsig.Verifier.WiringCWords
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Compiler.UniformRowBlockSound (eqVec eqVec_add_pow sumTo_mul_right_local)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

variable {F : Type} [LawfulCommRing F]

/-- `acc` plus the values of the visited items `js` placed from cursor `c`. -/
def sumVis (vars : UInt64 → UInt64) (val : UInt64 → UInt64 → F) : UInt64 → List UInt64 → F
  | _, [] => zero
  | c, j :: js => add (val j c) (sumVis vars val (c + pow2 (vars j)) js)

section walk

variable {env : Env F}

/-- **`walk` pushes the sum of the blocks it visits.** For a block function whose pushed value at
item `j` and base `c` is `val j c` on any scratch list extending `t0` (appending at most `M`
entries), `walk` from level `v` and item `j` appends at most `M` per visited item plus one and
pushes `acc` plus the visited items' values, placed from cursor `c`. -/
theorem walk_eq (tgt : Bool) (mu n nI tb lo : UInt64) (t0 : List F) (val : UInt64 → UInt64 → F)
    (M L : Nat) (hL : L < 2 ^ 64)
    (hB : ∀ (pre : List F) (j c : UInt64), (t0 ++ pre).length + M ≤ L → j.toNat < nI.toNat →
      itemVars (Model env) j ≠ 255 →
      ∃ tl : List F, blockAt (H := Model env) tgt (t0 ++ pre) mu n tb j c = t0 ++ pre ++ tl ∧
        tl.length ≤ M ∧ (top (H := Model env) (t0 ++ pre ++ tl) : F) = val j c)
    (v j c : UInt64) (acc : F) (pre : List F) (hv : v.toNat < 255)
    (hlen : (t0 ++ pre).length + (visits (itemVars (Model env)) nI lo v j).length * M + 1 ≤ L) :
    ∃ tl : List F, walk (H := Model env) tgt mu n nI tb lo (t0 ++ pre) v j c acc = t0 ++ pre ++ tl ∧
      tl.length ≤ (visits (itemVars (Model env)) nI lo v j).length * M + 1 ∧
      (top (H := Model env) (t0 ++ pre ++ tl) : F) =
        add acc (sumVis (itemVars (Model env)) val c (visits (itemVars (Model env)) nI lo v j)) := by
  by_cases h : j < nI
  · by_cases hvj : itemVars (Model env) j == v
    · have hvis : visits (itemVars (Model env)) nI lo v j =
          j :: visits (itemVars (Model env)) nI lo v (j + 1) := by
        rw [visits, dif_pos h, ite_eq_left_of hvj]
      rw [hvis, List.length_cons] at hlen ⊢
      rw [walk, dif_pos h, ite_eq_left_of hvj]
      have hv255 : itemVars (Model env) j ≠ 255 := by
        rw [beq_iff_eq] at hvj; rw [hvj]; intro e; rw [e] at hv; exact absurd hv (by decide)
      obtain ⟨tl1, e1, l1, v1⟩ := hB pre j c (by rw [Nat.add_mul] at hlen; omega)
        (UInt64.lt_iff_toNat_lt.1 h) hv255
      have ea : t0 ++ pre ++ tl1 = t0 ++ (pre ++ tl1) := by simp
      rw [ea] at e1 v1
      rw [e1]
      dsimp only
      obtain ⟨tl2, e2, l2, v2⟩ := walk_eq tgt mu n nI tb lo t0 val M L hL hB v (j + 1) (c + pow2 v)
        (Ops.add (acc : Model env) (top (H := Model env) (t0 ++ (pre ++ tl1))) : Model env) (pre ++ tl1) hv
        (by simp only [List.length_append] at hlen ⊢; rw [Nat.add_mul] at hlen; omega)
      rw [e2]
      refine ⟨tl1 ++ tl2, by simp, ?_, ?_⟩
      · simp only [List.length_append]; rw [Nat.add_mul]; omega
      · rw [show t0 ++ pre ++ (tl1 ++ tl2) = t0 ++ (pre ++ tl1) ++ tl2 by simp, v2, add_def, v1]
        rw [beq_iff_eq] at hvj
        simp only [sumVis, hvj, add_assoc]
    · have hvis : visits (itemVars (Model env)) nI lo v j = visits (itemVars (Model env)) nI lo v (j + 1) := by
        rw [visits, dif_pos h, ite_eq_right_of_not hvj]
      rw [hvis] at hlen ⊢
      rw [walk, dif_pos h, ite_eq_right_of_not hvj]
      exact walk_eq tgt mu n nI tb lo t0 val M L hL hB v (j + 1) c acc pre hv hlen
  · by_cases hlv : lo < v
    · have hvis : visits (itemVars (Model env)) nI lo v j = visits (itemVars (Model env)) nI lo (v - 1) 0 := by
        rw [visits, dif_neg h, dif_pos hlv]
      rw [hvis] at hlen ⊢
      rw [walk, dif_neg h, dif_pos hlv]
      exact walk_eq tgt mu n nI tb lo t0 val M L hL hB (v - 1) 0 c acc pre
        (by rw [pred_toNat hlv]; omega) hlen
    · have hvis : visits (itemVars (Model env)) nI lo v j = [] := by
        rw [visits, dif_neg h, dif_neg hlv]
      rw [hvis] at hlen ⊢
      rw [walk, dif_neg h, dif_neg hlv, push_def]
      refine ⟨[acc], rfl, by simp, ?_⟩
      rw [top_append _ _ (by simp only [List.length_nil, Nat.zero_mul, Nat.add_zero] at hlen; omega)]
      simp only [sumVis, add_zero]
termination_by (v.toNat, (nI - j).toNat)
decreasing_by
  · exact Prod.Lex.right _ (sub_succ_lt h)
  · exact Prod.Lex.right _ (sub_succ_lt h)
  · exact Prod.Lex.left _ _ (pred_lt hlv)

end walk

/-! ## Placed sums along the visit order -/

theorem sumVis_layout (W : Wiring) (vars : UInt64 → UInt64) (val : UInt64 → UInt64 → F)
    (g : Placed → F) :
    ∀ (js : List UInt64) (c : UInt64),
      (∀ j ∈ js, ∃ it, itemAt W j.toNat = some it ∧ (vars j).toNat = it.vars ∧ it.vars < 64 ∧
        ∀ c' : UInt64, val j c' = g ⟨it.kind, it.bVars, it.kVars, c'.toNat⟩) →
      c.toNat + sizeSum (js.filterMap fun j => itemAt W j.toNat) < 2 ^ 64 →
      sumVis vars val c js =
        sumList ((layoutFrom c.toNat (js.filterMap fun j => itemAt W j.toNat)).map g)
  | [], _, _, _ => rfl
  | j :: js, c, hjs, hc => by
    obtain ⟨it, hit, hv, h64, hval⟩ := hjs j (List.mem_cons_self ..)
    simp only [List.filterMap_cons, hit] at hc ⊢
    simp only [sizeSum] at hc
    have hp : (c + pow2 (vars j)).toNat = c.toNat + 2 ^ it.vars := by
      rw [u_add (by rw [pow2_toNat _ (by omega), hv]; omega), pow2_toNat _ (by omega), hv]
    simp only [sumVis, layoutFrom, List.map_cons, sumList, hval]
    rw [sumVis_layout W vars val g js _ (fun j' hj' => hjs j' (List.mem_cons_of_mem _ hj'))
      (by rw [hp]; unfold Item.vars at hc ⊢; omega), hp]

/-! ## The point's coordinates -/

section point

variable {env : Env F}

theorem sumIf_eq (n : UInt64) (p : UInt64 → Bool) (f : UInt64 → Model env) :
    (sumIf n p f : Model env) =
      sumTo (fun k => if p (UInt64.ofNat k) then (f (UInt64.ofNat k) : F) else (zero : F)) n.toNat := by
  unfold sumIf
  rw [loop_eq]
  suffices h : ∀ m, (List.range m).foldl (fun a k => if p (UInt64.ofNat k) then
      (Ops.add a (f (UInt64.ofNat k)) : Model env) else a) (WiringC.zero : Model env) =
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

/-- `bit` reads bit `u` of `x`, zero past bit 63. -/
theorem bit_eq' (x : UInt64) (k : Nat) (hk : k < 2 ^ 64) : bit x (UInt64.ofNat k) = x.toNat.testBit k := by
  by_cases h : k < 64
  · exact bit_eq x k h
  · have hk' : (UInt64.ofNat k).toNat = k := u_ofNat hk
    have h1 : bit x (UInt64.ofNat k) = false := by
      have hn : ¬ (UInt64.ofNat k < 64) := by
        intro h'; have := UInt64.lt_iff_toNat_lt.1 h'
        rw [hk'] at this; simp only [UInt64.reduceToNat] at this; omega
      unfold bit
      simp [hn]
    rw [h1, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem bitsAt_eq (v len : UInt64) :
    (bitsAt v len : Model env) = bitsSum (vec env.x 0 6) v.toNat len.toNat := by
  unfold bitsAt bitsSum
  rw [sumIf_eq]
  apply sumTo_congr
  intro b hb
  have hb64 : b < 2 ^ 64 := Nat.lt_trans hb len.toNat_lt
  rw [bit_eq' _ _ hb64, eq_def, u_ofNat hb64]

/-- `hi_scale` at base `c` of a block of `bV + kV` variables. -/
theorem hi_eq (mu bV kV c : UInt64) (hv : bV.toNat + kV.toNat ≤ mu.toNat) (h64 : bV.toNat + kV.toNat < 64) :
    (Ops.eq (bV + kV) (mu - (bV + kV)) (c >>> (bV + kV)) : Model env) =
      eqVec ((vec env.x 0 mu).drop (bV.toNat + kV.toNat)) (c.toNat / 2 ^ (bV.toNat + kV.toNat)) := by
  have hs : (bV + kV).toNat = bV.toNat + kV.toNat := u_add (by omega)
  rw [eq_def, ← hs, vec_drop _ _ _ _ (by rw [hs]; exact hv), UInt64.zero_add, u_shr _ _ (by rw [hs]; exact h64)]

theorem rk_eq (mu bV kV : UInt64) (hv : bV.toNat + kV.toNat ≤ mu.toNat) :
    ((vec env.x 0 mu).drop bV.toNat).take kV.toNat = vec env.x bV kV := by
  rw [vec_drop _ _ _ _ (by omega), UInt64.zero_add, vec_take _ _ _ _ (by rw [u_sub (by omega)]; omega)]

theorem rb_eq (mu bV : UInt64) (hv : bV.toNat ≤ mu.toNat) : (vec env.x 0 mu).take bV.toNat = vec env.x 0 bV :=
  vec_take _ _ _ _ hv

end point

/-! ## Records -/

theorem sumIdx_rangeMap {α : Type} (n : Nat) (f : Nat → α) (G : Nat → α → F) :
    sumIdx ((List.range n).map f) G = sumTo (fun k => G k (f k)) n := by
  rw [sumIdx_map, sumIdx_range]

theorem bne_zero (x : UInt64) : (x != 0) = decide (x.toNat ≠ 0) := by
  rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_iff, ne_eq, ne_eq, ← UInt64.toNat_inj]; rfl

section records

variable {env : Env F}

theorem rdk (o c e : UInt64) (oN : Nat) (ho : o.toNat = oN) (k : Nat) (hk : k < 2 ^ 64)
    (hb : oN + c.toNat * k + e.toNat < 2 ^ 64) :
    (rd (Model env) (o + c * UInt64.ofNat k + e)).toNat = wd env.w (oN + c.toNat * k + e.toNat) :=
  rd_toNat _ _ (lin o _ c e oN k ho (u_ofNat hk) hb)

theorem rdk0 (o c : UInt64) (oN : Nat) (ho : o.toNat = oN) (k : Nat) (hk : k < 2 ^ 64)
    (hb : oN + c.toNat * k < 2 ^ 64) :
    (rd (Model env) (o + c * UInt64.ofNat k)).toNat = wd env.w (oN + c.toNat * k) := by
  have h := rdk (env := env) o c 0 oN ho k hk (by simp only [UInt64.reduceToNat]; omega)
  simp only [UInt64.add_zero, UInt64.reduceToNat, Nat.add_zero] at h
  exact h

end records

section lists

variable {env : Env F} (hw : WordsOk env.w)
include hw

omit [LawfulCommRing F] in
theorem k_lt (i : Nat) (hi : i < 9) (k : Nat) (hk : k < cntN env.w i) : k < 2 ^ 32 :=
  Nat.lt_trans hk (cnt_lt hw i hi)

theorem listAt_t1 (t : List F) (tb wb n bV kV : UInt64) (rb : List F) :
    (listAt (H := Model env) true t tb wb n 1 bV kV : F) =
      (decode env.w).targetContrib .legacyFixed (vec env.x bV kV) rb := by
  unfold listAt
  simp only [show ((1 : UInt64) == 0) = false from rfl, show ((1 : UInt64) == 1) = true from rfl,
    ite_true, Bool.false_eq_true, ite_false]
  rw [sumIf_eq, cnt_toNat 1 (by decide)]
  simp only [UInt64.reduceToNat, Wiring.targetContrib]
  rw [show (decode env.w).fixed = (List.range (cntN env.w 1)).map fun k =>
      (wd env.w (oFxN env.w + 2 * k), decide (wd env.w (oFxN env.w + 2 * k + 1) ≠ 0)) from rfl,
    sumIdx_rangeMap]
  apply sumTo_congr
  intro k hk
  have hk' := k_lt hw 1 (by decide) k hk
  have hb := oSt_lt hw
  have h1 := rdk (env := env) (oFx (Model env)) 2 1 _ (oFx_toNat hw) k (by omega)
    (by simp only [UInt64.reduceToNat]; unfold oStN oSfN oScN oFwN oWcN at hb; omega)
  simp only [UInt64.reduceToNat] at h1
  rw [bne_zero, h1, eq_def, u_ofNat (by omega)]

theorem listAt_t3 (t : List F) (tb wb n bV kV : UInt64) :
    (listAt (H := Model env) true t tb wb n 3 bV kV : F) =
      (decode env.w).targetContrib .fixedWords (vec env.x bV kV) (vec env.x 0 6) := by
  unfold listAt
  simp only [show ((3 : UInt64) == 0) = false from rfl, show ((3 : UInt64) == 1) = false from rfl,
    show ((3 : UInt64) == 2) = false from rfl, show ((3 : UInt64) == 3) = true from rfl,
    ite_true, Bool.false_eq_true, ite_false]
  rw [sum_eq, cnt_toNat 3 (by decide)]
  simp only [UInt64.reduceToNat, Wiring.targetContrib]
  rw [show (decode env.w).fixedWords = (List.range (cntN env.w 3)).map fun k =>
      (wd env.w (oFwN env.w + 2 * k), wd env.w (oFwN env.w + 2 * k + 1)) from rfl, sumIdx_rangeMap]
  apply sumTo_congr
  intro k hk
  have hk' := k_lt hw 3 (by decide) k hk
  have hb := oSt_lt hw
  have h1 := rdk (env := env) (oFw (Model env)) 2 1 _ (oFw_toNat hw) k (by omega)
    (by simp only [UInt64.reduceToNat]; unfold oStN oSfN oScN at hb; omega)
  simp only [UInt64.reduceToNat] at h1
  rw [mul_def, bitsAt_eq, h1, eq_def, u_ofNat (by omega)]
  rfl

theorem listAt_t5 (t : List F) (tb wb n bV kV : UInt64) :
    (listAt (H := Model env) true t tb wb n 5 bV kV : F) =
      (decode env.w).targetContrib .subwordFixed (vec env.x bV kV) (vec env.x 0 6) := by
  unfold listAt
  simp only [show ((5 : UInt64) == 0) = false from rfl, show ((5 : UInt64) == 1) = false from rfl,
    show ((5 : UInt64) == 2) = false from rfl, show ((5 : UInt64) == 3) = false from rfl,
    show ((5 : UInt64) == 4) = false from rfl, ite_true, Bool.false_eq_true, ite_false]
  rw [sum_eq, cnt_toNat 5 (by decide)]
  simp only [UInt64.reduceToNat, Wiring.targetContrib]
  rw [show (decode env.w).subwordFixed = (List.range (cntN env.w 5)).map fun k =>
      (wd env.w (oSfN env.w + 3 * k), wd env.w (oSfN env.w + 3 * k + 1), wd env.w (oSfN env.w + 3 * k + 2))
      from rfl, sumIdx_rangeMap]
  apply sumTo_congr
  intro k hk
  have hk' := k_lt hw 5 (by decide) k hk
  have hb := oSt_lt hw
  have h1 := rdk (env := env) (oSf (Model env)) 3 1 _ (oSf_toNat hw) k (by omega)
    (by simp only [UInt64.reduceToNat]; unfold oStN at hb; omega)
  have h2 := rdk (env := env) (oSf (Model env)) 3 2 _ (oSf_toNat hw) k (by omega)
    (by simp only [UInt64.reduceToNat]; unfold oStN at hb; omega)
  simp only [UInt64.reduceToNat] at h1 h2
  rw [mul_def, bitsAt_eq, h1, h2, eq_def, u_ofNat (by omega)]

end lists

/-! ## One block's target -/

theorem bVars_word (W : Wiring) (j : Nat) (it : Item) (h : itemAt W j = some it) (h1 : 2 ≤ j) (h2 : j < 6) :
    it.bVars = 6 := by
  unfold itemAt at h
  rw [ite_eq_left_of h2] at h
  split at h
  · exact absurd h (by simp)
  · simp only [Option.some.injEq] at h; subst h; simp only [ite_eq_right_of_not (show ¬ j < 2 by omega)]

/-- The placed block of item `it` at base `c`. -/
def placedAt (it : Item) (c : UInt64) : Placed := ⟨it.kind, it.bVars, it.kVars, c.toNat⟩

section blocks

variable {env : Env F} (hw : WordsOk env.w)
include hw

/-- The value `blockAt` pushes for the target is the placed block's share of the target. -/
theorem blockAt_target (t : List F) (mu n tb j c : UInt64) (hj : j.toNat < nItemsW (decode env.w))
    (it : Item) (hit : itemAt (decode env.w) j.toNat = some it) (hmu : it.vars ≤ mu.toNat)
    (h64 : it.vars < 64) :
    blockAt (H := Model env) true t mu n tb j c =
      t ++ [mul ((placedAt it c).hiScale (vec env.x 0 mu))
        ((decode env.w).targetContrib it.kind ((placedAt it c).rk (vec env.x 0 mu))
          ((placedAt it c).rb (vec env.x 0 mu)))] := by
  obtain ⟨eb, ek⟩ := itemBK_toNat hw j hj it hit
  have hv : (itemB (Model env) j).toNat + (itemK (Model env) j).toNat ≤ mu.toNat := by
    rw [eb, ek]; exact hmu
  have hv64 : (itemB (Model env) j).toNat + (itemK (Model env) j).toNat < 64 := by
    rw [eb, ek]; exact h64
  have hhi := hi_eq (env := env) mu (itemB (Model env) j) (itemK (Model env) j) c hv hv64
  have hrk := rk_eq (env := env) mu (itemB (Model env) j) (itemK (Model env) j) hv
  have hP : (placedAt it c).hiScale (vec env.x 0 mu) =
      eqVec ((vec env.x 0 mu).drop ((itemB (Model env) j).toNat + (itemK (Model env) j).toNat))
        (c.toNat / 2 ^ ((itemB (Model env) j).toNat + (itemK (Model env) j).toNat)) := by
    rw [eb, ek]; rfl
  have hPk : (placedAt it c).rk (vec env.x 0 mu) = vec env.x (itemB (Model env) j) (itemK (Model env) j) := by
    rw [← hrk, eb, ek]; rfl
  rw [hPk, hP]
  unfold blockAt
  dsimp only
  obtain ⟨-, -, -, -, -, -, l6, l7, -⟩ := decode_len env.w
  rcases itemAt_kind _ _ it hit with ⟨h1, hk⟩ | ⟨h1, h2, hk⟩ | ⟨h1, h2, hk⟩ | ⟨h1, hk⟩
  · rw [ite_eq_left_of ((ult j 6 6 rfl).2 h1), push_def, mul_def, hhi, hk]
    have hrb : (placedAt it c).rb (vec env.x 0 mu) = vec env.x 0 (itemB (Model env) j) := by
      rw [← rb_eq (env := env) mu (itemB (Model env) j) (by omega), eb]; rfl
    rw [hrb]
    rcases (by omega : j.toNat = 0 ∨ j.toNat = 1 ∨ j.toNat = 2 ∨ j.toNat = 3 ∨ j.toNat = 4 ∨ j.toNat = 5)
      with e | e | e | e | e | e
    · have ej : j = 0 := UInt64.toNat_inj.mp (by rw [e]; rfl)
      subst ej
      have hl : (listAt (H := Model env) true t tb mu n 0 (itemB (Model env) 0) (itemK (Model env) 0) : F) =
          (zero : F) := by unfold listAt; simp only [show ((0 : UInt64) == 0) = true from rfl, ite_true]; rfl
      rw [hl]; rfl
    · have ej : j = 1 := UInt64.toNat_inj.mp (by rw [e]; rfl)
      subst ej
      rw [listAt_t1 hw]; rfl
    · have ej : j = 2 := UInt64.toNat_inj.mp (by rw [e]; rfl)
      subst ej
      have hl : (listAt (H := Model env) true t tb mu n 2 (itemB (Model env) 2) (itemK (Model env) 2) : F) =
          (zero : F) := by
        unfold listAt
        simp only [show ((2 : UInt64) == 0) = false from rfl, show ((2 : UInt64) == 1) = false from rfl,
          show ((2 : UInt64) == 2) = true from rfl, ite_true, Bool.false_eq_true, ite_false]; rfl
      rw [hl]; rfl
    · have ej : j = 3 := UInt64.toNat_inj.mp (by rw [e]; rfl)
      subst ej
      have hb6 : itemB (Model env) 3 = 6 := UInt64.toNat_inj.mp (by rw [eb, bVars_word _ _ it hit (by decide) (by decide)]; rfl)
      rw [listAt_t3 hw, hb6]; rfl
    · have ej : j = 4 := UInt64.toNat_inj.mp (by rw [e]; rfl)
      subst ej
      have hl : (listAt (H := Model env) true t tb mu n 4 (itemB (Model env) 4) (itemK (Model env) 4) : F) =
          (zero : F) := by
        unfold listAt
        simp only [show ((4 : UInt64) == 0) = false from rfl, show ((4 : UInt64) == 1) = false from rfl,
          show ((4 : UInt64) == 2) = false from rfl, show ((4 : UInt64) == 3) = false from rfl,
          show ((4 : UInt64) == 4) = true from rfl, ite_true, Bool.false_eq_true, ite_false]; rfl
      rw [hl]; rfl
    · have ej : j = 5 := UInt64.toNat_inj.mp (by rw [e]; rfl)
      subst ej
      have hb6 : itemB (Model env) 5 = 6 := UInt64.toNat_inj.mp (by rw [eb, bVars_word _ _ it hit (by decide) (by decide)]; rfl)
      rw [listAt_t5 hw, hb6]; rfl
  · have n1 : ¬ j < 6 := fun h => by have := (ult j 6 6 rfl).1 h; omega
    have p2 : j < 6 + cnt (Model env) 6 := (ult _ _ _ (e6_toNat hw)).2 (by rw [l6] at h2; omega)
    rw [ite_eq_right_of_not n1, ite_eq_left_of p2, ite_eq_left_of rfl, push_def, hk]
    simp only [Wiring.targetContrib, mul_zero]; rfl
  · have n1 : ¬ j < 6 := fun h => by have := (ult j 6 6 rfl).1 h; omega
    have n2 : ¬ j < 6 + cnt (Model env) 6 := fun h => by
      have := (ult _ _ _ (e6_toNat hw)).1 h; rw [l6] at h1; omega
    have p3 : j < 6 + cnt (Model env) 6 + cnt (Model env) 7 :=
      (ult _ _ _ (e7_toNat hw)).2 (by rw [l6] at h1 h2; rw [l7] at h2; omega)
    rw [ite_eq_right_of_not n1, ite_eq_right_of_not n2, ite_eq_left_of p3, ite_eq_left_of rfl, push_def, hk]
    simp only [Wiring.targetContrib, mul_zero]; rfl
  · rw [l6, l7] at h1 hk
    have hjn := hj
    rw [nItems_decode] at hjn
    have n1 : ¬ j < 6 := fun h => by have := (ult j 6 6 rfl).1 h; omega
    have n2 : ¬ j < 6 + cnt (Model env) 6 := fun h => by have := (ult _ _ _ (e6_toNat hw)).1 h; omega
    have n3 : ¬ j < 6 + cnt (Model env) 6 + cnt (Model env) 7 := fun h => by
      have := (ult _ _ _ (e7_toNat hw)).1 h; omega
    rw [ite_eq_right_of_not n1, ite_eq_right_of_not n2, ite_eq_right_of_not n3]
    rw [ite_eq_left_of rfl, push_def, mul_def, hhi, hk]
    generalize hi : j.toNat - 6 - cntN env.w 6 - cntN env.w 7 = i at hk
    have hi8 : i < cntN env.w 8 := by omega
    have hjs : (j - 6 - cnt (Model env) 6 - cnt (Model env) 7).toNat = i := by
      have c6 := cnt_toNat (env := env) 6 (by decide); have c7 := cnt_toNat (env := env) 7 (by decide)
      simp only [UInt64.reduceToNat] at c6 c7
      have hj6 : (j - 6).toNat = j.toNat - 6 := u_sub (by simp only [UInt64.reduceToNat]; omega)
      rw [u_sub (by rw [u_sub (by rw [hj6, c6]; omega), hj6, c6, c7]; omega),
        u_sub (by rw [hj6, c6]; omega), hj6, c6, c7, hi]
    have hb := oSt_lt hw
    have hsl := hw.2.2.2 i hi8
    have ho := lin (oSl (Model env)) _ 4 0 _ i (oSl_toNat hw) hjs (by simp only [UInt64.reduceToNat]; unfold oSlN oSzN; omega)
    simp only [UInt64.reduceToNat, Nat.add_zero, UInt64.add_zero] at ho
    have r2 : (rd (Model env) (oSl (Model env) + 4 * (j - 6 - cnt (Model env) 6 - cnt (Model env) 7) + 2)).toNat =
        wd env.w (oSlN env.w + 4 * i + 2) :=
      rd_toNat _ _ (by rw [u_add (by rw [ho]; simp only [UInt64.reduceToNat]; unfold oSlN oSzN; omega), ho]; rfl)
    have r3 : (rd (Model env) (oSl (Model env) + 4 * (j - 6 - cnt (Model env) 6 - cnt (Model env) 7) + 3)).toNat =
        wd env.w (oSlN env.w + 4 * i + 3) :=
      rd_toNat _ _ (by rw [u_add (by rw [ho]; simp only [UInt64.reduceToNat]; unfold oSlN oSzN; omega), ho]; rfl)
    have hb6 : itemB (Model env) j = 6 := UInt64.toNat_inj.mp (by
      rw [eb]
      rw [itemAt_eq _ _ hj] at hit
      split at hit
      · simp only [Option.some.injEq] at hit; subst hit
        simp only [widthOf, l6, l7, ite_eq_right_of_not (show ¬ j.toNat < 2 by omega),
          ite_eq_right_of_not (show ¬ j.toNat < 6 by omega), ite_eq_right_of_not (show ¬ j.toNat - 6 < cntN env.w 6 by omega),
          ite_eq_right_of_not (show ¬ j.toNat - 6 - cntN env.w 6 < cntN env.w 7 by omega)]
        rfl
      · exact absurd hit (by simp))
    have hrb : (placedAt it c).rb (vec env.x 0 mu) = vec env.x 0 6 := by
      rw [← hb6, ← rb_eq (env := env) mu (itemB (Model env) j) (by omega), eb]; rfl
    rw [hrb, sum_eq, r2]
    simp only [Wiring.targetContrib, decode_sl env.w i hi8]
    rw [sumIdx_rangeMap]
    refine congrArg (fun x => t ++ [x]) (congrArg (mul _) ?_)
    apply sumTo_congr
    intro k hk
    have hk64 : k < 2 ^ 64 := by omega
    have r4 : (rd (Model env) (rd (Model env) (oSl (Model env) + 4 * (j - 6 - cnt (Model env) 6 -
        cnt (Model env) 7) + 3) + UInt64.ofNat k)).toNat = wd env.w (wd env.w (oSlN env.w + 4 * i + 3) + k) :=
      rd_toNat _ _ (by rw [u_add (by rw [r3, u_ofNat hk64]; omega), r3, u_ofNat hk64])
    rw [mul_def, eq_def, bitsAt_eq, r4, u_ofNat hk64, hb6]; rfl

end blocks

/-! ## The target -/

theorem visits_length (vars : UInt64 → UInt64) (nI lo v j : UInt64) :
    (visits vars nI lo v j).length ≤ nI.toNat := by
  have hnd : ((visits vars nI lo v j).map UInt64.toNat).Nodup := by
    refine (visits_pairwise vars nI lo v j).map _ (fun a b hab e => ?_)
    have := UInt64.toNat_inj.mp e; subst this; unfold VisitLt at hab; omega
  have hsub : (visits vars nI lo v j).map UInt64.toNat ⊆ List.range nI.toNat := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    exact List.mem_range.mpr ((mem_visits vars nI lo v j x).mp hx).1
  have := hnd.length_le_of_subset hsub
  simpa using this

theorem pow_le_sizeSum : ∀ (l : List Item) (it : Item), it ∈ l → 2 ^ it.vars ≤ sizeSum l
  | [], _, h => absurd h (by simp)
  | a :: l, it, h => by
    simp only [sizeSum]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (pow_le_sizeSum l it h) (Nat.le_add_left _ _)

section target

variable {env : Env F} (hw : WordsOk env.w) (hok : (decode env.w).ok)
include hw hok

/-- Facts of a visited block in the compact mode: its item, its variables below 63 and at most `μ`. -/
theorem visited_item (hnl : (decode env.w).legacyFlat = false) (j : UInt64)
    (hj : j.toNat < (nItems (Model env)).toNat) (hv : itemVars (Model env) j ≠ 255) :
    ∃ it, itemAt (decode env.w) j.toNat = some it ∧ (itemVars (Model env) j).toNat = it.vars ∧
      it.vars ≤ 62 ∧ it.vars ≤ (decode env.w).mu := by
  rw [nItems_toNat hw] at hj
  cases h : itemAt (decode env.w) j.toNat with
  | none => exact absurd (vars_of_none hw j hj h) hv
  | some it =>
    obtain ⟨e1, e2⟩ := vars_of_some hw hok hnl j hj it h
    refine ⟨it, rfl, e1, e2, ?_⟩
    have hmem : it ∈ (decode env.w).plan := by
      rw [plan_mergeSort _ hnl]
      exact (List.mergeSort_perm _ _).mem_iff.mpr (by
        rw [items_eq, List.mem_filterMap]; exact ⟨j.toNat, List.mem_range.mpr hj, h⟩)
    have h1 := pow_le_sizeSum _ it hmem
    have h2 := (plan_facts _ hok).2.1
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_trans h1 h2)

theorem maxv_le (hnl : (decode env.w).legacyFlat = false) :
    (maxFrom (Model env) (nItems (Model env)) 0 0).toNat ≤ 62 :=
  maxFrom_le _ 0 0 62 (by decide) (fun k _ hk hv => by
    obtain ⟨it, -, e, h62, -⟩ := visited_item hw hok hnl k hk hv; omega)

/-- **The compact mode's walk is the sum over the placed blocks**, for any block function whose
pushed value at item `j` and base `c` is `g` of the placed block. -/
theorem walk_place (hnl : (decode env.w).legacyFlat = false) (tgt : Bool) (mu n tb : UInt64)
    (hmu : mu.toNat = (decode env.w).mu) (t0 : List F) (g : Placed → F) (M : Nat)
    (hL : t0.length + (2 ^ 16 + 6) * M + 1 ≤ 2 ^ 61)
    (hB : ∀ (pre : List F) (j c : UInt64), (t0 ++ pre).length + M ≤ 2 ^ 61 →
      j.toNat < nItemsW (decode env.w) → ∀ it, itemAt (decode env.w) j.toNat = some it →
      it.vars ≤ 62 → it.vars ≤ mu.toNat →
      ∃ tl : List F, blockAt (H := Model env) tgt (t0 ++ pre) mu n tb j c = t0 ++ pre ++ tl ∧
        tl.length ≤ M ∧ (top (H := Model env) (t0 ++ pre ++ tl) : F) = g (placedAt it c)) :
    ∃ tl : List F, walk (H := Model env) tgt mu n (nItems (Model env)) tb
        (minFrom (Model env) (nItems (Model env)) 0 255) t0 (maxFrom (Model env) (nItems (Model env)) 0 0)
        0 0 (CommRingOps.zero : F) = t0 ++ tl ∧ tl.length ≤ (2 ^ 16 + 6) * M + 1 ∧
      (top (H := Model env) (t0 ++ tl) : F) = sumList ((layoutFrom 0 (decode env.w).plan).map g) := by
  let val : UInt64 → UInt64 → F := fun j c => match itemAt (decode env.w) j.toNat with
    | some it => g (placedAt it c) | none => zero
  have hN := nItems_toNat hw
  have hnI : nItemsW (decode env.w) < 2 ^ 16 + 6 := by
    rw [nItems_decode]; have := hw.2.2.1; omega
  have hlenV := visits_length (itemVars (Model env)) (nItems (Model env))
    (minFrom (Model env) (nItems (Model env)) 0 255) (maxFrom (Model env) (nItems (Model env)) 0 0) 0
  have hW := walk_eq (env := env) tgt mu n (nItems (Model env)) tb (minFrom (Model env) (nItems (Model env)) 0 255)
    t0 val M (2 ^ 61) (by decide)
    (fun pre j c hl hj hv => by
      obtain ⟨it, hit, -, h62, hmu'⟩ := visited_item hw hok hnl j hj hv
      obtain ⟨tl, e1, e2, e3⟩ := hB pre j c hl (by rw [← hN]; exact hj) it hit h62 (by omega)
      refine ⟨tl, e1, e2, ?_⟩
      rw [e3]; simp only [val, hit])
    (maxFrom (Model env) (nItems (Model env)) 0 0) 0 0 (CommRingOps.zero : F) []
    (by have := maxv_le hw hok hnl; omega)
    (by rw [List.append_nil]
        have : (visits (itemVars (Model env)) (nItems (Model env)) (minFrom (Model env) (nItems (Model env)) 0 255)
          (maxFrom (Model env) (nItems (Model env)) 0 0) 0).length * M ≤ (2 ^ 16 + 6) * M :=
          Nat.mul_le_mul_right _ (by omega)
        omega)
  simp only [List.append_nil] at hW
  obtain ⟨tl, e1, e2, e3⟩ := hW
  refine ⟨tl, e1, Nat.le_trans e2 (by
    have : (visits (itemVars (Model env)) (nItems (Model env)) (minFrom (Model env) (nItems (Model env)) 0 255)
      (maxFrom (Model env) (nItems (Model env)) 0 0) 0).length * M ≤ (2 ^ 16 + 6) * M :=
      Nat.mul_le_mul_right _ (by omega)
    omega), ?_⟩
  rw [e3, zero_add, sumVis_layout (decode env.w) _ val g _ 0 ?_ ?_, visits_plan hw hok hnl]
  · rfl
  · intro j hj
    rw [mem_visits] at hj
    have hmax := maxv_le hw hok hnl
    have hv : itemVars (Model env) j ≠ 255 := fun e => by rw [e] at hj; simp only [UInt64.reduceToNat] at hj; omega
    obtain ⟨it, hit, e, h62, -⟩ := visited_item hw hok hnl j hj.1 hv
    exact ⟨it, hit, e, by omega, fun c' => by simp only [val, hit]; rfl⟩
  · rw [visits_plan hw hok hnl]
    rcases hok.2.2.2.2.2.2.2.2.2.2 with h | ⟨-, hS⟩
    · rw [hnl] at h; exact absurd h (by decide)
    · simp only [UInt64.toNat_zero]; omega

theorem mu_toNat : (muOf (Model env)).toNat = (decode env.w).mu := by
  obtain ⟨e, h⟩ := muOf_eq hw hok; rw [e, u_ofNat (by omega)]

omit hw hok in
/-- The legacy mode's one block: `hi_scale = 1`, `r_k = r`. -/
theorem legacy_place (hl : (decode env.w).legacyFlat = true) (r : List F) (hr : r.length = (decode env.w).mu)
    (g : Kind → List F → List F → F) :
    sumList ((decode env.w).place.1.map fun P => mul (P.hiScale r) (g P.kind (P.rk r) (P.rb r))) =
      g .flat r [] := by
  have hmu : (decode env.w).mu = ceilLog2 ((decode env.w).equal.length + (decode env.w).fixed.length) := by
    unfold Wiring.mu; rw [hl]; rfl
  simp only [Wiring.place, Wiring.plan, hl, ite_true, layoutFrom, List.map_cons, List.map_nil, sumList]
  simp only [Placed.hiScale, Placed.rk, Placed.rb, Placed.vars, Nat.zero_add, List.drop_zero, List.take_zero]
  rw [← hmu, ← hr, List.drop_length, List.take_length, Nat.zero_div]
  show add (mul (one : F) _) (zero : F) = _
  rw [one_mul, add_zero]

/-- **The compiled target is the wiring's target.** For a scratch list below `2 ^ 59` entries,
`evalAt` with `tgt = true` at `μ = muOf` appends at most `2 ^ 17` entries and pushes
`(decode w).target r`, `r` the first `μ` coordinates of the point. Hypotheses: `WordsOk` (the
receiver checks it on the words) and `(decode w).ok` (`validate_bounds` and the placement). -/
theorem evalAt_target_eq (t : List F) (n : UInt64) (ht : t.length < 2 ^ 59) :
    ∃ tail : List F, evalAt (H := Model env) true t (muOf (Model env)) n = t ++ tail ∧
      tail.length ≤ 2 ^ 17 ∧
      (top (H := Model env) (t ++ tail) : F) = (decode env.w).target (vec env.x 0 (muOf (Model env))) := by
  have hmu := mu_toNat hw hok
  generalize muOf (Model env) = mu at hmu ⊢
  unfold evalAt
  rw [legacyFlat_eq]
  cases hnl : (decode env.w).legacyFlat
  · simp only [Bool.false_eq_true, ite_false, Bool.not_true, Bool.and_false]
    obtain ⟨tl, e1, e2, e3⟩ := walk_place hw hok hnl true mu n (Ops.len (H := Model env) t) hmu t
      (fun P => mul (P.hiScale (vec env.x 0 mu))
        ((decode env.w).targetContrib P.kind (P.rk (vec env.x 0 mu)) (P.rb (vec env.x 0 mu)))) 1 (by omega)
      (fun pre j c hl hj it hit h62 hm => ⟨_, blockAt_target hw (t ++ pre) mu n _ j c hj it hit hm (by omega),
        by simp, top_append _ _ (by omega)⟩)
    exact ⟨tl, e1, by omega, e3⟩
  · simp only [ite_true]
    refine ⟨_, push_def _ _, by simp, ?_⟩
    rw [top_append _ _ (by omega)]
    unfold Wiring.target
    rw [legacy_place hnl _ (by rw [vec_length, hmu]) (fun K rk rb => (decode env.w).targetContrib K rk rb)]
    simp only [Wiring.targetContrib]
    rw [show (decode env.w).fixed = (List.range (cntN env.w 1)).map fun k =>
        (wd env.w (oFxN env.w + 2 * k), decide (wd env.w (oFxN env.w + 2 * k + 1) ≠ 0)) from rfl,
      sumIdx_rangeMap, sumIf_eq, cnt_toNat 1 (by decide)]
    simp only [UInt64.reduceToNat]
    apply sumTo_congr
    intro k hk
    have hk' := k_lt hw 1 (by decide) k hk
    have h0 := cnt_lt hw 0 (by decide)
    have hb := oSt_lt hw
    have h1 := rdk (env := env) (oFx (Model env)) 2 1 _ (oFx_toNat hw) k (by omega)
      (by simp only [UInt64.reduceToNat]; unfold oStN oSfN oScN oFwN oWcN at hb; omega)
    simp only [UInt64.reduceToNat] at h1
    have c0 := cnt_toNat (env := env) 0 (by decide); simp only [UInt64.reduceToNat] at c0
    have hidx : (cnt (Model env) 0 + UInt64.ofNat k).toNat = cntN env.w 0 + k := by
      rw [u_add (by rw [c0, u_ofNat (by omega)]; omega), c0, u_ofNat (by omega)]
    obtain ⟨e0, -⟩ := decode_len env.w
    rw [bne_zero, h1, eq_def, hidx, e0]

end target

/-! ## The run table -/

/-- Entry `A` of the run table at offset `off` and bit `b`: the part of the run `0 .. b` from
`off` inside its word. -/
def tabA (r6 p6 : List F) (off b : Nat) : F :=
  sumTo (fun b' => if off + b' < 64 then mul (eqVec r6 b') (eqVec p6 (off + b')) else zero) (b + 1)

/-- Entry `C`: the part of the run past its word. -/
def tabC (r6 p6 : List F) (off b : Nat) : F :=
  sumTo (fun b' => if off + b' < 64 then zero else mul (eqVec r6 b') (eqVec p6 (off + b'))) (b + 1)

def tableList (r6 p6 : List F) (k : Nat) : List F :=
  (List.range k).flatMap fun i => [tabA r6 p6 (i / 64) (i % 64), tabC r6 p6 (i / 64) (i % 64)]

theorem tableList_succ (r6 p6 : List F) (k : Nat) :
    tableList r6 p6 (k + 1) = tableList r6 p6 k ++ [tabA r6 p6 (k / 64) (k % 64), tabC r6 p6 (k / 64) (k % 64)] := by
  simp [tableList, List.range_succ]

theorem tableList_length (r6 p6 : List F) (k : Nat) : (tableList r6 p6 k).length = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [tableList_succ, List.length_append, ih]; simp; omega

theorem tableList_get (r6 p6 : List F) (k m : Nat) (hm : m < k) :
    (tableList r6 p6 k).getD (2 * m) zero = tabA r6 p6 (m / 64) (m % 64) ∧
      (tableList r6 p6 k).getD (2 * m + 1) zero = tabC r6 p6 (m / 64) (m % 64) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [tableList_succ]
    by_cases h : m < k
    · rw [getD_append_left _ _ _ (by rw [tableList_length]; omega),
        getD_append_left _ _ _ (by rw [tableList_length]; omega)]
      exact ih h
    · have : m = k := by omega
      subst this
      have e1 := getD_append_right (tableList r6 p6 m) [tabA r6 p6 (m / 64) (m % 64), tabC r6 p6 (m / 64) (m % 64)] 0
      have e2 := getD_append_right (tableList r6 p6 m) [tabA r6 p6 (m / 64) (m % 64), tabC r6 p6 (m / 64) (m % 64)] 1
      rw [tableList_length] at e1 e2
      rw [show 2 * m = 2 * m + 0 from rfl, e1, e2]
      exact ⟨rfl, rfl⟩

/-- A run of `len` bits from `p`, split at its word: the table's `A` and `C` at `len - 1` times
`eq(ρ_≥6, ·)` of the word and the next. -/
theorem runSum_split (rb ρ : List F) (p len : Nat) (h6 : 6 ≤ ρ.length) (hl1 : 1 ≤ len) (hl : len ≤ 64) :
    runSum rb ρ p len = add (mul (tabA rb (ρ.take 6) (p % 64) (len - 1)) (eqVec (ρ.drop 6) (p / 64)))
      (mul (tabC rb (ρ.take 6) (p % 64) (len - 1)) (eqVec (ρ.drop 6) (p / 64 + 1))) := by
  unfold runSum tabA tabC
  rw [Nat.sub_add_cancel hl1, ← sumTo_mul_right_local, ← sumTo_mul_right_local, ← sumTo_add]
  apply sumTo_congr
  intro b hb
  have hl6 : (ρ.take 6).length = 6 := by simp only [List.length_take]; omega
  have hsplit := WiringSumsSplit.eqVec_split ρ 6 (p + b) h6
  have hlow : eqVec (ρ.take 6) (p + b) = eqVec (ρ.take 6) (p % 64 + b) := by
    have := eqVec_add_pow (ρ.take 6) (p % 64 + b) (p / 64)
    rw [hl6] at this
    rw [← this]; congr 1; rw [show (2 : Nat) ^ 6 = 64 from rfl]; omega
  rw [hsplit, hlow, show (2 : Nat) ^ 6 = 64 from rfl]
  by_cases hc : p % 64 + b < 64
  · rw [ite_eq_left_of hc, ite_eq_left_of hc, zero_mul, add_zero, show (p + b) / 64 = p / 64 by omega,
      mul_assoc]
  · rw [ite_eq_right_of_not hc, ite_eq_right_of_not hc, zero_mul, zero_add,
      show (p + b) / 64 = p / 64 + 1 by omega, mul_assoc]

theorem tabC_zero (r6 p6 : List F) (off b : Nat) (h : off + b < 64) : tabC r6 p6 off b = (zero : F) := by
  unfold tabC
  exact sumTo_eq_zero _ (fun b' hb' => ite_eq_left_of (by omega))

theorem tab_step (r6 p6 : List F) (off b : Nat) (term : F)
    (hterm : term = mul (eqVec r6 b) (eqVec p6 (off + b))) :
    tabA r6 p6 off b = add (if b = 0 then (zero : F) else tabA r6 p6 off (b - 1))
        (if off + b < 64 then term else (zero : F)) ∧
      tabC r6 p6 off b = add (if b = 0 then (zero : F) else tabC r6 p6 off (b - 1))
        (if off + b < 64 then (zero : F) else term) := by
  subst hterm
  unfold tabA tabC
  constructor
  · show add (sumTo _ b) _ = _
    by_cases h : b = 0
    · subst h; rfl
    · rw [ite_eq_right_of_not h, Nat.sub_add_cancel (by omega)]
  · show add (sumTo _ b) _ = _
    by_cases h : b = 0
    · subst h; rfl
    · rw [ite_eq_right_of_not h, Nat.sub_add_cancel (by omega)]

section table

variable {env : Env F}

theorem and63 (x : UInt64) : (x &&& 63).toNat = x.toNat % 64 := by
  rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 6

theorem eqVec6 (p6 : List F) (h : p6.length = 6) (x : Nat) : eqVec p6 (x % 64) = eqVec p6 x := by
  have := eqVec_add_pow p6 (x % 64) (x / 64)
  rw [h, show (2 : Nat) ^ 6 = 64 from rfl, Nat.mod_add_div] at this
  exact this.symm

/-- **The run table.** `runTable` appends the `A` and `C` entries of every offset and bit. -/
theorem runTable_eq (t : List F) (wb : UInt64) (ht : t.length + 8192 < 2 ^ 64) :
    runTable (H := Model env) t wb = t ++ tableList (vec env.x 0 6) (vec env.x wb 6) 4096 := by
  unfold runTable
  dsimp only
  refine loop_inv (4096 : UInt64) _ t (fun k a => k ≤ 4096 → a = t ++ tableList (vec env.x 0 6) (vec env.x wb 6) k)
    (fun _ => by simp [tableList]) (fun k a hk ih => fun _ => by
      have hk' : k < 4096 := by simpa using hk
      rw [ih (by omega)]
      have hi : (UInt64.ofNat k).toNat = k := u_ofNat (by omega)
      have hoff : (UInt64.ofNat k >>> 6).toNat = k / 64 := by
        rw [u_shr _ _ (by decide), hi]; rfl
      have hb : (UInt64.ofNat k &&& 63).toNat = k % 64 := by rw [and63, hi]
      have hob : (UInt64.ofNat k >>> 6 + (UInt64.ofNat k &&& 63)).toNat = k / 64 + k % 64 := by
        rw [u_add (by rw [hoff, hb]; omega), hoff, hb]
      have hlt : (UInt64.ofNat k >>> 6 + (UInt64.ofNat k &&& 63) < 64) ↔ k / 64 + k % 64 < 64 := by
        rw [UInt64.lt_iff_toNat_lt, hob]; rfl
      have hb0 : (UInt64.ofNat k &&& 63 == 0) = decide (k % 64 = 0) := by
        rw [beq_zero_toNat, hb]; cases h : decide (k % 64 = 0) <;> simp_all
      have hterm : (Ops.mul (Ops.eq 0 6 (UInt64.ofNat k &&& 63))
          (Ops.eq wb 6 ((UInt64.ofNat k >>> 6 + (UInt64.ofNat k &&& 63)) &&& 63)) : Model env) =
          mul (eqVec (vec env.x 0 6) (k % 64)) (eqVec (vec env.x wb 6) (k / 64 + k % 64)) := by
        rw [mul_def, eq_def, eq_def, hb, and63, hob, eqVec6 (vec env.x wb 6) (by rw [vec_length]; rfl)]
      obtain ⟨tA, tC⟩ := tab_step (vec env.x 0 6) (vec env.x wb 6) (k / 64) (k % 64) _ rfl
      have hlen := tableList_length (vec env.x 0 6) (vec env.x wb 6) k
      -- the previous entries
      have hprev : k % 64 ≠ 0 →
          (Ops.get (t ++ tableList (vec env.x 0 6) (vec env.x wb 6) k)
            (Ops.len (H := Model env) t + 2 * (UInt64.ofNat k - 1)) : Model env) =
            tabA (vec env.x 0 6) (vec env.x wb 6) (k / 64) (k % 64 - 1) ∧
          (Ops.get (t ++ tableList (vec env.x 0 6) (vec env.x wb 6) k)
            (Ops.len (H := Model env) t + 2 * (UInt64.ofNat k - 1) + 1) : Model env) =
            tabC (vec env.x 0 6) (vec env.x wb 6) (k / 64) (k % 64 - 1) := by
        intro h0
        have hk1 : (UInt64.ofNat k - 1).toNat = k - 1 := by rw [u_sub (by rw [hi]; simp only [UInt64.reduceToNat]; omega), hi]; rfl
        have hidx : (Ops.len (H := Model env) t + 2 * (UInt64.ofNat k - 1)).toNat = t.length + 2 * (k - 1) := by
          rw [len_def, u_add (by rw [u_mul (by rw [hk1]; simp only [UInt64.reduceToNat]; omega), hk1,
            u_ofNat (by omega)]; simp only [UInt64.reduceToNat]; omega), u_mul (by rw [hk1]; simp only [UInt64.reduceToNat]; omega),
            hk1, u_ofNat (by omega)]; rfl
        have hidx1 : (Ops.len (H := Model env) t + 2 * (UInt64.ofNat k - 1) + 1).toNat = t.length + (2 * (k - 1) + 1) := by
          rw [u_add (by rw [hidx]; simp only [UInt64.reduceToNat]; omega), hidx]; simp only [UInt64.reduceToNat]; omega
        obtain ⟨g1, g2⟩ := tableList_get (vec env.x 0 6) (vec env.x wb 6) k (k - 1) (by omega)
        rw [show (k - 1) / 64 = k / 64 by omega, show (k - 1) % 64 = k % 64 - 1 by omega] at g1 g2
        rw [get_def, get_def, hidx, hidx1, getD_append_right, getD_append_right]
        exact ⟨g1, g2⟩
      rw [tableList_succ]
      simp only [push_def, List.append_assoc, List.cons_append, List.nil_append]
      congr 3
      · rw [tA, hb0]
        by_cases h0 : k % 64 = 0
        · rw [ite_eq_left_of (decide_eq_true h0), ite_eq_left_of h0]
          by_cases hc : k / 64 + k % 64 < 64
          · rw [ite_eq_left_of (hlt.2 hc), ite_eq_left_of hc, hterm, add_def, zero_def]
          · rw [ite_eq_right_of_not (fun h => hc (hlt.1 h)), ite_eq_right_of_not hc, zero_def, add_zero]
        · rw [ite_eq_right_of_not (show ¬ (decide (k % 64 = 0) = true) by simpa using h0), ite_eq_right_of_not h0, (hprev h0).1]
          by_cases hc : k / 64 + k % 64 < 64
          · rw [ite_eq_left_of (hlt.2 hc), ite_eq_left_of hc, hterm, add_def]
          · rw [ite_eq_right_of_not (fun h => hc (hlt.1 h)), ite_eq_right_of_not hc, add_zero]
      · rw [tC, hb0]
        by_cases h0 : k % 64 = 0
        · rw [ite_eq_left_of (decide_eq_true h0), ite_eq_left_of h0]
          by_cases hc : k / 64 + k % 64 < 64
          · rw [ite_eq_left_of (hlt.2 hc), ite_eq_left_of hc, zero_def, add_zero]
          · rw [ite_eq_right_of_not (fun h => hc (hlt.1 h)), ite_eq_right_of_not hc, hterm, add_def, zero_def]
        · rw [ite_eq_right_of_not (show ¬ (decide (k % 64 = 0) = true) by simpa using h0), ite_eq_right_of_not h0, (hprev h0).2]
          by_cases hc : k / 64 + k % 64 < 64
          · rw [ite_eq_left_of (hlt.2 hc), ite_eq_left_of hc, add_zero]
          · rw [ite_eq_right_of_not (fun h => hc (hlt.1 h)), ite_eq_right_of_not hc, hterm, add_def]) (by decide)

end table

section runs

variable {env : Env F}

theorem rho_take (wb n : UInt64) (hn : 6 ≤ n.toNat) : (vec env.x wb n).take 6 = vec env.x wb 6 :=
  vec_take env.x wb n 6 hn

theorem rho_drop (wb n : UInt64) (hn : 6 ≤ n.toNat) : (vec env.x wb n).drop 6 = vec env.x (wb + 6) (n - 6) :=
  vec_drop env.x wb n 6 hn

/-- **A run from the table.** With the run table at `tb`, `runAt` is the run's sum. -/
theorem runAt_eq (t pre : List F) (tb wb n p len : UInt64) (htb : tb.toNat = t.length)
    (hlen : t.length + 8192 + pre.length < 2 ^ 64) (hn : 6 ≤ n.toNat) (hl1 : 1 ≤ len.toNat)
    (hl : len.toNat ≤ 64) :
    (runAt (H := Model env) (t ++ tableList (vec env.x 0 6) (vec env.x wb 6) 4096 ++ pre) tb wb n p len : F) =
      runSum (vec env.x 0 6) (vec env.x wb n) p.toNat len.toNat := by
  have hρ : 6 ≤ (vec env.x wb n).length := by rw [vec_length]; exact hn
  rw [runSum_split _ _ _ _ hρ hl1 hl, rho_take wb n hn, rho_drop wb n hn]
  unfold runAt
  dsimp only
  have hoff := and63 p
  have hm : (64 * (p &&& 63) + (len - 1)).toNat = 64 * (p.toNat % 64) + (len.toNat - 1) := by
    have h1 : (len - 1).toNat = len.toNat - 1 := u_sub (by simp only [UInt64.reduceToNat]; omega)
    have h2 : (64 * (p &&& 63)).toNat = 64 * (p.toNat % 64) := by
      rw [u_mul (by rw [hoff]; simp only [UInt64.reduceToNat]; omega), hoff]; rfl
    rw [u_add (by rw [h1, h2]; omega), h1, h2]
  have hmlt : 64 * (p.toNat % 64) + (len.toNat - 1) < 4096 := by omega
  have h2m : (2 * (64 * (p &&& 63) + (len - 1))).toNat = 2 * (64 * (p.toNat % 64) + (len.toNat - 1)) := by
    rw [u_mul (by rw [hm]; simp only [UInt64.reduceToNat]; omega), hm]; rfl
  have hi : (tb + 2 * (64 * (p &&& 63) + (len - 1))).toNat = t.length + 2 * (64 * (p.toNat % 64) + (len.toNat - 1)) := by
    rw [u_add (by rw [h2m, htb]; omega), h2m, htb]
  have hi1 : (tb + 2 * (64 * (p &&& 63) + (len - 1)) + 1).toNat =
      t.length + (2 * (64 * (p.toNat % 64) + (len.toNat - 1)) + 1) := by
    rw [u_add (by rw [hi]; simp only [UInt64.reduceToNat]; omega), hi]; rfl
  obtain ⟨g1, g2⟩ := tableList_get (vec env.x 0 6) (vec env.x wb 6) 4096 _ hmlt
  rw [show (64 * (p.toNat % 64) + (len.toNat - 1)) / 64 = p.toNat % 64 by omega,
    show (64 * (p.toNat % 64) + (len.toNat - 1)) % 64 = len.toNat - 1 by omega] at g1 g2
  have hA : (Ops.get (t ++ tableList (vec env.x 0 6) (vec env.x wb 6) 4096 ++ pre)
      (tb + 2 * (64 * (p &&& 63) + (len - 1))) : Model env) =
      tabA (vec env.x 0 6) (vec env.x wb 6) (p.toNat % 64) (len.toNat - 1) := by
    rw [get_def, hi, List.append_assoc, getD_append_right,
      getD_append_left _ _ _ (by rw [tableList_length]; omega), g1]
  have hC : (Ops.get (t ++ tableList (vec env.x 0 6) (vec env.x wb 6) 4096 ++ pre)
      (tb + 2 * (64 * (p &&& 63) + (len - 1)) + 1) : Model env) =
      tabC (vec env.x 0 6) (vec env.x wb 6) (p.toNat % 64) (len.toNat - 1) := by
    rw [get_def, hi1, List.append_assoc, getD_append_right,
      getD_append_left _ _ _ (by rw [tableList_length]; omega), g2]
  have hw0 : (Ops.eq (wb + 6) (n - 6) (p >>> 6) : Model env) = eqVec (vec env.x (wb + 6) (n - 6)) (p.toNat / 64) := by
    rw [eq_def, u_shr _ _ (by decide)]; rfl
  have hw1 : (Ops.eq (wb + 6) (n - 6) (p >>> 6 + 1) : Model env) =
      eqVec (vec env.x (wb + 6) (n - 6)) (p.toNat / 64 + 1) := by
    rw [eq_def, u_add (by rw [u_shr _ _ (by decide)]; have := p.toNat_lt; simp only [UInt64.reduceToNat]; omega),
      u_shr _ _ (by decide)]; rfl
  by_cases hc : (p &&& 63) + len ≤ 64
  · have hc' : p.toNat % 64 + len.toNat ≤ 64 := by
      have := UInt64.le_iff_toNat_le.1 hc; rw [u_add (by rw [hoff]; omega), hoff] at this; exact this
    rw [ite_eq_left_of hc, mul_def, hA, hw0, tabC_zero _ _ _ _ (by omega), zero_mul, add_zero]
  · have hc' : ¬ p.toNat % 64 + len.toNat ≤ 64 := fun h => hc (UInt64.le_iff_toNat_le.2 (by
      rw [u_add (by rw [hoff]; omega), hoff]; exact h))
    rw [ite_eq_right_of_not hc, add_def, mul_def, mul_def, hA, hC, hw0, hw1]

end runs

/-! ## The weight of the six lists -/

section wlists

variable {env : Env F} (hw : WordsOk env.w)
include hw

omit hw in
/-- The table entry the word kinds read: `Σ_{b<64} eq(r_<6, b) eq(ρ_<6, b)`. -/
theorem tab126 (t pre : List F) (tb wb : UInt64) (htb : tb.toNat = t.length)
    (hlen : t.length + 8192 + pre.length < 2 ^ 64) :
    (Ops.get (t ++ tableList (vec env.x 0 6) (vec env.x wb 6) 4096 ++ pre) (tb + 2 * 63) : Model env) =
      sumTo (fun b => mul (eqVec (vec env.x 0 6) b) (eqVec (vec env.x wb 6) b)) 64 := by
  have h126 : ((2 : UInt64) * 63).toNat = 126 := rfl
  have hi : (tb + 2 * 63).toNat = t.length + 2 * 63 := by
    rw [u_add (by rw [htb, h126]; omega), htb, h126]
  obtain ⟨g1, -⟩ := tableList_get (vec env.x 0 6) (vec env.x wb 6) 4096 63 (by decide)
  rw [get_def, hi, List.append_assoc, getD_append_right,
    getD_append_left _ _ _ (by rw [tableList_length]; omega), g1]
  unfold tabA
  exact sumTo_congr _ (fun b hb => by rw [ite_eq_left_of (by omega), Nat.zero_add])

theorem listAt_w0 (t : List F) (tb wb n bV kV : UInt64) (rb : List F) :
    (listAt (H := Model env) false t tb wb n 0 bV kV : F) =
      (decode env.w).contrib .legacyEqual (vec env.x bV kV) rb (vec env.x wb n) := by
  unfold listAt
  simp only [show ((0 : UInt64) == 0) = true from rfl, ite_true, Bool.false_eq_true, ite_false]
  rw [sum_eq, cnt_toNat 0 (by decide)]
  simp only [UInt64.reduceToNat, Wiring.contrib]
  rw [show (decode env.w).equal = (List.range (cntN env.w 0)).map fun k =>
      (wd env.w (10 + 2 * k), wd env.w (10 + 2 * k + 1)) from rfl, sumIdx_rangeMap]
  apply sumTo_congr
  intro k hk
  have hk' := k_lt hw 0 (by decide) k hk
  have h1 := rdk (env := env) 10 2 1 10 rfl k (by omega) (by simp only [UInt64.reduceToNat]; omega)
  have h0 := rdk0 (env := env) 10 2 10 rfl k (by omega) (by simp only [UInt64.reduceToNat]; omega)
  simp only [UInt64.reduceToNat] at h0 h1
  rw [mul_def, add_def, eq_def, eq_def, eq_def, h0, h1, u_ofNat (by omega)]

theorem listAt_w1 (t : List F) (tb wb n bV kV : UInt64) (rb : List F) :
    (listAt (H := Model env) false t tb wb n 1 bV kV : F) =
      (decode env.w).contrib .legacyFixed (vec env.x bV kV) rb (vec env.x wb n) := by
  unfold listAt
  simp only [show ((1 : UInt64) == 0) = false from rfl, show ((1 : UInt64) == 1) = true from rfl,
    ite_true, Bool.false_eq_true, ite_false]
  rw [sum_eq, cnt_toNat 1 (by decide)]
  simp only [UInt64.reduceToNat, Wiring.contrib]
  rw [show (decode env.w).fixed = (List.range (cntN env.w 1)).map fun k =>
      (wd env.w (oFxN env.w + 2 * k), decide (wd env.w (oFxN env.w + 2 * k + 1) ≠ 0)) from rfl,
    sumIdx_rangeMap]
  apply sumTo_congr
  intro k hk
  have hk' := k_lt hw 1 (by decide) k hk
  have hb := oSt_lt hw
  have h0 := rdk0 (env := env) (oFx (Model env)) 2 _ (oFx_toNat hw) k (by omega)
    (by simp only [UInt64.reduceToNat]; unfold oStN oSfN oScN oFwN oWcN at hb; omega)
  simp only [UInt64.reduceToNat] at h0
  rw [mul_def, eq_def, eq_def, h0, u_ofNat (by omega)]

theorem listAt_w23 (t pre : List F) (tb wb n kV : UInt64) (htb : tb.toNat = t.length)
    (hlen : t.length + 8192 + pre.length < 2 ^ 64) (hn : 6 ≤ n.toNat) :
    (listAt (H := Model env) false (t ++ tableList (vec env.x 0 6) (vec env.x wb 6) 4096 ++ pre) tb wb n 2 6 kV : F) =
      (decode env.w).contrib .wordCopies (vec env.x 6 kV) (vec env.x 0 6) (vec env.x wb n) ∧
    (listAt (H := Model env) false (t ++ tableList (vec env.x 0 6) (vec env.x wb 6) 4096 ++ pre) tb wb n 3 6 kV : F) =
      (decode env.w).contrib .fixedWords (vec env.x 6 kV) (vec env.x 0 6) (vec env.x wb n) := by
  have hρ : 6 ≤ (vec env.x wb n).length := by rw [vec_length]; exact hn
  have hS := tab126 (env := env) t pre tb wb htb hlen
  have hword : ∀ x : Nat, runSum (vec env.x 0 6) (vec env.x wb n) (x * 64) 64 =
      mul (sumTo (fun b => mul (eqVec (vec env.x 0 6) b) (eqVec (vec env.x wb 6) b)) 64)
        (eqVec (vec env.x (wb + 6) (n - 6)) x) := by
    intro x; rw [runSum_word _ _ _ hρ, rho_take wb n hn, rho_drop wb n hn]
  have hb := oSt_lt hw
  constructor
  · unfold listAt
    simp only [show ((2 : UInt64) == 0) = false from rfl, show ((2 : UInt64) == 1) = false from rfl,
      show ((2 : UInt64) == 2) = true from rfl, ite_true, Bool.false_eq_true, ite_false]
    rw [mul_def, hS, sum_eq, cnt_toNat 2 (by decide)]
    simp only [UInt64.reduceToNat, Wiring.contrib]
    rw [show (decode env.w).wordCopies = (List.range (cntN env.w 2)).map fun k =>
        (wd env.w (oWcN env.w + 2 * k), wd env.w (oWcN env.w + 2 * k + 1)) from rfl, sumIdx_rangeMap,
      ← sumTo_mul_left]
    apply sumTo_congr
    intro k hk
    have hk' := k_lt hw 2 (by decide) k hk
    have h0 := rdk0 (env := env) (oWc (Model env)) 2 _ (oWc_toNat hw) k (by omega)
      (by simp only [UInt64.reduceToNat]; unfold oStN oSfN oScN oFwN at hb; omega)
    have h1 := rdk (env := env) (oWc (Model env)) 2 1 _ (oWc_toNat hw) k (by omega)
      (by simp only [UInt64.reduceToNat]; unfold oStN oSfN oScN oFwN at hb; omega)
    simp only [UInt64.reduceToNat] at h0 h1
    rw [mul_def, add_def, eq_def, eq_def, eq_def, h0, h1, u_ofNat (by omega), hword, hword]
    field_alg
  · unfold listAt
    simp only [show ((3 : UInt64) == 0) = false from rfl, show ((3 : UInt64) == 1) = false from rfl,
      show ((3 : UInt64) == 2) = false from rfl, show ((3 : UInt64) == 3) = true from rfl,
      ite_true, Bool.false_eq_true, ite_false]
    rw [mul_def, hS, sum_eq, cnt_toNat 3 (by decide)]
    simp only [UInt64.reduceToNat, Wiring.contrib]
    rw [show (decode env.w).fixedWords = (List.range (cntN env.w 3)).map fun k =>
        (wd env.w (oFwN env.w + 2 * k), wd env.w (oFwN env.w + 2 * k + 1)) from rfl, sumIdx_rangeMap,
      ← sumTo_mul_left]
    apply sumTo_congr
    intro k hk
    have hk' := k_lt hw 3 (by decide) k hk
    have h0 := rdk0 (env := env) (oFw (Model env)) 2 _ (oFw_toNat hw) k (by omega)
      (by simp only [UInt64.reduceToNat]; unfold oStN oSfN oScN at hb; omega)
    simp only [UInt64.reduceToNat] at h0
    rw [mul_def, eq_def, eq_def, h0, u_ofNat (by omega), hword]
    field_alg

theorem listAt_w45 (hok : (decode env.w).ok) (t pre : List F) (tb wb n kV : UInt64) (htb : tb.toNat = t.length)
    (hlen : t.length + 8192 + pre.length < 2 ^ 64) (hn : 6 ≤ n.toNat) :
    (listAt (H := Model env) false (t ++ tableList (vec env.x 0 6) (vec env.x wb 6) 4096 ++ pre) tb wb n 4 6 kV : F) =
      (decode env.w).contrib .subwordCopies (vec env.x 6 kV) (vec env.x 0 6) (vec env.x wb n) ∧
    (listAt (H := Model env) false (t ++ tableList (vec env.x 0 6) (vec env.x wb 6) 4096 ++ pre) tb wb n 5 6 kV : F) =
      (decode env.w).contrib .subwordFixed (vec env.x 6 kV) (vec env.x 0 6) (vec env.x wb n) := by
  have hb := oSt_lt hw
  obtain ⟨-, -, -, -, -, hsc, hsf, -⟩ := hok
  constructor
  · unfold listAt
    simp only [show ((4 : UInt64) == 0) = false from rfl, show ((4 : UInt64) == 1) = false from rfl,
      show ((4 : UInt64) == 2) = false from rfl, show ((4 : UInt64) == 3) = false from rfl,
      show ((4 : UInt64) == 4) = true from rfl, ite_true, Bool.false_eq_true, ite_false]
    rw [sum_eq, cnt_toNat 4 (by decide)]
    simp only [UInt64.reduceToNat, Wiring.contrib]
    rw [show (decode env.w).subwordCopies = (List.range (cntN env.w 4)).map fun k =>
        (wd env.w (oScN env.w + 3 * k), wd env.w (oScN env.w + 3 * k + 1), wd env.w (oScN env.w + 3 * k + 2))
        from rfl, sumIdx_rangeMap]
    apply sumTo_congr
    intro k hk
    have hk' := k_lt hw 4 (by decide) k hk
    have hmem := hsc _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
    simp only at hmem
    have h0 := rdk0 (env := env) (oSc (Model env)) 3 _ (oSc_toNat hw) k (by omega)
      (by simp only [UInt64.reduceToNat]; unfold oStN oSfN at hb; omega)
    have h1 := rdk (env := env) (oSc (Model env)) 3 1 _ (oSc_toNat hw) k (by omega)
      (by simp only [UInt64.reduceToNat]; unfold oStN oSfN at hb; omega)
    have h2 := rdk (env := env) (oSc (Model env)) 3 2 _ (oSc_toNat hw) k (by omega)
      (by simp only [UInt64.reduceToNat]; unfold oStN oSfN at hb; omega)
    simp only [UInt64.reduceToNat] at h0 h1 h2
    rw [mul_def, add_def, eq_def, runAt_eq t pre _ wb n _ _ htb hlen hn (by rw [h2]; exact hmem.1)
        (by rw [h2]; exact hmem.2.1),
      runAt_eq t pre _ wb n _ _ htb hlen hn (by rw [h2]; exact hmem.1) (by rw [h2]; exact hmem.2.1),
      h0, h1, h2, u_ofNat (by omega)]
  · unfold listAt
    simp only [show ((5 : UInt64) == 0) = false from rfl, show ((5 : UInt64) == 1) = false from rfl,
      show ((5 : UInt64) == 2) = false from rfl, show ((5 : UInt64) == 3) = false from rfl,
      show ((5 : UInt64) == 4) = false from rfl, ite_true, Bool.false_eq_true, ite_false]
    rw [sum_eq, cnt_toNat 5 (by decide)]
    simp only [UInt64.reduceToNat, Wiring.contrib]
    rw [show (decode env.w).subwordFixed = (List.range (cntN env.w 5)).map fun k =>
        (wd env.w (oSfN env.w + 3 * k), wd env.w (oSfN env.w + 3 * k + 1), wd env.w (oSfN env.w + 3 * k + 2))
        from rfl, sumIdx_rangeMap]
    apply sumTo_congr
    intro k hk
    have hk' := k_lt hw 5 (by decide) k hk
    have hmem := hsf _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
    simp only at hmem
    have h0 := rdk0 (env := env) (oSf (Model env)) 3 _ (oSf_toNat hw) k (by omega)
      (by simp only [UInt64.reduceToNat]; unfold oStN at hb; omega)
    have h2 := rdk (env := env) (oSf (Model env)) 3 2 _ (oSf_toNat hw) k (by omega)
      (by simp only [UInt64.reduceToNat]; unfold oStN at hb; omega)
    simp only [UInt64.reduceToNat] at h0 h2
    rw [mul_def, eq_def, runAt_eq t pre _ wb n _ _ htb hlen hn (by rw [h2]; exact hmem.1)
        (by rw [h2]; exact hmem.2.1), h0, h2, u_ofNat (by omega)]

end wlists

/-! ## One block's weight -/

theorem stridedSide_count_le_one (rk rb ρ : List F) (start st st' count width : Nat) (h : count ≤ 1) :
    WiringSums.stridedSide rk rb ρ start st count width = WiringSums.stridedSide rk rb ρ start st' count width := by
  unfold WiringSums.stridedSide
  exact sumTo_congr _ (fun k hk => by rw [show k = 0 by omega, Nat.zero_mul, Nat.zero_mul])


end Dsig.Verifier.WiringCEval
