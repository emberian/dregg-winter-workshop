import Dsig.Verifier.WiringCFam

/-! # The compiled wiring weight and target are `WiringSpec`'s

`WiringC.evalAt` evaluates a slab key's wiring weight `W~(ρ)` (`tgt = false`) and target
(`tgt = true`) from the statement's words. At the model instance and for words `w` with
`WordsOk w` (checked by the receiver on the words) and `(decode w).ok` (what `validate_bounds`
and the placement require), with `μ = muOf` (`WiringCWords.muOf_eq`):

* `evalAt_target_eq`: the pushed target is `(decode w).target r`, `r` the first `μ`
  coordinates of the point;
* `evalAt_weight_eq`: the pushed weight is `(decode w).weightAt r ρ`, `ρ` the `n` coordinates
  after them, for any `6 ≤ n ≤ 64`;
* `evalAt_mle`: with `WiringSpec.weightAt_eq_mle` and `WiringSpec.target_eq`, at `n = bitVars`
  the code `dsig-slab` runs computes the multilinear extension at `ρ` of the expanded constraint
  list's weights (`Spine.Wiring.wiringWeight`), and its target (`wiringTarget`).

The route: `walk_eq` says `walk` pushes the sum over the items it visits (`WiringCWords.visits`)
of each block's pushed value, and `sumVis_layout` with `WiringCWords.visits_plan` turns that
sum into the sum over `layoutFrom 0 W.plan`, the placed blocks (`walk_place`). A block's pushed
value is `hiScale · targetContrib` (`blockAt_target`) or `hiScale · contrib` (`blockAt_weight`:
the six lists through `listAt_w*`, the strided descriptors and slices through
`WiringCSound.stridedSide_eq`). The word and subword lists read the run table and, for blocks of
64 instances or more at a table point of 12 coordinates or more, the diagonal tables
(`Dsig.Verifier.WiringCRuns`: `runTable_eq`, `diagTable_eq`, `runAt_eq`, `sumRuns_eq`); their closed
form takes a difference of prefix sums as a sum, so the weight theorems assume characteristic
two. The legacy mode is one flat block (`legacy_place`). -/

namespace Dsig.Verifier.WiringCEval

open Dsig.Verifier.WiringC Dsig.Verifier.WiringCSound Dsig.Verifier.WiringSpec
open Dsig.Verifier.WiringCWords Dsig.Verifier.WiringCRuns Dsig.Verifier.WiringCFam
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
entries), `walk` from level `v`, item `j` and next level `nxt` appends at most `M` per visited item
plus one and pushes `acc` plus the visited items' values, placed from cursor `c`. `vars` is the
walk's `itemVarsAt` at the header it is given. -/
theorem walk_eq (tgt : Bool) (mu n nI tb c6 c7 c8 o6 o7 o8 o9 : UInt64) (vars : UInt64 → UInt64)
    (hvars : ∀ j, itemVarsAt (Model env) c6 c7 c8 o6 o7 o8 o9 j = vars j) (t0 : List F) (val : UInt64 → UInt64 → F)
    (M L : Nat) (hL : L < 2 ^ 64)
    (hB : ∀ (pre : List F) (j c : UInt64), (t0 ++ pre).length + M ≤ L → j.toNat < nI.toNat →
      vars j ≠ 255 →
      ∃ tl : List F, blockAt (H := Model env) tgt (t0 ++ pre) mu n tb c6 c7 c8 o6 o7 o8 o9 j c = t0 ++ pre ++ tl ∧
        tl.length ≤ M ∧ (top (H := Model env) (t0 ++ pre ++ tl) : F) = val j c)
    (v j nxt c : UInt64) (acc : F) (pre : List F) (hv : v.toNat < 255)
    (hlen : (t0 ++ pre).length + (visits vars nI v j nxt).length * M + 1 ≤ L) :
    ∃ tl : List F, walk (H := Model env) tgt mu n nI tb c6 c7 c8 o6 o7 o8 o9 (t0 ++ pre) v j nxt c acc =
        t0 ++ pre ++ tl ∧
      tl.length ≤ (visits vars nI v j nxt).length * M + 1 ∧
      (top (H := Model env) (t0 ++ pre ++ tl) : F) = add acc (sumVis vars val c (visits vars nI v j nxt)) := by
  by_cases h : j < nI
  · by_cases hvj : vars j == v
    · have hvis : visits vars nI v j nxt = j :: visits vars nI v (j + 1) nxt := by
        rw [visits, dite_eq_left h, ite_eq_left_of hvj]
      rw [hvis, List.length_cons] at hlen ⊢
      rw [walk, dite_eq_left h]
      dsimp only
      rw [hvars, ite_eq_left_of hvj]
      have hv255 : vars j ≠ 255 := by
        rw [beq_iff_eq] at hvj; rw [hvj]; intro e; rw [e] at hv; exact absurd hv (by decide)
      obtain ⟨tl1, e1, l1, v1⟩ := hB pre j c (by rw [Nat.add_mul] at hlen; omega)
        (UInt64.lt_iff_toNat_lt.1 h) hv255
      have ea : t0 ++ pre ++ tl1 = t0 ++ (pre ++ tl1) := by simp
      rw [ea] at e1 v1
      rw [e1]
      obtain ⟨tl2, e2, l2, v2⟩ := walk_eq tgt mu n nI tb c6 c7 c8 o6 o7 o8 o9 vars hvars t0 val M L hL hB v (j + 1) nxt
        (c + pow2 v) (Ops.add (acc : Model env) (top (H := Model env) (t0 ++ (pre ++ tl1))) : Model env)
        (pre ++ tl1) hv (by simp only [List.length_append] at hlen ⊢; rw [Nat.add_mul] at hlen; omega)
      rw [e2]
      refine ⟨tl1 ++ tl2, by simp, ?_, ?_⟩
      · simp only [List.length_append]; rw [Nat.add_mul]; omega
      · rw [show t0 ++ pre ++ (tl1 ++ tl2) = t0 ++ (pre ++ tl1) ++ tl2 by simp, v2, add_def, v1]
        rw [beq_iff_eq] at hvj
        simp only [sumVis, hvj, add_assoc]
    · have hvis : visits vars nI v j nxt = visits vars nI v (j + 1) (nextLevel v (vars j) nxt) := by
        rw [visits, dite_eq_left h, ite_eq_right_of_not hvj]
      rw [hvis] at hlen ⊢
      rw [walk, dite_eq_left h]
      dsimp only
      rw [hvars, ite_eq_right_of_not hvj]
      exact walk_eq tgt mu n nI tb c6 c7 c8 o6 o7 o8 o9 vars hvars t0 val M L hL hB v (j + 1) _ c acc pre hv hlen
  · by_cases hlv : nxt < v
    · have hvis : visits vars nI v j nxt = visits vars nI nxt 0 nxt := by
        rw [visits, dite_eq_right h, dite_eq_left hlv]
      rw [hvis] at hlen ⊢
      rw [walk, dite_eq_right h, dite_eq_left hlv]
      exact walk_eq tgt mu n nI tb c6 c7 c8 o6 o7 o8 o9 vars hvars t0 val M L hL hB nxt 0 nxt c acc pre
        (by have := UInt64.lt_iff_toNat_lt.1 hlv; omega) hlen
    · have hvis : visits vars nI v j nxt = [] := by
        rw [visits, dite_eq_right h, dite_eq_right hlv]
      rw [hvis] at hlen ⊢
      rw [walk, dite_eq_right h, dite_eq_right hlv, push_def]
      refine ⟨[acc], rfl, by simp, ?_⟩
      rw [top_append _ _ (by simp only [List.length_nil, Nat.zero_mul, Nat.add_zero] at hlen; omega)]
      simp only [sumVis, add_zero]
termination_by (v.toNat, (nI - j).toNat)
decreasing_by
  · exact Prod.Lex.right _ (sub_succ_lt h)
  · exact Prod.Lex.right _ (sub_succ_lt h)
  · exact Prod.Lex.left _ _ (UInt64.lt_iff_toNat_lt.1 hlv)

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
    blockAt (H := Model env) true t mu n tb (cnt (Model env) 6) (cnt (Model env) 7) (cnt (Model env) 8)
        (oSt (Model env)) (oSz (Model env)) (oSl (Model env)) (oFr (Model env)) j c =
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
  rw [itemB_def, itemK_def]
  obtain ⟨-, -, -, -, -, -, l6, l7, l8, -⟩ := decode_len env.w
  rcases itemAt_kind _ _ it hit with ⟨h1, hk⟩ | ⟨h1, h2, hk⟩ | ⟨h1, h2, hk⟩ | ⟨h1, h2, hk⟩ | ⟨h1, hk⟩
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
  · rw [l6, l7] at h1 hk; rw [l6, l7, l8] at h2
    have hjn := hj
    rw [nItems_decode] at hjn
    have n1 : ¬ j < 6 := fun h => by have := (ult j 6 6 rfl).1 h; omega
    have n2 : ¬ j < 6 + cnt (Model env) 6 := fun h => by have := (ult _ _ _ (e6_toNat hw)).1 h; omega
    have n3 : ¬ j < 6 + cnt (Model env) 6 + cnt (Model env) 7 := fun h => by
      have := (ult _ _ _ (e7_toNat hw)).1 h; omega
    have p4 : j < 6 + cnt (Model env) 6 + cnt (Model env) 7 + cnt (Model env) 8 :=
      (ult _ _ _ (e8_toNat hw)).2 (by omega)
    rw [ite_eq_right_of_not n1, ite_eq_right_of_not n2, ite_eq_right_of_not n3, ite_eq_left_of p4]
    rw [ite_eq_left_of rfl, push_def, mul_def, hhi, hk]
    generalize hi : j.toNat - 6 - cntN env.w 6 - cntN env.w 7 = i at hk h2
    have hi8 : i < cntN env.w 8 := by omega
    have hjs : (j - 6 - cnt (Model env) 6 - cnt (Model env) 7).toNat = i := by
      have c6 := cnt_toNat (env := env) 6 (by decide); have c7 := cnt_toNat (env := env) 7 (by decide)
      simp only [UInt64.reduceToNat] at c6 c7
      have hj6 : (j - 6).toNat = j.toNat - 6 := u_sub (by simp only [UInt64.reduceToNat]; omega)
      rw [u_sub (by rw [u_sub (by rw [hj6, c6]; omega), hj6, c6, c7]; omega),
        u_sub (by rw [hj6, c6]; omega), hj6, c6, c7, hi]
    have hb := oSt_lt hw
    have hsl := hw.2.2.2.1 i hi8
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
          ite_eq_right_of_not (show ¬ j.toNat - 6 - cntN env.w 6 < cntN env.w 7 by omega), l8,
          ite_eq_left_of (show j.toNat - 6 - cntN env.w 6 - cntN env.w 7 < cntN env.w 8 by omega)]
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
  · -- a family: no constants
    rw [l6, l7, l8] at h1 hk
    have hjn := hj
    rw [nItems_decode] at hjn
    have n1 : ¬ j < 6 := fun h => by have := (ult j 6 6 rfl).1 h; omega
    have n2 : ¬ j < 6 + cnt (Model env) 6 := fun h => by have := (ult _ _ _ (e6_toNat hw)).1 h; omega
    have n3 : ¬ j < 6 + cnt (Model env) 6 + cnt (Model env) 7 := fun h => by
      have := (ult _ _ _ (e7_toNat hw)).1 h; omega
    have n4 : ¬ j < 6 + cnt (Model env) 6 + cnt (Model env) 7 + cnt (Model env) 8 := fun h => by
      have := (ult _ _ _ (e8_toNat hw)).1 h; omega
    rw [ite_eq_right_of_not n1, ite_eq_right_of_not n2, ite_eq_right_of_not n3, ite_eq_right_of_not n4,
      ite_eq_left_of rfl, push_def, hk]
    simp only [Wiring.targetContrib, mul_zero]; rfl

end blocks

/-! ## The target -/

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

theorem maxv_le (hnl : (decode env.w).legacyFlat = false) : (maxLevel (Model env)).toNat ≤ 62 :=
  maxFrom_le _ _ _ _ _ _ _ _ 0 0 62 (by decide) (fun k _ hk hv => by
    show (itemVars (Model env) k).toNat ≤ 62
    obtain ⟨it, -, e, h62, -⟩ := visited_item hw hok hnl k hk hv; omega)

/-- **The compact mode's walk is the sum over the placed blocks**, for any block function whose
pushed value at item `j` and base `c` is `g` of the placed block. -/
theorem walk_place (hnl : (decode env.w).legacyFlat = false) (tgt : Bool) (mu n tb : UInt64)
    (hmu : mu.toNat = (decode env.w).mu) (t0 : List F) (g : Placed → F) (M : Nat)
    (hL : t0.length + (2 ^ 16 + 6) * M + 1 ≤ 2 ^ 61)
    (hB : ∀ (pre : List F) (j c : UInt64), (t0 ++ pre).length + M ≤ 2 ^ 61 →
      j.toNat < nItemsW (decode env.w) → ∀ it, itemAt (decode env.w) j.toNat = some it →
      it.vars ≤ 62 → it.vars ≤ mu.toNat →
      ∃ tl : List F, blockAt (H := Model env) tgt (t0 ++ pre) mu n tb (cnt (Model env) 6) (cnt (Model env) 7) (cnt (Model env) 8)
          (oSt (Model env)) (oSz (Model env)) (oSl (Model env)) (oFr (Model env)) j c = t0 ++ pre ++ tl ∧
        tl.length ≤ M ∧ (top (H := Model env) (t0 ++ pre ++ tl) : F) = g (placedAt it c)) :
    ∃ tl : List F, walk (H := Model env) tgt mu n (nItems (Model env)) tb (cnt (Model env) 6) (cnt (Model env) 7) (cnt (Model env) 8)
        (oSt (Model env)) (oSz (Model env)) (oSl (Model env)) (oFr (Model env)) t0 (maxLevel (Model env)) 0 (maxLevel (Model env))
        0 (CommRingOps.zero : F) = t0 ++ tl ∧ tl.length ≤ (2 ^ 16 + 6) * M + 1 ∧
      (top (H := Model env) (t0 ++ tl) : F) = sumList ((layoutFrom 0 (decode env.w).plan).map g) := by
  let val : UInt64 → UInt64 → F := fun j c => match itemAt (decode env.w) j.toNat with
    | some it => g (placedAt it c) | none => zero
  have hN := nItems_toNat hw
  have hnI : nItemsW (decode env.w) < 2 ^ 16 + 6 := by
    rw [nItems_decode]; have := hw.2.2.1; omega
  have hI : LevelInv (itemVars (Model env)) (maxLevel (Model env)) 0 (maxLevel (Model env)) :=
    ⟨Nat.le_refl _, fun i hi => absurd hi (by simp)⟩
  have hlenV := visits_length (itemVars (Model env)) (nItems (Model env)) _ 0 _ hI
  have hlenM : (visits (itemVars (Model env)) (nItems (Model env)) (maxLevel (Model env)) 0
      (maxLevel (Model env))).length * M ≤ (2 ^ 16 + 6) * M := Nat.mul_le_mul_right _ (by omega)
  have hW := walk_eq (env := env) tgt mu n (nItems (Model env)) tb _ _ _ _ _ _ _ (itemVars (Model env))
    (fun _ => rfl) t0 val M (2 ^ 61) (by decide)
    (fun pre j c hl hj hv => by
      obtain ⟨it, hit, -, h62, hmu'⟩ := visited_item hw hok hnl j hj hv
      obtain ⟨tl, e1, e2, e3⟩ := hB pre j c hl (by rw [← hN]; exact hj) it hit h62 (by omega)
      refine ⟨tl, e1, e2, ?_⟩
      rw [e3]; simp only [val, hit])
    (maxLevel (Model env)) 0 (maxLevel (Model env)) 0 (CommRingOps.zero : F) []
    (by have := maxv_le hw hok hnl; omega)
    (by rw [List.append_nil]; omega)
  simp only [List.append_nil] at hW
  obtain ⟨tl, e1, e2, e3⟩ := hW
  refine ⟨tl, e1, Nat.le_trans e2 (by omega), ?_⟩
  rw [e3, zero_add, sumVis_layout (decode env.w) _ val g _ 0 ?_ ?_, visits_plan hw hok hnl]
  · rfl
  · intro j hj
    rw [mem_visits _ _ _ _ _ _ hI] at hj
    have hmax := maxv_le hw hok hnl
    have hv : itemVars (Model env) j ≠ 255 := fun e => by
      rw [e] at hj; simp only [UInt64.reduceToNat] at hj; omega
    obtain ⟨it, hit, e, h62, -⟩ := visited_item hw hok hnl j hj.1 hv
    exact ⟨it, hit, e, by omega, fun c' => by simp only [val, hit]; rfl⟩
  · rw [visits_plan hw hok hnl]
    rcases hok.2.2.2.2.2.2.2.2.2.2.2 with h | ⟨-, hS⟩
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
  rw [legacyFlat_eq hw]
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
  rw [sumEq_eq, cnt_toNat 0 (by decide)]
  simp only [UInt64.reduceToNat, Wiring.contrib]
  rw [show (decode env.w).equal = (List.range (cntN env.w 0)).map fun k =>
      (wd env.w (10 + 2 * k), wd env.w (10 + 2 * k + 1)) from rfl, sumIdx_rangeMap]
  apply sumTo_congr
  intro k hk
  have hk' := k_lt hw 0 (by decide) k hk
  have h1 := rdk (env := env) 10 2 1 10 rfl k (by omega) (by simp only [UInt64.reduceToNat]; omega)
  have h0 := rdk0 (env := env) 10 2 10 rfl k (by omega) (by simp only [UInt64.reduceToNat]; omega)
  simp only [UInt64.reduceToNat] at h0 h1
  rw [add_def, eq_def, eq_def, h0, h1, u_ofNat (by omega)]
  exact mul_comm _ _

theorem listAt_w1 (t : List F) (tb wb n bV kV : UInt64) (rb : List F) :
    (listAt (H := Model env) false t tb wb n 1 bV kV : F) =
      (decode env.w).contrib .legacyFixed (vec env.x bV kV) rb (vec env.x wb n) := by
  unfold listAt
  simp only [show ((1 : UInt64) == 0) = false from rfl, show ((1 : UInt64) == 1) = true from rfl,
    ite_true, Bool.false_eq_true, ite_false]
  rw [sumEq_eq, cnt_toNat 1 (by decide)]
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
  rw [eq_def, h0, u_ofNat (by omega)]
  exact mul_comm _ _

omit hw in
/-- A word index below `2^58` shifted to its bit position. -/
theorem shl6 (x : UInt64) (h : x.toNat < 2 ^ 58) : (x <<< 6).toNat = x.toNat * 64 := by
  rw [UInt64.toNat_shiftLeft]
  have h6 : (6 : UInt64).toNat % 64 = 6 := rfl
  rw [h6, Nat.shiftLeft_eq, show (2 : Nat) ^ 6 = 64 from rfl]
  exact Nat.mod_eq_of_lt (by omega)

omit hw in
/-- The scratch list of a list item's evaluation, with the diagonal tables after the run table,
holds the tables `WiringCRuns.sumRuns_eq` reads. -/
theorem tabs_of (t pre' : List F) (tb wb : UInt64) (htb : tb.toNat = t.length)
    (hlen : t.length + 8192 + (diagList (vec env.x 6 6) (vec env.x (wb + 6) 6) 4160 ++
      diagList (vec env.x 6 6) (vec env.x (wb + 5) 6) 4160 ++ pre').length < 2 ^ 61) :
    Tabs env (t ++ tableList (vec env.x 0 6) (vec env.x wb 6) 4096 ++
      (diagList (vec env.x 6 6) (vec env.x (wb + 6) 6) 4160 ++
        diagList (vec env.x 6 6) (vec env.x (wb + 5) 6) 4160 ++ pre')) tb wb :=
  ⟨t, pre', htb, by simp only [List.length_append, tableList_length] at hlen ⊢; omega, rfl⟩

/-- **The word lists.** At `bV = 6`, `listAt` of item 2 (word copies) and item 3 (fixed words)
is the decoded wiring's `contrib`, `r_k = r_{6 .. 6 + kV}`. With `kV ≥ 6` and a table point of
12 coordinates or more, item 2 is summed in closed form (`WiringCRuns.sumRuns_eq`), which reads
the diagonal tables after the run table (`hD`, which `evalAt` discharges); otherwise record by
record. Hypotheses: `WordsOk`, `(decode w).ok` (word indices inside the table), the run table at
`tb`, characteristic two. -/
theorem listAt_w23 (hok : (decode env.w).ok) (h2 : Char2 F) (t pre : List F) (tb wb n kV : UInt64)
    (htb : tb.toNat = t.length) (hlen : t.length + 8192 + pre.length < 2 ^ 61) (hn : 6 ≤ n.toNat)
    (hD : 6 ≤ kV.toNat → 12 ≤ n.toNat → ∃ pre' : List F, pre =
      diagList (vec env.x 6 6) (vec env.x (wb + 6) 6) 4160 ++
        diagList (vec env.x 6 6) (vec env.x (wb + 5) 6) 4160 ++ pre') :
    (listAt (H := Model env) false (t ++ tableList (vec env.x 0 6) (vec env.x wb 6) 4096 ++ pre) tb wb n 2 6 kV : F) =
      (decode env.w).contrib .wordCopies (vec env.x 6 kV) (vec env.x 0 6) (vec env.x wb n) ∧
    (listAt (H := Model env) false (t ++ tableList (vec env.x 0 6) (vec env.x wb 6) 4096 ++ pre) tb wb n 3 6 kV : F) =
      (decode env.w).contrib .fixedWords (vec env.x 6 kV) (vec env.x 0 6) (vec env.x wb n) := by
  have hρ : 6 ≤ (vec env.x wb n).length := by rw [vec_length]; exact hn
  have hS := tab126 (env := env) t pre tb wb htb (by omega)
  have hword : ∀ x : Nat, runSum (vec env.x 0 6) (vec env.x wb n) (x * 64) 64 =
      mul (sumTo (fun b => mul (eqVec (vec env.x 0 6) b) (eqVec (vec env.x wb 6) b)) 64)
        (eqVec (vec env.x (wb + 6) (n - 6)) x) := by
    intro x; rw [runSum_word _ _ _ hρ, rho_take wb n hn, rho_drop wb n hn]
  have hb := oSt_lt hw
  have hwc : (decode env.w).wordCopies = (List.range (cntN env.w 2)).map fun k =>
      (wd env.w (oWcN env.w + 2 * k), wd env.w (oWcN env.w + 2 * k + 1)) := rfl
  constructor
  · unfold listAt
    simp only [show ((2 : UInt64) == 0) = false from rfl, show ((2 : UInt64) == 1) = false from rfl,
      show ((2 : UInt64) == 2) = true from rfl, ite_true, Bool.false_eq_true, ite_false]
    by_cases hc : 6 ≤ kV.toNat ∧ 12 ≤ n.toNat
    · rw [ite_eq_left (by
        simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
        exact ⟨UInt64.le_iff_toNat_le.2 hc.1, UInt64.le_iff_toNat_le.2 hc.2⟩)]
      obtain ⟨pre', hpre⟩ := hD hc.1 hc.2
      rw [hpre] at hlen ⊢
      have hc2 := cnt_toNat (env := env) 2 (by decide)
      simp only [UInt64.reduceToNat] at hc2
      rw [sumRuns_eq h2 (tabs_of t pre' tb wb htb hlen) n _ 2 _ kV hc.2 hc.1
          (by rw [hc2]; exact cnt_lt hw 2 (by decide))
          (fun k' _ => by simp only [recLen, show ((2 : UInt64) == 2) = true from rfl, ite_true,
            UInt64.reduceToNat]; omega),
        hc2]
      simp only [Wiring.contrib]
      rw [hwc, sumIdx_rangeMap]
      apply sumTo_congr
      intro k hk
      have hk' := k_lt hw 2 (by decide) k hk
      obtain ⟨-, -, -, hwcb, -⟩ := hok
      have hmem := hwcb _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
      simp only at hmem
      have hbv : (decode env.w).bitVars ≤ 64 := hw.1
      have h58 : 2 ^ ((decode env.w).bitVars - 6) ≤ 2 ^ 58 := Nat.pow_le_pow_right (by decide) (by omega)
      have h0 := rdk0 (env := env) (oWc (Model env)) 2 _ (oWc_toNat hw) k (by omega)
        (by simp only [UInt64.reduceToNat]; unfold oStN oSfN oScN oFwN at hb; omega)
      have h1 := rdk (env := env) (oWc (Model env)) 2 1 _ (oWc_toNat hw) k (by omega)
        (by simp only [UInt64.reduceToNat]; unfold oStN oSfN oScN oFwN at hb; omega)
      simp only [UInt64.reduceToNat] at h0 h1
      unfold recSum recRun recPos recLen
      simp only [show ((2 : UInt64) == 2) = true from rfl, ite_true, UInt64.add_zero, UInt64.reduceToNat]
      rw [shl6 _ (by rw [h0]; omega), shl6 _ (by rw [h1]; omega), h0, h1]
    · rw [ite_eq_right (by
        simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
        exact fun h => hc ⟨UInt64.le_iff_toNat_le.1 h.1, UInt64.le_iff_toNat_le.1 h.2⟩)]
      rw [mul_def, hS, sumEq_eq, cnt_toNat 2 (by decide)]
      simp only [UInt64.reduceToNat, Wiring.contrib]
      rw [hwc, sumIdx_rangeMap, ← sumTo_mul_left]
      apply sumTo_congr
      intro k hk
      have hk' := k_lt hw 2 (by decide) k hk
      have h0 := rdk0 (env := env) (oWc (Model env)) 2 _ (oWc_toNat hw) k (by omega)
        (by simp only [UInt64.reduceToNat]; unfold oStN oSfN oScN oFwN at hb; omega)
      have h1 := rdk (env := env) (oWc (Model env)) 2 1 _ (oWc_toNat hw) k (by omega)
        (by simp only [UInt64.reduceToNat]; unfold oStN oSfN oScN oFwN at hb; omega)
      simp only [UInt64.reduceToNat] at h0 h1
      rw [add_def, eq_def, eq_def, h0, h1, u_ofNat (by omega), hword, hword]
      field_alg
  · unfold listAt
    simp only [show ((3 : UInt64) == 0) = false from rfl, show ((3 : UInt64) == 1) = false from rfl,
      show ((3 : UInt64) == 2) = false from rfl, show ((3 : UInt64) == 3) = true from rfl,
      ite_true, Bool.false_eq_true, ite_false]
    rw [mul_def, hS, sumEq_eq, cnt_toNat 3 (by decide)]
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
    rw [eq_def, h0, u_ofNat (by omega), hword]
    field_alg

/-- **The subword lists.** At `bV = 6`, `listAt` of item 4 (subword copies) and item 5 (subword
constants) is the decoded wiring's `contrib`. With `kV ≥ 6` and a table point of 12 coordinates
or more, item 4 is summed in closed form (`WiringCRuns.sumRuns_eq`, reading the diagonal tables
`hD`); otherwise each run from the run table (`runAt_eq`). Hypotheses: `WordsOk`,
`(decode w).ok` (each run of 1 to 64 bits inside the table), the run table at `tb`,
characteristic two. -/
theorem listAt_w45 (hok : (decode env.w).ok) (h2 : Char2 F) (t pre : List F) (tb wb n kV : UInt64)
    (htb : tb.toNat = t.length) (hlen : t.length + 8192 + pre.length < 2 ^ 61) (hn : 6 ≤ n.toNat)
    (hD : 6 ≤ kV.toNat → 12 ≤ n.toNat → ∃ pre' : List F, pre =
      diagList (vec env.x 6 6) (vec env.x (wb + 6) 6) 4160 ++
        diagList (vec env.x 6 6) (vec env.x (wb + 5) 6) 4160 ++ pre') :
    (listAt (H := Model env) false (t ++ tableList (vec env.x 0 6) (vec env.x wb 6) 4096 ++ pre) tb wb n 4 6 kV : F) =
      (decode env.w).contrib .subwordCopies (vec env.x 6 kV) (vec env.x 0 6) (vec env.x wb n) ∧
    (listAt (H := Model env) false (t ++ tableList (vec env.x 0 6) (vec env.x wb 6) 4096 ++ pre) tb wb n 5 6 kV : F) =
      (decode env.w).contrib .subwordFixed (vec env.x 6 kV) (vec env.x 0 6) (vec env.x wb n) := by
  have hb := oSt_lt hw
  have hlen64 : t.length + 8192 + pre.length < 2 ^ 64 := by omega
  obtain ⟨-, -, -, -, -, hsc, hsf, -⟩ := hok
  have hscd : (decode env.w).subwordCopies = (List.range (cntN env.w 4)).map fun k =>
      (wd env.w (oScN env.w + 3 * k), wd env.w (oScN env.w + 3 * k + 1), wd env.w (oScN env.w + 3 * k + 2)) := rfl
  have hrd : ∀ k, k < cntN env.w 4 → ∀ e : UInt64, e.toNat < 3 →
      (rd (Model env) (oSc (Model env) + 3 * UInt64.ofNat k + e)).toNat = wd env.w (oScN env.w + 3 * k + e.toNat) := by
    intro k hk e he
    have hk' := k_lt hw 4 (by decide) k hk
    have := rdk (env := env) (oSc (Model env)) 3 e _ (oSc_toNat hw) k (by omega)
      (by simp only [UInt64.reduceToNat]; unfold oStN oSfN at hb; omega)
    simpa only [UInt64.reduceToNat] using this
  constructor
  · unfold listAt
    simp only [show ((4 : UInt64) == 0) = false from rfl, show ((4 : UInt64) == 1) = false from rfl,
      show ((4 : UInt64) == 2) = false from rfl, show ((4 : UInt64) == 3) = false from rfl,
      show ((4 : UInt64) == 4) = true from rfl, ite_true, Bool.false_eq_true, ite_false]
    by_cases hc : 6 ≤ kV.toNat ∧ 12 ≤ n.toNat
    · rw [ite_eq_left (by
        simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
        exact ⟨UInt64.le_iff_toNat_le.2 hc.1, UInt64.le_iff_toNat_le.2 hc.2⟩)]
      obtain ⟨pre', hpre⟩ := hD hc.1 hc.2
      rw [hpre] at hlen ⊢
      have hc4 := cnt_toNat (env := env) 4 (by decide)
      simp only [UInt64.reduceToNat] at hc4
      rw [sumRuns_eq h2 (tabs_of t pre' tb wb htb hlen) n _ 3 _ kV hc.2 hc.1
          (by rw [hc4]; exact cnt_lt hw 4 (by decide))
          (fun k' hk' => by
            rw [hc4] at hk'
            have hmem := hsc _ (List.mem_map.mpr ⟨k', List.mem_range.mpr hk', rfl⟩)
            simp only at hmem
            simp only [recLen, show ((3 : UInt64) == 2) = false from rfl, Bool.false_eq_true, ite_false]
            rw [hrd k' hk' 2 (by decide)]
            exact ⟨hmem.1, hmem.2.1⟩),
        hc4]
      simp only [Wiring.contrib]
      rw [hscd, sumIdx_rangeMap]
      apply sumTo_congr
      intro k hk
      unfold recSum recRun recPos recLen
      simp only [show ((3 : UInt64) == 2) = false from rfl, Bool.false_eq_true, ite_false]
      rw [hrd k hk 0 (by decide), hrd k hk 1 (by decide), hrd k hk 2 (by decide)]
      simp only [UInt64.reduceToNat, Nat.add_zero]
    · rw [ite_eq_right (by
        simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
        exact fun h => hc ⟨UInt64.le_iff_toNat_le.1 h.1, UInt64.le_iff_toNat_le.1 h.2⟩)]
      rw [sumEq_eq, cnt_toNat 4 (by decide)]
      simp only [UInt64.reduceToNat, Wiring.contrib]
      rw [hscd, sumIdx_rangeMap]
      apply sumTo_congr
      intro k hk
      have hk' := k_lt hw 4 (by decide) k hk
      have hmem := hsc _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
      simp only at hmem
      have h0 := rdk0 (env := env) (oSc (Model env)) 3 _ (oSc_toNat hw) k (by omega)
        (by simp only [UInt64.reduceToNat]; unfold oStN oSfN at hb; omega)
      have h1 := rdk (env := env) (oSc (Model env)) 3 1 _ (oSc_toNat hw) k (by omega)
        (by simp only [UInt64.reduceToNat]; unfold oStN oSfN at hb; omega)
      have h2' := rdk (env := env) (oSc (Model env)) 3 2 _ (oSc_toNat hw) k (by omega)
        (by simp only [UInt64.reduceToNat]; unfold oStN oSfN at hb; omega)
      simp only [UInt64.reduceToNat] at h0 h1 h2'
      rw [runAt_eq _ t pre _ wb n _ _ htb hlen64 hn (by rw [h2']; exact hmem.1)
          (by rw [h2']; exact hmem.2.1),
        runAt_eq _ t pre _ wb n _ _ htb hlen64 hn (by rw [h2']; exact hmem.1) (by rw [h2']; exact hmem.2.1),
        zero_def, zero_add,
        h0, h1, h2', u_ofNat (by omega)]
      exact mul_comm _ _
  · unfold listAt
    simp only [show ((5 : UInt64) == 0) = false from rfl, show ((5 : UInt64) == 1) = false from rfl,
      show ((5 : UInt64) == 2) = false from rfl, show ((5 : UInt64) == 3) = false from rfl,
      show ((5 : UInt64) == 4) = false from rfl, ite_true, Bool.false_eq_true, ite_false]
    rw [sumEq_eq, cnt_toNat 5 (by decide)]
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
    have h2' := rdk (env := env) (oSf (Model env)) 3 2 _ (oSf_toNat hw) k (by omega)
      (by simp only [UInt64.reduceToNat]; unfold oStN at hb; omega)
    simp only [UInt64.reduceToNat] at h0 h2'
    rw [runAt_eq _ t pre _ wb n _ _ htb hlen64 hn (by rw [h2']; exact hmem.1)
        (by rw [h2']; exact hmem.2.1), zero_def, zero_add, h0, h2', u_ofNat (by omega)]
    exact mul_comm _ _

end wlists

/-! ## One block's weight -/

theorem stridedSide_count_le_one (rk rb ρ : List F) (start st st' count width : Nat) (h : count ≤ 1) :
    WiringSums.stridedSide rk rb ρ start st count width = WiringSums.stridedSide rk rb ρ start st' count width := by
  unfold WiringSums.stridedSide
  exact sumTo_congr _ (fun k hk => by rw [show k = 0 by omega, Nat.zero_mul, Nat.zero_mul])

section wblock

variable {env : Env F} (hw : WordsOk env.w) (hok : (decode env.w).ok)
include hw hok

/-- **One block's weight.** The value `blockAt` pushes for the weight at item `j` placed at base
`c` is `hiScale · contrib` of the decoded wiring's placed block, `r` the first `μ` coordinates of
the point and `ρ` the `n` after them; it appends at most `2 ^ 44 + 1` entries. Items 2 .. 5 (the
word and subword lists) read the run table, so for them the scratch list must hold it at `tb`
(`htab`, which `evalAt` discharges with `runTable_eq`; when those lists are empty no such item is
a block). `6 ≤ n` (the word kinds read `ρ_<6` and `ρ_≥6`) and `n ≤ 64` are the caller's: it
evaluates at the `bitVars` coordinates of the table point, at least 6 by `Wiring.ok`, or one more. -/
theorem blockAt_weight (h2 : Char2 F) (t' : List F) (mu n tb j c : UInt64)
    (htab : (2 ≤ j.toNat ∧ j.toNat < 6) ∨ 6 + cntN env.w 6 + cntN env.w 7 + cntN env.w 8 ≤ j.toNat →
      ∃ t pre : List F, tb.toNat = t.length ∧
      t' = t ++ tableList (vec env.x 0 6) (vec env.x mu 6) 4096 ++ pre ∧
      (12 ≤ n.toNat → 12 ≤ mu.toNat → ∃ pre' : List F, pre =
        diagList (vec env.x 6 6) (vec env.x (mu + 6) 6) 4160 ++
          diagList (vec env.x 6 6) (vec env.x (mu + 5) 6) 4160 ++
            (famTabList env (oFm (Model env) + 2) mu (nTab (Model env)).toNat ++ pre')))
    (hlen : t'.length + (2 ^ 44 + 1) ≤ 2 ^ 61) (hmu64 : mu.toNat < 64)
    (hn6 : 6 ≤ n.toNat) (hn : n.toNat ≤ 64) (hj : j.toNat < nItemsW (decode env.w))
    (it : Item) (hit : itemAt (decode env.w) j.toNat = some it) (hmu : it.vars ≤ mu.toNat) (h64 : it.vars < 64) :
    ∃ tl : List F, blockAt (H := Model env) false t' mu n tb (cnt (Model env) 6) (cnt (Model env) 7) (cnt (Model env) 8)
        (oSt (Model env)) (oSz (Model env)) (oSl (Model env)) (oFr (Model env)) j c = t' ++ tl ∧
      tl.length ≤ 2 ^ 44 + 1 ∧
      (top (H := Model env) (t' ++ tl) : F) =
        mul ((placedAt it c).hiScale (vec env.x 0 mu))
          ((decode env.w).contrib it.kind ((placedAt it c).rk (vec env.x 0 mu))
            ((placedAt it c).rb (vec env.x 0 mu)) (vec env.x mu n)) := by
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
  have hrb : (placedAt it c).rb (vec env.x 0 mu) = vec env.x 0 (itemB (Model env) j) := by
    rw [← rb_eq (env := env) mu (itemB (Model env) j) (by omega), eb]; rfl
  rw [hPk, hP, hrb]
  have ht61 : t'.length < 2 ^ 61 := by omega
  unfold blockAt
  dsimp only
  rw [itemB_def, itemK_def]
  obtain ⟨-, -, -, -, -, -, l6, l7, l8, -⟩ := decode_len env.w
  rcases itemAt_kind _ _ it hit with ⟨h1, hk⟩ | ⟨h1, h2, hk⟩ | ⟨h1, h2, hk⟩ | ⟨h1, h2, hk⟩ | ⟨h1, hk⟩
  · rw [ite_eq_left_of ((ult j 6 6 rfl).2 h1), push_def, hk]
    refine ⟨_, rfl, by simp, ?_⟩
    rw [top_append _ _ (by omega), mul_def, hhi]
    congr 1
    rcases (by omega : j.toNat = 0 ∨ j.toNat = 1 ∨ j.toNat = 2 ∨ j.toNat = 3 ∨ j.toNat = 4 ∨ j.toNat = 5)
      with e | e | e | e | e | e
    · have ej : j = 0 := UInt64.toNat_inj.mp (by rw [e]; rfl)
      subst ej; exact listAt_w0 hw _ _ _ _ _ _ _
    · have ej : j = 1 := UInt64.toNat_inj.mp (by rw [e]; rfl)
      subst ej; exact listAt_w1 hw _ _ _ _ _ _ _
    all_goals
      have hb6 : itemB (Model env) j = 6 := UInt64.toNat_inj.mp (by
        rw [eb, bVars_word _ _ it hit (by omega) (by omega)]; rfl)
      obtain ⟨t, pre, htb, hT, hdg⟩ := htab (Or.inl ⟨by omega, by omega⟩)
      have hlen8 : t.length + 8192 + pre.length < 2 ^ 61 := by
        rw [hT] at hlen; simp only [List.length_append, tableList_length] at hlen; omega
      have hD : 6 ≤ (itemK (Model env) j).toNat → 12 ≤ n.toNat → ∃ pre' : List F, pre =
          diagList (vec env.x 6 6) (vec env.x (mu + 6) 6) 4160 ++
            diagList (vec env.x 6 6) (vec env.x (mu + 5) 6) 4160 ++ pre' := fun hk hn12 => by
        obtain ⟨pre', hp⟩ := hdg hn12 (by have := congrArg UInt64.toNat hb6; simp only [UInt64.reduceToNat] at this; omega)
        exact ⟨_, hp⟩
      rw [hb6, hT]
    · have ej : j = 2 := UInt64.toNat_inj.mp (by rw [e]; rfl)
      subst ej; exact (listAt_w23 hw hok h2 t pre tb mu n _ htb hlen8 hn6 hD).1
    · have ej : j = 3 := UInt64.toNat_inj.mp (by rw [e]; rfl)
      subst ej; exact (listAt_w23 hw hok h2 t pre tb mu n _ htb hlen8 hn6 hD).2
    · have ej : j = 4 := UInt64.toNat_inj.mp (by rw [e]; rfl)
      subst ej; exact (listAt_w45 hw hok h2 t pre tb mu n _ htb hlen8 hn6 hD).1
    · have ej : j = 5 := UInt64.toNat_inj.mp (by rw [e]; rfl)
      subst ej; exact (listAt_w45 hw hok h2 t pre tb mu n _ htb hlen8 hn6 hD).2
  · -- a strided copy: two strided sides
    have n1 : ¬ j < 6 := fun h => by have := (ult j 6 6 rfl).1 h; omega
    have p2 : j < 6 + cnt (Model env) 6 := (ult _ _ _ (e6_toNat hw)).2 (by rw [l6] at h2; omega)
    rw [ite_eq_right_of_not n1, ite_eq_left_of p2, ite_eq_right_of_not (by decide), hk]
    rw [l6] at h2
    have hb := oSt_lt hw
    have hj6 : (j - 6).toNat = j.toNat - 6 := u_sub (by simp only [UInt64.reduceToNat]; omega)
    have ho : (oSt (Model env) + 6 * (j - 6)).toNat = oStN env.w + 6 * (j.toNat - 6) := by
      have hm : (6 * (j - 6)).toNat = 6 * (j.toNat - 6) := by
        rw [u_mul (by rw [hj6]; simp only [UInt64.reduceToNat]; omega), hj6]; rfl
      rw [u_add (by rw [oSt_toNat hw, hm]; omega), oSt_toNat hw, hm]
    have hoe : ∀ e : UInt64, e.toNat < 6 →
        (rd (Model env) (oSt (Model env) + 6 * (j - 6) + e)).toNat = wd env.w (oStN env.w + 6 * (j.toNat - 6) + e.toNat) :=
      fun e he => rd_toNat _ _ (by rw [u_add (by rw [ho]; omega), ho])
    have ho0 : (rd (Model env) (oSt (Model env) + 6 * (j - 6))).toNat = wd env.w (oStN env.w + 6 * (j.toNat - 6)) :=
      rd_toNat _ _ ho
    obtain ⟨tl1, e1, l1, v1⟩ := stridedSide_eq env t' (itemB (Model env) j) (itemK (Model env) j) 0
      (itemB (Model env) j) mu n (rd (Model env) (oSt (Model env) + 6 * (j - 6)))
      (rd (Model env) (oSt (Model env) + 6 * (j - 6) + 1)) (rd (Model env) (oSt (Model env) + 6 * (j - 6) + 4))
      (rd (Model env) (oSt (Model env) + 6 * (j - 6) + 5)) ht61 hn
    rw [e1]
    obtain ⟨tl2, e2, l2, v2⟩ := stridedSide_eq env (t' ++ tl1) (itemB (Model env) j) (itemK (Model env) j) 0
      (itemB (Model env) j) mu n (rd (Model env) (oSt (Model env) + 6 * (j - 6) + 2))
      (rd (Model env) (oSt (Model env) + 6 * (j - 6) + 3)) (rd (Model env) (oSt (Model env) + 6 * (j - 6) + 4))
      (rd (Model env) (oSt (Model env) + 6 * (j - 6) + 5)) (by simp only [List.length_append]; omega) hn
    rw [e2, push_def]
    refine ⟨tl1 ++ tl2 ++ [_], by simp only [List.append_assoc]; rfl, by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
    rw [List.append_assoc] at v2
    rw [show ∀ x : F, t' ++ (tl1 ++ tl2 ++ [x]) = t' ++ (tl1 ++ tl2) ++ [x] from fun x => by
        simp only [List.append_assoc],
      top_append _ _ (by simp only [List.length_append]; omega), mul_def, add_def, hhi, v1, v2]
    simp only [Wiring.contrib, decode_sc env.w _ h2]
    rw [ho0, hoe 1 (by decide), hoe 2 (by decide), hoe 3 (by decide), hoe 4 (by decide), hoe 5 (by decide)]
    simp only [UInt64.reduceToNat]
  · -- a strided zero: one strided side
    have n1 : ¬ j < 6 := fun h => by have := (ult j 6 6 rfl).1 h; omega
    have n2 : ¬ j < 6 + cnt (Model env) 6 := fun h => by
      have := (ult _ _ _ (e6_toNat hw)).1 h; rw [l6] at h1; omega
    have p3 : j < 6 + cnt (Model env) 6 + cnt (Model env) 7 :=
      (ult _ _ _ (e7_toNat hw)).2 (by rw [l6] at h1 h2; rw [l7] at h2; omega)
    rw [ite_eq_right_of_not n1, ite_eq_right_of_not n2, ite_eq_left_of p3, ite_eq_right_of_not (by decide), hk]
    rw [l6] at h1 h2 hk; rw [l7] at h2
    have hb := oSt_lt hw
    have hjz : (j - 6 - cnt (Model env) 6).toNat = j.toNat - 6 - cntN env.w 6 := by
      have c6 := cnt_toNat (env := env) 6 (by decide); simp only [UInt64.reduceToNat] at c6
      have hj6 : (j - 6).toNat = j.toNat - 6 := u_sub (by simp only [UInt64.reduceToNat]; omega)
      rw [u_sub (by rw [hj6, c6]; omega), hj6, c6]
    have ho : (oSz (Model env) + 4 * (j - 6 - cnt (Model env) 6)).toNat =
        oSzN env.w + 4 * (j.toNat - 6 - cntN env.w 6) := by
      have hm : (4 * (j - 6 - cnt (Model env) 6)).toNat = 4 * (j.toNat - 6 - cntN env.w 6) := by
        rw [u_mul (by rw [hjz]; simp only [UInt64.reduceToNat]; omega), hjz]; rfl
      rw [u_add (by rw [oSz_toNat hw, hm]; unfold oSzN; omega), oSz_toNat hw, hm]
    have hoe : ∀ e : UInt64, e.toNat < 4 →
        (rd (Model env) (oSz (Model env) + 4 * (j - 6 - cnt (Model env) 6) + e)).toNat =
          wd env.w (oSzN env.w + 4 * (j.toNat - 6 - cntN env.w 6) + e.toNat) :=
      fun e he => rd_toNat _ _ (by rw [u_add (by rw [ho]; unfold oSzN; omega), ho])
    have ho0 : (rd (Model env) (oSz (Model env) + 4 * (j - 6 - cnt (Model env) 6))).toNat =
        wd env.w (oSzN env.w + 4 * (j.toNat - 6 - cntN env.w 6)) := rd_toNat _ _ ho
    obtain ⟨tl1, e1, l1, v1⟩ := stridedSide_eq env t' (itemB (Model env) j) (itemK (Model env) j) 0
      (itemB (Model env) j) mu n (rd (Model env) (oSz (Model env) + 4 * (j - 6 - cnt (Model env) 6)))
      (rd (Model env) (oSz (Model env) + 4 * (j - 6 - cnt (Model env) 6) + 1))
      (rd (Model env) (oSz (Model env) + 4 * (j - 6 - cnt (Model env) 6) + 2))
      (rd (Model env) (oSz (Model env) + 4 * (j - 6 - cnt (Model env) 6) + 3)) ht61 hn
    rw [e1, push_def]
    refine ⟨tl1 ++ [_], by simp only [List.append_assoc]; rfl, by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
    rw [← List.append_assoc, top_append _ _ (by simp only [List.length_append]; omega), mul_def, hhi, v1, l6]
    simp only [Wiring.contrib, decode_sz env.w _ h2]
    rw [ho0, hoe 1 (by decide), hoe 2 (by decide), hoe 3 (by decide)]
    simp only [UInt64.reduceToNat]
  · -- a slice: one strided side over whole words
    rw [l6, l7] at h1 hk; rw [l6, l7, l8] at h2
    have hjn := hj
    rw [nItems_decode] at hjn
    have n1 : ¬ j < 6 := fun h => by have := (ult j 6 6 rfl).1 h; omega
    have n2 : ¬ j < 6 + cnt (Model env) 6 := fun h => by have := (ult _ _ _ (e6_toNat hw)).1 h; omega
    have n3 : ¬ j < 6 + cnt (Model env) 6 + cnt (Model env) 7 := fun h => by
      have := (ult _ _ _ (e7_toNat hw)).1 h; omega
    have p4 : j < 6 + cnt (Model env) 6 + cnt (Model env) 7 + cnt (Model env) 8 :=
      (ult _ _ _ (e8_toNat hw)).2 (by omega)
    rw [ite_eq_right_of_not n1, ite_eq_right_of_not n2, ite_eq_right_of_not n3, ite_eq_left_of p4,
      ite_eq_right_of_not (by decide), hk]
    generalize hi : j.toNat - 6 - cntN env.w 6 - cntN env.w 7 = i at h2
    have hi8 : i < cntN env.w 8 := by omega
    have hjs : (j - 6 - cnt (Model env) 6 - cnt (Model env) 7).toNat = i := by
      have c6 := cnt_toNat (env := env) 6 (by decide); have c7 := cnt_toNat (env := env) 7 (by decide)
      simp only [UInt64.reduceToNat] at c6 c7
      have hj6 : (j - 6).toNat = j.toNat - 6 := u_sub (by simp only [UInt64.reduceToNat]; omega)
      rw [u_sub (by rw [u_sub (by rw [hj6, c6]; omega), hj6, c6, c7]; omega),
        u_sub (by rw [hj6, c6]; omega), hj6, c6, c7, hi]
    have hb := oSt_lt hw
    have ho : (oSl (Model env) + 4 * (j - 6 - cnt (Model env) 6 - cnt (Model env) 7)).toNat = oSlN env.w + 4 * i := by
      have hm : (4 * (j - 6 - cnt (Model env) 6 - cnt (Model env) 7)).toNat = 4 * i := by
        rw [u_mul (by rw [hjs]; simp only [UInt64.reduceToNat]; omega), hjs]; rfl
      rw [u_add (by rw [oSl_toNat hw, hm]; unfold oSlN oSzN; omega), oSl_toNat hw, hm]
    generalize oSl (Model env) + 4 * (j - 6 - cnt (Model env) 6 - cnt (Model env) 7) = o at ho
    have hoe : ∀ e : UInt64, e.toNat < 4 → (rd (Model env) (o + e)).toNat = wd env.w (oSlN env.w + 4 * i + e.toNat) :=
      fun e he => rd_toNat _ _ (by rw [u_add (by rw [ho]; unfold oSlN oSzN; omega), ho])
    have hst : ((rd (Model env) o >>> 6) <<< 6).toNat = wd env.w (oSlN env.w + 4 * i) / 64 * 64 := by
      rw [UInt64.toNat_shiftLeft, u_shr _ _ (by decide), rd_toNat _ _ ho]
      simp only [UInt64.reduceToNat, Nat.shiftLeft_eq]
      rw [show (6 : Nat) % 64 = 6 from rfl, Nat.mod_eq_of_lt (by
        have := wd_lt env.w (oSlN env.w + 4 * i)
        have := Nat.div_mul_le_self (wd env.w (oSlN env.w + 4 * i)) 64; rw [show (2 : Nat) ^ 6 = 64 from rfl]; omega)]
    obtain ⟨tl1, e1, l1, v1⟩ := stridedSide_eq env t' (itemB (Model env) j) (itemK (Model env) j) 0
      (itemB (Model env) j) mu n ((rd (Model env) o >>> 6) <<< 6) (rd (Model env) (o + 1) * 64)
      (rd (Model env) (o + 2)) 64 ht61 hn
    rw [e1, push_def]
    refine ⟨tl1 ++ [_], by simp only [List.append_assoc]; rfl, by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
    rw [← List.append_assoc, top_append _ _ (by simp only [List.length_append]; omega), mul_def, hhi, v1]
    simp only [Wiring.contrib, decode_sl env.w _ hi8, List.length_map, List.length_range]
    rw [hst, hoe 2 (by decide)]
    simp only [UInt64.reduceToNat]
    congr 1
    -- the stride: exact when the slice has two or more words (`Wiring.ok`), irrelevant otherwise
    by_cases hc : wd env.w (oSlN env.w + 4 * i + 2) ≤ 1
    · exact stridedSide_count_le_one _ _ _ _ _ _ _ _ hc
    · have hsl := hok.2.2.2.2.2.2.2.2.2.1 _ (List.mem_of_getElem? (decode_sl env.w i hi8))
      simp only [List.length_map, List.length_range] at hsl
      rcases hsl.2.1 with h0 | hlt
      · exact absurd (congrArg List.length h0) (by simp; omega)
      · have hbveq : (decode env.w).bitVars = wd env.w 0 := rfl
        rw [hbveq] at hlt
        have hbv : wd env.w 0 ≤ 64 := hw.1
        have hsw : wd env.w (oSlN env.w + 4 * i + 1) < 2 ^ 58 := by
          have : 2 ^ (wd env.w 0 - 6) ≤ 2 ^ 58 := Nat.pow_le_pow_right (by decide) (by omega)
          have h2 : wd env.w (oSlN env.w + 4 * i + 1) ≤
              (wd env.w (oSlN env.w + 4 * i + 2) - 1) * wd env.w (oSlN env.w + 4 * i + 1) :=
            Nat.le_mul_of_pos_left _ (by omega)
          omega
        rw [u_mul (by rw [hoe 1 (by decide)]; simp only [UInt64.reduceToNat]; omega), hoe 1 (by decide)]
        rfl
  · -- a family: its value in closed form, `hiScale` folded into its records' absolute indices
    rw [l6, l7, l8] at h1 hk
    have hjn := hj
    rw [nItems_decode] at hjn
    have n1 : ¬ j < 6 := fun h => by have := (ult j 6 6 rfl).1 h; omega
    have n2 : ¬ j < 6 + cnt (Model env) 6 := fun h => by have := (ult _ _ _ (e6_toNat hw)).1 h; omega
    have n3 : ¬ j < 6 + cnt (Model env) 6 + cnt (Model env) 7 := fun h => by
      have := (ult _ _ _ (e7_toNat hw)).1 h; omega
    have n4 : ¬ j < 6 + cnt (Model env) 6 + cnt (Model env) 7 + cnt (Model env) 8 := fun h => by
      have := (ult _ _ _ (e8_toNat hw)).1 h; omega
    rw [ite_eq_right_of_not n1, ite_eq_right_of_not n2, ite_eq_right_of_not n3, ite_eq_right_of_not n4,
      ite_eq_right_of_not (by decide), push_def]
    have hi9 : j.toNat - 6 - cntN env.w 6 - cntN env.w 7 - cntN env.w 8 < famN env.w := by omega
    have hjs : (j - 6 - cnt (Model env) 6 - cnt (Model env) 7 - cnt (Model env) 8).toNat =
        j.toNat - 6 - cntN env.w 6 - cntN env.w 7 - cntN env.w 8 := by
      have c6 := cnt_toNat (env := env) 6 (by decide); have c7 := cnt_toNat (env := env) 7 (by decide)
      have c8 := cnt_toNat (env := env) 8 (by decide)
      simp only [UInt64.reduceToNat] at c6 c7 c8
      have hj6 : (j - 6).toNat = j.toNat - 6 := u_sub (by simp only [UInt64.reduceToNat]; omega)
      have hj7 : (j - 6 - cnt (Model env) 6).toNat = j.toNat - 6 - cntN env.w 6 := by
        rw [u_sub (by rw [hj6, c6]; omega), hj6, c6]
      have hj8 : (j - 6 - cnt (Model env) 6 - cnt (Model env) 7).toNat = j.toNat - 6 - cntN env.w 6 - cntN env.w 7 := by
        rw [u_sub (by rw [hj7, c7]; omega), hj7, c7]
      rw [u_sub (by rw [hj8, c8]; omega), hj8, c8]
    generalize hi : j.toNat - 6 - cntN env.w 6 - cntN env.w 7 - cntN env.w 8 = i at hk hi9 hjs
    have hmem : famAtN env.w i ∈ (decode env.w).families := List.mem_of_getElem? (decode_fam env.w i hi9)
    obtain ⟨hn0, hpne, hw1, -⟩ := hok.2.2.2.2.2.2.2.2.2.2.1 _ hmem
    -- the block's bit and index variables
    obtain ⟨hcN, hwN⟩ := item_toNat hw j (by rw [nItems_decode] at hj; exact hj)
    have hdl := decode_len env.w
    simp only [cntOf, widthOf, hdl.2.2.2.2.2.2.1, hdl.2.2.2.2.2.2.2.1, hdl.2.2.2.2.2.2.2.2.1,
      ite_eq_right_of_not (show ¬ j.toNat < 2 by omega), ite_eq_right_of_not (show ¬ j.toNat < 6 by omega),
      ite_eq_right_of_not (show ¬ j.toNat - 6 < cntN env.w 6 by omega),
      ite_eq_right_of_not (show ¬ j.toNat - 6 - cntN env.w 6 < cntN env.w 7 by omega),
      ite_eq_right_of_not (show ¬ j.toNat - 6 - cntN env.w 6 - cntN env.w 7 < cntN env.w 8 by omega)] at hcN hwN
    rw [show j.toNat - 6 - cntN env.w 6 - cntN env.w 7 - cntN env.w 8 = i by omega, decode_fam env.w i hi9] at hcN hwN
    dsimp only at hcN hwN
    rw [ite_eq_right_of_not hpne] at hcN
    rw [ite_eq_right_of_not (show ¬ (famAtN env.w i).w = 0 by omega)] at hwN
    have hB6 : (itemB (Model env) j).toNat = 6 := by unfold itemB; rw [clog_toNat, hwN]; rfl
    have hK : (itemK (Model env) j).toNat = (famAtN env.w i).pv + (famAtN env.w i).iv := by
      unfold itemK; rw [clog_toNat, hcN, ceilLog2_pow_mul _ _ hn0]; rfl
    have hv' : 6 + ((famAtN env.w i).pv + (famAtN env.w i).iv) ≤ mu.toNat := by rw [← hB6, ← hK]; exact hv
    -- the tables
    obtain ⟨t, pre, htb, hT, hdg⟩ := htab (Or.inr h1)
    have hRT : RunTab env t' tb mu := ⟨t, pre, htb, by omega, hT⟩
    have hFT : 12 ≤ n.toNat → 12 ≤ mu.toNat → FamTabs env t' tb mu := fun a b => by
      obtain ⟨pre', hp⟩ := hdg a b
      exact ⟨t, pre', htb, by omega, by rw [hT, hp]⟩
    refine ⟨[_], rfl, by simp, ?_⟩
    rw [top_append _ _ (by omega), famAt_eq h2 hw hok t' tb mu n _ c i hjs hi9 hRT hFT hn6 hn hmu64 hv', hk]
    -- the placed block's share
    rw [← rk_eq (env := env) mu (itemB (Model env) j) (itemK (Model env) j) hv,
      ← rb_eq (env := env) mu (itemB (Model env) j) (by omega), hB6, hK]
    simp only [Wiring.contrib, decode_fam env.w i hi9]
    have hd6 := vec_drop env.x 0 mu 6 (by simp only [UInt64.reduceToNat]; omega)
    have ht6 := vec_take env.x 0 mu 6 (by simp only [UInt64.reduceToNat]; omega)
    simp only [UInt64.reduceToNat, UInt64.zero_add] at hd6 ht6
    rw [famSum_hi (vec env.x 0 mu) (vec env.x mu n) (famAtN env.w i) c.toNat (by rw [vec_length]; exact hv'),
      hd6, ht6]

end wblock

/-! ## The weight -/

section weight

variable {env : Env F}

/-- When `evalAt` builds no run table (the word and subword lists are empty), no item `2 .. 5`
is a block. -/
theorem itemAt_words_none (hz : ¬ ((cnt (Model env) 2 != 0 || cnt (Model env) 3 != 0 ||
      cnt (Model env) 4 != 0 || cnt (Model env) 5 != 0 || famCount (Model env) != 0) = true))
    (j : Nat) (h1 : 2 ≤ j) (h2 : j < 6) : itemAt (decode env.w) j = none := by
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hz
  obtain ⟨⟨⟨⟨z2, z3⟩, z4⟩, z5⟩, -⟩ := hz
  have hz' : ∀ k : UInt64, k.toNat < 9 → cnt (Model env) k = 0 → cntN env.w k.toNat = 0 :=
    fun k hk e => by rw [← cnt_toNat k hk, e]; rfl
  have hc : cntN env.w j = 0 := by
    rcases (by omega : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with rfl | rfl | rfl | rfl
    · exact hz' 2 (by decide) z2
    · exact hz' 3 (by decide) z3
    · exact hz' 4 (by decide) z4
    · exact hz' 5 (by decide) z5
  unfold itemAt
  rw [ite_eq_left_of h2, listLen_decode _ _ h2, hc]
  rfl

variable (hw : WordsOk env.w) (hok : (decode env.w).ok)
include hw hok

/-- **The compiled weight is the wiring's weight.** For a scratch list below `2 ^ 59` entries,
`evalAt` with `tgt = false` at `μ = muOf` and any `n` with `6 ≤ n ≤ 64` appends at most
`2 ^ 60 + 2 ^ 48` entries and pushes `(decode w).weightAt r ρ`, `r` the first `μ` coordinates of
the point and `ρ` the `n` after them. `WiringSpec.weightAt_eq` holds for every `ρ`, so `n` need not
be `bitVars`: the transparent verifier evaluates at `bitVars` coordinates and the hiding one at one
more. Hypotheses: `WordsOk` (the receiver checks it on the words), `(decode w).ok`
(`validate_bounds` and the placement), `6 ≤ n ≤ 64` (the caller's point: `bitVars` is at least
6 by `Wiring.ok` and at most 64 by `WordsOk`), and `Char2 F` (the field is `GF(2^320)`; the copy
lists' closed form, `WiringCRuns.band_eq`, takes a difference of prefix sums as their sum). -/
theorem evalAt_weight_eq (h2 : Char2 F) (t : List F) (n : UInt64) (ht : t.length < 2 ^ 59) (hn6 : 6 ≤ n.toNat)
    (hn : n.toNat ≤ 64) :
    ∃ tail : List F, evalAt (H := Model env) false t (muOf (Model env)) n = t ++ tail ∧
      tail.length ≤ 2 ^ 60 + 2 ^ 48 ∧
      (top (H := Model env) (t ++ tail) : F) =
        (decode env.w).weightAt (vec env.x 0 (muOf (Model env))) (vec env.x (muOf (Model env)) n) := by
  have hmu := mu_toNat hw hok
  generalize muOf (Model env) = mu at hmu ⊢
  unfold evalAt
  rw [legacyFlat_eq hw]
  cases hnl : (decode env.w).legacyFlat
  · simp only [Bool.false_eq_true, ite_false, Bool.not_false, Bool.and_true]
    have htb : (Ops.len (H := Model env) t).toNat = t.length := by rw [len_def, u_ofNat (by omega)]
    let g : Placed → F := fun P => mul (P.hiScale (vec env.x 0 mu))
      ((decode env.w).contrib P.kind (P.rk (vec env.x 0 mu)) (P.rb (vec env.x 0 mu)) (vec env.x mu n))
    have hgoal : (decode env.w).weightAt (vec env.x 0 mu) (vec env.x mu n) =
        sumList ((layoutFrom 0 (decode env.w).plan).map g) := rfl
    rw [hgoal]
    have hmu64 : mu.toNat < 64 := by rw [hmu]; exact (muOf_eq hw hok).2
    have hnT : (nTab (Model env)).toNat < 2 ^ 10 := by rw [nTab_toNat hw]; exact hw.2.2.2.2.1
    by_cases hwd : (cnt (Model env) 2 != 0 || cnt (Model env) 3 != 0 || cnt (Model env) 4 != 0 ||
        cnt (Model env) 5 != 0 || famCount (Model env) != 0) = true
    · rw [ite_eq_left_of hwd, runTable_eq t mu (by omega)]
      by_cases hdg : 12 ≤ n.toNat ∧ 12 ≤ mu.toNat
      · rw [ite_eq_left_of (by
          simp only [hwd, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
          exact ⟨UInt64.le_iff_toNat_le.2 hdg.1, UInt64.le_iff_toNat_le.2 hdg.2⟩),
          diagTable_eq _ 6 (mu + 6) (by simp only [List.length_append, tableList_length]; omega),
          diagTable_eq _ 6 (mu + 5) (by simp only [List.length_append, tableList_length, diagList_length]; omega),
          famTables_eq _ _ _ _ (by simp only [List.length_append, tableList_length, diagList_length]; omega)]
        obtain ⟨tl, e1, e2, e3⟩ := walk_place hw hok hnl false mu n (Ops.len (H := Model env) t) hmu
          (t ++ tableList (vec env.x 0 6) (vec env.x mu 6) 4096 ++
            diagList (vec env.x 6 6) (vec env.x (mu + 6) 6) 4160 ++
              diagList (vec env.x 6 6) (vec env.x (mu + 5) 6) 4160 ++
                famTabList env (oFm (Model env) + 2) mu (nTab (Model env)).toNat) g (2 ^ 44 + 1)
          (by simp only [List.length_append, tableList_length, diagList_length, famTabList_length]; omega)
          (fun pre j c hl hj it hit _ hm => blockAt_weight hw hok h2 _ mu n _ j c
            (fun _ => ⟨t, diagList (vec env.x 6 6) (vec env.x (mu + 6) 6) 4160 ++
                diagList (vec env.x 6 6) (vec env.x (mu + 5) 6) 4160 ++
                  famTabList env (oFm (Model env) + 2) mu (nTab (Model env)).toNat ++ pre, htb,
              by simp only [List.append_assoc], fun _ _ => ⟨pre, by simp only [List.append_assoc]⟩⟩)
            hl hmu64 hn6 hn hj it hit hm (by omega))
        refine ⟨tableList (vec env.x 0 6) (vec env.x mu 6) 4096 ++
            diagList (vec env.x 6 6) (vec env.x (mu + 6) 6) 4160 ++
              diagList (vec env.x 6 6) (vec env.x (mu + 5) 6) 4160 ++
                famTabList env (oFm (Model env) + 2) mu (nTab (Model env)).toNat ++ tl,
          e1.trans (by simp only [List.append_assoc]),
          by simp only [List.length_append, tableList_length, diagList_length, famTabList_length]; omega, ?_⟩
        simp only [List.append_assoc] at e3 ⊢; exact e3
      · rw [ite_eq_right_of_not (by
          simp only [hwd, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
          exact fun h => hdg ⟨UInt64.le_iff_toNat_le.1 h.1, UInt64.le_iff_toNat_le.1 h.2⟩)]
        obtain ⟨tl, e1, e2, e3⟩ := walk_place hw hok hnl false mu n (Ops.len (H := Model env) t) hmu
          (t ++ tableList (vec env.x 0 6) (vec env.x mu 6) 4096) g (2 ^ 44 + 1)
          (by simp only [List.length_append, tableList_length]; omega)
          (fun pre j c hl hj it hit _ hm => blockAt_weight hw hok h2 _ mu n _ j c
            (fun _ => ⟨t, pre, htb, rfl, fun h1 h2 => absurd ⟨h1, h2⟩ hdg⟩) hl hmu64 hn6 hn hj it hit hm (by omega))
        rw [List.append_assoc] at e1 e3
        exact ⟨_, e1, by simp only [List.length_append, tableList_length]; omega, e3⟩
    · rw [ite_eq_right_of_not hwd]
      rw [ite_eq_right_of_not (by simp only [Bool.and_eq_true]; exact fun h => hwd h.1.1)]
      have hf0 : famN env.w = 0 := by
        rw [← famCount_toNat hw]
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hwd
        rw [hwd.2]; rfl
      obtain ⟨tl, e1, e2, e3⟩ := walk_place hw hok hnl false mu n (Ops.len (H := Model env) t) hmu t g
        (2 ^ 44 + 1) (by omega)
        (fun pre j c hl hj it hit _ hm => blockAt_weight hw hok h2 _ mu n _ j c
          (fun h => by
            rcases h with ⟨h1, h2⟩ | h1
            · rw [itemAt_words_none hwd _ h1 h2] at hit; cases hit
            · rw [nItems_decode, hf0] at hj; omega)
          hl hmu64 hn6 hn hj it hit hm (by omega))
      exact ⟨tl, e1, by omega, e3⟩
  · simp only [ite_true]
    refine ⟨_, push_def _ _, by simp, ?_⟩
    rw [top_append _ _ (by omega)]
    unfold Wiring.weightAt
    rw [legacy_place hnl _ (by rw [vec_length, hmu])
      (fun K rk rb => (decode env.w).contrib K rk rb (vec env.x mu n))]
    simp only [Wiring.contrib]
    obtain ⟨e0, -⟩ := decode_len env.w
    have h0 := cnt_lt hw 0 (by decide)
    have hb := oSt_lt hw
    have c0 := cnt_toNat (env := env) 0 (by decide); simp only [UInt64.reduceToNat] at c0
    rw [add_def, sum_eq, sum_eq, cnt_toNat 0 (by decide), cnt_toNat 1 (by decide)]
    simp only [UInt64.reduceToNat]
    rw [show (decode env.w).equal = (List.range (cntN env.w 0)).map fun k =>
        (wd env.w (10 + 2 * k), wd env.w (10 + 2 * k + 1)) from rfl,
      show (decode env.w).fixed = (List.range (cntN env.w 1)).map fun k =>
        (wd env.w (oFxN env.w + 2 * k), decide (wd env.w (oFxN env.w + 2 * k + 1) ≠ 0)) from rfl,
      sumIdx_rangeMap, sumIdx_rangeMap, List.length_map, List.length_range]
    congr 1
    · apply sumTo_congr
      intro k hk
      have hk' := k_lt hw 0 (by decide) k hk
      have g1 := rdk (env := env) 10 2 1 10 rfl k (by omega) (by simp only [UInt64.reduceToNat]; omega)
      have g0 := rdk0 (env := env) 10 2 10 rfl k (by omega) (by simp only [UInt64.reduceToNat]; omega)
      simp only [UInt64.reduceToNat] at g0 g1
      rw [mul_def, add_def, eq_def, eq_def, eq_def, g0, g1, u_ofNat (by omega)]
    · apply sumTo_congr
      intro k hk
      have hk' := k_lt hw 1 (by decide) k hk
      have g0 := rdk0 (env := env) (oFx (Model env)) 2 _ (oFx_toNat hw) k (by omega)
        (by simp only [UInt64.reduceToNat]; unfold oStN oSfN oScN oFwN oWcN at hb; omega)
      simp only [UInt64.reduceToNat] at g0
      have hidx : (cnt (Model env) 0 + UInt64.ofNat k).toNat = cntN env.w 0 + k := by
        rw [u_add (by rw [c0, u_ofNat (by omega)]; omega), c0, u_ofNat (by omega)]
      rw [mul_def, eq_def, eq_def, hidx, g0]

/-- **What the compiled code computes.** In characteristic two and at the table point's
`bitVars` coordinates `ρ`, the weight `evalAt` pushes (`sw_wiring_weight`) is the multilinear
extension at `ρ` of `Spine.Wiring.wiringWeight (decode w).constraints r`, the weight table of the
expanded constraint list at the drawn `r`, and the target it pushes (`sw_wiring_target`, at `n = 0`)
is `wiringTarget (decode w).constraints r`. Hypotheses: `WordsOk` (the receiver checks it on the
words), `(decode w).ok` (`validate_bounds` and the placement), `Char2 F` (the field is
`GF(2^320)`), and `n = bitVars` (the caller's point). Outside the proof: that the Rust operations
compute what the model instance `WiringCSound.instModel` says (the kernel contract in
`dsig-v2/crates/dsig-slab/src/wiring_lean.rs`: field products and sums, `eq` tables, a scratch list
that refuses a stale token), and that `wiring_lean::words` writes the layout `decode` reads. -/
theorem evalAt_mle (h2 : Char2 F) (t : List F) (n : UInt64) (ht : t.length < 2 ^ 59)
    (hn : n.toNat = (decode env.w).bitVars) :
    (∃ tail : List F, evalAt (H := Model env) false t (muOf (Model env)) n = t ++ tail ∧
      tail.length ≤ 2 ^ 60 + 2 ^ 48 ∧
      (top (H := Model env) (t ++ tail) : F) =
        mle (Dsig.Spine.Wiring.wiringWeight (decode env.w).constraints (vec env.x 0 (muOf (Model env))))
          (vec env.x (muOf (Model env)) n)) ∧
    (∃ tail : List F, evalAt (H := Model env) true t (muOf (Model env)) 0 = t ++ tail ∧
      tail.length ≤ 2 ^ 17 ∧
      (top (H := Model env) (t ++ tail) : F) =
        Dsig.Spine.Wiring.wiringTarget (decode env.w).constraints (vec env.x 0 (muOf (Model env)))) := by
  have hr : (vec env.x 0 (muOf (Model env))).length = (decode env.w).place.2 := by
    rw [vec_length, mu_toNat hw hok]; rfl
  have hρ : (vec env.x (muOf (Model env)) n).length = (decode env.w).bitVars := by rw [vec_length, hn]
  obtain ⟨tl, e1, e2, e3⟩ := evalAt_weight_eq hw hok h2 t n ht (by rw [hn]; exact hok.1) (by rw [hn]; exact hw.1)
  obtain ⟨tl', f1, f2, f3⟩ := evalAt_target_eq hw hok t 0 ht
  exact ⟨⟨tl, e1, e2, by rw [e3, weightAt_eq_mle h2 _ hok _ _ hr hρ]⟩,
    ⟨tl', f1, f2, by rw [f3, target_eq h2 _ hok _ hr]⟩⟩

end weight

#assert_std_axioms listAt_w23 listAt_w45 blockAt_weight evalAt_target_eq evalAt_weight_eq evalAt_mle

end Dsig.Verifier.WiringCEval
