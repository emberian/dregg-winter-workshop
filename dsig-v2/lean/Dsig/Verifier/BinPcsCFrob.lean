import Dsig.Verifier.BinPcsCFinal

/-! # The compiled `RingFrobCoeffs` and `W~(r')` are `BinPcsVerify`'s

At the model instance (`BinPcsCModel.instModel`):

* `dualW_eq`, `dualYw_eq`: the compiled literals are `dualBasis` and the masks of `dualYFrob`
  (checked by the kernel);
* `powGo_model`, `sTabGo_model`, `pushT_model`, `pushCoef_model`, `frobCoeffsC_model`: the compiled
  `RingFrobCoeffs::new(powers_alpha(alpha))` pushes, last, the 320 coefficients of
  `frobCoeffs (powersAlpha alpha)`, after 389 other values, and appends to the word list.

`Dsig.Verifier.BinPcsCWEval` goes on to `RingFrobCoeffs::eval` and `W~(r')`. -/

namespace Dsig.Verifier.BinPcsCFrob

set_option autoImplicit false

open Dsig.Verifier.BinPcsC
open Dsig.Verifier.BinPcsCModel
open Dsig.Verifier.BinPcsCLoops
open Dsig.Verifier.BinPcsCCols (toNat_small ofNat_add ofNat_mul)
open Dsig.Verifier.BinPcsCSigma (ofNat_add_one)
open Dsig.Verifier.BinPcsCFinal (getD_block getD_prefix gd_lt)
open Dsig.Spine.BinPcsVerify
open Dsig.BinField Dsig.Piop CommRingOps
open Dsig.Emit.Duplex (Permutation)

/-- The compiled trace-dual basis is `dualBasis`. -/
theorem dualW_eq : ∀ u : Fin 64, GF2_64.ofNat (dualW (UInt64.ofNat u.val)).toNat = dualBasis.getD u.val zero := by
  decide +kernel

/-- The compiled masks are `dualYFrob`'s, bit by bit. -/
theorem dualYw_eq : ∀ b v d : Fin 5, ((dualYw (UInt64.ofNat b.val) (UInt64.ofNat v.val) >>> UInt64.ofNat d.val) &&& 1 == 1) =
    ((dualYFrob b.val).getD v.val 0).testBit d.val := by
  decide +kernel

theorem sqIterG_succ : ∀ (n : Nat) (x : GF2_64), sqIterG (n + 1) x = mul (sqIterG n x) (sqIterG n x)
  | 0, _ => rfl
  | n + 1, x => by
    show sqIterG (n + 1) (mul x x) = _
    rw [sqIterG_succ n (mul x x)]; rfl

theorem ofNat_val (x : GF2_64) : GF2_64.ofNat x.val = x := GF2_64.ext (Nat.mod_eq_of_lt x.isLt)

theorem ofNat_toNat_val (x : GF2_64) : GF2_64.ofNat (UInt64.ofNat x.val).toNat = x := by
  rw [toNat_small x.isLt, ofNat_val]

theorem foldl_filterMap (c : Nat → Bool) (g : Nat → E) : ∀ (L : List Nat) (acc : E),
    (L.filterMap fun d => if c d then some (g d) else none).foldl add acc =
      L.foldl (fun acc d => if c d then add acc (g d) else acc) acc
  | [], _ => rfl
  | d :: L, acc => by
    by_cases h : c d
    · simp only [List.filterMap_cons, h, ↓reduceIte, List.foldl_cons]; exact foldl_filterMap c g L _
    · simp only [List.filterMap_cons, h, Bool.false_eq_true, ↓reduceIte, List.foldl_cons]
      exact foldl_filterMap c g L _

theorem foldl_flatMap {β : Type} (F : β → List E) : ∀ (L : List β) (acc : E),
    (L.flatMap F).foldl add acc = L.foldl (fun acc v => (F v).foldl add acc) acc
  | [], _ => rfl
  | v :: L, acc => by rw [List.flatMap_cons, List.foldl_append, foldl_flatMap F L]; rfl

theorem foldl_congr_mem {β : Type} (f g : E → β → E) : ∀ (L : List β) (acc : E),
    (∀ x ∈ L, ∀ a, f a x = g a x) → L.foldl f acc = L.foldl g acc
  | [], _, _ => rfl
  | x :: L, acc, h => by
    rw [List.foldl_cons, List.foldl_cons, h x List.mem_cons_self acc]
    exact foldl_congr_mem f g L _ fun y hy => h y (List.mem_cons_of_mem x hy)

/-- `f` applied `n` times. -/
def itr (f : E → E) : Nat → E → E
  | 0, x => x
  | n + 1, x => itr f n (f x)

theorem itr_succ' (f : E → E) : ∀ (d : Nat) (x : E), itr f (d + 1) x = f (itr f d x)
  | 0, _ => rfl
  | d + 1, x => by show itr f (d + 1) (f x) = _; rw [itr_succ' f d (f x)]; rfl

theorem iterList_getD (f : E → E) : ∀ (n d : Nat) (x : E), d < n → (iterList f n x).getD d zero = itr f d x
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, 0, x, _ => rfl
  | n + 1, d + 1, x, h => by
    show (iterList f n (f x)).getD d zero = _
    rw [iterList_getD f n d (f x) (by omega)]; rfl

variable [Permutation] (words : List Nat) (pf : Proof) (claims : List (List E × E))

local notation "W" => V words pf claims

/-- **The compiled powers**: `powGo` pushes `powList`. -/
theorem powGo_model (alpha : W) : ∀ (n : Nat) (cur : W) (tk : Tok), n < 2 ^ 63 →
    BinPcsC.powGo (H := W) alpha cur (UInt64.ofNat n) tk = { tk with s := tk.s ++ powList n (show E from cur) (show E from alpha) }
  | 0, _, tk, _ => by rw [BinPcsC.powGo]; simp only [not_lt_zero', ↓reduceDIte]; simp [powList]
  | n + 1, cur, tk, hn => by
    obtain ⟨hp, hs⟩ := toNat_ofNat_succ_pred (n := n) (by omega)
    rw [BinPcsC.powGo]
    simp only [hp, ↓reduceDIte]
    rw [hs, powGo_model alpha n _ _ (by omega), m_push]
    simp only [powList, List.append_assoc]
    rfl

/-- **The compiled dual words pushed**: `dualW u` for `u < 64`. -/
theorem pushDual_model (tk : Tok) :
    pushDual (H := W) 0 64 tk = { tk with ws := tk.ws ++ (List.range 64).map fun u => dualW (UInt64.ofNat u) } := by
  have hF : ∀ i n (t : Tok), pushDual (H := W) i n t =
      if 0 < n then pushDual (H := W) (i + 1) (n - 1) { t with ws := t.ws ++ [dualW i] } else t := by
    intro i n t; rw [pushDual]; rfl
  rw [show (64 : UInt64) = UInt64.ofNat 64 from rfl, acc_loop (fun i n t => pushDual (H := W) i n t) _ hF 64 0 tk
    (by decide), foldl_pushW, UInt64.toNat_zero, ← List.range_eq_range']

/-- The row `a` of dual words: `dual_u^(2^a)` as words. -/
def row (a : Nat) : List UInt64 := (List.range 64).map fun u => UInt64.ofNat (sqIterG a (dualBasis.getD u zero)).val

omit [Permutation] in
theorem row_zero : (List.range 64).map (fun u => dualW (UInt64.ofNat u)) = row 0 := by
  apply List.map_congr_left
  intro u hu
  rw [List.mem_range] at hu
  apply UInt64.toNat_inj.1
  rw [toNat_small (GF2_64.isLt _)]
  have h := dualW_eq ⟨u, hu⟩
  show _ = (dualBasis.getD u zero).val
  rw [← h]; exact (Nat.mod_eq_of_lt (UInt64.toNat_lt _)).symm

/-- **The compiled squares of a row**: the words of row `a + 1`. -/
theorem sqW_model (t0 : Tok) (wpre : List UInt64) (a : Nat) (hws : t0.ws = wpre ++ row a)
    (hw : wpre.length + 64 < 2 ^ 32) :
    Ops.sqW (H := W) t0 (UInt64.ofNat wpre.length) 64 = { t0 with ws := t0.ws ++ row (a + 1) } := by
  have hF : ∀ i n (t : Tok), sqWM t0 (UInt64.ofNat wpre.length) i n t =
      if 0 < n then sqWM t0 (UInt64.ofNat wpre.length) (i + 1) (n - 1)
        { t with ws := t.ws ++ [Ops.gmul W (Ops.getW (H := W) t0 (UInt64.ofNat wpre.length + i))
          (Ops.getW (H := W) t0 (UInt64.ofNat wpre.length + i))] } else t := by
    intro i n t; rw [sqWM]; rfl
  show sqWM t0 (UInt64.ofNat wpre.length) 0 64 t0 = _
  rw [show (64 : UInt64) = UInt64.ofNat 64 from rfl, acc_loop (fun i n t => sqWM t0 (UInt64.ofNat wpre.length) i n t)
    _ hF 64 0 t0 (by decide), foldl_pushW, UInt64.toNat_zero, ← List.range_eq_range']
  congr 2
  unfold row
  apply List.map_congr_left
  intro u hu
  rw [List.mem_range] at hu
  have e : Ops.getW (H := W) t0 (UInt64.ofNat wpre.length + UInt64.ofNat u) =
      UInt64.ofNat (sqIterG a (dualBasis.getD u zero)).val := by
    rw [m_getW, ofNat_add, toNat_small (by omega), hws, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    simp [row, hu]
  show UInt64.ofNat (mul (GF2_64.ofNat (Ops.getW (H := W) t0 (UInt64.ofNat wpre.length + UInt64.ofNat u)).toNat)
    (GF2_64.ofNat (Ops.getW (H := W) t0 (UInt64.ofNat wpre.length + UInt64.ofNat u)).toNat)).val = _
  rw [e, ofNat_toNat_val, sqIterG_succ]

/-- `s_tab[a]` (`frobCoeffs`). -/
def sTabM (pows : List E) (a : Nat) : E :=
  esum ((List.range 64).map fun u => mulG (pows.getD u zero) (sqIterG a (dualBasis.getD u zero)))

/-- **The compiled `s_tab`** from row `a`: `sTabGo` pushes `s_tab[a], …, s_tab[a + n - 1]`. -/
theorem sTabGo_model (bP : Nat) (P : List E) (hbP32 : bP + 64 < 2 ^ 32) :
    ∀ (n a : Nat) (tk : Tok) (wpre : List UInt64), tk.ws = wpre ++ row a → bP + 64 ≤ tk.s.length →
      (∀ u < 64, tk.s.getD (bP + u) zero = P.getD u zero) → wpre.length + 64 * (n + 1) < 2 ^ 32 →
      ∃ wsx, wsx.length = 64 * n ∧ sTabGo (H := W) (UInt64.ofNat bP) (UInt64.ofNat wpre.length) (UInt64.ofNat n) tk =
        { tk with s := tk.s ++ (List.range' a n).map (sTabM P), ws := tk.ws ++ wsx }
  | 0, a, tk, wpre, _, _, _, _ => ⟨[], rfl, by rw [sTabGo]; simp only [not_lt_zero', ↓reduceDIte]; simp⟩
  | n + 1, a, tk, wpre, hws, hbP, hP, hwl => by
    obtain ⟨hp, hs⟩ := toNat_ofNat_succ_pred (n := n) (by omega)
    rw [sTabGo]
    simp only [hp, ↓reduceDIte]
    rw [hs]
    -- the dot product of row `a`
    have hdot : (show E from Ops.dot (H := W) tk (UInt64.ofNat bP) (UInt64.ofNat wpre.length) 64 Ops.zero) = sTabM P a := by
      have hF : ∀ u n (acc : E), dotM tk (UInt64.ofNat bP) (UInt64.ofNat wpre.length) u n acc =
          if 0 < n then dotM tk (UInt64.ofNat bP) (UInt64.ofNat wpre.length) (u + 1) (n - 1)
            (add acc (mulG (show E from Ops.get (H := W) tk (UInt64.ofNat bP + u))
              (GF2_64.ofNat (Ops.getW (H := W) tk (UInt64.ofNat wpre.length + u)).toNat))) else acc := by
        intro u n acc
        rw [dotM]
        rfl
      have hl := acc_loop (α := E) (fun u n acc => dotM tk (UInt64.ofNat bP) (UInt64.ofNat wpre.length) u n acc)
        (fun u acc => add acc (mulG (show E from Ops.get (H := W) tk (UInt64.ofNat bP + u))
              (GF2_64.ofNat (Ops.getW (H := W) tk (UInt64.ofNat wpre.length + u)).toNat))) (fun u n acc => hF u n acc)
        64 0 zero (by decide)
      show dotM tk (UInt64.ofNat bP) (UInt64.ofNat wpre.length) 0 64 zero = _
      rw [show (64 : UInt64) = UInt64.ofNat 64 from rfl]
      refine hl.trans ?_
      unfold sTabM esum
      rw [UInt64.toNat_zero, ← List.range_eq_range', List.foldl_map]
      apply foldl_congr_mem
      intro u hu acc
      rw [List.mem_range] at hu
      have e1 : Ops.get (H := W) tk (UInt64.ofNat bP + UInt64.ofNat u) = (P.getD u zero : E) := by
        rw [m_get, ofNat_add, toNat_small (by omega)]; exact hP u hu
      have e2 : Ops.getW (H := W) tk (UInt64.ofNat wpre.length + UInt64.ofNat u) =
          UInt64.ofNat (sqIterG a (dualBasis.getD u zero)).val := by
        rw [m_getW, ofNat_add, toNat_small (by omega), hws, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
        simp [row, hu]
      show add acc (mulG (show E from Ops.get (H := W) tk (UInt64.ofNat bP + UInt64.ofNat u))
        (GF2_64.ofNat (Ops.getW (H := W) tk (UInt64.ofNat wpre.length + UInt64.ofNat u)).toNat)) = _
      rw [e2, ofNat_toNat_val]
      erw [e1]
    have hpush : Ops.push tk (Ops.dot (H := W) tk (UInt64.ofNat bP) (UInt64.ofNat wpre.length) 64 Ops.zero) =
        { tk with s := tk.s ++ [sTabM P a] } := by
      rw [m_push]; erw [hdot]
    rw [hpush]
    have hlw : Ops.lenW (H := W) ({ tk with s := tk.s ++ [sTabM P a] } : Tok) = UInt64.ofNat (wpre ++ row a).length := by
      rw [m_lenW]; show UInt64.ofNat tk.ws.length = _; rw [hws]
    rw [hlw, sqW_model words pf claims ({ tk with s := tk.s ++ [sTabM P a] } : Tok) wpre a hws (by omega)]
    have hrl : (row a).length = 64 := by simp [row]
    obtain ⟨wsx, hwl, hwsx⟩ := sTabGo_model bP P hbP32 n (a + 1)
      { ({ tk with s := tk.s ++ [sTabM P a] } : Tok) with ws := ({ tk with s := tk.s ++ [sTabM P a] } : Tok).ws ++ row (a + 1) }
      (wpre ++ row a) (by show tk.ws ++ row (a + 1) = _; rw [hws])
      (by simp; omega)
      (fun u hu => by
        show (tk.s ++ [sTabM P a]).getD (bP + u) zero = _
        rw [getD_prefix _ _ _ (by omega), hP u hu])
      (by simp [hrl]; omega)
    refine ⟨row (a + 1) ++ wsx, by rw [List.length_append, hwl]; simp only [row, List.length_map, List.length_range]; omega, hwsx.trans ?_⟩
    simp only [List.append_assoc, List.range'_succ, List.map_cons, List.singleton_append]

/-- **The compiled `Y`-multiples summed under a mask** (`t_tab`'s inner sum). -/
theorem tInner_model (c : Nat → Bool) (m : UInt64) (hm : ∀ d < 5, ((m >>> UInt64.ofNat d) &&& 1 == 1) = c d)
    (x0 : E) : ∀ (n d : Nat) (x acc : W), d + n ≤ 5 → (show E from x) = itr mulY d x0 →
      (show E from tInner (H := W) x m (UInt64.ofNat d) (UInt64.ofNat n) acc) =
        (List.range' d n).foldl (fun acc d => if c d then add acc (itr mulY d x0) else acc) (show E from acc)
  | 0, _, _, _, _, _ => by rw [tInner]; simp only [not_lt_zero', ↓reduceDIte]; rfl
  | n + 1, d, x, acc, hdn, hx => by
    obtain ⟨hp, hs⟩ := toNat_ofNat_succ_pred (n := n) (by omega)
    rw [tInner]
    simp only [hp, ↓reduceDIte]
    rw [hs, ofNat_add_one, hm d (by omega)]
    refine (tInner_model c m hm x0 n (d + 1) (Ops.mulY x) _ (by omega)
      (by show mulY (show E from x) = _; rw [hx, itr_succ'])).trans ?_
    rw [List.range'_succ]
    show _ = List.foldl (fun acc d => if c d = true then add acc (itr mulY d x0) else acc)
      (if c d = true then add (show E from acc) (itr mulY d x0) else (show E from acc)) (List.range' (d + 1) n)
    congr 1
    by_cases hcd : c d
    · simp only [hcd, ↓reduceIte]; show add (show E from acc) (show E from x) = _; rw [hx]
    · simp only [hcd, Bool.false_eq_true, ↓reduceIte]; rfl

/-- `t_tab[b]` (`frobCoeffs`) over the powers `P`. -/
def tTabM (P : List E) (b : Nat) : E :=
  esum ((List.range 5).flatMap fun v => (List.range 5).filterMap fun d =>
    if ((dualYFrob b).getD v 0).testBit d then
      some ((((List.range 5).map fun v => iterList mulY 5 (P.getD (64 * v) zero)).getD v []).getD d zero)
    else none)

/-- **The compiled `t_tab[b]`** from the powers at `bP`. -/
theorem tOuter_model (t0 : Tok) (bP : Nat) (P : List E) (hbP : bP + 320 < 2 ^ 32)
    (hP : ∀ u < 320, t0.s.getD (bP + u) zero = P.getD u zero) (b : Nat) (hb : b < 5) :
    (show E from tOuter (H := W) t0 (UInt64.ofNat bP) (UInt64.ofNat b) 0 5 Ops.zero) = tTabM P b := by
  have hF : ∀ v n (acc : W), (show E from tOuter (H := W) t0 (UInt64.ofNat bP) (UInt64.ofNat b) v n acc) =
      if 0 < n then (show E from tOuter (H := W) t0 (UInt64.ofNat bP) (UInt64.ofNat b) (v + 1) (n - 1)
        (tInner (H := W) (Ops.get (H := W) t0 (UInt64.ofNat bP + 64 * v)) (dualYw (UInt64.ofNat b) v) 0 5 acc))
      else (show E from acc) := by
    intro v n acc; rw [tOuter]; rfl
  have hl := acc_loop (α := W) (fun v n acc => tOuter (H := W) t0 (UInt64.ofNat bP) (UInt64.ofNat b) v n acc)
    (fun v acc => tInner (H := W) (Ops.get (H := W) t0 (UInt64.ofNat bP + 64 * v)) (dualYw (UInt64.ofNat b) v) 0 5 acc)
    (fun v n acc => hF v n acc) 5 0 Ops.zero (by decide)
  rw [show (5 : UInt64) = UInt64.ofNat 5 from rfl]
  refine (congrArg (fun x : W => (show E from x)) hl).trans ?_
  unfold tTabM esum
  rw [foldl_flatMap, UInt64.toNat_zero, ← List.range_eq_range']
  -- the outer sum, claim by claim of the masks
  suffices h : ∀ (L : List Nat) (acc : W), (∀ v ∈ L, v < 5) →
      (show E from L.foldl (fun acc j => tInner (H := W) (Ops.get (H := W) t0 (UInt64.ofNat bP + 64 * UInt64.ofNat j))
        (dualYw (UInt64.ofNat b) (UInt64.ofNat j)) 0 5 acc) acc) =
      L.foldl (fun acc v => ((List.range 5).filterMap fun d =>
        if ((dualYFrob b).getD v 0).testBit d then
          some ((((List.range 5).map fun v => iterList mulY 5 (P.getD (64 * v) zero)).getD v []).getD d zero)
        else none).foldl add acc) (show E from acc) by
    exact h (List.range 5) Ops.zero (fun v hv => List.mem_range.1 hv)
  intro L
  induction L with
  | nil => intro acc _; rfl
  | cons v L ih =>
    intro acc hL
    have hv : v < 5 := hL v List.mem_cons_self
    refine (ih _ (fun w hw => hL w (List.mem_cons_of_mem v hw))).trans ?_
    conv => rhs; rw [List.foldl_cons]
    congr 1
    rw [foldl_filterMap]
    have hx : (show E from Ops.get (H := W) t0 (UInt64.ofNat bP + 64 * UInt64.ofNat v)) = itr mulY 0 (P.getD (64 * v) zero) := by
      show t0.s.getD (UInt64.ofNat bP + 64 * UInt64.ofNat v).toNat zero = _
      rw [show (64 : UInt64) = UInt64.ofNat 64 from rfl, ofNat_mul, ofNat_add, toNat_small (by omega), hP _ (by omega)]
      rfl
    have hti := tInner_model words pf claims (fun d => ((dualYFrob b).getD v 0).testBit d)
      (dualYw (UInt64.ofNat b) (UInt64.ofNat v))
      (fun d hd => dualYw_eq ⟨b, hb⟩ ⟨v, hv⟩ ⟨d, hd⟩) (P.getD (64 * v) zero) 5 0
      (Ops.get (H := W) t0 (UInt64.ofNat bP + 64 * UInt64.ofNat v)) acc (by omega) hx
    rw [show (0 : UInt64) = UInt64.ofNat 0 from rfl]
    refine hti.trans ?_
    rw [← List.range_eq_range']
    apply foldl_congr_mem
    intro d hd a
    rw [List.mem_range] at hd
    have hget : (((List.range 5).map fun v => iterList mulY 5 (P.getD (64 * v) zero)).getD v []).getD d zero =
        itr mulY d (P.getD (64 * v) zero) := by
      have h1 : ((List.range 5).map fun v => iterList mulY 5 (P.getD (64 * v) zero)).getD v [] =
          iterList mulY 5 (P.getD (64 * v) zero) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv]; rfl
      rw [h1]
      exact iterList_getD mulY 5 d _ hd
    rw [hget]

/-- **The compiled `t_tab`** pushed, `b, …, b + n - 1`, from the powers at `bP`. -/
theorem pushT_model (bP : Nat) (P : List E) (hbP : bP + 320 < 2 ^ 32) : ∀ (n b : Nat) (tk : Tok),
    bP + 320 ≤ tk.s.length → (∀ u < 320, tk.s.getD (bP + u) zero = P.getD u zero) → b + n ≤ 5 →
    pushT (H := W) (UInt64.ofNat bP) (UInt64.ofNat b) (UInt64.ofNat n) tk =
      { tk with s := tk.s ++ (List.range' b n).map (tTabM P) }
  | 0, _, tk, _, _, _ => by rw [pushT]; simp only [not_lt_zero', ↓reduceDIte]; simp
  | n + 1, b, tk, hl, hP, hbn => by
    obtain ⟨hp, hs⟩ := toNat_ofNat_succ_pred (n := n) (by omega)
    rw [pushT]
    simp only [hp, ↓reduceDIte]
    rw [hs, ofNat_add_one, m_push]
    have ht := tOuter_model words pf claims tk bP P hbP hP b (by omega)
    rw [pushT_model bP P hbP n (b + 1) _ (by simp; omega) (fun u hu => by
      show (tk.s ++ _).getD (bP + u) zero = _
      rw [getD_prefix _ _ _ (by omega), hP u hu]) (by omega)]
    simp only [List.append_assoc, List.range'_succ, List.map_cons]
    show ({ tk with s := tk.s ++ ((show E from tOuter (H := W) tk (UInt64.ofNat bP) (UInt64.ofNat b) 0 5 Ops.zero) ::
      List.map (tTabM P) (List.range' (b + 1) n)) } : Tok) = _
    rw [ht]

/-- **The compiled coefficients pushed**: `c_i = t_tab[i % 5] s_tab[i % 64]`. -/
theorem pushCoef_model (t0 : Tok) (P : List E) (bT bS : Nat) (hb : bT + 5 + bS + 64 < 2 ^ 32)
    (hT : ∀ j < 5, t0.s.getD (bT + j) zero = tTabM P j) (hS : ∀ a < 64, t0.s.getD (bS + a) zero = sTabM P a)
    (tk : Tok) :
    pushCoef (H := W) t0 (UInt64.ofNat bT) (UInt64.ofNat bS) 0 320 tk =
      { tk with s := tk.s ++ (List.range 320).map fun i => mul (tTabM P (i % 5)) (sTabM P (i % 64)) } := by
  have hF : ∀ i n (t : Tok), pushCoef (H := W) t0 (UInt64.ofNat bT) (UInt64.ofNat bS) i n t =
      if 0 < n then pushCoef (H := W) t0 (UInt64.ofNat bT) (UInt64.ofNat bS) (i + 1) (n - 1)
        { t with s := t.s ++ [show E from (Ops.mul (Ops.get (H := W) t0 (UInt64.ofNat bT + i % 5))
          (Ops.get (H := W) t0 (UInt64.ofNat bS + i % 64)) : W)] } else t := by
    intro i n t; rw [pushCoef]; rfl
  rw [show (320 : UInt64) = UInt64.ofNat 320 from rfl, acc_loop (fun i n t => pushCoef (H := W) t0 (UInt64.ofNat bT)
    (UInt64.ofNat bS) i n t) _ hF 320 0 tk (by decide), foldl_push, UInt64.toNat_zero, ← List.range_eq_range']
  apply congrArg (fun L => ({ tk with s := tk.s ++ L } : Tok))
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  have e5 : (UInt64.ofNat bT + UInt64.ofNat i % 5).toNat = bT + i % 5 := by
    rw [show (5 : UInt64) = UInt64.ofNat 5 from rfl, UInt64.toNat_add, UInt64.toNat_mod, toNat_small (by omega),
      toNat_small (by omega), toNat_small (by omega)]
    have := Nat.mod_lt i (show 0 < 5 by decide); exact Nat.mod_eq_of_lt (by omega)
  have e64 : (UInt64.ofNat bS + UInt64.ofNat i % 64).toNat = bS + i % 64 := by
    rw [show (64 : UInt64) = UInt64.ofNat 64 from rfl, UInt64.toNat_add, UInt64.toNat_mod, toNat_small (by omega),
      toNat_small (by omega), toNat_small (by omega)]
    have := Nat.mod_lt i (show 0 < 64 by decide); exact Nat.mod_eq_of_lt (by omega)
  show mul (t0.s.getD (UInt64.ofNat bT + UInt64.ofNat i % 5).toNat zero)
    (t0.s.getD (UInt64.ofNat bS + UInt64.ofNat i % 64).toNat zero) = _
  rw [e5, e64, hT _ (Nat.mod_lt _ (by decide)), hS _ (Nat.mod_lt _ (by decide))]

omit [Permutation] in
theorem powList_length : ∀ (n : Nat) (c a : E), (powList n c a).length = n
  | 0, _, _ => rfl
  | n + 1, c, a => by simp [powList, powList_length n]

omit [Permutation] in
/-- `frobCoeffs` over the powers `P`, entry by entry. -/
theorem frobCoeffs_toList (α : E) :
    (frobCoeffs (powersAlpha α)).toList =
      (List.range 320).map fun i => mul (tTabM (powList 320 one α) (i % 5)) (sTabM (powList 320 one α) (i % 64)) := by
  have hg : ∀ u, (powersAlpha α).getD u zero = (powList 320 one α).getD u zero := by
    intro u
    unfold powersAlpha
    simp only [Array.getD, List.getD_eq_getElem?_getD, List.size_toArray]
    split
    · rename_i h; rw [List.getElem?_eq_getElem h]; rfl
    · rename_i h; rw [List.getElem?_eq_none (by omega)]; rfl
  unfold frobCoeffs
  simp only [Array.toList_map]
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  have h5 : i % 5 < 5 := Nat.mod_lt _ (by decide)
  have h64 : i % 64 < 64 := Nat.mod_lt _ (by decide)
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h5, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range h64]
  simp only [Option.map_some, Option.getD_some, tTabM, sTabM, hg]

/-- **The compiled `RingFrobCoeffs::new(powers_alpha(alpha))`** pushes, last, the 320
coefficients of `frobCoeffs (powersAlpha alpha)`, after 389 other values, and appends 4,160 words to
the word list. -/
theorem frobCoeffsC_model (alpha : W) (tk : Tok) (hl : tk.s.length < 2 ^ 30) (hw : tk.ws.length < 2 ^ 30) :
    ∃ mid wsx, mid.length = 389 ∧ wsx.length = 4160 ∧ frobCoeffsC (H := W) alpha tk =
      { tk with s := tk.s ++ mid ++ (frobCoeffs (powersAlpha (show E from alpha))).toList, ws := tk.ws ++ wsx } := by
  have h1 : BinPcsC.powGo (H := W) alpha Ops.one 320 tk = { tk with s := tk.s ++ powList 320 one (show E from alpha) } :=
    powGo_model words pf claims alpha 320 Ops.one tk (by decide)
  rw [frobCoeffs_toList]
  generalize hPd : powList 320 one (show E from alpha) = P at h1
  have hPl : P.length = 320 := by rw [← hPd]; exact powList_length 320 _ _
  have h2 : pushDual (H := W) 0 64 ({ tk with s := tk.s ++ P } : Tok) = { tk with s := tk.s ++ P, ws := tk.ws ++ row 0 } := by
    rw [pushDual_model, row_zero]
  obtain ⟨wsx, hwl3, h3⟩ := sTabGo_model words pf claims tk.s.length P (by omega) 64 0
    { tk with s := tk.s ++ P, ws := tk.ws ++ row 0 } tk.ws rfl (by simp [hPl])
    (fun u hu => by show (tk.s ++ _).getD (tk.s.length + u) zero = _; rw [getD_block]) (by omega)
  generalize hSd : (List.range' 0 64).map (sTabM P) = S at h3
  have hSl : S.length = 64 := by rw [← hSd]; simp
  have hP320 : ∀ u < 320, (tk.s ++ P ++ S).getD (tk.s.length + u) zero = P.getD u zero := by
    intro u hu
    rw [List.append_assoc, getD_block, getD_prefix _ _ _ (by rw [hPl]; exact hu)]
  have h4 := pushT_model words pf claims tk.s.length P (by omega) 5 0 { tk with s := (tk.s ++ P ++ S), ws := tk.ws ++ row 0 ++ wsx }
    (by simp [hPl, hSl]) hP320 (by decide)
  generalize hTd : (List.range' 0 5).map (tTabM P) = T at h4
  have hTl : T.length = 5 := by rw [← hTd]; simp
  have h5 := pushCoef_model words pf claims { tk with s := (tk.s ++ P ++ S ++ T), ws := tk.ws ++ row 0 ++ wsx } P
    (tk.s.length + 320 + 64) (tk.s.length + 320) (by omega)
    (fun j hj => by
      show (tk.s ++ P ++ S ++ T).getD _ zero = _
      rw [show tk.s.length + 320 + 64 + j = (tk.s ++ P ++ S).length + j by simp [hPl, hSl], getD_block, ← hTd,
        List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range' hj]
      simp)
    (fun a ha => by
      show (tk.s ++ P ++ S ++ T).getD _ zero = _
      rw [getD_prefix (tk.s ++ P ++ S) T _ (by simp [hPl, hSl]; omega),
        show tk.s.length + 320 + a = (tk.s ++ P).length + a by simp [hPl], getD_block, ← hSd,
        List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range' ha]
      simp)
  refine ⟨P ++ S ++ T, row 0 ++ wsx, by simp [hPl, hSl, hTl], by simp [row, hwl3], ?_⟩
  unfold frobCoeffsC
  dsimp only
  rw [m_len]
  erw [h1, h2]
  rw [m_lenW, m_len]
  erw [h3]
  rw [m_len]
  erw [h4]
  dsimp only
  simp only [List.length_append, hPl, hSl]
  erw [h5]
  simp only [List.append_assoc]

#assert_std_axioms dualW_eq dualYw_eq powGo_model pushDual_model row_zero sqW_model sTabGo_model tInner_model
  tOuter_model pushT_model pushCoef_model frobCoeffs_toList frobCoeffsC_model

end Dsig.Verifier.BinPcsCFrob
