import Dsig.Verifier.BinPcsCSigma
import Dsig.Spine.BinPcsVerifyEval

/-! # The compiled `P_low~(r_tail)` is `BinPcsVerify.finalEvalOf`

At the model instance (`BinPcsCModel.instModel`):

* `butterfly_eq_map`, `pairsOf_eq_map`: `butterfly` and `pairsOf` entry by entry;
* `bfly_model`, `hcGo_model`: the compiled layers push `butterfly` of the block before, and
  their last block is `hcLayers`;
* `mleLayer_model`, `mleGo_model`: the compiled folds push the `mleEval` layers, the value last;
* `finalEvalC_model`: `finalEvalC` pushes, last, `finalEvalOf fv fin rTail` of the proof's final
  polynomial at the coins' first coordinates the scratch list holds. -/

namespace Dsig.Verifier.BinPcsCFinal

set_option autoImplicit false

open Dsig.Verifier.BinPcsC
open Dsig.Verifier.BinPcsCModel
open Dsig.Verifier.BinPcsCLoops
open Dsig.Verifier.BinPcsCCols (toNat_small ofNat_add ofNat_mul)
open Dsig.Verifier.BinPcsCSigma (ofNat_add_one)
open Dsig.Spine.BinPcsVerify
open Dsig.Spine.BinPcsVerifyEval (butterfly_block length_pairsOf)
open Dsig.BinField Dsig.Piop CommRingOps
open Dsig.Emit.Duplex (Permutation)

theorem gd_lt (l : List E) (i : Nat) (h : i < l.length) : l.getD i zero = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

/-- One block of `butterfly h`, entry by entry. -/
theorem bfly_block_map (h : Nat) (X : List E) (hX : X.length = 2 * h) :
    (List.range (2 * h)).map (fun i => if i % (2 * h) < h then X.getD i zero else add (X.getD i zero) (X.getD (i - h) zero)) =
      X.take h ++ List.zipWith add (X.drop h) (X.take h) := by
  apply List.ext_getElem
  · simp [hX]; omega
  intro i h1 h2
  have hi : i < 2 * h := by simpa using h1
  rw [List.getElem_map, List.getElem_range, Nat.mod_eq_of_lt hi]
  by_cases hih : i < h
  · rw [List.getElem_append_left (by simp [hX]; omega), List.getElem_take]
    simp only [hih, ↓reduceIte]
    exact gd_lt X i (by omega)
  · rw [List.getElem_append_right (by simp [hX]; omega), List.getElem_zipWith, List.getElem_drop, List.getElem_take]
    simp only [hih, ↓reduceIte]
    have hl : (X.take h).length = h := by simp [hX]; omega
    simp only [hl]
    rw [gd_lt X i (by omega), gd_lt X (i - h) (by omega)]
    congr 2 <;> omega

theorem getD_block' (pre v : List E) (i : Nat) : (pre ++ v).getD (pre.length + i) zero = v.getD i zero := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), List.getD_eq_getElem?_getD]
  congr 2; omega

/-- `butterfly h` entry by entry, on whole blocks of `2h`. -/
theorem butterfly_eq_map (h : Nat) (hh : 0 < h) : ∀ (m : Nat) (v : List E), v.length = m * (2 * h) →
    butterfly h v = (List.range v.length).map fun i =>
      if i % (2 * h) < h then v.getD i zero else add (v.getD i zero) (v.getD (i - h) zero)
  | 0, v, hv => by
    have : v = [] := List.eq_nil_of_length_eq_zero (by simpa using hv)
    subst this; rfl
  | m + 1, v, hv => by
    have hX : (v.take (2 * h)).length = 2 * h := by rw [List.length_take, hv]; simp [Nat.succ_mul]
    have hR : (v.drop (2 * h)).length = m * (2 * h) := by rw [List.length_drop, hv, Nat.succ_mul]; omega
    have hsplit := List.take_append_drop (2 * h) v
    generalize hXd : v.take (2 * h) = X at hX hsplit
    generalize hBd : v.drop (2 * h) = B at hR hsplit
    subst hsplit
    rw [butterfly_block h _ _ hX hh, butterfly_eq_map h hh m _ hR, List.length_append, hX, List.range_add,
      List.map_append, List.map_map]
    congr 1
    · rw [← bfly_block_map h X hX]
      apply List.map_congr_left
      intro i hi
      rw [List.mem_range] at hi
      have e1 : (X ++ B).getD i zero = X.getD i zero := by
        rw [gd_lt _ i (by simp; omega), gd_lt X i (by omega), List.getElem_append_left]
      have e2 : (X ++ B).getD (i - h) zero = X.getD (i - h) zero := by
        rw [gd_lt _ (i - h) (by simp; omega), gd_lt X (i - h) (by omega), List.getElem_append_left]
      rw [e1, e2]
    · apply List.map_congr_left
      intro i hi
      rw [List.mem_range] at hi
      simp only [Function.comp]
      have hmod : (2 * h + i) % (2 * h) = i % (2 * h) := by rw [Nat.add_mod_left]
      have e1 : (X ++ B).getD (2 * h + i) zero = B.getD i zero := by
        rw [← hX, getD_block']
      rw [hmod, e1]
      by_cases hc : i % (2 * h) < h
      · simp only [hc, ↓reduceIte]
      · have hih : h ≤ i := by have := Nat.mod_le i (2 * h); omega
        have e2 : (X ++ B).getD (2 * h + i - h) zero = B.getD (i - h) zero := by
          rw [show 2 * h + i - h = X.length + (i - h) by omega, getD_block']
        simp only [hc, ↓reduceIte, e2]

/-- `pairsOf` entry by entry. -/
theorem pairsOf_eq_map : ∀ v : List E, pairsOf v = (List.range (v.length / 2)).map fun j =>
    (v.getD (2 * j) zero, v.getD (2 * j + 1) zero)
  | [] => rfl
  | [_] => by simp [pairsOf]
  | a :: b :: v => by
    rw [pairsOf, pairsOf_eq_map v]
    simp only [List.length_cons, show (v.length + 1 + 1) / 2 = v.length / 2 + 1 by omega, List.range_succ_eq_map,
      List.map_cons, List.map_map]
    congr 1

variable [Permutation] (words : List Nat) (pf : Proof) (claims : List (List E × E))

local notation "W" => V words pf claims

omit [Permutation] in
theorem getD_block (pre v : List E) (i : Nat) : (pre ++ v).getD (pre.length + i) zero = v.getD i zero := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), List.getD_eq_getElem?_getD]
  congr 2; omega

/-- **The compiled final coefficients pushed**: the first `n` of the proof's final polynomial. -/
theorem pushFin_model (n : Nat) (hn : n < 2 ^ 63) (tk : Tok) :
    pushFin (H := W) 0 (UInt64.ofNat n) tk = { tk with s := tk.s ++ (List.range n).map (pf.final.getD · zero) } := by
  have hF : ∀ i n (t : Tok), pushFin (H := W) i n t =
      if 0 < n then pushFin (H := W) (i + 1) (n - 1) { t with s := t.s ++ [show E from Ops.pext (H := W) 3 i] }
      else t := by
    intro i n t; rw [pushFin]; rfl
  rw [acc_loop (fun i n t => pushFin (H := W) i n t) (fun j (t : Tok) => { t with s := t.s ++ [show E from Ops.pext (H := W) 3 j] })
    hF n 0 tk (by simp; omega), foldl_push (fun j => show E from Ops.pext (H := W) 3 (UInt64.ofNat j)),
    UInt64.toNat_zero, ← List.range_eq_range']
  congr 2
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  show pextM pf 3 (UInt64.ofNat j) = _
  simp only [pextM, show (3 : UInt64) ≠ 0 from by decide, show (3 : UInt64) ≠ 1 from by decide,
    show (3 : UInt64) ≠ 2 from by decide, ↓reduceIte, toNat_small (show j < 2 ^ 64 by omega)]

/-- **One compiled butterfly layer** of the block `v` at `b` pushes `butterfly half v`. -/
theorem bfly_model (t0 : Tok) (pre v : List E) (hs : t0.s = pre ++ v) (half m : Nat) (hh : 0 < half)
    (hv : v.length = m * (2 * half)) (hb : pre.length + v.length + 2 * half < 2 ^ 62) (tk : Tok) :
    bflyM t0 (UInt64.ofNat pre.length) (UInt64.ofNat half) 0 (UInt64.ofNat v.length) tk =
      { tk with s := tk.s ++ butterfly half v } := by
  have hF : ∀ i n (t : Tok), bflyM t0 (UInt64.ofNat pre.length) (UInt64.ofNat half) i n t =
      if 0 < n then bflyM t0 (UInt64.ofNat pre.length) (UInt64.ofNat half) (i + 1) (n - 1)
        { t with s := t.s ++ [if i % (2 * UInt64.ofNat half) < UInt64.ofNat half then
            t0.s.getD (UInt64.ofNat pre.length + i).toNat zero
          else add (t0.s.getD (UInt64.ofNat pre.length + i).toNat zero)
            (t0.s.getD (UInt64.ofNat pre.length + i - UInt64.ofNat half).toNat zero)] }
      else t := by
    intro i n t; rw [bflyM]; rfl
  rw [acc_loop (fun i n t => bflyM t0 (UInt64.ofNat pre.length) (UInt64.ofNat half) i n t) _ hF v.length 0 tk
    (by simp; omega), foldl_push, UInt64.toNat_zero, ← List.range_eq_range', butterfly_eq_map half hh m v hv]
  congr 2
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  have hb' : (UInt64.ofNat pre.length + UInt64.ofNat i).toNat = pre.length + i := by
    rw [ofNat_add, toNat_small (by omega)]
  have hc : (UInt64.ofNat i % (2 * UInt64.ofNat half) < UInt64.ofNat half) = (i % (2 * half) < half) := by
    apply propext
    rw [show (2 : UInt64) = UInt64.ofNat 2 from rfl, ofNat_mul, UInt64.lt_iff_toNat_lt, UInt64.toNat_mod,
      toNat_small (by omega), toNat_small (by omega), toNat_small (by omega)]
  by_cases hci : i % (2 * half) < half
  · have hcu : UInt64.ofNat i % (2 * UInt64.ofNat half) < UInt64.ofNat half := hc ▸ hci
    simp only [hcu, hci, ↓reduceIte]
    show t0.s.getD (UInt64.ofNat pre.length + UInt64.ofNat i).toNat zero = _
    rw [hb', hs, getD_block]
  · have hcu : ¬ (UInt64.ofNat i % (2 * UInt64.ofNat half) < UInt64.ofNat half) := hc ▸ hci
    simp only [hcu, hci, ↓reduceIte]
    have hih : half ≤ i := by
      have := Nat.mod_le i (2 * half); omega
    have hb'' : (UInt64.ofNat pre.length + UInt64.ofNat i - UInt64.ofNat half).toNat = pre.length + (i - half) := by
      rw [ofNat_add, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by
        rw [toNat_small (by omega), toNat_small (by omega)]; omega)), toNat_small (by omega), toNat_small (by omega)]
      omega
    show add (t0.s.getD (UInt64.ofNat pre.length + UInt64.ofNat i).toNat zero)
      (t0.s.getD (UInt64.ofNat pre.length + UInt64.ofNat i - UInt64.ofNat half).toNat zero) = _
    rw [hb', hb'', hs, getD_block, getD_block]

/-- The layers `hcGo` pushes: `butterfly h v`, then the layers of that at `2 h`. -/
def layers : Nat → Nat → List E → List E
  | 0, _, _ => []
  | n + 1, h, v => butterfly h v ++ layers n (2 * h) (butterfly h v)

omit [Permutation] in
theorem butterfly_length (h m : Nat) (hh : 0 < h) (v : List E) (hv : v.length = m * (2 * h)) :
    (butterfly h v).length = v.length := by
  have := (Dsig.Spine.BinPcsVerifyEval.butterfly_append h hh m v [] (by simpa using hv)).2
  exact this

omit [Permutation] in
/-- The block before the layers and the layers end in `hcLayers`. -/
theorem layers_split (N : Nat) : ∀ (n h : Nat) (v : List E), 0 < h → v.length = N → (∃ m, N = m * (2 ^ n * h)) →
    ∃ X, v ++ layers n h v = X ++ hcLayers n h v ∧ X.length = N * n
  | 0, _, v, _, _, _ => ⟨[], by simp [layers, hcLayers], by simp⟩
  | n + 1, h, v, hh, hv, ⟨m, hm⟩ => by
    have hv2 : v.length = (m * 2 ^ n) * (2 * h) := by
      rw [hv, hm, Nat.pow_succ]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    have hbl := butterfly_length h (m * 2 ^ n) hh v hv2
    obtain ⟨X, hX, hXl⟩ := layers_split N n (2 * h) (butterfly h v) (by omega) (by rw [hbl, hv])
      ⟨m, by rw [hm, Nat.pow_succ]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]⟩
    refine ⟨v ++ X, ?_, by simp [hXl, hv, Nat.mul_succ]; omega⟩
    show v ++ (butterfly h v ++ layers n (2 * h) (butterfly h v)) = (v ++ X) ++ hcLayers n (2 * h) (butterfly h v)
    rw [hX, List.append_assoc]

omit [Permutation] in
theorem layers_length (N : Nat) : ∀ (n h : Nat) (v : List E), 0 < h → v.length = N → (∃ m, N = m * (2 ^ n * h)) →
    (layers n h v).length = N * n
  | 0, _, _, _, _, _ => by simp [layers]
  | n + 1, h, v, hh, hv, ⟨m, hm⟩ => by
    have hv2 : v.length = (m * 2 ^ n) * (2 * h) := by
      rw [hv, hm, Nat.pow_succ]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    have hbl := butterfly_length h (m * 2 ^ n) hh v hv2
    rw [layers, List.length_append, hbl, layers_length N n (2 * h) (butterfly h v) (by omega) (by rw [hbl, hv])
      ⟨m, by rw [hm, Nat.pow_succ]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]⟩, hv, Nat.mul_succ]
    omega

/-- **The compiled `hcLayers`**: from the block `v` (of `N` entries, the last on the scratch list)
`hcGo` pushes the layers. -/
theorem hcGo_model (N : Nat) (hN : N < 2 ^ 40) : ∀ (n h : Nat) (pre v : List E) (tk : Tok), tk.s = pre ++ v →
    0 < h → v.length = N → (∃ m, N = m * (2 ^ n * h)) → h ≤ N → pre.length + N * (n + 1) < 2 ^ 61 →
    hcGo (H := W) (UInt64.ofNat pre.length) (UInt64.ofNat N) (UInt64.ofNat h) (UInt64.ofNat n) tk =
      { tk with s := tk.s ++ layers n h v }
  | 0, h, pre, v, tk, _, _, _, _, _, _ => by
    rw [hcGo]; simp only [not_lt_zero', ↓reduceDIte]; simp [layers]
  | n + 1, h, pre, v, tk, hs, hh, hv, ⟨m, hm⟩, hhN, hb => by
    have hn1 : n + 1 < 2 ^ 64 := by
      have := Nat.le_mul_of_pos_left (n + 1 + 1) (show 0 < N by omega); omega
    obtain ⟨hp, hsub⟩ := toNat_ofNat_succ_pred (n := n) hn1
    rw [hcGo]
    simp only [hp, ↓reduceDIte]
    rw [hsub]
    have hv2 : v.length = (m * 2 ^ n) * (2 * h) := by
      rw [hv, hm, Nat.pow_succ]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    have hbl := butterfly_length h (m * 2 ^ n) hh v hv2
    have hbf0 := bfly_model tk pre v hs h (m * 2 ^ n) hh hv2 (by
      rw [hv]; have : 2 * h ≤ 2 * N := by omega
      have : N * (n + 1 + 1) = N * (n + 1) + N := Nat.mul_succ _ _
      omega) tk
    rw [hv] at hbf0
    have hbf : Ops.bfly (H := W) tk (UInt64.ofNat pre.length) (UInt64.ofNat h) (UInt64.ofNat N) =
        { tk with s := tk.s ++ butterfly h v } := hbf0
    rw [hbf, ofNat_add, show (2 : UInt64) * UInt64.ofNat h = UInt64.ofNat (2 * h) from ofNat_mul 2 h]
    have hpre : pre.length + N = (pre ++ v).length := by simp [hv]
    rw [hpre]
    have hN2 : 2 * h ≤ N := by
      rcases m with _ | m
      · simp at hm; omega
      · rw [hm, Nat.pow_succ]
        have : 2 * h ≤ 2 ^ n * 2 * h := by
          have : 1 ≤ 2 ^ n := Nat.one_le_two_pow; rw [Nat.mul_assoc]
          exact Nat.le_mul_of_pos_left _ (by omega)
        calc 2 * h ≤ 2 ^ n * 2 * h := this
          _ ≤ (m + 1) * (2 ^ n * 2 * h) := Nat.le_mul_of_pos_left _ (by omega)
    rw [hcGo_model N hN n (2 * h) (pre ++ v) (butterfly h v) _ (by rw [hs]) (by omega) (by rw [hbl, hv])
      ⟨m, by rw [hm, Nat.pow_succ]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]⟩ hN2
      (by simp [hv]; rw [Nat.mul_succ] at hb; omega)]
    simp [layers, List.append_assoc]

/-- **One compiled `mleEval` step** at `r` of the block `v` at `b` pushes its pairs' folds. -/
theorem mleLayer_model (t0 : Tok) (pre v : List E) (hs : t0.s = pre ++ v) (r : W)
    (hb : pre.length + v.length < 2 ^ 62) (tk : Tok) :
    mleLayer (H := W) t0 (UInt64.ofNat pre.length) r 0 (UInt64.ofNat (v.length / 2)) tk =
      { tk with s := tk.s ++ (pairsOf v).map fun (a, b) => add a (mul (show E from r) (sub b a)) } := by
  have hF : ∀ j n (t : Tok), mleLayer (H := W) t0 (UInt64.ofNat pre.length) r j n t =
      if 0 < n then mleLayer (H := W) t0 (UInt64.ofNat pre.length) r (j + 1) (n - 1)
        { t with s := t.s ++ [show E from (Ops.add (Ops.get (H := W) t0 (UInt64.ofNat pre.length + 2 * j))
          (Ops.mul r (Ops.add (Ops.get (H := W) t0 (UInt64.ofNat pre.length + 2 * j + 1))
            (Ops.get (H := W) t0 (UInt64.ofNat pre.length + 2 * j)))) : W)] }
      else t := by
    intro j n t; rw [mleLayer]; rfl
  rw [acc_loop (fun j n t => mleLayer (H := W) t0 (UInt64.ofNat pre.length) r j n t) _ hF _ 0 tk
    (by simp; omega), foldl_push, UInt64.toNat_zero, ← List.range_eq_range', pairsOf_eq_map, List.map_map]
  congr 2
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  have e0 : (UInt64.ofNat pre.length + 2 * UInt64.ofNat j).toNat = pre.length + 2 * j := by
    rw [show (2 : UInt64) = UInt64.ofNat 2 from rfl, ofNat_mul, ofNat_add, toNat_small (by omega)]
  have e1 : (UInt64.ofNat pre.length + 2 * UInt64.ofNat j + 1).toNat = pre.length + (2 * j + 1) := by
    rw [show (2 : UInt64) = UInt64.ofNat 2 from rfl, ofNat_mul, ofNat_add, ofNat_add_one, toNat_small (by omega)]
    omega
  show add (t0.s.getD (UInt64.ofNat pre.length + 2 * UInt64.ofNat j).toNat zero)
    (mul (show E from r) (add (t0.s.getD (UInt64.ofNat pre.length + 2 * UInt64.ofNat j + 1).toNat zero)
      (t0.s.getD (UInt64.ofNat pre.length + 2 * UInt64.ofNat j).toNat zero))) = _
  rw [e0, e1, hs, getD_block, getD_block, Function.comp]
  dsimp only
  rw [sub_eq_add']

omit [Permutation] in
theorem getD_prefix (pre v : List E) (i : Nat) (h : i < pre.length) : (pre ++ v).getD i zero = pre.getD i zero := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h, List.getD_eq_getElem?_getD]

/-- **The compiled `mleEval`** of the block `v` (the last on the scratch list, after `pre`) at
the coordinates `rc j, …, rc (j + n - 1)` the scratch list holds at `rb + 2 j`: its folds pushed,
its value last. -/
theorem mleGo_model (rb : Nat) (rc : Nat → E) : ∀ (n j : Nat) (pre v : List E) (tk : Tok), tk.s = pre ++ v →
    (∀ j', j ≤ j' → j' < j + n → rb + 2 * j' < pre.length ∧ pre.getD (rb + 2 * j') zero = rc j') →
    pre.length + 2 * v.length < 2 ^ 61 → j + n < 2 ^ 32 →
    ∃ mid, mid.length ≤ v.length ∧ mleGo (H := W) (UInt64.ofNat rb) (UInt64.ofNat j) (UInt64.ofNat n)
        (UInt64.ofNat pre.length) (UInt64.ofNat v.length) tk =
          { tk with s := tk.s ++ mid ++ [mleEval v ((List.range' j n).map rc)] }
  | 0, j, pre, v, tk, hs, _, hb, _ => by
    refine ⟨[], Nat.zero_le _, ?_⟩
    rw [mleGo]
    simp only [not_lt_zero', ↓reduceDIte]
    show { tk with s := tk.s ++ [show E from ((if UInt64.ofNat v.length == 0 then Ops.zero else
      Ops.get (H := W) tk (UInt64.ofNat pre.length)) : W)] } = _
    simp only [List.append_nil, List.range'_zero, List.map_nil, mleEval]
    congr 3
    rcases v with _ | ⟨a, v⟩
    · rfl
    · have hne : (UInt64.ofNat (a :: v).length == 0) = false := by
        rw [beq_eq_false_iff_ne]; intro h
        have := congrArg UInt64.toNat h
        rw [toNat_small (by simp at hb ⊢; omega)] at this; simp at this
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      show tk.s.getD (UInt64.ofNat pre.length).toNat zero = _
      rw [toNat_small (by omega), hs, show pre.length = pre.length + 0 from rfl, getD_block]
      rfl
  | n + 1, j, pre, v, tk, hs, hrc, hb, hjn => by
    obtain ⟨hp, hsub⟩ := toNat_ofNat_succ_pred (n := n) (by omega)
    rw [mleGo]
    simp only [hp, ↓reduceDIte]
    rw [hsub, ofNat_add_one]
    obtain ⟨hj1, hj2⟩ := hrc j (Nat.le_refl _) (by omega)
    have hr : Ops.get (H := W) tk (UInt64.ofNat rb + 2 * UInt64.ofNat j) = (rc j : E) := by
      rw [m_get, show (2 : UInt64) = UInt64.ofNat 2 from rfl, ofNat_mul, ofNat_add, toNat_small (by omega), hs,
        getD_prefix _ _ _ hj1, hj2]
    have hhalf : UInt64.ofNat v.length / 2 = UInt64.ofNat (v.length / 2) := by
      apply UInt64.toNat_inj.1
      rw [UInt64.toNat_div, toNat_small (by omega), toNat_small (by omega)]; rfl
    rw [hhalf]
    have hl := mleLayer_model words pf claims tk pre v hs (Ops.get (H := W) tk (UInt64.ofNat rb + 2 * UInt64.ofNat j))
      (by omega) tk
    rw [hl]
    have hv' : ((pairsOf v).map fun (ab : E × E) => add ab.1 (mul (show E from
        Ops.get (H := W) tk (UInt64.ofNat rb + 2 * UInt64.ofNat j)) (sub ab.2 ab.1))).length = v.length / 2 := by
      rw [List.length_map, length_pairsOf]
    rw [← hv', show UInt64.ofNat pre.length + UInt64.ofNat v.length = UInt64.ofNat (pre ++ v).length by
      rw [ofNat_add, List.length_append]]
    obtain ⟨mid, hml, hmid⟩ := mleGo_model rb rc n (j + 1) (pre ++ v)
      ((pairsOf v).map fun (ab : E × E) => add ab.1 (mul (show E from
        Ops.get (H := W) tk (UInt64.ofNat rb + 2 * UInt64.ofNat j)) (sub ab.2 ab.1)))
      { tk with s := tk.s ++ (pairsOf v).map fun (ab : E × E) => add ab.1 (mul (show E from
        Ops.get (H := W) tk (UInt64.ofNat rb + 2 * UInt64.ofNat j)) (sub ab.2 ab.1)) } (by rw [hs]) (fun j' h1 h2 => by
        obtain ⟨a1, a2⟩ := hrc j' (by omega) (by omega)
        exact ⟨by simp; omega, by rw [getD_prefix _ _ _ a1, a2]⟩)
      (by simp [List.length_append, List.length_map, length_pairsOf]; omega) (by omega)
    refine ⟨(pairsOf v).map (fun (ab : E × E) => add ab.1 (mul (show E from
        Ops.get (H := W) tk (UInt64.ofNat rb + 2 * UInt64.ofNat j)) (sub ab.2 ab.1))) ++ mid, ?_, hmid.trans ?_⟩
    · simp only [List.length_append, List.length_map, length_pairsOf] at hml ⊢; omega
    simp only [List.append_assoc, List.range'_succ, List.map_cons, mleEval]
    erw [hr]

/-- **The compiled `P_low~(r_tail)`** (`finalEvalOf`): from a scratch list holding the
coordinates `rc j` at `rb + 2 j`, `finalEvalC` pushes `finalEvalOf fv pf.final` at them, last,
after at most `2^fv (fv + 2)` other values. -/
theorem finalEvalC_model (fv : Nat) (hfv : fv ≤ 16) (hfin : 2 ^ fv ≤ pf.final.length) (rb n : Nat) (rc : Nat → E)
    (tk : Tok) (hrc : ∀ j < n, rb + 2 * j < tk.s.length ∧ tk.s.getD (rb + 2 * j) zero = rc j)
    (hlen : tk.s.length < 2 ^ 40) (hn : n < 2 ^ 32) :
    ∃ mid, mid.length ≤ 2 ^ fv * (fv + 2) ∧ finalEvalC (H := W) (UInt64.ofNat rb) (UInt64.ofNat fv) (UInt64.ofNat n) tk =
      { tk with s := tk.s ++ mid ++ [finalEvalOf fv pf.final ((List.range n).map rc)] } := by
  have hp16' : 2 ^ fv ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) hfv
  have hN : ((1 : UInt64) <<< UInt64.ofNat fv) = UInt64.ofNat (2 ^ fv) := by
    apply UInt64.toNat_inj.1
    rw [UInt64.toNat_shiftLeft, toNat_small (show fv < 2 ^ 64 by omega), UInt64.toNat_one,
      Nat.mod_eq_of_lt (show fv < 64 by omega), Nat.one_shiftLeft, Nat.mod_eq_of_lt (show 2 ^ fv < 2 ^ 64 by omega),
      toNat_small (show 2 ^ fv < 2 ^ 64 by omega)]
  have hp16 : 2 ^ fv ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) hfv
  have hp1 : 1 ≤ 2 ^ fv := Nat.one_le_two_pow
  unfold finalEvalC
  simp only [hN]
  rw [m_len, pushFin_model words pf claims (2 ^ fv) (by omega)]
  generalize hv0 : (List.range (2 ^ fv)).map (pf.final.getD · zero) = v0
  have hv0l : v0.length = 2 ^ fv := by rw [← hv0]; simp
  have hhc := hcGo_model words pf claims (2 ^ fv) (by omega) fv 1 tk.s v0 { tk with s := tk.s ++ v0 } rfl
    (by decide) hv0l ⟨1, by simp⟩ hp1 (by
      have : 2 ^ fv * (fv + 1) ≤ 2 ^ 16 * 17 := Nat.mul_le_mul hp16 (by omega)
      omega)
  erw [hhc]
  obtain ⟨X, hX, hXl⟩ := layers_split (2 ^ fv) fv 1 v0 (by decide) hv0l ⟨1, by simp⟩
  have hhcl : (hcLayers fv 1 v0).length = 2 ^ fv := Dsig.Spine.BinPcsVerifyEval.length_hcLayers fv v0 hv0l
  have hs' : ({ tk with s := tk.s ++ v0 } : Tok).s ++ layers fv 1 v0 = (tk.s ++ X) ++ hcLayers fv 1 v0 := by
    show tk.s ++ v0 ++ layers fv 1 v0 = _
    rw [List.append_assoc, hX, List.append_assoc]
  have hb : UInt64.ofNat tk.s.length + UInt64.ofNat (2 ^ fv) * UInt64.ofNat fv = UInt64.ofNat (tk.s ++ X).length := by
    rw [ofNat_mul, ofNat_add, List.length_append, hXl]
  rw [hb, ← hhcl]
  obtain ⟨mid, hml, hmid⟩ := mleGo_model words pf claims rb rc n 0 (tk.s ++ X) (hcLayers fv 1 v0)
    { ({ tk with s := tk.s ++ v0 } : Tok) with s := ({ tk with s := tk.s ++ v0 } : Tok).s ++ layers fv 1 v0 } hs'
    (fun j' _ h2 => by
      obtain ⟨a1, a2⟩ := hrc j' (by omega)
      exact ⟨by simp; omega, by rw [getD_prefix _ _ _ a1, a2]⟩)
    (by
      have : 2 ^ fv * fv ≤ 2 ^ 16 * 16 := Nat.mul_le_mul hp16 hfv
      simp [hXl, hhcl]; omega) (by omega)
  have hll := layers_length (2 ^ fv) fv 1 v0 (by decide) hv0l ⟨1, by simp⟩
  refine ⟨v0 ++ layers fv 1 v0 ++ mid, ?_, hmid.trans ?_⟩
  · simp only [List.length_append, hv0l, hll, hhcl] at hml ⊢
    rw [Nat.mul_add]; omega
  simp only [List.append_assoc, ← List.range_eq_range']
  congr 3
  unfold finalEvalOf hcTransform
  have htake : pf.final.take (2 ^ fv) = v0 := by
    rw [← hv0]
    apply List.ext_getElem
    · simp; omega
    intro i h1 h2
    simp only [List.getElem_take, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp at h1; omega)]; rfl
  rw [htake, hv0l, Nat.log2_two_pow]

#assert_std_axioms butterfly_eq_map pairsOf_eq_map pushFin_model bfly_model layers_split hcGo_model mleLayer_model
  mleGo_model finalEvalC_model

end Dsig.Verifier.BinPcsCFinal
