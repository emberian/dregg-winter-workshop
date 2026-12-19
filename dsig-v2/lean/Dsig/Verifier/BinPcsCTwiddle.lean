import Dsig.Verifier.BinPcsCAlgebra

/-! # The compiled twiddle table, `twiddle` and `point` are `BinPcsVerify`'s

At the model instance (`BinPcsCModel.instModel`), with `GF(2^64)` elements held as words (`gw`):

* `twRows_model`, `twTable_model`: the compiled table pushes, `d + 1` words a step, the offsets
  and twiddle bases of `twBasesGo` (`rowWords`), so `twTable` pushes those of
  `twBases (d0 r) (wordVars r + 1)`;
* `twiddleC_model`, `pointC_model`: read from such a table, the compiled `twiddle` and `point`
  are `BinPcsVerify.twiddle` and `point`, at every step and index. -/

namespace Dsig.Verifier.BinPcsCTwiddle

set_option autoImplicit false

open Dsig.Verifier.BinPcsC
open Dsig.Verifier.BinPcsCModel
open Dsig.Verifier.BinPcsCLoops
open Dsig.Verifier.BinPcsCCols (toNat_small ofNat_add ofNat_mul)
open Dsig.Verifier.BinPcsCSigma (ofNat_add_one)
open Dsig.Verifier.BinPcsCFrob (ofNat_toNat_val ofNat_val)
open Dsig.Spine.BinPcsVerify
open Dsig.BinField Dsig.Piop CommRingOps
open Dsig.ConcreteSecurity.BinPcsPlan (Row)
open Dsig.Emit.Duplex (Permutation)

/-- A `GF(2^64)` element as the word the compiled code holds. -/
abbrev gw (a : GF2_64) : UInt64 := UInt64.ofNat a.val

theorem gw_toNat (a : GF2_64) : (gw a).toNat = a.val := toNat_small a.isLt

theorem gw_add (a b : GF2_64) : gw a ^^^ gw b = gw (add a b) := by
  apply UInt64.toNat_inj.1
  rw [UInt64.toNat_xor, gw_toNat, gw_toNat, gw_toNat, GF2_64.add_val]

theorem gw_zero : gw zero = 0 := rfl

theorem xPowW_eq (i : Nat) (hi : i < 2 ^ 63) : xPowW (UInt64.ofNat i) = gw (xPow i) := by
  unfold xPowW xPow
  apply UInt64.toNat_inj.1
  rw [gw_toNat]
  show _ = 2 ^ i % 2 ^ 64
  by_cases h : i < 64
  · have h' : UInt64.ofNat i < 64 := UInt64.lt_iff_toNat_lt.2 (by rw [toNat_small (by omega)]; exact h)
    simp only [h', ↓reduceIte]
    rw [UInt64.toNat_shiftLeft, toNat_small (by omega), UInt64.toNat_one, Nat.mod_eq_of_lt h, Nat.one_shiftLeft]
  · have h' : ¬ UInt64.ofNat i < 64 := fun h2 => h (by have := UInt64.lt_iff_toNat_lt.1 h2; rw [toNat_small (by omega)] at this; exact this)
    simp only [h', ↓reduceIte]
    exact (Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (by omega))).symm

/-- The words of the table rows of `L` (the model's steps), `d + 1` a step. -/
def rowWords (d : Nat) (L : List (GF2_64 × List GF2_64)) : List UInt64 :=
  L.flatMap fun p => gw p.1 :: (List.range d).map fun i => gw (p.2.getD i zero)

theorem rowWords_length (d : Nat) : ∀ L : List (GF2_64 × List GF2_64), (rowWords d L).length = L.length * (d + 1)
  | [] => by simp [rowWords]
  | p :: L => by
    have ih := rowWords_length d L
    simp only [rowWords, List.flatMap_cons, List.length_append, List.length_cons, List.length_map,
      List.length_range] at ih ⊢
    rw [ih, Nat.succ_mul]; omega

theorem rowWords_getD (d : Nat) : ∀ (L : List (GF2_64 × List GF2_64)) (step k : Nat), step < L.length → k ≤ d →
    (rowWords d L).getD (step * (d + 1) + k) 0 =
      (gw (L.getD step (zero, [])).1 :: (List.range d).map fun i => gw ((L.getD step (zero, [])).2.getD i zero)).getD k 0
  | [], _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | p :: L, 0, k, _, hk => by
    simp only [rowWords, List.flatMap_cons, Nat.zero_mul, Nat.zero_add]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega), ← List.getD_eq_getElem?_getD]
    rfl
  | p :: L, step + 1, k, h, hk => by
    have ih := rowWords_getD d L step k (by simp at h; omega) hk
    simp only [rowWords, List.flatMap_cons]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; rw [Nat.succ_mul]; omega)]
    simp only [List.length_cons, List.length_map, List.length_range]
    rw [show (step + 1) * (d + 1) + k - (d + 1) = step * (d + 1) + k by rw [Nat.succ_mul]; omega,
      ← List.getD_eq_getElem?_getD]
    exact ih

variable [Permutation] (words : List Nat) (pf : Proof) (claims : List (List E × E)) {Xw : List Nat}

local notation "W" => V words pf claims

theorem m_gmul (a b : GF2_64) : Ops.gmul W (gw a) (gw b) = gw (mul a b) := by
  show UInt64.ofNat (mul (GF2_64.ofNat (gw a).toNat) (GF2_64.ofNat (gw b).toNat)).val = _
  rw [ofNat_toNat_val, ofNat_toNat_val]

theorem m_ginv (a : GF2_64) : Ops.ginv W (gw a) = gw (GF2_64.inv a) := by
  show UInt64.ofNat (GF2_64.inv (GF2_64.ofNat (gw a).toNat)).val = _
  rw [ofNat_toNat_val]

theorem m_sqp (a : GF2_64) : sqp W (gw a) = gw (add (mul a a) a) := by
  unfold sqp; rw [m_gmul, gw_add]

omit [Permutation] in
theorem tail_map_getD (basis : List GF2_64) (g : GF2_64) (i : Nat) :
    (basis.tail.map fun b => mul b g).getD i zero = mul (basis.getD (i + 1) zero) g := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_tail, List.getD_eq_getElem?_getD]
  cases basis[i + 1]? with
  | none => exact (LawfulCommRing.zero_mul g).symm
  | some b => rfl

/-- **The compiled twiddle basis of a step** pushed: the basis's entries `1, …, d` times `g`. -/
theorem pushTw_model (t0 : Tok) (d s : Nat) (hd : d < 2 ^ 20) (pb : UInt64) (basis : List GF2_64) (g : GF2_64)
    (hb : ∀ i ≤ d, basisAt (H := W) t0 (UInt64.ofNat d) (UInt64.ofNat s) pb (UInt64.ofNat i) = gw (basis.getD i zero))
    (tk : Tok) :
    pushTw (H := W) t0 (UInt64.ofNat d) (UInt64.ofNat s) pb (gw g) 0 (UInt64.ofNat d) tk =
      { tk with ws := tk.ws ++ (List.range d).map fun i => gw ((basis.tail.map fun b => mul b g).getD i zero) } := by
  have hF : ∀ i n (t : Tok), pushTw (H := W) t0 (UInt64.ofNat d) (UInt64.ofNat s) pb (gw g) i n t =
      if 0 < n then pushTw (H := W) t0 (UInt64.ofNat d) (UInt64.ofNat s) pb (gw g) (i + 1) (n - 1)
        { t with ws := t.ws ++ [Ops.gmul W (basisAt (H := W) t0 (UInt64.ofNat d) (UInt64.ofNat s) pb (i + 1)) (gw g)] }
      else t := by
    intro i n t; rw [pushTw]; rfl
  rw [acc_loop (fun i n t => pushTw (H := W) t0 (UInt64.ofNat d) (UInt64.ofNat s) pb (gw g) i n t) _ hF d 0 tk
    (by simp; omega), foldl_pushW, UInt64.toNat_zero, ← List.range_eq_range']
  apply congrArg (fun L => ({ tk with ws := tk.ws ++ L } : Tok))
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  rw [ofNat_add_one, hb (i + 1) (by omega), m_gmul, tail_map_getD]

/-- **The compiled table rows** `s, …, s + n - 1`: from a step-`s` basis (read through `basisAt`)
and shift, `twRows` pushes `rowWords d (twBasesGo n basis shift)`. -/
theorem twRows_model (d : Nat) (hd : d < 2 ^ 20) :
    ∀ (n s : Nat) (pb : UInt64) (basis : List GF2_64) (shift : GF2_64) (tk : Tok),
      basis.length = d - s → s + n < 2 ^ 20 →
      (∀ i ≤ d, basisAt (H := W) tk (UInt64.ofNat d) (UInt64.ofNat s) pb (UInt64.ofNat i) = gw (basis.getD i zero)) →
      tk.ws.length + n * (d + 1) < 2 ^ 40 →
      twRows (H := W) (UInt64.ofNat d) (UInt64.ofNat s) (UInt64.ofNat n) pb (gw shift) tk =
        { tk with ws := tk.ws ++ rowWords d (twBasesGo n basis shift) }
  | 0, _, _, _, _, tk, _, _, _, _ => by
    rw [twRows]; simp only [not_lt_zero', ↓reduceDIte]; simp [twBasesGo, rowWords]
  | n + 1, s, pb, basis, shift, tk, hbl, hsn, hb, hlen => by
    obtain ⟨hp, hsub⟩ := toNat_ofNat_succ_pred (n := n) (by omega)
    rw [twRows]
    simp only [hp, ↓reduceDIte]
    rw [hsub, ofNat_add_one]
    have hg : Ops.ginv W (basisAt (H := W) tk (UInt64.ofNat d) (UInt64.ofNat s) pb 0) =
        gw (GF2_64.inv (basis.headD zero)) := by
      rw [show (0 : UInt64) = UInt64.ofNat 0 from rfl, hb 0 (Nat.zero_le _), m_ginv]
      cases basis <;> rfl
    rw [hg, m_gmul, m_lenW, m_pushW]
    generalize hgd : GF2_64.inv (basis.headD zero) = g
    generalize hod : mul shift g = o
    have hpt := pushTw_model words pf claims tk d s hd pb basis g hb { tk with ws := tk.ws ++ [gw o] }
    rw [hpt, m_sqp]
    generalize htw : (basis.tail.map fun b => mul b g) = tw at hpt
    have htwl : tw.length = d - s - 1 := by rw [← htw]; simp [hbl]
    have hrec := twRows_model d hd n (s + 1) (UInt64.ofNat tk.ws.length) (tw.map fun w => add (mul w w) w)
      (add (mul o o) o) { tk with ws := tk.ws ++ [gw o] ++ (List.range d).map fun i => gw (tw.getD i zero) }
      (by simp [htwl]; omega) (by omega)
      (fun i hi => by
        unfold basisAt
        by_cases hc : i + (s + 1) < d
        · have hc' : UInt64.ofNat i + UInt64.ofNat (s + 1) < UInt64.ofNat d := by
            rw [ofNat_add, UInt64.lt_iff_toNat_lt, toNat_small (by omega), toNat_small (by omega)]; exact hc
          have hz : (UInt64.ofNat (s + 1) == 0) = false := by
            rw [beq_eq_false_iff_ne]; intro h
            have := congrArg UInt64.toNat h; rw [toNat_small (by omega)] at this; simp at this
          simp only [hc', hz, ↓reduceIte, Bool.false_eq_true]
          have hw : Ops.getW (H := W) ({ tk with ws := tk.ws ++ [gw o] ++ (List.range d).map fun i => gw (tw.getD i zero) } : Tok)
              (UInt64.ofNat tk.ws.length + 1 + UInt64.ofNat i) = gw (tw.getD i zero) := by
            rw [m_getW, ofNat_add_one, ofNat_add, toNat_small (by omega)]
            show (tk.ws ++ [gw o] ++ _).getD _ 0 = _
            rw [List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
              show tk.ws.length + 1 + i - tk.ws.length = i + 1 by omega, List.singleton_append, List.getElem?_cons_succ,
              List.getElem?_map, List.getElem?_range (show i < d by omega)]
            rfl
          rw [hw, m_sqp]
          have e : (tw.map fun w => add (mul w w) w).getD i zero =
              add (mul (tw.getD i zero) (tw.getD i zero)) (tw.getD i zero) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (show i < tw.length by omega),
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < tw.length by omega)]
            rfl
          rw [e]
        · have hc' : ¬ (UInt64.ofNat i + UInt64.ofNat (s + 1) < UInt64.ofNat d) := by
            rw [ofNat_add, UInt64.lt_iff_toNat_lt, toNat_small (by omega), toNat_small (by omega)]; exact hc
          simp only [hc', ↓reduceIte]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [htwl]; omega)]
          rfl)
      (by simp; rw [Nat.succ_mul] at hlen; omega)
    rw [hrec]
    simp only [twBasesGo, rowWords, List.flatMap_cons, List.append_assoc, ← hgd, ← hod, ← htw]
    rfl

/-- **The compiled twiddle table**: `twTable` pushes the rows of `twBases (d0 r) (wordVars r + 1)`. -/
theorem twTable_model (ms : MerkleSuite) (r : Row) (hr : rowOk r = true) (pf : Proof) (claims : List (List E × E))
    (tk : Tok) (hl : tk.ws.length < 2 ^ 30) :
    twTable (H := V (descriptorWords ms r ++ Xw) pf claims) tk =
      { tk with ws := tk.ws ++ rowWords (Spine.BinPcsVerify.d0 r) (twBases (Spine.BinPcsVerify.d0 r) (Spine.BinPcsVerify.wordVars r + 1)).toList } := by
  have hr' := RowOk.of hr
  have hbv := hr'.bv70
  have hlir := hr'.lir
  have hd0e : Spine.BinPcsVerify.d0 r = r.bitVars - 6 + r.logInvRate := rfl
  have hwve : Spine.BinPcsVerify.wordVars r = r.bitVars - 6 := rfl
  have hd0 : BinPcsC.d0 (V (descriptorWords ms r ++ Xw) pf claims) = UInt64.ofNat (Spine.BinPcsVerify.d0 r) := by
    apply UInt64.toNat_inj.1; rw [d0_model (Xw := Xw) ms r pf claims hr', toNat_small (by omega)]; exact hd0e.symm
  have hwv : BinPcsC.wordVars (V (descriptorWords ms r ++ Xw) pf claims) + 1 = UInt64.ofNat (Spine.BinPcsVerify.wordVars r + 1) := by
    rw [← ofNat_add_one]; congr 1
    apply UInt64.toNat_inj.1; rw [wordVars_model (Xw := Xw) ms r pf claims hr', toNat_small (by omega)]; exact hwve.symm
  have hdl : Spine.BinPcsVerify.d0 r < 2 ^ 20 := by omega
  unfold twTable
  rw [hd0, hwv, xPowW_eq _ (by omega), show (0 : UInt64) = UInt64.ofNat 0 from rfl]
  rw [twRows_model (descriptorWords ms r ++ Xw) pf claims (Spine.BinPcsVerify.d0 r) hdl (Spine.BinPcsVerify.wordVars r + 1) 0
    (UInt64.ofNat 0) ((List.range (Spine.BinPcsVerify.d0 r)).map xPow) (xPow (Spine.BinPcsVerify.d0 r)) tk
    (by simp) (by omega)
    (fun i hi => by
      unfold basisAt
      by_cases hc : i < Spine.BinPcsVerify.d0 r
      · have hc' : UInt64.ofNat i + UInt64.ofNat 0 < UInt64.ofNat (Spine.BinPcsVerify.d0 r) := by
          rw [ofNat_add, UInt64.lt_iff_toNat_lt, toNat_small (by omega), toNat_small (by omega)]; simpa using hc
        simp only [hc', ↓reduceIte, show (UInt64.ofNat 0 == 0) = true from rfl]
        rw [xPowW_eq _ (by omega), List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc]
        rfl
      · have hc' : ¬ (UInt64.ofNat i + UInt64.ofNat 0 < UInt64.ofNat (Spine.BinPcsVerify.d0 r)) := by
          rw [ofNat_add, UInt64.lt_iff_toNat_lt, toNat_small (by omega), toNat_small (by omega)]; simpa using hc
        simp only [hc', ↓reduceIte]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
        rfl)
    (by have : (Spine.BinPcsVerify.wordVars r + 1) * (Spine.BinPcsVerify.d0 r + 1) ≤ 65 * 128 :=
          Nat.mul_le_mul (by omega) (by omega)
        omega)]
  rfl

/-! ## `twiddle` and `point` read from the table -/

omit [Permutation] in
theorem bit_eq (j : UInt64) (i : Nat) (hi : i < 64) : (((j >>> UInt64.ofNat i) &&& 1) == 1) = j.toNat.testBit i := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have h : ((j >>> UInt64.ofNat i) &&& 1).toNat = j.toNat / 2 ^ i % 2 := by
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, toNat_small (by omega), Nat.mod_eq_of_lt hi, UInt64.toNat_one,
      Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  apply Bool.eq_iff_iff.2
  rw [beq_iff_eq, decide_eq_true_iff, ← h]
  exact ⟨fun e => by rw [e]; rfl, fun e => UInt64.toNat_inj.1 e⟩

omit [Permutation] in
theorem foldl_congr' {α β : Type} (f g : α → β → α) : ∀ (L : List β) (acc : α),
    (∀ x ∈ L, ∀ a, f a x = g a x) → L.foldl f acc = L.foldl g acc
  | [], _, _ => rfl
  | x :: L, acc, h => by
    rw [List.foldl_cons, List.foldl_cons, h x List.mem_cons_self acc]
    exact foldl_congr' f g L _ fun y hy => h y (List.mem_cons_of_mem x hy)

omit [Permutation] in
/-- A left fold over `range n` whose steps from `k` on change nothing is the fold over `range k`. -/
theorem foldl_range_trunc {α : Type} (f : α → Nat → α) (acc : α) (k : Nat) :
    ∀ n, k ≤ n → (∀ i, k ≤ i → i < n → ∀ a, f a i = a) → (List.range n).foldl f acc = (List.range k).foldl f acc
  | 0, hk, _ => by rw [show k = 0 by omega]
  | n + 1, hk, h => by
    by_cases e : k = n + 1
    · rw [e]
    · rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, h n (by omega) (by omega)]
      exact foldl_range_trunc f acc k n (by omega) fun i h1 h2 => h i h1 (by omega)

omit [Permutation] in
theorem zipIdx_foldl {α β : Type} (d : β) (f : α → β × Nat → α) : ∀ (tw : List β) (k : Nat) (acc : α),
    (tw.zipIdx k).foldl f acc = (List.range' k tw.length).foldl (fun acc i => f acc (tw.getD (i - k) d, i)) acc
  | [], _, _ => rfl
  | a :: tw, k, acc => by
    rw [List.zipIdx_cons, List.foldl_cons, zipIdx_foldl d f tw (k + 1), List.length_cons, List.range'_succ,
      List.foldl_cons, Nat.sub_self]
    apply foldl_congr'
    intro i hi b
    rw [List.mem_range'] at hi
    rw [show i - k = (i - (k + 1)) + 1 by omega]
    rfl

omit [Permutation] in
theorem array_getD_toList {α : Type} (L : List α) (i : Nat) (d : α) : L.toArray.getD i d = L.getD i d := by
  simp only [Array.getD, List.getD_eq_getElem?_getD, List.size_toArray]
  split
  · rename_i h; rw [List.getElem?_eq_getElem h]; rfl
  · rename_i h; rw [List.getElem?_eq_none (by omega)]; rfl

/-- **The compiled `Subspaces::twiddle(step, j)`**, read from a table holding the rows of `L`
(`rowWords`), is `BinPcsVerify.twiddle` of `L`, at every step and every `j`. -/
theorem twiddleC_model (t0 : Tok) (d : Nat) (hd : d < 2 ^ 20) (L : List (GF2_64 × List GF2_64))
    (hL : ∀ p ∈ L, p.2.length ≤ d) (hLn : L.length < 2 ^ 20) (pre X : List UInt64)
    (hws : t0.ws = pre ++ rowWords d L ++ X) (hb : pre.length < 2 ^ 40) (step : Nat) (hstep : step < 2 ^ 20)
    (j : UInt64) :
    twiddleC (H := W) t0 (UInt64.ofNat pre.length) (UInt64.ofNat d) (UInt64.ofNat L.length) (UInt64.ofNat step) j =
      gw (twiddle L.toArray step j.toNat) := by
  unfold twiddleC twiddle
  rw [array_getD_toList]
  by_cases hs : step < L.length
  · have hs' : UInt64.ofNat step < UInt64.ofNat L.length := by
      rw [UInt64.lt_iff_toNat_lt, toNat_small (by omega), toNat_small (by omega)]; exact hs
    simp only [hs', ↓reduceIte]
    generalize hp : L.getD step (zero, []) = p
    obtain ⟨o, tw⟩ := p
    have htwl : tw.length ≤ d := by
      have := hL (L.getD step (zero, [])) (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs]; exact List.getElem_mem hs)
      rw [hp] at this; exact this
    have hrl := rowWords_length d L
    have hmul : step * (d + 1) + (d + 1) ≤ L.length * (d + 1) := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hs
    have hLd : L.length * (d + 1) ≤ 2 ^ 20 * 2 ^ 20 := Nat.mul_le_mul (by omega) (by omega)
    rw [show (2 : Nat) ^ 20 * 2 ^ 20 = 1099511627776 by decide] at hLd
    have hrb : UInt64.ofNat pre.length + UInt64.ofNat step * (UInt64.ofNat d + 1) = UInt64.ofNat (pre.length + step * (d + 1)) := by
      rw [ofNat_add_one, ofNat_mul, ofNat_add]
    have hread : ∀ k ≤ d, Ops.getW (H := W) t0 (UInt64.ofNat (pre.length + step * (d + 1) + k)) =
        (gw o :: (List.range d).map fun i => gw (tw.getD i zero)).getD k 0 := by
      intro k hk
      rw [m_getW, toNat_small (by omega), hws, List.append_assoc, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega), show pre.length + step * (d + 1) + k - pre.length = step * (d + 1) + k by omega,
        List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD, rowWords_getD d L step k hs hk, hp]
    rw [hrb]
    have ho : Ops.getW (H := W) t0 (UInt64.ofNat (pre.length + step * (d + 1))) = gw o := hread 0 (Nat.zero_le _)
    rw [ho]
    generalize hm : (if UInt64.ofNat d < 64 then UInt64.ofNat d else 64) = mU
    have hmn : mU = UInt64.ofNat (min d 64) := by
      rw [← hm]
      by_cases e : d < 64
      · have : UInt64.ofNat d < 64 := UInt64.lt_iff_toNat_lt.2 (by rw [toNat_small (by omega)]; exact e)
        simp only [this, ↓reduceIte]; rw [Nat.min_eq_left (by omega)]
      · have : ¬ UInt64.ofNat d < 64 := fun h2 => e (by have := UInt64.lt_iff_toNat_lt.1 h2; rw [toNat_small (by omega)] at this; exact this)
        simp only [this, ↓reduceIte]; rw [Nat.min_eq_right (by omega)]; rfl
    rw [hmn]
    have hF : ∀ i n acc, xorBitsM t0.ws (UInt64.ofNat (pre.length + step * (d + 1)) + 1) j i n acc =
        if 0 < n then xorBitsM t0.ws (UInt64.ofNat (pre.length + step * (d + 1)) + 1) j (i + 1) (n - 1)
          (if (j >>> i) &&& 1 == 1 then acc ^^^ Ops.getW (H := W) t0 (UInt64.ofNat (pre.length + step * (d + 1)) + 1 + i) else acc)
        else acc := by
      intro i n acc; rw [xorBitsM]; rfl
    show xorBitsM t0.ws (UInt64.ofNat (pre.length + step * (d + 1)) + 1) j 0 _ _ = _
    rw [acc_loop (fun i n acc => xorBitsM t0.ws (UInt64.ofNat (pre.length + step * (d + 1)) + 1) j i n acc) _ hF (min d 64) 0
      (gw o) (by simp; omega), UInt64.toNat_zero, ← List.range_eq_range', zipIdx_foldl zero, ← List.range_eq_range']
    -- both sides over `range (min tw.length 64)`
    let stepM : GF2_64 → Nat → GF2_64 := fun acc i => if j.toNat.testBit i then add acc (tw.getD i zero) else acc
    have hjl : j.toNat < 2 ^ 64 := UInt64.toNat_lt j
    have hbit64 : ∀ i, 64 ≤ i → j.toNat.testBit i = false := fun i hi =>
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hjl (Nat.pow_le_pow_right (by decide) hi))
    have hR : (List.range tw.length).foldl (fun acc i => (fun (acc : GF2_64) (x : GF2_64 × Nat) => match x with
        | (t, i) => if j.toNat.testBit i = true then add acc t else acc) acc (tw.getD (i - 0) zero, i)) o =
        (List.range (min tw.length 64)).foldl stepM o := by
      rw [foldl_range_trunc _ o (min tw.length 64) tw.length (Nat.min_le_left _ _) (fun i h1 h2 a => by
        have : 64 ≤ i := by omega
        simp only [Nat.sub_zero, hbit64 i this, Bool.false_eq_true, ↓reduceIte])]
      apply foldl_congr'
      intro i _ a
      simp only [Nat.sub_zero]
      rfl
    have hC : ∀ (n : Nat) (acc : GF2_64), n ≤ min d 64 →
        (List.range n).foldl (fun a i => if (j >>> UInt64.ofNat i) &&& 1 == 1 then
          a ^^^ Ops.getW (H := W) t0 (UInt64.ofNat (pre.length + step * (d + 1)) + 1 + UInt64.ofNat i) else a) (gw acc) =
        gw ((List.range n).foldl stepM acc) := by
      intro n
      induction n with
      | zero => intro acc _; rfl
      | succ n ih =>
        intro acc hn
        rw [List.range_succ, List.foldl_append, List.foldl_append, ih acc (by omega), List.foldl_cons, List.foldl_nil,
          List.foldl_cons, List.foldl_nil, bit_eq j n (by omega)]
        have hw : Ops.getW (H := W) t0 (UInt64.ofNat (pre.length + step * (d + 1)) + 1 + UInt64.ofNat n) = gw (tw.getD n zero) := by
          rw [ofNat_add_one, ofNat_add, show pre.length + step * (d + 1) + 1 + n = pre.length + step * (d + 1) + (n + 1) by omega,
            hread (n + 1) (by omega), List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range (by omega)]
          rfl
        rw [hw]
        show _ = gw (if j.toNat.testBit n = true then add _ (tw.getD n zero) else _)
        split <;> simp only [gw_add]
    rw [hC (min d 64) o (Nat.le_refl _), foldl_range_trunc stepM o (min tw.length 64) (min d 64) (by omega)
      (fun i h1 h2 a => by
        have : tw.length ≤ i := by omega
        show (if j.toNat.testBit i = true then add a (tw.getD i zero) else a) = a
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none this]
        split <;> first | rfl | exact LawfulCommRing.add_zero a), hR]
  · have hs' : ¬ UInt64.ofNat step < UInt64.ofNat L.length := by
      rw [UInt64.lt_iff_toNat_lt, toNat_small (by omega), toNat_small (by omega)]; exact hs
    simp only [hs', ↓reduceIte]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl

/-- **The compiled `Subspaces::point(step, idx)`** is `BinPcsVerify.point`. -/
theorem pointC_model (t0 : Tok) (d : Nat) (hd : d < 2 ^ 20) (L : List (GF2_64 × List GF2_64))
    (hL : ∀ p ∈ L, p.2.length ≤ d) (hLn : L.length < 2 ^ 20) (pre X : List UInt64)
    (hws : t0.ws = pre ++ rowWords d L ++ X) (hb : pre.length < 2 ^ 40) (step : Nat) (hstep : step < 2 ^ 20)
    (idx : UInt64) :
    pointC (H := W) t0 (UInt64.ofNat pre.length) (UInt64.ofNat d) (UInt64.ofNat L.length) (UInt64.ofNat step) idx =
      gw (point L.toArray step idx.toNat) := by
  unfold pointC point
  rw [twiddleC_model words pf claims t0 d hd L hL hLn pre X hws hb step hstep, ← gw_add]
  have h1 : (idx >>> (1 : UInt64)).toNat = idx.toNat / 2 := by
    rw [UInt64.toNat_shiftRight]; rfl
  have h2 : idx &&& (1 : UInt64) = gw (GF2_64.ofNat (idx.toNat % 2)) := by
    apply UInt64.toNat_inj.1
    rw [UInt64.toNat_and, gw_toNat, UInt64.toNat_one, Nat.and_one_is_mod]
    exact (Nat.mod_eq_of_lt (by have := Nat.mod_lt idx.toNat (show 0 < 2 by decide); omega)).symm
  rw [h1, h2]

#assert_std_axioms gw_add xPowW_eq rowWords_getD m_gmul m_ginv pushTw_model twRows_model twTable_model bit_eq
  zipIdx_foldl twiddleC_model pointC_model

end Dsig.Verifier.BinPcsCTwiddle
