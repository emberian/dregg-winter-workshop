import Dsig.Verifier.BinPcsCCols

/-! # The compiled sum-check's first and running claims are `BinPcsVerify`'s

At the model instance (`BinPcsCModel.instModel`):

* `combGo_model`, `pushComb_model`: the compiled combined lanes are `combinedProverLane`;
* `packGo_model`: the compiled bit packing is `packBits`;
* `sigGo_model`: the compiled `sigma` over 64 combined lanes on the scratch list is
  `RingSwitchSubfield.sigma` of their `packedRow`s, so with the lanes `pushComb` pushes it is
  `sigmaOf` (`BinPcsVerify.sigmaOf_eq`);
* `claimLoop_model`: the compiled round loop is `claimGo` on the pairs the scratch list holds. -/

namespace Dsig.Verifier.BinPcsCSigma

set_option autoImplicit false

open Dsig.Verifier.BinPcsC
open Dsig.Verifier.BinPcsCModel
open Dsig.Verifier.BinPcsCLoops
open Dsig.Verifier.BinPcsCCols (toNat_small ofNat_add ofNat_mul pext_lane)
open Dsig.Spine.BinPcsVerify
open Dsig.Spine (packBits packedRow extBit combinedProverLane rlc affNext)
open Dsig.Crypto.RingSwitchSubfield (sigma cl ofLimb0)
open Dsig.Piop.UniPoly (evalCoeffs)
open Dsig.BinField Dsig.Piop CommRingOps
open Dsig.Emit.Duplex (Permutation)

theorem evalCoeffs_foldr (a : E) : ∀ l : List E, evalCoeffs l a = l.foldr (fun c r => add c (mul a r)) zero
  | [] => rfl
  | c :: l => by rw [List.foldr_cons, ← evalCoeffs_foldr a l]; rfl

theorem foldr_congr_mem {α β : Type} (f g : α → β → β) (b : β) : ∀ (l : List α),
    (∀ j ∈ l, ∀ r, f j r = g j r) → l.foldr f b = l.foldr g b
  | [], _ => rfl
  | j :: l, h => by
    rw [List.foldr_cons, List.foldr_cons, foldr_congr_mem f g b l fun k hk => h k (List.mem_cons_of_mem j hk),
      h j List.mem_cons_self]

theorem range'_map_cl {α : Type} (f : Nat → α) : ∀ (n k : Nat), (List.range' k n).map f = cl n (fun j => f (k + j))
  | 0, _ => rfl
  | n + 1, k => by
    rw [List.range'_succ, List.map_cons, range'_map_cl f n (k + 1)]
    show f k :: _ = f (k + 0) :: cl n (fun j => f (k + (j + 1)))
    congr 2
    funext j; congr 1; omega

theorem ofNat_add_one (u : Nat) : UInt64.ofNat u + 1 = UInt64.ofNat (u + 1) := ofNat_add u 1

variable [Permutation] (words : List Nat) (pf : Proof) (claims : List (List E × E))

local notation "W" => V words pf claims

/-- **The compiled combined lane** `u` of the claims `i, …, i + n - 1` is `rlc eta` of their lanes. -/
theorem combGo_model (eta : W) (u : Nat) (hu : u < 64) (n i : Nat) (hn : i + n ≤ 2 ^ 24) :
    (show E from combGo (H := W) eta (UInt64.ofNat u) (UInt64.ofNat i) (UInt64.ofNat n)) =
      evalCoeffs ((List.range' i n).map fun c => laneEvalsOf pf c u) (show E from eta) := by
  have hF : ∀ i n, (show E from combGo (H := W) eta (UInt64.ofNat u) i n) =
      if 0 < n then (add (show E from Ops.pext (H := W) 0 (64 * i + UInt64.ofNat u))
        (mul (show E from eta) (show E from combGo (H := W) eta (UInt64.ofNat u) (i + 1) (n - 1))) : E)
      else (zero : E) := by
    intro i n; rw [combGo]; rfl
  rw [rfold_loop (fun i n => show E from combGo (H := W) eta (UInt64.ofNat u) i n)
      (fun j r => add (show E from Ops.pext (H := W) 0 (64 * j + UInt64.ofNat u)) (mul (show E from eta) r)) zero
      hF n (UInt64.ofNat i) (by rw [toNat_small (by omega)]; omega), toNat_small (by omega),
    evalCoeffs_foldr, List.foldr_map]
  apply foldr_congr_mem
  intro j hj r
  rw [List.mem_range'] at hj
  dsimp only
  rw [pext_lane words pf claims j u (by omega) hu]

/-- **The compiled combined lanes pushed** are `combinedProverLane` at `u, …, u + n - 1`. -/
theorem pushComb_model (eta : W) (K : Nat) (hK : K ≤ 2 ^ 24) (u n : Nat) (hun : u + n ≤ 64) (tk : Tok) :
    pushComb (H := W) eta (UInt64.ofNat K) (UInt64.ofNat u) (UInt64.ofNat n) tk =
      { tk with s := tk.s ++ (List.range' u n).map (combinedProverLane K (laneEvalsOf pf) (show E from eta)) } := by
  have hF : ∀ u n (t : Tok), pushComb (H := W) eta (UInt64.ofNat K) u n t =
      if 0 < n then pushComb (H := W) eta (UInt64.ofNat K) (u + 1) (n - 1)
        { t with s := t.s ++ [show E from combGo (H := W) eta u 0 (UInt64.ofNat K)] }
      else t := by
    intro u n t; rw [pushComb]; rfl
  rw [acc_loop (fun u n t => pushComb (H := W) eta (UInt64.ofNat K) u n t)
      (fun j (t : Tok) => { t with s := t.s ++ [show E from combGo (H := W) eta j 0 (UInt64.ofNat K)] })
      hF n (UInt64.ofNat u) tk (by rw [toNat_small (by omega)]; omega), toNat_small (by omega),
    foldl_push (fun j => (show E from combGo (H := W) eta (UInt64.ofNat j) 0 (UInt64.ofNat K)))]
  congr 2
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range'] at hj
  have h := combGo_model words pf claims eta j (by omega) K 0 (by omega)
  rw [show (UInt64.ofNat 0 : UInt64) = 0 from rfl] at h
  rw [h, combinedProverLane, rlc, List.range_eq_range']

/-- **The compiled bit packing**: bit `k` of the scratch entries `b + u, …, b + u + n - 1`. -/
theorem packGo_model (t0 : Tok) (b k : UInt64) (hk : k.toNat < 2 ^ 63) :
    ∀ (n u : Nat), n ≤ 64 → b.toNat + u + n < 2 ^ 64 →
      (packGo (H := W) t0 b k (UInt64.ofNat u) (UInt64.ofNat n)).toNat =
        packBits n (fun j => extBit (t0.s.getD (b.toNat + u + j) zero) k.toNat)
  | 0, u, _, _ => by rw [packGo]; simp only [not_lt_zero', ↓reduceDIte]; rfl
  | n + 1, u, hn, hb => by
    obtain ⟨hp, hs⟩ := toNat_ofNat_succ_pred (n := n) (by omega)
    rw [packGo]
    simp only [hp, ↓reduceDIte]
    rw [hs, ofNat_add_one]
    have hbit : (Ops.bit (H := W) (Ops.get (H := W) t0 (b + UInt64.ofNat u)) k).toNat =
        if extBit (t0.s.getD (b.toNat + u + 0) zero) k.toNat then 1 else 0 := by
      have hi : (b + UInt64.ofNat u).toNat = b.toNat + u + 0 := by
        rw [UInt64.toNat_add, toNat_small (by omega)]; omega
      show (if extBit (t0.s.getD (b + UInt64.ofNat u).toNat zero) k.toNat then (1 : UInt64) else 0).toNat = _
      rw [hi]
      split <;> rfl
    have hlt := Dsig.Spine.packBits_lt n (fun j => extBit (t0.s.getD (b.toNat + (u + 1) + j) zero) k.toNat)
    have hpow : 2 ^ n ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
    have hb1 : (if extBit (t0.s.getD (b.toNat + u + 0) zero) k.toNat then 1 else 0) ≤ 1 := by split <;> omega
    rw [UInt64.toNat_add, UInt64.toNat_mul, hbit, show (2 : UInt64).toNat = 2 from rfl,
      packGo_model t0 b k hk n (u + 1) (by omega) (by omega)]
    rw [Nat.mod_eq_of_lt (show 2 * packBits n _ < 2 ^ 64 by
      have : 2 ^ (n + 1) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.pow_succ] at this; omega)]
    rw [Nat.mod_eq_of_lt (by
      have : 2 ^ (n + 1) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.pow_succ] at this; omega)]
    simp only [packBits]
    congr 2
    apply congrArg (packBits n)
    funext j
    congr 2
    omega

/-- **The compiled `sigma`** over the 64 values at `b` of the scratch list `t0.s`. -/
theorem sigGo_model (t0 : Tok) (b : Nat) (hb : b + 64 < 2 ^ 64) (alpha : W) (n k : Nat) (hkn : k + n ≤ 320) :
    (show E from sigGo (H := W) t0 (UInt64.ofNat b) alpha (UInt64.ofNat k) (UInt64.ofNat n)) =
      evalCoeffs (cl n fun j => ofLimb0 (packedRow (fun u => t0.s.getD (b + u) zero) (k + j))) (show E from alpha) := by
  have hF : ∀ k n, (show E from sigGo (H := W) t0 (UInt64.ofNat b) alpha k n) =
      if 0 < n then (add (show E from Ops.ofG (H := W) (packGo (H := W) t0 (UInt64.ofNat b) k 0 64))
        (mul (show E from alpha) (show E from sigGo (H := W) t0 (UInt64.ofNat b) alpha (k + 1) (n - 1))) : E)
      else (zero : E) := by
    intro k n; rw [sigGo]; rfl
  rw [rfold_loop (fun k n => show E from sigGo (H := W) t0 (UInt64.ofNat b) alpha k n)
      (fun j r => add (show E from Ops.ofG (H := W) (packGo (H := W) t0 (UInt64.ofNat b) j 0 64)) (mul (show E from alpha) r))
      zero hF n (UInt64.ofNat k) (by rw [toNat_small (by omega)]; omega), toNat_small (by omega),
    evalCoeffs_foldr, ← range'_map_cl (fun j => ofLimb0 (packedRow (fun u => t0.s.getD (b + u) zero) j)) n k,
    List.foldr_map]
  apply foldr_congr_mem
  intro j hj r
  rw [List.mem_range'] at hj
  dsimp only
  have hp := packGo_model words pf claims t0 (UInt64.ofNat b) (UInt64.ofNat j) (by rw [toNat_small (by omega)]; omega)
    64 0 (Nat.le_refl _) (by rw [toNat_small (by omega)]; omega)
  rw [toNat_small (by omega), toNat_small (by omega)] at hp
  have hofG : (show E from Ops.ofG (H := W) (packGo (H := W) t0 (UInt64.ofNat b) (UInt64.ofNat j) 0 64)) =
      ofLimb0 (packedRow (fun u => t0.s.getD (b + u) zero) j) := by
    show ofLimb0 (GF2_64.ofNat (packGo (H := W) t0 (UInt64.ofNat b) (UInt64.ofNat j) (UInt64.ofNat 0) (UInt64.ofNat 64)).toNat) = _
    rw [hp]
    apply congrArg ofLimb0
    apply GF2_64.ext
    show (packBits 64 fun j_1 => extBit (t0.s.getD (b + 0 + j_1) zero) j) % 2 ^ 64 =
      packBits 64 (fun u => extBit (t0.s.getD (b + u) zero) j)
    rw [Nat.mod_eq_of_lt (Dsig.Spine.packBits_lt 64 _), Nat.add_zero]
  exact congrArg (fun x => (add x (mul (show E from alpha) r) : E)) hofG

omit [Permutation] in
/-- `q(a)` of a round's message, as the compiled code computes it. -/
theorem qOf_eval (c a : E) (m : E × E) :
    (qOf c m).eval a = add m.1 (mul a (add (add c m.2) (mul a m.2))) := by
  show add m.1 (mul a (add (add c m.2) (mul a (add m.2 (mul a zero))))) = _
  rw [LawfulCommRing.mul_zero, LawfulCommRing.add_zero]

omit [Permutation] in
/-- `e(a)` of a fold round's term, as the compiled code computes it. -/
theorem eOf_eval (a : E) (t : E × E) : (eOf t).eval a = add t.1 (mul a t.2) := by
  show add t.1 (mul a (add t.2 (mul a zero))) = _
  rw [LawfulCommRing.mul_zero, LawfulCommRing.add_zero]

theorem pext_pair (k i : Nat) (hk : k = 1 ∨ k = 2) (hi : 2 * i + 1 < 2 ^ 64) :
    Ops.pext (H := W) (UInt64.ofNat k) (2 * UInt64.ofNat i) =
      (if k = 1 then pf.sumcheck.getD i (zero, zero) else pf.terms.getD i (zero, zero)).1 ∧
    Ops.pext (H := W) (UInt64.ofNat k) (2 * UInt64.ofNat i + 1) =
      (if k = 1 then pf.sumcheck.getD i (zero, zero) else pf.terms.getD i (zero, zero)).2 := by
  have e0 : (2 * UInt64.ofNat i).toNat = 2 * i := by
    rw [show (2 : UInt64) = UInt64.ofNat 2 from rfl, ofNat_mul, toNat_small (by omega)]
  have e1 : (2 * UInt64.ofNat i + 1).toNat = 2 * i + 1 := by
    rw [show (2 : UInt64) = UInt64.ofNat 2 from rfl, ofNat_mul,
      show (1 : UInt64) = UInt64.ofNat 1 from rfl, ofNat_add, toNat_small (by omega)]
  rcases hk with rfl | rfl
  · refine ⟨?_, ?_⟩
    · show pextM pf 1 _ = _
      simp only [pextM, show (1 : UInt64) ≠ 0 from by decide, ↓reduceIte, e0]
      simp
    · show pextM pf 1 _ = _
      simp only [pextM, show (1 : UInt64) ≠ 0 from by decide, ↓reduceIte, e1]
      simp [show (2 * i + 1) / 2 = i by omega, show (2 * i + 1) % 2 = 1 by omega]
  · refine ⟨?_, ?_⟩
    · show pextM pf 2 _ = _
      simp only [pextM, show (2 : UInt64) ≠ 0 from by decide, show (2 : UInt64) ≠ 1 from by decide, ↓reduceIte, e0]
      simp
    · show pextM pf 2 _ = _
      simp only [pextM, show (2 : UInt64) ≠ 0 from by decide, show (2 : UInt64) ≠ 1 from by decide, ↓reduceIte, e1]
      simp [show (2 * i + 1) / 2 = i by omega, show (2 * i + 1) % 2 = 1 by omega]

/-- **The compiled round loop is `claimGo`**, on the coins the scratch list `t0.s` holds at
`cb + 2 j` (first) and `cb + 2 j + 1` (second). -/
theorem claimLoop_model (t0 : Tok) (cb tf : Nat) (htf : tf < 2 ^ 32) :
    ∀ (n i : Nat) (c : W), cb + 2 * (i + n) < 2 ^ 32 →
      (show E from claimLoop (H := W) t0 (UInt64.ofNat cb) (UInt64.ofNat tf) (UInt64.ofNat i) (UInt64.ofNat n) c) =
        claimGo pf tf i (show E from c) ((List.range' i n).map fun j =>
          (t0.s.getD (cb + 2 * j) zero, t0.s.getD (cb + 2 * j + 1) zero))
  | 0, i, c, _ => by rw [claimLoop]; simp only [not_lt_zero', ↓reduceDIte]; rfl
  | n + 1, i, c, hb => by
    obtain ⟨hp, hs⟩ := toNat_ofNat_succ_pred (n := n) (by omega)
    rw [claimLoop]
    simp only [hp, ↓reduceDIte]
    rw [hs, ofNat_add_one]
    rw [List.range'_succ, List.map_cons]
    simp only [claimGo]
    refine (claimLoop_model t0 cb tf htf n (i + 1) _ (by omega)).trans ?_
    congr 1
    have s0 : Ops.pext (H := W) 1 (2 * UInt64.ofNat i) = (pf.sumcheck.getD i (zero, zero)).1 :=
      (pext_pair words pf claims 1 i (Or.inl rfl) (by omega)).1
    have s1 : Ops.pext (H := W) 1 (2 * UInt64.ofNat i + 1) = (pf.sumcheck.getD i (zero, zero)).2 :=
      (pext_pair words pf claims 1 i (Or.inl rfl) (by omega)).2
    have t0' : Ops.pext (H := W) 2 (2 * UInt64.ofNat i) = (pf.terms.getD i (zero, zero)).1 :=
      (pext_pair words pf claims 2 i (Or.inr rfl) (by omega)).1
    have t1' : Ops.pext (H := W) 2 (2 * UInt64.ofNat i + 1) = (pf.terms.getD i (zero, zero)).2 :=
      (pext_pair words pf claims 2 i (Or.inr rfl) (by omega)).2
    have ha : Ops.get (H := W) t0 (UInt64.ofNat cb + 2 * UInt64.ofNat i) = t0.s.getD (cb + 2 * i) zero := by
      rw [m_get]; congr 1
      rw [show (2 : UInt64) = UInt64.ofNat 2 from rfl, ofNat_mul, ofNat_add, toNat_small (by omega)]
    have hb' : Ops.get (H := W) t0 (UInt64.ofNat cb + 2 * UInt64.ofNat i + 1) = t0.s.getD (cb + 2 * i + 1) zero := by
      rw [m_get]; congr 1
      rw [show (2 : UInt64) = UInt64.ofNat 2 from rfl, ofNat_mul, ofNat_add,
        show (1 : UInt64) = UInt64.ofNat 1 from rfl, ofNat_add, toNat_small (by omega)]
    have hlt : (UInt64.ofNat i < UInt64.ofNat tf) = (i < tf) := by
      apply propext; rw [UInt64.lt_iff_toNat_lt, toNat_small (by omega), toNat_small (by omega)]
    erw [ha, hb', s0, s1, t0', t1']
    simp only [hlt]
    unfold affNext
    erw [qOf_eval, eOf_eval]
    by_cases hi : i < tf
    · simp only [hi, ↓reduceIte, decide_true]; rfl
    · simp only [hi, ↓reduceIte, decide_false]; rfl

#assert_std_axioms combGo_model pushComb_model packGo_model sigGo_model claimLoop_model

end Dsig.Verifier.BinPcsCSigma
