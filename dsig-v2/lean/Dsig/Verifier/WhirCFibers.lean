-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Verifier.WhirCLayout
import Dsig.Verifier.WhirCMerkle

/-! # The compiled WHIR verifier's opened fibers and their values

A round opens `nq` fibers of a word: their `2^k` values each are pushed on the scratch list, and
each fiber is folded by the round's challenges to one value at one point.

* `genF`: the generator of a round's domain, as an element. `fiberValAt`: `fiberVal` of the
  entries of a scratch list that `fiberValue` reads.
* `fiberValue_model`: `fiberValue`, when it ends live, pushed `fiberValAt` last.
* `fiberPt_model`: `fiberPt` is the fiber's power of the generator of the folded domain.
* `openCheck_model`: `openCheck`, when it ends live, found the opening's lengths to be the round's,
  pushed the opened values on the scratch list, and otherwise only pushed words.
* `finalFolds_model`: `finalFolds`, when it ends live, found every fiber's value to be the final
  polynomial at the fiber's point.
-/

namespace Dsig.Verifier.WhirCModel

set_option autoImplicit false

open Dsig.Verifier.WhirC
open Dsig.Piop CommRingOps
open Dsig.Crypto

section model

variable {F Dg S : Type} [LawfulField F] [DecidableEq F] [DecidableEq Dg]
variable (W : World F Dg S) (words : List UInt64) (claims : List (List F × F)) (pf : Proof F Dg)

/-- The generator of round `i`'s domain, as an element. -/
def genF (i : UInt64) : F := W.emb (gen (V W words claims pf) (dOf (V W words claims pf) i))

/-- The value the verifier computes for fiber `j` (index `q`) of round `i` from a scratch list
`s`: `fiberVal` of the fiber's `2^k` values at `ob + j 2^k` and the round's challenges at `cb`,
with `β` (the entry after the challenges) and the proof's mask value in the round with a mask
claim. -/
def fiberValAt (s : List F) (i : UInt64) (cb ob j : Nat) (q : UInt64) : F :=
  fiberVal (sl s cb (kN words i.toNat))
    (LawfulField.inv (ringPow (genF W words claims pf i) q.toNat))
    (LawfulField.inv (ringPow (genF W words claims pf i) (2 ^ (dN words i.toNat - kN words i.toNat))))
    (sl s (ob + j * 2 ^ kN words i.toNat) (2 ^ kN words i.toNat))
    (if maskN words i.toNat = 1 then
      some (s.getD (cb + kN words i.toNat) zero, pextM W pf 5 i (UInt64.ofNat j))
    else none)

/-! ## The statement's words -/

theorem fib_idx (c i : UInt64) (hc : c.toNat ≤ 12) (hi : i.toNat ≤ 54) :
    (c + 4 * i).toNat = c.toNat + 4 * i.toNat := by
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have hm : (4 * i).toNat = 4 * i.toNat := by
    rw [UInt64.toNat_mul, h4, Nat.mod_eq_of_lt (by omega)]
  rw [toNat_add_lt _ _ (by omega), hm]

theorem fib_kOf_nat (i : UInt64) (hi : i.toNat ≤ 54) :
    (kOf (V W words claims pf) i).toNat = kN words i.toNat := by
  show (words.getD (9 + 4 * i).toNat 0).toNat = _
  rw [fib_idx 9 i (by decide) hi]; rfl

theorem fib_dOf_nat (i : UInt64) (hi : i.toNat ≤ 54) :
    (dOf (V W words claims pf) i).toNat = dN words i.toNat := by
  show (words.getD (10 + 4 * i).toNat 0).toNat = _
  rw [fib_idx 10 i (by decide) hi]; rfl

theorem fib_mask (i : UInt64) :
    (maskOf (V W words claims pf) i == 1) = true ↔ maskN words i.toNat = 1 := by
  have h0 : i.toNat = 0 ↔ i = 0 := ⟨fun h => UInt64.toNat_inj.1 (by rw [h]; rfl), fun h => by rw [h]; rfl⟩
  have hm : maskOf (V W words claims pf) i = if words.getD 1 0 = 1 ∧ i = 0 then 1 else 0 := by
    show (if (words.getD 1 0 == 1 && i == 0) = true then (1 : UInt64) else 0) = _
    simp only [Bool.and_eq_true, beq_iff_eq]
  rw [hm]
  unfold maskN
  simp only [h0]
  by_cases h : words.getD 1 0 = 1 ∧ i = 0
  · rw [ite_eq_left h, ite_eq_left h]; decide
  · rw [ite_eq_right h, ite_eq_right h]; decide

theorem fib_shl (k : UInt64) (hk : k.toNat ≤ 16) : ((1 : UInt64) <<< k).toNat = 2 ^ k.toNat := by
  have h1 : 2 ^ k.toNat ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) hk
  rw [UInt64.toNat_shiftLeft, toNat_one, Nat.mod_eq_of_lt (show k.toNat < 64 by omega), Nat.shiftLeft_eq, Nat.one_mul,
    Nat.mod_eq_of_lt (by omega)]

theorem fib_mul_nat (a b : UInt64) (h : a.toNat * b.toNat < 2 ^ 64) : (a * b).toNat = a.toNat * b.toNat := by
  rw [UInt64.toNat_mul, Nat.mod_eq_of_lt h]

theorem fib_ofNat_toNat (j : UInt64) : UInt64.ofNat j.toNat = j :=
  UInt64.toNat_inj.1 (UInt64.toNat_ofNat_of_lt' j.toNat_lt)

/-! ## A fiber's value -/

/-- A fold that ends live ends with room. -/
theorem fib_foldGo_cap (rb j n src half xinv zinv : UInt64) (t : Tok F Dg S)
    (hl : (foldGo (H := V W words claims pf) rb j n src half xinv zinv t).err = 0) :
    (foldGo (H := V W words claims pf) rb j n src half xinv zinv t).s.length < cap := by
  generalize hk : n.toNat = k
  induction k generalizing j n src half xinv zinv t with
  | zero =>
    rw [foldGo] at hl ⊢
    simp only [not_pos_of_toNat_zero hk, ↓reduceDIte] at hl ⊢
    exact (pushM_pushed hl).2.2
  | succ k ih =>
    have hn : 0 < n := pos_of_toNat_succ hk
    rw [foldGo] at hl ⊢
    simp only [hn, ↓reduceDIte] at hl ⊢
    exact ih _ _ _ _ _ _ _ hl (by rw [toNat_pred hn]; omega)

/-- `fiberValue_model`, with the room before and after. -/
theorem fib_fiberValue (hW : EmbHom W) (i cb ob j q : UInt64) (t : Tok F Dg S)
    (hnc : custom (V W words claims pf) i = false) (hi : i.toNat ≤ 54)
    (hk : kN words i.toNat ≤ 16) (hkd : kN words i.toNat ≤ dN words i.toNat) (hd : dN words i.toNat ≤ 54)
    (hcb : cb.toNat + kN words i.toNat + maskN words i.toNat ≤ t.s.length)
    (hob : ob.toNat + (j.toNat + 1) * 2 ^ kN words i.toNat ≤ t.s.length)
    (hl : (fiberValue (H := V W words claims pf) i cb ob j q t).err = 0) :
    (∃ xs : List F,
      Pushed t (fiberValue (H := V W words claims pf) i cb ob j q t)
        (xs ++ [fiberValAt W words claims pf t.s i cb.toNat ob.toNat j.toNat q]))
      ∧ t.err = 0 ∧ t.s.length < cap
      ∧ (fiberValue (H := V W words claims pf) i cb ob j q t).s.length < cap := by
  have hc : cap < 2 ^ 33 := by decide
  have hz : (0 : UInt64).toNat = 0 := rfl
  have hkn := fib_kOf_nat W words claims pf i hi
  have hdn := fib_dOf_nat W words claims pf i hi
  have hw := fib_shl (kOf (V W words claims pf) i) (by rw [hkn]; exact hk)
  rw [hkn] at hw
  have hhalf : (((1 : UInt64) <<< kOf (V W words claims pf) i) >>> 1).toNat
      = 2 ^ (kOf (V W words claims pf) i).toNat / 2 := by
    rw [UInt64.toNat_shiftRight, hw, hkn]; simp [Nat.shiftRight_eq_div_pow]
  have hx : W.emb (W.finv (fpow (V W words claims pf) (gen (V W words claims pf) (dOf (V W words claims pf) i)) q))
      = LawfulField.inv (ringPow (genF W words claims pf i) q.toNat) := by
    rw [hW.inv, emb_fpow W words claims pf hW]; rfl
  have hzi : W.emb (W.finv (gen (V W words claims pf) (kOf (V W words claims pf) i)))
      = LawfulField.inv (ringPow (genF W words claims pf i) (2 ^ (dN words i.toNat - kN words i.toNat))) := by
    have hdk : (dOf (V W words claims pf) i - kOf (V W words claims pf) i).toNat
        = dN words i.toNat - kN words i.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), hdn, hkn]
    have hback : dOf (V W words claims pf) i - (dOf (V W words claims pf) i - kOf (V W words claims pf) i)
        = kOf (V W words claims pf) i := by
      apply UInt64.toNat_inj.1
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), hdk, hdn, hkn]; omega
    have h := emb_gen_pow W words claims pf hW (dOf (V W words claims pf) i)
      (dOf (V W words claims pf) i - kOf (V W words claims pf) i) (by omega) (by omega)
    rw [hback, hdk] at h
    rw [hW.inv, ← h]; rfl
  unfold fiberValue at hl ⊢
  rw [hnc] at hl ⊢
  simp only [Bool.false_eq_true, ↓reduceIte] at hl ⊢
  have key : ∀ t' : Tok F Dg S, t' = foldGo (H := V W words claims pf) cb 0 (kOf (V W words claims pf) i)
        (ob + j * (1 : UInt64) <<< kOf (V W words claims pf) i)
        (((1 : UInt64) <<< kOf (V W words claims pf) i) >>> 1)
        (Ops.finv (V W words claims pf)
          (fpow (V W words claims pf) (gen (V W words claims pf) (dOf (V W words claims pf) i)) q))
        (Ops.finv (V W words claims pf) (gen (V W words claims pf) (kOf (V W words claims pf) i))) t → t'.err = 0 →
      ∃ (xs : List F) (v : F), Pushed t t' (xs ++ [v]) ∧ t.err = 0 ∧ t.s.length < cap
        ∧ foldLeaf (sl t.s cb.toNat (kN words i.toNat))
          (LawfulField.inv (ringPow (genF W words claims pf i) q.toNat))
          (LawfulField.inv (ringPow (genF W words claims pf i) (2 ^ (dN words i.toNat - kN words i.toNat))))
          (sl t.s (ob.toNat + j.toNat * 2 ^ kN words i.toNat) (2 ^ kN words i.toNat)) = [v] := by
    intro t' ht' hlg
    subst ht'
    obtain ⟨_, hcap⟩ := foldGo_live W words claims pf _ _ _ _ _ _ _ _ hlg
    rw [Nat.add_mul, Nat.one_mul] at hob
    have hjw : (j * (1 : UInt64) <<< kOf (V W words claims pf) i).toNat = j.toNat * 2 ^ kN words i.toNat := by
      rw [fib_mul_nat _ _ (by rw [hw]; omega), hw]
    have hsrc : (ob + j * (1 : UInt64) <<< kOf (V W words claims pf) i).toNat
        = ob.toNat + j.toNat * 2 ^ kN words i.toNat := by
      rw [toNat_add_lt _ _ (by rw [hjw]; omega), hjw]
    obtain ⟨xs, v, hp, h0, hv⟩ := foldGo_model W words claims pf hW _ _ _ _ _ _ _ t hlg
      (by omega) hhalf (by rw [hz]; omega) (by rw [hsrc, hkn]; omega)
    refine ⟨xs, v, hp, h0, hcap, ?_⟩
    rw [hz, Nat.add_zero, hkn, hsrc] at hv
    rw [← hx, ← hzi]
    exact hv
  by_cases hm : maskN words i.toNat = 1
  · have hm' := (fib_mask W words claims pf i).2 hm
    rw [ite_eq_left hm'] at hl ⊢
    obtain ⟨hp2, hlg, hcap2⟩ := pushM_pushed hl
    obtain ⟨xs, v, hp, h0, hcap, hv⟩ := key _ rfl hlg
    have hcapg := fib_foldGo_cap W words claims pf _ _ _ _ _ _ _ _ hlg
    refine ⟨⟨xs ++ [v], ?_⟩, h0, hcap, hcap2⟩
    have hgoal := hp.trans hp2
    have hck : (cb + kOf (V W words claims pf) i).toNat = cb.toNat + kN words i.toNat := by
      rw [toNat_add_lt _ _ (by omega), hkn]
    have htop := top_one W words claims pf _ _ _ (by rw [hp.s, ← List.append_assoc]) hcapg
    have hval : fiberValAt W words claims pf t.s i cb.toNat ob.toNat j.toNat q
        = add v (mul (getM t (cb + kOf (V W words claims pf) i)) (pextM W pf 5 i j)) := by
      unfold fiberValAt
      rw [ite_eq_left hm, fib_ofNat_toNat]
      dsimp only [fiberVal]
      rw [hv]
      unfold getM
      rw [hck]; rfl
    rw [hval, ← getM_pushed hp (by rw [hck]; omega)]
    change Pushed t _ (xs ++ [v] ++ [add (toF (top (H := V W words claims pf) _ 1))
      (mul (getM _ (cb + kOf (V W words claims pf) i)) (pextM W pf 5 i j))]) at hgoal
    rw [htop] at hgoal
    exact hgoal
  · have hm' := mt (fib_mask W words claims pf i).1 hm
    rw [ite_eq_right hm'] at hl ⊢
    obtain ⟨xs, v, hp, h0, hcap, hv⟩ := key _ rfl hl
    refine ⟨⟨xs, ?_⟩, h0, hcap, fib_foldGo_cap W words claims pf _ _ _ _ _ _ _ _ hl⟩
    have hval : fiberValAt W words claims pf t.s i cb.toNat ob.toNat j.toNat q = v := by
      unfold fiberValAt
      rw [ite_eq_right hm]
      dsimp only [fiberVal]
      rw [hv]; rfl
    rw [hval]
    exact hp

/-- **A fiber's value.** In a round whose opening the code checks itself, on a live token that
holds the round's challenges (and `β`) at `cb` and the fiber's values at `ob + j 2^k`: when
`fiberValue` ends live it only pushed elements, the last of them `fiberValAt`. -/
theorem fiberValue_model (hW : EmbHom W) (i cb ob j q : UInt64) (t : Tok F Dg S)
    (hnc : custom (V W words claims pf) i = false) (hi : i.toNat ≤ 54)
    (hk : kN words i.toNat ≤ 16) (hkd : kN words i.toNat ≤ dN words i.toNat) (hd : dN words i.toNat ≤ 54)
    (hcb : cb.toNat + kN words i.toNat + maskN words i.toNat ≤ t.s.length)
    (hob : ob.toNat + (j.toNat + 1) * 2 ^ kN words i.toNat ≤ t.s.length)
    (hl : (fiberValue (H := V W words claims pf) i cb ob j q t).err = 0) :
    ∃ xs : List F,
      Pushed t (fiberValue (H := V W words claims pf) i cb ob j q t)
        (xs ++ [fiberValAt W words claims pf t.s i cb.toNat ob.toNat j.toNat q])
      ∧ t.err = 0 := by
  obtain ⟨⟨xs, hp⟩, h0, _⟩ := fib_fiberValue W words claims pf hW i cb ob j q t hnc hi hk hkd hd hcb hob hl
  exact ⟨xs, hp, h0⟩

/-- **The point a fiber folds to** is the `q`-th power of the generator of the folded domain. -/
theorem fiberPt_model (hW : EmbHom W) (i q : UInt64) (hi : i.toNat ≤ 54)
    (hkd : kN words i.toNat ≤ dN words i.toNat) (hd : dN words i.toNat ≤ 54) :
    toF (fiberPt (H := V W words claims pf) i q)
      = ringPow (ringPow (genF W words claims pf i) (2 ^ kN words i.toNat)) q.toNat := by
  have hkn := fib_kOf_nat W words claims pf i hi
  have hdn := fib_dOf_nat W words claims pf i hi
  have h := emb_gen_pow W words claims pf hW (dOf (V W words claims pf) i) (kOf (V W words claims pf) i)
    (by omega) (by omega)
  rw [hkn] at h
  show mul one (W.emb (fpow (V W words claims pf)
    (gen (V W words claims pf) (dOf (V W words claims pf) i - kOf (V W words claims pf) i)) q)) = _
  rw [LawfulCommRing.one_mul, emb_fpow W words claims pf hW, ← h]
  rfl

/-! ## An opening of whole leaves -/

set_option linter.unusedVariables false in
/-- **An opening of whole leaves, checked.** In a round whose opening the code checks itself:
when `openCheck` ends live on a live token with the round's fiber indices at `qb`, the lengths of
the opening are the round's (`openShapeOk`), the scratch list grew by exactly the `nq 2^k` opened
values (the proof's base values of round `0` as elements, its extension values later), and the
word list only grew. -/
theorem openCheck_model (i cb qb nq : UInt64) (t : Tok F Dg S)
    (hnc : custom (V W words claims pf) i = false) (hi : i.toNat ≤ 54) (hk : kN words i.toNat ≤ 16)
    (hnq : nq.toNat ≤ 1048575) (hqb : qb.toNat + nq.toNat ≤ t.ws.length)
    (hl : (openCheck (H := V W words claims pf) i cb qb nq t).err = 0) :
    t.err = 0 ∧ openShapeOk (V W words claims pf) i nq = true
      ∧ (openCheck (H := V W words claims pf) i cb qb nq t).s
          = t.s ++ (List.range (nq.toNat * 2 ^ kN words i.toNat)).map (fun j =>
              pextM W pf (if i = 0 then 6 else 5) i (UInt64.ofNat j))
      ∧ (∃ ys zs, (openCheck (H := V W words claims pf) i cb qb nq t).ws = t.ws ++ ys
          ∧ (openCheck (H := V W words claims pf) i cb qb nq t).ds = t.ds ++ zs ∧ ys.length = zs.length)
      ∧ (openCheck (H := V W words claims pf) i cb qb nq t).tr = t.tr
      ∧ (openCheck (H := V W words claims pf) i cb qb nq t).msg = t.msg := by
  have hkn := fib_kOf_nat W words claims pf i hi
  have hw := fib_shl (kOf (V W words claims pf) i) (by rw [hkn]; exact hk)
  rw [hkn] at hw
  have hN : (nq * (1 : UInt64) <<< kOf (V W words claims pf) i).toNat = nq.toNat * 2 ^ kN words i.toNat := by
    have h1 : 2 ^ kN words i.toNat ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) hk
    have h2 := Nat.mul_le_mul hnq h1
    rw [fib_mul_nat _ _ (by rw [hw]; omega), hw]
  unfold openCheck at hl ⊢
  rw [hnc] at hl ⊢
  simp only [Bool.false_eq_true, ↓reduceIte] at hl ⊢
  by_cases hs : openShapeOk (V W words claims pf) i nq = true
  · rw [ite_eq_left hs] at hl ⊢
    obtain ⟨ys2, zs2, h3⟩ := rootCheck_frame W words claims pf _ _ _ _ _ hl
    have hl2 := h3.live
    obtain ⟨ys1, zs1, h2⟩ := fib_forN_pushD
      (fun j t' => Ops.getW (H := V W words claims pf) t' (qb + j)) _ _ (fun _ _ => rfl) _ _ _ hl2
    obtain ⟨h1, h0⟩ := forN_pushed (fun j => pextM W pf (if i == 0 then 6 else 5) i j) _
      (fun _ _ => rfl) _ _ _ h2.live
    have h23 := h2.trans h3
    refine ⟨h0, hs, ?_, ⟨_, _, h23.ws.trans (congrArg (· ++ _) h1.ws), h23.ds.trans (congrArg (· ++ _) h1.ds), h23.len⟩,
      h23.tr.trans h1.tr, h23.msg.trans h1.msg⟩
    refine h23.s.trans (h1.s.trans ?_)
    rw [hN]
    simp only [UInt64.zero_add, beq_iff_eq]
  · rw [ite_eq_right hs] at hl
    exact absurd hl (failM_dead _ _)

/-! ## The last round's fibers -/

/-- `fiberValAt` reads a longer list as the list it extends. -/
theorem fib_valAt_append (s xs : List F) (i : UInt64) (cb ob j : Nat) (q : UInt64)
    (hcb : cb + kN words i.toNat + maskN words i.toNat ≤ s.length)
    (hob : ob + (j + 1) * 2 ^ kN words i.toNat ≤ s.length) :
    fiberValAt W words claims pf (s ++ xs) i cb ob j q = fiberValAt W words claims pf s i cb ob j q := by
  rw [Nat.add_mul, Nat.one_mul] at hob
  unfold fiberValAt
  rw [sl_append_left _ _ _ _ (by omega), sl_append_left _ _ _ _ (by omega)]
  by_cases hm : maskN words i.toNat = 1
  · rw [ite_eq_left hm, ite_eq_left hm, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega)]
  · rw [ite_eq_right hm, ite_eq_right hm]

/-- A caller-checked opening stores one folded value per fiber. An opening checked here
stores every element of each leaf. -/
def fiberWidth (i : UInt64) : Nat :=
  if custom (V W words claims pf) i then 1 else 2 ^ kN words i.toNat

/-- The branch-specific value actually consumed by `shiftTerms` and `finalFolds`. -/
def readFiber (s : List F) (i : UInt64) (cb ob j : Nat) (q : UInt64) : F :=
  if custom (V W words claims pf) i then s.getD (ob + j) zero
  else fiberValAt W words claims pf s i cb ob j q

theorem readFiber_append (s xs : List F) (i : UInt64) (cb ob j : Nat) (q : UInt64)
    (hcb : cb + kN words i.toNat + maskN words i.toNat ≤ s.length)
    (hob : ob + (j + 1) * fiberWidth W words claims pf i ≤ s.length) :
    readFiber W words claims pf (s ++ xs) i cb ob j q = readFiber W words claims pf s i cb ob j q := by
  unfold readFiber
  unfold fiberWidth at hob
  split
  · rename_i h
    rw [ite_eq_left h, Nat.mul_one] at hob
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
  · rename_i h
    rw [ite_eq_right h] at hob
    exact fib_valAt_append W words claims pf s xs i cb ob j q hcb hob

/-- The scratch read in the callback branch is in bounds, uses the original offset and
pushes the returned entry. The built-in branch still performs the fold. -/
theorem readFiber_model (hW : EmbHom W) (i cb ob j q : UInt64) (t : Tok F Dg S)
    (hi : i.toNat ≤ 54)
    (hk : kN words i.toNat ≤ 16) (hkd : kN words i.toNat ≤ dN words i.toNat) (hd : dN words i.toNat ≤ 54)
    (hcb : cb.toNat + kN words i.toNat + maskN words i.toNat ≤ t.s.length)
    (hob : ob.toNat + (j.toNat + 1) * fiberWidth W words claims pf i ≤ t.s.length)
    (hl : (fiberValue (H := V W words claims pf) i cb ob j q t).err = 0) :
    (∃ xs : List F,
      Pushed t (fiberValue (H := V W words claims pf) i cb ob j q t)
        (xs ++ [readFiber W words claims pf t.s i cb.toNat ob.toNat j.toNat q]))
      ∧ t.err = 0 ∧ t.s.length < cap
      ∧ (fiberValue (H := V W words claims pf) i cb ob j q t).s.length < cap := by
  unfold fiberWidth at hob
  unfold readFiber
  by_cases h : custom (V W words claims pf) i = true
  · rw [ite_eq_left h, Nat.mul_one] at hob
    rw [ite_eq_left h]
    unfold fiberValue at hl ⊢
    rw [ite_eq_left h] at hl ⊢
    obtain ⟨hp, h0, hc⟩ := pushM_pushed hl
    have hcap : cap < 2 ^ 33 := by decide
    have hs := (pushM_live hl).2.1
    refine ⟨⟨[], ?_⟩, h0, by omega, hc⟩
    have e : (ob + j).toNat = ob.toNat + j.toNat := toNat_add_lt _ _ (by omega)
    rw [← e]
    exact hp
  · rw [ite_eq_right h] at hob ⊢
    exact fib_fiberValue W words claims pf hW i cb ob j q t (by simpa using h) hi hk hkd hd hcb hob hl

/-- **The last round's fibers against the final polynomial.** In either opening
mode, on a live token that holds the round's challenges at `cb`, the `nq` fibers' values
at `ob`, their indices at `qb` and the final coefficients at `fb`: when `finalFolds` ends live it
only pushed elements, and every fiber's value is the final polynomial at the fiber's point. -/
theorem finalFolds_model (hW : EmbHom W) (fb i cb qb nq ob : UInt64) (t : Tok F Dg S)
    (hi : i.toNat ≤ 54)
    (hk : kN words i.toNat ≤ 16) (hkd : kN words i.toNat ≤ dN words i.toNat) (hd : dN words i.toNat ≤ 54)
    (hcb : cb.toNat + kN words i.toNat + maskN words i.toNat ≤ t.s.length)
    (hob : ob.toNat + nq.toNat * fiberWidth W words claims pf i ≤ t.s.length)
    (hfb : fb.toNat + fD words ≤ t.s.length)
    (hqb : qb.toNat + nq.toNat ≤ t.ws.length) (hwc : t.ws.length < cap)
    (hl : (finalFolds (H := V W words claims pf) fb i cb qb nq ob t).err = 0) :
    (∃ xs : List F, Pushed t (finalFolds (H := V W words claims pf) fb i cb qb nq ob t) xs) ∧ t.err = 0
      ∧ ∀ j, j < nq.toNat →
          readFiber W words claims pf t.s i cb.toNat ob.toNat j (t.ws.getD (qb.toNat + j) 0)
            = UniPoly.evalCoeffs (sl t.s fb.toNat (fD words))
                (toF (fiberPt (H := V W words claims pf) i (t.ws.getD (qb.toNat + j) 0))) := by
  have hc : cap < 2 ^ 33 := by decide
  unfold finalFolds at hl ⊢
  generalize hn : nq.toNat = n at hob hqb ⊢
  induction n generalizing nq with
  | zero =>
    rw [forN_zero _ _ _ _ hn] at hl ⊢
    exact ⟨⟨[], Pushed.refl t⟩, hl, fun j hj => absurd hj (by omega)⟩
  | succ n ih =>
    have hn2 : (UInt64.ofNat n).toNat = n :=
      UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)
    rw [forN_snoc _ _ _ _ n hn] at hl ⊢
    have hob' : ob.toNat + n * fiberWidth W words claims pf i ≤ t.s.length := by
      rw [Nat.add_mul] at hob; omega
    have IH := fun h => ih (UInt64.ofNat n) h hn2 hob' (by omega)
    clear ih
    revert hl IH
    generalize forN _ 0 (UInt64.ofNat n) t = t0
    intro hl IH
    dsimp only at hl ⊢
    by_cases hdead : dead (H := V W words claims pf) t0 = true
    · rw [ite_eq_left hdead] at hl
      have h1 : (t0.err != 0) = true := hdead
      rw [hl] at h1
      exact absurd h1 (by decide)
    rw [ite_eq_right hdead] at hl ⊢
    have h00 : t0.err = 0 := by
      have h1 : ¬ (t0.err != 0) = true := hdead
      simpa using h1
    obtain ⟨⟨xs, hp⟩, h0, hall⟩ := IH h00
    have hj : ((0 : UInt64) + UInt64.ofNat n).toNat = n := toNat_zero_add_ofNat n (by omega)
    have hq : Ops.getW (H := V W words claims pf) t0 (qb + (0 + UInt64.ofNat n))
        = t.ws.getD (qb.toNat + n) 0 := by
      show t0.ws.getD (qb + (0 + UInt64.ofNat n)).toNat 0 = _
      rw [toNat_add_lt _ _ (by omega), hj, hp.ws]
    rw [hq] at hl ⊢
    generalize hqq : t.ws.getD (qb.toNat + n) 0 = q at hl ⊢
    split at hl
    case isFalse => exact absurd hl (failM_dead _ _)
    case isTrue hz =>
    rw [ite_eq_left hz]
    have hlen : t.s.length ≤ t0.s.length := by rw [hp.s, List.length_append]; omega
    obtain ⟨⟨ys, hp1⟩, _, _, hcap1⟩ := readFiber_model W words claims pf hW i cb ob (0 + UInt64.ofNat n) q t0
      hi hk hkd hd (by omega) (by rw [hj]; omega) hl
    have htop := top_one W words claims pf _ _ _ (by rw [hp1.s, ← List.append_assoc]) hcap1
    have hpp := hp.trans hp1
    have hho := hornerC_model W words claims pf _ fb (finalDim (V W words claims pf))
      (fiberPt (H := V W words claims pf) i q)
      (by rw [hpp.s, List.length_append]; exact Nat.le_trans hfb (Nat.le_add_right _ _)) hcap1
    have heq : toF (hornerC (H := V W words claims pf) (fiberValue (H := V W words claims pf) i cb ob
          (0 + UInt64.ofNat n) q t0) fb (finalDim (V W words claims pf)) (fiberPt (H := V W words claims pf) i q))
        = toF (top (H := V W words claims pf) (fiberValue (H := V W words claims pf) i cb ob
          (0 + UInt64.ofNat n) q t0) 1) := by
      apply LawfulCommRing.eq_of_sub_eq_zero
      by_cases h : sub (toF (hornerC (H := V W words claims pf) (fiberValue (H := V W words claims pf) i cb ob
          (0 + UInt64.ofNat n) q t0) fb (finalDim (V W words claims pf)) (fiberPt (H := V W words claims pf) i q)))
        (toF (top (H := V W words claims pf) (fiberValue (H := V W words claims pf) i cb ob
          (0 + UInt64.ofNat n) q t0) 1)) = zero
      · exact h
      · have hz' : ((if sub (toF (hornerC (H := V W words claims pf) (fiberValue (H := V W words claims pf) i cb ob
            (0 + UInt64.ofNat n) q t0) fb (finalDim (V W words claims pf)) (fiberPt (H := V W words claims pf) i q)))
          (toF (top (H := V W words claims pf) (fiberValue (H := V W words claims pf) i cb ob
            (0 + UInt64.ofNat n) q t0) 1)) = zero then (1 : UInt64) else 0) == 1) = true := hz
        rw [ite_eq_right h] at hz'
        exact absurd hz' (by decide)
    refine ⟨⟨_, hpp⟩, h0, fun j hjn => ?_⟩
    by_cases hjl : j < n
    · exact hall j hjl
    · obtain rfl : j = n := by omega
      rw [hqq]
      rw [htop, hho, hpp.s, show (finalDim (V W words claims pf)).toNat = fD words from rfl,
        sl_append_left _ _ _ _ hfb, hj, hp.s,
        readFiber_append W words claims pf _ _ _ _ _ _ _ hcb hob] at heq
      exact heq.symm

end model

#assert_std_axioms readFiber_model readFiber_append fiberValue_model fiberPt_model openCheck_model finalFolds_model

end Dsig.Verifier.WhirCModel
