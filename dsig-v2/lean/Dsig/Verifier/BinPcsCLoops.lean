import Dsig.Verifier.BinPcsCFits

/-! # Loops of the compiled `BinPcs` verifier at the model instance

The compiled code (`Dsig.Verifier.BinPcsC`) writes every loop as a direct recursion on a `UInt64`
count. At the model instance (`BinPcsCModel.instModel`) such a loop is a fold over a range of
indices; the lemmas here say so once, for any loop whose unfolding has the shape:

* `acc_loop`: `F i n a = if 0 < n then F (i + 1) (n - 1) (step i a) else a` is the left fold of
  `step` over `i, …, i + n - 1`;
* `rfold_loop`: `F i n = if 0 < n then c i (F (i + 1) (n - 1)) else base` is the right fold;
* `foldl_push`, `foldl_assert`: a left fold of pushes is one push of the list, a left fold of
  checks one check of their conjunction.

They also give the model's operations as the functions of `BinPcsVerify` they are (`m_*`),
for rewriting. -/

namespace Dsig.Verifier.BinPcsCLoops

set_option autoImplicit false

open Dsig.Verifier.BinPcsC
open Dsig.Verifier.BinPcsCModel
open Dsig.Spine.BinPcsVerify
open Dsig.BinField Dsig.Piop CommRingOps
open Dsig.Emit.Duplex (Permutation)

theorem toNat_ofNat_succ_pred {n : Nat} (h : n + 1 < 2 ^ 64) :
    (0 : UInt64) < UInt64.ofNat (n + 1) ∧ UInt64.ofNat (n + 1) - 1 = UInt64.ofNat n := by
  refine ⟨UInt64.lt_iff_toNat_lt.2 (by rw [toNat_ofNat_lt h]; simp), ?_⟩
  apply UInt64.toNat_inj.1
  rw [BinPcsCCoins.toNat_pred (UInt64.lt_iff_toNat_lt.2 (by rw [toNat_ofNat_lt h]; simp)),
    toNat_ofNat_lt h, toNat_ofNat_lt (by omega)]
  rfl

theorem not_lt_zero' : ¬ (0 : UInt64) < UInt64.ofNat 0 := by decide

theorem ofNat_toNat' (i : UInt64) : UInt64.ofNat i.toNat = i := UInt64.ofNat_toNat

/-- **A left-fold loop.** -/
theorem acc_loop {α : Type} (F : UInt64 → UInt64 → α → α) (step : UInt64 → α → α)
    (hF : ∀ i n a, F i n a = if 0 < n then F (i + 1) (n - 1) (step i a) else a) :
    ∀ (n : Nat) (i : UInt64) (a : α), i.toNat + n < 2 ^ 64 →
      F i (UInt64.ofNat n) a = (List.range' i.toNat n).foldl (fun a j => step (UInt64.ofNat j) a) a
  | 0, i, a, _ => by rw [hF]; simp only [not_lt_zero', ↓reduceIte]; rfl
  | n + 1, i, a, h => by
    obtain ⟨hp, hs⟩ := toNat_ofNat_succ_pred (n := n) (by omega)
    rw [hF]; simp only [hp, ↓reduceIte]; rw [hs, acc_loop F step hF n (i + 1) _ (by rw [BinPcsCCoins.toNat_succ (by omega)]; omega),
      BinPcsCCoins.toNat_succ (by omega), List.range'_succ, List.foldl_cons, ofNat_toNat']

/-- **A right-fold loop.** -/
theorem rfold_loop {α : Type} (F : UInt64 → UInt64 → α) (c : UInt64 → α → α) (base : α)
    (hF : ∀ i n, F i n = if 0 < n then c i (F (i + 1) (n - 1)) else base) :
    ∀ (n : Nat) (i : UInt64), i.toNat + n < 2 ^ 64 →
      F i (UInt64.ofNat n) = (List.range' i.toNat n).foldr (fun j r => c (UInt64.ofNat j) r) base
  | 0, i, _ => by rw [hF]; simp only [not_lt_zero', ↓reduceIte]; rfl
  | n + 1, i, h => by
    obtain ⟨hp, hs⟩ := toNat_ofNat_succ_pred (n := n) (by omega)
    rw [hF]; simp only [hp, ↓reduceIte]; rw [hs, rfold_loop F c base hF n (i + 1) (by rw [BinPcsCCoins.toNat_succ (by omega)]; omega),
      BinPcsCCoins.toNat_succ (by omega), List.range'_succ, List.foldr_cons, ofNat_toNat']

/-- A left fold of pushes is one push of their list. -/
theorem foldl_push {β : Type} (g : β → E) : ∀ (L : List β) (tk : Tok),
    L.foldl (fun tk j => { tk with s := tk.s ++ [g j] }) tk = { tk with s := tk.s ++ L.map g }
  | [], tk => by simp
  | j :: L, tk => by
    rw [List.foldl_cons, foldl_push g L]
    simp

/-- A left fold of pushes on the word list is one push of their list. -/
theorem foldl_pushW {β : Type} (g : β → UInt64) : ∀ (L : List β) (tk : Tok),
    L.foldl (fun tk j => { tk with ws := tk.ws ++ [g j] }) tk = { tk with ws := tk.ws ++ L.map g }
  | [], tk => by simp
  | j :: L, tk => by
    rw [List.foldl_cons, foldl_pushW g L]
    simp

/-- A left fold of checks is one check of their conjunction. -/
theorem foldl_assert {β : Type} (p : β → Bool) : ∀ (L : List β) (tk : Tok),
    L.foldl (fun tk j => { tk with ok := tk.ok && p j }) tk = { tk with ok := tk.ok && L.all p }
  | [], tk => by simp
  | j :: L, tk => by
    rw [List.foldl_cons, foldl_assert p L]
    simp [Bool.and_assoc]

theorem tok_eta (tk : Tok) : ({ tk with s := tk.s } : Tok) = tk := rfl

/-- In characteristic two a sum is zero exactly when its terms are equal. -/
theorem add_eq_zero_iff (a b : E) : add a b = zero ↔ a = b := by
  constructor
  · intro h
    have : add (add a b) b = add zero b := by rw [h]
    rw [LawfulCommRing.add_assoc, add_self, LawfulCommRing.add_zero, LawfulCommRing.zero_add] at this
    exact this
  · rintro rfl; exact add_self a

theorem decide_add_eq_zero (a b : E) : decide (add a b = zero) = decide (a = b) :=
  decide_eq_decide.2 (add_eq_zero_iff a b)

theorem sub_eq_add' (a b : E) : sub a b = add a b := by
  rw [LawfulCommRing.sub_eq_add_neg, neg_eq]

variable [Permutation] (words : List Nat) (pf : Proof) (claims : List (List E × E))

local notation "W" => V words pf claims

theorem m_mul (a b : W) : Ops.mul a b = (mul (show E from a) (show E from b) : E) := rfl
theorem m_add (a b : W) : Ops.add a b = (add (show E from a) (show E from b) : E) := rfl
theorem m_zero' : (Ops.zero : W) = (zero : E) := rfl
theorem m_one : (Ops.one : W) = (one : E) := rfl
theorem m_get (tk : Tok) (i : UInt64) : Ops.get (H := W) tk i = tk.s.getD i.toNat zero := rfl
theorem m_getW (tk : Tok) (i : UInt64) : Ops.getW (H := W) tk i = tk.ws.getD i.toNat 0 := rfl
theorem m_len (tk : Tok) : Ops.len (H := W) tk = UInt64.ofNat tk.s.length := rfl
theorem m_lenW (tk : Tok) : Ops.lenW (H := W) tk = UInt64.ofNat tk.ws.length := rfl
theorem m_push (tk : Tok) (h : W) : Ops.push tk h = { tk with s := tk.s ++ [show E from h] } := rfl
theorem m_pushW (tk : Tok) (w : UInt64) : Ops.pushW (H := W) tk w = { tk with ws := tk.ws ++ [w] } := rfl
theorem m_assertZero (tk : Tok) (h : W) :
    Ops.assertZero tk h = { tk with ok := tk.ok && decide ((show E from h) = zero) } := rfl
theorem m_cpt (i j : UInt64) : Ops.cpt (H := W) i j = ((claims.getD i.toNat ([], zero)).1.getD j.toNat zero : E) := rfl
theorem m_cval (i : UInt64) : Ops.cval (H := W) i = ((claims.getD i.toNat ([], zero)).2 : E) := rfl

/-- The length of a token's scratch list, read back, below `2^64`. -/
theorem len_toNat (tk : Tok) (h : tk.s.length < 2 ^ 64) : (Ops.len (H := W) tk).toNat = tk.s.length :=
  toNat_ofNat_lt h

theorem lenW_toNat (tk : Tok) (h : tk.ws.length < 2 ^ 64) : (Ops.lenW (H := W) tk).toNat = tk.ws.length :=
  toNat_ofNat_lt h

#assert_std_axioms acc_loop rfold_loop foldl_push foldl_pushW foldl_assert add_eq_zero_iff sub_eq_add'

end Dsig.Verifier.BinPcsCLoops
