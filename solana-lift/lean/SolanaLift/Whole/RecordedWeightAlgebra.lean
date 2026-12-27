-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.RecordedTerms
import SolanaLift.Whole.RecordedFactors
import SolanaLift.LastProof.OpenWeight
import SolanaLift.LastProof.StepsShift

/-!
# Algebraic identities and compositional evaluation for the emitted weight

1. `shiftFold_eq`: `shiftFold` computes the shifted and wrapped inner products of
   two `eqTab` tables, yielding `Weigh.rowsUp`, `Weigh.turned`, and `Weigh.fixW`.
2. `eqPowVal_eq_eqPow`: `eqPowVal` over the precomputed 3-variable cubes equals
   `Opening.eqPow (natToRing y) xs`.
3. `EvalG`: compositional Hoare logic on `Gen` tracking both `afterSteps` over
   `VSt` and the emitted `Weight.inputs` terms.
-/

namespace SolanaLift.LastProof.OpeningRun.Weight

open Dsig.LastProof.Ext Dsig.Piop Dsig.Piop.Twist
open SolanaLift.SolanaSquared.Whole (primitiveSteps afterSteps)
open SolanaLift.LastProof.Weigh
open CommRingOps LawfulCommRing

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

/-! ## Pure `shiftFold` algebra -/

def shiftS (a b : List Ext) (i : Nat) : Ext :=
  eqBit (a.getD i zero) (b.getD i zero)

def shiftU (a b : List Ext) (i : Nat) : Ext :=
  CommRingOps.mul (CommRingOps.sub one (a.getD i zero)) (b.getD i zero)

def shiftD (a b : List Ext) (i : Nat) : Ext :=
  CommRingOps.mul (a.getD i zero) (CommRingOps.sub one (b.getD i zero))

theorem shiftS_code (x y : Ext) :
    add (CommRingOps.sub (CommRingOps.sub one x) (CommRingOps.sub y (CommRingOps.mul x y))) (CommRingOps.mul x y) = eqBit x y := by
  unfold eqBit; field_alg

theorem shiftU_code (x y : Ext) :
    CommRingOps.sub y (CommRingOps.mul x y) = CommRingOps.mul (CommRingOps.sub one x) y := by
  field_alg

theorem shiftD_code (x y : Ext) :
    CommRingOps.sub x (CommRingOps.mul x y) = CommRingOps.mul x (CommRingOps.sub one y) := by
  field_alg

private theorem eqTab_snoc (l : List Ext) (x : Ext) (i : Nat) (hi : i < 2 ^ l.length) :
    eqTab (l ++ [x]) i = CommRingOps.mul (eqTab l i) (CommRingOps.sub one x) ∧
    eqTab (l ++ [x]) (i + 2 ^ l.length) = CommRingOps.mul (eqTab l i) x := by
  constructor
  · have h := eqTab_cat l [x] i 0 hi
    rw [Nat.mul_zero, Nat.add_zero] at h
    rw [h]
    change CommRingOps.mul (eqTab l i) (CommRingOps.mul (CommRingOps.sub one x) one) = _
    rw [mul_one]
  · have h := eqTab_cat l [x] i 1 hi
    rw [Nat.mul_one] at h
    rw [h]
    change CommRingOps.mul (eqTab l i) (CommRingOps.mul x one) = _
    rw [mul_one]

private theorem sumTo_congr' {f g : Nat → Ext} {n : Nat}
    (h : ∀ i, i < n → f i = g i) : sumTo f n = sumTo g n :=
  sumTo_congr n h

set_option maxHeartbeats 800000 in
/-- `shiftFold` maintains the non-wrapping sum (`i + amount < 2^n`) in `.1` and
the wrapping sum (`i + amount ≥ 2^n`) in `.2`. -/
theorem shiftFold_eq (n : Nat) :
    ∀ (a b : List Ext), a.length = n → b.length = n → ∀ amount, amount < 2 ^ n →
      shiftFold (shiftS a b) (shiftU a b) (shiftD a b) amount n (one, zero) =
        (sumTo (fun i => CommRingOps.mul (eqTab a i) (eqTab b (i + amount))) (2 ^ n - amount),
         sumTo (fun i => CommRingOps.mul (eqTab a (2 ^ n - amount + i)) (eqTab b i)) amount) := by
  induction n with
  | zero =>
    intro a b ha hb amount hlt
    cases a; cases b
    · have h0 : amount = 0 := by omega
      subst h0
      simp only [shiftFold, Nat.pow_zero, Nat.sub_zero, sumTo, eqTab, mul_one, zero_add]
    · simp at hb
    · simp at ha
  | succ n ih =>
    intro a b ha hb amount hlt
    obtain ⟨as, x, rfl⟩ : ∃ as x, a = as ++ [x] :=
      ⟨a.take n, a[n]'(by omega), by
        rw [← List.take_succ_eq_append_getElem (by omega : n < a.length), ← ha, List.take_length]⟩
    obtain ⟨bs, y, rfl⟩ : ∃ bs y, b = bs ++ [y] :=
      ⟨b.take n, b[n]'(by omega), by
        rw [← List.take_succ_eq_append_getElem (by omega : n < b.length), ← hb, List.take_length]⟩
    have has : as.length = n := by simp at ha; omega
    have hbs : bs.length = n := by simp at hb; omega
    let lo := amount % 2 ^ n
    have hlo : lo < 2 ^ n := Nat.mod_lt amount (Nat.two_pow_pos n)
    have hcongr :
        shiftFold (shiftS (as ++ [x]) (bs ++ [y])) (shiftU (as ++ [x]) (bs ++ [y]))
          (shiftD (as ++ [x]) (bs ++ [y])) amount n (one, zero) =
        shiftFold (shiftS as bs) (shiftU as bs) (shiftD as bs) lo n (one, zero) := by
      have step_same : ∀ m, m ≤ n →
          shiftFold (shiftS (as ++ [x]) (bs ++ [y])) (shiftU (as ++ [x]) (bs ++ [y]))
            (shiftD (as ++ [x]) (bs ++ [y])) amount m (one, zero) =
          shiftFold (shiftS as bs) (shiftU as bs) (shiftD as bs) lo m (one, zero) := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ihm =>
          simp only [shiftFold]
          rw [ihm (by omega)]
          have hbit : (amount >>> m) % 2 = (lo >>> m) % 2 := by
            rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
            have hpm : 0 < 2 ^ m := Nat.two_pow_pos m
            have hpow : 2 ^ n = 2 ^ m * 2 ^ (n - m) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
            have hdecomp : amount = 2 ^ m * (2 ^ (n - m) * (amount / 2 ^ n)) + lo := by
              have hdm := Nat.div_add_mod amount (2 ^ n)
              calc amount = 2 ^ n * (amount / 2 ^ n) + lo := hdm.symm
                _ = (2 ^ m * 2 ^ (n - m)) * (amount / 2 ^ n) + lo := by rw [hpow]
                _ = 2 ^ m * (2 ^ (n - m) * (amount / 2 ^ n)) + lo := by rw [Nat.mul_assoc]
            have hdiv : amount / 2 ^ m = 2 ^ (n - m) * (amount / 2 ^ n) + lo / 2 ^ m := by
              conv => lhs; rw [hdecomp]
              rw [Nat.mul_add_div hpm]
            obtain ⟨d, hd⟩ : ∃ d, n - m = d + 1 := ⟨n - m - 1, by omega⟩
            rw [hdiv, hd, Nat.pow_succ, Nat.mul_comm (2 ^ d) 2, Nat.mul_assoc, Nat.mul_add_mod]
          have ha_get : (as ++ [x]).getD m zero = as.getD m zero := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (show m < as.length by omega)]
          have hb_get : (bs ++ [y]).getD m zero = bs.getD m zero := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (show m < bs.length by omega)]
          rw [hbit]
          simp only [shiftS, shiftU, shiftD, ha_get, hb_get]
      exact step_same n (Nat.le_refl _)
    have hS : shiftS (as ++ [x]) (bs ++ [y]) n = eqBit x y := by
      simp [shiftS, List.getD_eq_getElem?_getD, has, hbs]
    have hU : shiftU (as ++ [x]) (bs ++ [y]) n = CommRingOps.mul (CommRingOps.sub one x) y := by
      simp [shiftU, List.getD_eq_getElem?_getD, has, hbs]
    have hD : shiftD (as ++ [x]) (bs ++ [y]) n = CommRingOps.mul x (CommRingOps.sub one y) := by
      simp [shiftD, List.getD_eq_getElem?_getD, has, hbs]
    have hpow2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
    have h1 := ih as bs has hbs lo hlo
    simp only [shiftFold]
    rw [hcongr, h1, hS, hU, hD]
    have hshift : amount >>> n = amount / 2 ^ n := Nat.shiftRight_eq_div_pow amount n
    rw [hshift]
    have hq_bound : amount / 2 ^ n < 2 := by rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n)]; omega
    by_cases hq : amount / 2 ^ n = 0
    · have hlo_eq : lo = amount := Nat.mod_eq_of_lt (by
        have := Nat.div_eq_zero_iff.mp hq
        omega)
      rw [hq, show (0 : Nat) % 2 = 0 from rfl, ite_eq_left rfl, hlo_eq]
      have hlt_n : amount < 2 ^ n := hlo_eq ▸ hlo
      apply Prod.ext <;> dsimp only
      · -- .1: sum over 2^(n+1) - amount = (2^n - amount) + amount + (2^n - amount)
        symm
        have hsp1 := Weigh.sum_split (fun i => CommRingOps.mul (eqTab (as ++ [x]) i) (eqTab (bs ++ [y]) (i + amount))) (2 ^ n - amount + amount) (2 ^ n - amount)
        have hsp2 := Weigh.sum_split (fun i => CommRingOps.mul (eqTab (as ++ [x]) i) (eqTab (bs ++ [y]) (i + amount))) (2 ^ n - amount) amount
        rw [show (2 ^ n - amount + amount) + (2 ^ n - amount) = 2 ^ (n + 1) - amount by omega] at hsp1
        rw [hsp1, hsp2]
        -- Term 1: i < 2^n - amount (lo bits no carry, hi bit 0 -> 0)
        have t1 : sumTo (fun i => CommRingOps.mul (eqTab (as ++ [x]) i) (eqTab (bs ++ [y]) (i + amount))) (2 ^ n - amount) =
            CommRingOps.mul (sumTo (fun i => CommRingOps.mul (eqTab as i) (eqTab bs (i + amount))) (2 ^ n - amount))
              (CommRingOps.mul (CommRingOps.sub one x) (CommRingOps.sub one y)) := by
          rw [← sum_mulc]
          refine sumTo_congr' fun i hi => ?_
          rw [(eqTab_snoc as x i (by rw [has]; omega)).1, (eqTab_snoc bs y (i + amount) (by rw [hbs]; omega)).1]
          field_alg
        -- Term 2: 2^n - amount ≤ i < 2^n (lo bits carry, hi bit 0 -> 1)
        have t2 : sumTo (fun j => CommRingOps.mul (eqTab (as ++ [x]) (2 ^ n - amount + j))
              (eqTab (bs ++ [y]) (2 ^ n - amount + j + amount))) amount =
            CommRingOps.mul (sumTo (fun j => CommRingOps.mul (eqTab as (2 ^ n - amount + j)) (eqTab bs j)) amount)
              (CommRingOps.mul (CommRingOps.sub one x) y) := by
          rw [← sum_mulc]
          refine sumTo_congr' fun j hj => ?_
          have h1' := (eqTab_snoc as x (2 ^ n - amount + j) (by rw [has]; omega)).1
          have h2' := (eqTab_snoc bs y j (by rw [hbs]; omega)).2
          rw [show 2 ^ n - amount + j + amount = j + 2 ^ bs.length by rw [hbs]; omega]
          rw [h1', h2']
          field_alg
        -- Term 3: 2^n ≤ i < 2^(n+1) - amount (lo bits no carry, hi bit 1 -> 1)
        have t3 : sumTo (fun i => CommRingOps.mul (eqTab (as ++ [x]) ((2 ^ n - amount) + amount + i))
              (eqTab (bs ++ [y]) ((2 ^ n - amount) + amount + i + amount))) (2 ^ n - amount) =
            CommRingOps.mul (sumTo (fun i => CommRingOps.mul (eqTab as i) (eqTab bs (i + amount))) (2 ^ n - amount))
              (CommRingOps.mul x y) := by
          rw [← sum_mulc]
          refine sumTo_congr' fun i hi => ?_
          have h1' := (eqTab_snoc as x i (by rw [has]; omega)).2
          have h2' := (eqTab_snoc bs y (i + amount) (by rw [hbs]; omega)).2
          rw [show (2 ^ n - amount) + amount + i = i + 2 ^ as.length by rw [has]; omega,
              show i + 2 ^ as.length + amount = (i + amount) + 2 ^ bs.length by rw [has, hbs]; omega]
          rw [h1', h2']
          field_alg
        have hcomb : add (add (sumTo (fun i => CommRingOps.mul (eqTab (as ++ [x]) i) (eqTab (bs ++ [y]) (i + amount))) (2 ^ n - amount))
            (sumTo (fun j => CommRingOps.mul (eqTab (as ++ [x]) (2 ^ n - amount + j))
              (eqTab (bs ++ [y]) (2 ^ n - amount + j + amount))) amount))
            (sumTo (fun i => CommRingOps.mul (eqTab (as ++ [x]) ((2 ^ n - amount) + amount + i))
              (eqTab (bs ++ [y]) ((2 ^ n - amount) + amount + i + amount))) (2 ^ n - amount)) =
            add (add (CommRingOps.mul (sumTo (fun i => CommRingOps.mul (eqTab as i) (eqTab bs (i + amount))) (2 ^ n - amount))
              (CommRingOps.mul (CommRingOps.sub one x) (CommRingOps.sub one y)))
              (CommRingOps.mul (sumTo (fun j => CommRingOps.mul (eqTab as (2 ^ n - amount + j)) (eqTab bs j)) amount)
              (CommRingOps.mul (CommRingOps.sub one x) y)))
              (CommRingOps.mul (sumTo (fun i => CommRingOps.mul (eqTab as i) (eqTab bs (i + amount))) (2 ^ n - amount))
              (CommRingOps.mul x y)) := by
          rw [t1, t2, t3]
        refine hcomb.trans ?_
        generalize sumTo (fun i => CommRingOps.mul (eqTab as i) (eqTab bs (i + amount))) (2 ^ n - amount) = S1
        generalize sumTo (fun j => CommRingOps.mul (eqTab as (2 ^ n - amount + j)) (eqTab bs j)) amount = S2
        unfold eqBit
        field_alg
      · -- .2: wrapping sum over j < amount (hi bit 1 -> 0)
        symm
        rw [← sum_mulc]
        refine sumTo_congr' fun j hj => ?_
        have h1' := (eqTab_snoc as x (2 ^ n - amount + j) (by rw [has]; omega)).2
        have h2' := (eqTab_snoc bs y j (by rw [hbs]; omega)).1
        rw [show 2 ^ (n + 1) - amount + j = (2 ^ n - amount + j) + 2 ^ as.length by rw [has]; omega]
        rw [h1', h2']
        field_alg
    · have hq1 : amount / 2 ^ n = 1 := Nat.le_antisymm (Nat.le_of_lt_succ hq_bound) (Nat.pos_of_ne_zero hq)
      have hlo_eq : amount = 2 ^ n + lo := by
        have := Nat.div_add_mod amount (2 ^ n)
        rw [hq1, Nat.mul_one] at this
        exact this.symm
      rw [hq1, show (1 : Nat) % 2 = 1 from rfl, ite_eq_right (by decide)]
      apply Prod.ext <;> dsimp only
      · -- .1: non-wrapping sum over i < 2^(n+1) - amount = 2^n - lo (hi bit 0 -> 1)
        symm
        have heq_len : 2 ^ (n + 1) - amount = 2 ^ n - lo := by omega
        rw [heq_len, ← sum_mulc]
        refine sumTo_congr' fun i hi => ?_
        have h1' := (eqTab_snoc as x i (by rw [has]; omega)).1
        have h2' := (eqTab_snoc bs y (i + lo) (by rw [hbs]; omega)).2
        rw [show i + amount = (i + lo) + 2 ^ bs.length by rw [hbs]; omega]
        rw [h1', h2']
        field_alg
      · -- .2: wrapping sum over j < amount = lo + (2^n - lo) + lo
        symm
        have hsp1 := Weigh.sum_split (fun i => CommRingOps.mul (eqTab (as ++ [x]) (2 ^ (n + 1) - amount + i)) (eqTab (bs ++ [y]) i)) (lo + (2 ^ n - lo)) lo
        have hsp2 := Weigh.sum_split (fun i => CommRingOps.mul (eqTab (as ++ [x]) (2 ^ (n + 1) - amount + i)) (eqTab (bs ++ [y]) i)) lo (2 ^ n - lo)
        rw [show lo + (2 ^ n - lo) + lo = amount by omega] at hsp1
        rw [hsp1, hsp2]
        -- Part A: j < lo (a has hi=0, b has hi=0, carry=1)
        have pA : sumTo (fun j => CommRingOps.mul (eqTab (as ++ [x]) (2 ^ (n + 1) - amount + j))
              (eqTab (bs ++ [y]) j)) lo =
            CommRingOps.mul (sumTo (fun j => CommRingOps.mul (eqTab as (2 ^ n - lo + j)) (eqTab bs j)) lo)
              (CommRingOps.mul (CommRingOps.sub one x) (CommRingOps.sub one y)) := by
          rw [← sum_mulc]
          refine sumTo_congr' fun j hj => ?_
          rw [show 2 ^ (n + 1) - amount + j = 2 ^ n - lo + j by omega]
          rw [(eqTab_snoc as x (2 ^ n - lo + j) (by rw [has]; omega)).1, (eqTab_snoc bs y j (by rw [hbs]; omega)).1]
          field_alg
        -- Part B: lo ≤ j < 2^n (a has hi=1, b has hi=0, carry=0)
        have pB : sumTo (fun i => CommRingOps.mul (eqTab (as ++ [x]) (2 ^ (n + 1) - amount + (lo + i)))
              (eqTab (bs ++ [y]) (lo + i))) (2 ^ n - lo) =
            CommRingOps.mul (sumTo (fun i => CommRingOps.mul (eqTab as i) (eqTab bs (i + lo))) (2 ^ n - lo))
              (CommRingOps.mul x (CommRingOps.sub one y)) := by
          rw [← sum_mulc]
          refine sumTo_congr' fun i hi => ?_
          rw [show 2 ^ (n + 1) - amount + (lo + i) = i + 2 ^ as.length by rw [has]; omega,
              show lo + i = i + lo by omega]
          rw [(eqTab_snoc as x i (by rw [has]; omega)).2, (eqTab_snoc bs y (i + lo) (by rw [hbs]; omega)).1]
          field_alg
        -- Part C: 2^n ≤ j < 2^n + lo (a has hi=1, b has hi=1, carry=1)
        have pC : sumTo (fun j => CommRingOps.mul (eqTab (as ++ [x]) (2 ^ (n + 1) - amount + (lo + (2 ^ n - lo) + j)))
              (eqTab (bs ++ [y]) (lo + (2 ^ n - lo) + j))) lo =
            CommRingOps.mul (sumTo (fun j => CommRingOps.mul (eqTab as (2 ^ n - lo + j)) (eqTab bs j)) lo)
              (CommRingOps.mul x y) := by
          rw [← sum_mulc]
          refine sumTo_congr' fun j hj => ?_
          rw [show 2 ^ (n + 1) - amount + (lo + (2 ^ n - lo) + j) = (2 ^ n - lo + j) + 2 ^ as.length by rw [has]; omega,
              show lo + (2 ^ n - lo) + j = j + 2 ^ bs.length by rw [hbs]; omega]
          rw [(eqTab_snoc as x (2 ^ n - lo + j) (by rw [has]; omega)).2, (eqTab_snoc bs y j (by rw [hbs]; omega)).2]
          field_alg
        have hcomb : add (add (sumTo (fun j => CommRingOps.mul (eqTab (as ++ [x]) (2 ^ (n + 1) - amount + j))
            (eqTab (bs ++ [y]) j)) lo)
            (sumTo (fun i => CommRingOps.mul (eqTab (as ++ [x]) (2 ^ (n + 1) - amount + (lo + i)))
              (eqTab (bs ++ [y]) (lo + i))) (2 ^ n - lo)))
            (sumTo (fun j => CommRingOps.mul (eqTab (as ++ [x]) (2 ^ (n + 1) - amount + (lo + (2 ^ n - lo) + j)))
              (eqTab (bs ++ [y]) (lo + (2 ^ n - lo) + j))) lo) =
            add (add (CommRingOps.mul (sumTo (fun j => CommRingOps.mul (eqTab as (2 ^ n - lo + j)) (eqTab bs j)) lo)
              (CommRingOps.mul (CommRingOps.sub one x) (CommRingOps.sub one y)))
              (CommRingOps.mul (sumTo (fun i => CommRingOps.mul (eqTab as i) (eqTab bs (i + lo))) (2 ^ n - lo))
              (CommRingOps.mul x (CommRingOps.sub one y))))
              (CommRingOps.mul (sumTo (fun j => CommRingOps.mul (eqTab as (2 ^ n - lo + j)) (eqTab bs j)) lo)
              (CommRingOps.mul x y)) := by
          rw [pA, pB, pC]
        refine hcomb.trans ?_
        generalize sumTo (fun j => CommRingOps.mul (eqTab as (2 ^ n - lo + j)) (eqTab bs j)) lo = S1
        generalize sumTo (fun i => CommRingOps.mul (eqTab as i) (eqTab bs (i + lo))) (2 ^ n - lo) = S2
        unfold eqBit
        field_alg

/-- Shifted rows plus boundary terms equal `Weigh.rowsUp`. -/
theorem shiftFold_rowsUp (xr cr : List Ext) (hcr : cr.length = xr.length) (up : Nat) (hup : up < 2 ^ xr.length) :
    add (shiftFold (shiftS xr cr) (shiftU xr cr) (shiftD xr cr) up xr.length (one, zero)).1
      (CommRingOps.mul (eqTab xr 0) (sumTo (eqTab cr) up)) =
    Weigh.rowsUp xr cr up := by
  rw [shiftFold_eq xr.length xr cr rfl hcr up hup]
  exact (Weigh.rowsUp_split xr cr hcr up (Nat.le_of_lt hup)).symm

/-- Non-wrapping plus wrapping sum equals `Weigh.turned`. -/
theorem shiftFold_turned (xp zp : List Ext) (hxp : xp.length = 6) (hzp : zp.length = 6)
    (turn : Nat) (ht : turn < 64) :
    let res := shiftFold (shiftS xp zp) (shiftU xp zp) (shiftD xp zp) turn 6 (one, zero)
    add res.1 res.2 = Weigh.turned xp zp turn := by
  dsimp only
  rw [shiftFold_eq 6 xp zp hxp hzp turn (by simpa using ht)]
  unfold Weigh.turned
  have hsp := Weigh.sum_split (fun u => CommRingOps.mul (eqTab xp u) (eqTab zp ((u + turn) % 64))) (64 - turn) turn
  rw [show 64 - turn + turn = 64 by omega] at hsp
  rw [hsp]
  congr 1
  · refine sumTo_congr' fun u hu => ?_
    rw [Nat.mod_eq_of_lt (by omega)]
  · refine sumTo_congr' fun i hi => ?_
    rw [show (64 - turn + i + turn) % 64 = i by omega]

/-- `shiftFold` with `zw ++ [zero]` and `xp` shifted by `8` equals `fixW` for `b + 8`. -/
theorem shiftFold_ends (zw xp : List Ext) (hzw : zw.length = 5) (hxp : xp.length = 6) :
    (shiftFold (shiftS (zw ++ [zero]) xp) (shiftU (zw ++ [zero]) xp)
      (shiftD (zw ++ [zero]) xp) 8 6 (one, zero)).1 =
    sumTo (fun b => CommRingOps.mul (eqTab zw b) (eqTab xp (8 + b))) 32 := by
  rw [shiftFold_eq 6 (zw ++ [zero]) xp (by simp [hzw]) hxp 8 (by decide)]
  rw [show 2 ^ 6 - 8 = 32 + 24 by decide, Weigh.sum_split]
  have hzero : sumTo (fun j => CommRingOps.mul (eqTab (zw ++ [zero]) (32 + j)) (eqTab xp (32 + j + 8))) 24 = zero := by
    apply sumTo_eq_zero
    intro j hj
    have h2 := (eqTab_snoc zw zero j (by rw [hzw]; omega)).2
    rw [hzw] at h2
    rw [show 32 + j = j + 2 ^ 5 by omega, h2, mul_zero, zero_mul]
  rw [hzero, add_zero]
  refine sumTo_congr' fun b hb => ?_
  have h1 := (eqTab_snoc zw zero b (by rw [hzw]; omega)).1
  rw [h1, sub_zero, mul_one, Nat.add_comm b 8]

/-! ## Pure `eqPowVal` algebra -/

theorem eqPow_append (y : Ext) (as bs : List Ext) :
    Opening.eqPow y (as ++ bs) =
      CommRingOps.mul (Opening.eqPow y as) (Opening.eqPow (ringPow y (2 ^ as.length)) bs) := by
  induction as generalizing y with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.pow_zero, Opening.eqPow, ringPow, mul_one, one_mul]
  | cons a as ih =>
    simp only [List.cons_append, List.length_cons, Opening.eqPow]
    rw [ih (CommRingOps.mul y y), mul_assoc]
    congr 2
    have hpow : ringPow (CommRingOps.mul y y) (2 ^ as.length) = ringPow y (2 ^ (as.length + 1)) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ as.length) 2]
      clear ih
      induction (2 ^ as.length) with
      | zero => rfl
      | succ k ihk =>
        rw [Nat.mul_succ]
        show CommRingOps.mul (CommRingOps.mul y y) (ringPow (CommRingOps.mul y y) k) =
          ringPow y (2 * k + 2)
        rw [ihk]
        have hadd : ∀ m n : Nat, ringPow y (m + n) = CommRingOps.mul (ringPow y m) (ringPow y n) := by
          intro m n
          induction m with
          | zero => simp [ringPow, one_mul]
          | succ m ihm =>
            rw [Nat.succ_add]
            show CommRingOps.mul y (ringPow y (m + n)) = CommRingOps.mul (CommRingOps.mul y (ringPow y m)) (ringPow y n)
            rw [ihm, mul_assoc]
        rw [hadd (2 * k) 2]
        show CommRingOps.mul (CommRingOps.mul y y) (ringPow y (2 * k)) =
          CommRingOps.mul (ringPow y (2 * k)) (CommRingOps.mul y (CommRingOps.mul y one))
        rw [mul_one, mul_comm]
    rw [hpow]

theorem ringPow_add' (y : Ext) (m n : Nat) :
    ringPow y (m + n) = CommRingOps.mul (ringPow y m) (ringPow y n) := by
  induction m with
  | zero => simp [ringPow, one_mul]
  | succ m ih =>
    rw [Nat.succ_add]
    show CommRingOps.mul y (ringPow y (m + n)) = CommRingOps.mul (CommRingOps.mul y (ringPow y m)) (ringPow y n)
    rw [ih, mul_assoc]

theorem ringPow_mul' (y : Ext) (m n : Nat) :
    ringPow y (m * n) = ringPow (ringPow y m) n := by
  induction n with
  | zero => simp [ringPow]
  | succ n ih =>
    rw [Nat.mul_succ, ringPow_add', ih]
    show CommRingOps.mul (ringPow (ringPow y m) n) (ringPow y m) =
      CommRingOps.mul (ringPow y m) (ringPow (ringPow y m) n)
    rw [mul_comm]

private theorem eqPow_three (y x0 x1 x2 : Ext) :
    sumTo (fun m => CommRingOps.mul
      (CommRingOps.mul (CommRingOps.mul
        (if m % 2 = 1 then CommRingOps.sub x0 (CommRingOps.sub one x0) else CommRingOps.sub one x0)
        (if m / 2 % 2 = 1 then CommRingOps.sub x1 (CommRingOps.sub one x1) else CommRingOps.sub one x1))
        (if m / 4 % 2 = 1 then CommRingOps.sub x2 (CommRingOps.sub one x2) else CommRingOps.sub one x2))
      (ringPow y m)) 8 = Opening.eqPow y [x0, x1, x2] := by
  change add (add (add (add (add (add (add (add zero
    (CommRingOps.mul (CommRingOps.mul (CommRingOps.mul (CommRingOps.sub one x0) (CommRingOps.sub one x1)) (CommRingOps.sub one x2)) (ringPow y 0)))
    (CommRingOps.mul (CommRingOps.mul (CommRingOps.mul (CommRingOps.sub x0 (CommRingOps.sub one x0)) (CommRingOps.sub one x1)) (CommRingOps.sub one x2)) (ringPow y 1)))
    (CommRingOps.mul (CommRingOps.mul (CommRingOps.mul (CommRingOps.sub one x0) (CommRingOps.sub x1 (CommRingOps.sub one x1))) (CommRingOps.sub one x2)) (ringPow y 2)))
    (CommRingOps.mul (CommRingOps.mul (CommRingOps.mul (CommRingOps.sub x0 (CommRingOps.sub one x0)) (CommRingOps.sub x1 (CommRingOps.sub one x1))) (CommRingOps.sub one x2)) (ringPow y 3)))
    (CommRingOps.mul (CommRingOps.mul (CommRingOps.mul (CommRingOps.sub one x0) (CommRingOps.sub one x1)) (CommRingOps.sub x2 (CommRingOps.sub one x2))) (ringPow y 4)))
    (CommRingOps.mul (CommRingOps.mul (CommRingOps.mul (CommRingOps.sub x0 (CommRingOps.sub one x0)) (CommRingOps.sub one x1)) (CommRingOps.sub x2 (CommRingOps.sub one x2))) (ringPow y 5)))
    (CommRingOps.mul (CommRingOps.mul (CommRingOps.mul (CommRingOps.sub one x0) (CommRingOps.sub x1 (CommRingOps.sub one x1))) (CommRingOps.sub x2 (CommRingOps.sub one x2))) (ringPow y 6)))
    (CommRingOps.mul (CommRingOps.mul (CommRingOps.mul (CommRingOps.sub x0 (CommRingOps.sub one x0)) (CommRingOps.sub x1 (CommRingOps.sub one x1))) (CommRingOps.sub x2 (CommRingOps.sub one x2))) (ringPow y 7)) =
    Opening.eqPow y [x0, x1, x2]
  simp only [Opening.eqPow, ringPow]
  field_alg

set_option maxHeartbeats 800000 in
/-- `eqPowVal` over the pairs `(1 - x_i, 2 x_i - 1)` and their 3-variable cube products
computes `Opening.eqPow (natToRing y) xs`. -/
theorem eqPowVal_eq_eqPow (y : Nat) (xs : List Ext) (P Q : Nat → Ext) (C : Nat → Nat → Ext)
    (rem nb : Nat) (hlen : xs.length = rem + 3 * nb)
    (hP : ∀ i, ∀ hi : i < rem, P i = CommRingOps.sub one (xs[i]'(by omega)))
    (hQ : ∀ i, ∀ hi : i < rem, Q i = CommRingOps.sub (xs[i]'(by omega)) (CommRingOps.sub one (xs[i]'(by omega))))
    (hC : ∀ j, ∀ hj : j < nb, ∀ m, m < 8 →
      let x0 := xs[rem + 3 * j]'(by omega)
      let x1 := xs[rem + 3 * j + 1]'(by omega)
      let x2 := xs[rem + 3 * j + 2]'(by omega)
      let p0 := CommRingOps.sub one x0; let q0 := CommRingOps.sub x0 p0
      let p1 := CommRingOps.sub one x1; let q1 := CommRingOps.sub x1 p1
      let p2 := CommRingOps.sub one x2; let q2 := CommRingOps.sub x2 p2
      C j m = CommRingOps.mul (CommRingOps.mul (if m % 2 = 1 then q0 else p0) (if m / 2 % 2 = 1 then q1 else p1))
        (if m / 4 % 2 = 1 then q2 else p2)) :
    eqPowVal y P Q C rem nb = Opening.eqPow (natToRing y) xs := by
  unfold eqPowVal
  dsimp only
  -- First loop: rem coordinates
  have hfirst : ∀ k, k ≤ rem →
      (List.range k).foldl (fun acc i =>
        CommRingOps.mul acc (add (P i) (CommRingOps.mul (natToRing (y ^ 2 ^ i % prime)) (Q i)))) one =
      Opening.eqPow (natToRing y) (xs.take k) := by
    intro k hk
    induction k with
    | zero => simp [Opening.eqPow]
    | succ k ihk =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ihk (by omega)]
      have htake : xs.take (k + 1) = xs.take k ++ [xs[k]'(by omega)] := List.take_succ_eq_append_getElem (by omega)
      rw [htake, eqPow_append, List.length_take_of_le (by omega)]
      apply congrArg (CommRingOps.mul _)
      rw [hP k (by omega), hQ k (by omega), StepsShift.natToRing_mod, StepsShift.natToRing_pow]
      simp only [Opening.eqPow]
      field_alg
  rw [hfirst rem (Nat.le_refl _)]
  -- Second loop: nb blocks of 3 coordinates
  have hblocks : ∀ k, k ≤ nb →
      (List.range k).foldl (fun acc j =>
        CommRingOps.mul acc (sumTo (fun m =>
          CommRingOps.mul (C j m) (natToRing ((y ^ 2 ^ rem % prime) ^ (8 ^ j * m) % prime))) 8))
        (Opening.eqPow (natToRing y) (xs.take rem)) =
      Opening.eqPow (natToRing y) (xs.take (rem + 3 * k)) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ihk (by omega)]
      let x0 := xs[rem + 3 * k]'(by omega)
      let x1 := xs[rem + 3 * k + 1]'(by omega)
      let x2 := xs[rem + 3 * k + 2]'(by omega)
      have htake : xs.take (rem + 3 * (k + 1)) = xs.take (rem + 3 * k) ++ [x0, x1, x2] := by
        have h1 : xs.take (rem + 3 * k + 1) = xs.take (rem + 3 * k) ++ [x0] :=
          List.take_succ_eq_append_getElem (by omega)
        have h2 : xs.take (rem + 3 * k + 2) = xs.take (rem + 3 * k + 1) ++ [x1] :=
          List.take_succ_eq_append_getElem (by omega)
        have h3 : xs.take (rem + 3 * k + 3) = xs.take (rem + 3 * k + 2) ++ [x2] :=
          List.take_succ_eq_append_getElem (by omega)
        rw [show rem + 3 * (k + 1) = rem + 3 * k + 3 by omega, h3, h2, h1, List.append_assoc, List.append_assoc]
        rfl
      rw [htake, eqPow_append, List.length_take_of_le (by omega)]
      apply congrArg (CommRingOps.mul _)
      have hpow : ∀ m, (natToRing ((y ^ 2 ^ rem % prime) ^ (8 ^ k * m) % prime) : Ext) =
          ringPow (ringPow (natToRing y) (2 ^ (rem + 3 * k))) m := by
        intro m
        rw [StepsShift.natToRing_mod, StepsShift.natToRing_pow, StepsShift.natToRing_mod,
            StepsShift.natToRing_pow, ← ringPow_mul', ← ringPow_mul']
        congr 1
        have h8 : (8 : Nat) ^ k = 2 ^ (3 * k) := by
          rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_mul]
        rw [Nat.pow_add, h8, Nat.mul_assoc]
      refine (sumTo_congr 8 fun m hm => ?_).trans
        (eqPow_three (ringPow (natToRing y) (2 ^ (rem + 3 * k))) x0 x1 x2)
      have hc := hC k (by omega) m hm
      dsimp only at hc
      rw [hc, hpow m]
  rw [hblocks nb (Nat.le_refl _), ← hlen, List.take_length]

/-! ## Compositional `Gen` evaluation over `VSt` and `Weight.inputs` -/

theorem inputs_append' (E : Env) (I : Bytes) (w : Nat) (xs ys : List Step) (s : VSt) :
    inputs E I w (xs ++ ys) s = inputs E I w xs s ++ inputs E I w ys (afterSteps E I s xs) := by
  induction xs generalizing s with
  | nil => rfl
  | cons st xs ih =>
    simp only [List.cons_append, inputs, ih, afterSteps, List.foldl_cons]
    split <;> rfl

theorem afterSteps_append (E : Env) (I : Bytes) (s : VSt) (xs ys : List Step) :
    afterSteps E I s (xs ++ ys) = afterSteps E I (afterSteps E I s xs) ys :=
  List.foldl_append

theorem primitiveSteps_append (xs ys : List Step) :
    primitiveSteps (xs ++ ys) = primitiveSteps xs ++ primitiveSteps ys :=
  List.flatMap_append

theorem inputs_flat_single (E : Env) (I : Bytes) (w : Nat) (st : Step) (s : VSt)
    (h : ClosingFrame.flat 0 w st = true) :
    inputs E I w [st] s = [] := by
  simp only [inputs, ite_eq_left h]

theorem inputs_mulAdd_w (E : Env) (I : Bytes) (w a b : Nat) (s : VSt) :
    inputs E I w [.op .mulAdd w a b] s =
      [(.product, CommRingOps.mul (s.val a) (s.val b))] := by
  have neg : ClosingFrame.flat 0 w (.op .mulAdd w a b) ≠ true := by
    intro h
    simp only [ClosingFrame.flat, ClosingFrame.away, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    omega
  rw [inputs, ite_eq_right neg, read, ite_eq_left rfl]
  rfl

theorem inputs_add_w (E : Env) (I : Bytes) (w b : Nat) (s : VSt) :
    inputs E I w [.op .add w w b] s = [(.batch, s.val b)] := by
  have neg : ClosingFrame.flat 0 w (.op .add w w b) ≠ true := by
    intro h
    simp only [ClosingFrame.flat, ClosingFrame.away, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    omega
  rw [inputs, ite_eq_right neg, read, ite_eq_left ⟨rfl, rfl⟩]
  rfl

/-- `EvalG` lifts `wpG` to `VSt` execution and `Weight.inputs` accumulation. -/
def EvalG (E : Env) (I : Bytes) (w : Nat) {α : Type} (g : Gen α)
    (P : Build → VSt → Prop) (Q : α → Build → VSt → List Term → Prop) : Prop :=
  ∀ b s, P b s →
    wpG g (fun a b' =>
      ∃ tail : List Step,
        b'.steps.toList = b.steps.toList ++ tail ∧
        b'.marks = b.marks ∧
        Q a b' (afterSteps E I s (primitiveSteps tail)) (inputs E I w (primitiveSteps tail) s)) b

theorem evalG_mono {E : Env} {I : Bytes} {w : Nat} {α : Type} {g : Gen α}
    {P P' : Build → VSt → Prop} {Q Q' : α → Build → VSt → List Term → Prop}
    (hP : ∀ b s, P' b s → P b s)
    (hQ : ∀ a b' s' ts, Q a b' s' ts → Q' a b' s' ts)
    (hg : EvalG E I w g P Q) : EvalG E I w g P' Q' := by
  intro b s hp
  refine wpG_mono g (fun a b' h => ?_) b (hg b s (hP b s hp))
  obtain ⟨tail, hs, hm, hq⟩ := h
  exact ⟨tail, hs, hm, hQ a b' _ _ hq⟩

theorem evalG_pure {E : Env} {I : Bytes} {w : Nat} {α : Type} (a : α)
    (P : Build → VSt → Prop) :
    EvalG E I w (pure a) P (fun x b' s' ts => x = a ∧ P b' s' ∧ ts = []) := by
  intro b s hp
  rw [wpG_pure]
  exact ⟨[], (List.append_nil _).symm, rfl, rfl, hp, rfl⟩

theorem evalG_bind {E : Env} {I : Bytes} {w : Nat} {α β : Type} {g : Gen α} {f : α → Gen β}
    {P : Build → VSt → Prop} {M : α → Build → VSt → List Term → Prop}
    {Q : β → Build → VSt → List Term → Prop}
    (hg : EvalG E I w g P M)
    (hf : ∀ a ts₁, EvalG E I w (f a) (fun b' s' => M a b' s' ts₁)
      (fun r b'' s'' ts₂ => Q r b'' s'' (ts₁ ++ ts₂))) :
    EvalG E I w (g >>= f) P Q := by
  intro b s hp
  rw [wpG_bind]
  refine wpG_mono g (fun a b₁ h₁ => ?_) b (hg b s hp)
  obtain ⟨t₁, hs₁, hm₁, hM⟩ := h₁
  refine wpG_mono (f a) (fun r b₂ h₂ => ?_) b₁ (hf a _ b₁ _ hM)
  obtain ⟨t₂, hs₂, hm₂, hQ⟩ := h₂
  refine ⟨t₁ ++ t₂, by rw [hs₂, hs₁, List.append_assoc], hm₂.trans hm₁, ?_⟩
  rw [primitiveSteps_append, afterSteps_append, inputs_append']
  exact hQ

theorem evalG_put {E : Env} {I : Bytes} {w : Nat} (st : Step) (hpart : st.isPart = false)
    (P : Build → VSt → Prop) :
    EvalG E I w (put st) P (fun _ b' s' ts =>
      b'.next = b'.next ∧ P b' s' ∨
      ∃ b₀ s₀, P b₀ s₀ ∧ b' = { b₀ with steps := b₀.steps.push st } ∧
        s' = Step.val1 E I st s₀ ∧ ts = inputs E I w [st] s₀) := by
  intro b s hp
  rw [wpG_put]
  refine ⟨[st], Array.toList_push, rfl, .inr ⟨b, s, hp, rfl, ?_, ?_⟩⟩
  · cases st <;> simp [Step.isPart] at hpart <;> rfl
  · cases st <;> simp [Step.isPart] at hpart <;> rfl

/-- Frame-preserving step: writes only inside `[d, d + n)`, away from `w`. -/
theorem evalG_put_flat {E : Env} {I : Bytes} {w : Nat} (st : Step)
    (hpart : st.isPart = false) (hflat : ClosingFrame.flat 0 w st = true)
    (P : Build → VSt → Prop) :
    EvalG E I w (put st) P (fun _ b' s' ts =>
      ∃ b₀ s₀, P b₀ s₀ ∧ b'.next = b₀.next ∧ b'.marks = b₀.marks ∧
        s' = Step.val1 E I st s₀ ∧ ts = []) := by
  intro b s hp
  rw [wpG_put]
  have hprim : primitiveSteps [st] = [st] := by
    cases st <;> simp [Step.isPart] at hpart <;> rfl
  refine ⟨[st], Array.toList_push, rfl, b, s, hp, rfl, rfl, ?_, ?_⟩
  · rw [hprim]; rfl
  · rw [hprim]; exact inputs_flat_single E I w st s hflat

theorem evalG_room {E : Env} {I : Bytes} {w : Nat} (n : Nat) (P : Build → VSt → Prop) :
    EvalG E I w (room n) P (fun a b' s' ts =>
      ∃ b₀, P b₀ s' ∧ a = b₀.next ∧ b'.next = b₀.next + 24 * n ∧
        b'.marks = b₀.marks ∧ ts = []) := by
  intro b s hp
  rw [wpG_room]
  exact ⟨[], (List.append_nil _).symm, rfl, b, hp, rfl, rfl, rfl, rfl⟩

theorem evalG_inFunction {E : Env} {I : Bytes} {w : Nat} {α : Type} {g : Gen α}
    {P : Build → VSt → Prop} {Q : α → Build → VSt → List Term → Prop}
    (hP : ∀ b s, P b s → P { b with steps := #[] } s)
    (hQ : ∀ a (b b' : Build) s' ts, Q a b' s' ts →
      Q a { b' with steps := b.steps.push (.part (b'.partsAt + b'.parts.size) b'.steps.toList),
                    parts := b'.parts.push (.all (b'.steps.toList.map Step.code)) } s' ts)
    (hflat : ∀ b s, P b s → ((g.run { b with steps := #[] }).2.steps.toList).all (fun st => !st.isPart) = true)
    (hg : EvalG E I w g P Q) :
    EvalG E I w (inFunction g) P Q := by
  intro b s hp
  rw [wpG_inFunction]
  have hno := hflat b s hp
  have hrun := hg { b with steps := #[] } s (hP b s hp)
  unfold wpG at hrun ⊢
  obtain ⟨tail, hs, hm, hq⟩ := hrun
  have htail : (g.run { b with steps := #[] }).2.steps.toList = tail := by simpa using hs
  have hprim : primitiveSteps tail = tail := by
    rw [← htail]
    have aux : ∀ l : List Step, l.all (fun st => !st.isPart) = true → primitiveSteps l = l := by
      intro l hl
      induction l with
      | nil => rfl
      | cons st l ihl =>
        simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hl
        unfold primitiveSteps
        rw [List.flatMap_cons]
        cases st with
        | part _ _ => simp [Step.isPart] at hl
        | _ => exact congrArg (_ :: ·) (ihl hl.2)
    exact aux _ hno
  refine ⟨[.part ((g.run { b with steps := #[] }).2.partsAt + (g.run { b with steps := #[] }).2.parts.size)
            (g.run { b with steps := #[] }).2.steps.toList], Array.toList_push, hm, ?_⟩
  have hstep : primitiveSteps [.part ((g.run { b with steps := #[] }).2.partsAt + (g.run { b with steps := #[] }).2.parts.size)
            (g.run { b with steps := #[] }).2.steps.toList] = primitiveSteps tail := by
    simp only [primitiveSteps, List.flatMap_cons, List.flatMap_nil, List.append_nil, htail]
    exact hprim.symm
  rw [hstep]
  exact hQ _ b _ _ _ hq

theorem evalG_forIn_list {E : Env} {I : Bytes} {w : Nat} {β γ : Type} (l : List β) (init : γ)
    (f : β → γ → Gen (ForInStep γ)) (Inv : Nat → γ → Build → VSt → List Term → Prop)
    (step : ∀ (i : Nat) (hi : i < l.length) (r : γ) (ts : List Term),
      EvalG E I w (f l[i] r) (fun b s => Inv i r b s ts)
        (fun res b' s' ts' => match res with
          | .yield r' => Inv (i + 1) r' b' s' (ts ++ ts')
          | .done r' => Inv l.length r' b' s' (ts ++ ts'))) :
    EvalG E I w (forIn l init f) (fun b s => Inv 0 init b s []) (fun r b' s' ts => Inv l.length r b' s' ts) := by
  intro b₀ s₀ h0
  refine wpG_forIn_list l init f
    (fun i r b => ∃ tail, b.steps.toList = b₀.steps.toList ++ tail ∧ b.marks = b₀.marks ∧
      Inv i r b (afterSteps E I s₀ (primitiveSteps tail)) (inputs E I w (primitiveSteps tail) s₀))
    _ (fun i hi r b ⟨t₁, hs₁, hm₁, hinv⟩ => ?_) (fun r b h => h) b₀
    ⟨[], (List.append_nil _).symm, rfl, h0⟩
  refine wpG_mono (f l[i] r) (fun res b' ⟨t₂, hs₂, hm₂, hnext⟩ => ?_) b
    (step i hi r _ b _ hinv)
  cases res with
  | yield r' =>
    refine ⟨t₁ ++ t₂, by rw [hs₂, hs₁, List.append_assoc], hm₂.trans hm₁, ?_⟩
    rw [primitiveSteps_append, afterSteps_append, inputs_append']
    exact hnext
  | done r' =>
    refine ⟨t₁ ++ t₂, by rw [hs₂, hs₁, List.append_assoc], hm₂.trans hm₁, ?_⟩
    rw [primitiveSteps_append, afterSteps_append, inputs_append']
    exact hnext

theorem evalG_forIn_range {E : Env} {I : Bytes} {w : Nat} {γ : Type} (a c : Nat) (init : γ)
    (f : Nat → γ → Gen (ForInStep γ)) (Inv : Nat → γ → Build → VSt → List Term → Prop)
    (step : ∀ (i : Nat), i < c - a → ∀ (r : γ) (ts : List Term),
      EvalG E I w (f (a + i) r) (fun b s => Inv i r b s ts)
        (fun res b' s' ts' => match res with
          | .yield r' => Inv (i + 1) r' b' s' (ts ++ ts')
          | .done r' => Inv (c - a) r' b' s' (ts ++ ts'))) :
    EvalG E I w (forIn [a:c] init f) (fun b s => Inv 0 init b s []) (fun r b' s' ts => Inv (c - a) r b' s' ts) := by
  rw [forIn_range_eq]
  have hlen : (List.range' a (c - a)).length = c - a := List.length_range'
  refine evalG_mono (fun _ _ h => h) (fun r b' s' ts h => by rwa [hlen] at h)
    (evalG_forIn_list (List.range' a (c - a)) init f Inv fun i hi r ts => ?_)
  have hi' : i < c - a := by simpa [hlen] using hi
  have hget : (List.range' a (c - a))[i] = a + i := by simp
  rw [hget]
  exact evalG_mono (fun _ _ h => h) (fun res b' s' ts' h => by cases res <;> simpa [hlen] using h)
    (step i hi' r ts)

end SolanaLift.LastProof.OpeningRun.Weight

#assert_std_axioms SolanaLift.LastProof.OpeningRun.Weight.shiftFold_eq
  SolanaLift.LastProof.OpeningRun.Weight.shiftFold_rowsUp
  SolanaLift.LastProof.OpeningRun.Weight.shiftFold_turned
  SolanaLift.LastProof.OpeningRun.Weight.shiftFold_ends
  SolanaLift.LastProof.OpeningRun.Weight.eqPowVal_eq_eqPow
  SolanaLift.LastProof.OpeningRun.Weight.evalG_bind
  SolanaLift.LastProof.OpeningRun.Weight.evalG_inFunction
  SolanaLift.LastProof.OpeningRun.Weight.evalG_forIn_list
  SolanaLift.LastProof.OpeningRun.Weight.evalG_forIn_range
