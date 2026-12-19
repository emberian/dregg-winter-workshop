-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.TwistSharedVerifier

/-!
# `Dsig.Piop.TwistSharedTerms` — what each sum-check of `shared.rs` sums, on the committed tables

For any committed tables (one-hot or not), with `e_i(·, j)` digit `i`'s full vector at cycle `j`:

* `HB k l j`: the carry chain's `[0][0]` entry at the Boolean address `k` for word `l` of cycle
  `j` (`[k = A_j + l]` on one-hot digits); `Hx x l j` the same at the address point `x`, its
  multilinear extension (`mle_HB`); `OB`, `Ox` the overflow entry at `l = n - 1`.
* Read checking sums `readTerms`: `eq(r', j) RA(k, j) Val(k, j)` over `(k, j)`, `RA(k, j) = Σ_l
  eq(ρ, l) HB k l j`, `Val(k, j) = init k + Σ_(j' < j) Σ_l HB k l j' inc(l, j')`.
* Value evaluation sums `valueTerms`: `lt(j, r_cyc) H(l, j) inc(l, j)` over `(l, j)`,
  `H(l, j) = Hx r_addr l j`.
* The reduction sums `redTerms`: on each cycle, `reduction_summand` of the factors read off that
  cycle's row (`evalWith_redTerms`), so the verifier's last check, computed from the row at
  `r_6`, is the terms' value on the extensions when the row is the true one (`fin3_true`).
-/

namespace Dsig.Piop.Twist

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CommRingOps LawfulCommRing
open Dsig.Piop.TwistPorts (Digit chainEntry)

namespace Shared

/-! ## 1. Sums over pairs -/

section Pairs

variable {R : Type} [LawfulCommRing R]

theorem sumTo_pair (f : Nat → Nat → R) (a : Nat) (ha : 0 < a) : ∀ b,
    sumTo (fun e => f (e % a) (e / a)) (a * b) = sumTo (fun j => sumTo (fun i => f i j) a) b
  | 0 => rfl
  | b + 1 => by
    rw [Nat.mul_succ, sumTo_split, sumTo_pair f a ha b]
    show _ = add _ _
    congr 1
    apply sumTo_congr
    intro i hi
    rw [Nat.add_comm (a * b) i, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi, Nat.add_mul_div_left _ _ ha,
      Nat.div_eq_of_lt hi, Nat.zero_add]

/-- The extension of a table on pairs `(i, j)`, `i` the low part. -/
theorem mle_pair (f : Nat → Nat → R) (xs ys : List R) :
    mle (fun e => f (e % 2 ^ xs.length) (e / 2 ^ xs.length)) (xs ++ ys)
      = mle (fun j => mle (fun i => f i j) xs) ys := by
  rw [mle_append]
  congr 1
  funext hi
  apply mle_congr
  intro lo hlo
  have hpos : 0 < 2 ^ xs.length := Nat.two_pow_pos _
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlo,
    Nat.zero_add]

theorem sum_eqTab_one (ys : List R) : sumTo (eqTab ys) (2 ^ ys.length) = one := by
  have h := sum_eq_mul_eq_mle ys (fun _ => one)
  rw [mle_const] at h
  rw [← h]
  exact sumTo_congr _ (fun x _ => (mul_one _).symm)

theorem mle_eq_sum (v : Nat → R) (ys : List R) : mle v ys = sumTo (fun j => mul (eqTab ys j) (v j)) (2 ^ ys.length) :=
  (sum_eq_mul_eq_mle ys v).symm

end Pairs

/-! ## 2. The tables -/

namespace SInst

variable {R : Type} [LawfulCommRing R] (I : SInst R)

/-- Digit `i`'s full vector at cycle `j`. -/
def fullV (i v j : Nat) : R := I.fullOf (fun e => I.row e j) i v

/-- The offsets of word `l`: `l` at digit 0, none above. -/
def offs (l : Nat) : Nat → Nat := fun i => if i = 0 then l else 0

/-- The digits of word `l` of cycle `j` at the address point `x`. -/
def digAt (x : List R) (l j i : Nat) : Digit R := ⟨I.wd i, offs l i, fun v => I.fullV i v j, eqTab (I.xi x i)⟩

/-- The word indicator at a Boolean address. -/
def HB (k l j : Nat) : R := chainEntry (digsB I.cs (offs l) (fun i v => I.fullV i v j) k) 0 0
/-- The word indicator at an address point. -/
def Hx (x : List R) (l j : Nat) : R := chainEntry (digsX I.cs (offs l) (fun i v => I.fullV i v j) x) 0 0
/-- The overflow entry at a Boolean address. -/
def OB (k j : Nat) : R := chainEntry (digsB I.cs (offs (I.n - 1)) (fun i v => I.fullV i v j) k) 0 1
/-- The overflow entry at an address point. -/
def Ox (x : List R) (j : Nat) : R := chainEntry (digsX I.cs (offs (I.n - 1)) (fun i v => I.fullV i v j) x) 0 1

/-- The increment of word `l` of cycle `j`. -/
def incW (l j : Nat) : R := I.incOf (fun e => I.row e j) l
/-- The consumer's read word `e = l + n j`. -/
def rvW (e : Nat) : R := wordOf I.lw I.Rv e

/-- `RA(k, j) = Σ_l eq(ρ, l) [A_j + l = k]`. -/
def RAs (rho : List R) (k j : Nat) : R := sumTo (fun l => mul (eqTab rho l) (I.HB k l j)) I.n
/-- `Val(k, j)`: the initial word plus the earlier cycles' increments at `k`. -/
def Vals (k j : Nat) : R :=
  add (I.init k) (sumTo (fun j' => mul (bitVal (decide (j' < j))) (sumTo (fun l => mul (I.HB k l j') (I.incW l j')) I.n))
    (2 ^ I.τ))
/-- The read value the tables give access `(l, j)`: `Σ_k [A_j + l = k] Val(k, j)`. -/
def Vread (l j : Nat) : R := sumTo (fun k => mul (I.HB k l j) (I.Vals k j)) (2 ^ I.κ)

/-- `Σ_l eq(ρ, l) H(x, l, j)`. -/
def RAx (x rho : List R) (j : Nat) : R := sumTo (fun l => mul (eqTab rho l) (I.Hx x l j)) I.n
/-- `Val~(x, j)`. -/
def Valx (x : List R) (j : Nat) : R :=
  add (mle I.init x) (sumTo (fun j' => mul (bitVal (decide (j' < j))) (sumTo (fun l => mul (I.Hx x l j') (I.incW l j')) I.n))
    (2 ^ I.τ))

/-- Bit `q`'s value from cycle `j`'s digits. -/
def bitT (q j : Nat) : R := I.bitOfRow (fun e => I.row e j) q

end SInst

/-! ## 3. Digits at a point -/

section Digits

variable {R : Type} [LawfulCommRing R]

theorem digsX_eq_map : ∀ (ws : List Nat) (ls : Nat → Nat) (es : Nat → Nat → R) (x : List R),
    digsX ws ls es x = (List.range ws.length).map
      (fun i => (⟨ws.getD i 0, ls i, es i, eqTab (seg x (ws.take i).sum (ws.getD i 0))⟩ : Digit R))
  | [], _, _, _ => rfl
  | w :: ws, ls, es, x => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    show _ :: digsX ws _ _ (x.drop w) = _
    rw [digsX_eq_map ws _ _ (x.drop w)]
    congr 1
    all_goals first
      | simp [seg]
      | (apply List.map_congr_left
         intro i _
         simp only [Function.comp, List.getD_cons_succ, List.take_succ_cons, List.sum_cons, seg, List.drop_drop]
         rw [Nat.add_comm w])

variable (I : SInst R)

theorem digsX_digAt (x : List R) (l j : Nat) :
    digsX I.cs (SInst.offs l) (fun i v => I.fullV i v j) x = (List.range I.d).map (I.digAt x l j) := by
  rw [digsX_eq_map]
  rfl

theorem Hx_eq (x : List R) (l j : Nat) : I.Hx x l j = chainEntry ((List.range I.d).map (I.digAt x l j)) 0 0 := by
  unfold SInst.Hx; rw [digsX_digAt]

theorem Ox_eq (x : List R) (j : Nat) : I.Ox x j = chainEntry ((List.range I.d).map (I.digAt x (I.n - 1) j)) 0 1 := by
  unfold SInst.Ox; rw [digsX_digAt]

/-- **The word indicator at a point extends the Boolean one.** -/
theorem mle_HB (x : List R) (hx : x.length = I.κ) (l j : Nat) : mle (fun k => I.HB k l j) x = I.Hx x l j :=
  mle_chainEntry I.cs _ _ x hx 0 0

theorem mle_OB (x : List R) (hx : x.length = I.κ) (j : Nat) : mle (fun k => I.OB k j) x = I.Ox x j :=
  mle_chainEntry I.cs _ _ x hx 0 1

/-! ### Carry matrix entries are the factors `Factors::new` weighs -/

theorem xi_length (x : List R) (hx : x.length = I.κ) (i : Nat) (hi : i < I.d) : (I.xi x i).length = I.wd i := by
  unfold SInst.xi seg SInst.off SInst.wd SInst.κ at *
  rw [List.length_take, List.length_drop, hx]
  have : (I.cs.take i).sum + I.cs.getD i 0 ≤ I.cs.sum := by
    have h : (I.cs.take i).sum + (I.cs.drop i).sum = I.cs.sum := by
      rw [← List.sum_append, List.take_append_drop]
    have hd : I.cs.drop i = I.cs.getD i 0 :: I.cs.drop (i + 1) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by unfold SInst.d at hi; exact hi)]
      exact List.drop_eq_getElem_cons _
    rw [hd, List.sum_cons] at h
    omega
  omega

/-- A digit of offset zero: `[0][0] = A`, `[0][1] = 0`, `[1][0] = P`, `[1][1] = Q`. -/
theorem entry00_zero (D : Digit R) (h : D.l = 0) :
    D.entry 0 0 = sumTo (fun v => mul (D.f v) (D.e v)) (2 ^ D.w) := by
  unfold Digit.entry
  rw [vsum_eq_sumTo]
  apply sumTo_congr
  intro v hv
  simp only [h, Nat.add_zero]
  rw [Nat.div_eq_of_lt hv, Nat.mod_eq_of_lt hv, if_pos rfl, mul_comm]

theorem entry01_zero (D : Digit R) (h : D.l = 0) : D.entry 0 1 = zero := by
  unfold Digit.entry
  rw [vsum_eq_sumTo]
  apply sumTo_eq_zero
  intro v hv
  simp only [h, Nat.add_zero]
  rw [Nat.div_eq_of_lt hv, if_neg Nat.zero_ne_one]

theorem entry10_zero (D : Digit R) (h : D.l = 0) :
    D.entry 1 0 = sumTo (fun v => mul (if v + 1 < 2 ^ D.w then D.f (v + 1) else zero) (D.e v)) (2 ^ D.w) := by
  unfold Digit.entry
  rw [vsum_eq_sumTo]
  apply sumTo_congr
  intro v hv
  rw [h, Nat.add_zero]
  by_cases hlt : v + 1 < 2 ^ D.w
  · rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, if_pos rfl, if_pos hlt, mul_comm]
  · have he : v + 1 = 2 ^ D.w := by omega
    rw [if_neg hlt, LawfulCommRing.zero_mul, he, Nat.div_self (Nat.two_pow_pos _), if_neg Nat.one_ne_zero]

theorem entry11_zero (D : Digit R) (h : D.l = 0) :
    D.entry 1 1 = sumTo (fun v => mul (if v + 1 = 2 ^ D.w then D.f 0 else zero) (D.e v)) (2 ^ D.w) := by
  unfold Digit.entry
  rw [vsum_eq_sumTo]
  apply sumTo_congr
  intro v hv
  rw [h, Nat.add_zero]
  by_cases he : v + 1 = 2 ^ D.w
  · rw [if_pos he, he, Nat.div_self (Nat.two_pow_pos _), Nat.mod_self, if_pos rfl, mul_comm]
  · have hlt : v + 1 < 2 ^ D.w := by omega
    rw [if_neg he, LawfulCommRing.zero_mul, Nat.div_eq_of_lt hlt, if_neg Nat.zero_ne_one]

/-- Digit 0 at offset `l < 2^w`: `[0][0] = Σ_v [v + l < B] e(v) f(v + l)`, `[0][1]` the carry. -/
theorem entry00_off (D : Digit R) (hl : D.l < 2 ^ D.w) :
    D.entry 0 0 = sumTo (fun v => if v + D.l < 2 ^ D.w then mul (D.f (v + D.l)) (D.e v) else zero) (2 ^ D.w) := by
  unfold Digit.entry
  rw [vsum_eq_sumTo]
  apply sumTo_congr
  intro v hv
  rw [Nat.add_zero]
  by_cases hlt : v + D.l < 2 ^ D.w
  · rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, if_pos rfl, if_pos hlt, mul_comm]
  · have hq : (v + D.l) / 2 ^ D.w = 1 := by
      have hpos := Nat.two_pow_pos D.w
      have h2 : v + D.l < 2 * 2 ^ D.w := by omega
      have : (v + D.l) / 2 ^ D.w < 2 := (Nat.div_lt_iff_lt_mul hpos).2 (by omega)
      have : 1 ≤ (v + D.l) / 2 ^ D.w := (Nat.le_div_iff_mul_le hpos).2 (by omega)
      omega
    rw [hq, if_neg Nat.one_ne_zero, if_neg hlt]

theorem entry01_off (D : Digit R) (hl : D.l < 2 ^ D.w) :
    D.entry 0 1 = sumTo (fun v => if v + D.l < 2 ^ D.w then zero else mul (D.f (v + D.l - 2 ^ D.w)) (D.e v)) (2 ^ D.w) := by
  unfold Digit.entry
  rw [vsum_eq_sumTo]
  apply sumTo_congr
  intro v hv
  rw [Nat.add_zero]
  by_cases hlt : v + D.l < 2 ^ D.w
  · rw [Nat.div_eq_of_lt hlt, if_neg Nat.zero_ne_one, if_pos hlt]
  · have hpos := Nat.two_pow_pos D.w
    have hq : (v + D.l) / 2 ^ D.w = 1 := by
      have : (v + D.l) / 2 ^ D.w < 2 := (Nat.div_lt_iff_lt_mul hpos).2 (by omega)
      have : 1 ≤ (v + D.l) / 2 ^ D.w := (Nat.le_div_iff_mul_le hpos).2 (by omega)
      omega
    have hm : (v + D.l) % 2 ^ D.w = v + D.l - 2 ^ D.w := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hq, if_pos rfl, if_neg hlt, hm, mul_comm]

end Digits

/-! ## 4. The Rust's factors are carry matrix entries; the chain on one cycle -/

section Chain

variable {R : Type} [LawfulCommRing R] (I : SInst R)

theorem digAt_w (x : List R) (l j i : Nat) : (I.digAt x l j i).w = I.wd i := rfl
theorem digAt_l (x : List R) (l j i : Nat) : (I.digAt x l j i).l = SInst.offs l i := rfl

theorem fac0_eq (x rho rho5 : List R) (l j i : Nat) (hi : SInst.offs l i = 0) :
    I.facOf (fun e => I.row e j) i (I.wt x rho rho5 i 0) = (I.digAt x l j i).entry 0 0 := by
  rw [entry00_zero _ hi]; rfl

theorem fac1_eq (x rho rho5 : List R) (l j i : Nat) (hi : SInst.offs l i = 0) :
    I.facOf (fun e => I.row e j) i (I.wt x rho rho5 i 1) = (I.digAt x l j i).entry 1 0 := by
  rw [entry10_zero _ hi]; rfl

theorem fac2_eq (x rho rho5 : List R) (l j i : Nat) (hi : SInst.offs l i = 0) :
    I.facOf (fun e => I.row e j) i (I.wt x rho rho5 i 2) = (I.digAt x l j i).entry 1 1 := by
  rw [entry11_zero _ hi]; rfl

/-- `T` at a point `pt` over the offsets: `Σ_l eq(pt, l) [0][0]` of digit 0 at offset `l`. -/
theorem facT_eq (x rho rho5 pt : List R) (j : Nat) (hn : I.n ≤ 2 ^ I.wd 0) (k : Nat)
    (hk : (k = 3 ∧ pt = rho) ∨ (k = 5 ∧ pt = rho5)) :
    I.facOf (fun e => I.row e j) 0 (I.wt x rho rho5 0 k)
      = sumTo (fun l => mul (eqTab pt l) ((I.digAt x l j 0).entry 0 0)) I.n := by
  have hw : I.wt x rho rho5 0 k = fun v => sumTo (fun l => if v + l < 2 ^ I.wd 0 then mul (eqTab pt l) (eqTab (I.xi x 0) (v + l)) else zero) I.n := by
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · funext v; unfold SInst.wt; apply sumTo_congr; intro l _; split <;> rfl
  unfold SInst.facOf
  rw [hw]
  simp only [← sumTo_scale_right]
  rw [sumTo_swap]
  apply sumTo_congr
  intro l hl
  rw [entry00_off _ (by show SInst.offs l 0 < 2 ^ I.wd 0; unfold SInst.offs; simp; omega), ← sumTo_scale]
  apply sumTo_congr
  intro v _
  show _ = mul (eqTab pt l) (if v + SInst.offs l 0 < 2 ^ I.wd 0 then mul (eqTab (I.xi x 0) (v + SInst.offs l 0)) (I.fullV 0 v j) else zero)
  simp only [SInst.offs, ↓reduceIte]
  split
  · show mul (mul _ _) (I.fullOf _ 0 v) = mul _ (mul _ (I.fullOf _ 0 v)); rw [mul_assoc]
  · rw [LawfulCommRing.zero_mul, LawfulCommRing.mul_zero]

/-- `C` at a point over the offsets: the carries. -/
theorem facC_eq (x rho rho5 pt : List R) (j : Nat) (hn : I.n ≤ 2 ^ I.wd 0) (k : Nat)
    (hk : (k = 4 ∧ pt = rho) ∨ (k = 6 ∧ pt = rho5)) :
    I.facOf (fun e => I.row e j) 0 (I.wt x rho rho5 0 k)
      = sumTo (fun l => mul (eqTab pt l) ((I.digAt x l j 0).entry 0 1)) I.n := by
  have hw : I.wt x rho rho5 0 k = fun v => sumTo (fun l => if v + l < 2 ^ I.wd 0 then zero else mul (eqTab pt l) (eqTab (I.xi x 0) (v + l - 2 ^ I.wd 0))) I.n := by
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · funext v; unfold SInst.wt; apply sumTo_congr; intro l _; split <;> rfl
  unfold SInst.facOf
  rw [hw]
  simp only [← sumTo_scale_right]
  rw [sumTo_swap]
  apply sumTo_congr
  intro l hl
  rw [entry01_off _ (by show SInst.offs l 0 < 2 ^ I.wd 0; unfold SInst.offs; simp; omega), ← sumTo_scale]
  apply sumTo_congr
  intro v _
  show _ = mul (eqTab pt l) (if v + SInst.offs l 0 < 2 ^ I.wd 0 then zero else mul (eqTab (I.xi x 0) (v + SInst.offs l 0 - 2 ^ I.wd 0)) (I.fullV 0 v j))
  simp only [SInst.offs, ↓reduceIte]
  split
  · rw [LawfulCommRing.zero_mul, LawfulCommRing.mul_zero]
  · show mul (mul _ _) (I.fullOf _ 0 v) = mul _ (mul _ (I.fullOf _ 0 v)); rw [mul_assoc]

/-- The overflow factor is the carry entry of digit 0 at offset `n - 1`. -/
theorem facO_eq (x rho rho5 : List R) (j : Nat) (hn : I.n ≤ 2 ^ I.wd 0) (hn1 : 1 ≤ I.n) :
    I.facOf (fun e => I.row e j) 0 (I.wt x rho rho5 0 7) = (I.digAt x (I.n - 1) j 0).entry 0 1 := by
  rw [entry01_off _ (by show SInst.offs (I.n - 1) 0 < 2 ^ I.wd 0; unfold SInst.offs; simp; omega)]
  unfold SInst.facOf
  apply sumTo_congr
  intro v _
  show mul (if v + I.n - 1 < 2 ^ I.wd 0 then zero else eqTab (I.xi x 0) (v + I.n - 1 - 2 ^ I.wd 0)) (I.fullV 0 v j)
    = if v + SInst.offs (I.n - 1) 0 < 2 ^ I.wd 0 then zero
      else mul (eqTab (I.xi x 0) (v + SInst.offs (I.n - 1) 0 - 2 ^ I.wd 0)) (I.fullV 0 v j)
  simp only [SInst.offs, ↓reduceIte, show v + I.n - 1 = v + (I.n - 1) by omega]
  split
  · rw [LawfulCommRing.zero_mul]
  · rfl

theorem rustFold_snd : ∀ (ms : List (R × R × R)) (s0 s1 : R),
    (rustFold (s0, s1) ms).2 = ms.foldl (fun o m => mul o m.2.2) s1
  | [], _, _ => rfl
  | (A, P, Q) :: ms, s0, s1 => rustFold_snd ms _ _

theorem rustFold_fst_zero : ∀ (ms : List (R × R × R)) (s0 : R),
    (rustFold (s0, zero) ms).1 = ms.foldl (fun o m => mul o m.1) s0
  | [], _ => rfl
  | (A, P, Q) :: ms, s0 => by
    show (rustFold (add (mul s0 A) (mul zero P), mul zero Q) ms).1 = _
    rw [LawfulCommRing.zero_mul, LawfulCommRing.zero_mul, add_zero]
    exact rustFold_fst_zero ms _

theorem foldl_mul_scale {α : Type} (g : α → R) : ∀ (l : List α) (c a : R),
    l.foldl (fun o m => mul o (g m)) (mul c a) = mul c (l.foldl (fun o m => mul o (g m)) a)
  | [], _, _ => rfl
  | m :: l, c, a => by
    show l.foldl _ (mul (mul c a) (g m)) = mul c (l.foldl _ (mul a (g m)))
    rw [mul_assoc, foldl_mul_scale g l c]

/-- The upper digits' matrices as the Rust lists them. -/
def SInst.msAt (x rho rho5 : List R) (j : Nat) : List (R × R × R) :=
  (List.range (I.d - 1)).map (fun i => (I.facOf (fun e => I.row e j) (i + 1) (I.wt x rho rho5 (i + 1) 0),
    I.facOf (fun e => I.row e j) (i + 1) (I.wt x rho rho5 (i + 1) 1),
    I.facOf (fun e => I.row e j) (i + 1) (I.wt x rho rho5 (i + 1) 2)))

/-- The digits above 0, independent of the offset. -/
def SInst.upper (x : List R) (j : Nat) : List (Digit R) := (List.range (I.d - 1)).map (fun i => I.digAt x 0 j (i + 1))

theorem digits_split (x : List R) (l j : Nat) (hd : 0 < I.d) :
    (List.range I.d).map (I.digAt x l j) = I.digAt x l j 0 :: I.upper x j := by
  obtain ⟨d', hd'⟩ : ∃ d', I.d = d' + 1 := ⟨I.d - 1, by omega⟩
  unfold SInst.upper
  rw [hd', List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_sub_cancel]
  congr 1

theorem upper_entry01 (x : List R) (j : Nat) : ∀ D, D ∈ I.upper x j → D.entry 0 1 = zero := by
  intro D hD
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hD
  exact entry01_zero _ rfl

theorem mats_upper (x rho rho5 : List R) (j : Nat) : mats (I.upper x j) = I.msAt x rho rho5 j := by
  unfold mats SInst.upper SInst.msAt
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp]
  rw [fac0_eq I x rho rho5 0 j (i + 1) rfl, fac1_eq I x rho rho5 0 j (i + 1) rfl, fac2_eq I x rho rho5 0 j (i + 1) rfl]

/-- **The chain on one cycle.** With ports, the Rust fold of the weighted starting row through the
upper digits is `eqc · Σ_l eq(ρ, l) H(x, l, j) + h5 eq5 · Σ_l eq(ρ_5, l) H(x, l, j)`. -/
theorem chain_cycle (x rho rho5 : List R) (j : Nat) (hd : 0 < I.d) (hn : I.n ≤ 2 ^ I.wd 0) (eqc eq5 h5 : R) :
    (rustFold (add (mul eqc (I.facOf (fun e => I.row e j) 0 (I.wt x rho rho5 0 3)))
        (mul (mul h5 eq5) (I.facOf (fun e => I.row e j) 0 (I.wt x rho rho5 0 5))),
      add (mul eqc (I.facOf (fun e => I.row e j) 0 (I.wt x rho rho5 0 4)))
        (mul (mul h5 eq5) (I.facOf (fun e => I.row e j) 0 (I.wt x rho rho5 0 6))))
      (I.msAt x rho rho5 j)).1
      = add (mul eqc (I.RAx x rho j)) (mul (mul h5 eq5) (I.RAx x rho5 j)) := by
  rw [← mats_upper I x rho rho5 j, rustFold_eq _ (upper_entry01 I x j)]
  rw [facT_eq I x rho rho5 rho j hn 3 (Or.inl ⟨rfl, rfl⟩), facT_eq I x rho rho5 rho5 j hn 5 (Or.inr ⟨rfl, rfl⟩),
    facC_eq I x rho rho5 rho j hn 4 (Or.inl ⟨rfl, rfl⟩), facC_eq I x rho rho5 rho5 j hn 6 (Or.inr ⟨rfl, rfl⟩)]
  have hH : ∀ pt : List R, add (mul (sumTo (fun l => mul (eqTab pt l) ((I.digAt x l j 0).entry 0 0)) I.n)
        (chainEntry (I.upper x j) 0 0))
      (mul (sumTo (fun l => mul (eqTab pt l) ((I.digAt x l j 0).entry 0 1)) I.n) (chainEntry (I.upper x j) 1 0))
      = I.RAx x pt j := by
    intro pt
    unfold SInst.RAx
    rw [← sumTo_scale_right, ← sumTo_scale_right, ← sumTo_add]
    apply sumTo_congr
    intro l _
    rw [Hx_eq, digits_split I x l j hd]
    show _ = mul (eqTab pt l) (add (mul _ _) (mul _ _))
    simp only [left_distrib, mul_assoc]
  rw [← hH rho, ← hH rho5]
  simp only [left_distrib, right_distrib, mul_assoc]
  ac_rfl

/-- **The overflow on one cycle** is the carry entry of word `n - 1`. -/
theorem ovf_cycle (x rho rho5 : List R) (j : Nat) (hd : 0 < I.d) (hn : I.n ≤ 2 ^ I.wd 0) (hn1 : 1 ≤ I.n) :
    (List.range (I.d - 1)).foldl (fun o i => mul o (I.facOf (fun e => I.row e j) (i + 1) (I.wt x rho rho5 (i + 1) 2)))
      (I.facOf (fun e => I.row e j) 0 (I.wt x rho rho5 0 7)) = I.Ox x j := by
  rw [Ox_eq, digits_split I x (I.n - 1) j hd]
  show _ = add (mul _ (chainEntry (I.upper x j) 0 1)) (mul _ (chainEntry (I.upper x j) 1 1))
  have h10 := rustFold_eq _ (upper_entry01 I x j) one zero
  have h01 := rustFold_eq _ (upper_entry01 I x j) zero one
  rw [mats_upper I x rho rho5 j] at h10 h01
  have hc01 : chainEntry (I.upper x j) 0 1 = zero := by
    have := congrArg Prod.snd h10
    rw [rustFold_snd] at this
    simp only [one_mul, LawfulCommRing.zero_mul, add_zero] at this
    rw [← this]
    clear this h10 h01
    induction I.msAt x rho rho5 j with
    | nil => rfl
    | cons m ms ih => show ms.foldl _ (mul zero m.2.2) = zero; rw [LawfulCommRing.zero_mul]; exact ih
  have hc11 : chainEntry (I.upper x j) 1 1 = (I.msAt x rho rho5 j).foldl (fun o m => mul o m.2.2) one := by
    have := congrArg Prod.snd h01
    rw [rustFold_snd] at this
    simp only [one_mul, LawfulCommRing.zero_mul, zero_add] at this
    exact this.symm
  rw [hc01, hc11, LawfulCommRing.mul_zero, zero_add, ← facO_eq I x rho rho5 j hn hn1, ← foldl_mul_scale, mul_one]
  unfold SInst.msAt
  rw [List.foldl_map]

/-- **The chain without ports** (`ν = 0`): `(eqc + h5 eq5) Π_i A_i` is
`eqc H(x, 0, j) + h5 eq5 H(x, 0, j)`. -/
theorem chain_cycle0 (x rho rho5 : List R) (j : Nat) (hν : I.ν = 0) (hrho : rho = []) (hrho5 : rho5 = []) (eqc eq5 h5 : R) :
    (List.range I.d).foldl (fun acc i => mul acc (I.facOf (fun e => I.row e j) i (I.wt x rho rho5 i 0))) (add eqc (mul h5 eq5))
      = add (mul eqc (I.RAx x rho j)) (mul (mul h5 eq5) (I.RAx x rho5 j)) := by
  have hn : I.n = 1 := by unfold SInst.n; rw [hν]
  have hR : ∀ pt : List R, pt = [] → I.RAx x pt j = I.Hx x 0 j := by
    intro pt hpt; subst hpt
    unfold SInst.RAx; rw [hn]
    show add zero (mul one _) = _
    rw [zero_add, one_mul]
  rw [hR rho hrho, hR rho5 hrho5, ← right_distrib, Hx_eq]
  have hall : ∀ D, D ∈ (List.range I.d).map (I.digAt x 0 j) → D.entry 0 1 = zero := by
    intro D hD
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hD
    exact entry01_zero _ (by unfold SInst.digAt SInst.offs; simp)
  have h := rustFold_eq _ hall one zero
  have hc : chainEntry ((List.range I.d).map (I.digAt x 0 j)) 0 0
      = (List.range I.d).foldl (fun acc i => mul acc (I.facOf (fun e => I.row e j) i (I.wt x rho rho5 i 0))) one := by
    have := congrArg Prod.fst h
    rw [rustFold_fst_zero] at this
    simp only [one_mul, LawfulCommRing.zero_mul, add_zero] at this
    rw [← this]
    unfold mats
    rw [List.foldl_map, List.foldl_map]
    congr 1
    funext acc i
    rw [fac0_eq I x rho rho5 0 j i (by unfold SInst.offs; simp)]
  rw [hc, ← foldl_mul_scale, mul_one]

end Chain

end Shared

end Dsig.Piop.Twist
