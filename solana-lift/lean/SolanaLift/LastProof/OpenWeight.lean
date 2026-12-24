-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.LastProof.Opens
import Dsig.Tactics.FieldAlg
import Dsig.Tactics.StdAxioms

/-!
# `SolanaLift.LastProof.OpenWeight` — the weight of the opened claim at the last point, in closed form

`Dsig.LastProof.opened_iff` says the opening proves `Σ_y weightH y · T y` for the weight table `weightH`; the opening's last
step needs that table's extension at its last point `x`. This file computes it.

* `mle_weightH`: the extension of `weightH` at `x` is the combination by powers of `γ` of `truthsH` on the table `eq(x, ·)`, every
  linear function of the table read at that one table.
* The table `eq(x, ·)` at a cell is a product of three (`eqTab_cellAt`): `x = xw ++ xp ++ xr`, the word's five coordinates, the
  place's six, the row's `k`. So a block read at `β` is `eq(xw, b) · along · eq(xr, r)` with `along = Σ_u β^u eq(xp, u)`, and every
  function of `truthsH` but the hashing's reads is such a product: `valE_eqTab`, `memAt_mle`, `eC_mle`, `pubRows_eqTab`, ...
* A read of the hashing's check (`hashRead_mle`) is the product of the row's part, `Σ_r eq(c, r) eq(xr, r - up)` with `c` the rows'
  coordinates of `zh` reversed, and the word's and place's part `Σ_{b, u} eq(zw, b) eq(zp, u) eq(xw, word b) eq(xp, place b u)`.
-/

namespace SolanaLift.LastProof.Weigh

open Dsig.LastProof Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing

set_option autoImplicit false
set_option linter.unusedSectionVars false

section Weigh

variable {E : Type} [LawfulIntegralDomain E] [DecidableEq E]

/-! ## The weight is the combination at one table -/

/-- **The extension of the weight table at a point of the table's length** is the combination of `truthsH` on the table
`eq(x, ·)`. -/
theorem mle_weightH {k nch : Nat} {cols : Option (Nat × Nat)} {c : CoinsH E} (hf : Fits k nch cols c) (x : List E)
    (hx : x.length = 11 + k) :
    mle (weightH k nch cols c) x = combine c.gamma (truthsH k nch (eqTab x) cols c) := by
  have hL := truthsH_lin hf
  calc mle (weightH k nch cols c) x
      = sumTo (fun y => mul (eqTab x y) (weightH k nch cols c y)) (2 ^ x.length) := (sum_eq_mul_eq_mle x _).symm
    _ = wsum (fun y => combine c.gamma (truthsH k nch (dlt y) cols c)) (eqTab x) (2 ^ (11 + k)) := by
        rw [hx]; exact sumTo_congr _ fun y _ => mul_comm _ _
    _ = combine c.gamma (truthsH k nch (eqTab x) cols c) := (hL.expand (eqTab x)).symm

/-! ## Sums -/

theorem sum_cmul (c : E) (f : Nat → E) : ∀ n, sumTo (fun i => mul c (f i)) n = mul c (sumTo f n)
  | 0 => (mul_zero c).symm
  | n + 1 => by
    show add (sumTo _ n) (mul c (f n)) = mul c (add (sumTo f n) (f n))
    rw [sum_cmul c f n, left_distrib]

theorem sum_mulc (c : E) (f : Nat → E) (n : Nat) : sumTo (fun i => mul (f i) c) n = mul (sumTo f n) c := by
  rw [mul_comm, ← sum_cmul]
  exact sumTo_congr n fun i _ => mul_comm _ _

theorem sum_add (f g : Nat → E) : ∀ n, sumTo (fun i => add (f i) (g i)) n = add (sumTo f n) (sumTo g n)
  | 0 => (add_zero _).symm
  | n + 1 => by
    show add (sumTo _ n) (add (f n) (g n)) = add (add (sumTo f n) (f n)) (add (sumTo g n) (g n))
    rw [sum_add f g n, add_add_add_comm]

theorem sum_split (f : Nat → E) (a : Nat) : ∀ b, sumTo f (a + b) = add (sumTo f a) (sumTo (fun i => f (a + i)) b)
  | 0 => (add_zero _).symm
  | b + 1 => by
    show add (sumTo f (a + b)) (f (a + b)) = add (sumTo f a) (add (sumTo (fun i => f (a + i)) b) (f (a + b)))
    rw [sum_split f a b, add_assoc]

theorem sum_zero (n : Nat) : sumTo (fun _ => (zero : E)) n = zero := sumTo_eq_zero n fun _ _ => rfl

/-- A sum whose terms from `m` on are zero. -/
theorem sum_stop (f : Nat → E) (m n : Nat) (hm : m ≤ n) (h : ∀ i, m ≤ i → i < n → f i = zero) : sumTo f n = sumTo f m := by
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d := ⟨n - m, by omega⟩
  rw [sum_split, sumTo_eq_zero d fun i hi => h _ (by omega) (by omega), add_zero]

theorem sum_eqTab (l : List E) : sumTo (eqTab l) (2 ^ l.length) = one := by
  have := sum_eq_mul_eq_mle l (fun _ => one)
  rw [mle_const] at this
  rw [← this]
  exact sumTo_congr _ fun i _ => (mul_one _).symm

/-- `eq` is symmetric. -/
theorem mle_eqTab_comm (a b : List E) (h : a.length = b.length) : mle (eqTab a) b = mle (eqTab b) a := by
  rw [← sum_eq_mul_eq_mle, ← sum_eq_mul_eq_mle, h]
  exact sumTo_congr _ fun i _ => mul_comm _ _

/-- A sum over `2^(a + b)` indices as one over the low `a` bits inside one over the high `b`. -/
theorem sum_pow_split (f : Nat → E) (a : Nat) : ∀ b,
    sumTo f (2 ^ a * 2 ^ b) = sumTo (fun hi => sumTo (fun lo => f (lo + 2 ^ a * hi)) (2 ^ a)) (2 ^ b)
  | b => by
    generalize 2 ^ b = B
    induction B with
    | zero => rfl
    | succ B ih =>
      rw [Nat.mul_succ, sum_split, ih]
      show _ = add _ (sumTo (fun lo => f (lo + 2 ^ a * B)) (2 ^ a))
      exact congrArg _ (sumTo_congr _ fun i _ => by rw [Nat.add_comm])

/-! ## The table `eq(x, ·)` at a cell -/

theorem eqTab_cat : ∀ (a b : List E) (i j : Nat), i < 2 ^ a.length →
    eqTab (a ++ b) (i + 2 ^ a.length * j) = mul (eqTab a i) (eqTab b j)
  | [], b, i, j, h => by
    have h0 : i = 0 := by simp at h; omega
    subst h0
    show eqTab b (0 + 2 ^ 0 * j) = mul one (eqTab b j)
    rw [Nat.pow_zero, Nat.one_mul, Nat.zero_add, one_mul]
  | r :: a, b, i, j, h => by
    have e2 : 2 ^ (r :: a).length * j = 2 * (2 ^ a.length * j) := by
      rw [List.length_cons, Nat.pow_succ, Nat.mul_comm (2 ^ a.length) 2, Nat.mul_assoc]
    have hi : i / 2 < 2 ^ a.length := by
      rw [List.length_cons, Nat.pow_succ] at h
      omega
    rw [e2]
    generalize hK : 2 ^ a.length * j = K
    have m2 : (i + 2 * K) % 2 = i % 2 := by omega
    have d2 : (i + 2 * K) / 2 = i / 2 + 2 ^ a.length * j := by omega
    show mul (if (i + 2 * K) % 2 = 1 then r else sub one r) (eqTab (a ++ b) ((i + 2 * K) / 2)) =
      mul (mul (if i % 2 = 1 then r else sub one r) (eqTab a (i / 2))) (eqTab b j)
    rw [m2, d2, eqTab_cat a b (i / 2) j hi, mul_assoc]

theorem eqTab_snoc_zero (l : List E) (y : E) : eqTab (l ++ [y]) 0 = mul (eqTab l 0) (sub one y) := by
  have := eqTab_cat l [y] 0 0 (Nat.two_pow_pos _)
  rw [Nat.mul_zero, Nat.add_zero] at this
  rw [this]
  show mul (eqTab l 0) (mul (if 0 % 2 = 1 then y else sub one y) one) = _
  rw [mul_one]
  rfl

/-- `eq(l, 0) = Π (1 - l_i)`, the product from the first. -/
theorem eqTab_range_zero (f : Nat → E) : ∀ m, eqTab ((List.range m).map f) 0 = Dsig.LastProof.prodTo (fun i => sub one (f i)) m
  | 0 => rfl
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.map_singleton, eqTab_snoc_zero, eqTab_range_zero f m]
    rfl

/-- A point of the table: the word's five coordinates, the place's six, the row's. -/
structure Pt (E : Type) where
  w : List E
  p : List E
  r : List E

def Pt.all (X : Pt E) : List E := X.w ++ (X.p ++ X.r)

/-- **The table `eq(x, ·)` at a cell** is the product of the word's, the place's and the row's. -/
theorem eqTab_cellAt (X : Pt E) (hw : X.w.length = 5) (hp : X.p.length = 6) (r b u : Nat) (hb : b < 32) (hu : u < 64) :
    eqTab X.all (cellAt r b u) = mul (eqTab X.w b) (mul (eqTab X.p u) (eqTab X.r r)) := by
  have e : cellAt r b u = b + 2 ^ X.w.length * (u + 2 ^ X.p.length * r) := by
    rw [hw, hp, show (2 : Nat) ^ 5 = 32 from rfl, show (2 : Nat) ^ 6 = 64 from rfl]
    unfold cellAt
    omega
  rw [Pt.all, e, eqTab_cat _ _ _ _ (by rw [hw]; exact hb), eqTab_cat _ _ _ _ (by rw [hp]; exact hu)]

/-! ## Blocks, and the functions of a row -/

/-- `Σ_u β^u eq(xp, u)`: the place's part of a block read at `β`. -/
def along (β : E) (xp : List E) : E := sumTo (fun u => mul (ringPow β u) (eqTab xp u)) 64

theorem blockAt_eqTab (X : Pt E) (hw : X.w.length = 5) (hp : X.p.length = 6) (β : E) (r b : Nat) (hb : b < 32) :
    blockAt (eqTab X.all) β r b = mul (eqTab X.w b) (mul (along β X.p) (eqTab X.r r)) := by
  unfold blockAt along
  rw [sumTo_congr 64 fun u hu => by
      rw [eqTab_cellAt X hw hp r b u hb hu,
        show mul (ringPow β u) (mul (eqTab X.w b) (mul (eqTab X.p u) (eqTab X.r r))) =
          mul (eqTab X.w b) (mul (mul (ringPow β u) (eqTab X.p u)) (eqTab X.r r)) by field_alg],
    sum_cmul, sum_mulc]

/-- `x_0 + β^128 x_1 + β^256 x_2` of a product by a constant. -/
theorem comb3_mulc (β c : E) (f : Nat → E) : comb3 β (fun e => mul (f e) c) = mul (comb3 β f) c := by
  unfold comb3
  dsimp only
  field_alg

theorem comb3_congr (β : E) (f g : Nat → E) (h : ∀ e, e < 3 → f e = g e) : comb3 β f = comb3 β g := by
  unfold comb3
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide)]

/-- Twice the carries of identity `e`, of any blocks `B`. -/
def carryOf (β : E) (B : Nat → E) (e : Nat) : E :=
  add (sumTo (fun j => mul (natToRing (2 * 5 ^ j)) (add (B (6 + 6 * e + 2 * j)) (mul (ringPow β 64) (B (6 + 6 * e + 2 * j + 1))))) 3)
    (if e = 0 then zero else mul (mul (natToRing 250) (ringPow β 32)) (B (23 + e)))

theorem carryE_of (T : Nat → E) (β : E) (r e : Nat) : carryE T β r e = carryOf β (fun b => blockAt T β r b) e := rfl

theorem carryOf_mulc (β c : E) (f : Nat → E) (e : Nat) : carryOf β (fun b => mul (f b) c) e = mul (carryOf β f e) c := by
  simp only [carryOf, sumTo]
  by_cases h : e = 0
  · simp only [h, ite_true]
    field_alg
  · simp only [h, ite_false]
    field_alg

/-- The row's coordinates' part. -/
abbrev rowPart (X : Pt E) (pt : List E) : E := mle (eqTab X.r) pt

theorem mle_row (X : Pt E) (C : E) (pt : List E) : mle (fun r => mul C (eqTab X.r r)) pt = mul C (rowPart X pt) :=
  mle_scale C _ pt

theorem carryOf_congr (β : E) (B B' : Nat → E) (e : Nat) (he : e < 3) (h : ∀ b, b < 32 → B b = B' b) : carryOf β B e = carryOf β B' e := by
  unfold carryOf
  rw [sumTo_congr 3 fun j hj => by rw [h _ (by omega), h _ (by omega)]]
  by_cases h0 : e = 0
  · rw [ite_eq_left h0, ite_eq_left h0]
  · rw [ite_eq_right h0, ite_eq_right h0, h _ (by omega)]

/-- The words from an address: `Σ_{b < 32 - i} eq(s_low, b) eq(xw, i + b)`. -/
def wordsFrom (sl xw : List E) (i : Nat) : E := sumTo (fun j => mul (eqTab sl j) (eqTab xw (i + j))) (32 - i)

theorem wordsFrom_eq (sl xw : List E) (hsl : sl.length = 5) (i : Nat) :
    mle (fun lo => if lo + i < 32 then eqTab xw (lo + i) else zero) sl = wordsFrom sl xw i := by
  rw [← sum_eq_mul_eq_mle, hsl, show (2 : Nat) ^ 5 = 32 from rfl]
  unfold wordsFrom
  by_cases hi32 : i ≤ 32
  · rw [sum_stop _ (32 - i) 32 (by omega) (fun lo h1 _ => by rw [ite_eq_right (by omega), mul_zero])]
    exact sumTo_congr _ fun lo hlo => by rw [ite_eq_left (by omega), Nat.add_comm lo i]
  · rw [show 32 - i = 0 by omega, sumTo_eq_zero 32 fun lo _ => by rw [ite_eq_right (by omega), mul_zero]]
    rfl

/-- `Σ_j chunkW s c j eq(pl, j)`: pair `c` of the address's coordinates against two coordinates of the place. -/
def pairOf (s pl : List E) (c : Nat) : E := sumTo (fun j => mul (chunkW s c j) (eqTab pl j)) 4

theorem chunkW_eqTab (s : List E) (c j : Nat) (hj : j < 4) :
    chunkW s c j = eqTab [s.getD (2 * c) zero, s.getD (2 * c + 1) zero] j := by
  unfold chunkW
  show _ = mul (if j % 2 = 1 then _ else _) (mul (if j / 2 % 2 = 1 then _ else _) one)
  rw [mul_one]
  by_cases h : j / 2 = 1
  · rw [ite_eq_left h, ite_eq_left (by omega : j / 2 % 2 = 1)]
  · rw [ite_eq_right h, ite_eq_right (by omega : ¬ j / 2 % 2 = 1)]

/-- The pair as an `eq` of two points. -/
theorem pairOf_eq (s pl : List E) (hpl : pl.length = 2) (c : Nat) :
    pairOf s pl c = eqPoints [s.getD (2 * c) zero, s.getD (2 * c + 1) zero] pl := by
  unfold pairOf
  rw [sumTo_congr 4 fun j hj => by rw [chunkW_eqTab s c j hj, mul_comm],
    show (4 : Nat) = 2 ^ pl.length by simp [hpl], sum_eq_mul_eq_mle,
    mle_eqTab _ _ (by simp [hpl])]

section Row
variable (X : Pt E) (hw : X.w.length = 5) (hp : X.p.length = 6) (β : E) (pt : List E)
include hw hp

theorem valE_eqTab (r : Nat) : valE (eqTab X.all) β r =
    mul (mul (comb3 β fun e => eqTab X.w e) (along β X.p)) (eqTab X.r r) := by
  unfold valE
  rw [comb3_congr β _ (fun e => mul (eqTab X.w e) (mul (along β X.p) (eqTab X.r r)))
    (fun e he => blockAt_eqTab X hw hp β r e (by omega)), comb3_mulc, mul_assoc]

theorem valE_mle : mle (valE (eqTab X.all) β) pt =
    mul (mul (comb3 β fun e => eqTab X.w e) (along β X.p)) (rowPart X pt) := by
  rw [show valE (eqTab X.all) β = fun r => mul (mul (comb3 β fun e => eqTab X.w e) (along β X.p)) (eqTab X.r r) from
    funext (valE_eqTab X hw hp β), mle_row]

/-- A block read at `β` of any row, from the word's table and the constant of the row. -/
theorem blockAt_cases (r : Nat) : ∀ b, b < 32 →
    blockAt (eqTab X.all) β r b = mul (eqTab X.w b) (mul (along β X.p) (eqTab X.r r)) :=
  fun b hb => blockAt_eqTab X hw hp β r b hb

theorem quotE_mle : mle (quotE (eqTab X.all) β) pt =
    mul (mul (comb3 β fun e => eqTab X.w (3 + e)) (along β X.p)) (rowPart X pt) := by
  have h : quotE (eqTab X.all) β = fun r => mul (mul (comb3 β fun e => eqTab X.w (3 + e)) (along β X.p)) (eqTab X.r r) := by
    funext r
    unfold quotE
    rw [comb3_congr β _ (fun e => mul (eqTab X.w (3 + e)) (mul (along β X.p) (eqTab X.r r)))
      (fun e he => blockAt_eqTab X hw hp β r _ (by omega)), comb3_mulc, mul_assoc]
  rw [h, mle_row]

/-- Twice the carries of the three identities, by the word's table. -/
def carriesW (β : E) (xw : List E) : E := comb3 β fun e => carryOf β (eqTab xw) e

theorem carriesE_mle : mle (carriesE (eqTab X.all) β) pt = mul (mul (carriesW β X.w) (along β X.p)) (rowPart X pt) := by
  have h : carriesE (eqTab X.all) β = fun r => mul (mul (carriesW β X.w) (along β X.p)) (eqTab X.r r) := by
    funext r
    unfold carriesE carriesW
    rw [comb3_congr β _ (fun e => mul (carryOf β (eqTab X.w) e) (mul (along β X.p) (eqTab X.r r))) (fun e he => by
      rw [carryE_of, carryOf_congr β _ (fun b => mul (eqTab X.w b) (mul (along β X.p) (eqTab X.r r))) e he
        (blockAt_cases X hw hp β r), carryOf_mulc]), comb3_mulc, mul_assoc]
  rw [h, mle_row]

theorem kapE_mle : mle (kapE (eqTab X.all) β) pt = mul (mul (eqTab X.w 27) (along β X.p)) (rowPart X pt) := by
  have h : kapE (eqTab X.all) β = fun r => mul (mul (eqTab X.w 27) (along β X.p)) (eqTab X.r r) := by
    funext r
    unfold kapE
    rw [blockAt_eqTab X hw hp β r 27 (by decide), mul_assoc]
  rw [h, mle_row]

/-- A cell of the row by its block and place. -/
theorem cell_mle (b u : Nat) (hb : b < 32) (hu : u < 64) :
    mle (fun r => eqTab X.all (cellAt r b u)) pt = mul (mul (eqTab X.w b) (eqTab X.p u)) (rowPart X pt) := by
  have h : (fun r => eqTab X.all (cellAt r b u)) = fun r => mul (mul (eqTab X.w b) (eqTab X.p u)) (eqTab X.r r) := by
    funext r
    rw [eqTab_cellAt X hw hp r b u hb hu, mul_assoc]
  rw [h, mle_row]

theorem svE_mle : mle (svE (eqTab X.all)) pt = mul (mul (eqTab X.w 31) (eqTab X.p 0)) (rowPart X pt) :=
  cell_mle X hw hp pt 31 0 (by decide) (by decide)
theorem cpE_mle : mle (cpE (eqTab X.all)) pt = mul (mul (eqTab X.w 31) (eqTab X.p 1)) (rowPart X pt) :=
  cell_mle X hw hp pt 31 1 (by decide) (by decide)
theorem cmE_mle : mle (cmE (eqTab X.all)) pt = mul (mul (eqTab X.w 31) (eqTab X.p 2)) (rowPart X pt) :=
  cell_mle X hw hp pt 31 2 (by decide) (by decide)
theorem rawE_mle : mle (rawE (eqTab X.all)) pt = mul (mul (eqTab X.w 31) (eqTab X.p 7)) (rowPart X pt) :=
  cell_mle X hw hp pt 31 7 (by decide) (by decide)

theorem memAt_mle (sl sh : List E) (hsl : sl.length = 5) (i : Nat) :
    mle (Dsig.LastProof.memAt (eqTab X.all) β i) (sl ++ sh) =
      mul (mul (wordsFrom sl X.w i) (along β X.p)) (mle (eqTab X.r) sh) := by
  rw [mle_append, hsl]
  have inner : ∀ hi, mle (fun lo => Dsig.LastProof.memAt (eqTab X.all) β i (lo + 2 ^ 5 * hi)) sl =
      mul (mul (wordsFrom sl X.w i) (along β X.p)) (eqTab X.r hi) := fun hi => by
    rw [mle_congr sl (w := fun lo => mul (if lo + i < 32 then eqTab X.w (lo + i) else zero) (mul (along β X.p) (eqTab X.r hi)))
      (fun lo hlo => by
        rw [hsl, show (2 : Nat) ^ 5 = 32 from rfl] at hlo
        unfold Dsig.LastProof.memAt
        rw [show (lo + 2 ^ 5 * hi) % 32 = lo by rw [show (2 : Nat) ^ 5 = 32 from rfl]; omega,
          show (lo + 2 ^ 5 * hi) / 32 = hi by rw [show (2 : Nat) ^ 5 = 32 from rfl]; omega]
        by_cases h : lo + i < 32
        · rw [ite_eq_left h, ite_eq_left h, blockAt_eqTab X hw hp β hi _ h]
        · rw [ite_eq_right h, ite_eq_right h, zero_mul]),
      mle_scale_right, wordsFrom_eq sl X.w hsl i, ← mul_assoc]
  rw [show (fun hi => mle (fun lo => Dsig.LastProof.memAt (eqTab X.all) β i (lo + 2 ^ 5 * hi)) sl) =
    fun hi => mul (mul (wordsFrom sl X.w i) (along β X.p)) (eqTab X.r hi) from funext inner, mle_scale]

theorem eC_mle (s r2 : List E) (t c : Nat) (ht : t < 4) (hc : c < 12) :
    mle (eC (eqTab X.all) s t c) r2 =
      mul (mul (mul (pairOf s (X.p.take 2) c) (eqTab (X.p.drop 2) ((12 * t + c) % 16))) (eqTab X.w (28 + (12 * t + c) / 16)))
        (rowPart X r2) := by
  have hpl : (X.p.take 2).length = 2 := by rw [List.length_take, hp]; rfl
  have h : eC (eqTab X.all) s t c = fun r => mul (mul (mul (pairOf s (X.p.take 2) c)
      (eqTab (X.p.drop 2) ((12 * t + c) % 16))) (eqTab X.w (28 + (12 * t + c) / 16))) (eqTab X.r r) := by
    funext r
    unfold eC pairOf hotCell
    rw [sumTo_congr 4 fun j hj => by
      rw [eqTab_cellAt X hw hp r _ _ (by omega) (by omega),
        show eqTab X.p (4 * ((12 * t + c) % 16) + j) = mul (eqTab (X.p.take 2) j) (eqTab (X.p.drop 2) ((12 * t + c) % 16)) by
          rw [← eqTab_cat _ _ _ _ (by rw [hpl]; exact hj), List.take_append_drop, hpl,
            show j + 2 ^ 2 * ((12 * t + c) % 16) = 4 * ((12 * t + c) % 16) + j by omega]]]
    rw [show (fun j => mul (chunkW s c j) (mul (eqTab X.w (28 + (12 * t + c) / 16))
        (mul (mul (eqTab (X.p.take 2) j) (eqTab (X.p.drop 2) ((12 * t + c) % 16))) (eqTab X.r r)))) =
        fun j => mul (mul (chunkW s c j) (eqTab (X.p.take 2) j)) (mul (mul (eqTab (X.p.drop 2) ((12 * t + c) % 16))
          (eqTab X.w (28 + (12 * t + c) / 16))) (eqTab X.r r)) from funext fun j => by field_alg, sum_mulc]
    field_alg
  rw [h, mle_row]

/-- The public rows of `eq(x, ·)`: rows `16 + j` are `eq(xr_0 .. xr_3, j)` times `xr_4` times one less each of the rest. -/
theorem pubRows_eqTab (ξ : List E) (hξ : ξ.length = 4) (hr : 4 ≤ X.r.length) :
    pubRowsE (eqTab X.all) β ξ = mul (mul (comb3 β fun e => eqTab X.w e) (along β X.p))
      (mul (mle (eqTab ξ) (X.r.take 4)) (eqTab (X.r.drop 4) 1)) := by
  have hr4 : (X.r.take 4).length = 4 := by rw [List.length_take]; omega
  unfold pubRowsE
  rw [sumTo_congr 16 fun j hj => by
    rw [valE_eqTab X hw hp β, show eqTab X.r (16 + j) = mul (eqTab (X.r.take 4) j) (eqTab (X.r.drop 4) 1) by
      rw [← eqTab_cat _ _ _ _ (by rw [hr4]; exact hj), List.take_append_drop, hr4,
        show j + 2 ^ 4 * 1 = 16 + j by omega]]]
  rw [show (fun j => mul (eqTab ξ j) (mul (mul (comb3 β fun e => eqTab X.w e) (along β X.p))
      (mul (eqTab (X.r.take 4) j) (eqTab (X.r.drop 4) 1)))) =
      fun j => mul (mul (comb3 β fun e => eqTab X.w e) (along β X.p)) (mul (mul (eqTab ξ j) (eqTab (X.r.take 4) j))
        (eqTab (X.r.drop 4) 1)) from funext fun j => by field_alg, sum_cmul, sum_mulc,
    show (16 : Nat) = 2 ^ ξ.length by simp [hξ], sum_eq_mul_eq_mle, mle_eqTab_comm _ _ (by rw [hξ, hr4])]

end Row

/-! ## The hashing's reads -/

/-- The extension at a point of a table read at the reversed index is the extension at the reversed point. -/
theorem mle_rev (g : Nat → E) : ∀ zc : List E, mle (fun lo => g (rev zc.length lo)) zc = mle g zc.reverse
  | [] => rfl
  | z :: zs => by
    rw [List.reverse_cons, List.length_cons]
    show mle (foldLow (fun lo => g (rev (zs.length + 1) lo)) z) zs = mle g (zs.reverse ++ [z])
    have hf : foldLow (fun lo => g (rev (zs.length + 1) lo)) z =
        fun j => (fun r => add (g r) (mul z (sub (g (2 ^ zs.length + r)) (g r)))) (rev zs.length j) := by
      funext j
      have r0 : rev (zs.length + 1) (2 * j) = rev zs.length j := by
        show 2 ^ zs.length * (2 * j % 2) + rev zs.length (2 * j / 2) = _
        rw [show 2 * j % 2 = 0 by omega, show 2 * j / 2 = j by omega, Nat.mul_zero, Nat.zero_add]
      have r1 : rev (zs.length + 1) (2 * j + 1) = 2 ^ zs.length + rev zs.length j := by
        show 2 ^ zs.length * ((2 * j + 1) % 2) + rev zs.length ((2 * j + 1) / 2) = _
        rw [show (2 * j + 1) % 2 = 1 by omega, show (2 * j + 1) / 2 = j by omega, Nat.mul_one]
      show add (g (rev (zs.length + 1) (2 * j))) (mul z (sub (g (rev (zs.length + 1) (2 * j + 1))) (g (rev (zs.length + 1) (2 * j))))) = _
      rw [r0, r1]
    have ih := mle_rev (fun r => add (g r) (mul z (sub (g (2 ^ zs.length + r)) (g r)))) zs
    rw [hf, ih, mle_append, List.length_reverse]
    show _ = add (mle (fun lo => g (lo + 2 ^ zs.length * 0)) zs.reverse)
      (mul z (sub (mle (fun lo => g (lo + 2 ^ zs.length * 1)) zs.reverse) (mle (fun lo => g (lo + 2 ^ zs.length * 0)) zs.reverse)))
    have e0 : (fun lo => g (lo + 2 ^ zs.length * 0)) = g := funext fun lo => by rw [Nat.mul_zero, Nat.add_zero]
    have e1 : (fun lo => g (lo + 2 ^ zs.length * 1)) = fun r => g (2 ^ zs.length + r) :=
      funext fun lo => by rw [Nat.mul_one, Nat.add_comm]
    rw [e0, e1, mle_add, mle_scale, mle_sub]

theorem hCell_split (k lo hi : Nat) (hlo : lo < 2 ^ k) : hCell k (lo + 2 ^ k * hi) = cellAt (rev k lo) (hi % 32) (hi / 32 % 64) := by
  have m : (lo + 2 ^ k * hi) % 2 ^ k = lo := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]
  have d : (lo + 2 ^ k * hi) / 2 ^ k = hi := by rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hlo, Nat.zero_add]
  unfold hCell hRow hWord hPlace
  rw [m, d]

theorem app_cellAt (m : Move) (r b u : Nat) (hb : b < 32) (hu : u < 64) :
    m.app (cellAt r b u) = cellAt (r - m.up) (m.word b) (m.place b u) := by
  unfold Move.app cellAt
  rw [show (b + 32 * u + 2048 * r) / 2048 = r by omega, show (b + 32 * u + 2048 * r) % 32 = b by omega,
    show (b + 32 * u + 2048 * r) / 32 % 64 = u by omega]

/-- The row's part of a read `up` rows above: `Σ_r eq(cr, r) eq(xr, r - up)`, the first row standing for those above it. -/
def rowsUp (xr cr : List E) (up : Nat) : E := mle (fun r => eqTab xr (r - up)) cr

/-- The word's and the place's part of a read: `Σ_{b, u} eq(zw, b) eq(zp, u) eq(xw, word b) eq(xp, place b u)`. -/
def readWP (X : Pt E) (zw zp : List E) (m : Move) : E :=
  mle (fun u => mle (fun b => mul (eqTab X.w (m.word b)) (eqTab X.p (m.place b u))) zw) zp

theorem readWP_eq (X : Pt E) (zw zp : List E) (m : Move) :
    readWP X zw zp m = mle (fun b => mul (eqTab X.w (m.word b)) (mle (fun u => eqTab X.p (m.place b u)) zp)) zw := by
  unfold readWP
  rw [mle_swap (fun u b => mul (eqTab X.w (m.word b)) (eqTab X.p (m.place b u)))]
  exact congrArg (mle · zw) (funext fun b => mle_scale _ _ _)

/-- **A read of the hashing's check of the table `eq(x, ·)`**, at `zh = zc ++ zw ++ zp`: the row's part by the word's and place's. -/
theorem hashRead_mle (X : Pt E) (hw : X.w.length = 5) (hp : X.p.length = 6) (k : Nat) (zc zw zp : List E)
    (hzc : zc.length = k) (hzw : zw.length = 5) (hzp : zp.length = 6) (j : Nat) :
    mle (hashReadTab k (eqTab X.all) j) (zc ++ (zw ++ zp)) =
      mul (readWP X zw zp (hashRead j)) (rowsUp X.r zc.reverse (hashRead j).up) := by
  rw [mle_append, hzc]
  have inner : ∀ hi, mle (fun lo => hashReadTab k (eqTab X.all) j (lo + 2 ^ k * hi)) zc =
      mul (mul (eqTab X.w ((hashRead j).word (hi % 32))) (eqTab X.p ((hashRead j).place (hi % 32) (hi / 32 % 64))))
        (rowsUp X.r zc.reverse (hashRead j).up) := fun hi => by
    obtain ⟨h1, h2⟩ := hashRead_range j (hi % 32) (hi / 32 % 64) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    rw [mle_congr zc (w := fun lo => mul (mul (eqTab X.w ((hashRead j).word (hi % 32)))
        (eqTab X.p ((hashRead j).place (hi % 32) (hi / 32 % 64)))) (eqTab X.r (rev k lo - (hashRead j).up))) (fun lo hlo => by
          rw [hzc] at hlo
          unfold hashReadTab
          rw [hCell_split k lo hi hlo, app_cellAt _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)),
            eqTab_cellAt X hw hp _ _ _ h1 h2, mul_assoc]), mle_scale]
    congr 1
    have := mle_rev (fun r => eqTab X.r (r - (hashRead j).up)) zc
    rw [hzc] at this
    exact this
  rw [show (fun hi => mle (fun lo => hashReadTab k (eqTab X.all) j (lo + 2 ^ k * hi)) zc) = _ from funext inner,
    mle_scale_right, readWP, mle_append, hzw]
  congr 1
  refine mle_congr zp fun u hu => mle_congr zw fun b hb => ?_
  rw [hzw, show (2 : Nat) ^ 5 = 32 from rfl] at hb
  rw [hzp, show (2 : Nat) ^ 6 = 64 from rfl] at hu
  show mul (eqTab X.w ((hashRead j).word ((b + 2 ^ 5 * u) % 32))) (eqTab X.p ((hashRead j).place ((b + 2 ^ 5 * u) % 32)
    ((b + 2 ^ 5 * u) / 32 % 64))) = _
  rw [show (b + 2 ^ 5 * u) % 32 = b by rw [show (2 : Nat) ^ 5 = 32 from rfl]; omega,
    show (b + 2 ^ 5 * u) / 32 % 64 = u by rw [show (2 : Nat) ^ 5 = 32 from rfl]; omega]

/-- The row's part as the program has it: the rows from `up` on read `up` rows above, and the first `up` read the first row. -/
theorem rowsUp_split (xr cr : List E) (hcr : cr.length = xr.length) (up : Nat) (hup : up ≤ 2 ^ xr.length) :
    rowsUp xr cr up = add (sumTo (fun i => mul (eqTab xr i) (eqTab cr (i + up))) (2 ^ xr.length - up))
      (mul (eqTab xr 0) (sumTo (eqTab cr) up)) := by
  unfold rowsUp
  rw [← sum_eq_mul_eq_mle, hcr, show 2 ^ xr.length = up + (2 ^ xr.length - up) by omega, sum_split, Nat.add_sub_cancel_left,
    add_comm]
  congr 1
  · exact sumTo_congr _ fun i _ => by rw [show up + i - up = i by omega, mul_comm, Nat.add_comm]
  · rw [← sum_cmul]
    exact sumTo_congr _ fun i hi => by rw [show i - up = 0 by omega, mul_comm]

/-- The place's part of a read whose place `place b u` is `π u`. -/
def placeW (xp zp : List E) (π : Nat → Nat) : E := mle (fun u => eqTab xp (π u)) zp

/-- `Σ_u eq(xp, u) eq(zp, u + t)`, places taken modulo 64: the place's part of a read turned by `t` places. -/
def turned (xp zp : List E) (t : Nat) : E := sumTo (fun u => mul (eqTab xp u) (eqTab zp ((u + t) % 64))) 64

/-- A sum over the 64 places is one over them turned. -/
theorem sum_turn (F : Nat → E) (t : Nat) (ht : t ≤ 64) : sumTo F 64 = sumTo (fun v => F ((v + t) % 64)) 64 := by
  have h1 := sum_split F t (64 - t)
  rw [Nat.add_sub_cancel' ht] at h1
  have h2 := sum_split (fun v => F ((v + t) % 64)) (64 - t) t
  rw [Nat.sub_add_cancel ht] at h2
  rw [h1, h2, add_comm]
  congr 1
  · exact sumTo_congr _ fun i hi => congrArg F (by omega)
  · exact sumTo_congr _ fun i hi => congrArg F (by omega)

theorem placeW_turn (xp zp : List E) (hzp : zp.length = 6) (t : Nat) (ht : t < 64) :
    placeW xp zp (fun u => (u + 64 - t) % 64) = turned xp zp t := by
  unfold placeW turned
  rw [← sum_eq_mul_eq_mle, hzp, show (2 : Nat) ^ 6 = 64 from rfl, sum_turn _ t (by omega)]
  exact sumTo_congr _ fun v hv => by dsimp only; rw [show ((v + t) % 64 + 64 - t) % 64 = v by omega, mul_comm]

theorem placeW_id (xp zp : List E) (hzp : zp.length = 6) (hxp : xp.length = 6) :
    placeW xp zp (fun u => u) = mle (eqTab zp) xp := by
  unfold placeW
  exact mle_eqTab_comm _ _ (by rw [hzp, hxp])

theorem placeW_const (xp zp : List E) (c : Nat) : placeW xp zp (fun _ => c) = eqTab xp c := mle_const _ _

theorem turned_zero (xp zp : List E) (hxp : xp.length = 6) : turned xp zp 0 = mle (eqTab zp) xp := by
  unfold turned
  rw [← sum_eq_mul_eq_mle xp, hxp]
  exact sumTo_congr _ fun u hu => by rw [Nat.add_zero, Nat.mod_eq_of_lt hu]

/-! ## The columns -/

theorem colL_mle (X : Pt E) (hw : X.w.length = 5) (hp : X.p.length = 6) (D : Nat) (ki ku ke : List E) (hki : ki.length = 6)
    (hku : ku.length = 6) (hke : ke.length = 2) :
    mle (colL D (eqTab X.all)) (ki ++ (ku ++ ke)) =
      mul (mul (sumTo (fun e => mul (eqTab ke e) (eqTab X.w e)) 3) (mle (eqTab X.p) ku)) (mle (fun i => eqTab X.r (D + i)) ki) := by
  rw [mle_append, hki]
  have inner : ∀ hi, hi < 2 ^ (ku ++ ke).length → mle (fun lo => colL D (eqTab X.all) (lo + 2 ^ 6 * hi)) ki =
      mul (if hi / 64 < 3 then mul (eqTab X.w (hi / 64)) (eqTab X.p (hi % 64)) else zero) (mle (fun i => eqTab X.r (D + i)) ki) :=
    fun hi hhi => by
      rw [List.length_append, hku, hke, show (2 : Nat) ^ (6 + 2) = 256 from rfl] at hhi
      rw [← mle_scale]
      refine mle_congr ki fun lo hlo => ?_
      rw [hki, show (2 : Nat) ^ 6 = 64 from rfl] at hlo
      unfold colL
      rw [show (lo + 2 ^ 6 * hi) / 4096 = hi / 64 by rw [show (2 : Nat) ^ 6 = 64 from rfl]; omega,
        show (lo + 2 ^ 6 * hi) % 64 = lo by rw [show (2 : Nat) ^ 6 = 64 from rfl]; omega,
        show (lo + 2 ^ 6 * hi) / 64 % 64 = hi % 64 by rw [show (2 : Nat) ^ 6 = 64 from rfl]; omega]
      by_cases h : hi / 64 < 3
      · rw [ite_eq_left h, ite_eq_left h, eqTab_cellAt X hw hp _ _ _ (by omega) (Nat.mod_lt _ (by decide))]
        field_alg
      · rw [ite_eq_right h, ite_eq_right h, zero_mul]
  rw [mle_congr _ inner, mle_scale_right, mle_append, hku]
  congr 1
  rw [mle_congr ke (w := fun hi => mul (if hi < 3 then eqTab X.w hi else zero) (mle (eqTab X.p) ku)) (fun e he => by
    rw [← mle_scale]
    refine mle_congr ku fun u hu => ?_
    rw [hku, show (2 : Nat) ^ 6 = 64 from rfl] at hu
    rw [show (u + 2 ^ 6 * e) / 64 = e by rw [show (2 : Nat) ^ 6 = 64 from rfl]; omega,
      show (u + 2 ^ 6 * e) % 64 = u by rw [show (2 : Nat) ^ 6 = 64 from rfl]; omega]
    by_cases h : e < 3
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, zero_mul]), mle_scale_right, ← sum_eq_mul_eq_mle, hke,
    sum_stop _ 3 (2 ^ 2) (by decide) (fun e h1 h2 => by rw [ite_eq_right (by omega), mul_zero])]
  exact congrArg (mul · _) (sumTo_congr 3 fun e he => by rw [ite_eq_left he])

theorem colR_mle (X : Pt E) (hw : X.w.length = 5) (hp : X.p.length = 6) (R : Nat) (ki ku ke : List E) (hki : ki.length = 6)
    (hku : ku.length = 6) (hke : ke.length = 2) :
    mle (colR R (eqTab X.all)) (ki ++ (ku ++ ke)) =
      mul (mul (sumTo (fun e => mul (eqTab ke e) (eqTab X.w e)) 3) (mle (eqTab X.p) ki)) (mle (fun u => eqTab X.r (R + u)) ku) := by
  rw [mle_append, hki]
  have inner : ∀ hi, hi < 2 ^ (ku ++ ke).length → mle (fun lo => colR R (eqTab X.all) (lo + 2 ^ 6 * hi)) ki =
      mul (if hi / 64 < 3 then mul (eqTab X.w (hi / 64)) (eqTab X.r (R + hi % 64)) else zero) (mle (eqTab X.p) ki) :=
    fun hi hhi => by
      rw [List.length_append, hku, hke, show (2 : Nat) ^ (6 + 2) = 256 from rfl] at hhi
      have hs : mle (fun lo => colR R (eqTab X.all) (lo + 2 ^ 6 * hi)) ki =
          mle (fun lo => mul (if hi / 64 < 3 then mul (eqTab X.w (hi / 64)) (eqTab X.r (R + hi % 64)) else zero) (eqTab X.p lo)) ki := by
        refine mle_congr ki fun lo hlo => ?_
        rw [hki, show (2 : Nat) ^ 6 = 64 from rfl] at hlo
        unfold colR
        rw [show (lo + 2 ^ 6 * hi) / 4096 = hi / 64 by rw [show (2 : Nat) ^ 6 = 64 from rfl]; omega,
          show (lo + 2 ^ 6 * hi) % 64 = lo by rw [show (2 : Nat) ^ 6 = 64 from rfl]; omega,
          show (lo + 2 ^ 6 * hi) / 64 % 64 = hi % 64 by rw [show (2 : Nat) ^ 6 = 64 from rfl]; omega]
        by_cases h : hi / 64 < 3
        · rw [ite_eq_left h, ite_eq_left h, eqTab_cellAt X hw hp _ _ _ (by omega) hlo]
          field_alg
        · rw [ite_eq_right h, ite_eq_right h, zero_mul]
      rw [hs, mle_scale]
  rw [mle_congr _ inner, mle_scale_right, mle_append, hku]
  rw [mle_congr ke (w := fun hi => mul (if hi < 3 then eqTab X.w hi else zero) (mle (fun u => eqTab X.r (R + u)) ku)) (fun e he => by
    rw [← mle_scale]
    refine mle_congr ku fun u hu => ?_
    rw [hku, show (2 : Nat) ^ 6 = 64 from rfl] at hu
    rw [show (u + 2 ^ 6 * e) / 64 = e by rw [show (2 : Nat) ^ 6 = 64 from rfl]; omega,
      show (u + 2 ^ 6 * e) % 64 = u by rw [show (2 : Nat) ^ 6 = 64 from rfl]; omega]
    by_cases h : e < 3
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, zero_mul]), mle_scale_right, ← sum_eq_mul_eq_mle, hke,
    sum_stop _ 3 (2 ^ 2) (by decide) (fun e h1 h2 => by rw [ite_eq_right (by omega), mul_zero])]
  rw [sumTo_congr 3 fun e he => by rw [ite_eq_left he]]
  field_alg

/-- A run of 64 rows from a multiple of 64: the low six coordinates against `i`, the others against the run's number. -/
theorem rows64 (xr ki : List E) (hxr : 6 ≤ xr.length) (hki : ki.length = 6) (D : Nat) (hD : D % 64 = 0) :
    mle (fun i => eqTab xr (D + i)) ki = mul (mle (eqTab (xr.take 6)) ki) (eqTab (xr.drop 6) (D / 64)) := by
  have h6 : (xr.take 6).length = 6 := by rw [List.length_take]; omega
  rw [← mle_scale_right]
  refine mle_congr ki fun i hi => ?_
  rw [hki, show (2 : Nat) ^ 6 = 64 from rfl] at hi
  rw [← eqTab_cat _ _ _ _ (by rw [h6]; exact hi), List.take_append_drop, h6,
    show i + 2 ^ 6 * (D / 64) = D + i by rw [show (2 : Nat) ^ 6 = 64 from rfl]; omega]

/-! ## Combinations -/

theorem combine_cat (γ : E) : ∀ l1 l2 : List E, combine γ (l1 ++ l2) = add (combine γ l1) (mul (ringPow γ l1.length) (combine γ l2))
  | [], l2 => by
    show combine γ l2 = add zero (mul one (combine γ l2))
    rw [zero_add, one_mul]
  | a :: l1, l2 => by
    show add a (mul γ (combine γ (l1 ++ l2))) = add (add a (mul γ (combine γ l1))) (mul (mul γ (ringPow γ l1.length)) (combine γ l2))
    rw [combine_cat γ l1 l2, left_distrib, mul_assoc, add_assoc]

theorem combine_cons (γ a : E) (l : List E) : combine γ (a :: l) = add a (mul γ (combine γ l)) := rfl

/-! ## The weight in closed form -/

/-- Where the coins are points of the table's parts: the reads' point `s = sl ++ sh` (the word's five, the row's), the hashing's
`zh = zc ++ zw ++ zp` (the row's, reversed, then the word's and the place's), the columns' `κ = ki ++ ku ++ ke`. -/
structure Split (k : Nat) (c : CoinsH E) where
  sl : List E
  sh : List E
  zc : List E
  zw : List E
  zp : List E
  ki : List E
  ku : List E
  ke : List E
  s : c.s = sl ++ sh
  hsl : sl.length = 5
  zh : c.zh = zc ++ (zw ++ zp)
  hzc : zc.length = k
  hzw : zw.length = 5
  hzp : zp.length = 6
  kappa : c.kappa = ki ++ (ku ++ ke)
  hki : ki.length = 6
  hku : ku.length = 6
  hke : ke.length = 2

/-- The words `0 .. 2` of the columns' point: `Σ_{e < 3} eq(ke, e) eq(xw, e)`. -/
def colWords (X : Pt E) (ke : List E) : E := sumTo (fun e => mul (eqTab ke e) (eqTab X.w e)) 3

/-- **What the opened claim's functions are at `eq(x, ·)`**, in the order of `valuesH`. -/
def closedH (k nch : Nat) (cols : Option (Nat × Nat)) (c : CoinsH E) (X : Pt E) (S : Split k c) : List E :=
  let al := along c.beta X.p
  let rp := rowPart X c.r
  [mle (eqTab X.all) c.zeta, mle (eqTab X.all) c.z,
    mul (mul (comb3 c.beta fun e => eqTab X.w e) al) rp, mul (mul (comb3 c.beta fun e => eqTab X.w (3 + e)) al) rp,
    mul (mul (carriesW c.beta X.w) al) rp, mul (mul (eqTab X.w 27) al) rp,
    mul (mul (eqTab X.w 31) (eqTab X.p 0)) rp, mul (mul (eqTab X.w 31) (eqTab X.p 1)) rp, mul (mul (eqTab X.w 31) (eqTab X.p 2)) rp,
    mul (mul (wordsFrom S.sl X.w 0) al) (mle (eqTab X.r) S.sh), mul (mul (wordsFrom S.sl X.w 1) al) (mle (eqTab X.r) S.sh),
    mul (mul (wordsFrom S.sl X.w 2) al) (mle (eqTab X.r) S.sh)] ++
  ((List.range (4 * nch)).map fun i => mul (mul (mul (pairOf c.s (X.p.take 2) (i % nch))
      (eqTab (X.p.drop 2) ((12 * (i / nch) + i % nch) % 16))) (eqTab X.w (28 + (12 * (i / nch) + i % nch) / 16))) (rowPart X c.r2)) ++
  [mul (mul (comb3 c.beta fun e => eqTab X.w e) al) (mul (mle (eqTab c.xi) (X.r.take 4)) (eqTab (X.r.drop 4) 1))] ++
  (mul (mul (eqTab X.w 31) (eqTab X.p 7)) rp :: ((List.range nReads).map (fun j =>
      mul (readWP X S.zw S.zp (hashRead j)) (rowsUp X.r S.zc.reverse (hashRead j).up)) ++
    match cols with
    | none => []
    | some (D, R) =>
      [mul (mul (colWords X S.ke) (mle (eqTab X.p) S.ku)) (mul (mle (eqTab (X.r.take 6)) S.ki) (eqTab (X.r.drop 6) (D / 64))),
        mul (mul (colWords X S.ke) (mle (eqTab X.p) S.ki)) (mul (mle (eqTab (X.r.take 6)) S.ku) (eqTab (X.r.drop 6) (R / 64)))]))

theorem truthsH_closed {k nch : Nat} {cols : Option (Nat × Nat)} {c : CoinsH E} (hf : Fits k nch cols c) (X : Pt E)
    (hw : X.w.length = 5) (hp : X.p.length = 6) (hr : X.r.length = k) (S : Split k c) (hxi : c.xi.length = 4)
    (h64 : ∀ D R, cols = some (D, R) → D % 64 = 0 ∧ R % 64 = 0) :
    truthsH k nch (eqTab X.all) cols c = closedH k nch cols c X S := by
  have hk := hf.k5
  have hm : ∀ i, mle (Dsig.LastProof.memAt (eqTab X.all) c.beta i) c.s =
      mul (mul (wordsFrom S.sl X.w i) (along c.beta X.p)) (mle (eqTab X.r) S.sh) := fun i => by
    rw [S.s]; exact memAt_mle X hw hp _ S.sl S.sh S.hsl i
  have he : (List.range (4 * nch)).map (fun i => mle (eC (eqTab X.all) c.s (i / nch) (i % nch)) c.r2) =
      (List.range (4 * nch)).map (fun i => mul (mul (mul (pairOf c.s (X.p.take 2) (i % nch))
        (eqTab (X.p.drop 2) ((12 * (i / nch) + i % nch) % 16))) (eqTab X.w (28 + (12 * (i / nch) + i % nch) / 16)))
        (rowPart X c.r2)) := List.map_congr_left fun i hi => by
    rw [List.mem_range] at hi
    have h0 : 0 < nch := Nat.pos_of_ne_zero (by rintro rfl; simp at hi)
    exact eC_mle X hw hp c.s c.r2 _ _ (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi))
      (Nat.lt_of_lt_of_le (Nat.mod_lt _ h0) hf.nch)
  have hh : (List.range nReads).map (fun j => mle (hashReadTab k (eqTab X.all) j) c.zh) =
      (List.range nReads).map (fun j => mul (readWP X S.zw S.zp (hashRead j)) (rowsUp X.r S.zc.reverse (hashRead j).up)) :=
    List.map_congr_left fun j _ => by rw [S.zh]; exact hashRead_mle X hw hp k S.zc S.zw S.zp S.hzc S.hzw S.hzp j
  unfold truthsH truthsW closedH
  rw [valE_mle X hw hp, quotE_mle X hw hp, carriesE_mle X hw hp, kapE_mle X hw hp, svE_mle X hw hp, cpE_mle X hw hp,
    cmE_mle X hw hp, hm 0, hm 1, hm 2, he, pubRows_eqTab X hw hp _ _ hxi (by omega), rawE_mle X hw hp, hh]
  cases hc : cols with
  | none => rfl
  | some dr =>
    obtain ⟨D, R⟩ := dr
    obtain ⟨hD, hR⟩ := h64 D R hc
    have h6 : 6 ≤ k := by
      have hc' := (hf.cols D R hc).1
      refine Nat.le_of_not_lt fun h => ?_
      have : 2 ^ k ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) (by omega)
      rw [show (2 : Nat) ^ 5 = 32 from rfl] at this
      omega
    show _ ++ (_ :: (_ ++ [mle (colL D (eqTab X.all)) c.kappa, mle (colR R (eqTab X.all)) c.kappa])) = _
    rw [S.kappa, colL_mle X hw hp D _ _ _ S.hki S.hku S.hke, colR_mle X hw hp R _ _ _ S.hki S.hku S.hke,
      rows64 X.r S.ki (by omega) S.hki D hD, rows64 X.r S.ku (by omega) S.hku R hR]
    rfl

/-- **The weight of the opened claim at the last point**, in closed form: the combination by powers of `γ` of `closedH`. -/
theorem weight_closed {k nch : Nat} {cols : Option (Nat × Nat)} {c : CoinsH E} (hf : Fits k nch cols c) (X : Pt E)
    (hw : X.w.length = 5) (hp : X.p.length = 6) (hr : X.r.length = k) (S : Split k c) (hxi : c.xi.length = 4)
    (h64 : ∀ D R, cols = some (D, R) → D % 64 = 0 ∧ R % 64 = 0) :
    mle (weightH k nch cols c) X.all = combine c.gamma (closedH k nch cols c X S) := by
  rw [mle_weightH hf X.all (by simp [Pt.all, hw, hp, hr]; omega), truthsH_closed hf X hw hp hr S hxi h64]

end Weigh

end SolanaLift.LastProof.Weigh

#assert_std_axioms SolanaLift.LastProof.Weigh.mle_weightH SolanaLift.LastProof.Weigh.hashRead_mle
  SolanaLift.LastProof.Weigh.truthsH_closed SolanaLift.LastProof.Weigh.weight_closed
