/-
# `Dsig.Spine.IntMulSound.Instance` — the multiplier's tables from the row groups of a plan

A `Plan` is what `IntMulCo::new` fixes in public for one instance (protocol v3): `2^n` row slots,
a segment of `2^m` words, and `G` row groups, each a `Shape`: its row count, its product terms
`(u_k, la_k, lb_k)`, its linear terms `(v_j, lc_j)` and its reads `rd ρ x u` (the segment word
of word `u` of run `ρ` in row `x`; runs in the order of `Plan::runs`: `a_0, b_0, a_1, b_1, …,
c_0, c_1, …`). Products, columns and runs are numbered globally, group after group. The tree
depths are the protocol's: `kb_g = depth LB_g`, `kc_g = depth LC_g`, `ka_k = depth la_k`,
`kb = depth LB`, `mm = depth (5 LB)`, `depth x = max 1 ⌈log₂ x⌉`.

From a plan, the committed words `seg`, the committed mask bits `mbit`, the public mask basis and
a generator `g`, this file builds the tables the steps of `Dsig.Spine.IntMulSound.Steps`,
`Dsig.Spine.IntMulSound.Tree` and `Dsig.Spine.IntMulSound.Bits` take, and proves what the
composition needs of them, per group (`Shape`) and over the plan:

* `Shape.row x`: row `x` as a `Dsig.Compiler.SlabSum.SumRow` over the committed words.
* `Shape.varLeaf`, `Shape.lin`, `Shape.base`: the variable-base tree's leaves
  `sel(b_k[x, i], g^(u_k a_k[x] 2^i))`, the linear tree's (`H_{j,s} = g^(v_j 2^s)`) and product
  `k`'s base tree's (`G_{k,s} = g^(u_k 2^(s + lb_k - 1))`).
* `Shape.root_var`, `Shape.root_lin`: the root layers at row `x < count` are `varRoot` and
  `linRoot` of `Shape.row x`, so `Shape.root_ne` turns a row that is not satisfied into two
  different roots (`Dsig.Spine.IntMulExponent.sumRow_sat_iff_roots`); `Shape.root_base`: a base
  tree's root is `Abar_k = g^(u_k a_k 2^(lb_k - 1))`.
* `Plan.cols`, `Plan.tree0`, `Plan.tree1`, `Plan.words`, `Plan.maskWords`: the columns of every
  group, the two batched trees, the segment and the dense mask segment (column `c`'s mask value
  `q_c` is bits `64 d c .. 64 d c + 64 d - 1` of the mask, `d` words, `d` the challenge field's
  width in words: `5` in `GF(2^320)`, `3` in `GF(2^192)`).

The link from `Plan` to `IntMulCo` (`Plan`, `Rows`, `var_leaves`, `base_consts`, `lin_consts`) in
`crates/dsig-slab/src/intmul.rs` is by reading only. The Rust stores leaf `s` of a tree at the
bit-reversed slot of `s` and reverses the leaf point back (`leaf_slot`, `slot_point`); the tables
here put leaf `s` at `s`, which renames the slots and changes no claim.
-/
import Dsig.Spine.IntMulSound.Bits

namespace Dsig.Spine.IntMulSound

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.BinField (sqIter npow npow_add sqIter_eq)
open Dsig.Spine.IntMulExponent (sel leafProd bitsVal leafProd_pow_weight npow_npow HasOrder
  varRoot linRoot varRoot_pow linRoot_pow prodSum_prodBits linSum_linBits prodBits linBits runBit
  bitsVal_runBit sumRow_sat_iff_roots)
open Dsig.Compiler.SlabSum (SumRow ProdTerm LinTerm BitRun wordsVal wordsVal_lt prodsVal linsVal
  order)

/-! ## Depths -/

/-- A tree depth for `x` leaves: `max 1 ⌈log₂ x⌉`. -/
def depth (x : Nat) : Nat := if x ≤ 2 then 1 else Nat.log2 (x - 1) + 1

theorem le_two_pow_depth (x : Nat) : x ≤ 2 ^ depth x := by
  unfold depth
  split
  · omega
  · have := @Nat.lt_log2_self (x - 1)
    omega

theorem depth_pos (x : Nat) : 1 ≤ depth x := by
  unfold depth; split <;> omega

example : depth 528 = 10 ∧ depth 2640 = 12 ∧ depth 1 = 1 ∧ depth 64 = 6 ∧ depth 65 = 7 := by decide

/-! ## Sums and products -/

section Algebra

variable {R : Type} [LawfulCommRing R]

theorem prodTo_add_len (f : Nat → R) (a : Nat) : ∀ k,
    prodTo f (a + k) = mul (prodTo f a) (prodTo (fun i => f (a + i)) k)
  | 0 => (mul_one _).symm
  | k + 1 => by
    show mul (prodTo f (a + k)) (f (a + k)) = mul (prodTo f a) (mul (prodTo _ k) (f (a + k)))
    rw [prodTo_add_len f a k, mul_assoc]

theorem prodTo_blocks (f : Nat → R) (len : Nat → Nat) : ∀ K,
    prodTo f (blockOff len K) = prodTo (fun k => prodTo (fun i => f (blockOff len k + i)) (len k)) K
  | 0 => rfl
  | K + 1 => by
    show prodTo f (blockOff len K + len K) = mul _ _
    rw [prodTo_add_len, prodTo_blocks f len K]

/-- A product whose factors are one from `M` on stops at `M`. -/
theorem prodTo_stop (f : Nat → R) (M : Nat) (hf : ∀ i, M ≤ i → f i = one) :
    ∀ N, M ≤ N → prodTo f N = prodTo f M
  | 0, h => by rw [show M = 0 by omega]
  | N + 1, h => by
    by_cases hM : M = N + 1
    · rw [hM]
    · show mul (prodTo f N) (f N) = _
      rw [hf N (by omega), mul_one, prodTo_stop f M hf N (by omega)]

theorem prodTo_one' : ∀ n, prodTo (fun _ => (one : R)) n = one
  | 0 => rfl
  | n + 1 => by
    show mul (prodTo _ n) one = one
    rw [mul_one, prodTo_one' n]

theorem prodTo_npow (g : R) (e : Nat → Nat) : ∀ K,
    prodTo (fun k => npow g (e k)) K = npow g (blockOff e K)
  | 0 => rfl
  | K + 1 => by
    show mul (prodTo _ K) (npow g (e K)) = npow g (blockOff e K + e K)
    rw [prodTo_npow g e K, npow_add]

theorem leafProd_eq (bit : Nat → Bool) (base : Nat → R) : ∀ n,
    leafProd bit base n = prodTo (fun i => sel (bit i) (base i)) n
  | 0 => rfl
  | n + 1 => by
    show mul (leafProd bit base n) _ = mul (prodTo _ n) _
    rw [leafProd_eq bit base n]

theorem sumTo_ite_eq (F : Nat → R) (k : Nat) : ∀ K, k < K →
    sumTo (fun k' => if k' = k then F k' else zero) K = F k
  | 0, h => absurd h (Nat.not_lt_zero _)
  | K + 1, h => by
    show add (sumTo _ K) (if K = k then F K else zero) = F k
    by_cases hK : K = k
    · subst hK
      rw [ite_eq_left rfl, sumTo_eq_zero _ (fun i hi => ite_eq_right (by omega)), zero_add]
    · rw [ite_eq_right hK, add_zero, sumTo_ite_eq F k K (by omega)]

/-- The runs `a_0, b_0, …, a_{K-1}, b_{K-1}, c_0, …, c_{J-1}`, summed. -/
theorem sumTo_runs (F : Nat → R) (K J : Nat) :
    sumTo F (2 * K + J)
      = add (sumTo (fun k => add (F (2 * k)) (F (2 * k + 1))) K) (sumTo (fun j => F (2 * K + j)) J) := by
  rw [sumTo_add_len, sumTo_double, sumTo_add]

end Algebra

theorem bitsVal_congr {b b' : Nat → Bool} : ∀ n, (∀ s, s < n → b s = b' s) → bitsVal b n = bitsVal b' n
  | 0, _ => rfl
  | n + 1, h => by
    show bitsVal b n + _ = bitsVal b' n + _
    rw [bitsVal_congr n (fun s hs => h s (by omega)), h n (by omega)]

theorem wordsVal_append (w : Nat → BitVec 64) : ∀ (l : List Nat) (i : Nat),
    wordsVal w (l ++ [i]) = wordsVal w l + 2 ^ (64 * l.length) * (w i).toNat
  | [], i => by simp [wordsVal]
  | j :: l, i => by
    simp only [List.cons_append, Dsig.Compiler.SlabSum.wordsVal_cons, wordsVal_append w l i,
      List.length_cons]
    rw [Nat.mul_succ, Nat.pow_add, Nat.mul_add, Nat.add_assoc, ← Nat.mul_assoc (2 ^ 64),
      Nat.mul_comm (2 ^ 64) (2 ^ (64 * l.length))]

/-- Bit `s` of the value of the words `f 0, …, f (W - 1)` is bit `s % 64` of word `f (s / 64)`. -/
theorem testBit_wordsVal (w : Nat → BitVec 64) (f : Nat → Nat) : ∀ W s, s < 64 * W →
    (wordsVal w ((List.range W).map f)).testBit s = (w (f (s / 64))).toNat.testBit (s % 64)
  | 0, s, h => absurd h (by omega)
  | W + 1, s, h => by
    have hlt := wordsVal_lt w ((List.range W).map f)
    rw [List.length_map, List.length_range] at hlt
    rw [List.range_succ, List.map_append, List.map_singleton, wordsVal_append, List.length_map,
      List.length_range, Nat.add_comm, Nat.testBit_two_pow_mul_add _ hlt]
    split
    · next hs => exact testBit_wordsVal w f W s hs
    · next hs =>
      have e1 : s / 64 = W := by omega
      have e2 : s % 64 = s - 64 * W := by omega
      rw [e1, e2]


/-! ## A row group -/

/-- One row group of an instance: `count` rows, the product terms `(u_k, la_k, lb_k)`, the linear
terms `(v_j, lc_j)` and the reads: word `u` of run `ρ` in row `x` is the segment's word
`rd ρ x u`. -/
structure Shape where
  count : Nat
  prods : List (Nat × Nat × Nat)
  lins : List (Nat × Nat)
  rd : Nat → Nat → Nat → Nat

instance : Inhabited Shape := ⟨⟨0, [], [], fun _ _ _ => 0⟩⟩

namespace Shape

variable (S : Shape)

def K : Nat := S.prods.length
def J : Nat := S.lins.length
def u (k : Nat) : Nat := (S.prods.getD k (0, 0, 0)).1
def la (k : Nat) : Nat := (S.prods.getD k (0, 0, 0)).2.1
def lb (k : Nat) : Nat := (S.prods.getD k (0, 0, 0)).2.2
def v (j : Nat) : Nat := (S.lins.getD j (0, 0)).1
def lc (j : Nat) : Nat := (S.lins.getD j (0, 0)).2

/-- The bit width of run `ρ`. -/
def bits (ρ : Nat) : Nat :=
  if ρ < 2 * S.K then (if ρ % 2 = 0 then S.la (ρ / 2) else S.lb (ρ / 2)) else S.lc (ρ - 2 * S.K)

/-- The words of run `ρ`: `bits.div_ceil(64)`. -/
def W (ρ : Nat) : Nat := (S.bits ρ + 63) / 64

def M : Nat := 2 * S.K + S.J

/-- The variable-base tree's column count `Σ_k lb_k`. -/
def LB : Nat := blockOff S.lb S.K

/-- The linear tree's leaf count `Σ_j lc_j`. -/
def LC : Nat := blockOff S.lc S.J

/-- The depths of the group's variable-base tree, its linear tree and product `k`'s base tree. -/
def kb : Nat := depth S.LB
def kc : Nat := depth S.LC
def ka (k : Nat) : Nat := depth (S.la k)

theorem LB_le : S.LB ≤ 2 ^ S.kb := le_two_pow_depth _
theorem LC_le : S.LC ≤ 2 ^ S.kc := le_two_pow_depth _
theorem la_le (k : Nat) : S.la k ≤ 2 ^ S.ka k := le_two_pow_depth _

/-- The rows fit `2^n` and the reads are words of a segment of `2^m` words. -/
def OK (n m : Nat) : Prop :=
  S.count ≤ 2 ^ n ∧ ∀ ρ, ρ < S.M → ∀ x, x < S.count → ∀ w, w < S.W ρ → S.rd ρ x w < 2 ^ m

theorem bits_a (k : Nat) (hk : k < S.K) : S.bits (2 * k) = S.la k := by
  unfold bits; rw [ite_eq_left (by omega), ite_eq_left (by omega), show 2 * k / 2 = k by omega]

theorem bits_b (k : Nat) (hk : k < S.K) : S.bits (2 * k + 1) = S.lb k := by
  unfold bits; rw [ite_eq_left (by omega), ite_eq_right (by omega), show (2 * k + 1) / 2 = k by omega]

theorem bits_c (j : Nat) : S.bits (2 * S.K + j) = S.lc j := by
  unfold bits; rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

theorem bits_le (ρ : Nat) : S.bits ρ ≤ 64 * S.W ρ := by unfold W; omega

/-! ### The committed words -/

/-- Bit `β` of word `w` of the committed segment. -/
def wbit (seg : Nat → BitVec 64) (w β : Nat) : Bool := (seg w).toNat.testBit β

/-- Bit `s` of run `ρ` in row `x`; a padding row reads nothing. -/
def rb (seg : Nat → BitVec 64) (ρ s x : Nat) : Bool :=
  decide (x < S.count) && wbit seg (S.rd ρ x (s / 64)) (s % 64)

/-- The value of run `ρ` in row `x`. -/
def runVal (seg : Nat → BitVec 64) (ρ x : Nat) : Nat := bitsVal (fun s => S.rb seg ρ s x) (S.bits ρ)

/-- The words of run `ρ` in row `x`, as `Dsig.Compiler.SlabSum.BitRun`. -/
def run (ρ x : Nat) : BitRun := ⟨(List.range (S.W ρ)).map (S.rd ρ x), S.bits ρ⟩

/-- Row `x` as the sum row it means. -/
def row (x : Nat) : SumRow :=
  ⟨(List.range S.K).map (fun k => ⟨S.u k, S.run (2 * k) x, S.run (2 * k + 1) x⟩),
    (List.range S.J).map (fun j => ⟨S.v j, S.run (2 * S.K + j) x⟩)⟩

theorem runVal_eq (seg : Nat → BitVec 64) (ρ x : Nat) (hx : x < S.count) :
    S.runVal seg ρ x = (S.run ρ x).val seg := by
  rw [← bitsVal_runBit]
  apply bitsVal_congr
  intro s hs
  have hW := S.bits_le ρ
  show (decide (x < S.count) && _) = (wordsVal seg ((List.range (S.W ρ)).map (S.rd ρ x))).testBit s
  rw [testBit_wordsVal seg _ _ s (by omega), decide_eq_true hx, Bool.true_and]
  rfl

end Shape

theorem prodsVal_append (w : Nat → BitVec 64) : ∀ (l₁ l₂ : List ProdTerm),
    prodsVal w (l₁ ++ l₂) = prodsVal w l₁ + prodsVal w l₂
  | [], _ => by simp
  | t :: l, l₂ => by
    simp only [List.cons_append, Dsig.Compiler.SlabSum.prodsVal_cons, prodsVal_append w l l₂]
    omega

theorem linsVal_append (w : Nat → BitVec 64) : ∀ (l₁ l₂ : List LinTerm),
    linsVal w (l₁ ++ l₂) = linsVal w l₁ + linsVal w l₂
  | [], _ => by simp
  | t :: l, l₂ => by
    simp only [List.cons_append, Dsig.Compiler.SlabSum.linsVal_cons, linsVal_append w l l₂]
    omega

namespace Shape

variable (S : Shape)

theorem prodsVal_row (seg : Nat → BitVec 64) (x : Nat) (hx : x < S.count) :
    prodsVal seg (S.row x).prods
      = blockOff (fun k => S.u k * (S.runVal seg (2 * k) x * S.runVal seg (2 * k + 1) x)) S.K := by
  show prodsVal seg ((List.range S.K).map _) = _
  generalize S.K = K
  induction K with
  | zero => rfl
  | succ K ih =>
    rw [List.range_succ, List.map_append, prodsVal_append, ih, List.map_singleton,
      Dsig.Compiler.SlabSum.prodsVal_cons, Dsig.Compiler.SlabSum.prodsVal_nil, Nat.add_zero]
    show _ = _ + S.u K * (S.runVal seg (2 * K) x * S.runVal seg (2 * K + 1) x)
    rw [S.runVal_eq seg _ x hx, S.runVal_eq seg _ x hx]

theorem linsVal_row (seg : Nat → BitVec 64) (x : Nat) (hx : x < S.count) :
    linsVal seg (S.row x).lins = blockOff (fun j => S.v j * S.runVal seg (2 * S.K + j) x) S.J := by
  show linsVal seg ((List.range S.J).map _) = _
  generalize S.J = J
  induction J with
  | zero => rfl
  | succ J ih =>
    rw [List.range_succ, List.map_append, linsVal_append, ih, List.map_singleton,
      Dsig.Compiler.SlabSum.linsVal_cons, Dsig.Compiler.SlabSum.linsVal_nil, Nat.add_zero]
    show _ = _ + S.v J * S.runVal seg (2 * S.K + J) x
    rw [S.runVal_eq seg _ x hx]

/-! ### The group's tables -/

/-- The product of column `i` of the variable-base tree. -/
def kcol (i : Nat) : Nat := (blockOf S.lb S.K i).1

/-- The bit of column `i` within its product's `b`. -/
def icol (i : Nat) : Nat := (blockOf S.lb S.K i).2

/-- Column `i`'s twist `j_i = lb_k - 1 - i'`. -/
def jcol (i : Nat) : Nat := S.lb (S.kcol i) - 1 - S.icol i

/-- The run and bit of leaf `col` of the linear tree. -/
def jlin (col : Nat) : Nat := (blockOf S.lc S.J col).1
def slin (col : Nat) : Nat := (blockOf S.lc S.J col).2

section Tables

variable {R : Type} [LawfulIntegralDomain R]

/-- Bit `s` of run `ρ` over the rows, as field elements. -/
def bitTab (seg : Nat → BitVec 64) (ρ s : Nat) : Nat → R := fun x => bitVal (S.rb seg ρ s x)

/-- Variable-base column `i`: the bit `b_k[x, i']` and the base `g^(u_k a_k[x] 2^i')`. -/
def vbit (seg : Nat → BitVec 64) (i x : Nat) : Bool := S.rb seg (2 * S.kcol i + 1) (S.icol i) x

def vbase (seg : Nat → BitVec 64) (g : R) (i x : Nat) : R :=
  npow g (S.u (S.kcol i) * S.runVal seg (2 * S.kcol i) x * 2 ^ S.icol i)

/-- The product base `Abar_k = g^(u_k a_k 2^(lb_k - 1))`. -/
def abar (seg : Nat → BitVec 64) (g : R) (k x : Nat) : R :=
  npow g (S.u k * S.runVal seg (2 * k) x * 2 ^ (S.lb k - 1))

/-- The variable-base tree's leaf table on `n + kb` variables. -/
def varLeaf (seg : Nat → BitVec 64) (g : R) (n : Nat) : Nat → R := fun y =>
  if y / 2 ^ n < S.LB then sel (S.vbit seg (y / 2 ^ n) (y % 2 ^ n)) (S.vbase seg g (y / 2 ^ n) (y % 2 ^ n))
  else one

/-- The linear tree's leaves: column `leaf_j + s` (`s < lc_j`) has the bit `c_j[x, s]` and the
constant `H_{j,s} = g^(v_j 2^s)`; the columns past `LC` are ones. -/
def lin (seg : Nat → BitVec 64) (g : R) : SelCols R where
  w := S.kc
  present col := decide (col < S.LC)
  bit col x := S.rb seg (2 * S.K + S.jlin col) (S.slin col) x
  G col := npow g (S.v (S.jlin col) * 2 ^ S.slin col)

/-- Product `k`'s base tree's leaves: slot `s < la_k` has the bit `a_k[x, s]` and the constant
`G_{k,s} = g^(u_k 2^(s + lb_k - 1))`; the slots past `la_k` are ones. -/
def base (seg : Nat → BitVec 64) (g : R) (k : Nat) : SelCols R where
  w := S.ka k
  present s := decide (s < S.la k)
  bit s x := S.rb seg (2 * k) s x
  G s := npow g (S.u k * 2 ^ (s + (S.lb k - 1)))

/-- Step 6's coefficient of bit `s` of `a_k`: `eq(ρ_a, s) (G_{k,s} + 1)`. -/
def coefA (g : R) (ρa : List R) (k s : Nat) : R :=
  if s < S.la k then mul (eqTab ρa s) (add (npow g (S.u k * 2 ^ (s + (S.lb k - 1)))) one)
  else zero

/-- Step 6's coefficient of bit `s` of `c_j`: `eq(ρ_c, leaf_j + s) (H_{j,s} + 1)`. -/
def coefC (g : R) (ρc : List R) (j s : Nat) : R :=
  if s < S.lc j then mul (eqTab ρc (blockOff S.lc j + s)) (add (npow g (S.v j * 2 ^ s)) one)
  else zero

theorem vbase_ok (seg : Nat → BitVec 64) (g : R) (i : Nat) (hi : i < S.LB) (x : Nat) :
    S.kcol i < S.K ∧ sqIter (S.vbase seg g i x) (S.jcol i) = S.abar seg g (S.kcol i) x := by
  obtain ⟨hk, hi'⟩ := blockOf_lt S.lb S.K i hi
  refine ⟨hk, ?_⟩
  show sqIter (npow g (S.u (S.kcol i) * S.runVal seg (2 * S.kcol i) x * 2 ^ S.icol i)) (S.jcol i)
    = npow g (S.u (S.kcol i) * S.runVal seg (2 * S.kcol i) x * 2 ^ (S.lb (S.kcol i) - 1))
  have hi'' : S.icol i < S.lb (S.kcol i) := hi'
  rw [sqIter_eq, npow_npow, Nat.mul_assoc, ← Nat.pow_add]
  unfold jcol
  congr 3
  omega

/-! ### Root layers -/

theorem root_var (seg : Nat → BitVec 64) (g : R) (n x : Nat) (hx : x < 2 ^ n) :
    lay (S.varLeaf seg g n) n S.kb x
      = npow g (blockOff (fun k => S.u k * (S.runVal seg (2 * k) x * S.runVal seg (2 * k + 1) x)) S.K) := by
  rw [lay_prod]
  have e : ∀ c, S.varLeaf seg g n (x + 2 ^ n * c)
      = if c < S.LB then sel (S.vbit seg c x) (S.vbase seg g c x) else one := by
    intro c
    have e1 : (x + 2 ^ n * c) / 2 ^ n = c := by
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hx, Nat.zero_add]
    have e2 : (x + 2 ^ n * c) % 2 ^ n = x := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    simp only [varLeaf, e1, e2]
  rw [prodTo_congr _ fun c _ => e c, prodTo_stop _ S.LB (fun c hc => ite_eq_right (by omega)) _ S.LB_le,
    prodTo_congr _ fun c hc => ite_eq_left hc]
  unfold LB
  rw [prodTo_blocks, ← prodTo_npow]
  apply prodTo_congr
  intro k hk
  rw [show S.runVal seg (2 * k + 1) x = bitsVal (fun i => S.rb seg (2 * k + 1) i x) (S.lb k) by
      unfold runVal; rw [S.bits_b k hk], ← Nat.mul_assoc, ← leafProd_pow_weight, leafProd_eq]
  apply prodTo_congr
  intro i hi
  have hb : blockOf S.lb S.K (blockOff S.lb k + i) = (k, i) := blockOf_off S.lb S.K k i hk hi
  simp only [vbit, vbase, kcol, icol, hb]

theorem root_lin (seg : Nat → BitVec 64) (g : R) (n x : Nat) (hx : x < 2 ^ n) :
    lay ((S.lin seg g).leaf n) n S.kc x
      = npow g (blockOff (fun j => S.v j * S.runVal seg (2 * S.K + j) x) S.J) := by
  rw [lay_prod]
  have e : ∀ col, (S.lin seg g).leaf n (x + 2 ^ n * col)
      = if col < S.LC then sel (S.rb seg (2 * S.K + S.jlin col) (S.slin col) x)
          (npow g (S.v (S.jlin col) * 2 ^ S.slin col)) else one := by
    intro col
    have e1 : (x + 2 ^ n * col) / 2 ^ n = col := by
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hx, Nat.zero_add]
    have e2 : (x + 2 ^ n * col) % 2 ^ n = x := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    simp only [SelCols.leaf, lin, e1, e2, decide_eq_true_eq]
  rw [prodTo_congr _ fun c _ => e c, prodTo_stop _ S.LC (fun c hc => ite_eq_right (by omega)) _ S.LC_le,
    prodTo_congr _ fun c hc => ite_eq_left hc]
  unfold LC
  rw [prodTo_blocks, ← prodTo_npow]
  apply prodTo_congr
  intro j hj
  rw [show S.runVal seg (2 * S.K + j) x = bitsVal (fun s => S.rb seg (2 * S.K + j) s x) (S.lc j) by
      unfold runVal; rw [S.bits_c j], ← leafProd_pow_weight, leafProd_eq]
  apply prodTo_congr
  intro s hs
  have hb : blockOf S.lc S.J (blockOff S.lc j + s) = (j, s) := blockOf_off S.lc S.J j s hj hs
  simp only [jlin, slin, hb]

/-- **A base tree's root.** The root layer of product `k`'s base tree is `Abar_k`. -/
theorem root_base (seg : Nat → BitVec 64) (g : R) (n k x : Nat) (hk : k < S.K) (hx : x < 2 ^ n) :
    lay ((S.base seg g k).leaf n) n (S.ka k) x = S.abar seg g k x := by
  rw [lay_prod]
  have e : ∀ s, (S.base seg g k).leaf n (x + 2 ^ n * s)
      = if s < S.la k then sel (S.rb seg (2 * k) s x) (npow g (S.u k * 2 ^ (s + (S.lb k - 1))))
        else one := by
    intro s
    have e1 : (x + 2 ^ n * s) / 2 ^ n = s := by
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hx, Nat.zero_add]
    have e2 : (x + 2 ^ n * s) % 2 ^ n = x := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    simp only [SelCols.leaf, base, e1, e2, decide_eq_true_eq]
  rw [prodTo_congr _ fun s _ => e s, prodTo_stop _ (S.la k) (fun s hs => ite_eq_right (by omega)) _ (S.la_le k),
    prodTo_congr _ fun s hs => ite_eq_left hs]
  show _ = npow g (S.u k * S.runVal seg (2 * k) x * 2 ^ (S.lb k - 1))
  rw [show S.runVal seg (2 * k) x = bitsVal (fun s => S.rb seg (2 * k) s x) (S.la k) by
      unfold runVal; rw [S.bits_a k hk], Nat.mul_right_comm, ← leafProd_pow_weight, leafProd_eq]
  apply prodTo_congr
  intro s _
  rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm (S.lb k - 1) s]

/-- **A row that is not satisfied has two different roots.** At row `x < count` the
variable-base root and the linear root are `varRoot` and `linRoot` of `Shape.row x`; for a
generator of order `2^bits - 1` they differ exactly when the row does not hold in the field of
`bits` bits. -/
theorem root_ne (seg : Nat → BitVec 64) {g : R} {bits : Nat} (hb : 0 < bits) (hord : HasOrder g (order bits))
    (n : Nat) (hn : S.count ≤ 2 ^ n) (x : Nat) (hx : x < S.count) (hbad : ¬ (S.row x).Sat bits seg) :
    lay (S.varLeaf seg g n) n S.kb x ≠ lay ((S.lin seg g).leaf n) n S.kc x := by
  have hxn : x < 2 ^ n := Nat.lt_of_lt_of_le hx hn
  rw [S.root_var seg g n x hxn, S.root_lin seg g n x hxn, ← S.prodsVal_row seg x hx,
    ← S.linsVal_row seg x hx, ← prodSum_prodBits, ← linSum_linBits, ← varRoot_pow, ← linRoot_pow]
  exact fun h => hbad ((sumRow_sat_iff_roots hb hord (S.row x) seg).1 h)

/-! ### The leaf claims as sums over the runs' bits -/

theorem base_leaf_mle (h2 : Char2 R) (seg : Nat → BitVec 64) (g : R) (n k : Nat) (hk : k < S.K)
    (r3 ρa : List R) (h3 : r3.length = n) (hρ : ρa.length = S.ka k) :
    add (mle ((S.base seg g k).leaf n) (r3 ++ ρa)) one
      = sumTo (fun s => mul (S.coefA g ρa k s) (mle (S.bitTab seg (2 * k) s) r3))
          (64 * S.W (2 * k)) := by
  rw [selLeaf_mle h2 _ n r3 ρa h3 hρ, add_comm, add_cancel_left_char2 h2]
  unfold SelCols.rebuild
  have hW : S.la k ≤ 64 * S.W (2 * k) := by
    have := S.bits_le (2 * k)
    rwa [S.bits_a k hk] at this
  show sumTo _ (2 ^ S.ka k) = _
  rw [sumTo_stop _ (S.la k) (fun s hs => ite_eq_right (by simp [base]; omega)) _ (S.la_le k),
    sumTo_stop (fun s => mul (S.coefA g ρa k s) _) (S.la k) (fun s hs => by
      show mul (S.coefA g ρa k s) _ = zero
      rw [coefA, ite_eq_right (by omega), LawfulCommRing.zero_mul]) _ hW]
  apply sumTo_congr
  intro s hs
  simp only [base, decide_eq_true_eq, ite_eq_left hs, coefA]
  exact (mul_assoc _ _ _).symm

theorem lin_leaf_mle (h2 : Char2 R) (seg : Nat → BitVec 64) (g : R) (n : Nat)
    (r4 ρc : List R) (h4 : r4.length = n) (hρ : ρc.length = S.kc) :
    add (mle ((S.lin seg g).leaf n) (r4 ++ ρc)) one
      = sumTo (fun j => sumTo (fun s => mul (S.coefC g ρc j s)
          (mle (S.bitTab seg (2 * S.K + j) s) r4)) (64 * S.W (2 * S.K + j))) S.J := by
  rw [selLeaf_mle h2 _ n r4 ρc h4 hρ, add_comm, add_cancel_left_char2 h2]
  unfold SelCols.rebuild
  have hf : ∀ j s, j < S.J → s < S.lc j →
      (if (S.lin seg g).present (blockOff S.lc j + s) then mul (eqTab ρc (blockOff S.lc j + s))
        (mul (add ((S.lin seg g).G (blockOff S.lc j + s)) one)
          (mle ((S.lin seg g).bitTab (blockOff S.lc j + s)) r4)) else zero)
      = mul (S.coefC g ρc j s) (mle (S.bitTab seg (2 * S.K + j) s) r4) := by
    intro j s hj hs
    have hb : blockOf S.lc S.J (blockOff S.lc j + s) = (j, s) := blockOf_off S.lc S.J j s hj hs
    have hlt : blockOff S.lc j + s < S.LC := blockOff_lt S.lc hj hs
    have et : (S.lin seg g).bitTab (blockOff S.lc j + s) = S.bitTab seg (2 * S.K + j) s := by
      funext x
      simp only [SelCols.bitTab, lin, jlin, slin, hb, bitTab]
    rw [et]
    simp only [lin, jlin, slin, hb, decide_eq_true_eq]
    rw [ite_eq_left hlt, coefC, ite_eq_left hs]
    exact (mul_assoc _ _ _).symm
  show sumTo _ (2 ^ S.kc) = _
  rw [sumTo_stop _ S.LC (fun col hc => ite_eq_right (by
      show ¬ (decide (col < S.LC) = true)
      simp only [decide_eq_true_eq]
      omega)) _ S.LC_le]
  unfold LC
  rw [sumTo_blocks]
  apply sumTo_congr
  intro j hj
  have hW : S.lc j ≤ 64 * S.W (2 * S.K + j) := by
    have := S.bits_le (2 * S.K + j)
    rwa [S.bits_c j] at this
  rw [sumTo_stop (fun s => mul (S.coefC g ρc j s) _) (S.lc j) (fun s hs => by
      show mul (S.coefC g ρc j s) _ = zero
      rw [coefC, ite_eq_right (by omega), LawfulCommRing.zero_mul]) _ hW]
  exact sumTo_congr _ fun s hs => hf j s hj hs

end Tables

end Shape

/-! ## The plan: the row groups of one instance -/

/-- What `IntMulCo::new` fixes in public for one instance: `2^n` row slots, a segment of `2^m`
words, the challenge field's width `d` in 64-bit words (a column's mask is one field element of
`64 d` bits), and the row groups in the caller's order. -/
structure Plan where
  n : Nat
  m : Nat
  d : Nat
  groups : List Shape

namespace Plan

variable (P : Plan)

/-- The number of row groups. -/
def G : Nat := P.groups.length

/-- Row group `g`. -/
def grp (g : Nat) : Shape := P.groups.getD g default

def Kg (g : Nat) : Nat := (P.grp g).K
def LBg (g : Nat) : Nat := (P.grp g).LB
def Mg (g : Nat) : Nat := (P.grp g).M

/-- The products, columns and segment runs over all groups. -/
def K : Nat := blockOff P.Kg P.G
def LB : Nat := blockOff P.LBg P.G
def Mseg : Nat := blockOff P.Mg P.G

/-- Where group `g`'s products, columns and runs start. -/
def kOff (g : Nat) : Nat := blockOff P.Kg g
def cOff (g : Nat) : Nat := blockOff P.LBg g
def rOff (g : Nat) : Nat := blockOff P.Mg g

/-- The group of a global product, column or run, and its index in the group. -/
def prodOf (k : Nat) : Nat × Nat := blockOf P.Kg P.G k
def colOf (c : Nat) : Nat × Nat := blockOf P.LBg P.G c
def runOf (ρ : Nat) : Nat × Nat := blockOf P.Mg P.G ρ

/-- `γ`'s length and the mask segment's word variables. -/
def kb : Nat := depth P.LB
def mm : Nat := depth (P.d * P.LB)

/-- Group `g`'s variable-base tree depth. -/
def kbg (g : Nat) : Nat := (P.grp g).kb

/-- The shape check of `IntMulCo::new`: every group's rows fit `2^n` and its reads are words of
the segment. Decidable for a concrete plan (`plan_ok_example`). -/
def OK : Prop := ∀ g, g < P.G → (P.grp g).OK P.n P.m

/-- The twist of global column `c`. -/
def jcol (c : Nat) : Nat := (P.grp (P.colOf c).1).jcol (P.colOf c).2

section Tables

variable {R : Type} [LawfulIntegralDomain R]

/-- The variable-base leaf columns of every group: global column `c` is column `i` of group `g`
for `(g, i) = colOf c`; its product is the global product `kOff g + kcol i`. -/
def cols (seg : Nat → BitVec 64) (gen : R) : Cols R where
  K := P.K
  G := P.G
  len := P.LBg
  kc c := P.kOff (P.colOf c).1 + (P.grp (P.colOf c).1).kcol (P.colOf c).2
  jc := P.jcol
  bits c x := (P.grp (P.colOf c).1).vbit seg (P.colOf c).2 x
  base c x := (P.grp (P.colOf c).1).vbase seg gen (P.colOf c).2 x
  abar k x := (P.grp (P.prodOf k).1).abar seg gen (P.prodOf k).2 x

theorem cols_ok (seg : Nat → BitVec 64) (gen : R) : (P.cols seg gen).OK := by
  intro c hc
  obtain ⟨hg, hi⟩ := blockOf_lt P.LBg P.G c hc
  have hk := ((P.grp (P.colOf c).1).vbase_ok seg gen (P.colOf c).2 hi 0).1
  have hsq := fun x => ((P.grp (P.colOf c).1).vbase_ok seg gen (P.colOf c).2 hi x).2
  refine ⟨blockOff_lt P.Kg hg hk, fun x => ?_⟩
  show sqIter ((P.grp (P.colOf c).1).vbase seg gen (P.colOf c).2 x) (P.jcol c)
    = (P.grp (P.prodOf (P.kOff (P.colOf c).1 + (P.grp (P.colOf c).1).kcol (P.colOf c).2)).1).abar seg gen
      (P.prodOf (P.kOff (P.colOf c).1 + (P.grp (P.colOf c).1).kcol (P.colOf c).2)).2 x
  have hp : P.prodOf (P.kOff (P.colOf c).1 + (P.grp (P.colOf c).1).kcol (P.colOf c).2)
      = ((P.colOf c).1, (P.grp (P.colOf c).1).kcol (P.colOf c).2) :=
    blockOf_off P.Kg P.G _ _ hg hk
  rw [hp]
  exact hsq x

/-- Group `g`'s leaf table in `cols` is the group's own variable-base leaf table. -/
theorem cols_leaf (seg : Nat → BitVec 64) (gen : R) (g : Nat) (hg : g < P.G) :
    (P.cols seg gen).leaf P.n g = (P.grp g).varLeaf seg gen P.n := by
  funext y
  simp only [Cols.leaf, Shape.varLeaf, show (P.cols seg gen).len g = (P.grp g).LB from rfl]
  by_cases hy : y / 2 ^ P.n < (P.grp g).LB
  · have hb : P.colOf (blockOff P.LBg g + y / 2 ^ P.n) = (g, y / 2 ^ P.n) :=
      blockOf_off P.LBg P.G g _ hg hy
    simp only [hy, ite_true, Cols.col, Cols.off, cols, hb]
  · simp only [hy, ite_false]

/-- The first batched tree GKR's depths: group `g`'s variable-base tree is tree `2 g`, its linear
tree `2 g + 1`. -/
def d0 (t : Nat) : Nat := if t % 2 = 0 then (P.grp (t / 2)).kb else (P.grp (t / 2)).kc
def D0 : Nat := maxDepth P.d0 (2 * P.G)

/-- The first batched tree GKR: the variable-base and linear trees of every group. -/
def tree0 (seg : Nat → BitVec 64) (gen : R) : Trees R where
  n := P.n
  T := 2 * P.G
  L t := if t % 2 = 0 then (P.cols seg gen).leaf P.n (t / 2) else ((P.grp (t / 2)).lin seg gen).leaf P.n
  d := P.d0

/-- The second batched tree GKR's depths: the base tree of global product `k`. -/
def d1 (k : Nat) : Nat := (P.grp (P.prodOf k).1).ka (P.prodOf k).2
def D1 : Nat := maxDepth P.d1 P.K

/-- The second batched tree GKR: the base trees of every product. -/
def tree1 (seg : Nat → BitVec 64) (gen : R) : Trees R where
  n := P.n
  T := P.K
  L k := ((P.grp (P.prodOf k).1).base seg gen (P.prodOf k).2).leaf P.n
  d := P.d1

end Tables

/-- The committed segment as the bit batching and the gather read it: global run `ρ` is run `r`
of group `g` for `(g, r) = runOf ρ`. -/
def words (seg : Nat → BitVec 64) : Words where
  n := P.n
  m := P.m
  M := P.Mseg
  count ρ := (P.grp (P.runOf ρ).1).count
  W ρ := (P.grp (P.runOf ρ).1).W (P.runOf ρ).2
  rd ρ := (P.grp (P.runOf ρ).1).rd (P.runOf ρ).2
  wbit := Shape.wbit seg

theorem words_ok (hP : P.OK) (seg : Nat → BitVec 64) : (P.words seg).OK := by
  intro ρ hρ
  obtain ⟨hg, hr⟩ := blockOf_lt P.Mg P.G ρ hρ
  obtain ⟨hc, hrd⟩ := hP _ hg
  exact ⟨hc, fun x u hx hu => hrd _ hr x hx u hu⟩

/-- The committed mask segment: `2^mm` words, mask bit `y` the bit `y % 64` of word `y / 64`.
Column `c`'s mask is its `d` words `d c .. d c + d - 1`, read by two runs of one row and no row
variables: run `2 c` (its part of the mask claim `A_g`) and run `2 c + 1` (its part of `C`). -/
def maskWords (mbit : Nat → Bool) : Words where
  n := 0
  m := P.mm
  M := 2 * P.LB
  count _ := 1
  W _ := P.d
  rd ρ _ u := P.d * (ρ / 2) + u
  wbit w β := mbit (64 * w + β)

theorem maskWords_ok (mbit : Nat → Bool) : (P.maskWords mbit).OK := by
  intro ρ hρ
  have h5 := le_two_pow_depth (P.d * P.LB)
  refine ⟨by show 1 ≤ 2 ^ 0; omega, fun x u _ hu => ?_⟩
  have hu' : u < P.d := hu
  have hρ' : ρ / 2 + 1 ≤ P.LB := by have : ρ < 2 * P.LB := hρ; omega
  have hle : P.d * (ρ / 2 + 1) ≤ P.d * P.LB := Nat.mul_le_mul_left _ hρ'
  rw [Nat.mul_succ] at hle
  show P.d * (ρ / 2) + u < 2 ^ P.mm
  unfold mm
  omega

/-- Column `c`'s mask value `q_c = Σ_{t < 64 d} bit_(64 d c + t) basis_t`. -/
def maskQ {R : Type} [LawfulCommRing R] (basis : Nat → R) (mbit : Nat → Bool) (c : Nat) : R :=
  sumTo (fun t => mul (bitVal (mbit (64 * (P.d * c) + t))) (basis t)) (64 * P.d)

end Plan

/-- The shape check holds of a concrete plan: two groups of one `64 × 64 → 128` product each,
four and two rows, the three runs of a row in consecutive words. -/
example : Plan.OK ⟨2, 5, 5, [⟨4, [(1, 64, 64)], [(1, 128)], fun ρ x w => 4 * x + ρ + w⟩,
    ⟨2, [(3, 64, 64)], [(3, 128)], fun ρ x w => 16 + 4 * x + ρ + w⟩]⟩ := by
  unfold Plan.OK Shape.OK
  decide

end Dsig.Spine.IntMulSound
