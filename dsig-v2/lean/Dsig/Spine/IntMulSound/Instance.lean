/-
# `Dsig.Spine.IntMulSound.Instance` — the multiplier's tables from the rows of a shape

A `Plan` is what `IntMulCo::new` fixes in public: the shape (`K` product terms `(u_k, la_k, lb_k)`
and `J` linear terms `(v_j, lc_j)`), the row count, the tree depths and the reads
`rd ρ x u` (the segment word of word `u` of run `ρ` in row `x`; runs in the order of
`Plan::runs`: `a_0, b_0, a_1, b_1, …, c_0, c_1, …`). From a `Plan`, the committed words `seg`
and a generator `g`, this file builds the tables the steps of `Dsig.Spine.IntMulSound.Steps` and
`Dsig.Spine.IntMulSound.Bits` take, and proves what the composition needs of them:

* `Plan.row x`: row `x` as a `Dsig.Compiler.SlabSum.SumRow` over the committed words.
* `Plan.cols`: the variable-base tree's columns, column `c = col_k + i` the leaf
  `sel(b_k[x, i], g^(u_k a_k[x] 2^i))`; `Plan.cols_ok`: they square to the product base
  `Abar_k = g^(u_k a_k 2^(lb_k - 1))`.
* `Plan.forest`, `Plan.lin`: the base forest's leaves (column `k + 2^κ s`, constant
  `G_{k,s} = g^(u_k 2^(s + lb_k - 1))`) and the linear tree's (column `leaf_j + s`, constant
  `H_{j,s} = g^(v_j 2^s)`).
* `Plan.root_var`, `Plan.root_lin`: the root layers of the variable-base and linear trees at row
  `x < count` are `varRoot` and `linRoot` of `Plan.row x`, so `Plan.root_ne` turns a row that is
  not satisfied into two different roots (`Dsig.Spine.IntMulExponent.sumRow_sat_iff_roots`).
* `Plan.root_forest`: the forest's root layer is `Abar_k` on trees `k < K` and one on the padding
  trees (the hypothesis of `forestBatch_sound`).
* `Plan.forest_leaf_mle`, `Plan.lin_leaf_mle`, `Plan.bSum_eq`: the leaf claims `L_A`, `L_C` and
  the Frobenius step's `B_k` are sums over the runs' bits with the coefficients of protocol
  step 7 (`coefA`, `coefC`, `coefB`), against the bit tables of `Plan.words`.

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

/-! ## Blocks of columns -/

/-- `Σ_{k < K} len k`: where block `K` starts. -/
def blockOff (len : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => blockOff len k + len k

theorem blockOff_mono (len : Nat → Nat) {a b : Nat} (h : a ≤ b) : blockOff len a ≤ blockOff len b := by
  induction b with
  | zero => rw [Nat.le_zero.1 h]; exact Nat.le_refl _
  | succ b ih =>
    rcases Nat.lt_or_eq_of_le h with h' | h'
    · have := ih (by omega)
      show _ ≤ blockOff len b + len b
      omega
    · rw [h']; exact Nat.le_refl _

/-- The block of index `c` among the first `K` blocks and its place in the block. -/
def blockOf (len : Nat → Nat) : Nat → Nat → Nat × Nat
  | 0, c => (0, c)
  | K + 1, c => if c < blockOff len K then blockOf len K c else (K, c - blockOff len K)

theorem blockOf_off (len : Nat → Nat) : ∀ K k i, k < K → i < len k →
    blockOf len K (blockOff len k + i) = (k, i)
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | K + 1, k, i, hk, hi => by
    show (if blockOff len k + i < blockOff len K then blockOf len K (blockOff len k + i)
      else (K, blockOff len k + i - blockOff len K)) = (k, i)
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hk' | hk'
    · have h1 : blockOff len (k + 1) ≤ blockOff len K := blockOff_mono len hk'
      have h1' : blockOff len k + len k ≤ blockOff len K := h1
      rw [ite_eq_left (by omega)]
      exact blockOf_off len K k i hk' hi
    · subst hk'
      rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

theorem blockOf_lt (len : Nat → Nat) : ∀ K c, c < blockOff len K →
    (blockOf len K c).1 < K ∧ (blockOf len K c).2 < len (blockOf len K c).1
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | K + 1, c, h => by
    have h' : c < blockOff len K + len K := h
    unfold blockOf
    split
    · next hc =>
      obtain ⟨a, b⟩ := blockOf_lt len K c hc
      exact ⟨by omega, b⟩
    · next hc => exact ⟨Nat.lt_succ_self K, by show c - blockOff len K < len K; omega⟩

section Algebra

variable {R : Type} [LawfulCommRing R]

theorem sumTo_blocks (f : Nat → R) (len : Nat → Nat) : ∀ K,
    sumTo f (blockOff len K) = sumTo (fun k => sumTo (fun i => f (blockOff len k + i)) (len k)) K
  | 0 => rfl
  | K + 1 => by
    show sumTo f (blockOff len K + len K) = add _ _
    rw [sumTo_add_len, sumTo_blocks f len K]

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

/-! ## The plan -/

/-- What `IntMulCo::new` fixes in public: `2^n` row slots holding `count` rows, a segment of
`2^m` words, the tree depths, the product terms `(u_k, la_k, lb_k)`, the linear terms
`(v_j, lc_j)` and the reads: word `u` of run `ρ` in row `x` is the segment's word `rd ρ x u`. -/
structure Plan where
  n : Nat
  m : Nat
  count : Nat
  kb : Nat
  ka : Nat
  kc : Nat
  κ : Nat
  prods : List (Nat × Nat × Nat)
  lins : List (Nat × Nat)
  rd : Nat → Nat → Nat → Nat

namespace Plan

variable (P : Plan)

def K : Nat := P.prods.length
def J : Nat := P.lins.length
def u (k : Nat) : Nat := (P.prods.getD k (0, 0, 0)).1
def la (k : Nat) : Nat := (P.prods.getD k (0, 0, 0)).2.1
def lb (k : Nat) : Nat := (P.prods.getD k (0, 0, 0)).2.2
def v (j : Nat) : Nat := (P.lins.getD j (0, 0)).1
def lc (j : Nat) : Nat := (P.lins.getD j (0, 0)).2

/-- The bit width of run `ρ`. -/
def bits (ρ : Nat) : Nat :=
  if ρ < 2 * P.K then (if ρ % 2 = 0 then P.la (ρ / 2) else P.lb (ρ / 2)) else P.lc (ρ - 2 * P.K)

/-- The words of run `ρ`: `bits.div_ceil(64)`. -/
def W (ρ : Nat) : Nat := (P.bits ρ + 63) / 64

def M : Nat := 2 * P.K + P.J

/-- The variable-base tree's column count `Σ_k lb_k`. -/
def LB : Nat := blockOff P.lb P.K

/-- The linear tree's leaf count `Σ_j lc_j`. -/
def LC : Nat := blockOff P.lc P.J

/-- The shape check of `IntMulCo::new` and its `Plan`: the rows fit `2^n`, the forest's trees
fit `2^κ`, the columns `2^kb`, the linear leaves `2^kc`, each `a` run `2^ka`, and the reads are
words of the segment. Decidable for a concrete plan (`plan_ok_example`). -/
def OK : Prop :=
  P.count ≤ 2 ^ P.n ∧ P.K ≤ 2 ^ P.κ ∧ P.LB ≤ 2 ^ P.kb ∧ P.LC ≤ 2 ^ P.kc ∧
    (∀ k, k < P.K → P.la k ≤ 2 ^ P.ka) ∧
    ∀ ρ, ρ < P.M → ∀ x, x < P.count → ∀ w, w < P.W ρ → P.rd ρ x w < 2 ^ P.m

theorem bits_a (k : Nat) (hk : k < P.K) : P.bits (2 * k) = P.la k := by
  unfold bits; rw [ite_eq_left (by omega), ite_eq_left (by omega), show 2 * k / 2 = k by omega]

theorem bits_b (k : Nat) (hk : k < P.K) : P.bits (2 * k + 1) = P.lb k := by
  unfold bits; rw [ite_eq_left (by omega), ite_eq_right (by omega), show (2 * k + 1) / 2 = k by omega]

theorem bits_c (j : Nat) : P.bits (2 * P.K + j) = P.lc j := by
  unfold bits; rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

theorem bits_le (ρ : Nat) : P.bits ρ ≤ 64 * P.W ρ := by unfold W; omega

/-! ### The committed words -/

/-- Bit `β` of word `w` of the committed segment. -/
def wbit (seg : Nat → BitVec 64) (w β : Nat) : Bool := (seg w).toNat.testBit β

/-- Bit `s` of run `ρ` in row `x`; a padding row reads nothing. -/
def rb (seg : Nat → BitVec 64) (ρ s x : Nat) : Bool :=
  decide (x < P.count) && wbit seg (P.rd ρ x (s / 64)) (s % 64)

/-- The value of run `ρ` in row `x`. -/
def runVal (seg : Nat → BitVec 64) (ρ x : Nat) : Nat := bitsVal (fun s => P.rb seg ρ s x) (P.bits ρ)

/-- The segment as the bit sum-check and the gather read it. -/
def words (seg : Nat → BitVec 64) : Words := ⟨P.n, P.m, P.count, P.M, P.W, P.rd, wbit seg⟩

theorem words_ok (hP : P.OK) (seg : Nat → BitVec 64) : (P.words seg).OK :=
  ⟨hP.1, fun ρ x w hρ hx hw => hP.2.2.2.2.2 ρ hρ x hx w hw⟩

/-- The words of run `ρ` in row `x`, as `Dsig.Compiler.SlabSum.BitRun`. -/
def run (ρ x : Nat) : BitRun := ⟨(List.range (P.W ρ)).map (P.rd ρ x), P.bits ρ⟩

/-- Row `x` as the sum row it means. -/
def row (x : Nat) : SumRow :=
  ⟨(List.range P.K).map (fun k => ⟨P.u k, P.run (2 * k) x, P.run (2 * k + 1) x⟩),
    (List.range P.J).map (fun j => ⟨P.v j, P.run (2 * P.K + j) x⟩)⟩

theorem runVal_eq (seg : Nat → BitVec 64) (ρ x : Nat) (hx : x < P.count) :
    P.runVal seg ρ x = (P.run ρ x).val seg := by
  rw [← bitsVal_runBit]
  apply bitsVal_congr
  intro s hs
  have hW := P.bits_le ρ
  show (decide (x < P.count) && _) = (wordsVal seg ((List.range (P.W ρ)).map (P.rd ρ x))).testBit s
  rw [testBit_wordsVal seg _ _ s (by omega), decide_eq_true hx, Bool.true_and]
  rfl

end Plan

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

namespace Plan

variable (P : Plan)

theorem prodsVal_row (seg : Nat → BitVec 64) (x : Nat) (hx : x < P.count) :
    prodsVal seg (P.row x).prods
      = blockOff (fun k => P.u k * (P.runVal seg (2 * k) x * P.runVal seg (2 * k + 1) x)) P.K := by
  show prodsVal seg ((List.range P.K).map _) = _
  generalize P.K = K
  induction K with
  | zero => rfl
  | succ K ih =>
    rw [List.range_succ, List.map_append, prodsVal_append, ih, List.map_singleton,
      Dsig.Compiler.SlabSum.prodsVal_cons, Dsig.Compiler.SlabSum.prodsVal_nil, Nat.add_zero]
    show _ = _ + P.u K * (P.runVal seg (2 * K) x * P.runVal seg (2 * K + 1) x)
    rw [P.runVal_eq seg _ x hx, P.runVal_eq seg _ x hx]

theorem linsVal_row (seg : Nat → BitVec 64) (x : Nat) (hx : x < P.count) :
    linsVal seg (P.row x).lins = blockOff (fun j => P.v j * P.runVal seg (2 * P.K + j) x) P.J := by
  show linsVal seg ((List.range P.J).map _) = _
  generalize P.J = J
  induction J with
  | zero => rfl
  | succ J ih =>
    rw [List.range_succ, List.map_append, linsVal_append, ih, List.map_singleton,
      Dsig.Compiler.SlabSum.linsVal_cons, Dsig.Compiler.SlabSum.linsVal_nil, Nat.add_zero]
    show _ = _ + P.v J * P.runVal seg (2 * P.K + J) x
    rw [P.runVal_eq seg _ x hx]

/-! ### The tables -/

/-- The product of column `c` of the variable-base tree. -/
def kcol (c : Nat) : Nat := (blockOf P.lb P.K c).1

/-- The bit of column `c` within its product's `b`. -/
def icol (c : Nat) : Nat := (blockOf P.lb P.K c).2

/-- Column `c`'s twist `j_c = lb_k - 1 - i`. -/
def jcol (c : Nat) : Nat := P.lb (P.kcol c) - 1 - P.icol c

/-- The run and bit of leaf `col` of the linear tree. -/
def jlin (col : Nat) : Nat := (blockOf P.lc P.J col).1
def slin (col : Nat) : Nat := (blockOf P.lc P.J col).2

section Tables

variable {R : Type} [LawfulIntegralDomain R]

/-- The variable-base tree's columns: column `c = col_k + i` has the bit `b_k[x, i]` and the base
`g^(u_k a_k[x] 2^i)`; the product bases are `Abar_k = g^(u_k a_k 2^(lb_k - 1))`. -/
def cols (seg : Nat → BitVec 64) (g : R) : Cols R where
  K := P.K
  LB := P.LB
  kc := P.kcol
  jc := P.jcol
  bits c x := P.rb seg (2 * P.kcol c + 1) (P.icol c) x
  base c x := npow g (P.u (P.kcol c) * P.runVal seg (2 * P.kcol c) x * 2 ^ P.icol c)
  abar k x := npow g (P.u k * P.runVal seg (2 * k) x * 2 ^ (P.lb k - 1))

/-- The base forest's leaves: column `k + 2^κ s` (`k < K`, `s < la_k`) has the bit `a_k[x, s]`
and the constant `G_{k,s} = g^(u_k 2^(s + lb_k - 1))`; the other columns are ones. -/
def forest (seg : Nat → BitVec 64) (g : R) : SelCols R where
  w := P.κ + P.ka
  present col := decide (col % 2 ^ P.κ < P.K ∧ col / 2 ^ P.κ < P.la (col % 2 ^ P.κ))
  bit col x := P.rb seg (2 * (col % 2 ^ P.κ)) (col / 2 ^ P.κ) x
  G col := npow g (P.u (col % 2 ^ P.κ) * 2 ^ (col / 2 ^ P.κ + (P.lb (col % 2 ^ P.κ) - 1)))

/-- The linear tree's leaves: column `leaf_j + s` (`s < lc_j`) has the bit `c_j[x, s]` and the
constant `H_{j,s} = g^(v_j 2^s)`; the columns past `LC` are ones. -/
def lin (seg : Nat → BitVec 64) (g : R) : SelCols R where
  w := P.kc
  present col := decide (col < P.LC)
  bit col x := P.rb seg (2 * P.K + P.jlin col) (P.slin col) x
  G col := npow g (P.v (P.jlin col) * 2 ^ P.slin col)

/-- The committed mask segment: `2^kb` slots of `2^9` bits, slot `c` twisted `j_c` times. -/
def mask (basis : Nat → R) (mbit : Nat → Bool) : Mask R := ⟨P.kb, P.LB, P.jcol, basis, mbit⟩

/-- Step 7's coefficient of bit `s` of `a_k`: `eq(ν, k) eq(ρ_a, s) (G_{k,s} + 1)`. -/
def coefA (g : R) (ν ρa : List R) (k s : Nat) : R :=
  if s < P.la k then mul (mul (eqTab ν k) (eqTab ρa s)) (add (npow g (P.u k * 2 ^ (s + (P.lb k - 1)))) one)
  else zero

/-- Step 7's coefficient of bit `s` of `b_k`: `W_(k,s)(r2) = eq(γ, c) eq(r1^(2^j_c), r2)`,
`c = col_k + s`. -/
def coefB (r1 γ r2 : List R) (k s : Nat) : R :=
  if s < P.lb k then mul (eqTab γ (blockOff P.lb k + s))
    (eqPoints (r1.map fun r => sqIter r (P.jcol (blockOff P.lb k + s))) r2)
  else zero

/-- Step 7's coefficient of bit `s` of `c_j`: `eq(ρ_c, leaf_j + s) (H_{j,s} + 1)`. -/
def coefC (g : R) (ρc : List R) (j s : Nat) : R :=
  if s < P.lc j then mul (eqTab ρc (blockOff P.lc j + s)) (add (npow g (P.v j * 2 ^ s)) one)
  else zero

theorem bitVal_rb (seg : Nat → BitVec 64) (ρ s x : Nat) :
    (bitVal (P.rb seg ρ s x) : R) = (P.words seg).bitTab ρ s x := by
  show bitVal (decide (x < P.count) && wbit seg (P.rd ρ x (s / 64)) (s % 64))
    = if x < P.count then bitVal (wbit seg (P.rd ρ x (s / 64)) (s % 64)) else zero
  by_cases hx : x < P.count
  · rw [decide_eq_true hx, Bool.true_and, ite_eq_left hx]
  · rw [decide_eq_false hx, Bool.false_and, ite_eq_right hx]; rfl

theorem cols_ok (seg : Nat → BitVec 64) (g : R) : (P.cols seg g).OK := by
  intro c hc
  obtain ⟨hk, hi⟩ := blockOf_lt P.lb P.K c hc
  refine ⟨hk, fun x => ?_⟩
  show sqIter (npow g (P.u (P.kcol c) * P.runVal seg (2 * P.kcol c) x * 2 ^ P.icol c)) (P.jcol c)
    = npow g (P.u (P.kcol c) * P.runVal seg (2 * P.kcol c) x * 2 ^ (P.lb (P.kcol c) - 1))
  have hi' : P.icol c < P.lb (P.kcol c) := hi
  rw [sqIter_eq, npow_npow, Nat.mul_assoc, ← Nat.pow_add]
  unfold jcol
  congr 3
  omega

/-! ### Root layers -/

theorem root_var (seg : Nat → BitVec 64) (g : R) (hLB : P.LB ≤ 2 ^ P.kb) (x : Nat)
    (hx : x < 2 ^ P.n) :
    lay ((P.cols seg g).leaf P.n) P.n P.kb x
      = npow g (blockOff (fun k => P.u k * (P.runVal seg (2 * k) x * P.runVal seg (2 * k + 1) x)) P.K) := by
  rw [lay_prod]
  have e : ∀ c, (P.cols seg g).leaf P.n (x + 2 ^ P.n * c)
      = if c < P.LB then (P.cols seg g).col c x else one := by
    intro c
    have e1 : (x + 2 ^ P.n * c) / 2 ^ P.n = c := by
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hx, Nat.zero_add]
    have e2 : (x + 2 ^ P.n * c) % 2 ^ P.n = x := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    simp only [Cols.leaf, e1, e2]
    rfl
  rw [prodTo_congr _ fun c _ => e c, prodTo_stop _ P.LB (fun c hc => ite_eq_right (by omega)) _ hLB,
    prodTo_congr _ fun c hc => ite_eq_left hc]
  unfold LB
  rw [prodTo_blocks, ← prodTo_npow]
  apply prodTo_congr
  intro k hk
  rw [show P.runVal seg (2 * k + 1) x = bitsVal (fun i => P.rb seg (2 * k + 1) i x) (P.lb k) by
      unfold runVal; rw [P.bits_b k hk], ← Nat.mul_assoc, ← leafProd_pow_weight, leafProd_eq]
  apply prodTo_congr
  intro i hi
  have hb : blockOf P.lb P.K (blockOff P.lb k + i) = (k, i) := blockOf_off P.lb P.K k i hk hi
  simp only [Cols.col, cols, kcol, icol, hb]

theorem root_lin (seg : Nat → BitVec 64) (g : R) (hLC : P.LC ≤ 2 ^ P.kc) (x : Nat)
    (hx : x < 2 ^ P.n) :
    lay ((P.lin seg g).leaf P.n) P.n P.kc x
      = npow g (blockOff (fun j => P.v j * P.runVal seg (2 * P.K + j) x) P.J) := by
  rw [lay_prod]
  have e : ∀ col, (P.lin seg g).leaf P.n (x + 2 ^ P.n * col)
      = if col < P.LC then sel (P.rb seg (2 * P.K + P.jlin col) (P.slin col) x)
          (npow g (P.v (P.jlin col) * 2 ^ P.slin col)) else one := by
    intro col
    have e1 : (x + 2 ^ P.n * col) / 2 ^ P.n = col := by
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hx, Nat.zero_add]
    have e2 : (x + 2 ^ P.n * col) % 2 ^ P.n = x := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    simp only [SelCols.leaf, lin, e1, e2, decide_eq_true_eq]
  rw [prodTo_congr _ fun c _ => e c, prodTo_stop _ P.LC (fun c hc => ite_eq_right (by omega)) _ hLC,
    prodTo_congr _ fun c hc => ite_eq_left hc]
  unfold LC
  rw [prodTo_blocks, ← prodTo_npow]
  apply prodTo_congr
  intro j hj
  rw [show P.runVal seg (2 * P.K + j) x = bitsVal (fun s => P.rb seg (2 * P.K + j) s x) (P.lc j) by
      unfold runVal; rw [P.bits_c j], ← leafProd_pow_weight, leafProd_eq]
  apply prodTo_congr
  intro s hs
  have hb : blockOf P.lc P.J (blockOff P.lc j + s) = (j, s) := blockOf_off P.lc P.J j s hj hs
  simp only [jlin, slin, hb]

/-- **The forest's root layer.** Tree `k < K` has root `Abar_k`, the padding trees `k < 2^κ`
past `K` have root one. -/
theorem root_forest (seg : Nat → BitVec 64) (g : R) (hla : ∀ k, k < P.K → P.la k ≤ 2 ^ P.ka)
    (x k : Nat) (hx : x < 2 ^ P.n) (hk : k < 2 ^ P.κ) :
    lay ((P.forest seg g).leaf P.n) (P.n + P.κ) P.ka (x + 2 ^ P.n * k)
      = if k < P.K then (P.cols seg g).abar k x else one := by
  rw [lay_prod]
  have e : ∀ s, (P.forest seg g).leaf P.n (x + 2 ^ P.n * k + 2 ^ (P.n + P.κ) * s)
      = if k < P.K ∧ s < P.la k then sel (P.rb seg (2 * k) s x)
          (npow g (P.u k * 2 ^ (s + (P.lb k - 1)))) else one := by
    intro s
    have ey : x + 2 ^ P.n * k + 2 ^ (P.n + P.κ) * s = x + 2 ^ P.n * (k + 2 ^ P.κ * s) := by
      rw [Nat.pow_add, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
    have e1 : (x + 2 ^ P.n * (k + 2 ^ P.κ * s)) / 2 ^ P.n = k + 2 ^ P.κ * s := by
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hx, Nat.zero_add]
    have e2 : (x + 2 ^ P.n * (k + 2 ^ P.κ * s)) % 2 ^ P.n = x := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    have e3 : (k + 2 ^ P.κ * s) % 2 ^ P.κ = k := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]
    have e4 : (k + 2 ^ P.κ * s) / 2 ^ P.κ = s := by
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hk, Nat.zero_add]
    rw [ey]
    simp only [SelCols.leaf, forest, e1, e2, e3, e4, decide_eq_true_eq]
  rw [prodTo_congr _ fun s _ => e s]
  split
  · next hK =>
    rw [prodTo_stop _ (P.la k) (fun s hs => ite_eq_right (by omega)) _ (hla k hK),
      prodTo_congr _ fun s hs => ite_eq_left ⟨hK, hs⟩]
    show _ = npow g (P.u k * P.runVal seg (2 * k) x * 2 ^ (P.lb k - 1))
    rw [show P.runVal seg (2 * k) x = bitsVal (fun s => P.rb seg (2 * k) s x) (P.la k) by
        unfold runVal; rw [P.bits_a k hK], Nat.mul_right_comm, ← leafProd_pow_weight, leafProd_eq]
    apply prodTo_congr
    intro s _
    rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm (P.lb k - 1) s]
  · next hK =>
    rw [prodTo_congr _ fun s _ => ite_eq_right (fun h => hK h.1), prodTo_one']

/-- **A row that is not satisfied has two different roots.** At row `x < count` the
variable-base root and the linear root are `varRoot` and `linRoot` of `Plan.row x`; for a
generator of order `2^320 - 1` they differ exactly when the row does not hold. -/
theorem root_ne (seg : Nat → BitVec 64) {g : R} (hord : HasOrder g order) (hP : P.OK) (x : Nat)
    (hx : x < P.count) (hbad : ¬ (P.row x).Sat seg) :
    lay ((P.cols seg g).leaf P.n) P.n P.kb x ≠ lay ((P.lin seg g).leaf P.n) P.n P.kc x := by
  have hxn : x < 2 ^ P.n := Nat.lt_of_lt_of_le hx hP.1
  rw [P.root_var seg g hP.2.2.1 x hxn, P.root_lin seg g hP.2.2.2.1 x hxn, ← P.prodsVal_row seg x hx,
    ← P.linsVal_row seg x hx, ← prodSum_prodBits, ← linSum_linBits, ← varRoot_pow, ← linRoot_pow]
  exact fun h => hbad ((sumRow_sat_iff_roots hord (P.row x) seg).1 h)

/-! ### The leaf claims as sums over the runs' bits -/

theorem forest_leaf_mle (h2 : Char2 R) (hP : P.OK) (seg : Nat → BitVec 64) (g : R)
    (r3 ν ρa : List R) (h3 : r3.length = P.n) (hν : ν.length = P.κ) (hρ : ρa.length = P.ka) :
    add (mle ((P.forest seg g).leaf P.n) (r3 ++ (ν ++ ρa))) one
      = sumTo (fun k => sumTo (fun s => mul (P.coefA g ν ρa k s)
          (mle ((P.words seg).bitTab (2 * k) s) r3)) (64 * P.W (2 * k))) P.K := by
  rw [selLeaf_mle h2 _ P.n r3 (ν ++ ρa) h3 (by rw [List.length_append, hν, hρ]; rfl),
    add_comm, add_cancel_left_char2 h2]
  unfold SelCols.rebuild
  have hf : ∀ k s, k < 2 ^ P.κ →
      (if (P.forest seg g).present (k + 2 ^ P.κ * s) then mul (eqTab (ν ++ ρa) (k + 2 ^ P.κ * s))
        (mul (add ((P.forest seg g).G (k + 2 ^ P.κ * s)) one)
          (mle ((P.forest seg g).bitTab (k + 2 ^ P.κ * s)) r3)) else zero)
      = if k < P.K ∧ s < P.la k then
          mul (P.coefA g ν ρa k s) (mle ((P.words seg).bitTab (2 * k) s) r3) else zero := by
    intro k s hk
    have e3 : (k + 2 ^ P.κ * s) % 2 ^ P.κ = k := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]
    have e4 : (k + 2 ^ P.κ * s) / 2 ^ P.κ = s := by
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hk, Nat.zero_add]
    have et : (P.forest seg g).bitTab (k + 2 ^ P.κ * s) = (P.words seg).bitTab (2 * k) s := by
      funext x
      simp only [SelCols.bitTab, forest, e3, e4]
      exact P.bitVal_rb seg _ _ _
    have eq' : eqTab (ν ++ ρa) (k + 2 ^ P.κ * s) = mul (eqTab ν k) (eqTab ρa s) := by
      have := eqTab_append ν ρa k s (by rw [hν]; exact hk)
      rwa [hν] at this
    rw [et, eq']
    simp only [forest, e3, e4, decide_eq_true_eq]
    split
    · next hc =>
      rw [coefA, ite_eq_left hc.2]
      exact (mul_assoc _ _ _).symm
    · rfl
  show sumTo _ (2 ^ (P.κ + P.ka)) = _
  rw [Nat.pow_add, sumTo_split _ (2 ^ P.κ), sumTo_comm _ (2 ^ P.ka) (2 ^ P.κ)]
  refine Eq.trans (sumTo_congr (2 ^ P.κ) fun k hk => sumTo_congr (2 ^ P.ka) fun s _ => hf k s hk) ?_
  rw [sumTo_stop _ P.K (fun k hk => sumTo_eq_zero _ fun s _ => ite_eq_right (fun h => by omega)) _
    hP.2.1]
  apply sumTo_congr
  intro k hk
  have hW : P.la k ≤ 64 * P.W (2 * k) := by
    have := P.bits_le (2 * k)
    rwa [P.bits_a k hk] at this
  rw [sumTo_stop _ (P.la k) (fun s hs => ite_eq_right (fun h => by omega)) _ (hP.2.2.2.2.1 k hk),
    sumTo_stop (fun s => mul (P.coefA g ν ρa k s) _) (P.la k) (fun s hs => by
      show mul (P.coefA g ν ρa k s) _ = zero
      rw [coefA, ite_eq_right (by omega), LawfulCommRing.zero_mul]) _ hW]
  exact sumTo_congr _ fun s hs => ite_eq_left ⟨hk, hs⟩

theorem lin_leaf_mle (h2 : Char2 R) (hP : P.OK) (seg : Nat → BitVec 64) (g : R)
    (r4 ρc : List R) (h4 : r4.length = P.n) (hρ : ρc.length = P.kc) :
    add (mle ((P.lin seg g).leaf P.n) (r4 ++ ρc)) one
      = sumTo (fun j => sumTo (fun s => mul (P.coefC g ρc j s)
          (mle ((P.words seg).bitTab (2 * P.K + j) s) r4)) (64 * P.W (2 * P.K + j))) P.J := by
  rw [selLeaf_mle h2 _ P.n r4 ρc h4 hρ, add_comm, add_cancel_left_char2 h2]
  unfold SelCols.rebuild
  have hf : ∀ j s, j < P.J → s < P.lc j →
      (if (P.lin seg g).present (blockOff P.lc j + s) then mul (eqTab ρc (blockOff P.lc j + s))
        (mul (add ((P.lin seg g).G (blockOff P.lc j + s)) one)
          (mle ((P.lin seg g).bitTab (blockOff P.lc j + s)) r4)) else zero)
      = mul (P.coefC g ρc j s) (mle ((P.words seg).bitTab (2 * P.K + j) s) r4) := by
    intro j s hj hs
    have hb : blockOf P.lc P.J (blockOff P.lc j + s) = (j, s) := blockOf_off P.lc P.J j s hj hs
    have hlt : blockOff P.lc j + s < P.LC := by
      have h1 : blockOff P.lc (j + 1) ≤ blockOff P.lc P.J := blockOff_mono P.lc hj
      have h1' : blockOff P.lc j + P.lc j ≤ P.LC := h1
      omega
    have et : (P.lin seg g).bitTab (blockOff P.lc j + s) = (P.words seg).bitTab (2 * P.K + j) s := by
      funext x
      simp only [SelCols.bitTab, lin, jlin, slin, hb]
      exact P.bitVal_rb seg _ _ _
    rw [et]
    simp only [lin, jlin, slin, hb, decide_eq_true_eq]
    rw [ite_eq_left hlt, coefC, ite_eq_left hs]
    exact (mul_assoc _ _ _).symm
  show sumTo _ (2 ^ P.kc) = _
  rw [sumTo_stop _ P.LC (fun col hc => ite_eq_right (by
      show ¬ (decide (col < P.LC) = true)
      simp only [decide_eq_true_eq]
      omega)) _ hP.2.2.2.1]
  unfold LC
  rw [sumTo_blocks]
  apply sumTo_congr
  intro j hj
  have hW : P.lc j ≤ 64 * P.W (2 * P.K + j) := by
    have := P.bits_le (2 * P.K + j)
    rwa [P.bits_c j] at this
  rw [sumTo_stop (fun s => mul (P.coefC g ρc j s) _) (P.lc j) (fun s hs => by
      show mul (P.coefC g ρc j s) _ = zero
      rw [coefC, ite_eq_right (by omega), LawfulCommRing.zero_mul]) _ hW]
  exact sumTo_congr _ fun s hs => hf j s hj hs

theorem bSum_eq (seg : Nat → BitVec 64) (g : R) (r1 γ r2 : List R) (k : Nat) (hk : k < P.K) :
    bSum (P.cols seg g) r1 γ r2 k
      = sumTo (fun s => mul (P.coefB r1 γ r2 k s) (mle ((P.words seg).bitTab (2 * k + 1) s) r2))
          (64 * P.W (2 * k + 1)) := by
  have hpt : ∀ k' i, k' < P.K → i < P.lb k' →
      (if (P.cols seg g).kc (blockOff P.lb k' + i) = k then
        mul (wCol (P.cols seg g) r1 γ r2 (blockOff P.lb k' + i))
          (mle ((P.cols seg g).bitTab (blockOff P.lb k' + i)) r2) else zero)
      = if k' = k then mul (P.coefB r1 γ r2 k' i) (mle ((P.words seg).bitTab (2 * k' + 1) i) r2)
        else zero := by
    intro k' i hk' hi
    have hb : blockOf P.lb P.K (blockOff P.lb k' + i) = (k', i) := blockOf_off P.lb P.K k' i hk' hi
    have et : (P.cols seg g).bitTab (blockOff P.lb k' + i) = (P.words seg).bitTab (2 * k' + 1) i := by
      funext x
      simp only [Cols.bitTab, cols, kcol, icol, hb]
      exact P.bitVal_rb seg _ _ _
    have ek : (P.cols seg g).kc (blockOff P.lb k' + i) = k' := by
      show (blockOf P.lb P.K (blockOff P.lb k' + i)).1 = k'
      rw [hb]
    rw [ek, et]
    by_cases he : k' = k
    · rw [ite_eq_left he, ite_eq_left he, coefB, ite_eq_left hi]
      rfl
    · rw [ite_eq_right he, ite_eq_right he]
  unfold bSum
  show sumTo _ (blockOff P.lb P.K) = _
  rw [sumTo_blocks]
  refine Eq.trans (sumTo_congr P.K fun k' hk' => sumTo_congr (P.lb k') fun i hi => hpt k' i hk' hi) ?_
  have hsum : ∀ k', sumTo (fun i => if k' = k then
        mul (P.coefB r1 γ r2 k' i) (mle ((P.words seg).bitTab (2 * k' + 1) i) r2) else zero) (P.lb k')
      = if k' = k then sumTo (fun i =>
          mul (P.coefB r1 γ r2 k' i) (mle ((P.words seg).bitTab (2 * k' + 1) i) r2)) (P.lb k')
        else zero := by
    intro k'
    by_cases he : k' = k
    · rw [ite_eq_left he]
      exact sumTo_congr _ fun i _ => ite_eq_left he
    · rw [ite_eq_right he]
      exact sumTo_eq_zero _ fun i _ => ite_eq_right he
  rw [sumTo_congr _ fun k' _ => hsum k', sumTo_ite_eq _ k P.K hk]
  have hW : P.lb k ≤ 64 * P.W (2 * k + 1) := by
    have := P.bits_le (2 * k + 1)
    rwa [P.bits_b k hk] at this
  rw [sumTo_stop (fun s => mul (P.coefB r1 γ r2 k s) _) (P.lb k) (fun s hs => by
      show mul (P.coefB r1 γ r2 k s) _ = zero
      rw [coefB, ite_eq_right (by omega), LawfulCommRing.zero_mul]) _ hW]

end Tables

end Plan

/-- The shape check holds of a concrete plan: four rows of one `64 × 64 → 128` product, the
three runs of a row in consecutive words. -/
example : Plan.OK ⟨2, 4, 4, 6, 6, 7, 0, [(1, 64, 64)], [(1, 128)],
    fun ρ x w => 4 * x + ρ + w⟩ := by
  unfold Plan.OK
  decide

end Dsig.Spine.IntMulSound
