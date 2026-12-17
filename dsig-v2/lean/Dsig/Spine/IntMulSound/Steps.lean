/-
# `Dsig.Spine.IntMulSound.Steps` — the root, the columns and the Frobenius step

The receiver's steps of `dsig_slab::intmul::IntMulCo` (protocol v3) between the batched tree
GKRs of `Dsig.Spine.IntMulSound.Tree`, as reductions of `Dsig.Spine.IntMulSound`. A proof's rows
come in `G` row groups over the same `2^n` rows; group `g` has a variable-base tree (batch tree
`2 g` of the first GKR) and a linear tree (batch tree `2 g + 1`).

* `rootRed_sound` (step 1): if the two root tables of some group differ on some row, the claims
  `y0_g` at the one row point `r0` are false except on `n` values.
* `colRed_sound` (steps 3 and 4, `Cols` the variable-base leaf columns of every group, column
  `c` of group `g(c)` a leaf column `sel(b_c, base_c)` whose base squares `j_c` times to its
  product term's base): from the variable-base trees' leaf claims, each at its own point
  `(r1_g, ρ_g)`, to the mask claims `A_g` (the leaf identity
  `Σ_i eq(ρ_g, i) q_(c0_g + i) = s_g + 1 + Σ_i eq(ρ_g, i) (ŝ_(c0_g + i) + 1)`) and `C`
  (`Q = Σ_c eq(γ, c) q_c^(2^j_c)`), the sent product bases `Âbar_k = Abar_k~(r2)` and the sent
  `B_k = Σ_{c ∈ k} W_c(r2) b_c~(r2)` (`bSum`), through the batching `γ` of the Frobenius images
  of all columns (`kb` flips) and one cubic sum-check over the rows of
  `Σ_x Σ_c W_c(x) (1 + b_c(x) (Abar(x) + 1))`, `W_c(x) = eq(γ, c) eq(r1_(g(c)), x)^(2^j_c)`,
  each round received as `[c0, c2, c3]` with `c1` from the claim (`scRedC`, `3 n` flips), whose
  final check is `frobCheck`.
* `selLeaf_mle`: the leaves `sel(bit, G)` of the base and linear trees, with public constants
  `G`, have the extension `1 + Σ_col eq(ρ, col) (G_col + 1) bit_col~(r)`; the receiver does not
  check the leaves: `L = s + 1` goes to the bit batching as a claim.

The link from these definitions to `verify_in` in `crates/dsig-slab/src/intmul.rs` is by
reading only.
-/
import Dsig.Spine.IntMulSound.Tree

namespace Dsig.Spine.IntMulSound

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.BinField (sqIter npow)

/-! ## Blocks of indices -/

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

/-- An index of block `k < K` lies below the end of the first `K` blocks. -/
theorem blockOff_lt (len : Nat → Nat) {K k i : Nat} (hk : k < K) (hi : i < len k) :
    blockOff len k + i < blockOff len K := by
  have h1 : blockOff len (k + 1) ≤ blockOff len K := blockOff_mono len hk
  have h1' : blockOff len k + len k ≤ blockOff len K := h1
  omega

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

/-- Every index below the end of the blocks is `blockOff` of its block plus its place. -/
theorem blockOf_eq (len : Nat → Nat) : ∀ K c, c < blockOff len K →
    blockOff len (blockOf len K c).1 + (blockOf len K c).2 = c
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | K + 1, c, h => by
    unfold blockOf
    split
    · next hc => exact blockOf_eq len K c hc
    · next hc => show blockOff len K + (c - blockOff len K) = c; omega

theorem sumTo_blocks {R : Type} [LawfulCommRing R] (f : Nat → R) (len : Nat → Nat) : ∀ K,
    sumTo f (blockOff len K) = sumTo (fun k => sumTo (fun i => f (blockOff len k + i)) (len k)) K
  | 0 => rfl
  | K + 1 => by
    show sumTo f (blockOff len K + len K) = add _ _
    rw [sumTo_add_len, sumTo_blocks f len K]

/-- A sum over the indices of block `k` only, read over all the blocks. -/
theorem sumTo_block_of {R : Type} [LawfulCommRing R] (len : Nat → Nat) (K k : Nat) (hk : k < K)
    (f : Nat → R) :
    sumTo (fun c => if (blockOf len K c).1 = k then f c else zero) (blockOff len K)
      = sumTo (fun i => f (blockOff len k + i)) (len k) := by
  rw [sumTo_blocks]
  have e : ∀ k', k' < K → sumTo (fun i => if (blockOf len K (blockOff len k' + i)).1 = k then
      f (blockOff len k' + i) else zero) (len k')
      = if k' = k then sumTo (fun i => f (blockOff len k' + i)) (len k') else zero := by
    intro k' hk'
    by_cases he : k' = k
    · rw [ite_eq_left he]
      exact sumTo_congr _ fun i hi => by rw [blockOf_off len K k' i hk' hi, ite_eq_left he]
    · rw [ite_eq_right he]
      exact sumTo_eq_zero _ fun i hi => by rw [blockOf_off len K k' i hk' hi, ite_eq_right he]
  rw [sumTo_congr _ e]
  clear e
  induction K with
  | zero => exact absurd hk (Nat.not_lt_zero _)
  | succ K ih =>
    show add (sumTo _ K) (if K = k then _ else zero) = _
    by_cases hK : K = k
    · subst hK
      rw [ite_eq_left rfl, sumTo_eq_zero _ fun i hi => ite_eq_right (by omega), zero_add]
    · rw [ite_eq_right hK, add_zero, ih (by omega)]

/-! ## 1. The root comparison (step 1) -/

section Root

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- The root layer of tree `t` of a batch. -/
def Trees.root (F : Trees R) (t : Nat) : Nat → R := lay (F.L t) F.n (F.d t)

/-- Group `g`'s root comparison: the root of tree `2 g` (variable base) minus the root of tree
`2 g + 1` (linear). -/
def Trees.rootDiff (F : Trees R) (g : Nat) : Nat → R := fun x => sub (F.root (2 * g) x) (F.root (2 * g + 1) x)

/-- The state the root hands to the first batched GKR: the row point `r0` and, for trees `2 g`
and `2 g + 1`, the sent `y0_g` (also as the leaf claim of a tree of depth zero). -/
def rootState (r0 msg : List R) : BT R :=
  (r0, fun t => msg.getD (t / 2) zero, fun t => (r0, msg.getD (t / 2) zero))

/-- The root (step 1): the groups' root comparisons, claimed zero on every row, at one row point
`r0`; then the sent `y0_g`, `g < G` (step `0`), as the claims of trees `2 g` and `2 g + 1`. -/
def rootRed (F : Trees R) (G : Nat) : Red R Unit (BT R) :=
  (vzeroRed F.n G (fun _ => F.rootDiff) (fun _ => true)).comp
    (Red.step 0 (fun o msg => some (rootState o.2 msg))
      (fun o => true && decide (o.2.length = F.n)
        && (List.range G).all (fun g => decide (mle (F.rootDiff g) o.2 = zero))))

theorem Trees.inAt_zero_root (F : Trees R) (x : BT R) (hx : F.inAt 0 x = true)
    (hfin : ∀ t, x.2.2 t = (x.1, x.2.1 t)) (t : Nat) (ht : t < F.T) :
    x.2.1 t = mle (F.root t) x.1 := by
  obtain ⟨_, h⟩ := (F.inAt_iff 0 x).1 hx
  by_cases hd : 0 < F.d t
  · have := (h t ht).1 hd
    simpa only [Nat.add_zero, Nat.sub_zero, Trees.root] using this
  · have := (h t ht).2 hd
    simp only [treeIn, Bool.and_eq_true, decide_eq_true_eq, hfin] at this
    rw [this.2, Trees.root, show F.d t = 0 by omega]
    rfl

/-- **The root comparison.** If the root tables of some group differ on some row, the claims at
`(r0, y0)` are false except on at most `n` of the coordinates' values, one per coordinate.
Hypothesis `hT`: the batch has the two trees of each of `G` groups (`rfl` for `Plan.tree0`). -/
theorem rootRed_sound (F : Trees R) (G : Nat) (hT : F.T = 2 * G) :
    (rootRed F G).Sound
      (fun _ => true && (List.range G).all (fun g => allZero (F.rootDiff g) F.n)) (F.inAt 0) :=
  Red.comp_sound (vzeroRed_sound F.n G (fun _ => F.rootDiff) (fun _ => true))
    (Red.step_sound 0 _ _ _ fun o msg b hb hout => by
      cases hb
      have hlen := ((F.inAt_iff 0 _).1 hout).1
      simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
      refine ⟨by simpa [rootState] using hlen, fun g hg => ?_⟩
      have h0 := F.inAt_zero_root _ hout (fun _ => rfl) (2 * g) (by omega)
      have h1 := F.inAt_zero_root _ hout (fun _ => rfl) (2 * g + 1) (by omega)
      simp only [rootState, show 2 * g / 2 = g by omega, show (2 * g + 1) / 2 = g by omega] at h0 h1
      show mle (fun x => sub (F.root (2 * g) x) (F.root (2 * g + 1) x)) o.2 = zero
      rw [mle_sub, ← h0, ← h1, LawfulCommRing.sub_self])

theorem rootRed_degSum (F : Trees R) (G : Nat) :
    degSum (rootRed F G).deg 0 (rootRed F G).N = F.n := by
  simp only [rootRed, Red.comp_degSum]
  show degSum (fun _ => 1) 0 F.n + degSum _ 0 0 = F.n
  rw [degSum_const _ 1 F.n 0 (fun _ _ => rfl), Nat.mul_one]
  rfl

theorem allZero_false_of_ne (v : Nat → R) (n x : Nat) (hx : x < 2 ^ n) (hv : v x ≠ zero) :
    allZero v n = false := by
  cases h : allZero v n with
  | false => rfl
  | true => exact absurd ((allZero_iff v n).1 h x hx) hv

end Root

/-! ## 2. The leaf columns and the Frobenius step (steps 3 and 4) -/

section Columns

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- The variable-base trees' leaf columns of `G` row groups over `2^n` rows: group `g` has
`len g` columns, numbered globally from `off g = Σ_{g' < g} len g'`; column `c` a bit table
`bits c` and a base table `base c`, its leaf `sel (bits c x) (base c x)`; `jc c` squarings take
its base to the base of its product term `kc c < K`, `abar (kc c)` (`twisted_leaf_column` with
`i + j = lb - 1`). -/
structure Cols (R : Type) where
  K : Nat
  G : Nat
  len : Nat → Nat
  kc : Nat → Nat
  jc : Nat → Nat
  bits : Nat → Nat → Bool
  base : Nat → Nat → R
  abar : Nat → Nat → R

/-- The number of columns over all groups. -/
def Cols.LB (C : Cols R) : Nat := blockOff C.len C.G

/-- The first column of group `g`. -/
def Cols.off (C : Cols R) (g : Nat) : Nat := blockOff C.len g

/-- The group of column `c`. -/
def Cols.grp (C : Cols R) (c : Nat) : Nat := (blockOf C.len C.G c).1

/-- The relation the columns' bases satisfy (true of the multiplier's columns by construction). -/
def Cols.OK (C : Cols R) : Prop :=
  ∀ c, c < C.LB → C.kc c < C.K ∧ ∀ x, sqIter (C.base c x) (C.jc c) = C.abar (C.kc c) x

/-- Column `c` as a table over rows. -/
def Cols.col (C : Cols R) (c : Nat) : Nat → R := fun x => Dsig.Spine.IntMulExponent.sel (C.bits c x) (C.base c x)

/-- Group `g`'s leaf table on `n + kb_g` variables, rows low: its column `i` at `x + 2^n i`, ones
past `len g`. -/
def Cols.leaf (C : Cols R) (n g : Nat) : Nat → R := fun y =>
  if y / 2 ^ n < C.len g then C.col (C.off g + y / 2 ^ n) (y % 2 ^ n) else one

/-- The bit table of column `c` as field elements. -/
def Cols.bitTab (C : Cols R) (c : Nat) : Nat → R := fun x => bitVal (C.bits c x)

omit [LawfulIntegralDomain R] [DecidableEq R] in
theorem Cols.grp_off (C : Cols R) {g i : Nat} (hg : g < C.G) (hi : i < C.len g) :
    C.grp (C.off g + i) = g := by
  simp only [Cols.grp, Cols.off, blockOf_off C.len C.G g i hg hi]

omit [LawfulIntegralDomain R] [DecidableEq R] in
theorem Cols.off_lt (C : Cols R) {g i : Nat} (hg : g < C.G) (hi : i < C.len g) :
    C.off g + i < C.LB := blockOff_lt C.len hg hi

omit [LawfulIntegralDomain R] [DecidableEq R] in
theorem Cols.grp_lt (C : Cols R) {c : Nat} (hc : c < C.LB) : C.grp c < C.G :=
  (blockOf_lt C.len C.G c hc).1

open Dsig.Spine.IntMulExponent (sel sqIter_mul sqIter_add_char2 sqIter_one')

omit [DecidableEq R] in
/-- A sum whose terms vanish from `M` on stops at `M`. -/
theorem sumTo_stop (f : Nat → R) (M : Nat) (hf : ∀ i, M ≤ i → f i = zero) :
    ∀ N, M ≤ N → sumTo f N = sumTo f M
  | 0, h => by rw [show M = 0 by omega]
  | N + 1, h => by
    by_cases hM : M = N + 1
    · rw [hM]
    · show add (sumTo f N) (f N) = _
      rw [hf N (by omega), add_zero, sumTo_stop f M hf N (by omega)]

omit [DecidableEq R] in
theorem sum_eqTab (rho : List R) : sumTo (eqTab rho) (2 ^ rho.length) = one := by
  have h := sum_eq_mul_eq_mle rho (fun _ => one)
  rw [mle_const] at h
  rw [← h]
  exact sumTo_congr _ fun x _ => (mul_one _).symm

omit [DecidableEq R] in
theorem sqIter_sumTo' (h2 : Char2 R) (j : Nat) (f : Nat → R) :
    ∀ N, sqIter (sumTo f N) j = sumTo (fun x => sqIter (f x) j) N
  | 0 => Dsig.Spine.IntMulExponent.sqIter_zero' j
  | N + 1 => by
    show sqIter (add (sumTo f N) (f N)) j = add _ _
    rw [sqIter_add_char2 h2, sqIter_sumTo' h2 j f N]

omit [DecidableEq R] in
theorem sqIter_sub_one (h2 : Char2 R) (r : R) (j : Nat) :
    sqIter (sub one r) j = sub one (sqIter r j) := by
  rw [sub_char2 h2, sub_char2 h2, sqIter_add_char2 h2, sqIter_one']

omit [DecidableEq R] in
/-- The Frobenius map on an `eq` table: `eq(r, x)^(2^j) = eq(r^(2^j), x)`. -/
theorem sqIter_eqTab (h2 : Char2 R) (j : Nat) :
    ∀ (rs : List R) (x : Nat), sqIter (eqTab rs x) j = eqTab (rs.map fun r => sqIter r j) x
  | [], _ => sqIter_one' j
  | r :: rs, x => by
    show sqIter (mul (if x % 2 = 1 then r else sub one r) (eqTab rs (x / 2))) j
      = mul (if x % 2 = 1 then sqIter r j else sub one (sqIter r j)) (eqTab _ (x / 2))
    rw [sqIter_mul, sqIter_eqTab h2 j rs]
    split
    · rfl
    · rw [sqIter_sub_one h2]

omit [DecidableEq R] in
theorem sel_char2 (h2 : Char2 R) (b : Bool) (A : R) :
    sel b A = add one (mul (bitVal b) (add A one)) := by
  cases b
  · show one = add one (mul zero _)
    rw [LawfulCommRing.zero_mul, add_zero]
  · show A = add one (mul one (add A one))
    rw [one_mul, add_comm A one, add_cancel_left_char2 h2]

omit [DecidableEq R] in
theorem sqIter_sel (b : Bool) (A : R) (j : Nat) : sqIter (sel b A) j = sel b (sqIter A j) := by
  cases b
  · exact sqIter_one' j
  · rfl

omit [DecidableEq R] in
theorem sqIter_eq_zero : ∀ (j : Nat) (z : R), sqIter z j = zero → z = zero
  | 0, _, h => h
  | j + 1, z, h => by
    have := sqIter_eq_zero j (mul z z) h
    rcases LawfulIntegralDomain.mul_eq_zero z z this with h' | h' <;> exact h'

omit [DecidableEq R] in
/-- The Frobenius map is injective. -/
theorem sqIter_inj (h2 : Char2 R) (j : Nat) {a b : R} (h : sqIter a j = sqIter b j) : a = b := by
  have hz : sqIter (add a b) j = zero := by rw [sqIter_add_char2 h2, h, add_self_char2 h2]
  have := sqIter_eq_zero j _ hz
  rw [← add_cancel_left_char2 h2 a b, this, add_zero]


omit [DecidableEq R] in
theorem sqIter_bitVal (b : Bool) (j : Nat) : sqIter (bitVal b : R) j = bitVal b := by
  cases b
  · exact Dsig.Spine.IntMulExponent.sqIter_zero' j
  · exact sqIter_one' j

omit [DecidableEq R] in
/-- **The leaf claim in terms of the columns.** With rows low and columns high, the extension
of group `g`'s leaf table at `(r1, ρ)` is `1 + Σ_{i < len g} eq(ρ, i) (s_i + 1)` with
`s_i = col_(off g + i)~(r1)`. -/
theorem leaf_mle (h2 : Char2 R) (C : Cols R) (n kb g : Nat) (r1 rho : List R) (h1 : r1.length = n)
    (hr : rho.length = kb) (hlen : C.len g ≤ 2 ^ kb) :
    mle (C.leaf n g) (r1 ++ rho)
      = add one (sumTo (fun i => mul (eqTab rho i) (add (mle (C.col (C.off g + i)) r1) one)) (C.len g)) := by
  rw [mle_append]
  have hin : ∀ hi, mle (fun lo => C.leaf n g (lo + 2 ^ r1.length * hi)) r1
      = add one (if hi < C.len g then add (mle (C.col (C.off g + hi)) r1) one else zero) := by
    intro hi
    have hc : mle (fun lo => C.leaf n g (lo + 2 ^ r1.length * hi)) r1
        = mle (fun lo => if hi < C.len g then C.col (C.off g + hi) lo else one) r1 := by
      apply mle_congr
      intro lo hlo
      rw [h1] at hlo ⊢
      have e1 : (lo + 2 ^ n * hi) / 2 ^ n = hi := by
        rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos n), Nat.div_eq_of_lt hlo, Nat.zero_add]
      have e2 : (lo + 2 ^ n * hi) % 2 ^ n = lo := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]
      simp only [Cols.leaf, e1, e2]
    rw [hc]
    split
    · rw [add_comm (mle _ r1) one, add_cancel_left_char2 h2]
    · rw [mle_const, add_zero]
  rw [show (fun hi => mle (fun lo => C.leaf n g (lo + 2 ^ r1.length * hi)) r1)
      = fun hi => add one (if hi < C.len g then add (mle (C.col (C.off g + hi)) r1) one else zero)
      from funext hin]
  rw [← sum_eq_mul_eq_mle, hr]
  have : (fun x => mul (eqTab rho x)
        (add one (if x < C.len g then add (mle (C.col (C.off g + x)) r1) one else zero)))
      = fun x => add (eqTab rho x)
          (mul (eqTab rho x) (if x < C.len g then add (mle (C.col (C.off g + x)) r1) one else zero)) := by
    funext x; rw [left_distrib, mul_one]
  rw [this, sumTo_add, ← hr, sum_eqTab, hr,
    sumTo_stop _ (C.len g) (fun i hi => by rw [ite_eq_right (by omega), LawfulCommRing.mul_zero]) _
      hlen]
  congr 1
  exact sumTo_congr _ fun c hc => by rw [ite_eq_left hc]

omit [DecidableEq R] in
/-- **The Frobenius step on one column.** `j` squarings of `s_c = col_c~(r1)` are the sum over
rows of `eq(r1^(2^j), x) (1 + b_c(x) (Abar(x) + 1))` (`twisted_leaf_column`). -/
theorem col_frobenius (h2 : Char2 R) (C : Cols R) (hC : C.OK) (c : Nat) (hc : c < C.LB)
    (r1 : List R) :
    sqIter (mle (C.col c) r1) (C.jc c)
      = sumTo (fun x => mul (eqTab (r1.map fun r => sqIter r (C.jc c)) x)
          (add one (mul (C.bitTab c x) (add (C.abar (C.kc c) x) one)))) (2 ^ r1.length) := by
  rw [← sum_eq_mul_eq_mle, sqIter_sumTo' h2]
  apply sumTo_congr
  intro x _
  rw [sqIter_mul, sqIter_eqTab h2, Cols.col, sqIter_sel, (hC c hc).2 x, sel_char2 h2]
  rfl

/-- The summand of the Frobenius sum-check for column `c`: `W_c (1 + b_c (Abar + 1))` as three
products, `W_c = eq(γ, c) eq(r1^(2^j_c), ·)`. -/
def frobCol (C : Cols R) (r1 γ : List R) (c : Nat) : List (Term R) :=
  [(eqTab γ c, [Factor.full (eqTab (r1.map fun r => sqIter r (C.jc c)))]),
   (eqTab γ c, [Factor.full (eqTab (r1.map fun r => sqIter r (C.jc c))), Factor.full (C.bitTab c),
     Factor.full (C.abar (C.kc c))]),
   (eqTab γ c, [Factor.full (eqTab (r1.map fun r => sqIter r (C.jc c))), Factor.full (C.bitTab c)])]


/-- The Frobenius summand over the first `m` columns, column `c` at its own row point `r1 c`. -/
def frobTerms (C : Cols R) (r1 : Nat → List R) (γ : List R) : Nat → List (Term R)
  | 0 => []
  | m + 1 => frobTerms C r1 γ m ++ frobCol C (r1 m) γ m

omit [DecidableEq R] in
theorem alg3 (w e b a : R) :
    add (mul w (mul e one)) (add (mul w (mul e (mul b (mul a one))))
      (add (mul w (mul e (mul b one))) zero))
      = mul w (mul e (add one (mul b (add a one)))) := by
  simp only [mul_one, add_zero, left_distrib]

omit [DecidableEq R] in
theorem cubeSum_frobTerms (h2 : Char2 R) (C : Cols R) (hC : C.OK) (r1 : Nat → List R)
    (γ : List R) (n : Nat) (hr : ∀ c, c < C.LB → (r1 c).length = n) :
    ∀ m, m ≤ C.LB → cubeSum (frobTerms C r1 γ m) n
      = sumTo (fun c => mul (eqTab γ c) (sqIter (mle (C.col c) (r1 c)) (C.jc c))) m
  | 0, _ => cubeSum_nil _
  | m + 1, hm => by
    rw [frobTerms, cubeSum_append', cubeSum_frobTerms h2 C hC r1 γ n hr m (by omega)]
    show _ = add _ _
    congr 1
    show cubeSum (frobCol C (r1 m) γ m) n
      = mul (eqTab γ m) (sqIter (mle (C.col m) (r1 m)) (C.jc m))
    rw [col_frobenius h2 C hC m (by omega), ← sumTo_mul_left', hr m (by omega)]
    unfold cubeSum
    exact sumTo_congr _ fun x _ => alg3 _ _ _ _

omit [DecidableEq R] in
theorem evalMle_frobTerms (C : Cols R) (r1 : Nat → List R) (γ r2 : List R) :
    ∀ m, (∀ c, c < m → (r1 c).length = r2.length) →
    evalMle (frobTerms C r1 γ m) r2
      = sumTo (fun c => mul (mul (eqTab γ c) (eqPoints ((r1 c).map fun r => sqIter r (C.jc c)) r2))
          (add one (mul (mle (C.bitTab c) r2) (add (mle (C.abar (C.kc c)) r2) one)))) m
  | 0, _ => rfl
  | m + 1, hl => by
    rw [frobTerms, evalMle_append, evalMle_frobTerms C r1 γ r2 m (fun c hc => hl c (by omega))]
    show _ = add _ _
    congr 1
    show evalMle (frobCol C (r1 m) γ m) r2 = mul (mul (eqTab γ m)
      (eqPoints ((r1 m).map fun r => sqIter r (C.jc m)) r2))
      (add one (mul (mle (C.bitTab m) r2) (add (mle (C.abar (C.kc m)) r2) one)))
    rw [← mle_eqTab _ _ (by rw [List.length_map, hl m (by omega)]), mul_assoc]
    exact alg3 _ _ _ _

omit [DecidableEq R] in
theorem frobTerms_valid (C : Cols R) (r1 : Nat → List R) (γ : List R) :
    ∀ m, TermsValid (frobTerms C r1 γ m)
  | 0 => fun t ht => by cases ht
  | m + 1 => fun t ht f hf => by
    rw [frobTerms, List.mem_append] at ht
    rcases ht with ht | ht
    · exact frobTerms_valid C r1 γ m t ht f hf
    · simp only [frobCol, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf <;>
        (try rcases hf with rfl | rfl | rfl) <;> (try rcases hf with rfl | rfl) <;>
        (try subst hf) <;> exact Factor.full_valid _

omit [DecidableEq R] in
theorem frobTerms_deg (C : Cols R) (r1 : Nat → List R) (γ : List R) :
    ∀ m t, t ∈ frobTerms C r1 γ m → ∀ i, termDeg t i ≤ 3
  | 0 => fun t ht => by cases ht
  | m + 1 => fun t ht i => by
    rw [frobTerms, List.mem_append] at ht
    rcases ht with ht | ht
    · exact frobTerms_deg C r1 γ m t ht i
    · simp only [frobCol, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> simp [termDeg, Factor.full]

omit [DecidableEq R] in
theorem sumTo_delta (g : Nat → R) (a : Nat) (v : R) :
    ∀ K, a < K → sumTo (fun k => mul (g k) (if a = k then v else zero)) K = mul (g a) v
  | 0, h => absurd h (Nat.not_lt_zero _)
  | K + 1, h => by
    show add (sumTo _ K) (mul (g K) (if a = K then v else zero)) = _
    by_cases haK : a = K
    · subst haK
      rw [ite_eq_left rfl, sumTo_eq_zero _ fun k hk => by
        rw [ite_eq_right (by omega), LawfulCommRing.mul_zero], zero_add]
    · rw [ite_eq_right haK, LawfulCommRing.mul_zero, add_zero, sumTo_delta g a v K (by omega)]

omit [DecidableEq R] in
/-- Regroup a sum over columns by their product term. -/
theorem sumTo_regroup (key : Nat → Nat) (g f : Nat → R) (K : Nat) :
    ∀ LB, (∀ c, c < LB → key c < K) →
      sumTo (fun c => mul (g (key c)) (f c)) LB
        = sumTo (fun k => mul (g k) (sumTo (fun c => if key c = k then f c else zero) LB)) K
  | 0, _ => (sumTo_eq_zero _ fun k _ => LawfulCommRing.mul_zero _).symm
  | LB + 1, h => by
    show add (sumTo _ LB) (mul (g (key LB)) (f LB))
      = sumTo (fun k => mul (g k) (add (sumTo (fun c => if key c = k then f c else zero) LB)
          (if key LB = k then f LB else zero))) K
    rw [sumTo_regroup key g f K LB (fun c hc => h c (by omega))]
    rw [show (fun k => mul (g k) (add (sumTo (fun c => if key c = k then f c else zero) LB)
          (if key LB = k then f LB else zero)))
        = fun k => add (mul (g k) (sumTo (fun c => if key c = k then f c else zero) LB))
          (mul (g k) (if key LB = k then f LB else zero)) from funext fun k => left_distrib _ _ _,
      sumTo_add, sumTo_delta g (key LB) (f LB) K (h LB (by omega))]

/-! ### The column phase as one reduction -/

/-- The context after the columns are sent: the first batched GKR's state (holding the leaf
claims of every group's trees) and the sent columns `ŝ`. -/
abbrev Ctx3 (R : Type) := BT R × List R

/-- Group `g`'s variable-base leaf claim `((r1_g, ρ_g), s_g)`: tree `2 g` of the first batch. -/
def vClaim (x : Ctx3 R) (g : Nat) : List R × R := x.1.2.2 (2 * g)

/-- `r1_g`: the row coordinates of group `g`'s variable-base leaf point. -/
def r1Of (n : Nat) (x : Ctx3 R) (g : Nat) : List R := (vClaim x g).1.take n

/-- `ρ_g`: the slot coordinates of group `g`'s variable-base leaf point. -/
def rhoOf (n : Nat) (x : Ctx3 R) (g : Nat) : List R := (vClaim x g).1.drop n

/-- The sent column value `ŝ_c`. -/
def sHatAt (x : Ctx3 R) (c : Nat) : R := x.2.getD c zero

/-- Column `c`'s row point: the `r1` of its group. -/
def colPt (C : Cols R) (n : Nat) (x : Ctx3 R) (c : Nat) : List R := r1Of n x (C.grp c)

/-- Mask claim `A_g`, the leaf identity of group `g` as a claim on the mask values `q`:
`Σ_{i < len g} eq(ρ_g, i) q_(off g + i) = s_g + 1 + Σ_{i < len g} eq(ρ_g, i) (ŝ_(off g + i) + 1)`. -/
def claimA (C : Cols R) (q : Nat → R) (n : Nat) (x : Ctx3 R) (g : Nat) : Bool :=
  decide (sumTo (fun i => mul (eqTab (rhoOf n x g) i) (q (C.off g + i))) (C.len g)
    = add (add (vClaim x g).2 one)
        (sumTo (fun i => mul (eqTab (rhoOf n x g) i) (add (sHatAt x (C.off g + i)) one)) (C.len g)))

/-- What the column phase carries: the claims `carry` on the first batch's state (the linear
trees' leaf claims), the lengths of the variable-base leaf points and the mask claims `A_g`. -/
def ok3 (C : Cols R) (q : Nat → R) (n : Nat) (kbg : Nat → Nat) (carry : BT R → Bool)
    (x : Ctx3 R) : Bool :=
  carry x.1 && (List.range C.G).all fun g =>
    decide ((vClaim x g).1.length = n + kbg g) && claimA C q n x g

/-- The column defects after the Frobenius map: `(ŝ_c + q_c)^(2^j_c) - s_c^(2^j_c)`,
`s_c = col_c~(r1_(g(c)))`. -/
def dTab (C : Cols R) (q : Nat → R) (n : Nat) (x : Ctx3 R) : Nat → R := fun c =>
  if c < C.LB then
    sub (sqIter (add (sHatAt x c) (q c)) (C.jc c)) (sqIter (mle (C.col c) (colPt C n x c)) (C.jc c))
  else zero

/-- The column phase's input: the claims `carry` and every group's variable-base leaf claim. -/
def colIn (C : Cols R) (n : Nat) (kbg : Nat → Nat) (carry : BT R → Bool) (x : BT R) : Bool :=
  carry x && (List.range C.G).all fun g => treeIn (C.leaf n g) (n + kbg g) 0 (x.2.2 (2 * g))

/-- The context of the Frobenius sum-check: `((x3, γ), Q)`. -/
abbrev Ctx4 (R : Type) := (Ctx3 R × List R) × R

/-- Mask claim `C`: `Q = Σ_{c < LB} eq(γ, c) q_c^(2^j_c)`. -/
def claimC (C : Cols R) (q : Nat → R) (x : Ctx4 R) : Bool :=
  decide (x.2 = sumTo (fun c => mul (eqTab x.1.2 c) (sqIter (q c) (C.jc c))) C.LB)

def ok4 (C : Cols R) (q : Nat → R) (n kb : Nat) (kbg : Nat → Nat) (carry : BT R → Bool)
    (x : Ctx4 R) : Bool :=
  ok3 C q n kbg carry x.1.1 && decide (x.1.2.length = kb) && claimC C q x

/-- Step 4: `Q` (step `4`) after `γ`; the twisted claim `Σ eq(γ, c) ŝ_c^(2^j_c) + Q`. -/
def twistStep (C : Cols R) (o : Ctx3 R × List R) (msg : List R) : Option (Ctx4 R × R) :=
  some ((o, msg.getD 0 zero),
    add (sumTo (fun c => mul (eqTab o.2 c) (sqIter (sHatAt o.1 c) (C.jc c))) C.LB) (msg.getD 0 zero))

/-- `W_c(r2) = eq(γ, c) eq(r1_c^(2^j_c), r2)`: the weight of column `c` at the Frobenius
sum-check's point, `r1 c` the column's row point. -/
def wCol (C : Cols R) (r1 : Nat → List R) (γ r2 : List R) (c : Nat) : R :=
  mul (eqTab γ c) (eqPoints ((r1 c).map fun r => sqIter r (C.jc c)) r2)

/-- `B_k = Σ_{c ∈ k} W_c(r2) b_c~(r2)`: product `k`'s column weights against its bits'
extensions at `r2`. -/
def bSum (C : Cols R) (r1 : Nat → List R) (γ r2 : List R) (k : Nat) : R :=
  sumTo (fun c => if C.kc c = k then mul (wCol C r1 γ r2 c) (mle (C.bitTab c) r2) else zero) C.LB

/-- The receiver's final check of the Frobenius sum-check on the sent `Âbar_k` and `B_k`:
`Σ_c W_c(r2) + Σ_k (Âbar_k + 1) B_k`. -/
def frobCheck (C : Cols R) (r1 : Nat → List R) (γ r2 : List R) (Ahat B : Nat → R) : R :=
  add (sumTo (wCol C r1 γ r2) C.LB) (sumTo (fun k => mul (add (Ahat k) one) (B k)) C.K)

/-- The sent `Âbar_k~(r2)` (positions `k < K`) and `B_k` (positions `K + k`), step `5`. -/
def frobFinal (C : Cols R) (n : Nat) (o : Ctx4 R × List R × R) (msg : List R) :
    Option (Ctx4 R × List R × List R) :=
  if o.2.1.length = n ∧ o.2.2 = frobCheck C (colPt C n o.1.1.1) o.1.1.2 o.2.1
      (fun k => msg.getD k zero) (fun k => msg.getD (C.K + k) zero)
  then some (o.1, o.2.1, msg) else none

/-- What the column phase ends in: the carried claims, the mask claims `A_g` and `C`, the sent
product bases are `Abar_k~(r2)` and the sent `B_k` are `bSum`. -/
def colOut (C : Cols R) (q : Nat → R) (n kb : Nat) (kbg : Nat → Nat) (carry : BT R → Bool)
    (o : Ctx4 R × List R × List R) : Bool :=
  ok4 C q n kb kbg carry o.1 && decide (o.2.1.length = n)
    && (List.range C.K).all (fun k => decide (o.2.2.getD k zero = mle (C.abar k) o.2.1))
    && (List.range C.K).all (fun k =>
      decide (o.2.2.getD (C.K + k) zero = bSum C (colPt C n o.1.1.1) o.1.1.2 o.2.1 k))

/-- The column phase: steps 3 and 4 of the multiplier, from the groups' variable-base leaf
claims to `colOut`. -/
def colRed (C : Cols R) (q : Nat → R) (n kb : Nat) (kbg : Nat → Nat) (carry : BT R → Bool) :
    Red R (BT R) (Ctx4 R × List R × List R) :=
  ((((Red.step 3 (fun o msg => some (o, msg)) (colIn C n kbg carry)).comp
    (zeroRed kb (dTab C q n) (ok3 C q n kbg carry))).comp
    (Red.step 4 (twistStep C) (fun o => ok3 C q n kbg carry o.1 && decide (o.2.length = kb)
      && decide (mle (dTab C q n o.1) o.2 = zero)))).comp
    (scRedC 6 n 3 (fun x : Ctx4 R => frobTerms C (colPt C n x.1.1) x.1.2 C.LB)
      (ok4 C q n kb kbg carry))).comp
    (Red.step 5 (frobFinal C n) (scOut n (fun x : Ctx4 R => frobTerms C (colPt C n x.1.1) x.1.2 C.LB)
      (ok4 C q n kb kbg carry)))

theorem colPt_length (C : Cols R) (q : Nat → R) (n : Nat) (kbg : Nat → Nat) (carry : BT R → Bool)
    (x : Ctx3 R) (h : ok3 C q n kbg carry x = true) (c : Nat) (hc : c < C.LB) :
    (colPt C n x c).length = n := by
  simp only [ok3, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  have := (h.2 (C.grp c) (C.grp_lt hc)).1
  simp only [colPt, r1Of, List.length_take, this]
  omega

/-- **Columns and the Frobenius step.** False variable-base leaf claims of some group leave a
false claim among the mask claims `A_g`, `C`, the sent product bases and the sent `B_k`, except
on at most `kb + 3 n` challenge values: `kb` for the column batching `γ`, `3 n` for the cubic
sum-check. Hypotheses: `h2` (characteristic 2) and `hC` (the columns' bases square to their
product's base) hold for the multiplier's field and columns (`Plan.cols_ok`); `hLB` and `hlen`
(the columns fit `γ` and each group's slots) hold for the plan's depths (`le_two_pow_depth`,
`Shape.LB_le`). -/
theorem colRed_sound (h2 : Char2 R) (C : Cols R) (hC : C.OK) (q : Nat → R) (n kb : Nat)
    (kbg : Nat → Nat) (carry : BT R → Bool) (hLB : C.LB ≤ 2 ^ kb)
    (hlen : ∀ g, g < C.G → C.len g ≤ 2 ^ kbg g) :
    (colRed C q n kb kbg carry).Sound (colIn C n kbg carry) (colOut C q n kb kbg carry) := by
  have s3 := Red.step_sound (R := R) 3 (fun o msg => some (o, msg)) (colIn C n kbg carry)
    (fun x => ok3 C q n kbg carry x && allZero (dTab C q n x) kb) (fun o msg x hx hout => by
      cases hx
      simp only [ok3, claimA, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        List.mem_range] at hout
      obtain ⟨⟨hcarry, hg⟩, hz⟩ := hout
      simp only [colIn, Bool.and_eq_true, List.all_eq_true, List.mem_range]
      refine ⟨hcarry, fun g hgG => ?_⟩
      obtain ⟨hl, hA⟩ := hg g hgG
      simp only [vClaim] at hl hA
      have hcol : ∀ i, i < C.len g → add (msg.getD (C.off g + i) zero) (q (C.off g + i))
          = mle (C.col (C.off g + i)) ((o.2.2 (2 * g)).1.take n) := by
        intro i hi
        have hc := C.off_lt hgG hi
        have := (allZero_iff _ _).1 hz (C.off g + i) (by omega)
        simp only [dTab, ite_eq_left hc, colPt, r1Of, vClaim, C.grp_off hgG hi, sHatAt] at this
        exact sqIter_inj h2 _ (eq_of_sub_eq_zero this)
      simp only [treeIn, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨hl, ?_⟩
      have hpt : (o.2.2 (2 * g)).1 = (o.2.2 (2 * g)).1.take n ++ (o.2.2 (2 * g)).1.drop n :=
        (List.take_append_drop n _).symm
      rw [lay, hpt, leaf_mle h2 C n (kbg g) g _ _ (by rw [List.length_take, hl]; omega)
        (by rw [List.length_drop, hl]; omega) (hlen g hgG)]
      have hsum : sumTo (fun i => mul (eqTab ((o.2.2 (2 * g)).1.drop n) i)
            (add (mle (C.col (C.off g + i)) ((o.2.2 (2 * g)).1.take n)) one)) (C.len g)
          = add (sumTo (fun i => mul (eqTab ((o.2.2 (2 * g)).1.drop n) i)
                (add (msg.getD (C.off g + i) zero) one)) (C.len g))
              (sumTo (fun i => mul (eqTab ((o.2.2 (2 * g)).1.drop n) i) (q (C.off g + i))) (C.len g)) := by
        rw [← sumTo_add]
        apply sumTo_congr
        intro i hi
        show _ = add _ _
        rw [← hcol i hi, ← left_distrib, add_assoc, add_comm (q _) one, ← add_assoc]
      rw [hsum]
      simp only [rhoOf, sHatAt, vClaim] at hA
      rw [hA, add_comm (add (o.2.2 (2 * g)).2 one), add_cancel_left_char2 h2,
        add_comm (o.2.2 (2 * g)).2 one, add_cancel_left_char2 h2])
  have z := zeroRed_sound (R := R) kb (dTab C q n) (ok3 C q n kbg carry)
  have s4 := Red.step_sound (R := R) 4 (twistStep C)
    (fun o => ok3 C q n kbg carry o.1 && decide (o.2.length = kb)
      && decide (mle (dTab C q n o.1) o.2 = zero))
    (scIn n (fun x : Ctx4 R => frobTerms C (colPt C n x.1.1) x.1.2 C.LB) (ok4 C q n kb kbg carry))
    (fun o msg x hx hout => by
      simp only [twistStep] at hx
      cases hx
      simp only [scIn, ok4, claimC, Bool.and_eq_true, decide_eq_true_eq] at hout
      obtain ⟨⟨⟨hok, hγ⟩, hQ⟩, hT⟩ := hout
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨hok, hγ⟩, ?_⟩
      rw [cubeSum_frobTerms h2 C hC _ _ n (colPt_length C q n kbg carry o.1 hok) C.LB
        (Nat.le_refl _)] at hT
      rw [← sum_eq_mul_eq_mle, hγ,
        sumTo_stop _ C.LB (fun c hc => by simp only [dTab, ite_eq_right (show ¬ c < C.LB by omega),
          LawfulCommRing.mul_zero]) _ hLB]
      have e : ∀ c, c < C.LB → mul (eqTab o.2 c) (dTab C q n o.1 c)
          = add (add (mul (eqTab o.2 c) (sqIter (sHatAt o.1 c) (C.jc c)))
              (mul (eqTab o.2 c) (sqIter (q c) (C.jc c))))
            (mul (eqTab o.2 c) (sqIter (mle (C.col c) (colPt C n o.1 c)) (C.jc c))) := by
        intro c hc
        simp only [dTab, ite_eq_left hc]
        rw [sub_char2 h2, sqIter_add_char2 h2, left_distrib, left_distrib]
      rw [sumTo_congr _ e, sumTo_add, sumTo_add, ← hQ, ← hT, add_self_char2 h2])
  have sc := scRedC_sound (R := R) 6 n 3 (by decide)
    (fun x : Ctx4 R => frobTerms C (colPt C n x.1.1) x.1.2 C.LB)
    (ok4 C q n kb kbg carry) (fun x => frobTerms_valid C _ _ _)
    (fun x t ht i => frobTerms_deg C _ _ _ t ht i)
  have s5 := Red.step_sound (R := R) 5 (frobFinal C n)
    (scOut n (fun x : Ctx4 R => frobTerms C (colPt C n x.1.1) x.1.2 C.LB) (ok4 C q n kb kbg carry))
    (colOut C q n kb kbg carry)
    (fun o msg x hx hout => by
      simp only [frobFinal] at hx
      split at hx
      · next hc =>
        cases hx
        simp only [colOut, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
          at hout
        obtain ⟨⟨⟨hok, hr2⟩, hE⟩, hF⟩ := hout
        have hok' := hok
        simp only [ok4, Bool.and_eq_true] at hok'
        simp only [scOut, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨hok, hc.1⟩, ?_⟩
        rw [hc.2, evalMle_frobTerms C _ _ _ C.LB (fun c hc' => by
          rw [colPt_length C q n kbg carry _ hok'.1.1 c hc', hr2])]
        unfold frobCheck wCol
        have hW : ∀ c, mul (mul (eqTab o.1.1.2 c)
                (eqPoints ((colPt C n o.1.1.1 c).map fun r => sqIter r (C.jc c)) o.2.1))
              (add one (mul (mle (C.bitTab c) o.2.1) (add (mle (C.abar (C.kc c)) o.2.1) one)))
            = add (mul (eqTab o.1.1.2 c)
                (eqPoints ((colPt C n o.1.1.1 c).map fun r => sqIter r (C.jc c)) o.2.1))
              (mul (add (mle (C.abar (C.kc c)) o.2.1) one)
                (mul (mul (eqTab o.1.1.2 c)
                  (eqPoints ((colPt C n o.1.1.1 c).map fun r => sqIter r (C.jc c)) o.2.1))
                  (mle (C.bitTab c) o.2.1))) := by
          intro c
          rw [left_distrib, mul_one, mul_comm (mle (C.bitTab c) o.2.1), ← mul_assoc,
            mul_comm _ (add (mle (C.abar (C.kc c)) o.2.1) one), mul_assoc]
        rw [sumTo_congr _ fun c _ => hW c, sumTo_add]
        congr 1
        rw [sumTo_regroup C.kc (fun k => add (mle (C.abar k) o.2.1) one) _ C.K C.LB
          (fun c hc => (hC c hc).1)]
        apply sumTo_congr
        intro k hk
        show mul (add (msg.getD k zero) one) (msg.getD (C.K + k) zero) = _
        rw [hE k hk, hF k hk]
        rfl
      · cases hx)
  exact Red.comp_sound (Red.comp_sound (Red.comp_sound (Red.comp_sound s3 z) s4) sc) s5

theorem colRed_degSum (C : Cols R) (q : Nat → R) (n kb : Nat) (kbg : Nat → Nat)
    (carry : BT R → Bool) :
    degSum (colRed C q n kb kbg carry).deg 0 (colRed C q n kb kbg carry).N = kb + 3 * n := by
  simp only [colRed, Red.comp_degSum]
  show degSum _ 0 0 + degSum (fun _ => 1) 0 kb + degSum _ 0 0 + degSum (fun _ => 3) 0 n
    + degSum _ 0 0 = _
  rw [degSum_const _ 1 kb 0 (fun _ _ => rfl), degSum_const _ 3 n 0 (fun _ _ => rfl)]
  simp only [degSum]
  omega

end Columns
/-! ## 3. Leaves with public constants -/

section SelLeaves

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

open Dsig.Spine.IntMulExponent (sel)

/-- Leaf columns with public constants: on `w` column variables, column `col` (when `present`)
has the leaf `sel (bit col x) (G col)`; absent columns are ones. The base forest's columns are
`k + 2^κ s` with `G = g^(u_k 2^(s + lb_k - 1))`, the linear tree's `off_j + s` with
`G = g^(v_j 2^s)`. -/
structure SelCols (R : Type) where
  w : Nat
  present : Nat → Bool
  bit : Nat → Nat → Bool
  G : Nat → R

def SelCols.leaf (S : SelCols R) (n : Nat) : Nat → R := fun y =>
  if S.present (y / 2 ^ n) then sel (S.bit (y / 2 ^ n) (y % 2 ^ n)) (S.G (y / 2 ^ n)) else one

def SelCols.bitTab (S : SelCols R) (col : Nat) : Nat → R := fun x => bitVal (S.bit col x)

/-- The weighted sum the receiver rebuilds from the sent bit evaluations `e`. -/
def SelCols.rebuild (S : SelCols R) (ρ : List R) (e : Nat → R) : R :=
  sumTo (fun col => if S.present col then mul (eqTab ρ col) (mul (add (S.G col) one) (e col))
    else zero) (2 ^ S.w)

omit [DecidableEq R] in
theorem selLeaf_mle (h2 : Char2 R) (S : SelCols R) (n : Nat) (r ρ : List R) (hr : r.length = n)
    (hρ : ρ.length = S.w) :
    mle (S.leaf n) (r ++ ρ) = add one (S.rebuild ρ (fun col => mle (S.bitTab col) r)) := by
  rw [mle_append]
  have hin : ∀ hi, mle (fun lo => S.leaf n (lo + 2 ^ r.length * hi)) r
      = add one (if S.present hi then mul (add (S.G hi) one) (mle (S.bitTab hi) r) else zero) := by
    intro hi
    have hc : mle (fun lo => S.leaf n (lo + 2 ^ r.length * hi)) r
        = mle (fun lo => if S.present hi then add one (mul (S.bitTab hi lo) (add (S.G hi) one))
            else one) r := by
      apply mle_congr
      intro lo hlo
      rw [hr] at hlo ⊢
      have e1 : (lo + 2 ^ n * hi) / 2 ^ n = hi := by
        rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos n), Nat.div_eq_of_lt hlo, Nat.zero_add]
      have e2 : (lo + 2 ^ n * hi) % 2 ^ n = lo := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]
      simp only [SelCols.leaf, e1, e2]
      split
      · rw [sel_char2 h2]; rfl
      · rfl
    rw [hc]
    split
    · rw [mle_affine, mul_comm]
    · rw [mle_const, add_zero]
  rw [show (fun hi => mle (fun lo => S.leaf n (lo + 2 ^ r.length * hi)) r)
      = fun hi => add one (if S.present hi then mul (add (S.G hi) one) (mle (S.bitTab hi) r)
          else zero) from funext hin]
  rw [← sum_eq_mul_eq_mle, hρ]
  rw [show (fun x => mul (eqTab ρ x) (add one (if S.present x then mul (add (S.G x) one)
        (mle (S.bitTab x) r) else zero)))
      = fun x => add (eqTab ρ x) (if S.present x then mul (eqTab ρ x) (mul (add (S.G x) one)
        (mle (S.bitTab x) r)) else zero) from funext fun x => by
    rw [left_distrib, mul_one]
    split
    · rfl
    · rw [LawfulCommRing.mul_zero]]
  rw [sumTo_add, ← hρ, sum_eqTab, hρ]
  rfl

end SelLeaves

end Dsig.Spine.IntMulSound
