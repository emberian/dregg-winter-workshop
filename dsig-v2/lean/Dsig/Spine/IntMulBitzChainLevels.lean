import Dsig.Spine.IntMulBitzChainFront
import Dsig.Spine.IntMulBitzLevels
import Dsig.Spine.IntMulBitzBridge

/-!
# `Dsig.Spine.IntMulBitzChainLevels` — the level plan of the v4 multiplier and its integer step

After `λ` the v4 front (`Dsig.Spine.IntMulBitzChainFront`) leaves the claim
`u = Σ_v λ^v A_v~(ρ)` over `F_q`, `A_v` the residues of global run `v` over the rows. Its left
side is a sum of the operand words' bits with public weights; the levels
(`Dsig.Spine.IntMulBitzLevels`) argue it in the exponent of a generator `g` of order
`2^bits - 1`, as integers.

**The level plan** (`LevelPlan`: `r0`, `W`, `es`, all public; no Rust type carries it yet: the
prototype `dsig-slab/src/intmul/bitz_proto.rs` fixes `r0 = k`, `W = 256` and four column bits a
level):

* level 0 (`Plan.lev … 0`): rows `y = lo + 2^r0 σ`, `lo` the low `r0` row bits and `σ` a slot,
  slot `σ = blockOff wd v + s` bit `s` of global run `v` (`Plan.slots` slots, `wd v` its width);
  columns `j < 2^(n - r0)` the high row bits. Bit `(y, j)` is bit `s` of run `v` in row
  `lo + 2^r0 j`, read in place from the committed segment; its weight is
  `a_y = (eq(ρ_lo, lo) λ^v 2^s).val` and the column's `c_j = eq(ρ_hi, j).val`;
* level `l + 1`: the committed `W`-bit expansions `x'_(h, j)` of level `l`'s partial sums
  (`Aux.bits l h j`), rows `y = h + W j_lo` (`j_lo` the low `e_l` column bits of level `l`),
  columns the remaining `j_hi`, weights `a_y = (2^h eq(chunk_l, j_lo)).val` and
  `c_j = eq(ρ_hi^(l+1), j).val`, `chunk_l` the next `e_l` coordinates of `ρ_hi`;
* the terminal level `t = |es|`: its sums `T_j` are sent (`Aux.T`).

`LevelPlan.OK` is the plan's public check: `r0 + Σ es ≤ n`, `0 < W ≤ bits`, at least one slot, and
`Y_l q ≤ 2^bits` at every level (`2^r0 · slots · q` at level 0, `W 2^e_l q` after).

* `lev0_bridge`: the residue of level 0's sum is `Σ_v λ^v A_v~(ρ)` (the zero-check's claims
  read as bits; `Dsig.Spine.IntMulBitzBridge.ofNat_partial_query` for runs of different widths).
* `lev_link`: `IntMulBitzLevels.link_step` at every level of the plan: equal roots and matching
  parities carry level `l`'s sum to level `l + 1`'s modulo `q`; `resplit`'s reindexing and weight
  factoring are proved for the plan (`eqTab_append`).
* `aux_sound`: step 6 of the chain. If the receiver's terminal check
  `Σ_j c_j T_j = u (mod q)`, `T_j < 2^bits` passes, every level's forests have equal roots, the
  terminal roots are `g^(T_j)` and every parity claim holds, then the sent values' defects
  batched at `λ` vanish: the front's output claim (`Plan.frontOut`).
-/

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Spine.IntMulSound
open Dsig.Spine.PrimeField
open Dsig.Spine.IntMulBitz (q selSum wsum leafProd_npow)
open Dsig.Spine.IntMulBitzLevels (Level Level.sum colSum colBits Linked lastOf levels_sound link_step terminal_step)
open Dsig.Spine.IntMulExponent (HasOrder leafProd bitsVal)
open Dsig.Compiler.SlabSum (order)
open Dsig.BinField (npow)

set_option autoImplicit false

namespace Dsig.Spine.IntMulBitzChain

/-! ## Residues of natural sums -/

/-- A bit as a residue. -/
def bitQ (b : Bool) : Q := if b then one else zero

theorem ofNat_ite (b : Bool) (e : Nat) : (PField.ofNat (if b then e else 0) : Q) = mul (bitQ b) (PField.ofNat e) := by
  cases b
  · show PField.ofNat 0 = mul zero _
    rw [LawfulCommRing.zero_mul]; rfl
  · show PField.ofNat e = mul one _
    rw [LawfulCommRing.one_mul]

theorem ofNat_wsum (c t : Nat → Nat) : ∀ C,
    (PField.ofNat (wsum c t C) : Q) = sumTo (fun j => mul (PField.ofNat (c j)) (PField.ofNat (t j))) C
  | 0 => rfl
  | C + 1 => by
    show PField.ofNat (wsum c t C + c C * t C) = add (sumTo _ C) _
    rw [PField.ofNat_add, ofNat_wsum c t C, PField.ofNat_mul]

theorem ofNat_selSum (bit : Nat → Bool) (e : Nat → Nat) : ∀ n,
    (PField.ofNat (selSum bit e n) : Q) = sumTo (fun y => mul (bitQ (bit y)) (PField.ofNat (e y))) n
  | 0 => rfl
  | n + 1 => by
    show PField.ofNat (selSum bit e n + (if bit n then e n else 0)) = add (sumTo _ n) _
    rw [PField.ofNat_add, ofNat_selSum bit e n, ofNat_ite]

theorem ofNat_bitsVal (bit : Nat → Bool) : ∀ n,
    (PField.ofNat (bitsVal bit n) : Q) = sumTo (fun s => mul (bitQ (bit s)) (PField.ofNat (2 ^ s))) n
  | 0 => rfl
  | n + 1 => by
    show PField.ofNat (bitsVal bit n + (if bit n then 2 ^ n else 0)) = add (sumTo _ n) _
    rw [PField.ofNat_add, ofNat_bitsVal bit n, ofNat_ite]

theorem val_mul_mod (a b : Q) : a.val * b.val % q = (mul a b).val := rfl

theorem mod_mul_val (n : Nat) (a : Q) : n * a.val % q = (mul (PField.ofNat n) a).val := by
  show _ = (PField.ofNat ((PField.ofNat n : Q).val * a.val) : Q).val
  simp only [PField.ofNat_val, Nat.mod_mul_mod]

/-- Index arithmetic of a row-major grid of `W` wide rows, `M` rows to a block. -/
theorem grid_mod (W M h j : Nat) (hh : h < W) : (h + W * j) % (W * M) = h + W * (j % M) := by
  have hd := Nat.mod_add_div j M
  by_cases hM : M = 0
  · subst hM; simp
  have hlt : h + W * (j % M) < W * M := by
    have := Nat.mod_lt j (by omega : 0 < M)
    have : W * (j % M) + W ≤ W * M := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ this
    omega
  have e : h + W * j = (h + W * (j % M)) + W * M * (j / M) := by
    conv => lhs; rw [← hd]
    rw [Nat.mul_add, Nat.mul_assoc]; omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

theorem grid_div (W M h j : Nat) (hh : h < W) : (h + W * j) / (W * M) = j / M := by
  by_cases hM : M = 0
  · subst hM; simp
  have hd := Nat.mod_add_div j M
  have hlt : h + W * (j % M) < W * M := by
    have := Nat.mod_lt j (by omega : 0 < M)
    have : W * (j % M) + W ≤ W * M := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ this
    omega
  have e : h + W * j = (h + W * (j % M)) + W * M * (j / M) := by
    conv => lhs; rw [← hd]
    rw [Nat.mul_add, Nat.mul_assoc]; omega
  rw [e, Nat.add_mul_div_left _ _ (by have := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt; exact this),
    Nat.div_eq_of_lt hlt, Nat.zero_add]

theorem lo_mod (A lo σ : Nat) (h : lo < A) : (lo + A * σ) % A = lo := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]

theorem lo_div (A lo σ : Nat) (h : lo < A) : (lo + A * σ) / A = σ := by
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h, Nat.zero_add]

/-! ## The level plan -/

/-- **The level plan** of the v4 multiplier: `r0` row bits in level 0's rows, `W` bits of every
committed expansion, and `es l` column bits that level `l` hands to level `l + 1`'s rows. The
levels are `0, …, |es|`; the last one's sums are sent. -/
structure LevelPlan where
  r0 : Nat
  W : Nat
  es : List Nat
  deriving Repr, DecidableEq

namespace LevelPlan

variable (LP : LevelPlan)

/-- The column bits level `l` hands on. -/
def eAt (l : Nat) : Nat := LP.es.getD l 0

/-- The column bits handed on before level `l`. -/
def off (l : Nat) : Nat := blockOff LP.eAt l

/-- Level `l`'s column variables for `2^n` rows. -/
def mAt (n l : Nat) : Nat := n - LP.r0 - LP.off l

/-- The terminal level. -/
def t : Nat := LP.es.length

/-- `ρ`'s high coordinates from level `l` on. -/
def rhoAt (ρ' : List Q) (l : Nat) : List Q := (ρ'.drop LP.r0).drop (LP.off l)

/-- Level `l`'s column weights `eq(ρ_hi^(l), j).val`. -/
def cAt (ρ' : List Q) (l j : Nat) : Nat := (eqTab (LP.rhoAt ρ' l) j).val

/-- Level `l + 1`'s row weight `(2^h eq(chunk_l, j_lo)).val` for `y = h + W j_lo`. -/
def aS (ρ' : List Q) (l y : Nat) : Nat :=
  (mul (PField.ofNat (2 ^ (y % LP.W))) (eqTab ((LP.rhoAt ρ' l).take (LP.eAt l)) (y / LP.W))).val

theorem off_mono {l l' : Nat} (h : l ≤ l') : LP.off l ≤ LP.off l' := by
  induction l' with
  | zero => rw [show l = 0 by omega]; exact Nat.le_refl _
  | succ l' ih =>
    rcases Nat.lt_or_eq_of_le h with h' | h'
    · exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)
    · rw [h']; exact Nat.le_refl _


end LevelPlan

/-- The prover's second message: every nonterminal level's committed expansion bits
`bits l h j` (bit `h` of column `j`'s partial sum at level `l`) and the terminal sums `T j`. -/
structure Aux where
  bits : Nat → Nat → Nat → Bool
  T : Nat → Nat

end Dsig.Spine.IntMulBitzChain

namespace Dsig.Spine.IntMulSound.Plan

open Dsig.Spine.IntMulBitzChain

variable (P : Plan)

/-- Global run `v`'s width. -/
def wd (v : Nat) : Nat := (P.grp (P.runOf v).1).bits (P.runOf v).2

/-- The slots of a row: every bit of every run of every group. -/
def slots : Nat := blockOff P.wd P.Mseg

/-- The plan's public check: `r0 + Σ es ≤ n`, `0 < W ≤ bits`, a slot, and `Y_l q ≤ 2^bits` at every
level. Decidable for a concrete plan. -/
def LevelOK (LP : LevelPlan) (bits : Nat) : Prop :=
  LP.r0 + LP.off LP.t ≤ P.n ∧ 0 < LP.W ∧ LP.W ≤ bits ∧ 0 < P.slots ∧
    2 ^ LP.r0 * P.slots * q ≤ 2 ^ bits ∧ ∀ l, l < LP.t → LP.W * 2 ^ LP.eAt l * q ≤ 2 ^ bits

/-- Validate all column widths, including the first level which uses
the plan's actual slot count rather than the subsequent fixed width. -/
def checkLevels (LP : LevelPlan) (bits : Nat) : Bool :=
  decide (LP.r0 + LP.off LP.t ≤ P.n) && decide (0 < LP.W) && decide (LP.W ≤ bits) &&
  decide (0 < P.slots) && decide (2 ^ LP.r0 * P.slots * q ≤ 2 ^ bits) &&
  (List.range LP.t).all fun l => decide (LP.W * 2 ^ LP.eAt l * q ≤ 2 ^ bits)

theorem levelOK_of_check {LP : LevelPlan} {bits : Nat}
    (h : P.checkLevels LP bits = true) : P.LevelOK LP bits := by
  simpa only [checkLevels, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    LevelOK, and_assoc] using h

variable (LP : LevelPlan) (seg : Nat → BitVec 64) (ρ' : List Q) (lam : Q) (A : Aux)

/-- Level 0's row weight `(eq(ρ_lo, lo) λ^v 2^s).val` for `y = lo + 2^r0 σ`, slot `σ = (v, s)`. -/
def a0 (y : Nat) : Nat :=
  (mul (mul (eqTab (ρ'.take LP.r0) (y % 2 ^ LP.r0)) (npow lam (blockOf P.wd P.Mseg (y / 2 ^ LP.r0)).1))
    (PField.ofNat (2 ^ (blockOf P.wd P.Mseg (y / 2 ^ LP.r0)).2))).val

/-- Level 0's bit `(y, j)`: bit `s` of run `v` in row `lo + 2^r0 j`, from the committed words. -/
def x0 (y j : Nat) : Bool :=
  (P.grp (P.runOf (blockOf P.wd P.Mseg (y / 2 ^ LP.r0)).1).1).rb seg
    (P.runOf (blockOf P.wd P.Mseg (y / 2 ^ LP.r0)).1).2 (blockOf P.wd P.Mseg (y / 2 ^ LP.r0)).2
    (y % 2 ^ LP.r0 + 2 ^ LP.r0 * j)

/-- **The levels.** -/
def lev : Nat → Level
  | 0 => ⟨2 ^ LP.r0 * P.slots, 2 ^ LP.mAt P.n 0, P.a0 LP ρ' lam, LP.cAt ρ' 0, P.x0 LP seg⟩
  | l + 1 => ⟨LP.W * 2 ^ LP.eAt l, 2 ^ LP.mAt P.n (l + 1), LP.aS ρ' l, LP.cAt ρ' (l + 1),
      fun y j => A.bits l (y % LP.W) (y / LP.W + 2 ^ LP.eAt l * j)⟩

/-! ## Level 0 is the front's claim -/

theorem rhoAt_zero : LP.rhoAt ρ' 0 = ρ'.drop LP.r0 := rfl

theorem mAt_zero : LP.mAt P.n 0 = P.n - LP.r0 := by simp [LevelPlan.mAt, LevelPlan.off, blockOff]

theorem gtab_bits (v x : Nat) :
    P.gtab seg v x = sumTo (fun s => mul (bitQ ((P.grp (P.runOf v).1).rb seg (P.runOf v).2 s x))
      (PField.ofNat (2 ^ s))) (P.wd v) := by
  show PField.ofNat (bitsVal _ _) = _
  rw [ofNat_bitsVal]
  rfl

/-- **Level 0's sum is the front's integer query**: its residue is `Σ_v λ^v A_v~(ρ)`. -/
theorem lev0_bridge (hρ : ρ'.length = P.n) (hr0 : LP.r0 ≤ P.n) :
    (PField.ofNat (P.lev LP seg ρ' lam A 0).sum : Q)
      = sumTo (fun v => mul (npow lam v) (mle (P.gtab seg v) ρ')) P.Mseg := by
  -- the point splits at `r0`
  have hsplit : ρ' = ρ'.take LP.r0 ++ ρ'.drop LP.r0 := (List.take_append_drop _ _).symm
  have hlo : (ρ'.take LP.r0).length = LP.r0 := by rw [List.length_take]; omega
  have hhi : (ρ'.drop LP.r0).length = P.n - LP.r0 := by rw [List.length_drop, hρ]
  -- abbreviations
  let L : Nat → Q := eqTab (ρ'.take LP.r0)
  let E : Nat → Q := eqTab (ρ'.drop LP.r0)
  let B : Nat → Nat → Nat → Nat → Q := fun v s lo j =>
    bitQ ((P.grp (P.runOf v).1).rb seg (P.runOf v).2 s (lo + 2 ^ LP.r0 * j))
  let T : Nat → Nat → Nat → Nat → Q := fun j v s lo =>
    mul (E j) (mul (B v s lo j) (mul (mul (L lo) (npow lam v)) (PField.ofNat (2 ^ s))))
  -- the left side, as a sum over (j, v, s, lo)
  have hL : (PField.ofNat (P.lev LP seg ρ' lam A 0).sum : Q)
      = sumTo (fun j => sumTo (fun v => sumTo (fun s => sumTo (fun lo => T j v s lo) (2 ^ LP.r0))
          (P.wd v)) P.Mseg) (2 ^ (P.n - LP.r0)) := by
    show PField.ofNat (wsum (LP.cAt ρ' 0) (colSum (P.a0 LP ρ' lam) (P.x0 LP seg) (2 ^ LP.r0 * P.slots))
      (2 ^ LP.mAt P.n 0)) = _
    rw [ofNat_wsum, P.mAt_zero LP]
    apply sumTo_congr
    intro j _
    rw [colSum, ofNat_selSum, LevelPlan.cAt, Dsig.Spine.IntMulBitzBridge.ofNat_val, rhoAt_zero, sumTo_split,
      slots, sumTo_blocks, ← sumTo_mul_left']
    apply sumTo_congr
    intro v hv
    rw [← sumTo_mul_left']
    apply sumTo_congr
    intro s hs
    rw [← sumTo_mul_left']
    apply sumTo_congr
    intro lo hlo'
    have hb : blockOf P.wd P.Mseg (blockOff P.wd v + s) = (v, s) := blockOf_off _ _ _ _ hv hs
    simp only [x0, a0, lo_mod _ _ _ hlo', lo_div _ _ _ hlo', hb, Dsig.Spine.IntMulBitzBridge.ofNat_val]
    rfl
  -- the right side, as a sum over (v, j, lo, s)
  have hR : sumTo (fun v => mul (npow lam v) (mle (P.gtab seg v) ρ')) P.Mseg
      = sumTo (fun v => sumTo (fun j => sumTo (fun lo => sumTo (fun s => T j v s lo) (P.wd v))
          (2 ^ LP.r0)) (2 ^ (P.n - LP.r0))) P.Mseg := by
    apply sumTo_congr
    intro v _
    rw [← sum_eq_mul_eq_mle, hρ, show P.n = LP.r0 + (P.n - LP.r0) by omega, Nat.pow_add,
      show LP.r0 + (P.n - LP.r0) - LP.r0 = P.n - LP.r0 by omega, sumTo_split, ← sumTo_mul_left']
    apply sumTo_congr
    intro j _
    rw [← sumTo_mul_left']
    apply sumTo_congr
    intro lo hlo'
    have he : eqTab ρ' (lo + 2 ^ LP.r0 * j) = mul (L lo) (E j) := by
      have key := eqTab_append (ρ'.take LP.r0) (ρ'.drop LP.r0) lo j (by rw [hlo]; exact hlo')
      rw [List.take_append_drop, hlo] at key
      exact key
    rw [he, gtab_bits, ← sumTo_mul_left', ← sumTo_mul_left']
    apply sumTo_congr
    intro s _
    show mul (npow lam v) (mul (mul (L lo) (E j)) (mul (B v s lo j) (PField.ofNat (2 ^ s))))
      = mul (E j) (mul (B v s lo j) (mul (mul (L lo) (npow lam v)) (PField.ofNat (2 ^ s))))
    field_alg
  rw [hL, hR, sumTo_comm]
  apply sumTo_congr
  intro v _
  apply sumTo_congr
  intro j _
  exact sumTo_comm _ _ _

/-! ## The links between the levels -/

theorem rhoAt_succ (l : Nat) : LP.rhoAt ρ' (l + 1) = (LP.rhoAt ρ' l).drop (LP.eAt l) := by
  simp only [LevelPlan.rhoAt, LevelPlan.off, blockOff, List.drop_drop]
  congr 1
  omega

theorem rhoAt_length (hρ : ρ'.length = P.n) (l : Nat) :
    (LP.rhoAt ρ' l).length = P.n - LP.r0 - LP.off l := by
  simp only [LevelPlan.rhoAt, List.length_drop, hρ]

/-- **The link at level `l` of the plan**: equal roots and matching parities carry level `l`'s sum
to level `l + 1`'s modulo `q` (`IntMulBitzLevels.link_step`; the reindexing and the weights'
factoring are those of the plan). Hypotheses: `hb`, `h` by the generator's order certificate;
`hOK` by the plan's public check; `hρ` by the receiver's length check; `hroot` by the forests'
roots (the root differences vanish); `hpar` by the parity claims. -/
theorem lev_link {C : Type} [LawfulIntegralDomain C] {g : C} {bits : Nat} (hb : 0 < bits)
    (h : HasOrder g (order bits)) (hOK : P.LevelOK LP bits) (hρ : ρ'.length = P.n) (l : Nat) (hl : l < LP.t)
    (hroot : ∀ j, j < (P.lev LP seg ρ' lam A l).C →
      leafProd (fun y => (P.lev LP seg ρ' lam A l).x y j) (fun y => npow g ((P.lev LP seg ρ' lam A l).a y))
        (P.lev LP seg ρ' lam A l).Y
      = leafProd (fun h => A.bits l h j) (fun h => npow g (2 ^ h)) LP.W)
    (hpar : ∀ j, j < (P.lev LP seg ρ' lam A l).C →
      colSum (fun y => (P.lev LP seg ρ' lam A l).a y % 2) (P.lev LP seg ρ' lam A l).x (P.lev LP seg ρ' lam A l).Y j % 2
        = if A.bits l 0 j then 1 else 0) :
    (P.lev LP seg ρ' lam A l).sum % q = (P.lev LP seg ρ' lam A (l + 1)).sum % q := by
  obtain ⟨hn, hW0, hW, hsl, hcap0, hcapS⟩ := hOK
  have hoff : LP.off (l + 1) = LP.off l + LP.eAt l := rfl
  have hle : LP.off (l + 1) ≤ LP.off LP.t := LP.off_mono (by omega)
  have hm : LP.mAt P.n l = LP.eAt l + LP.mAt P.n (l + 1) := by
    simp only [LevelPlan.mAt]; omega
  have hlenl := P.rhoAt_length LP ρ' hρ l
  have hchunk : ((LP.rhoAt ρ' l).take (LP.eAt l)).length = LP.eAt l := by
    rw [List.length_take]; omega
  refine link_step hb h (P.lev LP seg ρ' lam A l) (P.lev LP seg ρ' lam A (l + 1)) (fun h j => A.bits l h j)
    (fun y => by cases l <;> exact PField.isLt _) ?_ ?_ hW0 hW hroot hpar ?_ ?_ ?_
  · cases l with
    | zero => show 0 < 2 ^ LP.r0 * P.slots; exact Nat.mul_pos (Nat.two_pow_pos _) hsl
    | succ l => show 0 < LP.W * 2 ^ LP.eAt l; exact Nat.mul_pos hW0 (Nat.two_pow_pos _)
  · cases l with
    | zero => exact hcap0
    | succ l => exact hcapS l (by omega)
  · show LP.W * (P.lev LP seg ρ' lam A l).C = LP.W * 2 ^ LP.eAt l * 2 ^ LP.mAt P.n (l + 1)
    rw [show (P.lev LP seg ρ' lam A l).C = 2 ^ LP.mAt P.n l by cases l <;> rfl, hm, Nat.pow_add, Nat.mul_assoc]
  · intro hh j hh' _
    show A.bits l ((hh + LP.W * j) % (LP.W * 2 ^ LP.eAt l) % LP.W)
        ((hh + LP.W * j) % (LP.W * 2 ^ LP.eAt l) / LP.W + 2 ^ LP.eAt l * ((hh + LP.W * j) / (LP.W * 2 ^ LP.eAt l)))
      = A.bits l hh j
    rw [grid_mod _ _ _ _ hh', grid_div _ _ _ _ hh', lo_mod _ _ _ hh', lo_div _ _ _ hh', Nat.mod_add_div]
  · intro hh j hh' _
    show LP.aS ρ' l ((hh + LP.W * j) % (LP.W * 2 ^ LP.eAt l))
        * LP.cAt ρ' (l + 1) ((hh + LP.W * j) / (LP.W * 2 ^ LP.eAt l)) % q
      = 2 ^ hh * (P.lev LP seg ρ' lam A l).c j % q
    rw [show (P.lev LP seg ρ' lam A l).c = LP.cAt ρ' l by cases l <;> rfl,
      grid_mod _ _ _ _ hh', grid_div _ _ _ _ hh']
    unfold LevelPlan.aS LevelPlan.cAt
    rw [lo_mod _ _ _ hh', lo_div _ _ _ hh', val_mul_mod, mod_mul_val]
    congr 1
    have hsp : LP.rhoAt ρ' l = (LP.rhoAt ρ' l).take (LP.eAt l) ++ LP.rhoAt ρ' (l + 1) := by
      rw [rhoAt_succ LP ρ' l, List.take_append_drop]
    have he : eqTab (LP.rhoAt ρ' l) j
        = mul (eqTab ((LP.rhoAt ρ' l).take (LP.eAt l)) (j % 2 ^ LP.eAt l))
            (eqTab (LP.rhoAt ρ' (l + 1)) (j / 2 ^ LP.eAt l)) := by
      have key := eqTab_append ((LP.rhoAt ρ' l).take (LP.eAt l)) (LP.rhoAt ρ' (l + 1)) (j % 2 ^ LP.eAt l)
        (j / 2 ^ LP.eAt l) (by rw [hchunk]; exact Nat.mod_lt _ (Nat.two_pow_pos _))
      rw [← hsp, hchunk, Nat.mod_add_div] at key
      exact key
    rw [he]
    field_alg

/-! ## The levels chained -/

/-- The levels after `l`, `k` of them. -/
def levelsFrom (f : Nat → Level) : Nat → Nat → List Level
  | _, 0 => []
  | l, k + 1 => f (l + 1) :: levelsFrom f (l + 1) k

theorem linked_from (f : Nat → Level) : ∀ (k l : Nat),
    (∀ i, l ≤ i → i < l + k → (f i).sum % q = (f (i + 1)).sum % q) → Linked q (f l) (levelsFrom f l k)
  | 0, _, _ => trivial
  | k + 1, l, h => ⟨h l (Nat.le_refl _) (by omega),
      linked_from f k (l + 1) (fun i hi hi' => h i (by omega) (by omega))⟩

theorem lastOf_from (f : Nat → Level) : ∀ (k l : Nat), lastOf (f l) (levelsFrom f l k) = f (l + k)
  | 0, l => rfl
  | k + 1, l => by
    show lastOf (f (l + 1)) (levelsFrom f (l + 1) k) = f (l + (k + 1))
    rw [lastOf_from f k (l + 1), Nat.add_assoc, Nat.add_comm 1 k]

end Dsig.Spine.IntMulSound.Plan

namespace Dsig.Spine.IntMulSound.Plan

open Dsig.Spine.IntMulBitzChain

variable (P : Plan) (seg : Nat → BitVec 64) {C : Type} (φ : C → Q) (LP : LevelPlan)

/-- The receiver's `u = Σ_v λ^v vals_v` from the sent values. -/
def uOf (x : V C × Q) : Q := sumTo (fun v => mul (npow x.2 v) (x.1.2.getD v zero)) P.Mseg

/-- **Step 6, the terminal check** on the prover's second message (tag `3`, decoded by `decAux`):
`T_j < 2^bits` and `Σ_j c_j T_j = u (mod q)` over the terminal level's columns. -/
def auxCheck (bits : Nat) (decAux : List C → Aux) (x : V C × Q) (msg : List C) : Option ((V C × Q) × Aux) :=
  if (∀ j, j < 2 ^ LP.mAt P.n LP.t → (decAux msg).T j < 2 ^ bits) ∧
      wsum (LP.cAt (x.1.1.2.map φ) LP.t) (decAux msg).T (2 ^ LP.mAt P.n LP.t) % q = (P.uOf x).val % q
  then some (x, decAux msg) else none

/-- The levels of a state: `ρ` and `λ` read through `φ`, the committed expansions of the message. -/
def levOf (z : (V C × Q) × Aux) : Nat → Dsig.Spine.IntMulBitzLevels.Level :=
  P.lev LP seg (z.1.1.1.2.map φ) z.1.2 z.2

theorem frontOut_iff_u (x : V C × Q) (hok : P.okV x.1 = true) :
    P.frontOut seg φ x = true ↔ P.uOf x = sumTo (fun v => mul (npow x.2 v) (mle (P.gtab seg v) (x.1.1.2.map φ))) P.Mseg := by
  unfold frontOut
  rw [hok, Bool.true_and, decide_eq_true_iff]
  show UniPoly.evalCoeffs _ x.2 = zero ↔ _
  rw [defects, evalCoeffs_range, sumTo_congr _ (fun v _ => LawfulCommRing.mul_sub _ _ _), sumTo_sub',
    LawfulIntegralDomain.sub_eq_zero_iff]
  rfl

/-- **Step 6 is sound** (the integer argument of the levels). If the terminal check passes, every
nonterminal level's two forests have equal roots on its columns, the terminal level's roots are
`g^(T_j)`, and every parity claim holds, then the sent values' defects batched at `λ` vanish.
Hypotheses: `hb`, `h` by the generator's order certificate
(`Dsig.BinField.ChallengeField.generator_hasOrder`); `hOK` by the plan's public check; `hr0` by the
same check; `hok` the lengths the front carries; `hroot`, `htroot` by the root differences
vanishing (the forests' input claim); `hpar`, `htpar` by the parity claims (the linear stage). -/
theorem aux_sound {E : Type} [LawfulIntegralDomain E] {g : E} {bits : Nat} (hb : 0 < bits)
    (h : HasOrder g (order bits)) (hOK : P.LevelOK LP bits) (decAux : List C → Aux)
    (x : V C × Q) (msg : List C) (z : (V C × Q) × Aux) (hc : P.auxCheck φ LP bits decAux x msg = some z)
    (hok : P.okV x.1 = true)
    (hroot : ∀ l, l < LP.t → ∀ j, j < (P.levOf seg φ LP z l).C →
      leafProd (fun y => (P.levOf seg φ LP z l).x y j) (fun y => npow g ((P.levOf seg φ LP z l).a y))
        (P.levOf seg φ LP z l).Y
      = leafProd (fun h => z.2.bits l h j) (fun h => npow g (2 ^ h)) LP.W)
    (hpar : ∀ l, l < LP.t → ∀ j, j < (P.levOf seg φ LP z l).C →
      colSum (fun y => (P.levOf seg φ LP z l).a y % 2) (P.levOf seg φ LP z l).x (P.levOf seg φ LP z l).Y j % 2
        = if z.2.bits l 0 j then 1 else 0)
    (htroot : ∀ j, j < (P.levOf seg φ LP z LP.t).C →
      leafProd (fun y => (P.levOf seg φ LP z LP.t).x y j) (fun y => npow g ((P.levOf seg φ LP z LP.t).a y))
        (P.levOf seg φ LP z LP.t).Y = npow g (z.2.T j))
    (htpar : ∀ j, j < (P.levOf seg φ LP z LP.t).C →
      colSum (fun y => (P.levOf seg φ LP z LP.t).a y % 2) (P.levOf seg φ LP z LP.t).x
        (P.levOf seg φ LP z LP.t).Y j % 2 = z.2.T j % 2) :
    P.frontOut seg φ x = true := by
  unfold auxCheck at hc
  split at hc
  · next hck =>
    cases hc
    obtain ⟨hT, hsum⟩ := hck
    have hOK' := hOK
    obtain ⟨hn, hW0, hW, hsl, hcap0, hcapS⟩ := hOK'
    simp only [okV, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hρ : (x.1.1.2.map φ).length = P.n := by rw [List.length_map, hok.2]
    rw [P.frontOut_iff_u seg φ x (by simp [okV, hok.1, hok.2])]
    let f := P.levOf seg φ LP (x, decAux msg)
    -- the links
    have hlink : Linked q (f 0) (levelsFrom f 0 LP.t) := linked_from f LP.t 0 (fun i _ hi =>
      P.lev_link LP seg _ _ _ hb h hOK hρ i (by omega) (hroot i (by omega)) (hpar i (by omega)))
    -- the terminal level
    have hterm : (f LP.t).sum = wsum (LP.cAt (x.1.1.2.map φ) LP.t) (decAux msg).T (2 ^ LP.mAt P.n LP.t) := by
      have hY : 0 < (f LP.t).Y := by
        show 0 < (P.lev LP seg _ _ _ LP.t).Y
        cases LP.t with
        | zero => exact Nat.mul_pos (Nat.two_pow_pos _) hsl
        | succ l => exact Nat.mul_pos hW0 (Nat.two_pow_pos _)
      have hcapT : (f LP.t).Y * q ≤ 2 ^ bits := by
        show (P.lev LP seg _ _ _ LP.t).Y * q ≤ 2 ^ bits
        have := hcapS
        cases ht : LP.t with
        | zero => exact hcap0
        | succ l => exact hcapS l (by omega)
      have hC : (f LP.t).C = 2 ^ LP.mAt P.n LP.t := by
        show (P.lev LP seg _ _ _ LP.t).C = _
        cases LP.t <;> rfl
      have hc' : (f LP.t).c = LP.cAt (x.1.1.2.map φ) LP.t := by
        show (P.lev LP seg _ _ _ LP.t).c = _
        cases LP.t <;> rfl
      have := terminal_step hb h (f LP.t).a (f LP.t).c (decAux msg).T (f LP.t).x
        (fun y => by show (P.lev LP seg _ _ _ LP.t).a y < q; cases LP.t <;> exact PField.isLt _)
        hY hcapT (fun j hj => hT j (by rw [← hC]; exact hj)) htroot htpar
      rw [← hC, ← hc']
      exact this
    have hlast : (lastOf (f 0) (levelsFrom f 0 LP.t)).sum % q = (P.uOf x).val % q := by
      rw [lastOf_from, Nat.zero_add, hterm]
      exact hsum
    have h0 := levels_sound (f 0) (levelsFrom f 0 LP.t) hlink hlast
    have hq := (PField.ofNat_eq_iff _ _).2 h0
    rw [Dsig.Spine.IntMulBitzBridge.ofNat_val] at hq
    rw [← hq]
    exact P.lev0_bridge LP seg _ _ _ hρ (by omega)
  · cases hc

theorem checked_aux_sound {E : Type} [LawfulIntegralDomain E] {g : E} {bits : Nat} (hb : 0 < bits)
    (h : HasOrder g (order bits)) (hOK : P.checkLevels LP bits = true) (decAux : List C → Aux)
    (x : V C × Q) (msg : List C) (z : (V C × Q) × Aux) (hc : P.auxCheck φ LP bits decAux x msg = some z)
    (hok : P.okV x.1 = true)
    (hroot : ∀ l, l < LP.t → ∀ j, j < (P.levOf seg φ LP z l).C →
      leafProd (fun y => (P.levOf seg φ LP z l).x y j) (fun y => npow g ((P.levOf seg φ LP z l).a y))
        (P.levOf seg φ LP z l).Y
      = leafProd (fun h => z.2.bits l h j) (fun h => npow g (2 ^ h)) LP.W)
    (hpar : ∀ l, l < LP.t → ∀ j, j < (P.levOf seg φ LP z l).C →
      colSum (fun y => (P.levOf seg φ LP z l).a y % 2) (P.levOf seg φ LP z l).x (P.levOf seg φ LP z l).Y j % 2
        = if z.2.bits l 0 j then 1 else 0)
    (htroot : ∀ j, j < (P.levOf seg φ LP z LP.t).C →
      leafProd (fun y => (P.levOf seg φ LP z LP.t).x y j) (fun y => npow g ((P.levOf seg φ LP z LP.t).a y))
        (P.levOf seg φ LP z LP.t).Y = npow g (z.2.T j))
    (htpar : ∀ j, j < (P.levOf seg φ LP z LP.t).C →
      colSum (fun y => (P.levOf seg φ LP z LP.t).a y % 2) (P.levOf seg φ LP z LP.t).x
        (P.levOf seg φ LP z LP.t).Y j % 2 = z.2.T j % 2) :
    P.frontOut seg φ x = true :=
  P.aux_sound seg φ LP hb h (P.levelOK_of_check hOK) decAux x msg z hc hok hroot hpar htroot htpar

end Dsig.Spine.IntMulSound.Plan

#assert_std_axioms Dsig.Spine.IntMulSound.Plan.lev0_bridge Dsig.Spine.IntMulSound.Plan.lev_link
  Dsig.Spine.IntMulSound.Plan.aux_sound Dsig.Spine.IntMulSound.Plan.frontOut_iff_u
