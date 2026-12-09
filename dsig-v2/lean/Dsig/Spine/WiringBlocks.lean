/-
# `Dsig.Spine.WiringBlocks` — wiring split into one sum-check per block of the cover

`crates/dsig-slab/src/wiring.rs` no longer runs one sum-check over the whole table. The table is
cut into blocks (the layout's cover: its segments and the aligned blocks filling the gaps); the
prover sends one partial sum `s_B` per block that holds a constrained position, the verifier
checks `Σ_B s_B = target(r)`, and one degree-2 sum-check over the block's own `v_B` variables
reduces `Σ_{y < 2^{v_B}} W(off_B + y) m(off_B + y) = s_B`. Blocks without a constrained position
are not sent: `W` vanishes on them.

* `sum_blocks`: a sum over `[0, N)` of a function supported on disjoint blocks inside `[0, N)` is
  the sum of the block sums.
* `wiring_blocks_sound`: if the constraints fail at `r` (`mle (defects m cs) r ≠ 0`), any
  partial sums that pass the total check include a false one, at a block `i`, and that block's
  sum-check accepts on at most `2 v_i · |S|^(v_i - 1)` of its challenge tuples.
* `wiring_block_claim_sound`: the per-block statement alone: a false partial sum is caught by its
  block's sum-check whatever the other blocks claim. This is what catches a delta shifted between
  two blocks (`falsifier_shifted_delta`), which the total check cannot see.
* `wiring_sumcheck_sound_one_block`: the old whole-table `wiring_sumcheck_sound` is the
  one-block instance (block `[0, 2^k)`).

The theorem asks only that the blocks be disjoint, lie in `[0, 2^k)` and hold every position where
`W ≠ 0`; the cover's blocks are moreover aligned (`off_B` a multiple of `2^{v_B}`), which is what
makes the block's final claim a point `(ρ_B ‖ sel_B)` of the table's extension, and is not needed
for the partial-sum argument.
-/
import Dsig.Spine.Wiring

namespace Dsig.Spine.Wiring

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing

set_option autoImplicit false

variable {R : Type}

section Sums

variable [LawfulCommRing R]

theorem wb_sumTo_add (f g : Nat → R) : ∀ n,
    sumTo (fun x => add (f x) (g x)) n = add (sumTo f n) (sumTo g n)
  | 0 => (add_zero _).symm
  | n + 1 => by
    show add (sumTo (fun x => add (f x) (g x)) n) (add (f n) (g n))
      = add (add (sumTo f n) (f n)) (add (sumTo g n) (g n))
    rw [wb_sumTo_add f g n, add_add_add_comm]

theorem wb_sumTo_swap (f : Nat → Nat → R) (m : Nat) : ∀ n,
    sumTo (fun j => sumTo (fun s => f j s) m) n = sumTo (fun s => sumTo (fun j => f j s) n) m
  | 0 => (sumTo_eq_zero m (fun _ _ => rfl)).symm
  | n + 1 => by
    show add (sumTo (fun j => sumTo (fun s => f j s) m) n) (sumTo (fun s => f n s) m)
      = sumTo (fun s => add (sumTo (fun j => f j s) n) (f n s)) m
    rw [wb_sumTo_swap f m n, wb_sumTo_add]

theorem wb_sumTo_split (f : Nat → R) (a : Nat) : ∀ b,
    sumTo f (a + b) = add (sumTo f a) (sumTo (fun y => f (a + y)) b)
  | 0 => (add_zero _).symm
  | b + 1 => by
    show add (sumTo f (a + b)) (f (a + b)) = add (sumTo f a) (add (sumTo (fun y => f (a + y)) b) (f (a + b)))
    rw [wb_sumTo_split f a b, add_assoc]

/-- A sum with one possibly nonzero term. -/
theorem wb_sumTo_single (g : Nat → R) (i₀ : Nat) : ∀ n, i₀ < n → (∀ i, i < n → i ≠ i₀ → g i = zero) →
    sumTo g n = g i₀
  | 0, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, h, hz => by
    show add (sumTo g n) (g n) = g i₀
    by_cases hn : i₀ < n
    · rw [wb_sumTo_single g i₀ n hn (fun i hi hne => hz i (by omega) hne), hz n (by omega) (by omega),
        add_zero]
    · have : i₀ = n := by omega
      subst this
      rw [sumTo_eq_zero i₀ (fun i hi => hz i (by omega) (by omega)), zero_add]

/-- The part of a sum over `[0, N)` inside the block `[off, off + L)`. -/
theorem sum_block (f : Nat → R) (off L N : Nat) (h : off + L ≤ N) :
    sumTo (fun x => if off ≤ x ∧ x < off + L then f x else zero) N
      = sumTo (fun y => f (off + y)) L := by
  obtain ⟨c, rfl⟩ : ∃ c, N = off + (L + c) := ⟨N - off - L, by omega⟩
  rw [wb_sumTo_split, wb_sumTo_split, sumTo_eq_zero off (fun x hx => by
      rw [ite_eq_right (by omega)]),
    sumTo_eq_zero c (fun y hy => by
      show (if off ≤ off + (L + y) ∧ off + (L + y) < off + L then f (off + (L + y)) else zero) = zero
      rw [ite_eq_right (by omega)]), zero_add, add_zero]
  exact sumTo_congr L (fun y hy => by rw [ite_eq_left (by omega)])

/-- **A sum splits over disjoint blocks that hold its support.** -/
theorem sum_blocks (f : Nat → R) (N nb : Nat) (off v : Nat → Nat)
    (hin : ∀ i, i < nb → off i + 2 ^ v i ≤ N)
    (hdisj : ∀ i j x, i < nb → j < nb → off i ≤ x → x < off i + 2 ^ v i →
      off j ≤ x → x < off j + 2 ^ v j → i = j)
    (hsupp : ∀ x, x < N → f x ≠ zero → ∃ i, i < nb ∧ off i ≤ x ∧ x < off i + 2 ^ v i) :
    sumTo f N = sumTo (fun i => sumTo (fun y => f (off i + y)) (2 ^ v i)) nb := by
  have hpt : ∀ x, x < N →
      f x = sumTo (fun i => if off i ≤ x ∧ x < off i + 2 ^ v i then f x else zero) nb := by
    intro x hx
    by_cases hf : f x = zero
    · rw [hf]
      exact (sumTo_eq_zero nb (fun i _ => by split <;> rfl)).symm
    · obtain ⟨i₀, hi₀, hlo, hhi⟩ := hsupp x hx hf
      rw [wb_sumTo_single _ i₀ nb hi₀ (fun i hi hne => by
        rw [ite_eq_right (fun hb => hne (hdisj i i₀ x hi hi₀ hb.1 hb.2 hlo hhi))]), ite_eq_left ⟨hlo, hhi⟩]
  rw [sumTo_congr N hpt, wb_sumTo_swap]
  exact sumTo_congr nb (fun i hi => sum_block f (off i) (2 ^ v i) N (hin i hi))

end Sums

section Blocks

variable [LawfulIntegralDomain R] [DecidableEq R]

/-- The true sum of block `i`: `Σ_{y < 2^{v_i}} W(off_i + y) m(off_i + y)`. -/
def blockSum [LawfulCommRing R] (m : Nat → R) (cs : List (Constraint R)) (r : List R)
    (off v : Nat → Nat) (i : Nat) : R :=
  sumTo (fun y => mul (wiringWeight cs r (off i + y)) (m (off i + y))) (2 ^ v i)

/-- **A false partial sum is caught by its block's sum-check**, whatever the other blocks claim. -/
theorem wiring_block_claim_sound (S : List R) (hS : S.Nodup) (m : Nat → R)
    (cs : List (Constraint R)) (r : List R) (off v : Nat → Nat) (i : Nat) (s : R)
    (hfalse : s ≠ blockSum m cs r off v i)
    (Tsum : List R → R) (G : List R → UniPoly R) (hinit : Tsum [] = blockSum m cs r off v i)
    (hG : ∀ pref x, pref.length < v i → (G pref).eval x = Tsum (pref ++ [x]))
    (hdeg : ∀ pref, pref.length < v i → (G pref).coeffs.length ≤ 3)
    (hsum : ∀ pref, pref.length < v i → Tsum pref = add (Tsum (pref ++ [zero])) (Tsum (pref ++ [one])))
    (P : List R → UniPoly R) :
    ((tuples S (v i)).filter (fun ρ => decide (scRun P (fun _ => 2) [] s ρ = some (Tsum ρ)))).length
        * S.length ≤ (2 * v i) * S.length ^ v i := by
  have h := sumcheck_sound S hS (v i) (fun _ => 2) Tsum G hG hdeg hsum P s (hinit ▸ hfalse)
  rw [degSum_const _ 2 (v i) 0 (fun _ _ => rfl), Nat.mul_comm (v i) 2] at h
  exact h

/-- **Soundness of block-split wiring.** If the constraints fail at `r`, partial sums `s_i` that
pass the verifier's total check `Σ_i s_i = target(r)` include a false one, and that block's
sum-check accepts on at most `2 v_i · |S|^(v_i - 1)` of its challenge tuples. -/
theorem wiring_blocks_sound (S : List R) (hS : S.Nodup) (m : Nat → R) (cs : List (Constraint R))
    (r : List R) (k nb : Nat) (off v : Nat → Nat) (s : Nat → R)
    (hlen : cs.length ≤ 2 ^ r.length) (hb : ∀ c ∈ cs, c.InBounds (2 ^ k))
    (hnonzero : mle (defects m cs) r ≠ zero)
    (hin : ∀ i, i < nb → off i + 2 ^ v i ≤ 2 ^ k)
    (hdisj : ∀ i j x, i < nb → j < nb → off i ≤ x → x < off i + 2 ^ v i →
      off j ≤ x → x < off j + 2 ^ v j → i = j)
    (hsupp : ∀ x, x < 2 ^ k → wiringWeight cs r x ≠ zero →
      ∃ i, i < nb ∧ off i ≤ x ∧ x < off i + 2 ^ v i)
    (htotal : sumTo s nb = wiringTarget cs r) :
    ∃ i, i < nb ∧ s i ≠ blockSum m cs r off v i ∧
      ∀ (Tsum : List R → R) (G : List R → UniPoly R), Tsum [] = blockSum m cs r off v i →
        (∀ pref x, pref.length < v i → (G pref).eval x = Tsum (pref ++ [x])) →
        (∀ pref, pref.length < v i → (G pref).coeffs.length ≤ 3) →
        (∀ pref, pref.length < v i →
          Tsum pref = add (Tsum (pref ++ [zero])) (Tsum (pref ++ [one]))) →
        ∀ P : List R → UniPoly R,
          ((tuples S (v i)).filter
              (fun ρ => decide (scRun P (fun _ => 2) [] (s i) ρ = some (Tsum ρ)))).length * S.length
            ≤ (2 * v i) * S.length ^ v i := by
  have hex : ∃ i, i < nb ∧ s i ≠ blockSum m cs r off v i := by
    apply Classical.byContradiction
    intro hno
    apply hnonzero
    have hall : ∀ i, i < nb → s i = blockSum m cs r off v i := fun i hi =>
      Classical.byContradiction (fun hne => hno ⟨i, hi, hne⟩)
    rw [wiring_rearrangement m cs r (2 ^ k) hlen hb,
      sum_blocks _ (2 ^ k) nb off v hin hdisj (fun x hx hf => hsupp x hx (fun hw => hf (by
        rw [hw, LawfulCommRing.zero_mul])))]
    show sub (sumTo (fun i => blockSum m cs r off v i) nb) _ = zero
    rw [← sumTo_congr nb hall, htotal, sub_self]
  obtain ⟨i, hi, hne⟩ := hex
  exact ⟨i, hi, hne, fun Tsum G hinit hG hdeg hsum P =>
    wiring_block_claim_sound S hS m cs r off v i (s i) hne Tsum G hinit hG hdeg hsum P⟩

/-- **The whole-table sum-check is the one-block instance**: block `[0, 2^k)`, partial sum
`target(r)`. This rederives `wiring_sumcheck_sound` from `wiring_blocks_sound`. -/
theorem wiring_sumcheck_sound_one_block (S : List R) (hS : S.Nodup) (m : Nat → R)
    (cs : List (Constraint R)) (r : List R) (k : Nat) (hlen : cs.length ≤ 2 ^ r.length)
    (hb : ∀ c ∈ cs, c.InBounds (2 ^ k)) (hnonzero : mle (defects m cs) r ≠ zero)
    (Tsum : List R → R) (G : List R → UniPoly R)
    (hinit : Tsum [] = sumTo (fun x => mul (wiringWeight cs r x) (m x)) (2 ^ k))
    (hG : ∀ pref x, pref.length < k → (G pref).eval x = Tsum (pref ++ [x]))
    (hdeg : ∀ pref, pref.length < k → (G pref).coeffs.length ≤ 3)
    (hsum : ∀ pref, pref.length < k → Tsum pref = add (Tsum (pref ++ [zero])) (Tsum (pref ++ [one])))
    (P : List R → UniPoly R) :
    ((tuples S k).filter
        (fun ρ => decide (scRun P (fun _ => 2) [] (wiringTarget cs r) ρ = some (Tsum ρ)))).length * S.length
      ≤ (2 * k) * S.length ^ k := by
  obtain ⟨i, hi, _, hsound⟩ := wiring_blocks_sound S hS m cs r k 1 (fun _ => 0) (fun _ => k)
    (fun _ => wiringTarget cs r) hlen hb hnonzero (fun _ _ => by omega)
    (fun i j _ hi hj _ _ _ _ => by omega) (fun x hx _ => ⟨0, by omega, by omega, by omega⟩)
    (by show add zero (wiringTarget cs r) = wiringTarget cs r; rw [zero_add])
  have hi0 : i = 0 := by omega
  subst hi0
  exact hsound Tsum G (by rw [hinit]; exact sumTo_congr _ (fun y _ => by rw [Nat.zero_add])) hG hdeg
    hsum P

end Blocks

/-! ## Falsifier: a delta shifted between two blocks

Constraint `m(0) = m(2)` on the table `m = (1, 0, 1, 0)`, which satisfies it; blocks `[0, 2)` and
`[2, 4)`; `r = []`, so `W = (1, 0, -1, 0)`, the true block sums are `1` and `-1` and the target is
`0`. The forged partial sums `(6, -6)` pass the total check, and block 0's claim is false: only its
own sum-check (`wiring_block_claim_sound`) can reject them. -/

def falsifierBlockTable : Nat → Int := fun x => if x = 0 ∨ x = 2 then 1 else 0
def falsifierBlockConstraint : List (Constraint Int) := [.equal 0 2]
def falsifierBlockOff : Nat → Nat := fun i => 2 * i
def falsifierForgedSums : Nat → Int := fun i => if i = 0 then 6 else -6

theorem falsifier_shifted_delta :
    sumTo falsifierForgedSums 2 = wiringTarget falsifierBlockConstraint [] ∧
      falsifierForgedSums 0 ≠ blockSum falsifierBlockTable falsifierBlockConstraint []
        falsifierBlockOff (fun _ => 1) 0 ∧
      falsifierBlockTable 0 = falsifierBlockTable 2 := by
  dsimp only [falsifierForgedSums, falsifierBlockConstraint, falsifierBlockTable, falsifierBlockOff,
    blockSum, wiringWeight, wiringTarget, constraintWeight, constraintTarget, sumTo, eqTab]
  decide

end Dsig.Spine.Wiring
