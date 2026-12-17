-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3ExitRounds
import Dreggference.Evm.P3ExitBlocksRun

/-!
# ExitP's sums over its round cells, by block

`P3ExitTape.exitCells` lists the rounds of ExitP's 22 dense ports in 32-word cells. The path ports
`p < 16` hold round `r` in cell `16 r + p` (terminal state in cell `16 · 30 + p`); the auxiliary
ports hold round `R` in cell `4 (96 + R) + k` with `k` the port's position among four (terminal
states at `R = 30` and `31`). The round evaluator (`P3ExitRegular`) sums each block once,
weighted by its ports, so the closed forms' sums over the cells are the blocks' outputs:

* `exitCells_total`: a sum over the cells, written out by block (`pathSum`, `auxSum`);
* `cells_one`: `Σ_c tab uH c = Σ_k W_k`, the per-round weights both blocks leave;
* `cells_iota`: `Σ_c tab uH c · h(rc_c) = Σ_k W'_k · h(rcF k)`, with the auxiliary ports 2 and 3's
  first twelve rounds moved onto the last twelve round constants, as `constantTail` computes;
* `cells_same`: `Σ_c tab uH c · tab vH c = sameR 15 · portsW + sameR 13 · portsN`;
* `cells_next`: `Σ_c tab uH c · tab vH c' = nextR 15 30 · portsW + extraN + nextR 13 31 · portsN`.

Everything holds at every point of length 20, in the gate field.
-/

namespace Dreggference.Evm.P3ExitCellSums
open Dsig.Piop CommRingOps LawfulCommRing
open Dreggference.Evm.P3OrdinaryTape
open scoped Dreggference.Evm.P3OrdinaryTape
open Dreggference.Evm.P3ExitGraph (state roundsOf rcAt roundList short)
open Dreggference.Evm.P3ExitTape (exitCells)
open Dreggference.Evm.P3GateField (F)
open Dreggference.Evm.P3PolyNorm (Px px_eq two_F)
open Dreggference.Evm.P3ExitBlocksRun (rw mB portsW hi2 portsN sameR nextR extraN)
open PanZk.Keccak.Keccak256Slab (rcF)
set_option autoImplicit false

/-! ## The cells, by block -/

section Blocks
variable {R : Type} [LawfulCommRing R]

/-- The path block: port `p < 16`, round `r`, its successor (terminal cell row 30). -/
def pathSum (Φ : Nat → Nat → BitVec 64 → R) : R :=
  total ((List.range 16).map fun p => total ((List.range 24).map fun r =>
    Φ (16 * r + p) (16 * (if r + 1 < 24 then r + 1 else 30) + p) (rcF r)))

/-- One auxiliary port: position `k`, rows `o ..< o + n`, terminal row `term`, round constants from
`ro`. -/
def auxSum (Φ : Nat → Nat → BitVec 64 → R) (k o n term ro : Nat) : R :=
  total ((List.range n).map fun r =>
    Φ (384 + 4 * (o + r) + k) (384 + 4 * (if r + 1 < n then o + r + 1 else term) + k) (rcF (ro + r)))

/-- The inner sum of one port of `roundList`. -/
def inn (Φ : Nat → Nat → BitVec 64 → R) (p : Nat) : R :=
  total ((List.range (roundsOf p)).map fun r =>
    if p < 22 then Φ (state p r) (state p (r + 1)) (rcAt p r) else zero)

theorem inn_aux (Φ : Nat → Nat → BitVec 64 → R) (p k o n term ro : Nat) (hp : p < 22) (hn : roundsOf p = n)
    (hs : ∀ r, r < n → state p r = 384 + 4 * (o + r) + k) (ht : state p n = 384 + 4 * term + k)
    (hrc : ∀ r, rcAt p r = rcF (ro + r)) : inn Φ p = auxSum Φ k o n term ro := by
  unfold inn auxSum
  rw [hn]
  refine total_map_congr fun r hr => ?_
  have hr := List.mem_range.1 hr
  rw [if_pos hp, hs r hr, hrc]
  congr 2
  by_cases h : r + 1 < n
  · rw [if_pos h, hs (r + 1) h]; omega
  · rw [if_neg h, show r + 1 = n by omega, ht]

theorem inn_path (Φ : Nat → Nat → BitVec 64 → R) (p : Nat) (hp : p < 16) :
    inn Φ p = total ((List.range 24).map fun r =>
      Φ (16 * r + p) (16 * (if r + 1 < 24 then r + 1 else 30) + p) (rcF r)) := by
  have hs : short p = false := by unfold short; simp; omega
  have hn : roundsOf p = 24 := by unfold roundsOf; rw [hs]; rfl
  unfold inn
  rw [hn]
  refine total_map_congr fun r hr => ?_
  have hr := List.mem_range.1 hr
  rw [if_pos (by omega)]
  unfold state rcAt
  rw [if_pos hp, if_pos hp, if_pos hr, hs]
  congr 2
  · by_cases h : r + 1 < 24
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
  · simp

theorem inn_zero (Φ : Nat → Nat → BitVec 64 → R) (p : Nat) (hp : 22 ≤ p) : inn Φ p = zero :=
  total_map_zero _ _ fun r _ => if_neg (by omega)

/-- **A sum over ExitP's round cells, by block.** -/
theorem exitCells_total (Φ : Nat → Nat → BitVec 64 → R) :
    total (exitCells.map fun x => Φ x.1 x.2.1 x.2.2) =
      add (add (add (auxSum Φ 2 0 12 30 12) (auxSum Φ 3 0 12 30 12))
          (add (auxSum Φ 0 0 24 31 0) (auxSum Φ 1 0 24 31 0)))
        (add (pathSum Φ) (add (auxSum Φ 2 12 12 31 12) (auxSum Φ 3 12 12 31 12))) := by
  have e : total (exitCells.map fun x => Φ x.1 x.2.1 x.2.2) =
      total (([18, 19, 16, 17] ++ List.range 16 ++ [20, 21, 22, 23]).map (inn Φ)) := by
    unfold exitCells
    rw [List.map_map, total_filter]
    unfold roundList
    rw [total_flatMap]
    refine total_map_congr fun p _ => ?_
    unfold inn
    rw [List.map_map]
    refine total_map_congr fun r _ => ?_
    simp only [Function.comp_apply, decide_eq_true_eq]
  rw [e]
  simp only [List.map_append, List.map_cons, List.map_nil, total_append, total_cons, total_nil]
  rw [inn_zero Φ 22 (by decide), inn_zero Φ 23 (by decide),
    inn_aux Φ 18 2 0 12 30 12 (by decide) rfl (fun r hr => by
      unfold state; rw [if_neg (by decide), if_neg (by unfold roundsOf short; simp; omega)]; simp) rfl
      fun r => rfl,
    inn_aux Φ 19 3 0 12 30 12 (by decide) rfl (fun r hr => by
      unfold state; rw [if_neg (by decide), if_neg (by unfold roundsOf short; simp; omega)]; simp) rfl
      fun r => rfl,
    inn_aux Φ 16 0 0 24 31 0 (by decide) rfl (fun r hr => by
      unfold state; rw [if_neg (by decide), if_neg (by unfold roundsOf short; simp; omega)]; simp) rfl
      fun r => rfl,
    inn_aux Φ 17 1 0 24 31 0 (by decide) rfl (fun r hr => by
      unfold state; rw [if_neg (by decide), if_neg (by unfold roundsOf short; simp; omega)]; simp) rfl
      fun r => rfl,
    inn_aux Φ 20 2 12 12 31 12 (by decide) rfl (fun r hr => by
      unfold state; rw [if_neg (by decide), if_neg (by unfold roundsOf short; simp; omega)]; simp; omega) rfl
      fun r => rfl,
    inn_aux Φ 21 3 12 12 31 12 (by decide) rfl (fun r hr => by
      unfold state; rw [if_neg (by decide), if_neg (by unfold roundsOf short; simp; omega)]; simp; omega) rfl
      fun r => rfl,
    total_map_congr fun p hp => inn_path Φ p (List.mem_range.1 hp)]
  simp only [add_zero]
  unfold pathSum
  ac_rfl

end Blocks

#assert_std_axioms exitCells_total

/-! ## Equality tables over a whole range -/

section Tabs
variable {R : Type} [LawfulCommRing R] (two : ∀ x : R, add x x = zero)
include two

omit two in
theorem pow_succ2 (n : Nat) : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]

/-- An equality table sums to one over its range. -/
theorem tab_sum_one : ∀ P : List R, total ((List.range (2 ^ P.length)).map (tab P)) = one
  | [] => by show add (one : R) zero = one; exact add_zero _
  | x :: xs => by
    rw [List.length_cons, pow_succ2, total_range_double]
    rw [total_map_congr (g := tab xs) fun k _ => by
      rw [tab_even, tab_odd, ← right_distrib, add_assoc, two, add_zero, LawfulCommRing.one_mul]]
    exact tab_sum_one xs

/-- Two equality tables' inner product over the range is `Π (1 + x_i + y_i)`. -/
theorem tab_dot : ∀ P Q : List R, P.length = Q.length →
    total ((List.range (2 ^ P.length)).map fun p => mul (tab P p) (tab Q p)) =
      (List.zipWith (fun x y => add one (add x y)) P Q).foldr mul one
  | [], [], _ => by show add (mul (one : R) one) zero = one; rw [add_zero, LawfulCommRing.one_mul]
  | x :: xs, y :: ys, h => by
    have h' : xs.length = ys.length := by simpa using h
    rw [List.length_cons, pow_succ2, total_range_double]
    rw [total_map_congr (g := fun k => mul (add one (add x y)) (mul (tab xs k) (tab ys k))) fun k _ => by
      rw [tab_even, tab_odd, tab_even, tab_odd]
      exact px_eq two (fun i => [x, y, tab xs k, tab ys k].getD i zero)
        (.a (.m (.m (.a .o (.v 0)) (.v 2)) (.m (.a .o (.v 1)) (.v 3))) (.m (.m (.v 0) (.v 2)) (.m (.v 1) (.v 3))))
        (.m (.a .o (.a (.v 0) (.v 1))) (.m (.v 2) (.v 3))) (by decide +kernel)]
    rw [total_map_mul_left, tab_dot xs ys h']
    rfl

end Tabs

#assert_std_axioms tab_sum_one tab_dot

/-! ## The blocks' factors -/

section Factors
variable (u : List F) (hu : u.length = 20)
include hu

theorem take4 : (u.drop 11).take 4 = [u.getD 11 zero, u.getD 12 zero, u.getD 13 zero, u.getD 14 zero] := by
  match u, hu with
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ => rfl

theorem take2 : (u.drop 11).take 2 = [u.getD 11 zero, u.getD 12 zero] := by
  match u, hu with
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ => rfl

theorem drop18 : u.drop 18 = [u.getD 18 zero, u.getD 19 zero] := by
  match u, hu with
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ => rfl

/-- A path cell's weight: the port's times the round's. -/
theorem tab_path (p r : Nat) (hp : p < 16) :
    tab (u.drop 11) (16 * r + p) = mul (tab ((u.drop 11).take 4) p) (rw u 15 r) := by
  rw [tab_split (u.drop 11) 4 (by simp [hu]), show (16 * r + p) % 2 ^ 4 = p by omega,
    show (16 * r + p) / 2 ^ 4 = r by omega, List.drop_drop]
  unfold rw
  rw [show (u.drop 15).take 5 = u.drop 15 from List.take_of_length_le (by simp [hu])]

/-- An auxiliary cell's weight: the port's, the round's and the two high coordinates'. -/
theorem tab_aux (k m : Nat) (hk : k < 4) (hm : m < 32) :
    tab (u.drop 11) (384 + 4 * m + k) = mul (tab ((u.drop 11).take 2) k) (mul (rw u 13 m) (hi2 u)) := by
  rw [tab_split (u.drop 11) 2 (by simp [hu]), show (384 + 4 * m + k) % 2 ^ 2 = k by omega,
    show (384 + 4 * m + k) / 2 ^ 2 = 96 + m by omega, List.drop_drop,
    tab_split (u.drop (11 + 2)) 5 (by simp [hu]), show (96 + m) % 2 ^ 5 = m by omega,
    show (96 + m) / 2 ^ 5 = 3 by omega, List.drop_drop, show 11 + 2 + 5 = 18 from rfl, drop18 u hu]
  show _ = mul _ (mul _ (mul (u.getD 18 zero) (u.getD 19 zero)))
  rw [show tab [u.getD 18 zero, u.getD 19 zero] 3 = mul (u.getD 18 zero) (mul (u.getD 19 zero) one) from rfl,
    LawfulCommRing.mul_one]
  rfl

/-- The path block's factor. -/
theorem path_fac (X Q : Nat → F) (f : Nat → Nat → F)
    (hf : ∀ p r, p < 16 → r < 24 → f p r = mul (tab (u.drop 11) (16 * r + p)) (mul (X p) (Q r))) :
    total ((List.range 16).map fun p => total ((List.range 24).map fun r => f p r)) =
      mul (total ((List.range 16).map fun p => mul (tab ((u.drop 11).take 4) p) (X p)))
        (total ((List.range 24).map fun r => mul (rw u 15 r) (Q r))) := by
  rw [← total_map_mul_right]
  refine total_map_congr fun p hp => ?_
  rw [← total_map_mul_left]
  refine total_map_congr fun r hr => ?_
  rw [hf p r (List.mem_range.1 hp) (List.mem_range.1 hr), tab_path u hu p r (List.mem_range.1 hp)]
  ac_rfl

/-- An auxiliary port's factor. -/
theorem aux_fac (k o n : Nat) (hk : k < 4) (hon : o + n ≤ 32) (X : F) (Q : Nat → F) (f : Nat → F)
    (hf : ∀ r, r < n → f r = mul (tab (u.drop 11) (384 + 4 * (o + r) + k)) (mul X (Q r))) :
    total ((List.range n).map f) =
      mul (mul (mul (tab ((u.drop 11).take 2) k) X) (hi2 u))
        (total ((List.range n).map fun r => mul (rw u 13 (o + r)) (Q r))) := by
  rw [← total_map_mul_left]
  refine total_map_congr fun r hr => ?_
  have hr := List.mem_range.1 hr
  rw [hf r hr, tab_aux u hu k (o + r) hk (by omega)]
  ac_rfl

end Factors

#assert_std_axioms tab_path tab_aux path_fac aux_fac

/-! ## The four sums -/

section Sums
variable (u : List F) (hu : u.length = 20)
include hu

theorem pathSum_fac (Φ : Nat → Nat → BitVec 64 → F) (X Q : Nat → F)
    (hΦ : ∀ p r, p < 16 → r < 24 → Φ (16 * r + p) (16 * (if r + 1 < 24 then r + 1 else 30) + p) (rcF r) =
      mul (tab (u.drop 11) (16 * r + p)) (mul (X p) (Q r))) :
    pathSum Φ = mul (total ((List.range 16).map fun p => mul (tab ((u.drop 11).take 4) p) (X p)))
      (total ((List.range 24).map fun r => mul (rw u 15 r) (Q r))) :=
  path_fac u hu X Q _ hΦ

theorem auxSum_fac (Φ : Nat → Nat → BitVec 64 → F) (k o n term ro : Nat) (hk : k < 4) (hon : o + n ≤ 32)
    (X : F) (Q : Nat → F)
    (hΦ : ∀ r, r < n → Φ (384 + 4 * (o + r) + k) (384 + 4 * (if r + 1 < n then o + r + 1 else term) + k)
      (rcF (ro + r)) = mul (tab (u.drop 11) (384 + 4 * (o + r) + k)) (mul X (Q r))) :
    auxSum Φ k o n term ro = mul (mul (mul (tab ((u.drop 11).take 2) k) X) (hi2 u))
      (total ((List.range n).map fun r => mul (rw u 13 (o + r)) (Q r))) :=
  aux_fac u hu k o n hk hon X Q _ hΦ

theorem sumP : total ((List.range 16).map (tab ((u.drop 11).take 4))) = one := by
  have := tab_sum_one two_F ((u.drop 11).take 4)
  rw [take4 u hu] at this ⊢
  exact this

omit hu in
theorem s24 (f : Nat → F) : total ((List.range 24).map f) =
    add (total ((List.range 12).map f)) (total ((List.range 12).map fun i => f (12 + i))) :=
  total_range_add 12 12 f

omit hu in
theorem tab2_0 (a b : F) : tab [a, b] 0 = mul (add one a) (mul (add one b) one) := rfl
omit hu in
theorem tab2_1 (a b : F) : tab [a, b] 1 = mul a (mul (add one b) one) := rfl
omit hu in
theorem tab2_2 (a b : F) : tab [a, b] 2 = mul (add one a) (mul b one) := rfl
omit hu in
theorem tab2_3 (a b : F) : tab [a, b] 3 = mul a (mul b one) := rfl

/-- **The cells' weights** sum to the per-round weights both blocks leave. -/
theorem cells_one :
    total (exitCells.map fun x => tab (u.drop 11) x.1) =
      total ((List.range 24).map fun k => add (rw u 15 k) (mul (rw u 13 k) (hi2 u))) := by
  refine (exitCells_total (fun c (_ : Nat) (_ : BitVec 64) => tab (u.drop 11) c)).trans ?_
  have hA : ∀ k o n term ro, k < 4 → o + n ≤ 32 → auxSum (fun c (_ : Nat) (_ : BitVec 64) => tab (u.drop 11) c)
      k o n term ro = mul (mul (mul (tab ((u.drop 11).take 2) k) one) (hi2 u))
        (total ((List.range n).map fun r => mul (rw u 13 (o + r)) one)) := fun k o n term ro hk hon =>
    auxSum_fac u hu _ k o n term ro hk hon one (fun _ => one) fun r _ => by
      show _ = mul _ (mul one one); rw [LawfulCommRing.mul_one, LawfulCommRing.mul_one]
  rw [pathSum_fac u hu _ (fun _ => one) (fun _ => one) fun p r _ _ => by
      show _ = mul _ (mul one one); rw [LawfulCommRing.mul_one, LawfulCommRing.mul_one],
    hA 2 0 12 30 12 (by decide) (by decide), hA 3 0 12 30 12 (by decide) (by decide),
    hA 0 0 24 31 0 (by decide) (by decide), hA 1 0 24 31 0 (by decide) (by decide),
    hA 2 12 12 31 12 (by decide) (by decide), hA 3 12 12 31 12 (by decide) (by decide)]
  simp only [LawfulCommRing.mul_one, Nat.zero_add]
  rw [sumP u hu, s24 (rw u 13), total_map_add, total_map_mul_right, s24 (rw u 13), take2 u hu,
    tab2_0, tab2_1, tab2_2, tab2_3]
  exact px_eq two_F (fun i => [u.getD 11 zero, u.getD 12 zero, hi2 u, total ((List.range 24).map (rw u 15)),
      total ((List.range 12).map (rw u 13)), total ((List.range 12).map fun i => rw u 13 (12 + i))].getD i zero)
    (let t : Nat → Px := fun k => match k with
        | 0 => .m (.a .o (.v 0)) (.m (.a .o (.v 1)) .o) | 1 => .m (.v 0) (.m (.a .o (.v 1)) .o)
        | 2 => .m (.a .o (.v 0)) (.m (.v 1) .o) | _ => .m (.v 0) (.m (.v 1) .o)
      let A : Nat → Px → Px := fun k X => .m (.m (t k) (.v 2)) X
      .a (.a (.a (A 2 (.v 4)) (A 3 (.v 4))) (.a (A 0 (.a (.v 4) (.v 5))) (A 1 (.a (.v 4) (.v 5)))))
        (.a (.m .o (.v 3)) (.a (A 2 (.v 5)) (A 3 (.v 5)))))
    (.a (.v 3) (.m (.a (.v 4) (.v 5)) (.v 2))) (by decide +kernel)

/-- **The cells' round constants**: `Σ_c tab uH c · h(rc_c)` is the per-round weights against the
round constants, with the auxiliary ports 2 and 3's first twelve rounds (constants `12 ..< 24`)
moved onto the last twelve. -/
theorem cells_iota (h : BitVec 64 → F) :
    total (exitCells.map fun x => mul (tab (u.drop 11) x.1) (h x.2.2)) =
      total ((List.range 24).map fun k => mul (add (add (rw u 15 k) (mul (rw u 13 k) (hi2 u)))
        (mul (mul (hi2 u) (u.getD 12 zero)) (rw u 13 (k % 12)))) (h (rcF k))) := by
  refine (exitCells_total (fun c (_ : Nat) rc => mul (tab (u.drop 11) c) (h rc))).trans ?_
  have hA : ∀ k o n term ro, k < 4 → o + n ≤ 32 → auxSum (fun c (_ : Nat) rc => mul (tab (u.drop 11) c) (h rc))
      k o n term ro = mul (mul (mul (tab ((u.drop 11).take 2) k) one) (hi2 u))
        (total ((List.range n).map fun r => mul (rw u 13 (o + r)) (h (rcF (ro + r))))) :=
    fun k o n term ro hk hon =>
    auxSum_fac u hu _ k o n term ro hk hon one (fun r => h (rcF (ro + r))) fun r _ => by
      show _ = mul _ (mul one _); rw [LawfulCommRing.one_mul]
  rw [pathSum_fac u hu _ (fun _ => one) (fun r => h (rcF r)) fun p r _ _ => by
      show _ = mul _ (mul one _); rw [LawfulCommRing.one_mul],
    hA 2 0 12 30 12 (by decide) (by decide), hA 3 0 12 30 12 (by decide) (by decide),
    hA 0 0 24 31 0 (by decide) (by decide), hA 1 0 24 31 0 (by decide) (by decide),
    hA 2 12 12 31 12 (by decide) (by decide), hA 3 12 12 31 12 (by decide) (by decide)]
  simp only [LawfulCommRing.mul_one, Nat.zero_add]
  rw [sumP u hu, s24 (fun r => mul (rw u 13 r) (h (rcF r)))]
  have hR : total ((List.range 24).map fun k => mul (add (add (rw u 15 k) (mul (rw u 13 k) (hi2 u)))
        (mul (mul (hi2 u) (u.getD 12 zero)) (rw u 13 (k % 12)))) (h (rcF k))) =
      add (add (total ((List.range 24).map fun r => mul (rw u 15 r) (h (rcF r))))
          (mul (hi2 u) (add (total ((List.range 12).map fun r => mul (rw u 13 r) (h (rcF r))))
            (total ((List.range 12).map fun i => mul (rw u 13 (12 + i)) (h (rcF (12 + i))))))))
        (mul (mul (hi2 u) (u.getD 12 zero)) (add (total ((List.range 12).map fun r => mul (rw u 13 r) (h (rcF r))))
          (total ((List.range 12).map fun r => mul (rw u 13 r) (h (rcF (12 + r))))))) := by
    rw [total_map_congr (g := fun k => add (add (mul (rw u 15 k) (h (rcF k))) (mul (hi2 u) (mul (rw u 13 k) (h (rcF k)))))
        (mul (mul (hi2 u) (u.getD 12 zero)) (mul (rw u 13 (k % 12)) (h (rcF k))))) fun k _ => by
      rw [right_distrib, right_distrib]; ac_rfl]
    rw [total_map_add, total_map_add, total_map_mul_left, total_map_mul_left,
      s24 (fun r => mul (rw u 13 r) (h (rcF r))), s24 (fun r => mul (rw u 13 (r % 12)) (h (rcF r))),
      total_map_congr (l := List.range 12) (f := fun r => mul (rw u 13 (r % 12)) (h (rcF r)))
        (g := fun r => mul (rw u 13 r) (h (rcF r))) fun r hr => by rw [Nat.mod_eq_of_lt (List.mem_range.1 hr)],
      total_map_congr (l := List.range 12) (f := fun i => mul (rw u 13 ((12 + i) % 12)) (h (rcF (12 + i))))
        (g := fun r => mul (rw u 13 r) (h (rcF (12 + r)))) fun r hr => by
          rw [show (12 + r) % 12 = r by have := List.mem_range.1 hr; omega]]
  rw [hR, take2 u hu, tab2_0, tab2_1, tab2_2, tab2_3]
  exact px_eq two_F (fun i => [u.getD 11 zero, u.getD 12 zero, hi2 u,
      total ((List.range 24).map fun r => mul (rw u 15 r) (h (rcF r))),
      total ((List.range 12).map fun r => mul (rw u 13 r) (h (rcF r))),
      total ((List.range 12).map fun i => mul (rw u 13 (12 + i)) (h (rcF (12 + i)))),
      total ((List.range 12).map fun r => mul (rw u 13 r) (h (rcF (12 + r))))].getD i zero)
    (let t : Nat → Px := fun k => match k with
        | 0 => .m (.a .o (.v 0)) (.m (.a .o (.v 1)) .o) | 1 => .m (.v 0) (.m (.a .o (.v 1)) .o)
        | 2 => .m (.a .o (.v 0)) (.m (.v 1) .o) | _ => .m (.v 0) (.m (.v 1) .o)
      let A : Nat → Px → Px := fun k X => .m (.m (t k) (.v 2)) X
      .a (.a (.a (A 2 (.v 6)) (A 3 (.v 6))) (.a (A 0 (.a (.v 4) (.v 5))) (A 1 (.a (.v 4) (.v 5)))))
        (.a (.m .o (.v 3)) (.a (A 2 (.v 5)) (A 3 (.v 5)))))
    (.a (.a (.v 3) (.m (.v 2) (.a (.v 4) (.v 5)))) (.m (.m (.v 2) (.v 1)) (.a (.v 4) (.v 6)))) (by decide +kernel)

end Sums

section Pairs
variable (u v : List F) (hu : u.length = 20) (hv : v.length = 20)
include hu hv

/-- The path ports' agreement. -/
theorem sumPW : total ((List.range 16).map fun p => mul (tab ((u.drop 11).take 4) p) (tab ((v.drop 11).take 4) p)) =
    portsW u v := by
  have := tab_dot two_F ((u.drop 11).take 4) ((v.drop 11).take 4) (by simp [hu, hv])
  rw [take4 u hu, take4 v hv] at this ⊢
  refine this.trans ?_
  let m : Nat → Px := fun i => .a .o (.a (.v i) (.v (4 + i)))
  exact px_eq two_F (fun i => [u.getD 11 zero, u.getD 12 zero, u.getD 13 zero, u.getD 14 zero,
      v.getD 11 zero, v.getD 12 zero, v.getD 13 zero, v.getD 14 zero].getD i zero)
    (.m (m 0) (.m (m 1) (.m (m 2) (.m (m 3) .o)))) (.m (.m (m 0) (m 1)) (.m (m 2) (m 3))) (by decide +kernel)

/-- **The cells' agreement** is the two blocks' same-round sums weighted by their ports. -/
theorem cells_same :
    total (exitCells.map fun x => mul (tab (u.drop 11) x.1) (tab (v.drop 11) x.1)) =
      add (mul (sameR u v 15) (portsW u v)) (mul (sameR u v 13) (portsN u v)) := by
  refine (exitCells_total (fun c (_ : Nat) (_ : BitVec 64) => mul (tab (u.drop 11) c) (tab (v.drop 11) c))).trans ?_
  have hA : ∀ k o n term ro, k < 4 → o + n ≤ 32 →
      auxSum (fun c (_ : Nat) (_ : BitVec 64) => mul (tab (u.drop 11) c) (tab (v.drop 11) c)) k o n term ro =
        mul (mul (mul (tab ((u.drop 11).take 2) k) (mul (tab ((v.drop 11).take 2) k) (hi2 v))) (hi2 u))
          (total ((List.range n).map fun r => mul (rw u 13 (o + r)) (rw v 13 (o + r)))) :=
    fun k o n term ro hk hon =>
    auxSum_fac u hu _ k o n term ro hk hon _ (fun r => rw v 13 (o + r)) fun r hr => by
      rw [tab_aux v hv k (o + r) hk (by omega)]
      ac_rfl
  rw [pathSum_fac u hu _ (tab ((v.drop 11).take 4)) (rw v 15) fun p r hp _ => by
      rw [tab_path v hv p r hp],
    hA 2 0 12 30 12 (by decide) (by decide), hA 3 0 12 30 12 (by decide) (by decide),
    hA 0 0 24 31 0 (by decide) (by decide), hA 1 0 24 31 0 (by decide) (by decide),
    hA 2 12 12 31 12 (by decide) (by decide), hA 3 12 12 31 12 (by decide) (by decide)]
  simp only [Nat.zero_add]
  rw [sumPW u v hu hv, s24 (fun r => mul (rw u 13 r) (rw v 13 r)),
    show sameR u v 13 = _ from s24 (fun r => mul (rw u 13 r) (rw v 13 r)), take2 u hu, take2 v hv]
  simp only [tab2_0, tab2_1, tab2_2, tab2_3]
  exact px_eq two_F (fun i => [u.getD 11 zero, u.getD 12 zero, v.getD 11 zero, v.getD 12 zero, hi2 u, hi2 v,
      portsW u v, sameR u v 15,
      total ((List.range 12).map fun r => mul (rw u 13 r) (rw v 13 r)),
      total ((List.range 12).map fun i => mul (rw u 13 (12 + i)) (rw v 13 (12 + i)))].getD i zero)
    (let t : Nat → Nat → Px := fun b k => match k with
        | 0 => .m (.a .o (.v b)) (.m (.a .o (.v (b + 1))) .o) | 1 => .m (.v b) (.m (.a .o (.v (b + 1))) .o)
        | 2 => .m (.a .o (.v b)) (.m (.v (b + 1)) .o) | _ => .m (.v b) (.m (.v (b + 1)) .o)
      let A : Nat → Px → Px := fun k X => .m (.m (.m (t 0 k) (.m (t 2 k) (.v 5))) (.v 4)) X
      .a (.a (.a (A 2 (.v 8)) (A 3 (.v 8))) (.a (A 0 (.a (.v 8) (.v 9))) (A 1 (.a (.v 8) (.v 9)))))
        (.a (.m (.v 6) (.v 7)) (.a (A 2 (.v 9)) (A 3 (.v 9)))))
    (.a (.m (.v 7) (.v 6)) (.m (.a (.v 8) (.v 9))
      (.m (.m (.a .o (.a (.v 0) (.v 2))) (.a .o (.a (.v 1) (.v 3)))) (.m (.v 4) (.v 5))))) (by decide +kernel)

omit hu hv in
theorem last11 (f g : Nat → F) (h : ∀ r, r < 11 → f r = g r) :
    total ((List.range 12).map f) = add (total ((List.range 11).map g)) (f 11) := by
  rw [total_range_succ, total_map_congr fun r hr => h r (List.mem_range.1 hr)]

/-- **The cells' successor agreement** is the two blocks' successor sums weighted by their ports,
plus the auxiliary ports 2 and 3's successor at the end of their first twelve rounds. -/
theorem cells_next :
    total (exitCells.map fun x => mul (tab (u.drop 11) x.1) (tab (v.drop 11) x.2.1)) =
      add (add (mul (nextR u v 15 30) (portsW u v)) (extraN u v)) (mul (nextR u v 13 31) (portsN u v)) := by
  refine (exitCells_total (fun c c' (_ : BitVec 64) => mul (tab (u.drop 11) c) (tab (v.drop 11) c'))).trans ?_
  have hA : ∀ k o n term ro, k < 4 → o + n ≤ 32 → term < 32 →
      auxSum (fun c c' (_ : BitVec 64) => mul (tab (u.drop 11) c) (tab (v.drop 11) c')) k o n term ro =
        mul (mul (mul (tab ((u.drop 11).take 2) k) (mul (tab ((v.drop 11).take 2) k) (hi2 v))) (hi2 u))
          (total ((List.range n).map fun r => mul (rw u 13 (o + r)) (rw v 13 (if r + 1 < n then o + r + 1 else term)))) :=
    fun k o n term ro hk hon ht =>
    auxSum_fac u hu _ k o n term ro hk hon _ (fun r => rw v 13 (if r + 1 < n then o + r + 1 else term)) fun r hr => by
      rw [tab_aux v hv k (if r + 1 < n then o + r + 1 else term) hk (by split <;> omega)]
      ac_rfl
  rw [pathSum_fac u hu _ (tab ((v.drop 11).take 4)) (fun r => rw v 15 (if r + 1 < 24 then r + 1 else 30))
      fun p r hp _ => by
          rw [tab_path v hv p _ hp],
    hA 2 0 12 30 12 (by decide) (by decide) (by decide), hA 3 0 12 30 12 (by decide) (by decide) (by decide),
    hA 0 0 24 31 0 (by decide) (by decide) (by decide), hA 1 0 24 31 0 (by decide) (by decide) (by decide),
    hA 2 12 12 31 12 (by decide) (by decide) (by decide), hA 3 12 12 31 12 (by decide) (by decide) (by decide)]
  simp only [Nat.zero_add]
  let P1 := total ((List.range 11).map fun r => mul (rw u 13 r) (rw v 13 (r + 1)))
  let P2 := total ((List.range 11).map fun i => mul (rw u 13 (12 + i)) (rw v 13 (12 + i + 1)))
  have e16 : total ((List.range 24).map fun r => mul (rw u 13 r) (rw v 13 (if r + 1 < 24 then r + 1 else 31))) =
      add (add P1 (mul (rw u 13 11) (rw v 13 12))) (add P2 (mul (rw u 13 23) (rw v 13 31))) := by
    rw [s24, last11 _ (fun r => mul (rw u 13 r) (rw v 13 (r + 1))) fun r hr => by rw [if_pos (by omega)],
      last11 _ (fun i => mul (rw u 13 (12 + i)) (rw v 13 (12 + i + 1))) fun r hr => by rw [if_pos (by omega)]]
    rfl
  have e18 : total ((List.range 12).map fun r => mul (rw u 13 r) (rw v 13 (if r + 1 < 12 then r + 1 else 30))) =
      add P1 (mul (rw u 13 11) (rw v 13 30)) := by
    rw [last11 _ (fun r => mul (rw u 13 r) (rw v 13 (r + 1))) fun r hr => by rw [if_pos (by omega)]]
    rfl
  have e20 : total ((List.range 12).map fun r => mul (rw u 13 (12 + r))
      (rw v 13 (if r + 1 < 12 then 12 + r + 1 else 31))) = add P2 (mul (rw u 13 23) (rw v 13 31)) := by
    rw [last11 _ (fun i => mul (rw u 13 (12 + i)) (rw v 13 (12 + i + 1))) fun r hr => by rw [if_pos (by omega)]]
    rfl
  have e15 : total ((List.range 24).map fun r => mul (rw u 15 r) (rw v 15 (if r + 1 < 24 then r + 1 else 30))) =
      add (total ((List.range 23).map fun r => mul (rw u 15 r) (rw v 15 (r + 1)))) (mul (rw u 15 23) (rw v 15 30)) := by
    rw [total_range_succ, total_map_congr fun r hr => by rw [if_pos (by have := List.mem_range.1 hr; omega)]]
    rfl
  have n15 : nextR u v 15 30 = add (add (total ((List.range 23).map fun r => mul (rw u 15 r) (rw v 15 (r + 1))))
      (mul (rw u 15 23) (rw v 15 24))) (mul (rw u 15 23) (add (rw v 15 24) (rw v 15 30))) := by
    unfold nextR
    rw [total_range_succ]
  have n13 : nextR u v 13 31 = add (add (add P1 (mul (rw u 13 11) (rw v 13 12))) (add P2 (mul (rw u 13 23) (rw v 13 24))))
      (mul (rw u 13 23) (add (rw v 13 24) (rw v 13 31))) := by
    unfold nextR
    rw [s24, last11 _ (fun r => mul (rw u 13 r) (rw v 13 (r + 1))) fun r _ => rfl,
      last11 _ (fun i => mul (rw u 13 (12 + i)) (rw v 13 (12 + i + 1))) fun r _ => rfl]
  rw [sumPW u v hu hv, e16, e18, e20, e15, n15, n13, take2 u hu, take2 v hv]
  simp only [tab2_0, tab2_1, tab2_2, tab2_3]
  exact px_eq two_F (fun i => [u.getD 11 zero, u.getD 12 zero, v.getD 11 zero, v.getD 12 zero, hi2 u, hi2 v,
      portsW u v, total ((List.range 23).map fun r => mul (rw u 15 r) (rw v 15 (r + 1))),
      rw u 15 23, rw v 15 24, rw v 15 30, P1, P2, rw u 13 11, rw u 13 23, rw v 13 12, rw v 13 24, rw v 13 30,
      rw v 13 31].getD i zero)
    (let t : Nat → Nat → Px := fun b k => match k with
        | 0 => .m (.a .o (.v b)) (.m (.a .o (.v (b + 1))) .o) | 1 => .m (.v b) (.m (.a .o (.v (b + 1))) .o)
        | 2 => .m (.a .o (.v b)) (.m (.v (b + 1)) .o) | _ => .m (.v b) (.m (.v (b + 1)) .o)
      let A : Nat → Px → Px := fun k X => .m (.m (.m (t 0 k) (.m (t 2 k) (.v 5))) (.v 4)) X
      let X18 : Px := .a (.v 11) (.m (.v 13) (.v 17))
      let X16 : Px := .a (.a (.v 11) (.m (.v 13) (.v 15))) (.a (.v 12) (.m (.v 14) (.v 18)))
      let X20 : Px := .a (.v 12) (.m (.v 14) (.v 18))
      .a (.a (.a (A 2 X18) (A 3 X18)) (.a (A 0 X16) (A 1 X16)))
        (.a (.m (.v 6) (.a (.v 7) (.m (.v 8) (.v 10)))) (.a (A 2 X20) (A 3 X20))))
    (let n15 : Px := .a (.a (.v 7) (.m (.v 8) (.v 9))) (.m (.v 8) (.a (.v 9) (.v 10)))
      let ex : Px := .m (.m (.m (.m (.v 4) (.v 1)) (.m (.v 5) (.v 3))) (.a .o (.a (.v 0) (.v 2))))
        (.m (.v 13) (.a (.v 15) (.v 17)))
      let n13 : Px := .a (.a (.a (.v 11) (.m (.v 13) (.v 15))) (.a (.v 12) (.m (.v 14) (.v 16))))
        (.m (.v 14) (.a (.v 16) (.v 18)))
      let pN : Px := .m (.m (.a .o (.a (.v 0) (.v 2))) (.a .o (.a (.v 1) (.v 3)))) (.m (.v 4) (.v 5))
      .a (.a (.m n15 (.v 6)) ex) (.m n13 pN)) (by decide +kernel)

end Pairs

#assert_std_axioms cells_one cells_iota sumPW cells_same cells_next

end Dreggference.Evm.P3ExitCellSums
