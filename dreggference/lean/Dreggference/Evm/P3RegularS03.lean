-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3NativeRegular
import Dreggference.Evm.P3PolyNorm
import Dreggference.Evm.P3S03Rounds

/-!
# What the S03 round evaluator's constant block computes

`P3NativeRegular.constantPart` writes at `0xac0` the round gates' share of the S03 program's
constant. Its inputs are the gate point's 22 coordinates at `0x400`, the lane weights (`eqs` of
`u[6:11]`) at `0x1000`, the round weights (`eqs` of `u[11:16]`) at `0x1800` and `γ²` at `0x9c0`.

* `s03Cells_sum`: a sum over S03's round cells splits by port block (the 42 full ports run rounds
  `0 ..< 24`, the six short ones rounds `12 ..< 24`) and by round half;
* `bitsVal_rc`: a round constant's bits on the bit point are the bits at `2^k - 1`, since iota
  sets no other;
* `constantPart_off`: the block leaves `krConstClosed s03Cells` at `0xac0`.

The block's polynomial identities are decided by `P3PolyNorm` in three parts: the bit weights
(`bitW`), the port and round sums (`sums`), and the assembly with the round constants (`close`).
-/

namespace Dreggference.Evm.P3RegularS03
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dreggference.Evm.P3OrdinaryTape
open scoped Dreggference.Evm.P3OrdinaryTape
open Dreggference.Evm.P3WideLine
open Dreggference.Evm.P3PolyNorm
open Dreggference.Evm.P3GateField (F)
open Dreggference.Evm.P3S03Graph (firstRound)
open PanZk.Keccak.Keccak256Slab (rcF)
set_option autoImplicit false

/-! ## Sums over the cells -/

section Cells
variable {R : Type} [LawfulIntegralDomain R]

theorem tab_cell32 (Rr P : List R) (hR : Rr.length = 5) (p t : Nat) (ht : t < 32) :
    tab (Rr ++ P) (32 * p + t) = mul (tab Rr t) (tab P p) := by
  rw [tab_append, hR, show (32 * p + t) % 2 ^ 5 = t by omega, show (32 * p + t) / 2 ^ 5 = p by omega]

theorem range'_24 : List.range' 0 24 = List.range 12 ++ (List.range 12).map (12 + ·) := by decide

theorem range'_12 : List.range' 12 12 = (List.range 12).map (12 + ·) := by decide

/-- **A sum over the cells** of a cell weight times a function of the round constant splits into
the full ports' first half and all ports' second half. -/
theorem s03Cells_sum (Rr P : List R) (hR : Rr.length = 5) (h : BitVec 64 → R) :
    total (s03Cells.map fun x => mul (tab (Rr ++ P) x.1) (h x.2.2)) =
      add (mul (total ((List.range 42).map (tab P))) (total ((List.range 12).map fun t => mul (tab Rr t) (h (rcF t)))))
        (mul (total ((List.range 48).map (tab P)))
          (total ((List.range 12).map fun t => mul (tab Rr (12 + t)) (h (rcF (12 + t)))))) := by
  generalize hS0 : total ((List.range 12).map fun t => mul (tab Rr t) (h (rcF t))) = S0
  generalize hS1 : total ((List.range 12).map fun t => mul (tab Rr (12 + t)) (h (rcF (12 + t)))) = S1
  have inner : ∀ p, total ((List.range' (firstRound p) (24 - firstRound p)).map fun t =>
      mul (tab (Rr ++ P) (32 * p + t)) (h (rcF t))) =
      mul (tab P p) (if p < 42 then add S0 S1 else S1) := fun p => by
    have e : ∀ l : List Nat, (∀ t ∈ l, t < 32) → total (l.map fun t => mul (tab (Rr ++ P) (32 * p + t)) (h (rcF t))) =
        mul (tab P p) (total (l.map fun t => mul (tab Rr t) (h (rcF t)))) := fun l hl => by
      rw [← total_map_mul_left]
      apply total_map_congr
      intro t ht
      rw [tab_cell32 Rr P hR p t (hl t ht)]
      ac_rfl
    have hfr : firstRound p = if p < 42 then 0 else 12 := by unfold firstRound; rfl
    rw [hfr]
    by_cases hp : p < 42
    · rw [if_pos hp, if_pos hp, show 24 - 0 = 24 from rfl, e _ fun t ht => by
        have := List.mem_range'_1.1 ht; omega, range'_24, List.map_append, total_append, List.map_map, ← hS0,
        ← hS1]
      rfl
    · rw [if_neg hp, if_neg hp, show 24 - 12 = 12 from rfl, e _ fun t ht => by
        have := List.mem_range'_1.1 ht; omega, range'_12, List.map_map, ← hS1]
      rfl
  unfold s03Cells
  rw [total_flatMap]
  simp only [List.map_map, Function.comp_def]
  rw [total_map_congr fun p _ => inner p, show (48 : Nat) = 42 + 6 from rfl, total_range_add, total_range_add]
  rw [total_map_congr (l := List.range 42) (g := fun p => add (mul (tab P p) S0) (mul (tab P p) S1)) fun p hp => by
      rw [if_pos (List.mem_range.1 hp), left_distrib],
    total_map_congr (l := List.range 6) (g := fun i => mul (tab P (42 + i)) S1) fun i _ => by
      rw [if_neg (by omega)],
    total_map_add, total_map_mul_right, total_map_mul_right, total_map_mul_right, right_distrib]
  ac_rfl

/-- The positions iota can set: `2^k - 1` for `k < 7`. -/
theorem rc_sparse : ∀ t : Fin 24, ∀ b : Fin 64, (rcF t.val).getLsbD b.val = true →
    b.val ∈ (List.range 7).map fun k => 2 ^ k - 1 := by decide

theorem iotaPos_nodup : ((List.range 7).map fun k => 2 ^ k - 1).Nodup := by decide

/-- **A round constant's bits on the bit point** are its bits at the positions iota sets. -/
theorem bitsVal_rc (two : ∀ x : R, add x x = zero) (U : List R) (hU : U.length = 6) (t : Nat) (ht : t < 24) :
    bitsVal U (rcF t) =
      total ((List.range 7).map fun k => if (rcF t).getLsbD (2 ^ k - 1) then tab U (2 ^ k - 1) else zero) := by
  let L := (List.range 7).map fun k => 2 ^ k - 1
  rw [bitsVal, ← sum_eq_mul_eq_mle, hU]
  rw [sumTo_congr (g := fun b => if b ∈ L then (if (rcF t).getLsbD b then tab U b else zero) else zero) _
    fun b hb => by
      rw [← tab_eq two]
      by_cases hm : b ∈ L
      · rw [if_pos hm]
        by_cases hc : (rcF t).getLsbD b
        · rw [if_pos hc, hc]; exact LawfulCommRing.mul_one _
        · rw [if_neg hc, Bool.eq_false_iff.2 hc]; exact mul_zero _
      · rw [if_neg hm]
        have : (rcF t).getLsbD b = false := Bool.eq_false_iff.2 fun hc =>
          hm (rc_sparse ⟨t, ht⟩ ⟨b, by simpa using hb⟩ hc)
        rw [this]; exact mul_zero _]
  rw [sumTo_mem _ _ L iotaPos_nodup fun n hn => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hn
    have := List.mem_range.1 hk
    have : 2 ^ k ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) (by omega)
    simp only [show (2 : Nat) ^ 6 = 64 from rfl] at this ⊢
    omega, List.map_map]
  rfl

end Cells

#assert_std_axioms s03Cells_sum bitsVal_rc

/-! ## The block's identities -/

/-- The block's stores, in order. -/
def cl : List Ln := match P3NativeRegular.constantPart with | .seq l => l | _ => []

theorem constantPart_eq : P3NativeRegular.constantPart = .seq cl := rfl

def Us : List Nat := (List.range 6).map fun i => 0x400 + 32 * i
def Rs : List Nat := (List.range 5).map fun i => 0x400 + 32 * (11 + i)
def Ps : List Nat := (List.range 6).map fun i => 0x400 + 32 * (16 + i)
def bitA (k : Nat) : Nat := 0x2000 + 32 * k
def utA (i : Nat) : Nat := 0x1800 + 32 * i
def ulA (j : Nat) : Nat := 0x1000 + 32 * j
def tA (k : Nat) : Nat := 0xc00 + 32 * k

/-- The bit weights: `bitW k` is the equality weight of `2^k - 1` on the bit point. -/
theorem bitW_nf : ∀ k : Fin 7, (toPx (lsub (.seq (cl.take 4)) .ld (bitA k))).nf = (Px.tab Us (2 ^ k.val - 1)).nf := by
  decide +kernel

theorem bitW_keepU : ∀ i : Fin 22, (toPx (lsub (.seq (cl.take 4)) .ld (0x400 + 32 * i.val))).nf =
    (Px.v (0x400 + 32 * i.val)).nf := by decide +kernel
theorem bitW_keepL : ∀ j : Fin 25, (toPx (lsub (.seq (cl.take 4)) .ld (ulA j))).nf = (Px.v (ulA j)).nf := by
  decide +kernel
theorem bitW_keepT : ∀ i : Fin 24, (toPx (lsub (.seq (cl.take 4)) .ld (utA i))).nf = (Px.v (utA i)).nf := by
  decide +kernel
theorem bitW_keepG : (toPx (lsub (.seq (cl.take 4)) .ld 0x9c0)).nf = (Px.v 0x9c0).nf := by decide +kernel

/-- The port, round and lane sums the block keeps in its slots. -/
theorem sums_nf :
    (toPx (lsub (.seq ((cl.drop 4).take 7)) .ld (tA 0))).nf = (Px.sum ((List.range 48).map (Px.tab Ps))).nf ∧
    (toPx (lsub (.seq ((cl.drop 4).take 7)) .ld (tA 2))).nf = (Px.sum ((List.range 42).map (Px.tab Ps))).nf ∧
    (toPx (lsub (.seq ((cl.drop 4).take 7)) .ld (tA 3))).nf = (Px.sum ((List.range 12).map (Px.tab Rs))).nf ∧
    (toPx (lsub (.seq ((cl.drop 4).take 7)) .ld (tA 4))).nf =
      (Px.sum ((List.range 12).map fun t => Px.tab Rs (12 + t))).nf ∧
    (toPx (lsub (.seq ((cl.drop 4).take 7)) .ld (tA 5))).nf = (Px.m (.v 0x9c0) (.v (ulA 0))).nf ∧
    (toPx (lsub (.seq ((cl.drop 4).take 7)) .ld (tA 6))).nf = (Px.sum ((List.range 25).map fun j => .v (ulA j))).nf := by
  decide +kernel

theorem sums_keepB : ∀ k : Fin 7, (toPx (lsub (.seq ((cl.drop 4).take 7)) .ld (bitA k))).nf = (Px.v (bitA k)).nf := by
  decide +kernel
theorem sums_keepT : ∀ i : Fin 24, (toPx (lsub (.seq ((cl.drop 4).take 7)) .ld (utA i))).nf = (Px.v (utA i)).nf := by
  decide +kernel

/-- The round constants' share of rounds `s ..< s + 12`: each round weight times the bit weights
of its constant's set bits. -/
def iotaPx (s : Nat) : Px :=
  Px.sum ((List.range 12).map fun i => .m (.v (utA (s + i)))
    (Px.sum ((List.range 7).map fun k => if (rcF (s + i)).getLsbD (2 ^ k - 1) then .v (bitA k) else .z)))

/-- The assembly: lanes times cells, plus `γ² L_0` times the cells' round constants. -/
def offPx : Px :=
  .a (.m (.v (tA 6)) (.a (.m (.v (tA 2)) (.v (tA 3))) (.m (.v (tA 0)) (.v (tA 4)))))
    (.m (.v (tA 5)) (.a (.m (.v (tA 2)) (iotaPx 0)) (.m (.v (tA 0)) (iotaPx 12))))

theorem off_nf : (toPx (lsub (.seq (cl.drop 11)) .ld 0xac0)).nf = offPx.nf := by decide +kernel

/-! ## The constant -/

theorem eval_ite (ρ : Nat → F) (c : Prop) [Decidable c] (a b : Px) :
    (if c then a else b).eval ρ = if c then a.eval ρ else b.eval ρ := by
  split <;> rfl

theorem run_seq (l : List Ln) (ρ : Nat → F) : Ln.run (.seq l) ρ = Ln.runs l ρ := rfl

theorem cl_split : cl = cl.take 4 ++ ((cl.drop 4).take 7 ++ cl.drop 11) := by
  conv => lhs; rw [← List.take_append_drop 4 cl, ← List.take_append_drop 7 (cl.drop 4)]
  rw [List.drop_drop]

theorem map_coords (ρ : Nat → F) (u : List F) (hu : u.length = 22)
    (hx : ∀ i, i < 22 → ρ (0x400 + 32 * i) = u.getD i zero) (o n : Nat) (hon : o + n ≤ 22) :
    ((List.range n).map fun i => ρ (0x400 + 32 * (o + i))) = (u.drop o).take n := by
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, List.length_take, List.length_drop]; omega
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
    have hi : i < n := by simpa using h1
    rw [hx _ (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    rfl

/-- **The constant block** leaves the round gates' constant in closed form at `0xac0`: from values
`ρ` holding the gate point's coordinates at `0x400`, the lane weights at `0x1000`, the round
weights at `0x1800` and `γ²` at `0x9c0`, `Ln.run constantPart ρ 0xac0` is
`krConstClosed s03Cells` at the point's bit, lane and cell coordinates. -/
theorem constantPart_off (ρ : Nat → F) (u : List F) (hu : u.length = 22) (g : F)
    (hx : ∀ i, i < 22 → ρ (0x400 + 32 * i) = u.getD i zero)
    (hL : ∀ j, j < 25 → ρ (ulA j) = tab ((u.drop 6).take 5) j)
    (hT : ∀ i, i < 24 → ρ (utA i) = tab ((u.drop 11).take 5) i)
    (hg : ρ 0x9c0 = mul g g) :
    Ln.run P3NativeRegular.constantPart ρ 0xac0 =
      krConstClosed s03Cells (u.take 6) ((u.drop 6).take 5) (u.drop 11) g := by
  -- the three parts
  let ρ1 := Ln.run (.seq (cl.take 4)) ρ
  let ρ2 := Ln.run (.seq ((cl.drop 4).take 7)) ρ1
  have hrun : Ln.run P3NativeRegular.constantPart ρ = Ln.run (.seq (cl.drop 11)) ρ2 := by
    rw [constantPart_eq, run_seq, run_seq]
    conv => lhs; rw [cl_split]
    rw [P3RoundLanes.runs_append, P3RoundLanes.runs_append]
    rfl
  rw [hrun]
  refine (ln_px ρ2 _ _ _ off_nf).trans ?_
  -- the values the assembly reads
  have k1 : ∀ a, (toPx (lsub (.seq (cl.take 4)) .ld a)).nf = (Px.v a).nf → ρ1 a = ρ a := fun a h =>
    ln_px ρ _ a (.v a) h
  have k2 : ∀ a, (toPx (lsub (.seq ((cl.drop 4).take 7)) .ld a)).nf = (Px.v a).nf → ρ2 a = ρ1 a := fun a h =>
    ln_px ρ1 _ a (.v a) h
  obtain ⟨n0, n2, n3, n4, n5, n6⟩ := sums_nf
  have coords : ∀ (o n : Nat), o + n ≤ 22 →
      ((List.range n).map fun i => 0x400 + 32 * (o + i)).map ρ1 = (u.drop o).take n := fun o n h => by
    rw [List.map_map, ← map_coords ρ u hu hx o n h]
    apply List.map_congr_left
    intro i hi
    have := List.mem_range.1 hi
    exact k1 _ (bitW_keepU ⟨o + i, by omega⟩)
  have hR : Rs.map ρ1 = (u.drop 11).take 5 := coords 11 5 (by decide)
  have hP : Ps.map ρ1 = u.drop 16 := by
    rw [Ps, coords 16 6 (by decide), List.take_of_length_le (by simp [hu])]
  have hU : Us.map ρ = u.take 6 := by
    have := map_coords ρ u hu hx 0 6 (by decide)
    simp only [List.drop_zero, Nat.zero_add] at this
    rw [← this, Us, List.map_map]
    rfl
  have v0 : ρ2 (tA 0) = total ((List.range 48).map (tab (u.drop 16))) := by
    refine (ln_px ρ1 _ _ _ n0).trans ?_
    rw [P3PolyNorm.eval_sum, List.map_map, ← hP]
    exact total_map_congr fun p _ => eval_tab ρ1 Ps p
  have v2 : ρ2 (tA 2) = total ((List.range 42).map (tab (u.drop 16))) := by
    refine (ln_px ρ1 _ _ _ n2).trans ?_
    rw [P3PolyNorm.eval_sum, List.map_map, ← hP]
    exact total_map_congr fun p _ => eval_tab ρ1 Ps p
  have v3 : ρ2 (tA 3) = total ((List.range 12).map fun t => mul (tab ((u.drop 11).take 5) t) one) := by
    refine (ln_px ρ1 _ _ _ n3).trans ?_
    rw [P3PolyNorm.eval_sum, List.map_map, ← hR]
    exact total_map_congr fun t _ => (eval_tab ρ1 Rs t).trans (LawfulCommRing.mul_one _).symm
  have v4 : ρ2 (tA 4) = total ((List.range 12).map fun t => mul (tab ((u.drop 11).take 5) (12 + t)) one) := by
    refine (ln_px ρ1 _ _ _ n4).trans ?_
    rw [P3PolyNorm.eval_sum, List.map_map, ← hR]
    exact total_map_congr fun t _ => (eval_tab ρ1 Rs (12 + t)).trans (LawfulCommRing.mul_one _).symm
  have v5 : ρ2 (tA 5) = mul (mul g g) (tab ((u.drop 6).take 5) 0) := by
    refine (ln_px ρ1 _ _ _ n5).trans ?_
    show mul (ρ1 0x9c0) (ρ1 (ulA 0)) = _
    rw [k1 _ bitW_keepG, k1 _ (bitW_keepL ⟨0, by decide⟩), hg, hL 0 (by decide)]
  have v6 : ρ2 (tA 6) = total ((List.range 25).map (tab ((u.drop 6).take 5))) := by
    refine (ln_px ρ1 _ _ _ n6).trans ?_
    rw [P3PolyNorm.eval_sum, List.map_map]
    exact total_map_congr fun j hj => by
      have := List.mem_range.1 hj
      show ρ1 (ulA j) = _
      rw [k1 _ (bitW_keepL ⟨j, this⟩), hL j this]
  have vT : ∀ i, i < 24 → ρ2 (utA i) = tab ((u.drop 11).take 5) i := fun i hi => by
    rw [k2 _ (sums_keepT ⟨i, hi⟩), k1 _ (bitW_keepT ⟨i, hi⟩), hT i hi]
  have vB : ∀ k, k < 7 → ρ2 (bitA k) = tab (u.take 6) (2 ^ k - 1) := fun k hk => by
    rw [k2 _ (sums_keepB ⟨k, hk⟩)]
    refine (ln_px ρ _ _ _ (bitW_nf ⟨k, hk⟩)).trans ?_
    rw [eval_tab, hU]
  have vI : ∀ s, s ≤ 12 → (iotaPx s).eval ρ2 =
      total ((List.range 12).map fun i => mul (tab ((u.drop 11).take 5) (s + i)) (bitsVal (u.take 6) (rcF (s + i)))) :=
    fun s hs => by
      rw [iotaPx, P3PolyNorm.eval_sum, List.map_map]
      apply total_map_congr
      intro i hi
      have hi := List.mem_range.1 hi
      have inner : Px.eval ρ2 (Px.sum ((List.range 7).map fun k =>
          if (rcF (s + i)).getLsbD (2 ^ k - 1) then Px.v (bitA k) else .z)) =
          total ((List.range 7).map fun k =>
            if (rcF (s + i)).getLsbD (2 ^ k - 1) then tab (u.take 6) (2 ^ k - 1) else zero) := by
        rw [P3PolyNorm.eval_sum, List.map_map]
        apply total_map_congr
        intro k hk
        rw [Function.comp_apply, eval_ite, show Px.eval ρ2 (Px.v (bitA k)) = ρ2 (bitA k) from rfl, vB k (List.mem_range.1 hk),
          show Px.eval ρ2 Px.z = zero from rfl]
      rw [Function.comp_apply]
      show mul (ρ2 (utA (s + i))) (Px.eval ρ2 (Px.sum _)) = _
      rw [vT _ (by omega), inner, ← bitsVal_rc two_F _ (by simp [hu]) _ (by omega)]
  -- the assembly
  show add (mul (ρ2 (tA 6)) (add (mul (ρ2 (tA 2)) (ρ2 (tA 3))) (mul (ρ2 (tA 0)) (ρ2 (tA 4)))))
    (mul (ρ2 (tA 5)) (add (mul (ρ2 (tA 2)) ((iotaPx 0).eval ρ2)) (mul (ρ2 (tA 0)) ((iotaPx 12).eval ρ2)))) = _
  rw [v0, v2, v3, v4, v5, v6, vI 0 (by decide), vI 12 (by decide)]
  have huH : u.drop 11 = (u.drop 11).take 5 ++ u.drop 16 := by
    conv => lhs; rw [← List.take_append_drop 5 (u.drop 11)]
    rw [List.drop_drop]
  have hRl : ((u.drop 11).take 5).length = 5 := by simp [hu]
  conv => rhs; rw [huH]
  unfold krConstClosed
  rw [total_map_congr (l := s03Cells) (g := fun x => mul (tab ((u.drop 11).take 5 ++ u.drop 16) x.1)
      ((fun _ => one) x.2.2)) fun x _ => (LawfulCommRing.mul_one _).symm,
    s03Cells_sum _ _ hRl (fun _ => one), s03Cells_sum _ _ hRl]
  simp only [Nat.zero_add]
  rw [mul_comm (total ((List.range 25).map (tab ((u.drop 6).take 5))))]

#assert_std_axioms bitW_nf sums_nf off_nf constantPart_off

end Dreggference.Evm.P3RegularS03
