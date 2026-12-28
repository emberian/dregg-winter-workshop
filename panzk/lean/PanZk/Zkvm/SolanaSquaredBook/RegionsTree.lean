-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.RegionsClimb

/-! # The regions of a key's whole place meet their contracts

`tree` is a level of 32 over one digit of the place, `nest` a leaf that more than one key is under, and `lone` the tree that another key's record is alone in. -/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {sponge : SpongeRel}

/-! ## Words of a place -/

theorem LeftOf.low {x : Dg} {q i : Nat} (h : LeftOf H x q i) : digit q (placeOf H i) = (x.a <<< 32 >>> 32).toNat := by
  have := x.a.isLt
  unfold LeftOf at h
  rw [show digit q (placeOf H i) = placeOf H i / 2 ^ (32 * q) % 2 ^ 32 from rfl, ← h, slot_shift]
  simp only [Dg.nat, Nat.reducePow] at *; omega

/-- A number of four words, 32 bits to the right. -/
def Dg.right (x : Dg) : Dg := ⟨x.a >>> 32 ||| x.b <<< 32, x.b >>> 32 ||| x.c <<< 32, x.c >>> 32 ||| x.d <<< 32, x.d >>> 32⟩

theorem funnel (x y : Word) : (x >>> 32 ||| y <<< 32).toNat = x.toNat / 2 ^ 32 + 2 ^ 32 * (y.toNat % 2 ^ 32) := by
  have hx := x.isLt
  have low : x.toNat / 2 ^ 32 < 2 ^ 32 := by simp only [Nat.reducePow] at *; omega
  rw [BitVec.toNat_or, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    show y.toNat * 2 ^ 32 % 2 ^ 64 = (y.toNat % 2 ^ 32) <<< 32 by rw [Nat.shiftLeft_eq]; simp only [Nat.reducePow]; omega, Nat.or_comm,
    ← Nat.shiftLeft_add_eq_or_of_lt low, Nat.shiftLeft_eq, Nat.add_comm, Nat.mul_comm]

theorem Dg.right_nat (x : Dg) : x.right.nat = x.nat / 2 ^ 32 := by
  have := x.a.isLt; have := x.b.isLt; have := x.c.isLt; have := x.d.isLt
  simp only [Dg.nat, Dg.right, funnel, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.reducePow] at *; omega

theorem LeftOf.right {x : Dg} {q i : Nat} (h : LeftOf H x q i) : LeftOf H x.right (q + 1) i := by
  unfold LeftOf at *
  rw [Dg.right_nat, h, Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.mul_add]

theorem leftOf_all (i : Nat) : LeftOf H (H Dg.zero (dgOf i)) 0 i := by simp [LeftOf, placeOf]

/-- The digit `q` of a number of four words. -/
def Dg.dig (x : Dg) (q : Word) : Word :=
  let w := if (q >>> 2).getLsbD 0 then (if (q >>> 1).getLsbD 0 then x.d else x.c) else (if (q >>> 1).getLsbD 0 then x.b else x.a)
  (if q.getLsbD 0 then w >>> 32 else w) <<< 32 >>> 32

theorem Dg.dig_nat (x : Dg) (q : Word) (h : q.toNat < 8) : (x.dig q).toNat = digit q.toNat x.nat := by
  have := x.a.isLt; have := x.b.isLt; have := x.c.isLt; have := x.d.isLt
  have cases : q.toNat = 0 ∨ q.toNat = 1 ∨ q.toNat = 2 ∨ q.toNat = 3 ∨ q.toNat = 4 ∨ q.toNat = 5 ∨ q.toNat = 6 ∨ q.toNat = 7 := by omega
  rcases cases with e | e | e | e | e | e | e | e
  · obtain rfl : q = 0#64 := BitVec.eq_of_toNat_eq e
    rw [e, show x.dig 0#64 = x.a <<< 32 >>> 32 from rfl, slot_shift]; simp only [digit, Dg.nat, Nat.reducePow, Nat.reduceMul] at *; omega
  · obtain rfl : q = 1#64 := BitVec.eq_of_toNat_eq e
    rw [e, show x.dig 1#64 = x.a >>> 32 <<< 32 >>> 32 from rfl, slot_shift, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; simp only [digit, Dg.nat, Nat.reducePow, Nat.reduceMul] at *; omega
  · obtain rfl : q = 2#64 := BitVec.eq_of_toNat_eq e
    rw [e, show x.dig 2#64 = x.b <<< 32 >>> 32 from rfl, slot_shift]; simp only [digit, Dg.nat, Nat.reducePow, Nat.reduceMul] at *; omega
  · obtain rfl : q = 3#64 := BitVec.eq_of_toNat_eq e
    rw [e, show x.dig 3#64 = x.b >>> 32 <<< 32 >>> 32 from rfl, slot_shift, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; simp only [digit, Dg.nat, Nat.reducePow, Nat.reduceMul] at *; omega
  · obtain rfl : q = 4#64 := BitVec.eq_of_toNat_eq e
    rw [e, show x.dig 4#64 = x.c <<< 32 >>> 32 from rfl, slot_shift]; simp only [digit, Dg.nat, Nat.reducePow, Nat.reduceMul] at *; omega
  · obtain rfl : q = 5#64 := BitVec.eq_of_toNat_eq e
    rw [e, show x.dig 5#64 = x.c >>> 32 <<< 32 >>> 32 from rfl, slot_shift, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; simp only [digit, Dg.nat, Nat.reducePow, Nat.reduceMul] at *; omega
  · obtain rfl : q = 6#64 := BitVec.eq_of_toNat_eq e
    rw [e, show x.dig 6#64 = x.d <<< 32 >>> 32 from rfl, slot_shift]; simp only [digit, Dg.nat, Nat.reducePow, Nat.reduceMul] at *; omega
  · obtain rfl : q = 7#64 := BitVec.eq_of_toNat_eq e
    rw [e, show x.dig 7#64 = x.d >>> 32 <<< 32 >>> 32 from rfl, slot_shift, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; simp only [digit, Dg.nat, Nat.reducePow, Nat.reduceMul] at *; omega

section
variable {mem : Heap} {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

theorem shiftD_bwp {x : DW} (hx : x.Lt n) :
    SemBWP mem sponge CallOk V g gVal n es (shiftD x) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧ o.v V = (x.v V).right) := by
  obtain ⟨_, _, _, _⟩ := hx
  unfold shiftD
  bstep a0 h1
  bstep a1 h2
  bstep a h3
  bstep b0 h4
  bstep b1 h5
  bstep b h6
  bstep c0 h7
  bstep c1 h8
  bstep c h9
  bstep d h10
  refine .pure fun _ _ _ => ⟨by omega, ⟨by wlt, by wlt, by wlt, by wlt⟩, ?_⟩
  simp only [DW.v, Dg.right, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]; rfl

theorem digitM_bwp {x : DW} {q : W .u64} (hx : x.Lt n) (hq : q.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (digitM x q) (fun o n' _ => n ≤ n' ∧ o.id < n' ∧ V o.id = (x.v V).dig (V q.id)) := by
  obtain ⟨_, _, _, _⟩ := hx
  unfold digitM
  bstep b0 h1
  bstep q1 h2
  bstep b1 h3
  bstep q2 h4
  bstep b2 h5
  bstep l h6
  bstep h h7
  bstep w h8
  bstep r h9
  bstep y h10
  bstep t h11
  refine (SemBWP.of_semWP (wp_shrW (by wlt))).weaken ?_
  intro o _ _ _ ⟨_, _, _, h12⟩
  refine ⟨by omega, by omega, ?_⟩
  rw [h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
  simp only [maskOf_getLsbD_zero]
  rfl

end

/-- What a region of twelve carried words finds. -/
theorem carried_twelve {V : Nat → Word} {cs : List Word} (h : ∀ i, i < 12 → V (2 + i) = cs.getD i 0#64) :
    DW.v V (dwAt 2) = dgAt cs 0 ∧ DW.v V (dwAt 6) = dgAt cs 4 ∧ DW.v V (dwAt 10) = dgAt cs 8 :=
  ⟨Dg.ext (h 0 (by decide)) (h 1 (by decide)) (h 2 (by decide)) (h 3 (by decide)), Dg.ext (h 4 (by decide)) (h 5 (by decide)) (h 6 (by decide)) (h 7 (by decide)),
    Dg.ext (h 8 (by decide)) (h 9 (by decide)) (h 10 (by decide)) (h 11 (by decide))⟩

/-- Addresses at which a book supplies the usual place contracts.
The two families can differ at every other address, including at
budgeted step rows. -/
structure PlaceContracts (H : Comp) (Q : Asked) {book : SemBook} (ids : PlaceIds)
    (K : BookContracts book) : Prop where
  climb : K ids.climb.toNat = stepContracts H Q 1
  tree : K ids.tree.toNat = stepContracts H Q rTree
  nest : K ids.nest.toNat = stepContracts H Q rNest
  lone : K ids.lone.toNat = stepContracts H Q rLone

theorem step_places (budget : Option Nat) : PlaceContracts H Q stepPlaceIds (stepContractsAt H Q budget) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem tree_paid_at {book : SemBook} {ids : PlaceIds} {K R : BookContracts book}
    (before : PlaceContracts H Q ids K) (after : PlaceContracts H Q ids R) (name : String) :
    RegionAdvances book sponge K R (treeSrcAt ids name) := by
  apply regionAdvances_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [after.tree]
  obtain ⟨c0, c1, c2⟩ := carried_twelve hvc
  clear hvc hcs
  show SemBWP mem sponge _ V _ true _ es₁ (treeProgAt ids) (fun r _ _ => ∀ i, LeftOf H (dgAt cs 0) a1.toNat i →
    Under32 H Q i (dgAt cs 4) (dgAt cs 8) a1.toNat (recAt mem (mem (V r.id)).1) (recAt mem (mem (V r.id)).2))
  rw [← c0, ← c1, ← c2]
  unfold treeProgAt
  bstep p h1
  refine (SemBWP.of_semWP (wp_arg1W _ (by wlt))).step ?_
  intro q _ _ _ ⟨_, _, _, _, h2⟩
  have h2 : V q.id = a1 := h2.trans e1
  (try dsimp only)
  bstep s h3
  bstep more h4
  refine bwp_withGuard_bind (by wlt) fun g₁ _ _ _ _ => ?_
  bstep p' h5
  bstep nest h6
  refine SemBWP.step (bwp_callW (by wlt) (by wlt) (by wlt) (carried_lt (by dlt) (by dlt) (by dlt))) ?_
  intro o _ _ _ ⟨_, _, h7, _⟩
  refine (rootsM_bwp (by wlt)).weaken ?_
  intro below _ _ _ ⟨_, ⟨_, _⟩, h8⟩
  refine SemBWP.step (muxD_bwp (by wlt) (by dlt) (by dlt)) ?_
  intro u _ _ _ ⟨_, hu, h9⟩
  refine SemBWP.step (muxD_bwp (by wlt) (by dlt) (by dlt)) ?_
  intro u' _ _ _ ⟨_, hu', h10⟩
  have ⟨_, _, _, _⟩ := hu
  have ⟨_, _, _, _⟩ := hu'
  bstep hi h11
  bstep idx h12
  bstep one h13
  bstep levels h14
  refine (bwp_callW (by wlt) (by wlt) (by wlt) ?_).weaken ?_
  · intro x hx
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  intro r _ _ _ ⟨_, _, h15, _⟩
  intro i left
  have h15 := h15 rfl rfl
  dsimp only at h15
  rw [h13, h14, before.climb] at h15
  have h15 : Climbs H Q (V idx.id).toNat 32 (u.v V) (u'.v V) (recAt mem (mem (V r.id)).1) (recAt mem (mem (V r.id)).2) := h15
  rw [h12, h11, show (V (dwAt 2).a.id <<< (32 : UInt8).toNat >>> (32 : UInt8).toNat).toNat = digit a1.toNat (placeOf H i) from left.low.symm] at h15
  obtain ⟨sibs, len, old, new⟩ := h15
  refine ⟨u.v V, u'.v V, sibs, len, old, new, ?_⟩
  rw [h4, maskOf_getLsbD_zero] at h9 h10
  by_cases b : (V s.2.id).getLsbD 0 = true
  · have t : (true && (V more.id).getLsbD 0) = true := by rw [h4, maskOf_getLsbD_zero, b]; rfl
    have h7 := h7 t rfl
    dsimp only at h7
    rw [h6, h2, before.nest] at h7
    have h7 : ∀ i, LeftOf H ((dwAt 2).v V) a1.toNat i → Rises H Q i ((dwAt 6).v V) ((dwAt 10).v V) (a1.toNat + 1) (recAt mem (mem (V o.id)).1) (recAt mem (mem (V o.id)).2) := h7
    rw [h9, h10, b, ite_eq_left rfl, ite_eq_left rfl, (h8 t).1, (h8 t).2]
    exact h7 i left
  · rw [h9, h10, ite_eq_right b, ite_eq_right b]
    exact .here _

/-! ## The tree that a record is alone in -/

theorem lone_leaf {x e : Dg} : Lone H Q 0 0 x e x := ⟨by simp, by simp [treeRoot, set], trivial⟩

/-- One level more under a tree with one leaf. -/
theorem Lone.step {idx n : Nat} {x e r : Dg} (hx : if idx % 2 = 1 then Q e x else Q x e) (he : Q e e)
    (h : Lone H Q (idx / 2) n (if idx % 2 = 1 then H e x else H x e) (H e e) r) : Lone H Q idx (n + 1) x e r := by
  obtain ⟨hi, hr, ht⟩ := h
  have u : up H (set (fun _ => e) idx x) = set (fun _ => H e e) (idx / 2) (if idx % 2 = 1 then H e x else H x e) := by rw [up_set]; rfl
  refine ⟨by rw [Nat.pow_succ]; omega, by rw [hr, treeRoot, u], ⟨fun i _ => ?_, by rw [u]; exact ht⟩⟩
  by_cases o : idx % 2 = 1
  · rw [ite_eq_left o] at hx
    by_cases q : i = idx / 2
    · rw [show set (fun _ => e) idx x (2 * i) = e from set_else (by omega), show 2 * i + 1 = idx by omega, set_self]; exact hx
    · rw [show set (fun _ => e) idx x (2 * i) = e from set_else (by omega), show set (fun _ => e) idx x (2 * i + 1) = e from set_else (by omega)]; exact he
  · rw [ite_eq_right o] at hx
    by_cases q : i = idx / 2
    · rw [show set (fun _ => e) idx x (2 * i + 1) = e from set_else (by omega), show 2 * i = idx by omega, set_self]; exact hx
    · rw [show set (fun _ => e) idx x (2 * i) = e from set_else (by omega), show set (fun _ => e) idx x (2 * i + 1) = e from set_else (by omega)]; exact he

theorem lone_paid_at {book : SemBook} {ids : PlaceIds} {K R : BookContracts book}
    (hs : IsComp H Q sponge) (before : PlaceContracts H Q ids K) (after : PlaceContracts H Q ids R) (name : String) :
    RegionAdvances book sponge K R (loneSrcAt ids name) := by
  apply regionAdvances_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [after.lone]
  have hi : V 2 = cs.getD 0 0#64 := hvc 0 (by decide)
  have hv : DW.v V (dwAt 3) = dgAt cs 1 := Dg.ext (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide)) (hvc 4 (by decide))
  have hw : DW.v V (dwAt 7) = dgAt cs 5 := Dg.ext (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide)) (hvc 8 (by decide))
  clear hvc hcs
  show SemBWP mem sponge _ V _ true _ es₁ (loneProgAt ids) (fun r _ _ => Lone H Q (cs.getD 0 0#64).toNat a1.toNat (dgAt cs 1) (dgAt cs 5) (recAt mem (V r.id)))
  rw [← hi, ← hv, ← hw]
  unfold loneProgAt
  bstep p h1
  refine (SemBWP.of_semWP (wp_arg1W _ (by wlt))).step ?_
  intro n _ _ _ ⟨_, _, _, _, h2⟩
  refine (SemBWP.of_semWP (wp_carryInW _ _ (by wlt))).step ?_
  intro idx _ _ _ ⟨_, _, _, _, h3⟩
  (try dsimp only)
  bstep zero h4
  bstep one h5
  bstep self h6
  bstep more h7
  refine bwp_withGuard_bind (by wlt) fun g₁ _ _ _ _ => ?_
  bstep odd h8
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with l h9
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with r h10
  refine SemBWP.step (hashD_bwp hs (by dlt) (by dlt)) ?_
  intro x' _ _ _ ⟨_, hx', h11⟩
  refine SemBWP.step (hashD_bwp hs (by dlt) (by dlt)) ?_
  intro e' _ _ _ ⟨_, he', h12⟩
  have ⟨_, _, _, _⟩ := hx'
  have ⟨_, _, _, _⟩ := he'
  bstep idx' h13
  bstep n' h14
  refine (bwp_callNextW (by wlt) (by wlt) (by wlt) ?_).weaken ?_
  · intro w hw
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  intro next _ _ _ ⟨_, _, h15, _⟩
  bstep last h16
  refine bwp_withGuard_bind (by wlt) fun g₂ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireEqW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, h17⟩
  refine (allocD_bwp (by dlt)).weaken ?_
  intro o _ _ _ ⟨_, _, h18⟩
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro out _ _ _ ⟨_, _, _, h19⟩
  have h2 : V n.id = a1 := h2.trans e1
  have h3 : V idx.id = V 2 := h3
  rw [h2] at h7 h14
  rw [h3] at h8 h13 h17
  rw [h7, maskOf_getLsbD_zero] at h19
  rw [h19]
  by_cases z : a1 = 0#64
  · have t : (true && (V last.id).getLsbD 0) = true := by rw [h16, h7, maskOf_not_eq, maskOf_getLsbD_zero]; simp [z]
    simp only [z, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
    rw [show recAt mem (V o.id) = DW.v V (dwAt 3) from h18 t, h17 t, h4]
    exact lone_leaf
  · have t : (true && (V more.id).getLsbD 0) = true := by rw [h7, maskOf_getLsbD_zero]; simp [z]
    simp only [ne_eq, z, not_false_eq_true, decide_true, ite_true]
    have c := h15 t rfl
    dsimp only at c
    rw [h6, before.lone] at c
    have c : Lone H Q (V idx'.id).toNat (V n'.id).toNat (x'.v V) (e'.v V) (recAt mem (V next.id)) := c
    obtain ⟨j, hj, hj'⟩ := step_down z
    rw [h14, h5, hj', h13, show (V 2 >>> (1 : UInt8).toNat).toNat = (V 2).toNat / 2 from half _] at c
    obtain ⟨a₁, q₁⟩ := h11 t
    obtain ⟨a₂, q₂⟩ := h12 t
    rw [h9, h10, h8, maskOf_getLsbD_zero, odd_bit] at a₁ q₁
    rw [hj]
    refine Lone.step ?_ q₂ ?_
    · by_cases m : (V 2).toNat % 2 = 1 <;> simpa [m] using q₁
    · rw [a₁, a₂] at c
      by_cases m : (V 2).toNat % 2 = 1 <;> simpa [m] using c

/-! ## A leaf of more than one key -/

theorem nest_paid_at {book : SemBook} {ids : PlaceIds} {K R : BookContracts book}
    (hs : IsComp H Q sponge) (before : PlaceContracts H Q ids K) (after : PlaceContracts H Q ids R) (name : String) :
    RegionAdvances book sponge K R (nestSrcAt ids name) := by
  apply regionAdvances_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [after.nest]
  obtain ⟨c0, c1, c2⟩ := carried_twelve hvc
  clear hvc hcs
  show SemBWP mem sponge _ V _ true _ es₁ (nestProgAt ids) (fun r _ _ => ∀ i, LeftOf H (dgAt cs 0) a1.toNat i →
    Rises H Q i (dgAt cs 4) (dgAt cs 8) (a1.toNat + 1) (recAt mem (mem (V r.id)).1) (recAt mem (mem (V r.id)).2))
  rw [← c0, ← c1, ← c2]
  unfold nestProgAt
  bstep p h1
  refine (SemBWP.of_semWP (wp_arg1W _ (by wlt))).step ?_
  intro q _ _ _ ⟨_, _, _, _, h2⟩
  have h2 : V q.id = a1 := h2.trans e1
  (try dsimp only)
  bstep zero h0
  bstep s h3
  bstep one h4
  bstep q' h5
  bstep seven h6
  bstep u h7
  bfrag shiftD_bwp (by dlt) with left h8
  bstep tree h9
  refine SemBWP.step (bwp_callW (by wlt) (by wlt) (by wlt) (carried_lt (by dlt) (by dlt) (by dlt))) ?_
  intro o _ _ _ ⟨_, _, h10, _⟩
  refine SemBWP.step (rootsM_bwp (by wlt)) ?_
  intro T _ _ _ ⟨_, ⟨_, _⟩, h11⟩
  bfrag hashD_bwp hs (by dlt) (by dlt) with down h12
  bfrag hashD_bwp hs (by dlt) (by dlt) with new h13
  bstep split h14
  bstep how' h15
  bstep long h16
  bstep p1 h17
  bfrag readD_bwp (by wlt) with j h18
  bstep p2 h19
  bfrag readD_bwp (by wlt) with b h20
  bfrag hashD_bwp hs (by dlt) (by dlt) with place h21
  bfrag hashD_bwp hs (by dlt) (by dlt) with short h22
  bstep p3 h23
  bfrag readD_bwp (by wlt) with b2 h24
  bstep p4 h25
  bfrag readD_bwp (by wlt) with b3 h26
  bstep p5 h27
  bfrag readD_bwp (by wlt) with b4 h28
  bstep p6 h29
  bfrag readD_bwp (by wlt) with b5 h30
  bfrag chainM_bwp hs _ (by dlt) (by dall) with six h31
  refine SemBWP.step (muxD_bwp (by wlt) (by dlt) (by dlt)) ?_
  intro x _ _ _ ⟨_, hx, h32⟩
  have ⟨_, _, _, _⟩ := hx
  refine SemBWP.step (digitM_bwp (by dlt) (by wlt)) ?_
  intro idx _ _ _ ⟨_, _, h33⟩
  refine bwp_withGuard_bind (by wlt) fun g₁ _ _ _ _ => ?_
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, h34⟩
  bstep lone h35
  bstep levels h36
  refine SemBWP.step (bwp_callW (by wlt) (by wlt) (by wlt) ?_) ?_
  · intro w hw
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  intro o' _ _ _ ⟨_, _, h37, _⟩
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro t _ _ _ ⟨_, _, h38⟩
  refine (sameD_bwp (by dlt) (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, h39⟩
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with u h40
  bfrag allocD_bwp (by dlt) with a h41
  bfrag allocD_bwp (by dlt) with c h42
  bstep ret h43
  refine .pure fun _ _ _ => ?_
  intro i hl
  rw [show mem (V ret.fromConsPtr.id) = (V a.fromHashPtr.id, V c.fromHashPtr.id) from h43]
  dsimp only
  rw [show recAt mem (V a.fromHashPtr.id) = u.v V from h41, show recAt mem (V c.fromHashPtr.id) = new.v V from h42]
  have z : DW.v V ⟨zero, zero, zero, zero⟩ = Dg.zero := dw0 h0
  have low : a1.toNat + 1 < 8 ∧ (V q'.id).toNat = a1.toNat + 1 := by
    rw [h6, h2] at h7
    have h7 : a1.toNat < 7 := h7
    rw [h5, h4, h2, BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  have h10 := h10 rfl rfl
  dsimp only at h10
  rw [h9, before.tree] at h10
  have h10 : ∀ i, LeftOf H (left.v V) (V q'.id).toNat i → Under32 H Q i ((dwAt 6).v V) ((dwAt 10).v V) (V q'.id).toNat (recAt mem (mem (V o.id)).1) (recAt mem (mem (V o.id)).2) := h10
  rw [low.2, h8, ← (h11 rfl).1, ← (h11 rfl).2] at h10
  obtain ⟨u₁, u₁', sibs, len, old, new_, rest⟩ := h10 i hl.right
  rw [z] at h12 h13 h21 h34
  rw [h13.1]
  rw [h14, maskOf_getLsbD_zero] at h40
  by_cases b0 : (V s.2.id).getLsbD 0 = true
  · have t0 : (true && (V split.id).getLsbD 0) = true := by rw [h14, maskOf_getLsbD_zero, b0]; rfl
    rw [h40, b0, ite_eq_left rfl]
    have lt := low.1
    have h37 := h37 t0 rfl
    dsimp only at h37
    rw [h35, h36, before.lone] at h37
    have h37 : Lone H Q (V idx.id).toNat 32 (x.v V) (DW.v V ⟨zero, zero, zero, zero⟩) (recAt mem (V o'.id)) := h37
    rw [z, h33, Dg.dig_nat _ _ (by rw [low.2]; exact lt), low.2] at h37
    have ep : (place.v V).nat = placeOf H (slotOf (j.v V)) := by rw [h21.1, placeOf, dgOf_slotOf]
    rw [ep] at h37
    have is : Val H Q (slotOf (j.v V)) (x.v V) := by
      rw [h32, h16, maskOf_getLsbD_zero]
      simp only [List.map_cons, List.map_nil] at h31
      split
      · rw [h31.1, h22.1, h21.1]
        exact val_of (R := [j.v V, b.v V, b2.v V, b3.v V, b4.v V, b5.v V]) rfl (by simp) ⟨h21.2, by rw [← h21.1]; exact h22.2, by rw [← h21.1, ← h22.1]; exact h31.2⟩
      · rw [h22.1, h21.1]
        exact val_of (R := [j.v V, b.v V]) rfl (by simp) ⟨h21.2, by rw [← h21.1]; exact h22.2, trivial⟩
    exact .split _ _ _ (T.1.v V) (T.2.v V) u₁ u₁' sibs lt (h34 t0) is (by rw [← h39 t0, h38 t0]; exact h37.2.1) h37.2.2 len old new_ h13.2 rest
  · rw [h40, ite_eq_right b0, h12.1]
    exact .down _ (T.1.v V) (T.2.v V) u₁ u₁' sibs len old new_ h12.2 h13.2 rest

theorem tree_paid (budget : Option Nat) : PaysRow H Q sponge budget treeSrc := by
  exact tree_paid_at (step_places budget) (step_places (budget.map Nat.succ)) "ssq_tree"

theorem lone_paid (hs : IsComp H Q sponge) (budget : Option Nat) : PaysRow H Q sponge budget loneSrc := by
  exact lone_paid_at hs (step_places budget) (step_places (budget.map Nat.succ)) "ssq_lone"

theorem nest_paid (hs : IsComp H Q sponge) (budget : Option Nat) : PaysRow H Q sponge budget nestSrc := by
  exact nest_paid_at hs (step_places budget) (step_places (budget.map Nat.succ)) "ssq_nest"

theorem tree_region : RegionSatisfiesContract solanaSquaredStepBook sponge (stepContracts H Q) treeSrc := tree_paid none

theorem lone_region (hs : IsComp H Q sponge) : RegionSatisfiesContract solanaSquaredStepBook sponge (stepContracts H Q) loneSrc := lone_paid hs none

theorem nest_region (hs : IsComp H Q sponge) : RegionSatisfiesContract solanaSquaredStepBook sponge (stepContracts H Q) nestSrc := nest_paid hs none

#assert_std_axioms step_places tree_paid_at nest_paid_at lone_paid_at tree_paid lone_paid nest_paid LeftOf.right Dg.dig_nat shiftD_bwp digitM_bwp tree_region lone_region nest_region

end PanZk.Zkvm.SolanaSquared.Book
