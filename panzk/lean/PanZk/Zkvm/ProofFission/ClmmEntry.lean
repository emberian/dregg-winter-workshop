-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ProofFission.ClmmParts

/-! # The opening of the pool -/

namespace PanZk.Zkvm.ProofFission.Clmm

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book

set_option autoImplicit false

theorem two2 {a b : W .u64} {k : Nat} (h : a.id < k) (h' : b.id < k) : Below [a, b] k := .cons h (.cons h' .nil)

theorem placeM_bwp {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    {zero one lim_ m : W .u64} {sp : DW} (z : V zero.id = 0#64) (o : V one.id = 1#64) (el : V lim_.id = 0x4000000000000000#64)
    (h0 : zero.id < n) (h1 : one.id < n) (h2 : lim_.id < n) (hsp : sp.Lt n) (h3 : m.id < n) :
    SemBWP mem sponge CallOk V g true n es (placeM zero one lim_ sp m) (fun _ n' _ => n ≤ n' ∧ (V m.id).toNat < lim ∧ (V m.id).toNat ≠ 0 ∧
      ∀ ts : List Dg, Reads mem ticksAt ts → ts.length = (V m.id).toNat → Placed (ticksOf ts) (spotOf (sp.v V))) := by
  obtain ⟨_, _, _, _⟩ := hsp
  unfold placeM
  bstep high_ k8
  bstep u l7
  bstep nz e1
  bstep u l8
  bstep u l9
  bstep u l10
  bstep u l11
  bstep up e2
  bstep u l12
  bstep at₁ e3
  bstep at₂ e4
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro lo _ _ _ ⟨_, hlo, elo⟩
  have ⟨_, _, _, _⟩ := hlo
  bstep at₃ e5
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro hi _ _ _ ⟨_, hhi, ehi⟩
  have ⟨_, _, _, _⟩ := hhi
  refine (ltL_bwp z o (by omega) (by omega) (two2 (by omega) (by omega)) (two2 (by omega) (by omega)) (by simp only [List.length_cons])).step ?_
  intro below _ _ _ ⟨_, _, b1⟩
  bstep nb b2
  bstep u b3
  refine (ltL_bwp z o (by omega) (by omega) (two2 (by omega) (by omega)) (two2 (by omega) (by omega)) (by simp only [List.length_cons])).step ?_
  intro above _ _ _ ⟨_, _, b4⟩
  bstep na b5
  refine (SemBWP.of_semWP (wp_requireW (by wlt))).weaken ?_
  intro _ _ _ _ ⟨_, _, b6⟩
  have b6 := b6 rfl
  rw [el] at l9 l10 l11
  have l10' : (V m.id).toNat < 4611686018427387904 := l10
  have l11 : (V sp.d.id).toNat < 4611686018427387904 := l11
  have up_ : (V up.id).toNat = (V sp.d.id).toNat + 1 := by rw [e2, o]; exact add_word (by rw [toNat1]; omega)
  rw [up_] at l12
  refine ⟨by omega, l10, by omega, fun ts rd len => ?_⟩
  rw [← len] at l12
  have a2 : V at₂.id = ticksAt + w64 (2 * (V sp.d.id).toNat) := by
    rw [e4, e3, BitVec.add_comm]
    congr 1
  have a3 : V at₃.id = ticksAt + w64 (2 * ((V sp.d.id).toNat + 1)) := by
    rw [e5, a2, BitVec.add_assoc]
    congr 1
    simp only [w64]; rw [show 2 * ((V sp.d.id).toNat + 1) = 2 * (V sp.d.id).toNat + 2 by omega, BitVec.ofNat_add]
  have elo := elo rfl
  have ehi := ehi rfl
  rw [a2, Reads.get rd (by omega)] at elo
  rw [a3, Reads.get rd l12] at ehi
  rw [b2, b1, mask_not, maskOf_getLsbD_zero, val_two, val_two, ← decide_not, decide_eq_true_eq, Nat.not_lt] at b3
  rw [b5, b4, mask_not, maskOf_getLsbD_zero, val_two, val_two, ← decide_not, decide_eq_true_eq, Nat.not_lt] at b6
  rw [e1, maskOf_getLsbD_zero, decide_eq_true_eq] at l8
  refine ⟨?_, ?_, ?_, ?_, l9⟩
  · show (V sp.d.id).toNat + 1 < (ticksOf ts).length
    rw [ticksOf_length]; exact l12
  · show (tickAt (ticksOf ts) (V sp.d.id).toNat).price ≤ two (V sp.a.id) (V sp.b.id)
    rw [ticksOf_get _ _ (by omega), ← elo]; exact b3
  · show two (V sp.a.id) (V sp.b.id) ≤ (tickAt (ticksOf ts) ((V sp.d.id).toNat + 1)).price
    rw [ticksOf_get _ _ l12, ← ehi]; exact b6
  · exact Nat.pos_of_ne_zero (word_ne_zero.1 l8)

set_option maxHeartbeats 1000000 in
theorem clmm_entry_region {H : Comp} {Q : Asked} {sponge : SpongeRel} (hs : IsComp H Q sponge) :
    RegionSatisfiesContract clmmFissionBook sponge (clmmContracts H Q) entrySrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ _ _ hvc
  have hp : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have ht : DW.v V (dwAt 6) = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  clear hvc hcs
  show SemBWP mem sponge _ V _ true _ es₁ entryProg (fun r _ _ => Batch H Q mem (dgAt cs 0) (dgAt cs 4) (V r.id))
  rw [← hp, ← ht]
  unfold entryProg
  dsimp only [W.toConsPtr]
  bstep zero k0
  bstep one k1
  bstep two_ k2
  bstep four k3
  bstep five k4
  bstep first k5
  bstep d k6
  bstep limit k7
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro p _ _ _ ⟨_, hp', _⟩
  have ⟨_, _, _, _⟩ := hp'
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro sp _ _ _ ⟨_, hsp, _⟩
  have ⟨_, _, _, _⟩ := hsp
  refine (bwp_consReadW (by wlt)).step ?_
  intro m _ _ _ ⟨_, _, _, _, _⟩
  refine (bwp_consReadW (by wlt)).step ?_
  intro ptr _ _ _ ⟨_, _, _, _, _⟩
  refine (balancesM_bwp k6 k7 (by wlt) (by wlt) (by dlt) (by dlt)).step ?_
  intro s _ _ _ ⟨_, ⟨_, _⟩, okp, okt, h3, h4⟩
  refine (placeM_bwp k0 k1 k7 (by wlt) (by wlt) (by wlt) (by dlt) (by wlt)).step ?_
  intro _ _ _ _ ⟨_, mlim, m0, placed⟩
  refine (bwp_callW (by wlt) (by wlt) (by wlt) ?_).step ?_
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  intro q _ _ _ ⟨_, _, c1, _⟩
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro root _ _ _ ⟨_, hroot, er⟩
  have ⟨_, _, _, _⟩ := hroot
  bstep tag k9
  bfrag hashD_bwp hs (by dlt) (by dlt) with a₁ x1
  bfrag hashD_bwp hs (by dlt) (by dlt) with a₂ x2
  bfrag hashD_bwp hs (by dlt) (by dlt) with r x3
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, same⟩
  bstep last e6
  refine (bwp_callW (by wlt) (by wlt) (by wlt) ?_).weaken ?_
  · intro z hz
    simp only [DW.wires, dwAt, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try dsimp only) <;> omega
  intro ret _ _ _ ⟨_, _, c2, _⟩
  -- The ticks.
  have c1 := c1 rfl rfl
  dsimp only at c1
  rw [k1] at c1
  change Ticks H Q mem (V first.id) (V m.1.id) (two (V zero.id) (V zero.id)) ⟨V zero.id, V zero.id, V zero.id, V zero.id⟩ (V q.id) at c1
  rw [k0, k5] at c1
  obtain ⟨ts, len, rd, rise, tin, troot⟩ := c1
  have root_ : root.v V = chain H ts := (er rfl).trans troot
  have okm : (clmmOf (p.v V) (sp.v V) ts).Ok := ⟨okp, rise, placed ts rd len⟩
  -- The commitment.
  simp only [dwv (a := tag), k0, k9] at x3
  rw [x2.1, x1.1, root_] at x3
  rw [x1.1, root_] at x2
  -- The lanes.
  have c2 := c2 rfl rfl
  dsimp only at c2
  rw [k2] at c2
  change Orders H Q mem (p.v V) (sp.v V) (sp.v V) (DW.v V (dwAt 6)) ⟨V zero.id, V zero.id, V zero.id, V zero.id⟩ (root.v V) (V zero.id) (V zero.id)
    (V s.1.id) (V s.2.id) (V zero.id) (V ptr.1.id) (V last.id) _ at c2
  have last_ : (V last.id).toNat + 1 = ts.length := by
    rw [e6, k1, sub_word (by rw [toNat1]; omega), toNat1, len]; omega
  obtain ⟨k, ks, q', sq, ck, ok_, pk, tk, ch, en⟩ := c2 ts rd last_ (by rw [len]; exact mlim) okm okt okm.placed (by rw [k0]; exact Nat.zero_le _)
    (by rw [k0]; decide)
  rw [k0] at pk tk ch en
  have idle : resumed (termsOf (DW.v V (dwAt 6))) (clmmOf (p.v V) (sp.v V) ts) (orderAt mem (V ptr.1.id)) (spotOf (sp.v V))
      (0#64 : Word).toNat (0#64 : Word).toNat = fill (termsOf (DW.v V (dwAt 6))) (clmmOf (p.v V) (sp.v V) ts) (orderAt mem (V ptr.1.id)) :=
    resumed_idle _ (clmmOf (p.v V) (sp.v V) ts) _
  rw [idle, ← ok_] at pk tk
  have one_ : ∀ l : List Slip, (0#64 : Word) + w64 l.length = w64 l.length := fun l => BitVec.zero_add _
  rw [root_, h3, h4, one_] at en
  exact ⟨p.v V, sp.v V, ts, k :: ks, q', sq, ⟨x1.2, x2.2, x3.2⟩, tin, x3.1.symm.trans (same rfl), okm, okt, List.cons_ne_nil _ _,
    fun ht => ⟨ck, pk, tk ht⟩, ch, en⟩

#assert_std_axioms placeM_bwp clmm_entry_region

end PanZk.Zkvm.ProofFission.Clmm
