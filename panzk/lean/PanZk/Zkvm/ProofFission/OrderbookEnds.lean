-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ProofFission.OrderbookMeet

/-! # The ends of an order book's run -/

namespace PanZk.Zkvm.ProofFission.Lob

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book
open PanZk.Zkvm.ProofFission.Clmm (mask_not word_ne_zero toNat0 toNat1 feeIn)

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {sponge : SpongeRel}

theorem flat_blocks {V : Nat → Word} {zero : W .u64} (z : V zero.id = 0#64) : ∀ l : List SW,
    (l.flatMap fun s => [(⟨s.maker, s.price, s.qty, s.key⟩ : DW), ⟨s.owed, zero, zero, zero⟩]).map (DW.v V) =
      (vs V l).flatMap fun s => [⟨s.maker, s.price, s.qty, s.key⟩, ⟨s.owed, 0#64, 0#64, 0#64⟩]
  | [] => rfl
  | s :: l => by
    have ih := flat_blocks z l
    rw [List.flatMap_cons, List.map_append, ih]
    simp only [vs, List.map_cons, List.map_nil, List.flatMap_cons, DW.v, z, SW.v]

/-- The blocks a region hashes are those of the book. -/
theorem blocksW_v {V : Nat → Word} {zero tag next : W .u64} {res : DW} (z : V zero.id = 0#64) (t : V tag.id = lobPoolTag) (l : List SW) :
    (blocksW zero tag res next l).map (DW.v V) = blocksOf (res.v V) (V next.id) (vs V l) := by
  unfold blocksW blocksOf
  rw [List.map_cons, List.map_cons, flat_blocks z]
  simp only [DW.v, z, t]

theorem blocksW_lt {zero tag next : W .u64} {res : DW} {l : List SW} {n : Nat} (h0 : zero.id < n) (h1 : tag.id < n) (h2 : next.id < n)
    (h3 : res.Lt n) (h4 : LtS l n) : ∀ y ∈ blocksW zero tag res next l, y.Lt n := by
  intro y hy
  unfold blocksW at hy
  rcases List.mem_cons.1 hy with rfl | hy
  · exact h3
  rcases List.mem_cons.1 hy with rfl | hy
  · exact ⟨h2, h0, h0, h1⟩
  obtain ⟨s, hs, hy⟩ := List.mem_flatMap.1 hy
  have := h4 s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  · exact ⟨this.maker, this.price, this.qty, this.key⟩
  · exact ⟨this.owed, h0, h0, h0⟩

theorem lob_end_region (hs : IsComp H Q sponge) : RegionSatisfiesContract lobFissionBook sponge (lobContracts H Q) endSrc := by
  apply run_region (k := 0)
  intro mem V es
  unfold Run
  refine bwp_intro fun _ => bwp_intro fun _ => bwp_intro fun _ => bwp_intro fun _ => bwp_intro fun _ => ?_
  have hcw := cw_lt (n := 77) (by omega)
  have hres := hcw.res
  have hacc := hcw.acc
  have hsl := hcw.slots
  have ⟨_, _, _, _⟩ := hres
  have ⟨_, _, _, _⟩ := hacc
  have := hcw.s0
  have := hcw.s1
  have := hcw.cnt
  have := hcw.next
  unfold endProg
  dsimp only [W.fromConsPtr, W.fromHashPtr]
  bstep zero h0
  bstep tag h1
  refine (chainM_bwp hs _ (by dlt) (blocksW_lt (by omega) (by omega) (by omega) (by dlt) (hsl.mono (by omega)))).step ?_
  intro r _ _ _ ⟨_, hr, er⟩
  have er := er rfl
  rw [blocksW_v h0 h1, dw0 h0] at er
  bfrag allocD_bwp (by dlt) with post h3
  bstep x h4
  bstep y h5
  bstep d0 h6
  bstep d1 h7
  bstep c6 e6
  bstep c5 e5
  bstep c4 e4
  bstep c3 e3
  bstep c2 e2
  bstep c1 e1
  bstep c0 e0
  bstep ret er'
  refine .pure fun _ _ _ => .inl ⟨er.2, ?_, ?_⟩
  · rw [er']; exact h3.trans er.1
  · rw [er']
    simp only [List.range, List.range.loop, List.map_cons, List.map_nil, spineWord, spinePtr, e0, e1, e2, e3, e4, e5, e6, h7, h6, h5, h4]
    rfl

theorem slotsM_bwp {mem : Heap} {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask} {lim_ : W .u64} (el : V lim_.id = 0x4000000000000000#64) :
    ∀ (k : Nat) {p : W .u64} {n : Nat} {es : ESt}, lim_.id < n → p.id < n →
    SemBWP mem sponge CallOk V g true n es (slotsM lim_ k p) (fun r n' _ => n ≤ n' ∧ LtS r n' ∧ r.length = k ∧ ∀ s ∈ slotsOf (vs V r), Slot.Ok s)
  | 0, p, n, es, _, _ => .pure fun _ _ _ => ⟨Nat.le_refl _, .nil, rfl, fun _ m => absurd m List.not_mem_nil⟩
  | k + 1, p, n, es, h0, h1 => by
    unfold slotsM
    refine SemBWP.step (readD_bwp (by wlt)) ?_
    intro a _ _ _ ⟨_, ha, _⟩
    have ⟨_, _, _, _⟩ := ha
    bstep p₁ e1
    refine (bwp_consReadW (by wlt)).step ?_
    intro o _ _ _ ⟨_, _, _, _, _⟩
    bstep u l1
    bstep u l2
    bstep half e2
    bstep u l3
    bstep u l4
    bstep p₂ e3
    refine (slotsM_bwp el k (by omega) (by omega)).step ?_
    intro r _ _ _ ⟨_, hr, len, ok⟩
    rw [el] at l1 l2 l3 l4
    refine .pure fun _ _ _ => ⟨by omega, .cons ⟨by wlt, by wlt, by wlt, by wlt, by wlt⟩ hr, by rw [List.length_cons, len], ?_⟩
    refine List.forall_mem_cons.2 ⟨⟨l1, l2, ?_, l4⟩, ok⟩
    have : (V half.id).toNat = (V a.d.id).toNat / 2 := by
      rw [e2, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
    rw [this] at l3
    exact l3

set_option maxHeartbeats 600000 in
theorem lob_entry_region (hs : IsComp H Q sponge) : RegionSatisfiesContract lobFissionBook sponge (lobContracts H Q) entrySrc := by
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
  bstep d k1
  bstep limit k2
  bstep tag k3
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro res _ _ _ ⟨_, hres, _⟩
  bstep two_ k4
  refine (bwp_consReadW (by wlt)).step ?_
  intro nx _ _ _ ⟨_, _, _, _, _⟩
  bstep u nl
  bstep four k5
  refine (slotsM_bwp k2 slotCount (by wlt) (by wlt)).step ?_
  intro slots _ _ _ ⟨_, hsl, len, oks⟩
  refine (balancesM_bwp k1 k2 (by wlt) (by wlt) (by dlt) (by dlt)).step ?_
  intro s _ _ _ ⟨_, ⟨_, _⟩, okp, okt, h3, h4⟩
  refine (chainM_bwp hs _ (by dlt) (blocksW_lt (by omega) (by omega) (by omega) (by dlt) (hsl.mono (by omega)))).step ?_
  intro r _ _ _ ⟨_, hr, er⟩
  have er := er rfl
  rw [blocksW_v k0 k3, dw0 k0] at er
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, same⟩
  bstep at₁ k6
  refine (bwp_consReadW (by wlt)).step ?_
  intro ptr _ _ _ ⟨_, _, _, _, _⟩
  bstep at₂ k7
  refine (bwp_consReadW (by wlt)).step ?_
  intro first _ _ _ ⟨_, _, _, _, _⟩
  refine (goM_bwp (c := ⟨res, dwAt 6, ⟨zero, zero, zero, zero⟩, s.1, s.2, zero, nx.1, zero, zero, slots, slots⟩) (by wlt) (by wlt) (by wlt)
    ⟨by dlt, by dlt, by dlt, by wlt, by wlt, by wlt, by wlt, by wlt, by wlt, hsl.mono (by omega), hsl.mono (by omega)⟩ len rfl).weaken ?_
  intro ret _ _ _ next_
  have next_ : Run H Q mem (V ptr.1.id) ⟨res.v V, DW.v V (dwAt 6), DW.v V ⟨zero, zero, zero, zero⟩, V s.1.id, V s.2.id, V zero.id, V nx.1.id, V zero.id,
    V zero.id, vs V slots, vs V slots⟩ (V ret.id) := next_
  unfold Run at next_
  dsimp only at next_
  rw [dw0 k0, k0] at next_
  rw [k2] at nl
  have okb : (bookOf (res.v V) (V nx.1.id) (vs V slots)).Ok := ⟨okp, nl, oks⟩
  have one_ : ∀ l : List Slip, (0#64 : Word) + w64 l.length = w64 l.length := fun l => BitVec.zero_add _
  rcases next_ okb okt oks (within_idle _ _) (by decide) with f | ⟨k, ks, res', nx', sls, ck, ok_, pk, tk, ch, en⟩
  · rw [h3, h4] at f
    exact ⟨_, _, _, [], _, _, _, er.2, er.1.symm.trans (same rfl), okb, okt, fun _ => rfl, trivial, f⟩
  · have idle : resumed (termsOf (DW.v V (dwAt 6))) (bookOf (res.v V) (V nx.1.id) (vs V slots)) (slotsOf (vs V slots)) (0#64 : Word).toNat
        (0#64 : Word).toNat (opAt mem (V ptr.1.id)) = answer (termsOf (DW.v V (dwAt 6))) (bookOf (res.v V) (V nx.1.id) (vs V slots)) (opAt mem (V ptr.1.id)) :=
      resumed_idle _ (bookOf (res.v V) (V nx.1.id) (vs V slots)) _
    rw [idle, ← ok_] at pk tk
    rw [h3, h4, one_] at en
    exact ⟨_, _, _, k :: ks, res', nx', sls, er.2, er.1.symm.trans (same rfl), okb, okt, fun ht => ⟨ck, pk, tk ht⟩, ch, en⟩

#assert_std_axioms lob_end_region slotsM_bwp lob_entry_region

end PanZk.Zkvm.ProofFission.Lob
