-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.WalletBook.Program
import PanZk.Zkvm.MlDsaBook.Rules
import PanZk.Zkvm.WalletBook.SlotsRel

/-!
# Calling the wallet's slot scan

The scan carries two running hashes, their targets, and the step's instructions.
An empty scan checks both targets directly. Otherwise the call starts at two zero
digests, and region 18 verifies one slot per invocation.
-/

namespace PanZk.Zkvm.WalletBook

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.MlDsaBook
open PanZk.Zkvm.SolanaSquared.Book (Word Dg DW Comp Asked dgAt sameD_bwp)

set_option autoImplicit false

def CW.v (V : Nat → Word) (c : CW) : SlotArgs :=
  ⟨(V c.clear.id).getLsbD 0, (V c.post.id).getLsbD 0, (V c.want.id).getLsbD 0,
   V c.far.id, V c.lane.id, V c.at_.id, c.keys.v V, V c.count.id, V c.sum.id⟩

structure CW.Lt (c : CW) (i : Nat) : Prop where
  clear : c.clear.id < i
  post : c.post.id < i
  want : c.want.id < i
  far : c.far.id < i
  lane : c.lane.id < i
  at_ : c.at_.id < i
  keys : c.keys.Lt i
  count : c.count.id < i
  sum : c.sum.id < i

theorem CW.Lt.mono {c : CW} {i j : Nat} (h : c.Lt i) (l : i ≤ j) : c.Lt j :=
  ⟨Nat.lt_of_lt_of_le h.clear l, Nat.lt_of_lt_of_le h.post l,
   Nat.lt_of_lt_of_le h.want l, Nat.lt_of_lt_of_le h.far l,
   Nat.lt_of_lt_of_le h.lane l, Nat.lt_of_lt_of_le h.at_ l, h.keys.mono l,
   Nat.lt_of_lt_of_le h.count l, Nat.lt_of_lt_of_le h.sum l⟩

def slotArgsAt (cs : List Word) : SlotArgs :=
  ⟨(cs.getD 16 0#64).getLsbD 0, (cs.getD 17 0#64).getLsbD 0,
   (cs.getD 18 0#64).getLsbD 0, cs.getD 19 0#64, cs.getD 20 0#64, cs.getD 21 0#64,
   dgAt cs 22, cs.getD 26 0#64, cs.getD 27 0#64⟩

def slotsC (H : Comp) (Q : Asked) : RegionContract := fun _ _ n cs _ =>
  n ≠ 0#64 → SlotsRel H Q n.toNat (dgAt cs 0) (dgAt cs 4) (dgAt cs 8) (dgAt cs 12) (slotArgsAt cs)

variable {book : SemBook} {H : Comp} {Q : Asked} {sponge : SpongeRel}
  {mem : Heap} {V : Nat → Word} {g : W .mask} {gVal : Bool} {i : Nat} {es : ESt}

theorem slots_carry_lt {a b x y : DW} {c : CW} (ha : a.Lt i) (hb : b.Lt i)
    (hx : x.Lt i) (hy : y.Lt i) (hc : c.Lt i) :
    ∀ w ∈ a.wires ++ (b.wires ++ (x.wires ++ (y.wires ++ c.wires))), w.id < i := by
  simp only [DW.wires, CW.wires, List.cons_append, List.nil_append, List.forall_mem_cons,
    List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨ha.a, ha.b, ha.c, ha.d, hb.a, hb.b, hb.c, hb.d, hx.a, hx.b, hx.c, hx.d,
    hy.a, hy.b, hy.c, hy.d, hc.clear, hc.post, hc.want, hc.far, hc.lane, hc.at_,
    hc.keys.a, hc.keys.b, hc.keys.c, hc.keys.d, hc.count, hc.sum⟩

theorem slots_call {K : BookContracts book} (h18 : K 18 = slotsC H Q)
    {a b x y : DW} {c : CW} {p n ret : Word}
    (hc : K 18 mem p n (vs V (a.wires ++ (b.wires ++ (x.wires ++ (y.wires ++ c.wires))))) ret)
    (hn : n ≠ 0#64) :
    SlotsRel H Q n.toNat (a.v V) (b.v V) (x.v V) (y.v V) (c.v V) := by
  rw [h18] at hc
  exact hc hn

theorem slotsM_bwp (K : BookContracts book) (h18 : K 18 = slotsC H Q)
    {p n : W .u64} {goal goal' : DW} {c : CW} (hp : p.id < i) (hn : n.id < i)
    (hg : goal.Lt i) (hg' : goal'.Lt i) (hc : c.Lt i) :
    SemBWP mem sponge (ContractCallOk K mem) V g gVal i es (slotsM p n goal goal' c)
      (fun _ j _ => i ≤ j ∧ (gVal = true → SlotsRel H Q (V n.id).toNat Dg.zero Dg.zero
        (goal.v V) (goal'.v V) (c.v V))) := by
  unfold slotsM
  mstep zero hzero
  mstep some_ hsome
  refine bwp_withGuard_bind (by omega) fun _ _ _ _ _ => ?_
  mstep k hk
  refine (bwp_callW (by omega) (by omega) (by omega)
    (slots_carry_lt (by unfold zeroD; dlt) (by unfold zeroD; dlt) (hg.mono (by omega)) (hg'.mono (by omega)) (hc.mono (by omega)))).weaken ?_
  intro r _ _ _ ⟨_, _, hcall, _⟩
  mstep none_ hnone
  refine bwp_withGuard_tail (by omega) fun _ _ _ _ _ => ?_
  refine (sameD_bwp (hg.mono (by omega)) (by unfold zeroD; dlt)).step ?_
  intro _ _ _ _ ⟨_, he⟩
  refine (sameD_bwp (hg'.mono (by omega)) (by unfold zeroD; dlt)).weaken ?_
  intro _ _ _ _ ⟨_, he'⟩
  refine ⟨by omega, fun t => ?_⟩
  have hz : (zeroD zero).v V = Dg.zero := by simp only [DW.v, zeroD, hzero]; rfl
  by_cases eq : V n.id = 0#64
  · have off : (gVal && (V none_.id).getLsbD 0) = true := by
      rw [hnone, hsome, maskOf_not_eq, maskOf_getLsbD_zero]; simp [eq, t]
    rw [eq]
    exact .nil (hz.symm.trans (he off).symm) (hz.symm.trans (he' off).symm)
  · have on : (gVal && (V some_.id).getLsbD 0) = true := by
      rw [hsome, maskOf_getLsbD_zero]; simp [eq, t]
    have h := hcall on rfl
    dsimp only at h
    rw [hk, show cSlots.toNat = 18 from rfl] at h
    rw [← hz]
    exact slots_call h18 h eq

#assert_std_axioms slotsM_bwp

end PanZk.Zkvm.WalletBook
