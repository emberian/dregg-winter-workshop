-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileDagGoal

/-!
# Region 11 in fixed-width mode

The finder is hashed with 256 digits, including high zeroes. This
postcondition applies in both modes. No nonzero top bit is required.
-/

namespace PanZk.Zkvm.SolanaSquared.Agile.Dag
open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Contract (Nm comp asked flat_bits)
open PanZk.ZkLean.SemVmBook (Block64 Sponge64)
open PanZk.ZkLean.KernelPrelude (bitsE)
open PanZk.ZkLean.VaultFloor (Bits)

set_option autoImplicit false

open PanZk.Zkvm.SolanaSquared.Contract
  (appM_bwp withG_bwp bit_mask mask_not shr1 arg1W_bwp)

open Ast (Dict Gives call_bwp constK_bwp)
open Contract (bitsAt)

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

variable {H : Sponge64} {Q : Block64 → Prop} {mem : Heap} {sponge : SpongeRel}
  {CallOk : SRec → Prop} {V : Nat → Word} {es : ESt}

def digits : List Bool → Bits
  | [] => .nil
  | b :: bs => if b then .b1 (digits bs) else .b0 (digits bs)

def FixedC (H : Sponge64) (Q : Block64 → Prop) : RegionContract := fun mem n _ cs ret =>
  Dict H Q mem → Nm H Q (recAt mem ret) (bitsE (digits (bitsAt n.toNat (dgAt cs 0))))

theorem fixed_bwp (hs : IsComp (comp H) (asked Q) sponge)
    (ih : Gives mem CallOk bitsId (FixedC H Q)) {cs : List Word}
    (hv : ∀ i < 4, V (2 + i) = cs.getD i 0#64) :
    SemBWP mem sponge CallOk V ⟨6⟩ true 7 es bits256Prog
      (fun o _ _ => FixedC H Q mem (V 0) (V 1) cs (V o.id)) := by
  have hx : (dwAt 2).v V = dgAt cs 0 :=
    Dg.ext (hv 0 (by decide)) (hv 1 (by decide)) (hv 2 (by decide)) (hv 3 (by decide))
  unfold bits256Prog
  bstep v h1
  bfrag arg1W_bwp (by wlt) with mode hm
  bstep zero h0
  bstep one ho
  bstep self hk
  bstep more h4
  let x := (dwAt 2).v V
  refine SemBWP.step (withG_bwp (fun o n' => o.id < n')
    (fun o => V v.id ≠ 0#64 → Dict H Q mem →
      Nm H Q (recAt mem (V o.id)) (bitsE (digits (bitsAt (V v.id).toNat x)))) (by wlt) ?_) ?_
  · intro g' b n₀ es₀ _ _
    bstep isOne hOne
    bstep isCanon hc
    bstep checkMsb hmsb
    bstep odd e4
    refine SemBWP.step ignoreResult_bwp ?_
    intro _ _ _ _ _
    bstep a1 a1e
    bstep a2 a2e
    bstep a3 a3e
    bstep b1 b1e
    bstep b2 b2e
    bstep b3 b3e
    bstep c1 c1e
    bstep c2 c2e
    bstep c3 c3e
    bstep d1 d1e
    bstep j e1
    refine SemBWP.step (call_bwp ih hk (by wlt) (by wlt) (by wlt) (by
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> wlt)) ?_
    intro r _ _ _ ⟨_, _, e2⟩
    bfrag readD_bwp (by wlt) with t e3
    bfrag constK_bwp (H := H) (Q := Q) .bitsB1 with yes e5
    bfrag constK_bwp (H := H) (Q := Q) .bitsB0 with no e6
    bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with f e7
    bfrag appM_bwp hs (by dlt) (by dlt) with out e8
    refine (allocD_bwp (by dlt)).weaken ?_
    intro o _ _ _ ⟨_, hout, e9⟩
    refine ⟨by omega, hout, fun tr nz d => ?_⟩
    have tail : Nm H Q (recAt mem (V r.id))
        (bitsE (digits (bitsAt (V j.id).toNat ⟨V a3.id, V b3.id, V c3.id, V d1.id⟩))) := e2 tr d
    have sh : (⟨V a3.id, V b3.id, V c3.id, V d1.id⟩ : Dg) = shr1 x := by
      rw [a3e, a1e, a2e, b3e, b1e, b2e, c3e, c1e, c2e, d1e]; rfl
    have pos : (V v.id).toNat ≠ 0 := fun z => nz (BitVec.eq_of_toNat_eq z)
    have e : (V v.id).toNat = (V j.id).toNat + 1 := by
      have := (V v.id).isLt
      rw [e1, ho, BitVec.toNat_sub]; show _ = (2 ^ 64 - 1 + _) % 2 ^ 64 + 1; omega
    rw [← e3 tr, sh] at tail
    rw [e9 tr, e, bitsAt, digits]
    rw [e7, e4, bit_mask] at e8
    have a := e8 tr
    change ∀ _ _, _ → _ → Nm H Q (if x.a.getLsbD 0 then _ else _) _ → _ → _ at a
    split
    · rename_i h
      rw [ite_eq_left h] at a
      exact a _ _ K.bitsB1.flat (flat_bits _) (e5 tr d) tail
    · rename_i h
      rw [ite_eq_right h] at a
      exact a _ _ K.bitsB0.flat (flat_bits _) (e6 tr d) tail
  intro r _ _ _ ⟨_, _, hr⟩
  bstep last h5
  refine SemBWP.step (withG_bwp (fun o n' => o.id < n')
    (fun o => Dict H Q mem → Nm H Q (recAt mem (V o.id)) K.bitsNil.term) (by wlt) ?_) ?_
  · intro g' b n₀ es₀ _ _
    iterate 4
      refine SemBWP.step ignoreResult_bwp ?_
      intro _ _ _ _ _
    bfrag constK_bwp (H := H) (Q := Q) .bitsNil with nilV hn
    refine (allocD_bwp (by dlt)).weaken ?_
    intro o _ _ _ ⟨_, hout, hh⟩
    exact ⟨by omega, hout, fun tr d => by rw [hh tr]; exact hn tr d⟩
  intro e _ _ _ ⟨_, _, he⟩
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro o _ _ _ ⟨_, _, _, hv'⟩ d
  have he := he rfl
  have hr := hr rfl
  rw [h5, h4, mask_not, bit_mask] at he
  rw [h4, bit_mask] at hr
  rw [hv', h4, bit_mask, ← h1.2, ← hx]
  by_cases z : V v.id = 0#64
  · simp only [z, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at he ⊢
    exact he trivial d
  · simp only [z, ne_eq, not_false_eq_true, decide_true, ↓reduceIte] at hr ⊢
    exact hr trivial trivial d


private def Result (H : Sponge64) (Q : Block64 → Prop) (mem : Heap) (r : SRec) : Prop :=
  r.status = 0#64 → r.region = 11#64 → FixedC H Q mem r.arg0 r.arg1 r.carry r.ret

private theorem fixed_run (hs : IsComp (comp H) (asked Q) sponge) {r : SRec}
    (run : BookSem agileBook mem sponge r) : Result H Q mem r := by
  induction run with
  | mk r calls hr _ ih =>
    intro ok reg
    obtain ⟨src, hsrc, id, len, rs, ret, _, st, log, valid⟩ := hr
    have eq := agile_lookup bitsId bitsSrc rfl src hsrc (id.trans reg)
    subst src
    rw [← ret]
    refine Closing.meets_of_bwp bitsId "ssq_agile_bits" 1 4 bits256Prog
      (mem := mem) (sponge := sponge) (K := Result H Q mem) (P := FixedC H Q mem) ?_ _ _ _ _ rs len (st.trans ok) ?_
    · intro x y cs _ V es h0 h1 hv
      rw [← h0, ← h1]
      exact fixed_bwp hs (fun _ h e t => h t e) hv
    · intro qr hqr
      refine ⟨valid qr hqr, fun c hc => ih c ?_⟩
      rw [← log]
      exact List.mem_filterMap.mpr ⟨qr, hqr, hc⟩

def finderExpr (x : Dg) := bitsE (digits (bitsAt 256 x))

theorem Finder.meaning {x f : Dg} (call : Finder mem sponge x f)
    (hs : IsComp (comp H) (asked Q) sponge) (dictOk : Dict H Q mem) :
    Named H Q f (finderExpr x) := by
  obtain ⟨_, _, _, run, rfl⟩ := call
  exact ⟨flat_bits _, fixed_run hs run rfl rfl dictOk⟩

#assert_std_axioms fixed_bwp Finder.meaning

end PanZk.Zkvm.SolanaSquared.Agile.Dag
