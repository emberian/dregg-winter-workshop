-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.WalletBook.GuardContract
import PanZk.Zkvm.WalletBook.ReleaseContract
import PanZk.Zkvm.WalletBook.Rules

/-!
# Region 19 of the wallet book

The region hashes a guardian's two blocks in order, checks that the corresponding
cell says exactly whether it called region 20, and advances one cell. The last
iteration authenticates the digest and all earlier iterations use its result.
-/

namespace PanZk.Zkvm.WalletBook

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.MlDsaBook
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book (Below)
open PanZk.Bushel.PqQuorumWallet (guardianBlocks)

set_option autoImplicit false

private theorem guardWires {x : DW} {n : Nat} {xs : List (W .u64)}
    (hx : x.Lt n) (hxs : Below xs n) : Below (x.wires ++ xs) n :=
  .cons hx.a (.cons hx.b (.cons hx.c (.cons hx.d hxs)))

set_option maxHeartbeats 1000000 in
theorem guard_region {book : SemBook} {sponge : SpongeRel} {H : Comp} {Q : Asked}
    (hs : IsComp H Q sponge) (K : BookContracts book) (h19 : K 19 = guardC H Q)
    (h20 : K 20 = releaseC) : RegionSatisfiesContract book sponge K guardSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h19]
  unfold guardProg oneIf
  mstep p hp
  mstep n hn
  mstep lane hlane
  mstep r hr
  mstep zero h0
  mstep one h1
  bfrag digestAt_bwp (by wlt) with g hg
  bfrag digestAt_bwp (by wlt) with root hroot
  mstep q hq
  mstep s hs₁
  mstep on hon
  mstep said hsaid
  mstep up hup
  mstep req hreq
  mstep k hk
  refine bwp_withGuard_bind (by wlt) fun _ _ _ _ _ => ?_
  refine (bwp_callW (by wlt) (by wlt) (by wlt)
    (guardWires (by dlt) (guardWires (x := root) (xs := []) (by dlt) .nil))).weaken ?_
  intro _ _ _ _ ⟨_, _, hcall, _⟩
  bfrag hashD_bwp hs (by dlt) (by dlt) with acc₁ ha
  bfrag hashD_bwp hs (by dlt) (by dlt) with acc' hb
  mstep n' hn'
  mstep more hmore
  mstep last hlast
  refine bwp_withGuard_bind (by wlt) fun _ _ _ _ _ => ?_
  refine (sameD_bwp (by dlt) (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, heq⟩
  mstep p' hp'
  mstep r' hr'
  refine (bwp_loopW (by wlt) (by wlt) (by wlt) (by wlt)
    (guardWires (by dlt) (guardWires (by dlt) (.cons (by wlt) (.cons (by wlt) .nil)))) rfl).weaken ?_
  intro ret _ _ _ ⟨_, hnext⟩
  have tail : ∃ bs, ChainIn H Q (acc'.v V) bs ∧
      chainFrom H (acc'.v V) bs = DW.v V (dwAt 6) ∧
      GuardRows mem (V lane.id) (V r.id + 1#64) bs := by
    by_cases stop : V n'.id = 0#64
    · have lastOn : (V last.id).getLsbD 0 = true := by
        rw [hlast, hmore, maskOf_not_eq, maskOf_getLsbD_zero]
        simp [stop]
      exact ⟨[], trivial, heq (by rw [lastOn]; rfl), .nil⟩
    · obtain ⟨_, _, recOk⟩ := hnext (by rw [hmore, maskOf_getLsbD_zero]; simp [stop])
      have next := recOk rfl
      rw [show cGuard.toNat = 19 from rfl, h19] at next
      rw [← hr']
      exact next
  have hacc : DW.v V (dwAt 2) = dgAt cs 0 :=
    Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have hgoal : DW.v V (dwAt 6) = dgAt cs 4 :=
    Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  have hL := hlane.trans (hvc 8 (by decide))
  have hR := hr.trans (hvc 9 (by decide))
  rw [hb.1, ha.1] at tail
  obtain ⟨bs, queried, digest, rows⟩ := tail
  unfold guardC
  rw [← hacc, ← hgoal, ← hL, ← hR]
  refine ⟨g.v V :: root.v V :: bs, ⟨ha.2, by rw [← ha.1]; exact hb.2, queried⟩,
    digest, .cons ?_ rows⟩
  have bit : (mem (V r.id)).1 = (if (V on.id).getLsbD 0 then 1#64 else 0#64) := by
    dsimp only [W.toConsPtr] at hsaid
    rw [← hsaid.1, hreq, hup, h1, h0]
  cases h : (V on.id).getLsbD 0 with
  | false => exact .inl (by rw [bit, h]; rfl)
  | true =>
    refine .inr ⟨by rw [bit, h]; rfl, ?_⟩
    intro recG fit eq
    have sub := hcall (by rw [h]; rfl) rfl
    rw [hk, show cRelease.toNat = 20 from rfl, h20] at sub
    apply sub recG fit
    simp only [guardianBlocks, List.cons.injEq, and_true] at eq
    rw [eq.1, eq.2]
    rfl

#assert_std_axioms guard_region

end PanZk.Zkvm.WalletBook
