-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceAccountRead
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceAccountAccess
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceAccountFinish
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceAccountEffects
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceAccountDataSound

/-! A successful walk of region 31, parameterized by the contracts of
the program directory and wallet check. Each is required at the actual
arguments, with the full keys the book read. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}

variable {H : Comp} {Q : Asked} {Program Curve : RegionPost}

/-- Eliminate the access rule at its actual emitted output. The masks read by
the image check and the ownership decision come from the same execution. -/
theorem checkAccess_outputs (wallet : Provides CallOk 39 4 Curve)
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    {w : AccountW} {p : Word} {cs : List Word} {v : AccountView}
    (bw : w.Bound n) (hw : w.Reads mem V p cs v)
    (len : es.vals.length = n) (lt : g.id < n) (active : (V g.id).getLsbD 0 = true)
    (agree : Agree V (evalSOps (runSem (checkAccessW w) g n).2.2 es))
    (ok : (evalSOps (runSem (checkAccessW w) g n).2.2 es).status = 0#64)
    (log : ∀ qr ∈ (evalSOps (runSem (checkAccessW w) g n).2.2 es).log,
      EnvLogOk mem sponge CallOk qr) :
    let r := runSem (checkAccessW w) g n
    r.1.Bound r.2.1 ∧ r.1.Reads V v ∧ AccountAccess Curve v :=
  ((checkAccess_bwp (es := es) (g := g) wallet bw hw).hold len lt active agree ok log).2

/-- The closing stage uses the two digests and changed-cell count returned
by the image check, with all five fields bounded at that check's exit. -/
theorem checkImages_outputs (hs : IsComp H Q sponge) (hp : Provides CallOk 27 1 (DataHeadOk mem))
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    {w : AccountW} {a : AccessW} {i p : Word} {cs : List Word} {v : AccountView}
    (bw : w.Bound n) (hw : w.Reads mem V p cs v) (ba : a.Bound n) (ha : a.Reads V v)
    (rd : AccountRead mem Program i p cs v) (access : AccountAccess Curve v)
    (len : es.vals.length = n) (lt : g.id < n) (active : (V g.id).getLsbD 0 = true)
    (agree : Agree V (evalSOps (runSem (checkImagesW w a) g n).2.2 es))
    (ok : (evalSOps (runSem (checkImagesW w a) g n).2.2 es).status = 0#64)
    (log : ∀ qr ∈ (evalSOps (runSem (checkImagesW w a) g n).2.2 es).log,
      EnvLogOk mem sponge CallOk qr) :
    let r := runSem (checkImagesW w a) g n
    r.1.Bound r.2.1 ∧ AccountDataOk H Q mem v (r.1.val V) ∧
      V r.1.counted.id = cs.getD 9 0#64 + w64 (differentCells mem v.cells v.span) :=
  ((checkImages_bwp (es := es) (g := g) hs hp bw hw ba ha rd access).hold
    len lt active agree ok log).2

theorem account_bwp (hs : IsComp H Q sponge) (hp : Provides CallOk 27 1 (DataHeadOk mem))
    (program : Provides CallOk 34 4 Program) (wallet : Provides CallOk 39 4 Curve)
    (ih : Provides CallOk 31 12 (AccountOk H Q mem Program Curve)) :
    RegionBWP mem sponge CallOk 12 account (AccountOk H Q mem Program Curve) := by
  intro V es i p cs _ ei ep hv
  rw [account_stages]
  refine (openAccount_bwp program ei ep hv).step ?_
  intro w m _ _ ⟨start,bw,v,rd,hw⟩
  refine SemBWP.step (m := checkAccessW w)
    (P := fun a j _ => a.Bound j ∧ a.Reads V v ∧ AccountAccess Curve v)
    ⟨checkAccess_outputs wallet bw hw⟩ ?_
  intro a j _ le ⟨ba,ha,access⟩
  refine SemBWP.step (m := checkImagesW w a)
    (P := fun x l _ => x.Bound l ∧ AccountDataOk H Q mem v (x.val V) ∧
      V x.counted.id = cs.getD 9 0#64 + w64 (differentCells mem v.cells v.span))
    ⟨checkImages_outputs hs hp (bw.mono le) hw ba ha rd access⟩ ?_
  intro x l _ le' ⟨bx,data,count⟩
  exact finishAccount_bwp hs ih (by omega) hv (bw.mono (by omega)) hw bx rd access data count

theorem account_provides (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    (program : Provides (BookSem sbpfEvidenceBook mem sponge) 34 4 Program)
    (wallet : Provides (BookSem sbpfEvidenceBook mem sponge) 39 4 Curve) :
    Provides (BookSem sbpfEvidenceBook mem sponge) 31 12 (AccountOk H Q mem Program Curve) :=
  provides_of_bwp (name := "account") (prog := account)
    (by change accountSrc ∈ outerSrcs; simp [outerSrcs]) fun sub ih =>
      account_bwp hs ((dataHead_provides hp).restrict sub) (program.restrict sub) (wallet.restrict sub) ih

#assert_std_axioms dataBlock_provides dataHead_provides account_stages
  checkAccess_outputs checkImages_outputs account_bwp account_provides

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
