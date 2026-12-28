-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputBytes
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceCommon

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.MlDsaBook (vs)
open PanZk.Zkvm.ProofFission.Book (Below)

set_option autoImplicit false

variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}

/-- The guarded recursive edge of the four input regions. The continuation
receives either a full successful child contract or the value of the last lane. -/
theorem bwp_inputNext {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    {rid nc : Nat} {P : RegionPost} {cond : W .mask} {callee x y : Wire}
    {cs : Words} {last : SemM Wire} {stop : Word → Prop}
    (ih : Provides CallOk rid nc P) (hc : cond.id < n) (hr : callee.id < n)
    (hx : x.id < n) (hy : y.id < n) (hb : Below cs n)
    (vr : V callee.id = BitVec.ofNat 64 rid) (hl : cs.length = nc)
    (finish : ∀ {g' n' es'}, n < n' →
      SemBWP mem sponge CallOk V g' (!(V cond.id).getLsbD 0) n' es' last
        (fun o k _ => n' ≤ k ∧ o.id < k ∧ ((V cond.id).getLsbD 0 = false → stop (V o.id)))) :
    SemBWP mem sponge CallOk V g true n es (ifW cond (callNextW callee x y cs) last)
      (fun o _ _ => if (V cond.id).getLsbD 0 then P (V x.id) (V y.id) (vs V cs) (V o.id)
        else stop (V o.id)) := by
  refine (bwp_ifW hc
    (Q1 := fun o k _ => n < k ∧ o.id < k ∧ ((V cond.id).getLsbD 0 = true →
      P (V x.id) (V y.id) (vs V cs) (V o.id)))
    (Q2 := fun o k _ => n < k ∧ o.id < k ∧ ((V cond.id).getLsbD 0 = false → stop (V o.id)))
    ?_ ?_ (fun _ _ _ h => ⟨h.1, h.2.1⟩) (fun _ _ _ h => ⟨h.1, h.2.1⟩)).weaken ?_
  · intro g' n' es' hn _
    refine (bwp_callNextW (by omega) (by omega) (by omega) (below_mono hb (by omega))).weaken ?_
    intro o _ _ _ ⟨_, ho, hcall, _⟩
    exact ⟨by omega, ho, fun h => ih _ (hcall (by simp [h])) rfl vr (by simpa using hl)⟩
  · intro _ _ _ h g' n' es' hn _
    rw [Bool.true_and]
    refine (finish (Nat.lt_trans h.1 hn)).weaken ?_
    intro o _ _ _ ⟨hle, ho, hv⟩
    exact ⟨Nat.lt_of_lt_of_le (Nat.lt_trans h.1 hn) hle, ho, hv⟩
  · rintro o _ _ _ ⟨t, f, _, _, _, _, _, _, _, _, ht, hf, hv⟩
    rw [hv]
    split
    · exact ht.2.2 ‹_›
    · exact hf.2.2 (by simp_all only [Bool.not_eq_true])

#assert_std_axioms bwp_inputNext

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
