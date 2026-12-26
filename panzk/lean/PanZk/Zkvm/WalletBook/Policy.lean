-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.WalletBook.Rules

/-!
# Opening the wallet policy

Poster and guardian steps use different parts of the same authenticated policy.
Its outer digest identifies all three sublists and the counts and delay.
-/

namespace PanZk.Zkvm.WalletBook

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Bushel.GuardedWallet (Policy State)
open PanZk.Bushel.PqQuorumWallet

set_option autoImplicit false

theorem policyM_bwp {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel}
    {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask} {gVal : Bool}
    {n : Nat} {es : ESt} {p : W .u64} {policy : DW}
    (hs : IsComp H Q sponge) (nb : ¬ Broken H Q) (hp : p.id < n) (hd : policy.Lt n) :
    SemBWP mem sponge CallOk V g gVal n es (policyM p policy) (fun o n' _ =>
      n ≤ n' ∧ o.1.Lt n' ∧ o.2.1.Lt n' ∧ o.2.2.1.Lt n' ∧ o.2.2.2.Lt n' ∧
      (gVal = true → ∀ (P : Policy) (s : State), Stands H Q P s (commit H P s) →
        policy.v V = chain H (policyBlocks H P) →
        o.1.v V = chain H (P.guardians.flatMap guardianBlocks) ∧
        o.2.1.v V = chain H (P.posters.flatMap fun d => [dgB d]) ∧
        o.2.2.1.v V = chain H (formulaBlocks P.recovery) ∧
        V o.2.2.2.a.id = w64 P.guardians.length ∧ V o.2.2.2.b.id = w64 P.posters.length ∧
        V o.2.2.2.c.id = w64 P.delay)) := by
  unfold policyM
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro z _ _ _ ⟨_, hz, _, hzero⟩
  refine (digestAt_bwp (by omega)).step ?_
  intro guardians _ _ _ ⟨_, hg, _⟩
  refine (digestAt_bwp (by omega)).step ?_
  intro posters _ _ _ ⟨_, ho, _⟩
  refine (digestAt_bwp (by omega)).step ?_
  intro formula _ _ _ ⟨_, hf, _⟩
  refine (digestAt_bwp (by omega)).step ?_
  intro nums _ _ _ ⟨_, hn, _⟩
  refine (chainM_bwp hs _ ⟨by exact Nat.lt_of_lt_of_le hz (by omega),
    by exact Nat.lt_of_lt_of_le hz (by omega), by exact Nat.lt_of_lt_of_le hz (by omega),
    by exact Nat.lt_of_lt_of_le hz (by omega)⟩ ?_).step ?_
  · refine List.forall_mem_cons.2 ⟨hg.mono (by omega), List.forall_mem_cons.2
      ⟨ho.mono (by omega), List.forall_mem_cons.2 ⟨hf.mono (by omega), ?_⟩⟩⟩
    intro y hy
    obtain rfl := List.mem_singleton.1 hy
    exact ⟨hn.a, hn.b, hn.c, Nat.lt_of_lt_of_le hz (by omega)⟩
  intro r _ _ _ ⟨_, hr, hchain⟩
  refine (sameD_bwp hr (hd.mono (by omega))).step ?_
  intro _ _ _ _ ⟨_, heq⟩
  refine .pure fun _ _ _ => ⟨by omega, hg.mono (by omega), ho.mono (by omega),
    hf.mono (by omega), hn.mono (by omega), ?_⟩
  intro on P s st hpolicy
  obtain ⟨e, asked⟩ := hchain on
  have ez : (zeroD z).v V = Dg.zero := Dg.ext hzero hzero hzero hzero
  rw [ez] at e asked
  have blocks := chain_eq nb asked st.asked.policy (e.symm.trans ((heq on).trans hpolicy))
  simp only [policyBlocks, List.map_cons, List.map_nil, List.cons.injEq, and_true] at blocks
  obtain ⟨a, b, c, d⟩ := blocks
  exact ⟨a, b, c, congrArg Dg.a d, congrArg Dg.b d, congrArg Dg.c d⟩

#assert_std_axioms policyM_bwp

end PanZk.Zkvm.WalletBook
