-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.Admission
import PanZk.Zkvm.DirectoryWebAttestedChild.BookFacts
import PanZk.Zkvm.DirectoryWebAttestedChild.Bound

/-! # Direct signature theorem under the directory's chosen policy and descriptor

The program opens the exact account chain, including all four possible
pin slots. Its verifier uses the active prefix of those slots. Neither
verifier membership nor the signature check is a premise of the theorem.
-/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild
open PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.DirectoryWebAttested
open PanZk.Zkvm.SolanaSquared.DirectoryEditChild (keccakP12Perm dgBytes)
open PanZk.Zkvm.FpPcsLink (shifted)
open PanZk.Zkvm.MlDsaBook (wd wd_shift arrBytes)
open PanZk.WitnessedCall (ofU8)
set_option autoImplicit false

private theorem admission_policy {sponge : SpongeRel} {H : Comp} {Q : Asked}
    {mem : Heap} {pre cfg : Dg} {x : Nat → Word}
    (a : Admission sponge H Q mem pre cfg x)
    {policy p0 p1 p2 p3 : Dg}
    (hp : headerBlock x 12 = policy) (h0 : headerBlock x 13 = p0) (h1 : headerBlock x 14 = p1)
    (h2 : headerBlock x 15 = p2) (h3 : headerBlock x 16 = p3)
    (ok : (arenaPolicy (shifted mem (x 68)) (x 49) (x 48) (x 50) (x 51)).Ok) :
    arenaPolicy (shifted mem (x 68)) (x 49) (x 48) (x 50) (x 51) = pinnedPolicy policy p0 p1 p2 p3 := by
  have bound : (x 49).toNat ≤ 4 := by
    unfold WebPolicy.Ok WebPolicy.check at ok
    simp only [Bool.and_eq_true, arenaPolicy, List.length_map, List.length_range] at ok
    exact of_decide_eq_true ok.1.1.1.2
  have words : ∀ i, i < 16 → wd (shifted mem (x 68)) 154#64 i =
      (p0.words ++ (p1.words ++ (p2.words ++ p3.words))).getD i 0#64 := by
    intro i hi
    have moved : wd (shifted mem (x 68)) 154#64 i = wd mem (x 68 + w64 154) i := by
      simp only [wd, shifted, BitVec.add_assoc]
      rfl
    rw [moved, wd_shift, ← h0, ← h1, ← h2, ← h3]
    exact a.pins i hi
  subst policy
  unfold arenaPolicy pinnedPolicy
  have len : ([p0,p1,p2,p3].take (headerBlock x 12).b.toNat).length = (x 49).toNat := by
    rw [List.length_take]
    exact Nat.min_eq_left bound
  have pins : (List.range (x 49).toNat).map (fun i => ofU8 (seat (shifted mem (x 68)) i)) =
      ([p0,p1,p2,p3].take (headerBlock x 12).b.toNat).map (fun d => ofU8 (dgBytes d)) := by
    apply List.ext_getElem (by rw [List.length_map, List.length_range, List.length_map, len])
    intro i hi _
    have il : i < (x 49).toNat := by simpa using hi
    simp only [List.getElem_map, List.getElem_range, List.getElem_take, seat]
    rw [array32, wd_shift, wd_shift, wd_shift, wd_shift]
    rw [words _ (by omega), words _ (by omega), words _ (by omega), words _ (by omega)]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
  rw [pins] <;> rfl

theorem directoryWebChild_signed {H : Comp} {Q : Asked} {sponge : SpongeRel}
    (hs : IsComp H Q sponge) (hp : Book.IsPerm keccakP12Perm sponge)
    (mem : Heap)
    (r : SRec) (hder : BookSem directoryWebChildBook mem sponge r)
    (hreg : r.region = 0#64) (hst : r.status = 0#64)
    (policy p0 p1 p2 p3 webPin top home treasury lease roster credShape editPin gatePin studioPin : Dg)
    (hPin : dgAt r.carry 4 = chain H [chain H [chain H [top, home, treasury, lease, roster,
        chain H [policy, p0, p1, p2, p3, webPin]], credShape], editPin, gatePin, studioPin])
    (hAskWeb : ChainIn H Q Dg.zero [policy, p0, p1, p2, p3, webPin])
    (hAskDir : ChainIn H Q Dg.zero [top, home, treasury, lease, roster, chain H [policy, p0, p1, p2, p3, webPin]])
    (hAskAuth : ChainIn H Q Dg.zero [chain H [top, home, treasury, lease, roster,
        chain H [policy, p0, p1, p2, p3, webPin]], credShape])
    (hAskCfg : ChainIn H Q Dg.zero [chain H [chain H [top, home, treasury, lease, roster,
        chain H [policy, p0, p1, p2, p3, webPin]], credShape], editPin, gatePin, studioPin]) :
    Book.Broken H Q ∨
    ∃ x, Admission sponge H Q mem (dgAt r.carry 0) (dgAt r.carry 4) x ∧
      headerBlock x 4 = webPin ∧
      let pol := pinnedPolicy policy p0 p1 p2 p3
      let arena := shifted mem (x 68)
      let stmt := arenaStatement arena
      pol.Ok ∧ stmt.length = 387 ∧ Signed87 pol stmt ∧
        signedMessage stmt = arrBytes arena 128#64 408 := by
  by_cases nb : Book.Broken H Q
  · exact .inl nb
  obtain ⟨x, a, ok, len, sig, msg⟩ := directoryWebChild_majority hs hp directoryWebChild_unique
    directoryWebChild_has hder hreg hst
  have c1 := chain_eq nb a.cfgChain hAskCfg (a.cfgVal.symm.trans hPin)
  have c2 := chain_eq nb a.authChain hAskAuth (a.authVal.symm.trans (List.cons.inj c1).1)
  have c3 := chain_eq nb a.dirChain hAskDir (a.dirVal.symm.trans (List.cons.inj c2).1)
  simp only [List.cons.injEq, eq_self, and_true] at c3
  have c4 := chain_eq nb a.webChain hAskWeb c3.2.2.2.2.2
  simp only [List.cons.injEq, eq_self, and_true] at c4
  obtain ⟨e, e0, e1, e2, e3, pin⟩ := c4
  have eq := admission_policy a e e0 e1 e2 e3 ok
  rw [eq] at ok sig
  exact .inr ⟨x, a, pin, ok, len, sig, msg⟩

#assert_std_axioms directoryWebChild_signed
end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
