-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.Verified
import PanZk.Zkvm.DirectoryWebAttestedChild.Profile

/-! # An accepted web child for a particular directory claim

Under the account pin and an opening of the child's settled root, the
signatures, request and committed record list all refer to the profile
of that name. The list decrypts to a whole HTTP 200 and the JSON scan
starts at the exact body boundary with the checked field and challenge.
An interpretation of what the scanner selected is a further obligation.
-/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.DirectoryWebAttested (webIdentity webNameKey challengeRaw)
open PanZk.Zkvm.SolanaSquared.DirectoryEditChild (keccakP12Perm commitD50)
open PanZk.WitnessedCall (ofU8 toU8)
open PanZk.Zkvm.MlDsaBook (arrBytes)

set_option autoImplicit false

theorem directoryWebChild_profile {H : Comp} {Q : Asked} {sponge : SpongeRel}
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
        chain H [policy, p0, p1, p2, p3, webPin]], credShape], editPin, gatePin, studioPin])
    (name stmt : D50) (ident : Dg)
    (hn : Q ⟨name.a, name.b, name.c, name.d⟩ ⟨name.e, name.f, name.g, 0#64⟩)
    (ht : Q ⟨stmt.a, stmt.b, stmt.c, stmt.d⟩ ⟨stmt.e, stmt.f, stmt.g, 0#64⟩)
    (hc : ChainIn H Q Dg.zero [commitD50 H name, commitD50 H stmt, ident])
    (he : recAt mem (mem r.ret).1 = chain H [commitD50 H name, commitD50 H stmt, ident]) :
    Book.Broken H Q ∨
    ∃ v : WebVals, WebEntryFacts sponge H Q mem (dgAt r.carry 0) (dgAt r.carry 4) r.ret v ∧
      v.blk 4 = webPin ∧ v.nameKey = name ∧ v.stmt = stmt ∧ v.ident = ident ∧
      ident = webIdentity (toU8 (originAt mem v)) (toU8 (handleAt mem v)) ∧
      name = webNameKey (toU8 (originAt mem v)) (toU8 (handleAt mem v)) v.tag ∧
      ofU8 (arrBytes mem (v.x 81) 66) = challengeRaw stmt ∧
      ProfileResponse sponge mem v (pinnedPolicy policy p0 p1 p2 p3) := by
  rcases directoryWebChild_credential hs hp mem r hder hreg hst policy p0 p1 p2 p3 webPin
    top home treasury lease roster credShape editPin gatePin studioPin hPin hAskWeb hAskDir
    hAskAuth hAskCfg name stmt ident hn ht hc he with bad | ⟨v, f, pin, key, msg, idn, idEq, keyEq, quote, _⟩
  · exact .inl bad
  by_cases nb : Book.Broken H Q
  · exact .inl nb
  obtain ⟨pol, k0, k1, k2, k3, _⟩ := f.pins_eq nb policy p0 p1 p2 p3 webPin top home treasury
    lease roster credShape editPin gatePin studioPin hPin hAskWeb hAskDir hAskAuth hAskCfg
  have response := f.profile_response directoryWebChild_has hs hp
  rw [pol, k0, k1, k2, k3] at response
  exact .inr ⟨v, f, pin, key, msg, idn, idEq, keyEq, quote, response⟩

#assert_std_axioms directoryWebChild_profile
end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
