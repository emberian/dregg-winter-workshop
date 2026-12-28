-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.Entry
import PanZk.Zkvm.DirectoryWebAttestedChild.BookFacts
import PanZk.Zkvm.DirectoryWebAttestedChild.Composition
import PanZk.Zkvm.DirectoryWebAttestedChild.Identity

/-!
# An accepted run of the `WebAttested` directory child, under the pinned configuration

`directoryWebChild_pinned`: for an accepted run of `directoryWebChildBook` whose carried `config` is the
chain a directory account pins,
`chain [chain [chain [top, home, treasury, lease, roster, chain [policy, p0, p1, p2, p3, webPin]], credShape],
editPin, gatePin, studioPin]`, either the sponge is broken among the blocks asked, or the entry's facts
(`WebEntryFacts`) hold for values whose policy block and seat digests are the pinned ones. The facts carry
the zero place, the quorum call on those seats, the statement checks, the preimages and their digests,
the response calls, the challenge, and the settled root
`chain H [commitD50 H nameKey, commitD50 H stmt, identity]`.

The HTTPS subcalls are retained as runs, including their actual return
values. The signature and decryption proofs use the shared relocated books.
The tree, HTTP and JSON interpretations needed to strengthen this result
to the complete public-request policy are separate obligations.
-/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.DirectoryWebAttested (webIdentity webNameKey challengeRaw)
open PanZk.Zkvm.SolanaSquared.DirectoryEditChild (keccakP12Perm commitD50)
open PanZk.WitnessedCall (ofU8 toU8)
open PanZk.Zkvm.MlDsaBook (arrBytes)

set_option autoImplicit false

/-- **Pin to facts.** An accepted run under the pinned configuration establishes the entry's facts for the
pinned policy and seats, or the sponge is broken. -/
theorem directoryWebChild_pinned {H : Comp} {Q : Asked} {sponge : SpongeRel}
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
    ∃ v : WebVals, WebEntryFacts sponge H Q mem (dgAt r.carry 0) (dgAt r.carry 4) r.ret v ∧
      v.blk 12 = policy ∧ v.blk 13 = p0 ∧ v.blk 14 = p1 ∧ v.blk 15 = p2 ∧ v.blk 16 = p3 ∧ v.blk 4 = webPin := by
  by_cases nb : Book.Broken H Q
  · exact .inl nb
  · obtain ⟨v, f⟩ := directoryWebChild_facts hs hp directoryWebChild_unique directoryWebChild_has mem r hder hreg hst
    exact .inr ⟨v, f, f.pins_eq nb policy p0 p1 p2 p3 webPin top home treasury lease roster
      credShape editPin gatePin studioPin hPin hAskWeb hAskDir hAskAuth hAskCfg⟩

/-- Bind the parent's exact claim to the pinned policy, verified signatures,
profile GET, decrypted stream, and the challenge checked against the JSON
digest. The tree and parser calls here are executions. Their interpretations
are used separately by `WebEntryFacts.compose`. -/
theorem directoryWebChild_credential {H : Comp} {Q : Asked} {sponge : SpongeRel}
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
      SignedOpening sponge mem v (pinnedPolicy policy p0 p1 p2 p3) := by
  rcases directoryWebChild_pinned hs hp mem r hder hreg hst policy p0 p1 p2 p3 webPin
    top home treasury lease roster credShape editPin gatePin studioPin hPin hAskWeb hAskDir
    hAskAuth hAskCfg with bad | ⟨v, f, pol, k0, k1, k2, k3, pin⟩
  · exact .inl bad
  rcases f.settled_eq hn ht hc he with bad | ⟨key, msg, idn⟩
  · exact .inl bad
  have opening := f.signed_opening directoryWebChild_has hs hp
  rw [pol, k0, k1, k2, k3] at opening
  exact .inr ⟨v, f, pin, key, msg, idn, idn.symm.trans f.identity.1, key.symm.trans f.identity.2,
    f.quoted.trans (congrArg challengeRaw msg), opening⟩

#assert_std_axioms directoryWebChild_pinned directoryWebChild_credential
end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
