-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredDirectoryWebSound
import PanZk.Zkvm.DirectoryWebAttestedChild.Certificate

/-! Open the web entry's settled claim against the matching edit. The name
and the identity use the same profile bytes. The quorum signs under the
policy and four seat digests which selected the actual verifier call. -/
namespace PanZk.Zkvm.SolanaSquared.DirectoryWebEdit

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.SolanaSquared.DirectoryFrame
open PanZk.Zkvm.SolanaSquared.DirectoryEditChild
open PanZk.Zkvm.SolanaSquared.DirectoryWebChild
open PanZk.Zkvm.SolanaSquared.DirectoryWebAttested (webIdentity webNameKey challengeRaw)
open PanZk.Zkvm.MlDsaBook (arrBytes)
open PanZk.WitnessedCall (ofU8 toU8)

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {mem arena webMem : Heap}
  {sp : SpongeRel} {cfg : Dg} {t : Request} {ret : Word} {x : EditChildWitness}

/-- All three facts are tied to one and the same invocation and one
configuration. Extracting the entry facts from the VM is a separate step. -/
structure MatchingWeb (H : Comp) (Q : Asked) (mem webMem : Heap) (sp : SpongeRel) (cfg : Dg)
    (t : Request) (x : EditChildWitness) (out : Word) (b : Nat → Dg) (base : Word) (v : WebVals) : Prop where
  opening : WebOpening H Q t.authority b
  committed : x.webC = chain H [b 7, b 8, b 9, b 10, b 11, b 12]
  pos : 0 < base.toNat
  checked : Answers (BookSem webEditBook mem sp) mem base (b 12) cfg Dg.zero t.due
  facts : WebEntryFacts sp H Q webMem Dg.zero cfg out v
  pins : [v.blk 12, v.blk 13, v.blk 14, v.blk 15, v.blk 16, v.blk 4] =
    [b 7, b 8, b 9, b 10, b 11, b 12]
  name : v.nameKey = x.act.nameKey
  statement : v.stmt = registration x
  identity : v.ident = x.webIdentity
  locator : x.act.nameKey = webNameKey (toU8 (originAt webMem v)) (toU8 (handleAt webMem v)) v.tag
  profile : x.webIdentity = webIdentity (toU8 (originAt webMem v)) (toU8 (handleAt webMem v))
  quoted : ofU8 (arrBytes webMem (v.x 81) 66) = challengeRaw (registration x)
  response : ProfileResponse sp webMem v (pinnedPolicy (b 7) (b 8) (b 9) (b 10) (b 11))

theorem Checked.match_facts (h : Checked H Q mem sp cfg t) (e : OpenEdit H Q cfg t arena ret x)
    (web : IsWeb t x) (nb : ¬ Book.Broken H Q) (hs : IsComp H Q sp) (hp : Book.IsPerm keccakP12Perm sp)
    {v : WebVals} {out : Word} (f : WebEntryFacts sp H Q webMem Dg.zero cfg out v)
    (settled : recAt webMem (webMem out).1 = t.due) :
    ∃ b base, MatchingWeb H Q mem webMem sp cfg t x out b base v := by
  obtain ⟨ne, stmt, debt, chainAsked, nameAsked, stmtAsked⟩ := e.claim web
  obtain ⟨b, base, opening, pos, ans⟩ := h.web ne
  have cfgVal := h.cfgVal
  have cfgAsk := h.cfgAsk
  have opn := opening
  obtain ⟨auth, top, dir, pol, _⟩ := opn
  rw [auth] at cfgVal cfgAsk
  have pins := f.pins_eq nb (b 7) (b 8) (b 9) (b 10) (b 11) (b 12)
    (b 2) (b 3) (b 4) (b 5) (b 6) (b 1) t.editPin t.gatePin t.studioPin
    cfgVal pol dir top cfgAsk
  have eq := (f.settled_eq (name := x.act.nameKey) (stmt := x.stmt) (ident := x.webIdentity)
    nameAsked stmtAsked chainAsked (settled.trans debt)).resolve_left nb
  have msg := eq.2.1.trans stmt
  refine ⟨b, base, opening, e.policy nb opening, pos, ans, f, ?_, eq.1, msg, eq.2.2,
    eq.1.symm.trans f.identity.2, eq.2.2.symm.trans f.identity.1,
    f.quoted.trans (congrArg challengeRaw msg), ?_⟩
  · simpa only [List.cons.injEq, and_true] using pins
  have signed := f.profile_response directoryWebChild_has hs hp
  rw [pins.1, pins.2.1, pins.2.2.1, pins.2.2.2.1, pins.2.2.2.2.1] at signed
  exact signed

/-- Open a successful receiver execution on the exact debt and configuration
checked by the leg. The zero place follows from the web entry itself. -/
theorem Checked.web_facts (h : Checked H Q mem sp cfg t) (e : OpenEdit H Q cfg t arena ret x)
    (web : IsWeb t x) (nb : ¬ Book.Broken H Q) (hs : IsComp H Q sp) (hp : Book.IsPerm keccakP12Perm sp)
    {r : SRec} (run : BookSem directoryWebChildBook webMem sp r)
    (entry : r.region = 0#64) (ok : r.status = 0#64)
    (config : dgAt r.carry 4 = cfg) (out : recAt webMem (webMem r.ret).1 = t.due) :
    ∃ b base v, MatchingWeb H Q mem webMem sp cfg t x r.ret b base v := by
  obtain ⟨v, f⟩ := directoryWebChild_facts hs hp directoryWebChild_unique directoryWebChild_has
    webMem r run entry ok
  have zero := f.preZero
  rw [zero, config] at f
  obtain ⟨b, base, matched⟩ := h.match_facts e web nb hs hp f out
  exact ⟨b, base, v, matched⟩

/-- In particular, a response for the same profile cannot stand in for
one quoting a different registration. -/
#tooth wrong_claim_refused : ∀ {H Q cfg t arena ret x sp webMem out v},
    OpenEdit H Q cfg t arena ret x → IsWeb t x → ¬ Book.Broken H Q →
    WebEntryFacts sp H Q webMem Dg.zero cfg out v →
    (v.nameKey ≠ x.act.nameKey ∨ v.stmt ≠ registration x ∨ v.ident ≠ x.webIdentity) →
    recAt webMem (webMem out).1 ≠ t.due := by
  intro H Q cfg t arena ret x sp webMem out v e web nb f wrong settled
  obtain ⟨_, stmt, debt, chainAsked, nameAsked, stmtAsked⟩ := e.claim web
  obtain ⟨n, s, i⟩ := (f.settled_eq (name := x.act.nameKey) (stmt := x.stmt)
    (ident := x.webIdentity) nameAsked stmtAsked chainAsked (settled.trans debt)).resolve_left nb
  rcases wrong with bad | bad | bad
  · exact bad n
  · exact bad (s.trans stmt)
  · exact bad i

#assert_std_axioms Checked.match_facts Checked.web_facts wrong_claim_refused

end PanZk.Zkvm.SolanaSquared.DirectoryWebEdit
