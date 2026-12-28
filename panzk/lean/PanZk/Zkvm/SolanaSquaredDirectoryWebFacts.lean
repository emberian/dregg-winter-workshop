-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredDirectoryWebSound
import PanZk.Zkvm.SolanaSquaredDirectoryWebGifts
import PanZk.Zkvm.DirectoryWebAttestedChild.Certificate
import PanZk.Zkvm.DirectoryWebAttestedChild.JsonAtPath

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
open PanZk.Zkvm.MlDsaBook (arrBytes wd)
open PanZk.WitnessedCall (ofU8 toU8 PathSeg)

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
    MatchingWeb H Q mem webMem sp cfg t x out (trailer mem) (mem 5#64).2 v := by
  obtain ⟨ne, stmt, debt, chainAsked, nameAsked, stmtAsked⟩ := e.claim web
  let b := trailer mem
  obtain ⟨opening, pos, ans⟩ := h.web ne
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
  refine ⟨opening, e.policy nb opening, pos, ans, f, ?_, eq.1, msg, eq.2.2,
    eq.1.symm.trans f.identity.2, eq.2.2.symm.trans f.identity.1,
    f.quoted.trans (congrArg challengeRaw msg), ?_⟩
  · simpa only [List.cons.injEq, and_true] using pins
  have signed := f.profile_response directoryWebChild_has hs hp
  rw [pins.1, pins.2.1, pins.2.2.1, pins.2.2.2.1, pins.2.2.2.2.1] at signed
  exact signed

/-- A nonzero debt and matching executions suffice. The edit run determines
the operation and mode. The web run fixes the field, both quotation marks
and the challenge at the addresses in its original header. -/
theorem Checked.web_facts (h : Checked H Q mem sp cfg t)
    (active : trailer mem 0 ≠ Dg.zero) (nb : ¬ Book.Broken H Q)
    (hs : IsComp H Q sp) (hp : Book.IsPerm keccakP12Perm sp)
    {er : SRec} (edit : BookSem webEditChildBook arena sp er)
    (reg : er.region = 0#64) (success : er.status = 0#64)
    (bound : dgAt er.carry 0 = t.bound) (ecfg : dgAt er.carry 4 = cfg)
    (post : recAt arena (arena er.ret).1 = t.settled H)
    {r : SRec} (run : BookSem directoryWebChildBook webMem sp r)
    (entry : r.region = 0#64) (ok : r.status = 0#64)
    (config : dgAt r.carry 4 = cfg) (out : recAt webMem (webMem r.ret).1 = t.due) :
    ∃ x v, OpenEdit H Q cfg t arena er.ret x ∧ IsWeb t x ∧
      MatchingWeb H Q mem webMem sp cfg t x r.ret (trailer mem) (mem 5#64).2 v ∧
      SegAt webMem (wd webMem 0#64 75) (.key (webEndpoint webMem v).field) ∧
      PiecesAt webMem (wd webMem 0#64 81) 0#64 [⟨w64 cConst, w64 oQuote, 1#64, 0#64⟩] ∧
      PiecesAt webMem (wd webMem 0#64 81) 65#64 [⟨w64 cConst, w64 oQuote, 1#64, 0#64⟩] ∧
      ofU8 (arrBytes webMem (wd webMem 0#64 81) 66) = challengeRaw (DirectoryWebEdit.registration x) ∧
      ∀ s : PathSeg, SegAt webMem (wd webMem 0#64 75) s → s = .key (webEndpoint webMem v).field := by
  obtain ⟨x, e⟩ := h.open_edit nb hs hp edit reg success bound ecfg post
  have web := e.isWeb_of_due (fun z => active (h.dueAt.symm.trans z))
  obtain ⟨v, f⟩ := directoryWebChild_facts hs hp directoryWebChild_unique directoryWebChild_has
    webMem r run entry ok
  have zero := f.preZero
  rw [zero, config] at f
  have matched := h.match_facts e web nb hs hp f out
  have path := f.path
  rw [f.hdr 75 (by decide)] at path
  refine ⟨x, v, e, web, matched, path.1, ?_, ?_, ?_, ?_⟩
  · rw [← f.hdr 81 (by decide)]
    exact f.quoteA
  · rw [← f.hdr 81 (by decide)]
    exact f.quoteB
  · rw [← f.hdr 81 (by decide)]
    exact matched.quoted
  · intro s seg
    have other : PathAt webMem (wd webMem 0#64 75) [s] := ⟨seg, trivial⟩
    exact (List.cons.inj (other.unique path rfl)).1

open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmLinks
open PanZk.Zkvm.TransparentDuplex (realSponge)
open PanZk.Zkvm.SolanaSquared.DirectoryReceiver (Descriptor Collision Accepted)

/-- The parent and the matching children have different sets of calls.
The opening argument only compares queries in those traces. -/
def recordedRows (ts : List Trace) : SpongeRel :=
  fun io => ∃ t ∈ ts, t.spongeRel io

theorem trace_rows (ts : List Trace) (dom : UInt8)
    (tab : ∀ t ∈ ts, ∀ j, j < 2 ^ t.spongeLg →
      ∃ v, (keccakSponge64Circuit 12 dom).Sat v ∧ spongeRec t j = spongeRecOf 12 v)
    (aligned : ∀ t ∈ ts, ∀ l ∈ t.tabs, ∀ p ∈ (compile l.1).alignedPorts, ¬ isPerm p →
      ∀ i, i < l.2.length →
        ∃ v, (keccakSponge64Circuit 12 dom).Sat v ∧ compRec t l.1 p i = spongeRecOf 12 v)
    (perms : ∀ t ∈ ts, ∀ l ∈ t.tabs, ∀ p ∈ (compile l.1).alignedPorts, isPerm p →
      ∀ w ∈ l.2, PermReal 12 (p.vals.map w)) :
    (∀ io, recordedRows ts io → realSponge 12 dom io) ∧
      IsComp (rowComp dom) (rowQueries (recordedRows ts)) (recordedRows ts) ∧
      Book.IsPerm keccakP12Perm (recordedRows ts) := by
  have real : ∀ io, recordedRows ts io → realSponge 12 dom io := by
    rintro io ⟨t, h, row⟩
    exact spongeRel_real t 12 dom (tab t h) (aligned t h) (perms t h) io row
  exact ⟨real, compression_of_rows real, GiftLeg.permutation_of_rows real⟩

/-- A registration from the parent and both matching executions. The
matching edit's two roots are fixed by the proof at the primary address.
The web result must be the debt in the original trailer. Its descriptor
comparison is at the secondary address, on the same public configuration. -/
theorem trace_registration (parent edit web : Trace) (dom : UInt8)
    (tab : ∀ t ∈ [parent, edit, web], ∀ j, j < 2 ^ t.spongeLg →
      ∃ v, (keccakSponge64Circuit 12 dom).Sat v ∧ spongeRec t j = spongeRecOf 12 v)
    (aligned : ∀ t ∈ [parent, edit, web], ∀ l ∈ t.tabs, ∀ p ∈ (compile l.1).alignedPorts, ¬ isPerm p →
      ∀ i, i < l.2.length →
        ∃ v, (keccakSponge64Circuit 12 dom).Sat v ∧ compRec t l.1 p i = spongeRecOf 12 v)
    (perms : ∀ t ∈ [parent, edit, web], ∀ l ∈ t.tabs, ∀ p ∈ (compile l.1).alignedPorts, isPerm p →
      ∀ w ∈ l.2, PermReal 12 (p.vals.map w))
    (nb : ¬ Book.Broken (rowComp dom) (rowQueries (recordedRows [parent, edit, web])))
    {r er wr : SRec}
    (run : BookSem webEditBook (heapOf parent.arena) parent.spongeRel r)
    (entry : r.region = 9#64) (ok : r.status = 0#64) (active : trailer (heapOf parent.arena) 0 ≠ Dg.zero)
    (child : BookSem webEditChildBook (heapOf edit.arena) edit.spongeRel er)
    (reg : er.region = 0#64) (success : er.status = 0#64)
    (bound : dgAt er.carry 0 = dgS (Closing.outOf (heapOf parent.arena) (heapOf parent.arena 5#64).1)
      (nameWords + preAt))
    (ecfg : dgAt er.carry 4 = dgAt r.carry 4)
    (post : recAt (heapOf edit.arena) (heapOf edit.arena er.ret).1 =
      dgS (Closing.outOf (heapOf parent.arena) (heapOf parent.arena 5#64).1) (nameWords + settledAt))
    (profile : BookSem directoryWebChildBook (heapOf web.arena) web.spongeRel wr)
    (start : wr.region = 0#64) (good : wr.status = 0#64) (config : dgAt wr.carry 4 = dgAt r.carry 4)
    (out : recAt (heapOf web.arena) (heapOf web.arena wr.ret).1 = trailer (heapOf parent.arena) 0) :
    let H := rowComp dom
    let sp := recordedRows [parent, edit, web]
    let Q := rowQueries sp
    let mem := heapOf parent.arena
    let cfg := dgAt r.carry 4
    ∃ t x v, Checked H Q mem sp cfg t ∧ OpenEdit H Q cfg t (heapOf edit.arena) er.ret x ∧
      IsWeb t x ∧ MatchingWeb H Q mem (heapOf web.arena) sp cfg t x wr.ret (trailer mem) (mem 5#64).2 v ∧
      WebAnswer H Q (BookSem webEditBook mem sp) mem t.authority cfg
        (chain H (webBlocks H x.act.nameKey (registration x) x.webIdentity)) (trailer mem) ∧
      ∀ d : Descriptor, trailer mem 12 = d.name → d.forBook directoryWebChildBook = true →
        Collision d mem (mem 5#64).2 ∨ Accepted d directoryWebChildBook cfg Dg.zero
          (chain H (webBlocks H x.act.nameKey (registration x) x.webIdentity)) := by
  obtain ⟨verified, hs, hp⟩ := trace_rows [parent, edit, web] dom tab aligned perms
  let rows := recordedRows [parent, edit, web]
  have joined {b : SemBook} {u : Trace} {s : SRec} (hu : u ∈ [parent, edit, web])
      (call : BookSem b (heapOf u.arena) u.spongeRel s) : BookSem b (heapOf u.arena) rows s :=
    bookSem_mono _ _ (fun _ row => ⟨u, hu, row⟩) _ call
  obtain ⟨t, h, _, opn, _, receiver⟩ :=
    checked_receiver verified (joined (by simp) run) entry ok active
  have primary := h.edit
  rw [h.baseAt] at primary
  obtain ⟨x, v, e, mode, matched, _⟩ :=
    h.web_facts active nb hs hp
      (joined (by simp) child) reg success (bound.trans primary.2.2.1) ecfg (post.trans primary.2.2.2)
      (joined (by simp) profile) start good config (out.trans h.dueAt.symm)
  refine ⟨t, x, v, h, e, mode, matched, h.registration e mode, ?_⟩
  intro d pin valid
  obtain ⟨_, stmt, debt, _⟩ := e.claim mode
  rw [← stmt, ← debt, h.dueAt]
  exact receiver d _ nb opn pin valid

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

#assert_std_axioms trace_rows trace_registration Checked.match_facts Checked.web_facts wrong_claim_refused

end PanZk.Zkvm.SolanaSquared.DirectoryWebEdit
