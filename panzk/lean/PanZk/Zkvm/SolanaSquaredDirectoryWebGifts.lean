-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredGiftLegSound
import PanZk.Zkvm.SolanaSquaredDirectoryBookSound
import PanZk.Zkvm.SolanaSquaredDirectoryReceiver
import PanZk.Zkvm.DirectoryWebAttestedChild.Certificate

/-! Gift approval and web registration share the same receiver, directory
authority and three-block claim. Approval also binds the identity the sender
named, the amount of the approved note and the approved leaf in the statement.
Graduation and refund retain the original exact-payment checks. -/
namespace PanZk.Zkvm.SolanaSquared.GiftLeg

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.GiftBoard
open PanZk.Zkvm.SolanaSquared.DirectoryFrame (WebOpening)
open PanZk.Zkvm.SolanaSquared.DirectoryEditChild (commitD50 hashRegister keccakP12Perm)
open PanZk.Zkvm.SolanaSquared.DirectoryWebChild
open PanZk.Zkvm.SolanaSquared.DirectoryWebAttested (webIdentity webNameKey challengeRaw)
open PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.MlDsaBook (arrBytes)
open PanZk.WitnessedCall (ofU8 toU8)
open PanZk.Zkvm.SolanaSquared.DirectoryReceiver (Descriptor Collision Accepted accepted)
open PanZk.Zkvm.TransparentDuplex (realSponge)

set_option autoImplicit false

variable {H : Comp} {Q : Asked}

theorem Run.web_approval {dom : UInt8} {sp : SpongeRel} (real : ∀ io, sp io → realSponge 12 dom io)
    {mem : Heap} {pre config : Dg} {ret : Word}
    {a : Account} {place : Place} {t : Terms} {p : Payee} {auth root : Dg} {held : Word}
    (r : Run H Q keccakP12Perm (BookSem (book .approve) mem sp) mem
      .approve pre config ret a place (.approve t p) auth root held)
    (nb : ¬ Book.Broken H Q) {identity salt : Dg}
    (meant : t.policy = H identity salt) (asked : Q identity salt)
    {b : Nat → Dg} (opening : WebOpening H Q auth b) {d : Descriptor}
    (pin : b 12 = d.name) (ok : d.forBook directoryWebChildBook = true) :
    IsOf keccakP12Perm p.note t.value ∧
    let c := claimAt mem
    c.identity = identity ∧ c.salt = salt ∧
      c.AskedIn H Q keccakP12Perm t p ∧
      commitD50 H c.toprf = b 2 ∧ commitD50 H c.home = b 3 ∧
      (Collision d mem (mem 5#64).1 ∨ Accepted d directoryWebChildBook config Dg.zero
        (chain H [commitD50 H c.name, commitD50 H (hashRegister keccakP12Perm c.home c.toprf
          c.name 3#64 c.owner c.record c.blob c.lease ((Stage.approved p).leaf H t)), identity])) := by
  obtain ⟨_, amount, ⟨pol, q⟩, authEq, authAsk, queries, ans⟩ := r.shows
  have pair := block_inj nb q asked (pol.symm.trans meant)
  obtain ⟨e, top, dir, web, _⟩ := opening
  have da := (List.cons.inj (chain_eq nb authAsk.top top (authEq.symm.trans e))).1
  have dirs := chain_eq nb authAsk.directory dir da
  simp only [Authority.directoryBlocks, List.cons.injEq, and_true] at dirs
  have pins := chain_eq nb authAsk.web web dirs.2.2.2.2.2
  simp only [Authority.webBlocks, List.cons.injEq, and_true] at pins
  rw [pins.2.2.2.2.2, pin] at ans
  refine ⟨amount, pair.1, pair.2, queries, dirs.1, dirs.2.1, ?_⟩
  rw [← pair.1]
  exact accepted approve_is_machine (ans.on_machine real) ok

/-- Given the matching web execution, the challenge checked for the approval
is exactly the registration with the approved leaf as its fee nullifier. -/
theorem Run.approval_opening {C : SRec → Prop} {mem : Heap} {pre config : Dg} {ret : Word}
    {a : Account} {place : Place} {t : Terms} {p : Payee} {auth root : Dg} {held : Word}
    (r : Run H Q keccakP12Perm C mem .approve pre config ret a place (.approve t p) auth root held)
    (nb : ¬ Book.Broken H Q) {b : Nat → Dg} (opening : WebOpening H Q auth b)
    {sp : SpongeRel} (hs : IsComp H Q sp) (hp : Book.IsPerm keccakP12Perm sp)
    {wm : Heap} {wr : SRec} (run : BookSem directoryWebChildBook wm sp wr)
    (entry : wr.region = 0#64) (success : wr.status = 0#64)
    (cfg : dgAt wr.carry 4 = config)
    (out : recAt wm (wm wr.ret).1 = (claimAt mem).fact H keccakP12Perm t p) :
    let c := claimAt mem
    ∃ v, WebEntryFacts sp H Q wm (dgAt wr.carry 0) (dgAt wr.carry 4) wr.ret v ∧
      v.blk 4 = b 12 ∧ v.nameKey = c.name ∧ v.stmt = c.statement H keccakP12Perm t p ∧
      v.ident = c.identity ∧ c.identity = webIdentity (toU8 (originAt wm v)) (toU8 (handleAt wm v)) ∧
      c.name = webNameKey (toU8 (originAt wm v)) (toU8 (handleAt wm v)) v.tag ∧
      ofU8 (arrBytes wm (v.x 81) 66) = challengeRaw (c.statement H keccakP12Perm t p) ∧
      ProfileResponse sp wm v (pinnedPolicy (b 7) (b 8) (b 9) (b 10) (b 11)) := by
  let c := claimAt mem
  obtain ⟨_, _, _, _, _, queries, _⟩ := r.shows
  obtain ⟨ep, gp, st, terms, asked⟩ := r.terms
  obtain ⟨eq, top, dir, pol, _⟩ := opening
  rw [eq] at terms asked
  exact (directoryWebChild_profile hs hp wm wr run entry success (b 7) (b 8) (b 9)
    (b 10) (b 11) (b 12) (b 2) (b 3) (b 4) (b 5) (b 6) (b 1) ep gp st
    (cfg.trans terms) pol dir top asked c.name (c.statement H keccakP12Perm t p) c.identity
    queries.name queries.statement queries.chain out).resolve_left nb

/-- Read the approval's original authority in the directory trailer layout. -/
def approvalPolicy (H : Comp) (mem : Heap) : Nat → Dg
  | 1 => (authorityAt mem).credentials
  | 2 => commitD50 H (claimAt mem).toprf
  | 3 => commitD50 H (claimAt mem).home
  | 4 => (authorityAt mem).treasury
  | 5 => (authorityAt mem).lease
  | 6 => (authorityAt mem).roster
  | i => DirectoryFrame.headerBlock mem 0#64 (41 + i)

/-- The permutation in the registration and in the note is the one from
the checked 25-word calls. -/
theorem permutation_of_rows {dom : UInt8} {sp : SpongeRel}
    (real : ∀ io, sp io → realSponge 12 dom io) :
    Book.IsPerm keccakP12Perm sp := by
  intro a b ha hb row
  have e := Book.isPerm_real 12 dom a b ha hb (real _ row)
  have lanes : (fun j => if j < 25 then a.getD j 0#64 else 0#64) = fun j => a.getD j 0#64 := by
    funext j
    split
    · rfl
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show a.length ≤ j by omega)]
  unfold Book.keccakPerm at e
  rw [lanes] at e
  have same : keccakPRounds 12 12 = Dsig.Compiler.SlabKeccak.keccakP12 := by
    unfold keccakPRounds Dsig.Compiler.SlabKeccak.keccakP12 Dsig.Compiler.SlabKeccak.keccakRounds
    rfl
  rw [same] at e
  exact e

/-- The run establishes the actual note value, authority and web call. The
directory's extra nonzero-pin condition is explicit. A matching child must
quote the claim found at this approval's address, including its approved leaf. -/
theorem approval_run {dom : UInt8} {sp : SpongeRel}
    (real : ∀ io, sp io → realSponge 12 dom io) {mem : Heap} {r : SRec}
    (run : BookSem (book .approve) mem sp r)
    (entry : r.region = 9#64) (success : r.status = 0#64) :
    let H := DirectoryFrame.rowComp dom
    let Q := DirectoryFrame.rowQueries sp
    let t := termsAt mem
    let p := payeeAt mem
    let auth := DirectoryFrame.headerBlock mem 0#64 3
    p.note = noteAt keccakP12Perm mem ∧
      IsOf keccakP12Perm p.note t.value ∧
      DirectoryFrame.Answers (BookSem (book .approve) mem sp) mem (mem 5#64).1
        (authorityAt mem).web (dgAt r.carry 4) Dg.zero ((claimAt mem).fact H keccakP12Perm t p) ∧
      (∃ root held, Run H Q keccakP12Perm (BookSem (book .approve) mem sp)
        mem .approve (dgAt r.carry 0) (dgAt r.carry 4) r.ret
          (accountAt mem (dgAt r.carry 4)) (placeAt mem) (.approve t p) auth root held) ∧
      ((authorityAt mem).web ≠ Dg.zero →
      WebOpening H Q auth (approvalPolicy H mem) ∧
      (∀ (d : Descriptor) (identity salt : Dg), ¬ Book.Broken H Q →
        t.policy = H identity salt → Q identity salt →
        (authorityAt mem).web = d.name → d.forBook directoryWebChildBook = true →
        (claimAt mem).identity = identity ∧ (claimAt mem).salt = salt ∧
        (Collision d mem (mem 5#64).1 ∨ Accepted d directoryWebChildBook (dgAt r.carry 4) Dg.zero
          ((claimAt mem).fact H keccakP12Perm t p))) ∧
      ∀ (wm : Heap) (wr : SRec), ¬ Book.Broken H Q →
        BookSem directoryWebChildBook wm sp wr →
        wr.region = 0#64 → wr.status = 0#64 → dgAt wr.carry 4 = dgAt r.carry 4 →
        recAt wm (wm wr.ret).1 = (claimAt mem).fact H keccakP12Perm t p →
        ∃ v, WebEntryFacts sp H Q wm (dgAt wr.carry 0) (dgAt r.carry 4) wr.ret v ∧
          v.blk 4 = (authorityAt mem).web ∧ v.nameKey = (claimAt mem).name ∧
          v.stmt = (claimAt mem).statement H keccakP12Perm t p ∧ v.ident = (claimAt mem).identity ∧
          ProfileResponse sp wm v (pinnedPolicy (approvalPolicy H mem 7)
            (approvalPolicy H mem 8) (approvalPolicy H mem 9) (approvalPolicy H mem 10)
            (approvalPolicy H mem 11))) := by
  let H := DirectoryFrame.rowComp dom
  let Q := DirectoryFrame.rowQueries sp
  have hs := DirectoryFrame.compression_of_rows real
  have hp := permutation_of_rows real
  obtain ⟨note, root, held, h⟩ := book_run hs hp (fun l _ => kperm_len l) .approve mem r run entry success
  let auth := DirectoryFrame.headerBlock mem 0#64 3
  change Run _ _ _ _ _ _ _ _ _ _ _ (.approve (termsAt mem) (payeeAt mem)) auth _ _ at h
  obtain ⟨_, amount, _, eq, q, _, ans⟩ := h.shows
  refine ⟨note, amount, ans, ⟨root, held, h⟩, fun enabled => ?_⟩
  have opn : WebOpening H Q auth (approvalPolicy H mem) :=
    ⟨eq, q.top, q.directory, q.web, enabled⟩
  refine ⟨opn, ?_, ?_⟩
  · intro d identity salt nb meant asked pin valid
    obtain ⟨_, who, secret, _, _, _, proof⟩ := h.web_approval real nb meant asked opn pin valid
    rw [← who] at proof
    exact ⟨who, secret, proof⟩
  · intro wm wr nb child reg ok cfg out
    obtain ⟨v, f, pin, name, stmt, who, _, _, _, signed⟩ :=
      h.approval_opening nb opn hs hp child reg ok cfg out
    rw [cfg] at f
    exact ⟨v, f, pin, name, stmt, who, signed⟩

#assert_std_axioms Run.web_approval Run.approval_opening permutation_of_rows approval_run

end PanZk.Zkvm.SolanaSquared.GiftLeg
