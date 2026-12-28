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

theorem Run.web_approval {dom : UInt8} {mem : Heap} {pre config : Dg} {ret : Word}
    {a : Account} {place : Place} {t : Terms} {p : Payee} {auth root : Dg} {held : Word}
    (r : Run H Q keccakP12Perm (BookSem (book .approve) mem (realSponge 12 dom)) mem
      .approve pre config ret a place (.approve t p) auth root held)
    (nb : ¬ Book.Broken H Q) {identity salt : Dg}
    (meant : t.policy = H identity salt) (asked : Q identity salt)
    {b : Nat → Dg} (opening : WebOpening H Q auth b) {d : Descriptor}
    (pin : b 12 = d.name) (ok : d.forBook directoryWebChildBook = true) :
    IsOf keccakP12Perm p.note t.value ∧
    ∃ (c : Claim) (base : Word), c.identity = identity ∧ c.salt = salt ∧
      c.AskedIn H Q keccakP12Perm t p ∧
      commitD50 H c.toprf = b 2 ∧ commitD50 H c.home = b 3 ∧
      (Collision d mem base ∨ Accepted d directoryWebChildBook config Dg.zero
        (chain H [commitD50 H c.name, commitD50 H (hashRegister keccakP12Perm c.home c.toprf
          c.name 3#64 c.owner c.record c.blob c.lease ((Stage.approved p).leaf H t)), identity])) := by
  obtain ⟨_, amount, c, u, base, ⟨pol, q⟩, authEq, authAsk, queries, ans⟩ := r.shows
  have pair := block_inj nb q asked (pol.symm.trans meant)
  obtain ⟨e, top, dir, web, _⟩ := opening
  have da := (List.cons.inj (chain_eq nb authAsk.top top (authEq.symm.trans e))).1
  have dirs := chain_eq nb authAsk.directory dir da
  simp only [Authority.directoryBlocks, List.cons.injEq, and_true] at dirs
  have pins := chain_eq nb authAsk.web web dirs.2.2.2.2.2
  simp only [Authority.webBlocks, List.cons.injEq, and_true] at pins
  rw [pins.2.2.2.2.2, pin] at ans
  refine ⟨amount, c, base, pair.1, pair.2, queries, dirs.1, dirs.2.1, ?_⟩
  rw [← pair.1]
  exact accepted approve_is_machine ans ok

/-- Given the matching web execution, the challenge checked for the approval
is exactly the registration with the approved leaf as its fee nullifier. -/
theorem Run.approval_opening {C : SRec → Prop} {mem : Heap} {pre config : Dg} {ret : Word}
    {a : Account} {place : Place} {t : Terms} {p : Payee} {auth root : Dg} {held : Word}
    (r : Run H Q keccakP12Perm C mem .approve pre config ret a place (.approve t p) auth root held)
    (nb : ¬ Book.Broken H Q) {b : Nat → Dg} (opening : WebOpening H Q auth b)
    {c : Claim} (queries : c.AskedIn H Q keccakP12Perm t p)
    {sp : SpongeRel} (hs : IsComp H Q sp) (hp : Book.IsPerm keccakP12Perm sp)
    {wm : Heap} {wr : SRec} (run : BookSem directoryWebChildBook wm sp wr)
    (entry : wr.region = 0#64) (success : wr.status = 0#64)
    (cfg : dgAt wr.carry 4 = config)
    (out : recAt wm (wm wr.ret).1 = c.fact H keccakP12Perm t p) :
    ∃ v, WebEntryFacts sp H Q wm (dgAt wr.carry 0) (dgAt wr.carry 4) wr.ret v ∧
      v.blk 4 = b 12 ∧ v.nameKey = c.name ∧ v.stmt = c.statement H keccakP12Perm t p ∧
      v.ident = c.identity ∧ c.identity = webIdentity (toU8 (originAt wm v)) (toU8 (handleAt wm v)) ∧
      c.name = webNameKey (toU8 (originAt wm v)) (toU8 (handleAt wm v)) v.tag ∧
      ofU8 (arrBytes wm (v.x 81) 66) = challengeRaw (c.statement H keccakP12Perm t p) ∧
      ProfileResponse sp wm v (pinnedPolicy (b 7) (b 8) (b 9) (b 10) (b 11)) := by
  obtain ⟨ep, gp, st, terms, asked⟩ := r.terms
  obtain ⟨eq, top, dir, pol, _⟩ := opening
  rw [eq] at terms asked
  exact (directoryWebChild_profile hs hp wm wr run entry success (b 7) (b 8) (b 9)
    (b 10) (b 11) (b 12) (b 2) (b 3) (b 4) (b 5) (b 6) (b 1) ep gp st
    (cfg.trans terms) pol dir top asked c.name (c.statement H keccakP12Perm t p) c.identity
    queries.name queries.statement queries.chain out).resolve_left nb

#assert_std_axioms Run.web_approval Run.approval_opening

end PanZk.Zkvm.SolanaSquared.GiftLeg
