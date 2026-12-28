-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredGiftDeliveryTrace
import PanZk.Zkvm.SolanaSquaredPool5LegLemmas

/-! A local opening of the remaining v5 Shield claim. Use Pool5's
depth-12 account, a single standard native note and the proof-only
key layout. Both views open the same global nullifier state and optional
pending root. The append and new anchor use the commitment of the
authenticated delivery record. This checker does not settle a claim. -/

namespace PanZk.Zkvm.SolanaSquared.GiftDelivery

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmLinks (Trace)
open PanZk.Zkvm.TransparentMachine (Child)
open Book
open DirectoryFrame (rowComp)
open GiftLeg (placeAt termsAt shieldSalt noteAt)
open Pool5Leg (readD50 d50Limbs hash32FramedSpec frontierSpec frontierPushSpec frontierRootSpec
  viewSpec initialDepth)

set_option autoImplicit false

/-- All five parts of the v5 key. Each circuit field contains a
32-byte digest followed by 18 zero bytes. The same spend digest
occurs in the way out. This is the L1 format of claim_run::shielded. -/
structure NotesKey where
  spend : Dg
  clear : Dg
  pool : D50
  asset : Word
  slack₀ : Word
  slack₁ : Word
  floor : Word
  epoch : Word
  verifier : Dg
  tier : UInt8

def NotesKey.digest (key : NotesKey) (P : Permutation) : Dg :=
  hash32FramedSpec P "solana-squared.vk.shielded/v5"
    [(50, key.spend.words ++ [0, 0, 0]), (50, key.clear.words ++ [0, 0, 0]),
     (50, d50Limbs key.pool),
     (72, [key.asset, key.slack₀, key.slack₁, key.floor, key.epoch, 16, 40, 4096, 300]),
     (65, key.verifier.words ++ key.spend.words ++ [BitVec.ofNat 64 key.tier.toNat])]

/-- The compact frontier buffers start at cells 40 and 166, the
256 old anchors and space for one new anchor at 292. The global
tree and pending fields have one opening for both commitments. -/
def noteView (P : Permutation) (m : Heap) (front next anchors count : Word) : Dg :=
  viewSpec P m (frontierSpec P m front next).2 (m 19).1 (readD50 m 20)
    (m 19).2 anchors count 0 0 (m 25).1 (readD50 m 26)

def beforeNote (P : Permutation) (m : Heap) : Dg :=
  noteView P m 40 (m 18).1 292 (m 18).2

def afterNote (P : Permutation) (m : Heap) : Dg :=
  let n := (m 18).2
  noteView P m 166 ((m 18).1 + 1) (if n = 256 then 294 else 292) (if n = 256 then n else n + 1)

def pushed (P : Permutation) (m : Heap) (cm : Dg) : Word × Array (Array Dg) :=
  frontierPushSpec P (m 18).1 (frontierSpec P m 40 (m 18).1).1 cm

/-- Keep the exponent within the nullifier tree bounds even on
malformed input. No reserve extension or wider notes tree here. -/
def validView (key : NotesKey) (m : Heap) : Bool :=
  decide (key.asset ≠ 0 ∧ 0 < key.floor.toNat ∧ key.floor.toNat < lim ∧ key.pool.g.toNat < 2^16 ∧
    (m 18).1.toNat + 1 < 4^initialDepth ∧ (m 18).2.toNat ≤ 256 ∧
    16 ≤ (m 19).1.toNat ∧ (m 19).1.toNat ≤ 40 ∧
    1 ≤ (m 19).2.toNat ∧ (m 19).2.toNat ≤ 2^(min (m 19).1.toNat 40) ∧
    (readD50 m 20).g.toNat < 2^16 ∧ m 24 = (0, 0) ∧ (m 25).1.toNat ≤ 1 ∧
    (readD50 m 26).g.toNat < 2^16)

def checkAppend (P : Permutation) (key : NotesKey) (m : Heap) (n : Record) (p : Companion) : Bool :=
  validView key m && decide (n.cm ≠ Dg.zero ∧ key.digest P = p.key ∧ beforeNote P m = p.pre ∧
    (pushed P m n.cm).2 = (frontierSpec P m 166 ((m 18).1 + 1)).1 ∧
    frontierRootSpec P ((m 18).1 + 1) (pushed P m n.cm).2 = recAt m (292#64 + ((m 18).2 <<< 1)) ∧
    afterNote P m = p.post)

variable {H : Comp} {Q : Asked} {P : Permutation} {u : Route} {k : Payment}
  {d h c m : Heap} {dr hr cr : SRec} {n : Record} {p : Companion} {sp : SpongeRel} {key : NotesKey}

/-- The actual note in the directory opening is added, with the full
amount, to the frontier of the notes leg. The public claim binds the
raw key and both recomputed views, including the anchor shift. -/
structure Appended (H : Comp) (P : Permutation) (u : Route) (d m : Heap)
    (key : NotesKey) (n : Record) (p : Companion) : Prop where
  valid : validView key m = true
  nonzero : n.cm ≠ Dg.zero
  opening : n.cm = noteAt P d
  salt : (placeAt d).tx = tx H (shieldSalt P n.cm (placeAt d).nonce) u.directory
    (home H u.pin u.directory u.notes) u.notes
  native : 0 < (termsAt d).value.toNat ∧ (termsAt d).value.toNat < lim
  addition : pushed P m (noteAt P d) = ((m 18).1 + 1, (frontierSpec P m 166 ((m 18).1 + 1)).1)
  anchor : frontierRootSpec P ((m 18).1 + 1) (frontierSpec P m 166 ((m 18).1 + 1)).1 =
    recAt m (292#64 + ((m 18).2 <<< 1))
  leg : credit u d p = legOf (placeAt d).tx u.notes (afterNote P m) (termsAt d).value 0 0
    (beforeNote P m) (key.digest P) u.inst p.nonce (placeAt d).slot

theorem Joined.append (j : Joined H Q P u k d h c dr hr cr n p sp)
    (ok : checkAppend P key m n p = true) : Appended H P u d m key n p := by
  simp only [checkAppend, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨valid, nz, digest, pre, grid, root, post⟩ := ok
  obtain ⟨_, _, pay⟩ := j.opened
  refine ⟨valid, nz, j.same.opened, ?_, ⟨j.positive, j.small⟩, ?_, ?_, ?_⟩
  · rw [pay.transaction, j.same.note]
    unfold saltAt homeAt
    rw [j.same.directory, j.same.notes]
  · rw [← j.same.opened]
    exact Prod.ext rfl grid
  · rwa [grid] at root
  · rw [digest, pre, post]; rfl

/-- A single decision includes the verified debit, paired receiver,
both full descriptors and the native append. -/
def checkNote (u : Route) (k : Payment) (d h c : Trace) (a b : Word) (n : Record) (p : Companion)
    (dd hd : List Word) (dc hc : Child) (key : NotesKey) (m : Heap) : Bool :=
  checkPinned u k d h c a b n p dd hd dc hc && checkAppend (keccakPerm 12) key m n p

theorem checkNote_sound {d h c : Trace} {a b : Word} {dd hd : List Word} {dc hc : Child}
    (dt : StateTrace (paymentBook u.pin k) d debitAbi 0)
    (ht : StateTrace helperBook h helperAbi 0)
    (ct : StateTrace Closing.closingBook c closingAbi Closing.entryId)
    (ok : checkNote u k d h c a b n p dd hd dc hc key m = true) :
    Joined (rowComp 0x1f) (asked u d h c p) (keccakPerm 12) u k
      (arena d) (arena h) (arena c) (entry d debitAbi) (entry h helperAbi) (entry c closingAbi)
      n p (rows d h c) ∧ provenAt c a dc ∧ provenAt c b hc ∧
    Appended (rowComp 0x1f) (keccakPerm 12) u (arena d) m key n p := by
  rw [checkNote, Bool.and_eq_true] at ok
  obtain ⟨joined, first, second⟩ := checkPinned_sound dt ht ct ok.1
  exact ⟨joined, first, second, joined.append ok.2⟩

theorem reject_other_frontier
    (wrong : (pushed P m n.cm).2 ≠ (frontierSpec P m 166 ((m 18).1 + 1)).1) :
    checkAppend P key m n p ≠ true := by
  intro ok
  simp only [checkAppend, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact wrong ok.2.2.2.2.1

#assert_std_axioms Joined.append checkNote_sound reject_other_frontier

end PanZk.Zkvm.SolanaSquared.GiftDelivery
