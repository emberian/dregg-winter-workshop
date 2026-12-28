-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.SettleV3DirectoryAt
import PanZk.Zkvm.ObliviousDirectoryAccount

/-!
# Answering a decoded registration

The input here is the registration and certificate after opening the
upload. This is the functional rule. Linking the bytes of that input to
each inbox payload and implementing the rule by a child are separate
obligations. The caller has no choice of disposition or payout address.
-/
namespace PanZk.Zkvm.SolanaSquared.Book.DirectoryAnswer

open PanZk.Zkvm.ObliviousDirectoryAccount

set_option autoImplicit false

/-- A complete upload, after opening all its parts. -/
structure Request where
  item : ForcedRegItem
  certificate : List UInt8

structure Terms where
  verifier : Verifier
  treasury : Dg
  price : Word

inductive Why where
  | wrongAsset
  | wrongAmount
  | leaseTerm
  | sequenceFull
  | registration (reason : ForcedRefusalReason)
  deriving DecidableEq

def price (t : Terms) (x : Request) : Word :=
  if x.item.mode = .globalHandle then t.price else 0#64

def purchase (x : Request) : DirectoryAction :=
  .register x.item.nameKey x.item.mode x.item.ownerPin x.item.aeadCtDigest x.item.blobDigest
    x.item.leaseExpiry x.item.feeNullifier x.certificate true

/-- The same lease and sequence checks as the account's ordinary Register
action. The price comes from escrow in the record, including zero for a
scoped name. -/
def term (t : Terms) (s : DirState) (x : Request) : Bool :=
  !(x.item.mode == .globalHandle) ||
    (true && decide (0 < t.verifier.maxLeaseTerm ∧
      x.item.leaseExpiry ≤ s.currentSlot.toNat + t.verifier.maxLeaseTerm))

def reason (t : Terms) (s : DirState) (r : Record) (x : Request) : Option Why :=
  if r.mint ≠ Dg.zero then some .wrongAsset
  else if r.amount ≠ price t x then some .wrongAmount
  else if term t s x = false then some .leaseTerm
  else if dirSeqRoom x.item.nameKey s.entries = false then some .sequenceFull
  else (classifyRegistrationRefusal t.verifier.graceSlots s
    (certified t.verifier (x.item.statement s) x.certificate)
    x.item.nameKey x.item.mode x.item.leaseExpiry x.item.feeNullifier).map Why.registration

/-- A nonzero amount has exactly one disposition. A zero fee requires no exit. -/
def payout (r : Record) (to : Dg) : List ExitV3 :=
  if r.amount = 0#64 then [] else
    [⟨r.mint, r.amount, if r.mint = Dg.zero then 0#64 else r.decimals, to, Dg.zero⟩]

structure Result where
  state : DirState
  refusal : Option Why
  exits : List ExitV3
  answered : Dg

def answer (H : Comp) (t : Terms) (s : DirState) (prior : Dg) (r : Record) (x : Request) : Result :=
  let next := chainFrom H prior r.answerBlocks
  match reason t s r x with
  | some why => ⟨s, some why, payout r r.refund, next⟩
  | none => ⟨insertValidatedRegistration s x.item.nameKey x.item.mode x.item.ownerPin
      x.item.aeadCtDigest x.item.blobDigest x.item.leaseExpiry x.item.feeNullifier,
      none, payout r t.treasury, next⟩

variable {H : Comp} {t : Terms} {s : DirState} {prior : Dg} {r : Record} {x : Request}

theorem disposition :
    (answer H t s prior r x).refusal = reason t s r x ∧
    (answer H t s prior r x).answered = chainFrom H prior r.answerBlocks := by
  cases h : reason t s r x <;> simp [answer, h]

/-- No refusal of a funded registration that succeeds on the same account.
This also covers post-grace replacements. -/
theorem registered_iff {next : DirState} :
    (answer H t s prior r x).refusal = none ∧ (answer H t s prior r x).state = next ↔
      r.mint = Dg.zero ∧ r.amount = price t x ∧
      directoryStep t.verifier s (purchase x) = some next := by
  rw [disposition.1]
  by_cases hm : r.mint = Dg.zero
  · by_cases hp : r.amount = price t x
    · have equiv : directoryStep t.verifier s (purchase x) =
          if term t s x && dirSeqRoom x.item.nameKey s.entries then
            match classifyRegistrationRefusal t.verifier.graceSlots s
                (certified t.verifier (x.item.statement s) x.certificate)
                x.item.nameKey x.item.mode x.item.leaseExpiry x.item.feeNullifier with
            | some _ => none
            | none => some (insertValidatedRegistration s x.item.nameKey x.item.mode x.item.ownerPin
                x.item.aeadCtDigest x.item.blobDigest x.item.leaseExpiry x.item.feeNullifier)
          else none := by rfl
      rw [equiv]
      cases ht : term t s x <;> cases hs : dirSeqRoom x.item.nameKey s.entries <;>
        simp [answer, reason, hm, hp, ht, hs]
      cases classifyRegistrationRefusal t.verifier.graceSlots s
        (certified t.verifier (x.item.statement s) x.certificate)
        x.item.nameKey x.item.mode x.item.leaseExpiry x.item.feeNullifier <;> simp
    · simp [reason, hm, hp]
  · simp [reason, hm]

/-- No alternative refusal address, price deduction, or record edit. -/
theorem refused {why : Why} (h : (answer H t s prior r x).refusal = some why) :
    reason t s r x = some why ∧ (answer H t s prior r x).state = s ∧
    (answer H t s prior r x).exits = payout r r.refund := by
  rw [disposition.1] at h
  simp [answer, h]

theorem bad_certificate (h : (answer H t s prior r x).refusal =
    some (.registration .invalidZeroRevealProof)) :
    certified t.verifier (x.item.statement s) x.certificate = false := by
  have e := (refused h).1
  unfold reason at e
  split at e
  · contradiction
  split at e
  · contradiction
  split at e
  · contradiction
  split at e
  · contradiction
  cases hv : certified t.verifier (x.item.statement s) x.certificate
  · rfl
  rw [hv] at e
  unfold classifyRegistrationRefusal at e
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at e
  repeat' first | split at e | cases e

theorem registered (h : (answer H t s prior r x).refusal = none) :
    (answer H t s prior r x).exits = payout r t.treasury ∧
    t.verifier.certifiedKey s.toprfKeyCommit (registrationDigest t.verifier.home (x.item.statement s))
      x.certificate = some (x.item.mode, x.item.nameKey) ∧
    ∃ loc, loc.mode = x.item.mode ∧ t.verifier.deriveKey s.toprfKeyCommit loc = some x.item.nameKey := by
  refine ⟨?_, register_requires_certificate (registered_iff.mp ⟨h, rfl⟩).2.2⟩
  rw [disposition.1] at h
  simp [answer, h]

theorem preserves (inv : DirInv s) : DirInv (answer H t s prior r x).state := by
  cases e : (answer H t s prior r x).refusal with
  | none => exact (directoryStep_preserves_inv inv (registered_iff.mp ⟨e, rfl⟩).2.2).1
  | some why => rw [(refused e).2.1]; exact inv

/-- Compose a single completed answer with the authenticated settlement
walk. Other records may occur anywhere in this batch. -/
theorem one_answer {Q : Asked} (nb : ¬ Broken H Q)
    {dir pre post : Dg} {rs taken done : List Record} {a b : DirectoryView}
    (settle : DirectoryAnswers H Q dir pre post rs)
    (before : WholeAt H Q pre) (after : WholeAt H Q post)
    (start : DirectoryAt H Q dir pre a) (finish : DirectoryAt H Q dir post b)
    (history : Answering H Q dir taken done a.answered)
    (own : r.recipient = dir) (asked : ChainIn H Q a.answered r.answerBlocks)
    (next : b.answered = (answer H t s a.answered r x).answered) :
    addressed dir rs = [r] := by
  rw [disposition.2] at next
  have trace := settle.extend (as := [r]) nb before after start finish history (by simp [own])
    (by simpa [answersOf] using asked) (by simpa [answersOf] using next)
  have eq := answered_is_ordered nb trace
  rw [addressed_append, ← answered_is_ordered nb history] at eq
  exact (List.append_cancel_left eq).symm

#assert_std_axioms disposition registered_iff refused bad_certificate registered preserves one_answer

end PanZk.Zkvm.SolanaSquared.Book.DirectoryAnswer
