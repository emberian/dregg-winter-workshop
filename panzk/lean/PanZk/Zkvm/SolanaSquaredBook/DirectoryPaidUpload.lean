-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryEditChild.RegistrationUpload
import PanZk.Zkvm.SolanaSquaredBook.DirectoryAnswerPay

/-!
# The native exit for an ordered global registration

Specialize to a fresh upload delivered manifest first, with all its parts
in index order in a single slice. Only the last part carries the lease
deposit. This is one form accepted by Uploads::take. Other orders and
histories are still handled by the runtime parser.

Check the payload opening against the same records that advance the
answer chain. A primary challenge mismatch uses the actual registration
classifier and the original refund address, including for a valid roster.
An absent opening or incomplete comparison is never a refusal.
-/
namespace PanZk.Zkvm.SolanaSquared.Book.DirectoryAnswer

open PanZk.Zkvm.SemBookWP (Heap)
open PanZk.Zkvm.SolanaSquared.DirectoryEditChild
open PanZk.Zkvm.SolanaSquared.DirectoryEditChild.RegistrationUpload
open PanZk.Zkvm.SolanaSquared.DirectoryEditChild.RegistrationInput (Receipts)
open PanZk.Zkvm.ObliviousDirectoryAccount (DirState ForcedRefusalReason classifyRegistrationRefusal
  dirSeqRoom findDirEntry? insertValidatedRegistration)

set_option autoImplicit false

/-- The 42-byte part header leaves 2518 bytes of a 2560-byte payload. -/
def chunks (body : List UInt8) : List (Nat × List UInt8) :=
  (List.range ((body.length + 2517) / 2518)).map fun i =>
    (i, (body.drop (i * 2518)).take 2518)

def manifest (parts : List (Nat × List UInt8)) : List UInt8 :=
  strBytes "DRGNFRM1" ++ parts.flatMap fun p =>
    dgBytes (ts12Perm32 keccakP12Perm 0x1F
      (strBytes "DRGNAME/UPLOAD-PART/v1" ++ leBytesN 2 (w64 p.1) ++ p.2))

def uploadId (m : List UInt8) : Dg :=
  ts12Perm32 keccakP12Perm 0x1F (strBytes "DRGNAME/UPLOAD/v1" ++ m)

def frames (body : List UInt8) : List (List UInt8) :=
  let parts := chunks body
  let m := manifest parts
  let id := uploadId m
  m :: parts.map fun p => strBytes "DRGNFRP1" ++ dgBytes id ++ leBytesN 2 (w64 p.1) ++ p.2

/-- Same rate and padding helper, with Keccak-f's 24 rounds and domain 01
as used by inbox_payload_hash_v3, distinct from the upload's TurboSHAKE. -/
def inboxHash (body : List UInt8) : Dg :=
  ts12Perm32 keccakF24 0x01 (strBytes "SSQPLD01" ++ body)

#guard (chunks (List.replicate 2518 0)).map (fun p => (p.1, p.2.length)) == [(0, 2518)]
#guard (chunks (List.replicate 2519 0)).map (fun p => (p.1, p.2.length)) == [(0, 2518), (1, 1)]

structure Delivery where
  prior : List Record
  last : Record

def Delivery.records (d : Delivery) : List Record := d.prior ++ [d.last]

/-- The external endpoints are from the vault, not the supplied body.
The bounded slice is shorter than the 2,048-entry expiry window. -/
def Delivery.check (d : Delivery) (g : Global) (first : Word) (prev tip : Dg) (price : Word) : Bool :=
  let rs := d.records
  decide (1 ≤ d.prior.length ∧ d.prior.length ≤ 64 ∧ first.toNat + rs.length < 2^64) &&
  (rs.zipIdx.all fun p => decide (p.1.seq.toNat = first.toNat + p.2)) &&
  (rs.all fun r => decide (r.recipient = directoryKey ∧ r.kindDec = 0#64 ∧ r.mint = Dg.zero)) &&
  (d.prior.all fun r => decide (r.amount = 0#64)) &&
  decide (d.last.amount = price ∧ price ≠ 0#64 ∧ price.toNat < 2^62) &&
  (rs.map Record.payload == (frames g.operation).map inboxHash) &&
  decide (linked keccakF24 prev rs = tip)

variable {H : Comp} {Q : Asked} {d : Delivery} {g : Global} {first : Word} {prev tip : Dg}
  {price : Word} {inst : Dg} {top : D50} {mem : Heap} {b : Word}
  {c : Receipts} {seats : Fin 10 → Word}

/-- The independent settlement walk fixes the entire list of directory
records. Consequently it also fixes each supplied frame's payload hash,
the completion deposit and the transaction salt. -/
theorem Delivery.settled (ok : d.check g first prev tip price = true)
    (nb : ¬ Broken H Q) {pre post : Dg} {rs taken done : List Record} {a z : DirectoryView}
    (settle : DirectoryAnswers H Q directoryKey pre post rs)
    (before : WholeAt H Q pre) (after : WholeAt H Q post)
    (start : DirectoryAt H Q directoryKey pre a) (finish : DirectoryAt H Q directoryKey post z)
    (history : Answering H Q directoryKey taken done a.answered)
    (asked : ChainIn H Q a.answered (answersOf d.records))
    (next : z.answered = chainFrom H a.answered (answersOf d.records)) :
    addressed directoryKey rs = d.prior ++ [d.last] ∧
    (addressed directoryKey rs).map Record.payload = (frames g.operation).map inboxHash ∧
    d.last.amount = price ∧ linked keccakF24 prev (addressed directoryKey rs) = tip ∧
    z.answered = chainFrom H a.answered (answersOf (addressed directoryKey rs)) := by
  simp only [Delivery.check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨_, own⟩, _⟩, amount⟩, payloads⟩, link⟩ := ok
  have trace := settle.extend nb before after start finish history
    (fun r hr => (own r hr).1) asked next
  have eq := answered_is_ordered nb trace
  rw [addressed_append, ← answered_is_ordered nb history] at eq
  have same : addressed directoryKey rs = d.records := (List.append_cancel_left eq).symm
  rw [same]
  exact ⟨rfl, payloads, amount.1, link, next⟩

def asKey (k : D50) : BitVec 400 :=
  k.g.setWidth 16 ++ k.f ++ k.e ++ k.d ++ k.c ++ k.b ++ k.a

def asPin (p : Dg) : BitVec 256 := p.d ++ p.c ++ p.b ++ p.a

/-- The branch reached after the asset, price, term and sequence checks
in Answer::decoded. These conditions do not assert signature validity. -/
def eligible (s : DirState) (g : Global) (top : D50) (lease : LeaseCfgVal) (nextSlot : Word) : Bool :=
  decide (s.toprfKeyCommit = asKey top ∧ g.seq = 1#64 ∧
    nextSlot.toNat ≤ g.slot.toNat ∧ g.slot.toNat ≤ nextSlot.toNat + 2^32 ∧
    0 < lease.maxTerm.toNat ∧ g.expiry.toNat ≤ s.currentSlot.toNat + lease.maxTerm.toNat) &&
  dirSeqRoom (asKey g.key) s.entries

/-- The branch reached after the native amount, placement, term and
sequence checks. A missing comparison, invalid seat witness or another
case is outside the successful-registration theorem below. -/
def classify (s : DirState) (lease : LeaseCfgVal) (g : Global) (inst : Dg) (mem : Heap)
    (b : Word) (validSeats : Bool) : Option ForcedRefusalReason :=
  classifyRegistrationRefusal lease.graceSlots.toNat s (matchesToken g mem b && validSeats)
    (asKey g.key) .globalHandle g.expiry.toNat (asPin (g.fee inst))

/-- Only construct a successor for a fresh authorized registration. -/
def insert (s : DirState) (inst : Dg) (g : Global) : DirState :=
  insertValidatedRegistration s (asKey g.key) .globalHandle (asPin g.owner) (asPin g.ct)
    (asPin g.blob) g.expiry.toNat (asPin (g.fee inst))

/-- A checked native transaction uses the entire ordered record list as
the suffix of its salt. The step's actual exit cannot differ from it. -/
theorem Delivery.exit {to prior : Dg} {xs : List Crossing}
    (ok : d.check g first prev tip price = true)
    (nb : ¬ Broken H Q) (ordinary : to ≠ settlerKey)
    (observed : Pays H Q (tx H (chainFrom H prior (answersOf d.records)) to d.last.amount)
      (nativeExits to d.last.amount))
    (paid : Pays H Q (tx H (chainFrom H prior (answersOf d.records)) to d.last.amount) xs) :
    d.records.map Record.payload = (frames g.operation).map inboxHash ∧
    xs.map exitLeaf = [⟨Dg.zero, price, 0#64, to, Dg.zero⟩] := by
  simp only [Delivery.check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨_, amount, nz, _⟩, payloads⟩, _⟩ := ok
  refine ⟨payloads, ?_⟩
  rw [names_one nb paid observed, amount]
  have vb : (kValue &&& 0xff#64 == kToken) = false := by decide
  have call : kValue ≠ kCall := by decide
  simp [nativeExits, nz, exitLeaf, Crossing.token, vb, call, ordinary]

/-- A primary mismatch rules out the edit authorization for every roster.
The normal classifier refuses the certificate regardless of the seats.
Only the address in the completing deposit gets the refund. -/
theorem Delivery.refund (lease : LeaseCfgVal) (s : DirState) (nextSlot : Word)
    (ok : d.check g first prev tip lease.leasePrice = true)
    (ready : eligible s g top lease nextSlot = true)
    (checked : RegistrationUpload.Checked g inst top mem b c seats)
    (bad : matchesToken g mem b = false)
    (nb : ¬ Broken H Q) (prior : Dg) (ordinary : d.last.refund ≠ settlerKey)
    (observed : Pays H Q (tx H (chainFrom H prior (answersOf d.records)) d.last.refund d.last.amount)
      (nativeExits d.last.refund d.last.amount))
    {xs : List Crossing}
    (paid : Pays H Q (tx H (chainFrom H prior (answersOf d.records)) d.last.refund d.last.amount) xs) :
    s.toprfKeyCommit = asKey top ∧ g.Owned inst ∧
    (∀ roster, ¬ g.Authorized inst top mem b roster) ∧
    (∀ seatsOk, classify s lease g inst mem b seatsOk = some .invalidZeroRevealProof) ∧
    d.records.map Record.payload = (frames g.operation).map inboxHash ∧
    xs.map exitLeaf = [⟨Dg.zero, lease.leasePrice, 0#64, d.last.refund, Dg.zero⟩] := by
  simp only [eligible, Bool.and_eq_true, decide_eq_true_eq] at ready
  refine ⟨ready.1.1, checked.owned, ?_, ?_, Delivery.exit ok nb ordinary observed paid⟩
  · intro roster auth
    have hit := (checked.comparison.mp auth).1
    rw [bad] at hit
    contradiction
  · intro seatsOk
    simp [classify, bad, classifyRegistrationRefusal]

/-- Check all the registration conditions before taking the successful
branch. In particular a valid signature on a duplicate or expired name
does not establish a sale. -/
def sale (lease : LeaseCfgVal) (roster : ReceiptRosterVal) (s : DirState) (nextSlot : Word)
    (g : Global) (inst : Dg) (top : D50) (mem : Heap) (b : Word) (c : Receipts)
    (seats : Fin 10 → Word) : Bool :=
  eligible s g top lease nextSlot &&
    (findDirEntry? (asKey g.key) s.entries).isNone &&
    matchesToken g mem b &&
    c.verify keccakP12Perm mem roster top g.key (PanZk.Zkvm.MlDsaBook.arrBytes mem b 1312) seats &&
    (classify s lease g inst mem b true).isNone

theorem Delivery.register (lease : LeaseCfgVal) (roster : ReceiptRosterVal) (s : DirState) (nextSlot : Word)
    (ok : d.check g first prev tip lease.leasePrice = true)
    (checked : RegistrationUpload.Checked g inst top mem b c seats)
    (sold : sale lease roster s nextSlot g inst top mem b c seats = true)
    (nb : ¬ Broken H Q) (prior : Dg) (ordinary : lease.treasury ≠ settlerKey)
    (observed : Pays H Q (tx H (chainFrom H prior (answersOf d.records)) lease.treasury d.last.amount)
      (nativeExits lease.treasury d.last.amount))
    {xs : List Crossing}
    (paid : Pays H Q (tx H (chainFrom H prior (answersOf d.records)) lease.treasury d.last.amount) xs) :
    s.toprfKeyCommit = asKey top ∧ g.Owned inst ∧ g.Authorized inst top mem b roster ∧
    classify s lease g inst mem b true = none ∧
    (insert s inst g).entries =
      ⟨asKey g.key, .globalHandle, g.seq.toNat, asPin g.owner, asPin g.ct, asPin g.blob, g.expiry.toNat⟩ ::
        s.entries ∧
    d.records.map Record.payload = (frames g.operation).map inboxHash ∧
    xs.map exitLeaf = [⟨Dg.zero, lease.leasePrice, 0#64, lease.treasury, Dg.zero⟩] := by
  simp only [sale, Bool.and_eq_true, Option.isNone_iff_eq_none] at sold
  obtain ⟨⟨⟨⟨ready, fresh⟩, hit⟩, receipts⟩, result⟩ := sold
  simp only [eligible, Bool.and_eq_true, decide_eq_true_eq] at ready
  obtain ⟨owned, auth⟩ := checked.authorize receipts hit
  refine ⟨ready.1.1, owned, auth, result, ?_, Delivery.exit ok nb ordinary observed paid⟩
  simp only [insert, insertValidatedRegistration, fresh, ready.1.2.1]
  rfl

/-- The reader's complete refusal check. Use the computed hashes of the
manifest and parts in the vault order and the post-state answer chain as
the transaction salt. The comparison must have run on the actual token.
The observed payment is the one checked by the native receiver. -/
theorem Delivery.settled_refund (lease : LeaseCfgVal) (s : DirState) (nextSlot : Word)
    (ok : d.check g first prev tip lease.leasePrice = true)
    (ready : eligible s g top lease nextSlot = true)
    (opened : inspect g inst top mem b c seats = true)
    {roots ret : Word}
    (ran : PanZk.Zkvm.MlDsa44Book.sig44Result false mem b roots [2#64] ret)
    (table : PanZk.Zkvm.MlDsaBook.RootsOk mem roots)
    (bad : matchesToken g mem b = false)
    (nb : ¬ Broken H Q) {pre post : Dg} {rs taken done : List Record} {a z : DirectoryView}
    (settle : DirectoryAnswers H Q directoryKey pre post rs)
    (before : WholeAt H Q pre) (after : WholeAt H Q post)
    (start : DirectoryAt H Q directoryKey pre a) (finish : DirectoryAt H Q directoryKey post z)
    (history : Answering H Q directoryKey taken done a.answered)
    (asked : ChainIn H Q a.answered (answersOf d.records))
    (next : z.answered = chainFrom H a.answered (answersOf d.records))
    (ordinary : d.last.refund ≠ settlerKey)
    (observed : Pays H Q (tx H z.answered d.last.refund d.last.amount)
      (nativeExits d.last.refund d.last.amount))
    {xs : List Crossing}
    (paid : Pays H Q (tx H z.answered d.last.refund d.last.amount) xs) :
    addressed directoryKey rs = d.prior ++ [d.last] ∧
    (addressed directoryKey rs).map Record.payload = (frames g.operation).map inboxHash ∧
    linked keccakF24 prev (addressed directoryKey rs) = tip ∧
    s.toprfKeyCommit = asKey top ∧ g.Owned inst ∧
    (∀ roster, ¬ g.Authorized inst top mem b roster) ∧
    (∀ seatsOk, classify s lease g inst mem b seatsOk = some .invalidZeroRevealProof) ∧
    xs.map exitLeaf = [⟨Dg.zero, d.last.amount, 0#64, d.last.refund, Dg.zero⟩] := by
  obtain ⟨order, body, priceEq, chainEq, _⟩ :=
    Delivery.settled ok nb settle before after start finish history asked next
  rw [next] at observed paid
  obtain ⟨key, owned, denied, reason, _, refund⟩ :=
    Delivery.refund lease s nextSlot ok ready (checked_of_inspect opened ran table)
      bad nb a.answered ordinary observed paid
  rw [← priceEq] at refund
  exact ⟨order, body, chainEq, key, owned, denied, reason, refund⟩

#assert_std_axioms Delivery.settled Delivery.exit Delivery.refund Delivery.register Delivery.settled_refund
end PanZk.Zkvm.SolanaSquared.Book.DirectoryAnswer
