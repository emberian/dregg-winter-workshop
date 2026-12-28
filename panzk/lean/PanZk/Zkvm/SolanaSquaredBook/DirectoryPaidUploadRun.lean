-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.DirectoryPaidUpload
import PanZk.Zkvm.SolanaSquaredBook.SettleV3AnswerRun

/-!
# A checked name refund at the evaluated answer walk

Read the record tape and both directory endpoints from the actual batch
or span fragment. The token check has its own memory. This does not assume
that the settlement book ran the signature verifier.
-/
namespace PanZk.Zkvm.SolanaSquared.Book.DirectoryAnswer

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemVmState PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.DirectoryEditChild
open PanZk.Zkvm.SolanaSquared.DirectoryEditChild.RegistrationUpload
open PanZk.Zkvm.SolanaSquared.DirectoryEditChild.RegistrationInput (Receipts)
open PanZk.Zkvm.ObliviousDirectoryAccount (DirState)

set_option autoImplicit false

/-- The active answer walk supplies the ordered settlement and both
authenticated account openings. The native receiver's checked payment
uses the answer root actually read from the second account. -/
theorem Delivery.refund_after_eval {H : Comp} {Q : Asked} {sponge : SpongeRel}
    {mem sigMem : Heap} {gate : W .mask} {es : ESt} {n : Nat}
    {names nrec rtape zero acts : W .u64} {pre post : DW}
    (entry : AnswerEntry) (hs : IsComp H Q sponge) (hp : IsPerm keccakP12Perm sponge)
    (len : es.vals.length = n) (hg : gate.id < n) (on_ : (es.v gate.id).getLsbD 0 = true)
    (h0 : es.v zero.id = 0#64) (hw : names.id < n ∧ nrec.id < n ∧ rtape.id < n ∧ zero.id < n)
    (hd : pre.Lt n ∧ post.Lt n) (ha : acts.id < n)
    (nb : ¬ Broken H Q) (before : WholeAt H Q (pre.v es.v)) (after : WholeAt H Q (post.v es.v))
    {d : Delivery} {g : Global} {inst prev tip : Dg} {top : D50} {first b roots ret : Word}
    {c : Receipts} {seats : Fin 10 → Word} {taken done : List Record} {xs : List Crossing}
    (lease : LeaseCfgVal) (s : DirState) (nextSlot : Word)
    (ok : d.check g first prev tip lease.leasePrice = true)
    (ready : eligible s g top lease nextSlot = true)
    (opened : inspect g inst top sigMem b c seats = true)
    (ran : PanZk.Zkvm.MlDsa44Book.sig44Result false sigMem b roots [2#64] ret)
    (table : PanZk.Zkvm.MlDsaBook.RootsOk sigMem roots)
    (bad : matchesToken g sigMem b = false) (ordinary : d.last.refund ≠ settlerKey) :
    let r := runSem (entry.count names nrec rtape zero pre post acts) gate n
    let out := evalSOps r.2.2 es
    out.status = 0#64 → (∀ qr ∈ out.log, EnvLogOk mem sponge (BookSem entry.book mem sponge) qr) →
    let rs := recordsAt mem (es.v nrec.id).toNat (es.v rtape.id)
    let ptrs := mem (es.v names.id + entry.cell)
    let a := directoryViewAt mem ptrs.1
    let z := directoryViewAt mem ptrs.2
    Answering H Q directoryKey taken done a.answered →
    ChainIn H Q a.answered (answersOf d.records) →
    z.answered = chainFrom H a.answered (answersOf d.records) →
    let digest := tx H z.answered d.last.refund d.last.amount
    Pays H Q digest (nativeExits d.last.refund d.last.amount) → Pays H Q digest xs →
    addressed directoryKey rs = d.prior ++ [d.last] ∧
    (addressed directoryKey rs).map Record.payload = (frames g.operation).map inboxHash ∧
    linked keccakF24 prev (addressed directoryKey rs) = tip ∧
    s.toprfKeyCommit = asKey top ∧ g.Owned inst ∧
    (∀ roster, ¬ g.Authorized inst top sigMem b roster) ∧
    (∀ seatsOk, classify s lease g inst sigMem b seatsOk = some .invalidZeroRevealProof) ∧
    xs.map exitLeaf = [⟨Dg.zero, d.last.amount, 0#64, d.last.refund, Dg.zero⟩] := by
  intro r out good log rs ptrs a z history asked next digest observed paid
  have walk := entry.after_eval hs hp (mlDsaIsPerm_of_bookIsPerm hp) len hg on_ h0 hw hd ha good log
  exact Delivery.settled_refund lease s nextSlot ok ready opened ran table bad nb
    walk.2.1 before after walk.2.2.1 walk.2.2.2.1 history asked next ordinary observed paid

#assert_std_axioms Delivery.refund_after_eval
end PanZk.Zkvm.SolanaSquared.Book.DirectoryAnswer
