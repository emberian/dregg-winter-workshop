-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquaredSbpfGeneralOrdered
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputFold

/-! # Ordered evidence on the account sequence of the outer book

Only non-program rows give writes. Both sides are read at the same transaction
index. The digest premise is the binding of each framed byte string to its
emitted data hash. SPL asset and amount come from the checked holding.
-/

namespace SolanaLift.SolanaSquared.SbpfGeneral

open Svm PanZk.Zkvm PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SolanaSquared.Book (Comp Asked IsComp Word Dg wide mintOf EvItem stOf feeW)
open PanZk.Zkvm.SolanaSquared.SbpfEvidence
open SolanaLift.SolanaSquared.SbpfEvidence (dgOfPubkey)

set_option autoImplicit false

/-- Layout obligations for one column. The amount words are indexed as
in amountWords, whose indices 6 and 7 refer to data words 13 and 14. -/
structure Column (H : Comp) (key : Dg) (mark : Option Word) (a : Account)
    (ours : Bool) (len balance : Word) (digest : Dg) (w : Nat → Word) : Prop where
  lamports : a.lamports = balance.toNat
  size : a.data.size = len.toNat
  hash : (readingOf H key mark).digest a = wide digest
  tagged : (mark.isNone && decide (dgOfPubkey a.owner = tokenIdSpec)) = ours
  live : ours = true → tokenLive a = holdingToken true len w
  asset : holdingToken ours len w = true → headDgOf (dataWords a) = ⟨w 0,w 1,w 2,w 3⟩
  supply : holdingMint ours len = true → mintSupply a = ((w 4 >>> 32) ^^^ (w 5 <<< 32)).toNat
  amount : holdingToken ours len w = true → (PartialConservation.tokenBalance a).toNat = (w 8).toNat

variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel}
  {Program Curve : RegionPost} {p keyPtr : Word}

theorem Column.account {key : Dg} {mark : Option Word} {a : Account} {ours : Bool}
    {len balance : Word} {digest : Dg} {w : Nat → Word} {h : Holding}
    (b : Column H key mark a ours len balance digest w) (ok : HoldingOk H Q key ours len w h) :
    (readingOf H key mark).account a = h.account balance digest := by
  have m : (readingOf H key mark).mint a =
      if h.mint then some (mintOf H key).a else none := by
    have eq : (a.data.size == 82) = decide (len = 82#64) := by
      rw [b.size]
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, decide_eq_true_eq]
      exact ⟨fun eq => BitVec.eq_of_toNat_eq eq, fun eq => by rw [eq]; rfl⟩
    simp only [readingOf, b.tagged, eq, ok.mint, holdingMint, Bool.and_comm]
  have tok : (readingOf H key mark).asset a =
      if h.token then some (mintOf H (headDgOf (dataWords a))).a else none := by
    simp only [readingOf, b.tagged, ok.token]
    cases ho : ours
    · simp [holdingToken, holdingAccount]
    · simp [b.live ho]
  unfold Reading.account Holding.account
  rw [m, tok, b.hash, b.lamports]
  cases hm : h.mint
  · cases ht : h.token
    · rfl
    · have yes := ok.token.symm.trans ht
      simp only [b.asset yes, b.amount yes, ok.asset, ok.amount, holdingKey, holdingAmount,
        hm, ht, Bool.true_or, maskOf_true, BitVec.and_allOnes, Bool.false_eq_true, ↓reduceIte] <;> rfl
  · have yes := ok.mint.symm.trans hm
    simp only [b.supply yes, ok.asset, ok.amount, holdingKey, holdingAmount, hm, Bool.or_true,
      maskOf_true, BitVec.and_allOnes, ↓reduceIte] <;> rfl

variable {env : ExecEnv} {d : DeployedSparse env} {c : Call} {t₀ t : TxnCtx} {instr : InstrInfo}
  {key : Nat → Dg} {mark : Dg → Option Word} {ws : List Nat}
  (v : ReadsRun d c t₀ t instr key mark ws)

def written (rows : List AccountRow) :=
  (rows.filter fun r => !r.view.program).map (·.view.i.toNat)

structure ReadsRun.Columns (H : Comp) (mem : Heap) (r : AccountRow) : Prop where
  address : key r.view.i.toNat = r.view.key
  crossing : mark r.view.key = (if r.view.came then some r.view.mark else none)
  before : Column H r.view.key (mark r.view.key) (acct t₀ r.view.i.toNat)
    r.view.ours r.view.len r.view.before r.images.digest
    (fun j => ((amountWords mem r.view.cells r.view.ours).getD j (0#64,0#64)).1)
  after : Column H r.view.key (mark r.view.key)
    (ledgerAfter (acct t r.view.i.toNat) (acct v.walk.result r.view.i.toNat))
    r.view.ours' r.view.len' r.view.lam' r.images.digest'
    (fun j => ((amountWords mem r.view.cells r.view.ours).getD j (0#64,0#64)).2)

private theorem enumerate (rows : List AccountRow) (f : Nat → EvItem)
    (read : ∀ r ∈ rows, r.view.program = false → r.item = f r.view.i.toNat) :
    rows.flatMap AccountRow.items = (written rows).map f := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    have tail := ih (fun x hx => read x (List.mem_cons_of_mem _ hx))
    unfold written at tail ⊢
    cases prog : r.view.program
    · simp [AccountRow.items, prog, read r (by simp) prog, tail]
    · simp [AccountRow.items, prog, tail]

theorem ReadsRun.row_items {rows : List AccountRow}
    (seq : AccountSequence H Q mem Program Curve p keyPtr rows)
    (keys : ws = written rows)
    (cols : ∀ r ∈ rows, r.view.program = false → v.Columns H mem r) :
    rows.flatMap AccountRow.items = v.items H := by
  unfold items
  conv => rhs; arg 2; rw [keys]
  apply enumerate
  intro r hr prog
  obtain ⟨_, _, _, _, _, data, _⟩ := seq.valid r hr
  have b := cols r hr prog
  dsimp only [AccountRow.item, AccountRow.before, AccountRow.after]
  rw [b.address, b.before.account data.amounts, b.after.account data.amounts']

theorem ReadsRun.acceptsRows {P : Type} {rows : List AccountRow}
    (seq : AccountSequence H Q mem Program Curve p keyPtr rows)
    (keys : ws = written rows)
    (cols : ∀ r ∈ rows, r.view.program = false → v.Columns H mem r)
    (r : Receipt H mem sponge c) (hs : IsComp H Q sponge) (named : d.Named H r.img)
    (empty : c.tape = []) (tx : Dg) (slot : Word) (reader : Reading)
    (agree : v.Agrees H reader) (be : PanZk.Zkvm.SolanaSquared.Backend P) :
    (∃ proof, (withRuns (compToH H) env reader be).ordered
      (stOf tx slot feeW (.posted :: rows.flatMap AccountRow.items)) proof = true) ∨
      d.NameClash H r.img ∨ d.DeployedClash H r.img := by
  rw [v.row_items seq keys cols]
  apply (v.ordered r hs named empty tx slot reader agree be).imp_left
  rintro ⟨runs, ok⟩
  exact ⟨.inr runs, ok⟩

#assert_std_axioms Column.account ReadsRun.row_items ReadsRun.acceptsRows

end SolanaLift.SolanaSquared.SbpfGeneral
