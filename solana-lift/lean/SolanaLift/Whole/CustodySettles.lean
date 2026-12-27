-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.VaultReceipt
import PanZk.Zkvm.SolanaSquaredBook.SettleV3Kernel
import PanZk.Zkvm.SolanaSquaredBook.SettleV3Facts

/-!
# A custody vault's settlement is a batch of its ledger

The vault of seven instructions moves its root on a receipt of a last proof. `VaultReceipt` takes that receipt to a run of the custody book, and
`SettleV3Kernel.custody_settles` takes what a run of that book says to actions of the kernel. Here is the one after the other.

* `frameOf stmt`: the 32 public words as the statement that the book is about.
* `Groundless`: the binary proof under this receipt is one its
  verifier accepts, and no run of the book has its statement. That is what the proof system's soundness makes improbable to find; it is said
  here of the one proof that there was, as `Check.Baseless` says it of a batch's.
* `linked_eq`: two lists of as many records with one chain are one list, or two of their links collide (`LinksCollide`, which says which).
* `MultiEvidence.settles_ledger`: a ledger is under the vault's root before the settlement. `own` are the records that the vault's chain is over
  between the entries it had consumed and those it has, and the kernel's queue has them. Then some actions of the kernel take the ledger to one
  under the vault's root after, and pay the exits whose leaves the receipt's tree is of. The records that the run walked are the prover's; that
  they are the vault's is concluded and not supposed. Otherwise, in this very proof: its coins fell in a counted case, its opening failed, it is
  groundless, the ledger's hash is broken, or two links of the inbox's chain collide.
-/

namespace SolanaLift.SolanaSquared.Whole

open Dsig.LastProof.Ext Dsig.Piop
open SolanaLift.Asm SolanaLift.LastProof
open SolanaLift.Vault (Past_)
open SolanaLift.Vault.Clean (Settlement wordsAt v3StateRoot)
open PanZk.Zkvm.SolanaSquared (Action Config L2State applyAll)
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.TransparentRun (Streams)
open Dsig.LastProof (memWord)

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

/-- The eight words that name the custody book in what a binary proof's transcript absorbs: its digest, and its hash's domain and rounds. -/
def custodyBookWords : List (BitVec 64) :=
  ((List.range 6).map fun i => leWord ((custodyBookDigest.drop (8 * i)).take 8)) ++ [0x1f#64, 12#64]

/-- The public words as a settlement's statement (`Settled.words`). -/
def frameOf (stmt : List Nat) : PanZk.Zkvm.SolanaSquared.Book.Settled where
  vault := dgIn stmt 0
  pre := dgIn stmt 4
  post := dgIn stmt 8
  rotation := dgIn stmt 12
  exits := dgIn stmt 16
  count := .ofNat 64 (stmt.getD 20 0)
  total := .ofNat 64 (stmt.getD 21 0)
  committee := dgIn stmt 22
  inbox := dgIn stmt 26
  consumedTo := .ofNat 64 (stmt.getD 30 0)
  ref := .ofNat 64 (stmt.getD 31 0)

/-- The statement's words are the 32, in their order. -/
theorem frameOf_words (stmt : List Nat) : (frameOf stmt).words = (List.range 32).map fun j => BitVec.ofNat 64 (stmt.getD j 0) := rfl

/-! ## One chain, one list of records -/

/-- **Two links collide**: at one place of the two chains, over `rs` from `p` and over `rs'` from `p'`, the chain before or the record differs
and the link is the same. -/
def LinksCollide (F : Permutation) : Dg → List Record → Dg → List Record → Prop
  | p, r :: rs, p', r' :: rs' =>
    (¬ (p = p' ∧ r = r') ∧ kLink F p r = kLink F p' r') ∨ LinksCollide F (kLink F p r) rs (kLink F p' r') rs'
  | _, _, _, _ => False

/-- As many records with the same chain are the same records, or two links collide. -/
theorem linked_eq (F : Permutation) : ∀ (rs rs' : List Record) (p p' : Dg), rs.length = rs'.length → linked F p rs = linked F p' rs' →
    rs = rs' ∨ LinksCollide F p rs p' rs'
  | [], [], _, _, _, _ => .inl rfl
  | [], _ :: _, _, _, h, _ => absurd h (by simp)
  | _ :: _, [], _, _, h, _ => absurd h (by simp)
  | r :: rs, r' :: rs', p, p', h, e => by
    have h' : rs.length = rs'.length := Nat.succ.inj h
    rcases linked_eq F rs rs' (kLink F p r) (kLink F p' r') h' e with rfl | hit
    · by_cases same : p = p' ∧ r = r'
      · exact .inl (by rw [same.2])
      · by_cases link : kLink F p r = kLink F p' r'
        · exact .inr (.inl ⟨same, link⟩)
        · -- The lists after are one and the links before them differ: a later link has them both.
          exact .inr (.inr (collide_after F rs _ _ link e))
    · exact .inr (.inr hit)
where
  /-- One list from two beginnings comes to one chain only through a collision. -/
  collide_after (F : Permutation) : ∀ (rs : List Record) (p p' : Dg), p ≠ p' → linked F p rs = linked F p' rs → LinksCollide F p rs p' rs
    | [], _, _, ne, e => absurd e ne
    | r :: rs, p, p', ne, e => by
      by_cases link : kLink F p r = kLink F p' r
      · exact .inl ⟨fun h => ne h.1, link⟩
      · exact .inr (collide_after F rs _ _ link e)

section
variable {P : Type} {R : Room Ext} {c : Check Ext P} {p : Plan} {I state : Bytes} {base : UInt64}
  {program vault receipt : Dg} {r : Past_} {H : Comp} {Q : Asked} {π : Permutation} {cfg : Config}

/-- **The binary proof in this proof is one that its verifier accepts, and no run of the custody book has its statement.** -/
def Check.Groundless (H : Comp) (Q : Asked) (π : Permutation) (c : Check Ext P) (R : Room Ext) : Prop :=
  PanZk.Zkvm.LastProofSteps.Whole R.progs R.circuit R.hashing c.stmt (R.circuit.streams (memWord c.table)) ∧
    ¬ SettledBy H Q π (dgIn c.stmt 4) (dgIn c.stmt 0) (frameOf c.stmt)

/-- A root of the vault's, as the ledger has it. -/
def rootIs (d : Dg) (l : List UInt64) : Prop := d.words.map UInt64.ofBitVec = l

private theorem dg_words {a b : Dg} (h : a.words.map UInt64.ofBitVec = b.words.map UInt64.ofBitVec) : a = b := by
  cases a; cases b
  simp only [Dg.words, List.map_cons, List.map_nil, List.cons.injEq, and_true, UInt64.ofBitVec.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  rfl

private theorem root_words (stmt : List Nat) (i : Nat) : rootIs (dgIn stmt i) (statementRoot stmt i) := rfl

/-- **A settlement of the vault by a last proof of the custody book is a batch of the kernel**, of the vault's own entries. -/
theorem MultiEvidence.settles_ledger (e : MultiEvidence R c p I state base) (room : CustodyRoom R custodyBookWords)
    (same : ReceiptAt (r.before receipt) state base) (s : Settlement program r vault receipt) (bc : BookCfg H Q cfg)
    {st : L2State} (g : Good st) (w : StateIn H Q st) (ri : RootIn H Q st) (under : rootIs (rootOf H st) (wordsAt (r.before vault) v3StateRoot))
    (own : List Record) (before : Dg) (few : own.length < 2 ^ 64)
    (chained : (frameOf c.stmt).inbox = if own = [] then Dg.zero else linked keccakF24 before own)
    (consumed : (frameOf c.stmt).consumedTo = w64 st.inbox + w64 own.length)
    (queue : ∀ j (hj : j < own.length), cfg.deposits[st.inbox + j]? = some (depositOf H own[j])) :
    c.Unlucky R ∨ e.view.Broke ∨ c.Groundless H Q π R ∨ Broken H Q ∨
      (∃ (prev : Dg) (rs : List Record), LinksCollide keccakF24 prev rs before own) ∨
      ∃ (inst : Dg) (here : Word × Word × Word) (ds es : List Crossing) (acts : List (Action Seal)) (st' : L2State),
        InstOf π (dgIn c.stmt 0) inst here ∧ Taken H (frameOf c.stmt).ref (w64 st.inbox) own ds ∧
        (frameOf c.stmt).exits = exitRoot keccakF24 (dgIn c.stmt 0) (es.map exitLeaf) ∧ (frameOf c.stmt).count = w64 es.length ∧
        (frameOf c.stmt).total.toNat = solTotal (es.map exitLeaf) ∧
        applyAll cfg (closedBackend H Q π inst) st acts = some st' ∧
        rootIs (rootOf H st') (wordsAt (r.after vault) v3StateRoot) ∧ acts.flatMap exitsOf = es.map (fun x => x.pays H) := by
  have words := e.clean_settlement same s
  rcases e.settled_run room same s with run | u | b
  · by_cases ground : SettledBy H Q π (dgIn c.stmt 4) (dgIn c.stmt 0) (frameOf c.stmt)
    · have pre : rootOf H st = dgIn c.stmt 4 := dg_words (under.trans (words.2.2.1.trans (root_words c.stmt 4).symm))
      rcases custody_settles bc ground g w ri pre with nb | ⟨inst, here, rs, ds, es, prev, io, taken, small, inbox, upTo, exits, count, total, _, _, k⟩
      · exact .inr (.inr (.inr (.inl nb)))
      · -- As many records as the vault consumed.
        have len : rs.length = own.length := by
          have h := (BitVec.add_right_inj _).mp (upTo.symm.trans consumed)
          have h := congrArg BitVec.toNat h
          simpa only [w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt few] using h
        have one : rs = own ∨ LinksCollide keccakF24 prev rs before own := by
          by_cases ho : own = []
          · subst ho; exact .inl (List.length_eq_zero_iff.mp len)
          · have hr : rs ≠ [] := fun h => ho (List.length_eq_zero_iff.mp (by rw [← len, h]; rfl))
            rw [ite_eq_right hr] at inbox
            rw [ite_eq_right ho] at chained
            exact linked_eq keccakF24 rs own prev before len (inbox.symm.trans chained)
        rcases one with rfl | hit
        · obtain ⟨acts, st', run, post, paid, _⟩ := k queue
          refine .inr (.inr (.inr (.inr (.inr ⟨inst, here, ds, es, acts, st', io, taken, exits, count, total, run, ?_, paid⟩))))
          rw [post]
          exact (root_words c.stmt 8).trans words.2.2.2.1.symm
        · exact .inr (.inr (.inr (.inr (.inl ⟨prev, rs, hit⟩))))
    · exact .inr (.inr (.inl ⟨run.accepted, ground⟩))
  · exact .inl u
  · exact .inr (.inl b)

end

#assert_std_axioms frameOf_words linked_eq MultiEvidence.settles_ledger

end SolanaLift.SolanaSquared.Whole
