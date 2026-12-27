-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tooth
import SolanaLift.Whole.CleanReceipt

/-!
# Building the premises of receipt accounting

Check reads at the point of use, including in function bodies. A receipt
can be mapped at another address by the vault. Check the full byte range
there. The book statement below uses word 11 for its post-root, independent
of the clean decider's word 8.
-/

namespace SolanaLift.SolanaSquared.Whole
open Dsig.LastProof.Ext Dsig.Piop
open SolanaLift.Asm SolanaLift.LastProof
open SolanaLift.Vault (Acc aData)
open PanZk.Zkvm.SolanaSquared (Backend Config Deposit native)
open PanZk.Zkvm.SolanaSquared.Book (Comp Asked Dg Discharge NextDeposits chain
  ChainIn inBlocks outBlocks Vault amt Crossing EntryIs wide carried kValue kCall kAccount)

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

/-- Each separately generated function runs its body with the primitive
interpreter, exactly one level deep. A nested part fails that interpreter. -/
def primitiveSteps (steps : List Step) : List Step :=
  steps.flatMap fun st => match st with
    | .part _ body => body
    | _ => [st]

noncomputable def afterSteps (E : Env) (I : Bytes) (σ : VSt) (xs : List Step) : VSt :=
  xs.foldl (fun s op => Step.val1 E I op s) σ

private theorem primitive_run (E : Env) (I : Bytes) (σ : VSt) (xs : List Step) :
    runV E I xs σ = afterSteps E I σ (primitiveSteps xs) := by
  induction xs generalizing σ with
  | nil => rfl
  | cons st tail ih =>
    change runV E I tail (Step.val E I st σ) = _
    rw [ih]
    unfold afterSteps primitiveSteps
    rw [List.flatMap_cons, List.foldl_append]
    cases st <;> rfl

private theorem primitive_ok (E : Env) (I : Bytes) (σ : VSt) (xs : List Step) (initial : σ.ok)
    (each : ∀ before st rest, xs = before ++ st :: rest →
      (Step.val1 E I st { afterSteps E I σ before with ok := True }).ok) :
    (afterSteps E I σ xs).ok := by
  induction xs generalizing σ with
  | nil => exact initial
  | cons st rest ih =>
    have one := each [] st rest rfl
    have reset : { afterSteps E I σ [] with ok := True } = σ := by
      change { σ with ok := True } = σ
      rw [← propext (iff_true_intro initial)]
    rw [reset] at one
    refine ih (Step.val1 E I st σ) one ?_
    intro before next suffix split
    exact each (st :: before) next suffix (by rw [split]; rfl)

attribute [local irreducible] mainSteps runV

/-- The local check resets the accumulated flag and tests just this
opcode's operands, layout and bounds at its actual incoming state. -/
theorem KnownInputs.of_instructions {p : Plan} {cap : ByteArray} {I : Bytes}
    (each : ∀ before st rest, primitiveSteps (mainSteps p cap false) = before ++ st :: rest →
      (Step.val1 (envOf p cap false) I st
        { afterSteps (envOf p cap false) I (initV I) before with ok := True }).ok) :
    KnownInputs p cap I := by
  rintro _ rfl
  rw [primitive_run]
  exact primitive_ok (envOf p cap false) I (initV I) _ True.intro each

/-- Losing the source of a copy anywhere in the flattened code prevents
definedness of the entire run. -/
#tooth missing_copy_source : ∀ {p : Plan} {cap : ByteArray} {I : Bytes}
    {before rest : List Step} {d src : Nat},
    primitiveSteps (mainSteps p cap false) = before ++ .copy d src :: rest →
    ¬ (afterSteps (envOf p cap false) I (initV I) before).has src →
    ¬ KnownInputs p cap I := by
  intro p cap I before rest d src split missing known
  have all := known (runV (envOf p cap false) I (mainSteps p cap false) (initV I)) rfl
  rw [primitive_run, split, afterSteps, List.foldl_append, List.foldl_cons] at all
  have ok := foldl1_ok (envOf p cap false) I rest _ all
  exact missing ok.2.2.1

section
variable {P : Type} {R : Room Ext} {c : Check Ext P} {p : Plan} {I state : Bytes} {base : UInt64}

/-- A phase-by-phase check uses the actual transcript prefix and message
at every draw, where the trees have no collision. The statement, successful
status and accepted table belong to the same evidence. Without the two checks
`MultiEvidence.result` has the opening's failure as its other outcome. -/
theorem MultiEvidence.receipted (e : MultiEvidence R c p I state base)
    (noCollision : ¬ e.view.collision)
    (clear :
      let tr := OracleView.transcript p (circuitName p (Cap.capBytes p R.circuit R.hashing)) I e.view.words
      ∀ i, ∀ h : i < tr.length, e.view.bad noCollision i (tr.take i) (tr[i]'h).1 (tr[i]'h).2 = false) :
    MultiReceipt R c ∧ c.Taken R ∧ get64 state base = 2 ∧
      c.stmt = (stmtOf I).take 32 := by
  have good : ¬ e.view.Broke := by
    rintro (collided | ⟨_, i, hi, bad⟩)
    · exact noCollision collided
    · exact Bool.false_ne_true ((clear i hi).symm.trans bad)
  exact ⟨⟨p, I, state, base, ⟨e⟩⟩, e.result.resolve_right good,
    e.receipt.checked.1, e.statement.trans (congrArg (List.take 32) e.receipt.statement)⟩

/-- Read the digest from four consecutive little-endian receipt words. -/
def receiptDigest (state : Bytes) (base : UInt64) (i : Nat) : Dg :=
  let word := fun j => BitVec.ofNat 64 (get64 state (base + adr (saidAt + 8*j))).toNat
  ⟨word i, word (i+1), word (i+2), word (i+3)⟩

theorem MultiExecution.digest (e : MultiExecution R c p I state base) {i : Nat} (fit : i + 4 ≤ 32) :
    dgIn c.stmt i = receiptDigest state base i := by
  have word (j : Nat) (hj : j < 32) : c.stmt.getD j 0 = (get64 state (base + adr (saidAt + 8*j))).toNat := by
    have small : j < statementWords := by unfold statementWords; omega
    rw [e.statement, List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hj,
      copiedStatement, List.getElem?_map, List.getElem?_range small]
    rfl
  unfold dgIn
  rw [word i (by omega), word (i+1) (by omega), word (i+2) (by omega), word (i+3) (by omega)]
  rfl

/-- A native queue row carries the crossing and the two preimages read
from the vault record. Calls put their payload in the message field and
account deposits put theirs in the account field. -/
def nativeDeposit (row : Crossing × Dg × Dg) : Deposit :=
  let x := row.1
  ⟨native, x.n.toNat, wide x.to,
    if x.kind = kCall then some (wide row.2.2) else none,
    if x.kind = kAccount then some (wide row.2.2) else none, none⟩

theorem entry_of_native {H : Comp} {Q : Asked} {row : Crossing × Dg × Dg}
    (kind : row.1.kind = kValue ∧ row.2.2 = Dg.zero ∨ row.1.kind = kCall ∨ row.1.kind = kAccount)
    (asked : Q row.2.1 row.2.2) (digest : row.1.data = H row.2.1 row.2.2) :
    EntryIs H Q (nativeDeposit row) row.1 ∧
      (nativeDeposit row).amount = row.1.n.toNat ∧ (nativeDeposit row).to = wide row.1.to ∧
      (row.1.kind = kValue → row.1.data = H row.2.1 Dg.zero) := by
  refine ⟨?_, rfl, rfl, ?zeroPayload⟩
  case zeroPayload =>
    intro value
    rcases kind with ⟨_, zero⟩ | call | account
    · exact digest.trans (congrArg (H row.2.1) zero)
    · exact absurd (value.symm.trans call) (by decide)
    · exact absurd (value.symm.trans account) (by decide)
  rcases kind with ⟨plain, _⟩ | call | account
  · exact .inl ⟨plain, by simp [nativeDeposit, plain, kValue, kCall, kAccount]⟩
  · exact .inr (.inl ⟨call, _, _, asked, digest, by simp [nativeDeposit, call, kCall, kAccount]⟩)
  · have fields : nativeDeposit row =
        ⟨native, row.1.n.toNat, wide row.1.to, none, some (wide row.2.2), none⟩ := by
      simp [nativeDeposit, account, kCall, kAccount]
    unfold EntryIs
    right
    right
    have verified : row.1.kind = kAccount ∧ ∃ back a, Q back a ∧ row.1.data = carried H back a ∧
        nativeDeposit row = ⟨native, row.1.n.toNat, wide row.1.to, none, some (wide a), none⟩ :=
      ⟨account, _, _, asked, digest, fields⟩
    first | exact verified | exact .inl verified

/-- Compare the entire native-deposit slice at the current cursor. The
list index fixes each beneficiary, amount and payload in queue order.
The general presentation below also accepts other verified entry kinds. -/
theorem next_of_queue {H : Comp} {Q : Asked} {cfg : Config} {first : Nat}
    {rows : List (Crossing × Dg × Dg)}
    (slice : (cfg.deposits.drop first).take rows.length = rows.map nativeDeposit)
    (decoded : ∀ row ∈ rows,
      (row.1.kind = kValue ∧ row.2.2 = Dg.zero ∨ row.1.kind = kCall ∨ row.1.kind = kAccount) ∧
      Q row.2.1 row.2.2 ∧ row.1.data = H row.2.1 row.2.2) :
    NextDeposits H Q cfg first (rows.map Prod.fst) := by
  intro i hi
  have bound : i < rows.length := by simpa using hi
  obtain ⟨kind, asked, digest⟩ := decoded rows[i] (List.getElem_mem bound)
  refine ⟨nativeDeposit rows[i], ?_, ?_⟩
  · have found := congrArg (fun xs : List Deposit => xs[i]?) slice
    simpa only [List.getElem?_take, ite_eq_left bound, List.getElem?_drop,
      List.getElem?_map, List.getElem?_eq_getElem bound, Option.map_some] using found
  · rw [List.getElem_map]
    exact (entry_of_native kind asked digest).1

/-- Omitting the final deposit invalidates an otherwise complete run. -/
#tooth missing_deposit : ∀ {H : Comp} {Q : Asked} {cfg : Config} {first : Nat} {ds : List Crossing},
    0 < ds.length → cfg.deposits.length < first + ds.length → ¬ NextDeposits H Q cfg first ds := by
  intro H Q cfg first ds nonempty short listed
  obtain ⟨d, atLast, _⟩ := listed (ds.length - 1) (by omega)
  have := List.getElem?_eq_none (l := cfg.deposits) (i := first + (ds.length - 1)) (by omega)
  rw [this] at atLast
  contradiction

/-- Decode all six digests from the verifier account. Counting the actual
consumed deposit prefix gives the inbox movement, and summing that same
prefix gives the change in the amount taken. -/
theorem Presented.of_receipt {H : Comp} {Q : Asked} {cfg : Config} {be : Backend P}
    {inst : Dg} {v v' : Vault} (e : MultiExecution R c p I state base)
    (pre : receiptDigest state base 4 = v.root) (post : receiptDigest state base 11 = v'.root)
    (instance_ : receiptDigest state base 15 = inst)
    (claims : receiptDigest state base 20 = chain H (c.shows_.map (Discharge.claim H inst)))
    (ins : receiptDigest state base 24 = chain H (inBlocks c.ins))
    (outs : receiptDigest state base 28 = chain H (outBlocks c.outs))
    (none_ : R.closed = true → c.shows_ = [])
    (good : c.shows_.all (Discharge.ok (H := H) be) = true)
    (hashed : ∀ d ∈ c.shows_, d.Hashed H Q inst)
    (chained : ChainIn H Q Dg.zero (c.shows_.map (Discharge.claim H inst)))
    (insIn : ChainIn H Q Dg.zero (inBlocks c.ins))
    (outsIn : ChainIn H Q Dg.zero (outBlocks c.outs))
    (next : NextDeposits H Q cfg v.inbox c.ins)
    (old : v.inbox ≤ v.deposits.length) (new : v'.inbox ≤ v'.deposits.length)
    (deposits : v'.deposits.take v'.inbox = v.deposits.take v.inbox ++ flows_ c.ins)
    (exits : v'.exits = v.exits ++ flows_ c.outs) :
    Presented H Q cfg be inst R c v v' := by
  refine ⟨(e.digest (i := 4) (by decide)).trans pre, (e.digest (i := 11) (by decide)).trans post,
    (e.digest (i := 15) (by decide)).trans instance_, (e.digest (i := 20) (by decide)).trans claims,
    (e.digest (i := 24) (by decide)).trans ins, (e.digest (i := 28) (by decide)).trans outs,
    none_, good, hashed, chained, insIn, outsIn, next, ?_, ?_, exits⟩
  · simpa only [List.length_take, List.length_append, Nat.min_eq_left new, Nat.min_eq_left old,
      flows_, List.length_map] using congrArg List.length deposits
  · change amt (v'.deposits.take v'.inbox) = amt (v.deposits.take v.inbox) + amt (flows_ c.ins)
    unfold amt
    rw [deposits, List.map_append, List.sum_append]

/-- The post-root at the book offset cannot be replaced by a different
root, even when all the other digest checks hold. -/
#tooth wrong_book_post : ∀ {H : Comp} {Q : Asked} {cfg : Config} {be : Backend P}
    {inst : Dg} {v v' : Vault}, MultiExecution R c p I state base →
    receiptDigest state base 11 ≠ v'.root → ¬ Presented H Q cfg be inst R c v v' := by
  intro H Q cfg be inst v v' e changed presented
  exact changed ((e.digest (i := 11) (by decide)).symm.trans presented.post)
end

/-- A readable, byte-for-byte copy of the 448-byte account supplies every
word, even at unaligned offsets and at a new guest address. -/
theorem ReceiptAt.of_bytes {a : Acc} {state : Bytes} {base : UInt64}
    (flat : Flat a.g)
    (copied : ∀ j : Nat, j < 448 →
      (memOf a.g).rd (adr (a.a + (aData + j))) ∧
      (memOf a.g).byte (adr (a.a + (aData + j))) = state (base + adr j)) :
    ReceiptAt a state base := by
  intro off fit
  let addr := adr (a.a + (aData + off))
  have byte (k : UInt64) (lt : k < 8) :
      (memOf a.g).rd (addr + k) ∧
      (memOf a.g).byte (addr + k) = state (base + adr off + k) := by
    have bound : k.toNat < 8 := UInt64.lt_iff_toNat_lt.mp lt
    have agree := copied (off + k.toNat) (by omega)
    unfold addr adr
    unfold adr at agree
    rw [← Nat.add_assoc aData, ← Nat.add_assoc a.a, UInt64.ofNat_add, UInt64.ofNat_toNat,
      UInt64.ofNat_add off, UInt64.ofNat_toNat, ← UInt64.add_assoc base] at agree
    exact agree
  have reads : (memOf a.g).reads addr 8 := fun k hk => (byte k hk).1
  change a.g.load .b8 addr = some _
  rw [load_eqW flat .b8 reads]
  apply congrArg some
  change get64 (memOf a.g).byte addr = _
  unfold get64
  have zero : (memOf a.g).byte addr = state (base + adr off) := by
    simpa using (byte 0 (by decide)).2
  rw [zero, (byte 1 (by decide)).2, (byte 2 (by decide)).2, (byte 3 (by decide)).2,
    (byte 4 (by decide)).2, (byte 5 (by decide)).2, (byte 6 (by decide)).2, (byte 7 (by decide)).2]

/-- One altered byte of the final word breaks the serialisation. -/
#tooth wrong_last_byte : ∀ {a : Acc} {state other : Bytes} {base : UInt64},
    ReceiptAt a state base → state (base + adr 447) ≠ other (base + adr 447) →
    ¬ ReceiptAt a other base := by
  intro a state other base same different wrong
  have word := Option.some.inj ((same 440 (by decide)).symm.trans (wrong 440 (by decide)))
  have last := congrArg (fun x : UInt64 => (x >>> UInt64.ofNat (8*7)).toUInt8) word
  have eq : base + adr 440 + UInt64.ofNat 7 = base + adr 447 := by rw [UInt64.add_assoc]; rfl
  apply different
  simpa only [byte_of_get64 _ _ (by decide : 7 < 8), eq] using last

#assert_std_axioms KnownInputs.of_instructions missing_copy_source MultiEvidence.receipted
  MultiExecution.digest entry_of_native next_of_queue missing_deposit Presented.of_receipt wrong_book_post ReceiptAt.of_bytes wrong_last_byte

end SolanaLift.SolanaSquared.Whole
