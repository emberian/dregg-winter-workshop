-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.CheckTake
import SolanaLift.Whole.Receipts

/-!
# The checked words shared by TAKE and the last verifier

The verifier has 39 public words. The vault keeps 32 and rejects any
nonzero padding. The correspondence below uses the source account of
TAKE. It only requires agreement with the verifier's final account on
these 39 words, so the accounts may have different base addresses.
-/

namespace SolanaLift.SolanaSquared.Whole
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault SolanaLift.Vault.Settle
open SolanaLift.LastProof
open PanZk.Zkvm.SolanaSquared.Book (Dg)
open PanZk.Zkvm.LastProofSteps (colsOf pubOf)
open Dsig.LastProof.Ext Dsig.Piop
open Dsig.LastProof (cellAt bitE)

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

variable {K : List UInt8 → Nat → UInt64} {St : Dg → Nat → Nat → Dg → Prop}
  {Ex : Dg → Dg → Prop} {x : Acc} {g : GuestMem} {a : Nat}
  {ds : List PanZk.Zkvm.SolanaSquared.Book.Crossing} {es : List Exit}

/-- The account and words the vault saw. Ownership here identifies the
program key read by TAKE. The execution of that verifier is separate. -/
structure TakeSource (x : Acc) (owner circ : Dg) (stmt : List Nat) : Prop where
  owner_ : dgOf x.g (.ofNat (x.a + aOwner)) = owner
  circuit : dgOf x.g (.ofNat (x.a + (aData + 8))) = circ
  complete : x.w 0 = some 2
  long : 448 ≤ x.len
  words : ∀ j, j < 32 → x.w (saidAt + 8 * j) = some (.ofNat (stmt.getD j 0))
  zeros : ∀ j, 32 ≤ j → j < statementWords → x.w (saidAt + 8 * j) = some 0

theorem take_source {S : Runtime} (T : Tidy' S) (H : Hashes S K)
    {g0 g' : GuestMem} {c D l n d : Nat} {A L : Nat → Nat}
    (B : Began g0 g c A L D l) (W0 : Whole g D l)
    (r : take.eval S statements (n + 1) d g = .ok g') :
    ∃ stmt, CheckInfo K (TakeSource ⟨g, A 1⟩) St Ex g' (A 2) stmt [] [] :=
  (take_full (TF := TakeSource ⟨g, A 1⟩) (St := St) (Ex := Ex) T H B W0 r
    (fun _ _ done_ long words zeros => ⟨rfl, rfl, done_, long, words, zeros⟩)).2

/-- Compare the same source words in the verifier's memory and in the
account supplied to TAKE. This says nothing about the contents of those
words or the statement that was copied. -/
def VerifierWords (x : Acc) (state : LastProof.Bytes) (base : UInt64) : Prop :=
  ∀ j, j < statementWords →
    x.w (saidAt + 8 * j) = some (get64 state (base + adr (saidAt + 8 * j)))

/-- The comparison follows directly from loads in one memory. -/
theorem verifierWords_self {stmt : List Nat} {o cr : Dg} (F : Flat x.g)
    (src : TakeSource x o cr stmt) :
    VerifierWords x (memOf x.g).byte (.ofNat (x.a + aData)) := by
  intro j hj
  have read : ∃ z, x.w (saidAt + 8 * j) = some z := by
    by_cases h : j < 32
    · exact ⟨_, src.words j h⟩
    · exact ⟨_, src.zeros j (by omega) hj⟩
  obtain ⟨z,hz⟩ := read
  have readable := (load_some F hz).1
  unfold Acc.w dw SolanaLift.Vault.wd
  rw [ofNat_add, Nat.add_assoc]
  refine load_eq F .b8 (.inl rfl) ?_
  intro i hi
  have h := readable i.toNat (UInt64.lt_iff_toNat_lt.mp hi)
  rw [UInt64.ofNat_toNat] at h
  exact h

theorem copied_of_take {stmt : List Nat} {state : LastProof.Bytes} {base : UInt64}
    (info : CheckInfo K (TakeSource x) St Ex g a stmt ds es)
    (same : VerifierWords x state base) :
    stmt = (copiedStatement state base).take 32 ∧
    (∀ j, 32 ≤ j → j < statementWords → get64 state (base + adr (saidAt + 8 * j)) = 0) ∧
    pubOf stmt = pubOf (copiedStatement state base) := by
  obtain ⟨o, cr, _, src, _⟩ := info.verKey
  have pad : ∀ j, 32 ≤ j → j < statementWords → get64 state (base + adr (saidAt + 8 * j)) = 0 :=
    fun j lo hi => Option.some.inj ((same j hi).symm.trans (src.zeros j lo hi))
  have eq : stmt = (copiedStatement state base).take 32 := by
    refine List.ext_getElem (by simp [info.stmtLen, copiedStatement, statementWords]) fun j hj _ => ?_
    have small : j < 32 := by rwa [info.stmtLen] at hj
    have hi : j < statementWords := by unfold statementWords; omega
    obtain ⟨xj, _, bounded⟩ := info.stmtAt j small
    have e := Option.some.inj ((src.words j small).symm.trans (same j hi))
    rw [← bounded, UInt64.ofNat_toNat] at e
    rw [e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at bounded
    simpa only [copiedStatement, List.getElem_take, List.getElem_map, List.getElem_range] using bounded.symm
  exact ⟨eq, pad, (congrArg pubOf eq).trans (pubOf_batch state base pad)⟩

/-- The four words placed in the verifier account, in order. -/
def circuitDigest (p : Plan) (cap : ByteArray) : Dg :=
  dg4 fun i => (circuitName p cap).getD i 0

/-- The five fixed public words hashed with the verifier and circuit. -/
def receiptKey (K : List UInt8 → Nat → UInt64) (owner circ : Dg) (stmt : List Nat) : Dg :=
  K4 K (lastKeyBytes owner circ (.ofNat (stmt.getD 0 0)) (.ofNat (stmt.getD 1 0))
      (.ofNat (stmt.getD 2 0)) (.ofNat (stmt.getD 3 0)) (.ofNat (stmt.getD 10 0)))

theorem take_key {stmt : List Nat} {owner circ : Dg}
    (info : CheckInfo K (TakeSource x) St Ex g a stmt ds es)
    (program : dgOf x.g (.ofNat (x.a + aOwner)) = owner)
    (circuit : dgOf x.g (.ofNat (x.a + (aData + 8))) = circ) :
    dgOf g (.ofNat (a + cw kKey)) = receiptKey K owner circ stmt := by
  obtain ⟨o, c, sw, src, _, eq, key⟩ := info.verKey
  have word : ∀ j, j < 32 → sw.getD j 0 = UInt64.ofNat (stmt.getD j 0) := fun j hj => by
    rw [← eq j hj, UInt64.ofNat_toNat]
  rw [src.owner_.symm.trans program, src.circuit.symm.trans circuit,
    word 0 (by decide), word 1 (by decide), word 2 (by decide), word 3 (by decide),
    word 10 (by decide)] at key
  exact key

/-- The deployment map supplies the address of the assembled image.
Require both that address and the name computed from this verifier's
plan and cap. Agreement on statement words alone does not identify it.
The verifier receipt discharges the statement and padding obligations
using the source of this specific check. -/
theorem taken_of_calls_and_take {P : Type} {R : Room Ext} {c : Check Ext P} {p : Plan}
    {I state : LastProof.Bytes} {base : UInt64}
    {image : MachineCalls.Image p (Cap.capBytes p R.circuit R.hashing)}
    {calls : List (MachineCalls.Call image.out)}
    (runs : MachineCalls.Recorded image calls I state base)
    (size : p.k = R.circuit.k) (cols : p.cols = colsOf R.circuit)
    (bounds : ∀ D U, p.cols = some (D, U) → D + 64 ≤ 2 ^ p.k ∧ U + 64 ≤ 2 ^ p.k)
    (load : ∀ x ∈ calls, x.vm.mem.rodata.data = image.out.image.rodata)
    (info : CheckInfo K (TakeSource x) St Ex g a c.stmt ds es)
    (same : VerifierWords x state base)
    (addressOf : Assembled → Dg)
    (program : dgOf x.g (.ofNat (x.a + aOwner)) = addressOf image.out)
    (circuit : dgOf x.g (.ofNat (x.a + (aData + 8))) =
      circuitDigest p (Cap.capBytes p R.circuit R.hashing))
    (challenges : c.coins = Front.coins p (circuitName p (Cap.capBytes p R.circuit R.hashing)) I)
    (messages : c.sent = Front.sent p (circuitName p (Cap.capBytes p R.circuit R.hashing)) I)
    (view : OracleView.View p (Cap.capBytes p R.circuit R.hashing) I)
    (binding : ∀ T, Opening.Close p OracleView.roots (view.ms 0) (view.words 0) T →
      ∀ i, i < 2 ^ p.n → T i = c.table i)
    (cells : ∀ r b u, r < 2 ^ R.circuit.k → b < 5 → u < 64 →
      c.table (cellAt r (27 + b) u) = bitE (Cap.fixedCell R.circuit R.hashing r b u)) :
    dgOf g (.ofNat (a + cw kKey)) =
      receiptKey K (addressOf image.out) (circuitDigest p (Cap.capBytes p R.circuit R.hashing)) c.stmt ∧
    pubOf c.stmt = pubOf (copiedStatement state base) ∧
    calls.length = p.cuts.length + 1 ∧ SolanaLift.Asm.get64 state base = 2 ∧
      (c.Taken R ∨ view.Broke) := by
  obtain ⟨statement, padding, public_⟩ := copied_of_take info same
  exact ⟨take_key info program circuit, public_, taken_of_calls runs size cols bounds load statement padding challenges messages view binding cells⟩

#assert_std_axioms take_source verifierWords_self copied_of_take take_key taken_of_calls_and_take
end SolanaLift.SolanaSquared.Whole
