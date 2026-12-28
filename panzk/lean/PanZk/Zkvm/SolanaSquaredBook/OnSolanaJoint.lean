-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.OnSolanaDecode
import PanZk.Zkvm.SolanaSquaredBook.SettleV3JointOpening

/-!
# The records field in the joint custody opening

The span and the vault may each have its own opening of J. Compare the hashes
of the complete preimages, then the hash of the staged records. Each failure
of byte equality identifies both inputs to the same call of Keccak-256.

The premise `Records` belongs to the proof producer. The current span receipt
by itself supplies neither that premise nor an authenticated J.
-/

namespace PanZk.Zkvm.SolanaSquared.Book.SpanHistory.Joint

open Keep

set_option autoImplicit false

def jointBytes (s : Settled) (x : Opening) : List UInt8 :=
  (preimage s x).flatMap wordBytes

theorem joint_length (s : Settled) (x : Opening) : (jointBytes s x).length = 608 := by
  have len (ws : List Word) : (ws.flatMap wordBytes).length = ws.length * 8 := by
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      rw [List.flatMap_cons, List.length_append, wordBytes, leBytes_length, ih, List.length_cons]
      omega
  exact (len _).trans (size s x)

set_option maxRecDepth 4096 in
theorem records_suffix (s : Settled) (x : Opening) :
    (jointBytes s x).drop 576 = dgBytes x.kept := by
  rfl

private theorem same_words {ws vs : List Word} (h : ws.flatMap wordBytes = vs.flatMap wordBytes) :
    ws = vs := by
  induction ws generalizing vs with
  | nil =>
    cases vs with
    | nil => rfl
    | cons v vs => have := congrArg List.length h; simp [wordBytes, leBytes_length] at this <;> omega
  | cons w ws ih =>
    cases vs with
    | nil => have := congrArg List.length h; simp [wordBytes, leBytes_length] at this <;> omega
    | cons v vs =>
      rw [List.flatMap_cons, List.flatMap_cons] at h
      obtain ⟨hw, ht⟩ := List.append_inj h (by simp [wordBytes, leBytes_length])
      have eq : w = v := by rw [← word_roundtrip w, hw, word_roundtrip]
      rw [eq, ih ht]

theorem same_bytes {s t : Settled} {x y : Opening} (h : jointBytes s x = jointBytes t y) :
    s = t ∧ x = y := by
  obtain ⟨statement, fields⟩ := same (same_words h)
  refine ⟨?_, fields⟩
  let read (ws : List Word) : Settled :=
    ⟨dgAt ws 0, dgAt ws 4, dgAt ws 8, dgAt ws 12, dgAt ws 16, ws.getD 20 0,
      ws.getD 21 0, dgAt ws 22, dgAt ws 26, ws.getD 30 0, ws.getD 31 0⟩
  have back (v : Settled) : read v.words = v := rfl
  exact (back s).symm.trans ((congrArg read statement).trans (back t))

/-- The proof-side records obligation for the two roots of the statement. -/
def Records (H : Comp) (Q : Asked) (s : Settled) (x : Opening)
    (es : List Keep.Entry) (d r c m : Dg) : Prop :=
  Keep.Shown H Q s.pre s.post es d r c m ∧ x.kept = kept d r c m es

/-- Reference comparison for the records portion of settlement. The joint
digest is the one authenticated by the proof, and the staged bytes exclude
the cell hints. -/
def receiveRecords (digest : Dg) (s : Settled) (x : Opening) (t : Table)
    (staged : List UInt8) (hints : List Nat) : Option Table :=
  if keccakDg (jointBytes s x) = digest then receive t x.kept staged hints else none

theorem settled_has {H : Comp} {Q : Asked} {s u : Settled} {x y : Opening}
    {es : List Keep.Entry} {d r c m : Dg} (proved : Records H Q s x es d r c m)
    {before after : L2State} {t t' : Table}
    (old : Kept H Q before) (start : rootOf H before = s.pre)
    (next : Kept H Q after) (finish : rootOf H after = s.post)
    (has : t.Has H Q before) (cells : Cells t.records) {staged : List UInt8} {hints : List Nat}
    (accepted : receiveRecords (keccakDg (jointBytes s x)) u y t staged hints = some t') :
    Broken H Q ∨ Keep.Clash (jointBytes u y) (jointBytes s x) ∨ Keep.Clash staged (keptBytes d r c m es) ∨
    (u = s ∧ y = x ∧ Cells t'.records ∧ t'.records.length = t.records.length + additions es ∧
      t'.Has H Q after) := by
  unfold receiveRecords at accepted
  split at accepted
  · rename_i digest
    by_cases bytes : jointBytes u y = jointBytes s x
    · obtain ⟨rfl, rfl⟩ := same_bytes bytes
      rw [proved.2] at accepted
      rcases proved.1.receive_has old.within old.root start next.within next.root finish has cells accepted with
        broken | clash | success
      · exact .inl broken
      · exact .inr (.inr (.inl clash))
      · exact .inr (.inr (.inr ⟨rfl, rfl, success⟩))
    · exact .inr (.inl ⟨bytes, digest⟩)
  · cases accepted

#assert_std_axioms joint_length records_suffix same_bytes settled_has

end PanZk.Zkvm.SolanaSquared.Book.SpanHistory.Joint
