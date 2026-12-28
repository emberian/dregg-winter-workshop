-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.OnSolanaCells

/-!
# The bytes staged for the records table

The record section ends where the flag section begins. Neither hints nor a
caller-supplied count decide the boundary. A successful comparison with the
digest of a proved list fixes the bytes copied by the vault, unless the two
specific byte strings give a Keccak collision.
-/

namespace PanZk.Zkvm.SolanaSquared.Book.Keep

set_option autoImplicit false

private theorem nat_roundtrip (n x : Nat) (fits : x < 256 ^ n) : bytesNat (leBytes n x) = x := by
  induction n generalizing x with
  | zero => simp at fits; simp [fits, leBytes, bytesNat]
  | succ n ih =>
    have bound : x / 256 < 256 ^ n := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rw [← Nat.pow_succ]; exact fits)
    rw [leBytes]
    change (UInt8.ofNat x).toNat + 256 * bytesNat (leBytes n (x / 256)) = x
    rw [ih _ bound, UInt8.toNat_ofNat']
    exact Nat.mod_add_div x 256

theorem word_roundtrip (x : Word) : BitVec.ofNat 64 (bytesNat (wordBytes x)) = x := by
  rw [wordBytes, nat_roundtrip _ _ x.isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem dg_roundtrip (x : Dg) : dgOfBytes (dgBytes x) = x := by
  obtain ⟨a, b, c, d⟩ := x
  change Dg.mk (BitVec.ofNat 64 (bytesNat (wordBytes a))) (BitVec.ofNat 64 (bytesNat (wordBytes b)))
    (BitVec.ofNat 64 (bytesNat (wordBytes c))) (BitVec.ofNat 64 (bytesNat (wordBytes d))) = _
  rw [word_roundtrip, word_roundtrip, word_roundtrip, word_roundtrip]

private def readBlocks : Nat → List UInt8 → List Dg
  | 0, _ => []
  | n + 1, b => dgOfBytes (b.take 32) :: readBlocks n (b.drop 32)

private theorem split_bytes {xs : List UInt8} {n : Nat} (len : xs.length = n) (ys : List UInt8) :
    (xs ++ ys).take n = xs ∧ (xs ++ ys).drop n = ys := by
  subst n
  simp

private theorem blocks_roundtrip (xs : List Dg) : readBlocks xs.length (blocksBytes xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change readBlocks (xs.length + 1) (dgBytes x ++ blocksBytes xs) = x :: xs
    obtain ⟨a, b⟩ := split_bytes (dgBytes_length x) (blocksBytes xs)
    rw [readBlocks, a, b, dg_roundtrip, ih]

private def readEntries : List UInt8 → List UInt8 → Option (List Entry)
  | [], rs => if rs.isEmpty then some [] else none
  | f :: fs, rs =>
    if (f == 0 || f == 1) && 192 ≤ rs.length then
      (readEntries fs (rs.drop 192)).map fun es => ⟨f == 1, readBlocks 6 (rs.take 192)⟩ :: es
    else none

private theorem entries_roundtrip (es : List Entry) (six : ∀ e ∈ es, e.record.length = 6) :
    readEntries (es.map fun e => flagByte e.new) (es.flatMap fun e => blocksBytes e.record) = some es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have len := six e List.mem_cons_self
    have sz : (blocksBytes e.record).length = 192 := by rw [blocksBytes_length, len]
    obtain ⟨a, b⟩ := split_bytes sz (es.flatMap fun x => blocksBytes x.record)
    have ok : (flagByte e.new == 0 || flagByte e.new == 1) = true := by cases h : e.new <;> decide
    have same : (flagByte e.new == 1) = e.new := by cases h : e.new <;> decide
    have rr := blocks_roundtrip e.record
    rw [len] at rr
    rw [List.map_cons, List.flatMap_cons, readEntries, a, b, ok, same, rr,
      ih fun x m => six x (List.mem_cons_of_mem _ m)]
    simp [sz]

structure Payload where
  done : Dg
  registry : Dg
  counts : Dg
  sums : Dg
  entries : List Entry
  deriving DecidableEq, Repr

/-- Decode exactly the bytes compared against the joint opening's kept field. -/
def decodeKept (b : List UInt8) : Option Payload :=
  let n := (b.length - 128) / 193
  if b.length = 128 + 193 * n then
    match readBlocks 4 (b.take 128) with
    | [d, r, c, m] =>
      let rest := b.drop 128
      (readEntries (rest.drop (192*n)) (rest.take (192*n))).map (Payload.mk d r c m)
    | _ => none
  else none

theorem decode_keptBytes (d r c m : Dg) (es : List Entry) (six : ∀ e ∈ es, e.record.length = 6) :
    decodeKept (keptBytes d r c m es) = some ⟨d, r, c, m, es⟩ := by
  have len := keptBytes_length d r c m es six
  have count : ((keptBytes d r c m es).length - 128) / 193 = es.length := by omega
  let rs := es.flatMap fun e => blocksBytes e.record
  let fs := es.map fun e => flagByte e.new
  have head : (blocksBytes [d, r, c, m]).length = 128 := by rw [blocksBytes_length]; rfl
  have size : rs.length = 192 * es.length := by
    unfold keptBytes at len
    rw [List.length_append, List.length_append, List.length_map, head] at len
    unfold rs
    omega
  obtain ⟨a, b⟩ := split_bytes head (rs ++ fs)
  obtain ⟨u, v⟩ := split_bytes size fs
  have header : readBlocks 4 (blocksBytes [d, r, c, m]) = [d, r, c, m] := blocks_roundtrip [d, r, c, m]
  have eq : keptBytes d r c m es = blocksBytes [d, r, c, m] ++ (rs ++ fs) := List.append_assoc _ _ _
  have rr : readEntries fs rs = some es := entries_roundtrip es six
  simp only [decodeKept, count, ite_eq_left len]
  simp only [eq, a, b, header, u, v, rr]
  <;> rfl

#guard decodeKept (List.replicate 127 0) == none
#guard decodeKept (List.replicate 129 0) == none
#guard decodeKept (List.replicate 320 0 ++ [2]) == none
#guard decodeKept (List.replicate 128 0) == some ⟨Dg.zero, Dg.zero, Dg.zero, Dg.zero, []⟩

/-- Both the digest check and the copy use the same slice of staged bytes. -/
def receive (t : Table) (digest : Dg) (staged : List UInt8) (hints : List Nat) : Option Table :=
  if keccakDg staged = digest then
    (decodeKept staged).bind fun p =>
      install t p.entries hints p.done p.registry p.counts p.sums
  else none

/-- The two concrete inputs at the failed equality, including their common hash. -/
def Clash (a b : List UInt8) : Prop := a ≠ b ∧ keccakDg a = keccakDg b

variable {H : Comp} {Q : Asked} {pre post d r c m : Dg} {es : List Entry}

/-- The book side of the interface supplies the flagged puts and the digest.
The copy side accepts only bytes checked against that digest. -/
theorem Shown.receive_has (sh : Shown H Q pre post es d r c m)
    {s s' : L2State} {t t' : Table} (w : StateIn H Q s) (ri : RootIn H Q s) (e : rootOf H s = pre)
    (w' : StateIn H Q s') (ri' : RootIn H Q s') (e' : rootOf H s' = post)
    (h : t.Has H Q s) (cells : Cells t.records) {staged : List UInt8} {hints : List Nat}
    (ok : receive t (kept d r c m es) staged hints = some t') :
    Broken H Q ∨ Clash staged (keptBytes d r c m es) ∨
      (Cells t'.records ∧ t'.records.length = t.records.length + additions es ∧ t'.Has H Q s') := by
  by_cases broken : Broken H Q
  · exact .inl broken
  right
  have check : keccakDg staged = kept d r c m es := by
    by_cases fail : keccakDg staged = kept d r c m es
    · exact fail
    simp [receive, fail] at ok
  by_cases exactBytes : staged = keptBytes d r c m es
  · right
    have six : ∀ x ∈ es, x.record.length = 6 := by
      obtain ⟨_, _, _, _, _, _, _, _, _, puts, _⟩ := sh
      exact puts.six
    simp [receive, exactBytes, decode_keptBytes d r c m es six, kept, keptDigest] at ok
    exact (sh.copy_has broken w ri e w' ri' e' h cells).2 hints t' ok
  · exact .inl ⟨exactBytes, check⟩

#assert_std_axioms word_roundtrip dg_roundtrip decode_keptBytes Shown.receive_has

end PanZk.Zkvm.SolanaSquared.Book.Keep
