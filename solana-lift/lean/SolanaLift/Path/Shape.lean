import SolanaLift.Refine.Records
import Trjitt.Decompile.SymExec

/-!
# The runtime's input buffer as a function of the instruction's shape

A lifted path of a program is taken for one *shape* of the serialized input:
how many account positions there are, which of them repeat an earlier one,
each first reference's signer, writable and executable flags and data length,
the instruction data length, and whether the serializer appends account
pointers (SIMD-0449). The buffer `Svm.serializeParameters` builds (aligned
layout, copied data, `virtual_address_space_adjustments` off) is a fixed
function of that shape and of the bytes of the accounts and of the
instruction. This file defines that function; `ShapeBuffer` proves the buffer
is it, and `ShapeRun` composes that with `path_run` and `lowerPath_run`.

* `Shape`, `Shape.of cfg t instr`: the shape, from the runtime's own values
  and the feature set (`cfg.directAccountPointers`).
* `Shape.size`, `Shape.known`: the buffer's size and every byte the shape fixes
  (account count; each record's marker, flags, zero padding, data length and
  `rent_epoch`; each repeated reference's index and padding; the instruction
  length; the tail). The 10,240 zero bytes of growth space after each account's
  data are fixed too; `known` leaves them out (`shape_growth` states them).
* `Field`, `Field.eval`, `Shape.at`: what any byte is: a constant of the shape,
  or byte `d` of an account's key, owner, lamports (little-endian) or data, of
  the instruction data, or of the program id; `none` past the end
  (`at_isSome`).
* `at_rec`, `known_at`: the bytes of a record are at `recStart`, and every byte
  of `known` is a constant `Shape.at` names.

Repeated references are part of the shape and of every statement: their
records are the first reference's index and seven zero bytes, constants of the
shape. Only the statements about account fields (`shape_records`,
`shape_words`) are for first references, as a repeated reference has no fields
of its own.
-/

namespace SolanaLift.Path
open Trjitt Trjitt.Sbpf Trjitt.Decompile SolanaLift.Refine

set_option autoImplicit false

/-! ## Shapes -/

/-- One account position of an instruction's input. -/
inductive Pos where
  /-- A repeated reference to the earlier position `first`. -/
  | dup (first : Nat)
  /-- A first reference: its signer, writable and executable flags and its data length. -/
  | acct (signer writable executable : Bool) (len : Nat)
  deriving DecidableEq, Repr

/-- The shape of an instruction's input: its account positions, its instruction
data length, and whether the serializer appends account pointers (SIMD-0449). -/
structure Shape where
  accounts : List Pos
  ixLen : Nat
  pointers : Bool
  deriving DecidableEq, Repr

/-- A record's size: eight bytes for a repeated reference; header, data, growth
space padded to eight bytes and `rent_epoch` for a first reference. -/
def Pos.size : Pos → Nat
  | .dup _ => 8
  | .acct _ _ _ len => Layout.aligned len + 10336

/-- The byte of a boolean field. -/
def flagByte (b : Bool) : UInt8 := if b then 1 else 0

/-- Byte `d` of `v`, least significant first. -/
def le8 (v d : Nat) : UInt8 := UInt8.ofNat (v / 256 ^ d % 256)

/-- A byte of the input that is not fixed by the shape. -/
inductive Field where
  /-- Byte `d` of the key of account position `i`. -/
  | key (i d : Nat)
  /-- Byte `d` of the owner of account position `i`. -/
  | owner (i d : Nat)
  /-- Byte `d` of the lamports of account position `i`, as a little-endian `u64`. -/
  | lamports (i d : Nat)
  /-- Byte `d` of the data of account position `i`. -/
  | data (i d : Nat)
  /-- Byte `d` of the instruction data. -/
  | ix (d : Nat)
  /-- Byte `d` of the program id. -/
  | program (d : Nat)
  deriving DecidableEq, Repr

/-- Byte `r` of the record of position `i`. -/
def Pos.byte (i : Nat) : Pos → Nat → UInt8 ⊕ Field
  | .dup f, r => .inl (if r = 0 then UInt8.ofNat f else 0)
  | .acct s w e len, r =>
    if r = 0 then .inl 255
    else if r = 1 then .inl (flagByte s)
    else if r = 2 then .inl (flagByte w)
    else if r = 3 then .inl (flagByte e)
    else if r < 8 then .inl 0
    else if r < 40 then .inr (.key i (r - 8))
    else if r < 72 then .inr (.owner i (r - 40))
    else if r < 80 then .inr (.lamports i (r - 72))
    else if r < 88 then .inl (le8 len (r - 80))
    else if r < 88 + len then .inr (.data i (r - 88))
    else if r < Layout.aligned len + 10328 then .inl 0
    else .inl 255

def recsSize : List Pos → Nat
  | [] => 0
  | p :: ps => p.size + recsSize ps

/-- Byte `r` of the records `l`, the first of them position `k`. -/
def recsAt : List Pos → Nat → Nat → UInt8 ⊕ Field
  | [], _, _ => .inl 0
  | p :: ps, k, r => if r < p.size then p.byte k r else recsAt ps (k + 1) (r - p.size)

namespace Shape

/-- Where the record of position `i` starts. -/
def recStart (s : Shape) (i : Nat) : Nat := 8 + recsSize (s.accounts.take i)

/-- Where the instruction data starts. -/
def ixOff (s : Shape) : Nat := 16 + recsSize s.accounts

/-- The size up to and including the program id. -/
def baseSize (s : Shape) : Nat := s.ixOff + s.ixLen + 32

/-- The zeros before the account pointers: the input region starts eight-byte aligned. -/
def pad (s : Shape) : Nat := (8 - s.baseSize % 8) % 8

/-- The first reference of position `q`. -/
def firstOf (s : Shape) (q : Nat) : Nat :=
  match s.accounts[q]? with
  | some (.dup f) => f
  | _ => q

/-- The account pointer of position `q`: the address of its first reference's record. -/
def ptr (s : Shape) (q : Nat) : Nat := Svm.inputRegionStart.toNat + s.recStart (s.firstOf q)

def tailSize (s : Shape) : Nat := if s.pointers then s.pad + 8 * s.accounts.length else 0

/-- The buffer's size. -/
def size (s : Shape) : Nat := s.baseSize + s.tailSize

/-- Byte `r` after the records: the instruction length, data, program id and tail. -/
def trailerAt (s : Shape) (r : Nat) : Option (UInt8 ⊕ Field) :=
  if r < 8 then some (.inl (le8 s.ixLen r))
  else if r < 8 + s.ixLen then some (.inr (.ix (r - 8)))
  else if r < 40 + s.ixLen then some (.inr (.program (r - (8 + s.ixLen))))
  else if r < 40 + s.ixLen + s.tailSize then
    if r - (40 + s.ixLen) < s.pad then some (.inl 0)
    else some (.inl (le8 (s.ptr ((r - (40 + s.ixLen) - s.pad) / 8)) ((r - (40 + s.ixLen) - s.pad) % 8)))
  else none

end Shape

/-- **The address translation.** Byte `j` of the input of shape `s`: a constant,
a field byte, or `none` past the end. -/
def Shape.at (s : Shape) (j : Nat) : Option (UInt8 ⊕ Field) :=
  if j < 8 then some (.inl (le8 s.accounts.length j))
  else if j < 8 + recsSize s.accounts then some (recsAt s.accounts 0 (j - 8))
  else s.trailerAt (j - (8 + recsSize s.accounts))

/-- The bytes of a record the shape fixes, the record starting at `h`. -/
def Pos.known (h : Nat) : Pos → List (Nat × UInt8)
  | .dup f => (h, UInt8.ofNat f) :: (List.range 7).map fun d => (h + 1 + d, 0)
  | .acct s w e len =>
    (h, 255) :: (h + 1, flagByte s) :: (h + 2, flagByte w) :: (h + 3, flagByte e) ::
      ((List.range 4).map fun d => (h + 4 + d, 0)) ++
      ((List.range 8).map fun d => (h + 80 + d, le8 len d)) ++
      ((List.range 8).map fun d => (h + Layout.aligned len + 10328 + d, 255))

def recsKnown : List Pos → Nat → List (Nat × UInt8)
  | [], _ => []
  | p :: ps, h => p.known h ++ recsKnown ps (h + p.size)

/-- Every byte the shape fixes, except the growth space (`shape_growth`). -/
def Shape.known (s : Shape) : List (Nat × UInt8) :=
  (List.range 8).map (fun d => (d, le8 s.accounts.length d)) ++ recsKnown s.accounts 8 ++
    (List.range 8).map (fun d => (8 + recsSize s.accounts + d, le8 s.ixLen d)) ++
    (List.range s.tailSize).map fun d => (s.baseSize + d,
      if d < s.pad then 0 else le8 (s.ptr ((d - s.pad) / 8)) ((d - s.pad) % 8))

/-! ## The shape of an instruction -/

/-- The account of position `i`, as the serializer reads it. -/
def acctOf (t : Svm.TxnCtx) (instr : Svm.InstrInfo) (i : Nat) : Svm.Account :=
  t.accounts[idxOf instr i]?.getD default

/-- The key of position `i`, as the serializer reads it. -/
def keyOf (t : Svm.TxnCtx) (instr : Svm.InstrInfo) (i : Nat) : Svm.Pubkey :=
  t.keys[idxOf instr i]?.getD default

def posOf (t : Svm.TxnCtx) (instr : Svm.InstrInfo) (i : Nat) : Pos :=
  match Svm.Serialize.duplicateOf instr.accounts i (instr.accounts.getD i default) with
  | some f => .dup f
  | none => .acct (instr.accounts.getD i default).isSigner (instr.accounts.getD i default).isWritable
      (acctOf t instr i).executable (acctOf t instr i).data.size

def posList (t : Svm.TxnCtx) (instr : Svm.InstrInfo) (n : Nat) : List Pos :=
  (List.range n).map (posOf t instr)

/-- The shape of an instruction's input under the feature set `cfg`. -/
def Shape.of (cfg : Svm.SerializeCfg) (t : Svm.TxnCtx) (instr : Svm.InstrInfo) : Shape :=
  { accounts := posList t instr instr.accounts.size, ixLen := instr.data.size,
    pointers := cfg.directAccountPointers }

/-- The value of a field byte. -/
def Field.eval (t : Svm.TxnCtx) (instr : Svm.InstrInfo) (pk : Svm.Pubkey) : Field → UInt8
  | .key i d => (keyOf t instr i).bytes.get! d
  | .owner i d => (acctOf t instr i).owner.bytes.get! d
  | .lamports i d => le8 (acctOf t instr i).lamports d
  | .data i d => (acctOf t instr i).data.get! d
  | .ix d => instr.data.get! d
  | .program d => pk.bytes.get! d

/-- The value of a constant or field byte. -/
def val (F : Field → UInt8) : UInt8 ⊕ Field → UInt8
  | .inl v => v
  | .inr f => F f

/-- The value of what `Shape.at` names; zero past the end. -/
def readAt (F : Field → UInt8) : Option (UInt8 ⊕ Field) → UInt8
  | none => 0
  | some x => val F x

/-! ## Records of a shape -/

theorem recsSize_append : ∀ (l l' : List Pos), recsSize (l ++ l') = recsSize l + recsSize l'
  | [], _ => by simp [recsSize]
  | p :: ps, l' => by simp only [List.cons_append, recsSize, recsSize_append ps l']; omega

theorem recsAt_snoc : ∀ (l : List Pos) (p : Pos) (k r : Nat), r < recsSize l + p.size →
    recsAt (l ++ [p]) k r =
      if r < recsSize l then recsAt l k r else p.byte (k + l.length) (r - recsSize l)
  | [], p, k, r, h => by
    simp only [recsSize, Nat.zero_add] at h
    simp [recsAt, recsSize, h]
  | q :: l, p, k, r, h => by
    have hs : recsSize (q :: l) = q.size + recsSize l := rfl
    rw [hs] at h
    show recsAt (q :: (l ++ [p])) k r = _
    simp only [recsAt, List.length_cons]
    by_cases hq : r < q.size
    · have c : r < recsSize (q :: l) := by omega
      simp [hq, c]
    · have ih := recsAt_snoc l p (k + 1) (r - q.size) (by omega)
      rw [show k + 1 + l.length = k + (l.length + 1) by omega,
        show r - q.size - recsSize l = r - recsSize (q :: l) by omega] at ih
      by_cases hl : r - q.size < recsSize l
      · have c : r < recsSize (q :: l) := by omega
        simp [hq, c, ih, hl]
      · have c : ¬ r < recsSize (q :: l) := by omega
        simp [hq, c, ih, hl]

theorem recsAt_take : ∀ (l : List Pos) (k i r : Nat) (hi : i < l.length), r < l[i].size →
    recsAt l k (recsSize (l.take i) + r) = l[i].byte (k + i) r
  | [], _, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | p :: l, k, 0, r, _, hr => by
    simp only [List.take_zero, recsSize, Nat.zero_add, recsAt, List.getElem_cons_zero, Nat.add_zero]
    simp only [List.getElem_cons_zero] at hr
    rw [ite_eq_left hr]
  | p :: l, k, i + 1, r, hi, hr => by
    simp only [List.take_succ_cons, recsSize, recsAt, List.getElem_cons_succ]
    simp only [List.getElem_cons_succ] at hr
    rw [ite_eq_right (by omega), show p.size + recsSize (l.take i) + r - p.size = recsSize (l.take i) + r
      by omega, recsAt_take l (k + 1) i r (by simp at hi; omega) hr,
      show k + 1 + i = k + (i + 1) by omega]

theorem recsSize_take_lt : ∀ (l : List Pos) (i : Nat) (hi : i < l.length),
    recsSize (l.take i) + l[i].size ≤ recsSize l
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | p :: l, 0, _ => by simp [recsSize]
  | p :: l, i + 1, hi => by
    simp only [List.take_succ_cons, recsSize, List.getElem_cons_succ]
    have := recsSize_take_lt l i (by simp at hi; omega)
    omega

/-- Byte `r` of the record of position `i` is at `recStart i + r`. -/
theorem at_rec (s : Shape) (i r : Nat) (hi : i < s.accounts.length) (hr : r < s.accounts[i].size) :
    s.at (s.recStart i + r) = some (s.accounts[i].byte i r) := by
  have := recsSize_take_lt s.accounts i hi
  unfold Shape.at Shape.recStart
  rw [ite_eq_right (by omega), ite_eq_left (by omega),
    show 8 + recsSize (s.accounts.take i) + r - 8 = recsSize (s.accounts.take i) + r by omega,
    recsAt_take s.accounts 0 i r hi hr, Nat.zero_add]

/-- `Shape.at` names a byte exactly below the size. -/
theorem at_isSome (s : Shape) (j : Nat) : (s.at j).isSome = true ↔ j < s.size := by
  unfold Shape.at Shape.trailerAt Shape.size Shape.baseSize Shape.ixOff
  split
  · simp only [Option.isSome_some, true_iff]; omega
  split
  · simp only [Option.isSome_some, true_iff]; omega
  split
  · simp only [Option.isSome_some, true_iff]; omega
  split
  · simp only [Option.isSome_some, true_iff]; omega
  split
  · simp only [Option.isSome_some, true_iff]; omega
  split
  · split <;> simp only [Option.isSome_some, true_iff] <;> omega
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]; omega

/-! ## The bytes the shape fixes -/

theorem lookup_mem : ∀ (l : List (Nat × UInt8)) (j : Nat) (v : UInt8),
    Sym.lookup l j = some v → (j, v) ∈ l
  | [], _, _, h => by cases h
  | (i, w) :: l, j, v, h => by
    simp only [Sym.lookup] at h
    split at h
    · rename_i e
      cases h
      rw [e]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem l j v h)

theorem aligned_ge (n : Nat) : n ≤ Layout.aligned n := by unfold Layout.aligned; omega

theorem Pos.known_mem (p : Pos) (h j : Nat) (v : UInt8) (hm : (j, v) ∈ p.known h) :
    ∃ r, j = h + r ∧ r < p.size ∧ ∀ i, p.byte i r = .inl v := by
  cases p with
  | dup f =>
    simp only [Pos.known, List.mem_cons, Prod.mk.injEq, List.mem_map, List.mem_range] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨d, hd, e, rfl⟩
    · exact ⟨0, rfl, by simp [Pos.size], fun _ => by simp [Pos.byte]⟩
    · exact ⟨1 + d, by omega, by simp only [Pos.size]; omega, fun _ => by
        simp only [Pos.byte]; rw [ite_eq_right (by omega)]⟩
  | acct s w e len =>
    have ag := aligned_ge len
    simp only [Pos.known, List.mem_cons, List.mem_append, Prod.mk.injEq, List.mem_map,
      List.mem_range] at hm
    rcases hm with ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨d, hd, rfl, rfl⟩) |
      ⟨d, hd, rfl, rfl⟩) | ⟨d, hd, rfl, rfl⟩
    · exact ⟨0, rfl, by simp [Pos.size], fun _ => by simp [Pos.byte]⟩
    · exact ⟨1, rfl, by simp only [Pos.size]; omega, fun _ => by simp [Pos.byte]⟩
    · exact ⟨2, rfl, by simp only [Pos.size]; omega, fun _ => by simp [Pos.byte]⟩
    · exact ⟨3, rfl, by simp only [Pos.size]; omega, fun _ => by simp [Pos.byte]⟩
    · refine ⟨4 + d, by omega, by simp only [Pos.size]; omega, fun _ => ?_⟩
      simp only [Pos.byte]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega)]
    · refine ⟨80 + d, by omega, by simp only [Pos.size]; omega, fun _ => ?_⟩
      simp only [Pos.byte]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega), show 80 + d - 80 = d by omega]
    · refine ⟨Layout.aligned len + 10328 + d, by omega, by simp only [Pos.size]; omega, fun _ => ?_⟩
      simp only [Pos.byte]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem recsKnown_mem : ∀ (l : List Pos) (h j : Nat) (v : UInt8), (j, v) ∈ recsKnown l h →
    ∃ i, ∃ hi : i < l.length, ∃ r, j = h + recsSize (l.take i) + r ∧ r < l[i].size ∧
      ∀ k, l[i].byte k r = .inl v
  | [], _, _, _, hm => by simp [recsKnown] at hm
  | p :: l, h, j, v, hm => by
    simp only [recsKnown, List.mem_append] at hm
    rcases hm with hm | hm
    · obtain ⟨r, rfl, hr, hb⟩ := p.known_mem h j v hm
      exact ⟨0, by simp, r, by simp [recsSize], hr, hb⟩
    · obtain ⟨i, hi, r, rfl, hr, hb⟩ := recsKnown_mem l (h + p.size) j v hm
      exact ⟨i + 1, by simp; omega, r, by simp [recsSize]; omega, hr, hb⟩

theorem at_trailer (s : Shape) (j : Nat) (h : 8 + recsSize s.accounts ≤ j) :
    s.at j = s.trailerAt (j - (8 + recsSize s.accounts)) := by
  unfold Shape.at
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem trailer_tail (s : Shape) (q : Nat) (h : q < s.tailSize) :
    s.trailerAt (40 + s.ixLen + q) = some (.inl
      (if q < s.pad then 0 else le8 (s.ptr ((q - s.pad) / 8)) ((q - s.pad) % 8))) := by
  unfold Shape.trailerAt
  simp only [show ¬ 40 + s.ixLen + q < 8 by omega, show ¬ 40 + s.ixLen + q < 8 + s.ixLen by omega,
    show ¬ 40 + s.ixLen + q < 40 + s.ixLen by omega,
    show 40 + s.ixLen + q < 40 + s.ixLen + s.tailSize by omega,
    show 40 + s.ixLen + q - (40 + s.ixLen) = q by omega, ite_false, ite_true]
  split <;> rfl

/-- Every byte in `known` is a constant that `Shape.at` names. -/
theorem known_at (s : Shape) (j : Nat) (v : UInt8) (h : Sym.lookup s.known j = some v) :
    s.at j = some (.inl v) := by
  have hm := lookup_mem _ j v h
  simp only [Shape.known, List.mem_append, List.mem_map, List.mem_range, Prod.mk.injEq] at hm
  rcases hm with ((⟨d, hd, rfl, rfl⟩ | hm) | ⟨d, hd, rfl, rfl⟩) | ⟨d, hd, rfl, rfl⟩
  · unfold Shape.at; rw [ite_eq_left hd]
  · obtain ⟨i, hi, r, rfl, hr, hb⟩ := recsKnown_mem _ 8 j v hm
    rw [show 8 + recsSize (s.accounts.take i) + r = s.recStart i + r from rfl, at_rec s i r hi hr, hb]
  · rw [at_trailer s _ (by omega), show 8 + recsSize s.accounts + d - (8 + recsSize s.accounts) = d
      by omega]
    unfold Shape.trailerAt
    rw [ite_eq_left hd]
  · simp only [Shape.baseSize, Shape.ixOff] at hd ⊢
    rw [at_trailer s _ (by omega), show 16 + recsSize s.accounts + s.ixLen + 32 + d -
      (8 + recsSize s.accounts) = 40 + s.ixLen + d by omega, trailer_tail s d hd]

end SolanaLift.Path
