-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.OnSolana
import PqTlsn.Spec.KeccakSponge

/-!
# What a settled span leaves on Solana

`OnSolana` keeps the ledger by puts that the vault does itself, a put for every record, each at about half a million units. Here the
span's book does the puts, from the span's first root to its last, and the vault copies what they put. A span names one digest more,
`kept`: the Keccak-256 of the four blocks beside the accounts' tree and, for each account whose record differs between the span's first
root and its last, once, its last record and whether the account was absent under the first root. The vault hashes what it is shown,
compares it with `kept`, and copies it into its cells in the instruction that moves the root.

* `Entry`, `keptBytes`, `keptDigest`: the bytes, `done ‖ registry ‖ counts ‖ sums ‖ R₀ ‖ … ‖ Rₙ₋₁ ‖ new₀ ‖ … ‖ newₙ₋₁`, 128 + 193n of
  them (`keptBytes_length`), every word little-endian; the digest over a hash `K` of bytes. `kept` is it over `keccakDg`, Keccak-256 as
  `sol_keccak256` computes it (`0x01` padding), checked against an independent writer and `cast keccak` (`golden`).
* `FlagPuts`: the puts as the span's book proves them. Each entry carries the leaf that was there; `new` is set exactly when that leaf was
  nothing; no entry leaves its leaf as it was. `Rising`: the places strictly ascending, digit 0 first, as `places::place` compares them.
* `Shown.table`: what the book proves gives `Table.Shown` over the records, and so (`Table.Shown.has`) a table that had the ledger
  under the first root has the ledger under the last once the records are written.
-/

namespace PanZk.Zkvm.SolanaSquared.Book.Keep

open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {H : Comp} {Q : Asked}

/-! ## The digest -/

/-- An account that a span changed: its last record (six blocks, the first its key), and `new`, whether the account was absent under
the span's first root. -/
structure Entry where
  new : Bool
  record : List Dg
  deriving DecidableEq, Repr

/-- The `n` low bytes of `x`, the lowest first. -/
def leBytes : Nat → Nat → List UInt8
  | 0, _ => []
  | n + 1, x => UInt8.ofNat x :: leBytes n (x / 256)

/-- A word as eight bytes, the lowest first. -/
def wordBytes (w : Word) : List UInt8 := leBytes 8 w.toNat

/-- A block as 32 bytes: its four words in order. -/
def dgBytes (x : Dg) : List UInt8 := x.words.flatMap wordBytes

def blocksBytes (l : List Dg) : List UInt8 := l.flatMap dgBytes

def flagByte (b : Bool) : UInt8 := if b then 1 else 0

/-- **What `kept` is the hash of.** The four blocks, the records in order, then one byte for each record, 1 for an account that was
absent. The records come before the flags so that each lies on whole words (record `i` at byte `128 + 192 i`, flag `i` at
`128 + 192 n + i`). No cell and no path is in it. -/
def keptBytes (d r c m : Dg) (es : List Entry) : List UInt8 :=
  blocksBytes [d, r, c, m] ++ es.flatMap (fun e => blocksBytes e.record) ++ es.map (fun e => flagByte e.new)

def keptDigest (K : List UInt8 → Dg) (d r c m : Dg) (es : List Entry) : Dg := K (keptBytes d r c m es)

/-- The number that bytes are, the first the lowest. -/
def bytesNat (b : List UInt8) : Nat := b.foldr (fun x acc => x.toNat + 256 * acc) 0

/-- 32 bytes as a block of four words, the first byte the lowest of the first word: how the vault reads what `sol_keccak256` wrote. -/
def dgOfBytes (b : List UInt8) : Dg :=
  ⟨BitVec.ofNat 64 (bytesNat (b.take 8)), BitVec.ofNat 64 (bytesNat ((b.drop 8).take 8)),
   BitVec.ofNat 64 (bytesNat ((b.drop 16).take 8)), BitVec.ofNat 64 (bytesNat ((b.drop 24).take 8))⟩

/-- Keccak-256, the padding `0x01` and the rate 136 bytes: what `sol_keccak256` computes. -/
def keccakDg (b : List UInt8) : Dg := dgOfBytes (PqTlsn.Spec.Keccak.keccak256Sponge b)

/-- **`kept`**, the digest that a span names (bytes 576..608 of the joint opening) and the vault checks what it copies against. -/
def kept (d r c m : Dg) (es : List Entry) : Dg := keptDigest keccakDg d r c m es

theorem leBytes_length : ∀ (n x : Nat), (leBytes n x).length = n
  | 0, _ => rfl
  | n + 1, x => by rw [leBytes, List.length_cons, leBytes_length n]

theorem dgBytes_length (x : Dg) : (dgBytes x).length = 32 := by
  simp [dgBytes, Dg.words, wordBytes, leBytes_length]

theorem blocksBytes_length (l : List Dg) : (blocksBytes l).length = 32 * l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [blocksBytes, List.flatMap_cons, List.length_append, dgBytes_length, ← blocksBytes, ih, List.length_cons]
    omega

/-- **128 + 193 bytes an entry.** -/
theorem keptBytes_length (d r c m : Dg) (es : List Entry) (six : ∀ e ∈ es, e.record.length = 6) :
    (keptBytes d r c m es).length = 128 + 193 * es.length := by
  have h : ∀ es : List Entry, (∀ e ∈ es, e.record.length = 6) → (es.flatMap fun e => blocksBytes e.record).length = 192 * es.length := by
    intro es six
    induction es with
    | nil => rfl
    | cons e es ih =>
      rw [List.flatMap_cons, List.length_append, blocksBytes_length, six e List.mem_cons_self,
        ih fun x hx => six x (List.mem_cons_of_mem _ hx), List.length_cons]
      omega
  rw [keptBytes, List.length_append, List.length_append, blocksBytes_length, h es six, List.length_map]
  simp only [List.length_cons, List.length_nil]
  omega

/- The same bytes written by a separate writer (Python's `struct.pack('<4Q', …)`), hashed by `cast keccak`: 514 bytes, four blocks of
the sponge, a new entry and an old one; and the four zero blocks with no entry. -/
#guard
  let z := Dg.zero
  kept ⟨1#64, 2#64, 3#64, 4#64⟩ ⟨5#64, 6#64, 7#64, 8#64⟩ ⟨9#64, 10#64, 0#64, 0#64⟩ ⟨0x0102030405060708#64, 11#64, 12#64, 0#64⟩
      [⟨true, [⟨0xaa#64, 0#64, 0#64, 1#64⟩, z, ⟨1#64, 7#64, 0#64, 0#64⟩, z, z, z]⟩,
       ⟨false, [⟨0xbb#64, 0#64, 0#64, 2#64⟩, ⟨3#64, 0#64, 0#64, 0#64⟩, ⟨2#64, 9#64, 0xcc#64, 4#64⟩, z,
         ⟨0xffffffffffffffff#64, 0#64, 0#64, 0#64⟩, ⟨1#64, 100#64, 0#64, 0#64⟩]⟩] ==
    ⟨0x74c3ec475324edc4#64, 0xd38168bb986a121b#64, 0xbb7f6e234b67feed#64, 0xbb5a7bf31a1150f2#64⟩

#guard kept Dg.zero Dg.zero Dg.zero Dg.zero [] ==
  ⟨0xefb28e7d65932801#64, 0x390ecd1ba9e04dad#64, 0xa93eec5d743798ad#64, 0x3d8efc03a87e7323#64⟩

/-! ## The puts the book proves -/

/-- The records of entries. -/
def records (es : List Entry) : List (List Dg) := es.map Entry.record

/-- The place of a key as one number of its eight digits, digit 0 the highest: two places compare as `places::place` digit by digit. -/
def rank (H : Comp) (k : Dg) : Nat :=
  ((List.range 8).map fun q => digit q (placeOf H (slotOf k))).foldl (fun acc x => acc * 2 ^ 32 + x) 0

def Entry.rank (H : Comp) (e : Entry) : Nat :=
  match e.record.head? with
  | some k => Keep.rank H k
  | none => 0

/-- Each strictly below the next. -/
def Rising : List Nat → Prop
  | x :: y :: l => x < y ∧ Rising (y :: l)
  | _ => True

/-- **The puts with their flags.** From the accounts' root `a`, each entry's record (six blocks) is put at its key's place over the leaf
`old` that was there; the entry is new exactly when `old` was nothing; its record is not what was there; and the root after all of them
is `c`. -/
inductive FlagPuts (H : Comp) (Q : Asked) : Dg → List Entry → Dg → Prop where
  | nil (a : Dg) : FlagPuts H Q a [] a
  | cons {a b c : Dg} {e : Entry} {es : List Entry} (k old : Dg) (head : e.record.head? = some k) (six : e.record.length = 6)
      (hashed : ChainIn H Q Dg.zero e.record) (was : old = Dg.zero ∨ Val H Q (slotOf k) old) (flag : e.new = true ↔ old = Dg.zero)
      (moved : old ≠ chain H e.record) (put : Put H Q (slotOf k) old (chain H e.record) a b) (rest : FlagPuts H Q b es c) :
      FlagPuts H Q a (e :: es) c

theorem FlagPuts.puts {a c : Dg} {es : List Entry} (h : FlagPuts H Q a es c) : Puts H Q a (records es) c := by
  induction h with
  | nil a => exact .nil a
  | cons k old head six hashed was _ _ put _ ih => exact .cons k old head six hashed was put ih

theorem FlagPuts.six {a c : Dg} {es : List Entry} (h : FlagPuts H Q a es c) : ∀ e ∈ es, e.record.length = 6 := by
  induction h with
  | nil => intro e m; cases m
  | cons _ _ _ six _ _ _ _ _ _ ih =>
    intro e m
    rcases List.mem_cons.1 m with rfl | m
    · exact six
    · exact ih e m

/-- **A span is shown with what it keeps.** The root `pre` is of an accounts' tree `a`; the entries `es`, in rising places, are put into
it with their flags and give `b`; and `post` is the root of `b` with the blocks `d r c m`. -/
def Shown (H : Comp) (Q : Asked) (pre post : Dg) (es : List Entry) (d r c m : Dg) : Prop :=
  ∃ a d₀ r₀ c₀ m₀ b : Dg, ChainIn H Q Dg.zero [a, d₀, c₀] ∧ ChainIn H Q Dg.zero [chain H [a, d₀, c₀], r₀, m₀] ∧
    pre = chain H [chain H [a, d₀, c₀], r₀, m₀] ∧ FlagPuts H Q a es b ∧ Rising (es.map (Entry.rank H)) ∧
    ChainIn H Q Dg.zero [b, d, c] ∧ ChainIn H Q Dg.zero [chain H [b, d, c], r, m] ∧ post = chain H [chain H [b, d, c], r, m]

/-- **What the book proves is the old rule's showing**, of the records. -/
theorem Shown.table {pre post : Dg} {es : List Entry} {d r c m : Dg} (sh : Shown H Q pre post es d r c m) :
    Table.Shown H Q pre post (records es) d r c m := by
  obtain ⟨a, d₀, r₀, c₀, m₀, b, low, top, e, puts, _, low', top', e'⟩ := sh
  exact ⟨a, d₀, r₀, c₀, m₀, b, low, top, e, puts.puts, low', top', e'⟩

/-- And so a table that has the ledger under the first root has the ledger under the last with the records written. -/
theorem Shown.has (nb : ¬ Broken H Q) {pre post : Dg} {es : List Entry} {d r c m : Dg} (sh : Shown H Q pre post es d r c m)
    {s s' : L2State} {t : Table} (w : StateIn H Q s) (ri : RootIn H Q s) (e : rootOf H s = pre) (w' : StateIn H Q s')
    (ri' : RootIn H Q s') (e' : rootOf H s' = post) (h : t.Has H Q s) : (t.wrote (records es) d r c m).Has H Q s' :=
  sh.table.has nb w ri e w' ri' e' h

#assert_std_axioms keptBytes_length FlagPuts.puts FlagPuts.six Shown.table Shown.has

end PanZk.Zkvm.SolanaSquared.Book.Keep
