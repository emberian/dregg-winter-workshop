-- SPDX-License-Identifier: AGPL-3.0-or-later
import Solana.SlotReceive
import Dsig.Tactics.StdAxioms

/-!
# A receipt's shared fields have one byte form

The compiled receiver's reader of a receipt's shared fields (`Solana.SlotReceipt.shared`, the
second part of `input`, which `receiveBytes` runs) against a writer, `SlotReceipt.encode`.

`Reads f enc fits` characterises a reader `f`: from offset `o` of `b` it returns `a` and stops at
`e` exactly when `a` is a value the widths can hold (`fits a`), the bytes of `b` at `o` are
`enc a`, and `e` is their end. Each reader `shared` runs has such a statement, and `shared_iff` is
the receipt's. From it:

* `shared_bytes`: the bytes `shared` read are `encode` of what it returned;
* `shared_injective`: two byte strings `shared` reads completely to one receipt are equal;
* `shared_encode`, `shared_fits`: `shared` reads `encode r` back to `r` when `r.Fits`, and
  returns only receipts that fit;
* `input_iff`, `input_bytes`, `input_injective`: the whole input is the bytes `held` read, then
  `encode` of the receipt returned, so two inputs with one held prefix and one receipt are equal;
* `receiveBytes_input`: `receiveBytes` runs `receive` on what `input` returns.

What `held` returns for its bytes, and the bytes of the statement `receiveBytes` answers with, are
outside these theorems.
-/

namespace Solana.SlotReceipt

set_option autoImplicit false

open PanZk.Passkey (beNat beBytes)

/-! ## The writer -/

def flagBytes (v : Bool) : Bytes := [if v then 1 else 0]

def aggregateBytes (a : Votor.Aggregate) : Bytes :=
  leBytes 4 a.bits.length ++ (a.bits.flatMap flagBytes ++ beBytes 96 a.signature)

def finalizeBytes : Option Votor.Aggregate → Bytes
  | none => flagBytes false
  | some a => flagBytes true ++ aggregateBytes a

def packetBytes (p : AlpenglowBlock.Packet) : Bytes :=
  p.header ++ (leBytes 4 p.body.length ++ (p.body ++ (p.chained ++ p.path.flatMap id)))

def txBytes (t : Bytes) : Bytes := leBytes 2 t.length ++ t

def entryBytes (e : EntryRec) : Bytes :=
  leBytes 8 e.numHashes ++ (e.hash ++ (leBytes 4 e.txs.length ++ e.txs.flatMap txBytes))

/-- A receipt's five shreds in the order of its bytes. -/
def shreds (w : AlpenglowBlock.Witness) : List AlpenglowBlock.Packet :=
  [w.before, w.first, w.stop, w.tick, w.last]

/-- **The byte form of a receipt's shared fields.** -/
def SlotReceipt.encode (r : SlotReceipt) : Bytes :=
  leBytes 8 r.cert.slot ++ (beBytes 32 r.cert.block ++ (aggregateBytes r.cert.notar ++
    (finalizeBytes r.cert.finalize ++ (leBytes 8 r.opening.parentSlot ++ (r.opening.parent ++
    (leBytes 4 r.opening.fecRoots.length ++ (r.opening.fecRoots.flatMap id ++
    ((shreds r.opening).flatMap packetBytes ++
    (leBytes 4 r.entries.length ++ r.entries.flatMap entryBytes)))))))))

/-! ## The values the widths hold -/

def AggregateFits (a : Votor.Aggregate) : Prop :=
  a.bits.length < 256 ^ 4 ∧ a.signature < 256 ^ 96

def PacketFits (p : AlpenglowBlock.Packet) : Prop :=
  p.header.length = 24 ∧ p.body.length < 256 ^ 4 ∧ p.chained.length = 32 ∧
    p.path.length = 6 ∧ ∀ s ∈ p.path, s.length = 20

def EntryFits (e : EntryRec) : Prop :=
  e.numHashes < 256 ^ 8 ∧ e.hash.length = 32 ∧ e.txs.length < 256 ^ 4 ∧ ∀ t ∈ e.txs, t.length < 256 ^ 2

/-- The receipts `encode`'s widths can hold: a number written in `k` bytes is below `256 ^ k`, a
field of fixed width has that length, and a transaction has at most 65,535 bytes. -/
structure SlotReceipt.Fits (r : SlotReceipt) : Prop where
  slot : r.cert.slot < 256 ^ 8
  block : r.cert.block < 256 ^ 32
  notar : AggregateFits r.cert.notar
  finalize : ∀ a, r.cert.finalize = some a → AggregateFits a
  parentSlot : r.opening.parentSlot < 256 ^ 8
  parent : r.opening.parent.length = 32
  rootCount : r.opening.fecRoots.length < 256 ^ 4
  roots : ∀ x ∈ r.opening.fecRoots, x.length = 20
  shreds : ∀ p ∈ shreds r.opening, PacketFits p
  entryCount : r.entries.length < 256 ^ 4
  entries : ∀ e ∈ r.entries, EntryFits e

/-! ## Bytes at an offset -/

/-- The bytes of `b` from offset `o` begin with `l`. -/
def At (b : ByteArray) (o : Nat) (l : Bytes) : Prop :=
  o + l.length ≤ b.size ∧ (b.extract o (o + l.length)).data.toList = l

theorem size_eq (b : ByteArray) : b.size = b.data.toList.length := by
  rw [Array.length_toList]; rfl

theorem extract_list (b : ByteArray) (o e : Nat) :
    (b.extract o e).data.toList = (b.data.toList.drop o).take (e - o) := by
  rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]

theorem at_append {b : ByteArray} {o : Nat} {l m : Bytes} :
    At b o (l ++ m) ↔ At b o l ∧ At b (o + l.length) m := by
  simp only [At, extract_list, Nat.add_sub_cancel_left, List.length_append, size_eq]
  generalize b.data.toList = d
  constructor
  · rintro ⟨h, e⟩
    rw [List.take_add, List.drop_drop] at e
    have := List.append_inj e (by simp; omega)
    exact ⟨⟨by omega, this.1⟩, by omega, this.2⟩
  · rintro ⟨⟨_, e⟩, h, e'⟩
    exact ⟨by omega, by rw [List.take_add, List.drop_drop, e, e']⟩

theorem at_nil {b : ByteArray} {o : Nat} (h : o ≤ b.size) : At b o [] :=
  ⟨by simpa using h, by simp⟩

/-- Bytes of one length at one offset are the same bytes. -/
theorem at_unique {b : ByteArray} {o : Nat} {l m : Bytes} (h : l.length = m.length)
    (x : At b o l) (y : At b o m) : l = m := by
  rw [← x.2, ← y.2, h]

/-! ## Running a reader -/

/-- `f` on `b` from offset `o`: its value and the offset after it, or its reason. -/
def Reader.at {α : Type} (f : Reader α) (b : ByteArray) (o : Nat) : Except String (α × Nat) :=
  ((f.run o).run).run b

theorem at_bind {α β : Type} (f : Reader α) (g : α → Reader β) (b : ByteArray) (o : Nat) (c : β) (e : Nat) :
    Reader.at (f >>= g) b o = .ok (c, e) ↔
      ∃ a m, Reader.at f b o = .ok (a, m) ∧ Reader.at (g a) b m = .ok (c, e) := by
  simp only [Reader.at, StateT.run_bind, ExceptT.run_bind, ReaderT.run_bind]
  cases h : ((f.run o).run).run b with
  | error e => constructor
               · intro h; cases h
               · rintro ⟨_, _, h, _⟩; cases h
  | ok x =>
    obtain ⟨a, m⟩ := x
    constructor
    · intro h; exact ⟨a, m, rfl, h⟩
    · rintro ⟨_, _, h, h'⟩; cases h; exact h'

theorem at_pure {α : Type} (a c : α) (b : ByteArray) (o e : Nat) :
    Reader.at (pure a) b o = .ok (c, e) ↔ a = c ∧ o = e := by
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem not_at_throw {α : Type} (why : String) (c : α) (b : ByteArray) (o e : Nat) :
    ¬ Reader.at (throw why : Reader α) b o = .ok (c, e) := by
  intro h; cases h

/-- What a reader accepts: from an offset `o` inside `b` it returns `a` and stops at `e` exactly
when `a` fits, the bytes at `o` are `enc a`, and they end at `e`. -/
def Reads {α : Type} (f : Reader α) (enc : α → Bytes) (fits : α → Prop) : Prop :=
  ∀ (b : ByteArray) (o : Nat), o ≤ b.size → ∀ (a : α) (e : Nat),
    Reader.at f b o = .ok (a, e) ↔ fits a ∧ At b o (enc a) ∧ e = o + (enc a).length

theorem toList_eq (b : ByteArray) : b.toList = b.data.toList := by
  have loop : ∀ (n i : Nat) (r : List UInt8), b.size - i = n →
      ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i := by
    intro n
    induction n with
    | zero =>
      intro i r h
      rw [ByteArray.toList.loop, ite_eq_right (by omega), List.drop_eq_nil_of_le (by rw [← size_eq]; omega), List.append_nil]
    | succ n ih =>
      intro i r h
      have lt : i < b.data.toList.length := by rw [← size_eq]; omega
      rw [ByteArray.toList.loop, ite_eq_left (by omega), ih (i + 1) _ (by omega), List.drop_eq_getElem_cons lt]
      have g : b.get! i = b.data.toList[i] := by
        show b.data[i]! = _
        rw [getElem!_pos b.data i (by simpa using lt), Array.getElem_toList]
      simp [g]
  simpa [ByteArray.toList] using loop _ 0 [] rfl

theorem bytes_run (n : Nat) (b : ByteArray) (o : Nat) : Reader.at (bytes n) b o =
    if o + n ≤ b.size then .ok ((b.extract o (o + n)).toList, o + n)
    else .error s!"input ends at byte {b.size}, {n} bytes wanted at {o}" := by
  show Reader.at (if o + n ≤ b.size
    then (do set (o + n); return (b.extract o (o + n)).toList)
    else (do
      throw s!"input ends at byte {b.size}, {n} bytes wanted at {o}"
      set (o + n)
      return (b.extract o (o + n)).toList)) b o = _
  by_cases h : o + n ≤ b.size
  · rw [ite_eq_left h, ite_eq_left h]; rfl
  · rw [ite_eq_right h, ite_eq_right h]; rfl

theorem bytes_reads (n : Nat) : Reads (bytes n) id (fun l => l.length = n) := by
  intro b o _ a e
  rw [bytes_run]
  constructor
  · intro h
    split at h
    · rename_i le
      cases h
      have len : (b.extract o (o + n)).toList.length = n := by
        rw [toList_eq, extract_list, List.length_take, List.length_drop, ← size_eq]; omega
      refine ⟨len, ⟨by rw [id, len]; exact le, by rw [id, len, toList_eq]⟩, by rw [id, len]⟩
    · cases h
  · rintro ⟨rfl, ⟨le, h⟩, rfl⟩
    simp only [id] at le h ⊢
    rw [ite_eq_left le, toList_eq]
    exact congrArg (fun l => Except.ok (l, o + a.length)) h

/-! ## Numbers -/

theorem leNat_bytes : ∀ l : Bytes, leBytes l.length (AlpenglowBlock.leNat l) = l
  | [] => rfl
  | x :: l => by
    have hx := x.toNat_lt
    have ih := leNat_bytes l
    simp only [leBytes, AlpenglowBlock.leNat] at ih ⊢
    simp only [List.length_cons, PanZk.Solana.leBytes, List.foldr_cons]
    generalize List.foldr (fun (x : UInt8) acc => x.toNat + 256 * acc) 0 l = k at ih ⊢
    rw [show (x.toNat + 256 * k) % 256 = x.toNat by omega, show (x.toNat + 256 * k) / 256 = k by omega,
      UInt8.ofNat_toNat, ih]

theorem leNat_lt : ∀ l : Bytes, AlpenglowBlock.leNat l < 256 ^ l.length
  | [] => by decide
  | x :: l => by
    have hx := x.toNat_lt
    have ih := leNat_lt l
    simp only [AlpenglowBlock.leNat, List.foldr_cons, List.length_cons, Nat.pow_succ] at ih ⊢
    generalize List.foldr (fun (x : UInt8) acc => x.toNat + 256 * acc) 0 l = k at ih ⊢
    omega

theorem leBytes_len (k n : Nat) : (leBytes k n).length = k := PanZk.Solana.leBytes_length k n

theorem leBytes_nat {k n : Nat} (h : n < 256 ^ k) : AlpenglowBlock.leNat (leBytes k n) = n := by
  have lt := leNat_lt (leBytes k n)
  have e := leNat_bytes (leBytes k n)
  rw [leBytes_len] at lt e
  exact PanZk.Solana.leBytes_injective k _ _ lt h e

theorem beNat_go (l : Bytes) : ∀ acc : Nat,
    l.foldl (fun acc x => acc * 256 + x.toNat) acc = acc * 256 ^ l.length + beNat l := by
  induction l with
  | nil => intro acc; simp [beNat, Dsig.Sha256.beNat]
  | cons x l ih =>
    intro acc
    simp only [beNat, Dsig.Sha256.beNat, List.foldl_cons, List.length_cons] at ih ⊢
    rw [ih, ih (0 * 256 + x.toNat), Nat.zero_mul, Nat.zero_add, Nat.add_mul, Nat.pow_succ,
      Nat.mul_assoc, Nat.mul_comm 256, Nat.add_assoc]

theorem beNat_cons (x : UInt8) (l : Bytes) : beNat (x :: l) = x.toNat * 256 ^ l.length + beNat l := by
  have := beNat_go l (0 * 256 + x.toNat)
  rw [Nat.zero_mul, Nat.zero_add] at this
  simpa only [beNat, Dsig.Sha256.beNat, List.foldl_cons, Nat.zero_mul, Nat.zero_add] using this

theorem beNat_lt : ∀ l : Bytes, beNat l < 256 ^ l.length
  | [] => by decide
  | x :: l => by
    have hx := x.toNat_lt
    have ih := beNat_lt l
    rw [beNat_cons, List.length_cons, Nat.pow_succ, Nat.mul_comm _ 256]
    have := Nat.mul_le_mul_right (256 ^ l.length) (show x.toNat + 1 ≤ 256 by omega)
    rw [Nat.add_mul] at this
    omega

theorem beBytes_len (k n : Nat) : (beBytes k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [beBytes, Dsig.Sha256.beBytes, List.length_cons] at ih ⊢; rw [ih]

/-- `beBytes` reads a number modulo its width. -/
theorem beBytes_add (k : Nat) : ∀ (j c n : Nat), k ≤ j → beBytes k (c * 256 ^ j + n) = beBytes k n := by
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro j c n h
    simp only [beBytes, Dsig.Sha256.beBytes] at ih ⊢
    rw [ih j c n (by omega)]
    obtain ⟨d, rfl⟩ : ∃ d, j = k + (d + 1) := ⟨j - k - 1, by omega⟩
    rw [Nat.pow_add, Nat.mul_comm (256 ^ k), ← Nat.mul_assoc, Nat.add_comm (_ * _),
      Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.pow_succ, ← Nat.mul_assoc,
      Nat.add_mul_mod_self_right]

theorem beNat_bytes : ∀ l : Bytes, beBytes l.length (beNat l) = l
  | [] => rfl
  | x :: l => by
    have hx := x.toNat_lt
    have ih := beNat_bytes l
    have lt := beNat_lt l
    have tail := beBytes_add l.length l.length x.toNat (beNat l) (Nat.le_refl _)
    rw [beNat_cons]
    simp only [beBytes, Dsig.Sha256.beBytes, List.length_cons] at ih tail ⊢
    rw [tail, ih, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt lt,
      Nat.zero_add, Nat.mod_eq_of_lt (by omega), UInt8.ofNat_toNat]

theorem beBytes_nat : ∀ (k n : Nat), n < 256 ^ k → beNat (beBytes k n) = n
  | 0, n, h => by simp at h; subst h; rfl
  | k + 1, n, h => by
    have pos : 0 < 256 ^ k := Nat.pow_pos (by decide)
    have ih := beBytes_nat k (n % 256 ^ k) (Nat.mod_lt _ pos)
    have e := Nat.div_add_mod' n (256 ^ k)
    have tail := beBytes_add k k (n / 256 ^ k) (n % 256 ^ k) (Nat.le_refl _)
    rw [e] at tail
    have q : n / 256 ^ k < 256 := Nat.div_lt_of_lt_mul (by rwa [Nat.pow_succ] at h)
    show beNat (UInt8.ofNat (n / 256 ^ k % 256) :: beBytes k n) = n
    rw [beNat_cons, beBytes_len, tail, ih, UInt8.toNat_ofNat', Nat.mod_mod, Nat.mod_eq_of_lt q]
    exact e

/-! ## The readers, in the order of `Solana.SlotReceive` -/

/-- A reader followed by a pure change of its value. -/
theorem Reads.map {α β : Type} {f : Reader α} {enc : α → Bytes} {fits : α → Prop} (h : Reads f enc fits)
    {g : α → β} {enc' : β → Bytes} {fits' : β → Prop} (p : β → α)
    (to : ∀ a, fits a → fits' (g a) ∧ enc' (g a) = enc a)
    (back : ∀ c, fits' c → fits (p c) ∧ g (p c) = c) :
    Reads (f >>= fun a => pure (g a)) enc' fits' := by
  intro b o ho c e
  simp only [at_bind, at_pure, h b o ho]
  constructor
  · rintro ⟨a, _, ⟨fa, at', rfl⟩, rfl, rfl⟩
    rw [(to a fa).2]
    exact ⟨(to a fa).1, at', rfl⟩
  · rintro ⟨fc, at', rfl⟩
    obtain ⟨fa, e⟩ := back c fc
    have t := (to _ fa).2
    rw [e] at t
    rw [t] at at' ⊢
    exact ⟨p c, _, ⟨fa, at', rfl⟩, e, rfl⟩

/-- A field and what follows it: `p` is the field of the value read, and the rest of the reader
returns only values whose field is the one read. -/
theorem Reads.bind {α β : Type} {f : Reader α} {enc : α → Bytes} {fits : α → Prop} (h : Reads f enc fits)
    {g : α → Reader β} {rest : β → Bytes} {fits' : β → Prop} (p : β → α)
    (field : ∀ c, fits' c → fits (p c))
    (next : ∀ a, fits a → Reads (g a) rest (fun c => p c = a ∧ fits' c)) :
    Reads (f >>= g) (fun c => enc (p c) ++ rest c) fits' := by
  intro b o ho c e
  simp only [at_bind, h b o ho, at_append, List.length_append]
  constructor
  · rintro ⟨a, _, ⟨fa, at', rfl⟩, r⟩
    obtain ⟨⟨rfl, fc⟩, at'', rfl⟩ := (next a fa b _ at'.1 c e).1 r
    exact ⟨fc, ⟨at', at''⟩, by omega⟩
  · rintro ⟨fc, ⟨at', at''⟩, rfl⟩
    exact ⟨p c, _, ⟨field c fc, at', rfl⟩,
      (next _ (field c fc) b _ at'.1 c _).2 ⟨⟨rfl, fc⟩, at'', by omega⟩⟩

theorem le_reads (n : Nat) : Reads (le n) (leBytes n) (· < 256 ^ n) :=
  (bytes_reads n).map (leBytes n)
    (fun l h => by subst h; exact ⟨leNat_lt l, leNat_bytes l⟩)
    (fun _ h => ⟨leBytes_len _ _, leBytes_nat h⟩)

theorem many_loop {α : Type} {f : Reader α} {enc : α → Bytes} {fits : α → Prop} (h : Reads f enc fits)
    (b : ByteArray) : ∀ (idx : List Nat) (acc : Array α) (o : Nat) (out : Array α) (e : Nat), o ≤ b.size →
    (Reader.at (forIn idx acc fun _ out => do return .yield (out.push (← f))) b o = .ok (out, e) ↔
      ∃ l : List α, out.toList = acc.toList ++ l ∧ l.length = idx.length ∧ (∀ x ∈ l, fits x) ∧
        At b o (l.flatMap enc) ∧ e = o + (l.flatMap enc).length)
  | [], acc, o, out, e, ho => by
    rw [List.forIn_nil, at_pure]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨[], by simp, rfl, by simp, at_nil ho, rfl⟩
    · rintro ⟨l, h1, h2, _, _, rfl⟩
      obtain rfl := List.length_eq_zero_iff.1 h2
      exact ⟨Array.toList_inj.1 (by simpa using h1.symm), rfl⟩
  | i :: idx, acc, o, out, e, ho => by
    rw [List.forIn_cons]
    simp only [bind_assoc, pure_bind, at_bind, h b o ho]
    constructor
    · rintro ⟨a, m, ⟨fa, at', rfl⟩, rest⟩
      obtain ⟨l, h1, h2, h3, h4, rfl⟩ := (many_loop h b idx _ _ out e at'.1).1 rest
      refine ⟨a :: l, by simpa using h1, by simp [h2], ?_, ?_, ?_⟩
      · intro x hx; exact (List.mem_cons.1 hx).elim (fun e => e ▸ fa) (h3 x)
      · rw [List.flatMap_cons]; exact at_append.2 ⟨at', h4⟩
      · rw [List.flatMap_cons, List.length_append]; omega
    · rintro ⟨l, h1, h2, h3, h4, rfl⟩
      cases l with
      | nil => cases h2
      | cons a l =>
        rw [List.flatMap_cons] at h4 ⊢
        have k := at_append.1 h4
        refine ⟨a, _, ⟨h3 a List.mem_cons_self, k.1, rfl⟩, ?_⟩
        exact (many_loop h b idx _ _ out _ k.1.1).2
          ⟨l, by simpa using h1, by simpa using h2, fun x hx => h3 x (List.mem_cons_of_mem _ hx), k.2,
            by rw [List.length_append]; omega⟩

theorem many_reads {α : Type} {f : Reader α} {enc : α → Bytes} {fits : α → Prop} (h : Reads f enc fits)
    (n : Nat) : Reads (many n f) (·.flatMap enc) (fun l => l.length = n ∧ ∀ x ∈ l, fits x) := by
  intro b o ho l e
  simp only [many, Std.Legacy.Range.forIn_eq_forIn_range', at_bind, at_pure, many_loop h b _ _ o _ _ ho]
  constructor
  · rintro ⟨out, _, ⟨l', h1, h2, h3, h4, rfl⟩, rfl, rfl⟩
    have e : out.toList = l' := by simpa using h1
    rw [e]
    exact ⟨⟨by simpa [Std.Legacy.Range.size] using h2, h3⟩, h4, rfl⟩
  · rintro ⟨⟨h2, h3⟩, h4, rfl⟩
    exact ⟨l.toArray, _, ⟨l, by simp, by simpa [Std.Legacy.Range.size] using h2, h3, h4, rfl⟩, by simp, rfl⟩

theorem flag_reads : Reads flag flagBytes (fun _ => True) := by
  intro b o ho v e
  have run : flag = (le 1 >>= fun x => if x ≤ 1 then pure (x == 1) else throw s!"a flag byte is {x}, not 0 or 1") := by
    unfold flag
    congr 1
  simp only [run, at_bind, le_reads 1 b o ho]
  constructor
  · rintro ⟨x, m, ⟨_, a, rfl⟩, h⟩
    split at h
    · rename_i le
      obtain ⟨rfl, rfl⟩ := (at_pure _ _ _ _ _).1 h
      obtain rfl | rfl : x = 0 ∨ x = 1 := by omega
      · exact ⟨trivial, a, rfl⟩
      · exact ⟨trivial, a, rfl⟩
    · exact absurd h (not_at_throw _ _ _ _ _)
  · rintro ⟨_, a, rfl⟩
    cases v
    · exact ⟨0, _, ⟨by decide, a, rfl⟩, rfl⟩
    · exact ⟨1, _, ⟨by decide, a, rfl⟩, rfl⟩

theorem aggregate_reads : Reads aggregate aggregateBytes AggregateFits := by
  unfold aggregate aggregateBytes
  refine Reads.bind (le_reads 4) (fun r : Votor.Aggregate => r.bits.length) (fun _ h => h.1) fun n hn => ?_
  refine Reads.bind (many_reads flag_reads n)
    (fun r : Votor.Aggregate => r.bits) (fun _ h => ⟨h.1, fun _ _ => trivial⟩) fun bits hb => ?_
  refine Reads.map (bytes_reads 96) (fun a : Votor.Aggregate => beBytes 96 a.signature)
    (fun s hs => ⟨⟨rfl, hb.1, by rw [hb.1]; exact hn, hs ▸ beNat_lt s⟩, by
      show beBytes 96 (beNat s) = s; rw [← hs]; exact beNat_bytes s⟩)
    (by
      rintro ⟨_, s⟩ ⟨rfl, _, _, h⟩
      exact ⟨beBytes_len _ _, congrArg _ (beBytes_nat 96 s h)⟩)

theorem finalizeAggregate_reads : Reads finalizeAggregate finalizeBytes
    (fun x => ∀ a, x = some a → AggregateFits a) := by
  intro b o ho x e
  simp only [finalizeAggregate, at_bind, flag_reads b o ho]
  constructor
  · rintro ⟨v, _, ⟨_, a1, rfl⟩, h⟩
    cases v with
    | false =>
      obtain ⟨rfl, rfl⟩ := (at_pure _ _ _ _ _).1 h
      exact ⟨by simp, a1, rfl⟩
    | true =>
      simp only [↓reduceIte, map_eq_pure_bind, at_bind, aggregate_reads b _ a1.1, at_pure] at h
      obtain ⟨a, _, ⟨fa, a2, rfl⟩, rfl, rfl⟩ := h
      exact ⟨by rintro _ ⟨⟩; exact fa, at_append.2 ⟨a1, a2⟩, by
        simp only [finalizeBytes, List.length_append]; omega⟩
  · rintro ⟨fx, a1, rfl⟩
    cases x with
    | none => exact ⟨false, _, ⟨trivial, a1, rfl⟩, (at_pure _ _ _ _ _).2 ⟨rfl, rfl⟩⟩
    | some a =>
      have a2 := at_append.1 a1
      refine ⟨true, _, ⟨trivial, a2.1, rfl⟩, ?_⟩
      simp only [↓reduceIte, map_eq_pure_bind, at_bind, aggregate_reads b _ a2.1.1, at_pure]
      exact ⟨a, _, ⟨fx a rfl, a2.2, rfl⟩, rfl, by simp only [finalizeBytes, List.length_append]; omega⟩

theorem packet_reads : Reads packet packetBytes PacketFits := by
  unfold packet packetBytes
  refine Reads.bind (bytes_reads 24)
    (fun r : AlpenglowBlock.Packet => r.header) (fun _ h => h.1) fun header h1 => ?_
  refine Reads.bind (le_reads 4)
    (fun r : AlpenglowBlock.Packet => r.body.length) (fun _ h => h.2.2.1) fun n h2 => ?_
  refine Reads.bind (bytes_reads n)
    (fun r : AlpenglowBlock.Packet => r.body) (fun _ h => h.1) fun body h3 => ?_
  refine Reads.bind (bytes_reads 32)
    (fun r : AlpenglowBlock.Packet => r.chained) (fun _ h => h.2.2.2.2.2.1) fun chained h4 => ?_
  refine Reads.map (many_reads (bytes_reads 20) 6) (fun r : AlpenglowBlock.Packet => r.path)
    (fun _ h5 => ⟨⟨rfl, rfl, h3, rfl, h1, by rw [h3]; exact h2, h4, h5⟩, rfl⟩)
    (by rintro ⟨⟩ ⟨rfl, rfl, _, rfl, _, _, _, h⟩; exact ⟨h, rfl⟩)

theorem tx_reads : Reads (do bytes (← le 2)) txBytes (fun t => t.length < 256 ^ 2) := by
  intro b o ho t e
  simp only [at_bind, le_reads 2 b o ho, txBytes, at_append, List.length_append]
  constructor
  · rintro ⟨n, _, ⟨hn, a, rfl⟩, h⟩
    obtain ⟨rfl, a', rfl⟩ := (bytes_reads n b _ a.1 t e).1 h
    exact ⟨hn, ⟨a, a'⟩, by simp only [id]; omega⟩
  · rintro ⟨hn, ⟨a, a'⟩, rfl⟩
    exact ⟨_, _, ⟨hn, a, rfl⟩, (bytes_reads _ b _ a.1 t _).2 ⟨rfl, a', by simp only [id]; omega⟩⟩

theorem entry_reads : Reads entry entryBytes EntryFits := by
  unfold entry entryBytes
  refine Reads.bind (le_reads 8) (fun r : EntryRec => r.numHashes) (fun _ h => h.1) fun numHashes h1 => ?_
  refine Reads.bind (bytes_reads 32) (fun r : EntryRec => r.hash) (fun _ h => h.2.2.1) fun hash h2 => ?_
  refine Reads.bind (le_reads 4) (fun r : EntryRec => r.txs.length) (fun _ h => h.2.2.2.2.1) fun n h3 => ?_
  refine Reads.map (many_reads tx_reads n) (fun r : EntryRec => r.txs)
    (fun _ h4 => ⟨⟨h4.1, rfl, rfl, h1, h2, by rw [h4.1]; exact h3, h4.2⟩, rfl⟩)
    (by rintro ⟨⟩ ⟨h, rfl, rfl, _, _, _, h'⟩; exact ⟨⟨h, h'⟩, rfl⟩)

/-! ## The receipt -/

theorem shared_reads : Reads shared SlotReceipt.encode SlotReceipt.Fits := by
  unfold shared SlotReceipt.encode
  refine Reads.bind (le_reads 8) (fun r : SlotReceipt => r.cert.slot) (fun _ h => h.slot) fun slot h1 => ?_
  refine Reads.bind (bytes_reads 32)
    (fun r : SlotReceipt => beBytes 32 r.cert.block) (fun _ _ => beBytes_len _ _) fun block h2 => ?_
  refine Reads.bind aggregate_reads
    (fun r : SlotReceipt => r.cert.notar) (fun _ h => h.2.2.notar) fun notar h3 => ?_
  refine Reads.bind finalizeAggregate_reads
    (fun r : SlotReceipt => r.cert.finalize) (fun _ h => h.2.2.2.finalize) fun finalize h4 => ?_
  refine Reads.bind (le_reads 8)
    (fun r : SlotReceipt => r.opening.parentSlot) (fun _ h => h.2.2.2.2.parentSlot) fun parentSlot h5 => ?_
  refine Reads.bind (bytes_reads 32)
    (fun r : SlotReceipt => r.opening.parent) (fun _ h => h.2.2.2.2.2.parent) fun parent h6 => ?_
  refine Reads.bind (le_reads 4)
    (fun r : SlotReceipt => r.opening.fecRoots.length) (fun _ h => h.2.2.2.2.2.2.rootCount) fun n h7 => ?_
  refine Reads.bind (many_reads (bytes_reads 20) n)
    (fun r : SlotReceipt => r.opening.fecRoots) (fun _ h => ⟨h.1, h.2.2.2.2.2.2.2.roots⟩) fun roots h8 => ?_
  refine Reads.bind (many_reads packet_reads 5)
    (fun r : SlotReceipt => shreds r.opening) (fun _ h => ⟨rfl, h.2.2.2.2.2.2.2.2.shreds⟩) fun ps h9 => ?_
  match ps, h9 with
  | [before, first, stop, tick, last], h9 =>
    refine Reads.bind (le_reads 4)
      (fun r : SlotReceipt => r.entries.length) (fun _ h => h.2.2.2.2.2.2.2.2.2.entryCount) fun m h10 => ?_
    refine Reads.map (many_reads entry_reads m) (fun r : SlotReceipt => r.entries)
      (fun _ h11 => ⟨⟨h11.1, rfl, rfl, h8.1, rfl, rfl, rfl, rfl, by
          show beBytes 32 (beNat block) = block; rw [← h2]; exact beNat_bytes block, rfl,
          { slot := h1, block := h2 ▸ beNat_lt block, notar := h3, finalize := h4, parentSlot := h5, parent := h6
            rootCount := by rw [h8.1]; exact h7
            roots := h8.2, shreds := h9.2
            entryCount := by rw [h11.1]; exact h10
            entries := h11.2 }⟩, rfl⟩)
      (by
        rintro ⟨⟨_, block, _, _⟩, ⟨_, _, _, _, _, _, _, _⟩, _⟩ ⟨h, e, rfl, _, rfl, rfl, rfl, rfl, rfl, rfl, f⟩
        cases e
        refine ⟨⟨h, f.entries⟩, ?_⟩
        show SlotReceipt.mk ⟨_, beNat (beBytes 32 block), _, _⟩ _ _ = _
        rw [beBytes_nat 32 block f.block])

/-- `shared` reads at least one byte, so it returns nothing from an offset past the end. -/
theorem shared_inside {b : ByteArray} {o : Nat} {r : SlotReceipt} {e : Nat}
    (h : Reader.at shared b o = .ok (r, e)) : o ≤ b.size := by
  unfold shared le at h
  simp only [bind_assoc, at_bind] at h
  obtain ⟨l, m, h, _⟩ := h
  rw [bytes_run] at h
  split at h
  · omega
  · cases h

/-- **`shared`, the compiled reader of a receipt's shared fields, accepts exactly the writer's
bytes**: from offset `o` of `b` it returns `r` and stops at `e` if and only if `r` fits the
widths, the bytes of `b` at `o` are `r.encode`, and they end at `e`. -/
theorem shared_iff (b : ByteArray) (o : Nat) (r : SlotReceipt) (e : Nat) :
    Reader.at shared b o = .ok (r, e) ↔ r.Fits ∧ At b o r.encode ∧ e = o + r.encode.length :=
  ⟨fun h => (shared_reads b o (shared_inside h) r e).1 h,
    fun h => (shared_reads b o (Nat.le_trans (Nat.le_add_right _ _) h.2.1.1) r e).2 h⟩

/-- **Reading determines the bytes.** The bytes between the offset `shared` started at and the
offset it stopped at are the writer's form of the receipt it returned. -/
theorem shared_bytes {b : ByteArray} {o : Nat} {r : SlotReceipt} {e : Nat}
    (h : Reader.at shared b o = .ok (r, e)) : (b.extract o e).data.toList = r.encode := by
  obtain ⟨_, a, rfl⟩ := (shared_iff b o r e).1 h
  exact a.2

/-- Every receipt `shared` returns fits the writer's widths. -/
theorem shared_fits {b : ByteArray} {o : Nat} {r : SlotReceipt} {e : Nat}
    (h : Reader.at shared b o = .ok (r, e)) : r.Fits :=
  ((shared_iff b o r e).1 h).1

theorem eq_of_data {b b' : ByteArray} (h : b.data.toList = b'.data.toList) : b = b' :=
  ByteArray.ext (Array.toList_inj.1 h)

theorem extract_all (b : ByteArray) : (b.extract 0 b.size).data.toList = b.data.toList := by
  rw [extract_list, List.drop_zero, Nat.sub_zero, size_eq, List.take_length]

/-- **A receipt's shared fields have one byte form.** Two byte strings that `shared` reads
completely to the same receipt are the same byte string. -/
theorem shared_injective {b b' : ByteArray} {r : SlotReceipt}
    (h : Reader.at shared b 0 = .ok (r, b.size)) (h' : Reader.at shared b' 0 = .ok (r, b'.size)) : b = b' := by
  have x := shared_bytes h
  have y := shared_bytes h'
  rw [extract_all] at x y
  exact eq_of_data (x.trans y.symm)

/-- **Writing, then reading.** On the bytes of a receipt that fits, `shared` returns that receipt
and stops at the end. -/
theorem shared_encode {r : SlotReceipt} (fits : r.Fits) :
    Reader.at shared r.encode.toByteArray 0 = .ok (r, r.encode.toByteArray.size) := by
  have d : r.encode.toByteArray.data.toList = r.encode := List.toList_data_toByteArray
  have n : r.encode.toByteArray.size = r.encode.length := by rw [size_eq, d]
  refine (shared_iff _ 0 r _).2 ⟨fits, ⟨by omega, ?_⟩, by omega⟩
  rw [Nat.zero_add, ← n, extract_all, d]

/-! ## The receiver's whole input -/

/-- `input` returns `(h, r)` exactly when `held` returns `h` from the start and the rest of the
bytes, to the last, are `r.encode` for an `r` that fits. -/
theorem input_iff (b : ByteArray) (h : Held) (r : SlotReceipt) (e : Nat) :
    Reader.at input b 0 = .ok ((h, r), e) ↔
      ∃ m, Reader.at held b 0 = .ok (h, m) ∧ r.Fits ∧ At b m r.encode ∧
        b.size = m + r.encode.length ∧ e = b.size := by
  have last (h : Held) (r : SlotReceipt) (m : Nat) (c : Held × SlotReceipt) :
      Reader.at (do
        let b ← read
        unless (← get) == b.size do throw "bytes after the entries"
        return (h, r)) b m = .ok (c, e) ↔ m = b.size ∧ (h, r) = c ∧ m = e := by
    show Reader.at (if (m == b.size) = true then pure (h, r)
      else (do throw "bytes after the entries"; return (h, r))) b m = _ ↔ _
    by_cases k : m = b.size
    · rw [ite_eq_left (by simpa using k), at_pure]; simp [k]
    · rw [ite_eq_right (by simpa using k)]
      exact ⟨fun x => (by cases x), fun x => absurd x.1 k⟩
  unfold input
  simp only [at_bind _ _ b 0, at_bind shared, shared_iff, last]
  constructor
  · rintro ⟨h', m, x, r', _, ⟨f, a, rfl⟩, s, c, rfl⟩
    cases c
    exact ⟨m, x, f, a, s.symm, s⟩
  · rintro ⟨m, x, f, a, s, rfl⟩
    exact ⟨h, m, x, r, _, ⟨f, a, rfl⟩, s.symm, rfl, s.symm⟩

/-- **The bytes of an input the receiver decodes** are those `held` read, then the writer's form
of the receipt returned. -/
theorem input_bytes {b : ByteArray} {h : Held} {r : SlotReceipt} {e : Nat}
    (x : Reader.at input b 0 = .ok ((h, r), e)) :
    ∃ m, Reader.at held b 0 = .ok (h, m) ∧ r.Fits ∧
      b.data.toList = (b.extract 0 m).data.toList ++ r.encode := by
  obtain ⟨m, p, f, a, s, _⟩ := (input_iff b h r e).1 x
  refine ⟨m, p, f, ?_⟩
  have t := a.2
  rw [← s, extract_list, List.take_of_length_le (by rw [List.length_drop, ← size_eq]; omega)] at t
  rw [extract_list, List.drop_zero, Nat.sub_zero, ← t, List.take_append_drop]

/-- **One byte form for the receipt inside the receiver's input.** Two inputs whose held prefixes
(the bytes `held` reads) are the same bytes and which decode to the same receipt are the same
bytes. -/
theorem input_injective {b b' : ByteArray} {h h' k k' : Held} {r : SlotReceipt} {e e' m m' : Nat}
    (x : Reader.at input b 0 = .ok ((h, r), e)) (x' : Reader.at input b' 0 = .ok ((h', r), e'))
    (p : Reader.at held b 0 = .ok (k, m)) (p' : Reader.at held b' 0 = .ok (k', m'))
    (same : b.extract 0 m = b'.extract 0 m') : b = b' := by
  obtain ⟨n, q, _, s⟩ := input_bytes x
  obtain ⟨n', q', _, s'⟩ := input_bytes x'
  cases p.symm.trans q
  cases p'.symm.trans q'
  exact eq_of_data (by rw [s, s', same])

/-- `receiveBytes` runs `receive` on what `input` returns, from offset 0. -/
theorem receiveBytes_input {b : ByteArray} {h : Held} {r : SlotReceipt} {e : Nat}
    (x : Reader.at input b 0 = .ok ((h, r), e)) :
    receiveBytes b = match receive h r with
      | none => refuse "receive refuses the receipt"
      | some st => Solana.SlotReceipt.encode st := by
  unfold Reader.at at x
  simp only [receiveBytes, x]
  cases receive h r <;> rfl

/-! ## A receipt the theorems speak of -/

section Example

def demoPacket (n : UInt8) : AlpenglowBlock.Packet :=
  ⟨List.replicate 24 n, [n, 1, 2], List.replicate 32 n, List.replicate 6 (List.replicate 20 n)⟩

/-- Two inclusion bits, a finalize aggregate, one batch root, five shreds, two entries, one of
them with two transactions. -/
def demo : SlotReceipt :=
  ⟨⟨7, 2 ^ 255 + 5, ⟨[true, false], 2 ^ 200 + 9⟩, some ⟨[true], 3⟩⟩,
    ⟨[List.replicate 20 4], demoPacket 1, demoPacket 2, demoPacket 3, demoPacket 4, demoPacket 5, 6,
      List.replicate 32 8⟩,
    [⟨1, List.replicate 32 9, [[1, 2, 3], []]⟩, ⟨12500, List.replicate 32 10, []⟩]⟩

theorem demo_fits : demo.Fits where
  slot := by decide
  block := by decide
  notar := by unfold AggregateFits; decide
  finalize := by rintro _ ⟨⟩; unfold AggregateFits; decide
  parentSlot := by decide
  parent := by decide
  rootCount := by decide
  roots := by decide
  shreds := by unfold PacketFits; decide
  entryCount := by decide
  entries := by unfold EntryFits; decide

example : Reader.at shared demo.encode.toByteArray 0 = .ok (demo, demo.encode.toByteArray.size) :=
  shared_encode demo_fits

example (b : ByteArray) (h : Reader.at shared b 0 = .ok (demo, b.size)) : b = demo.encode.toByteArray :=
  shared_injective h (shared_encode demo_fits)

/-- A held prefix: network 1, version 2, width 3, epoch 4, anchor 5, one stake row, two hashes. -/
def demoHeld : Bytes :=
  "SLOTRCV1".toUTF8.toList ++ [1, 2, 3, 4, 5].flatMap (leBytes 8) ++ leBytes 4 1 ++
    (beBytes 32 11 ++ beBytes 32 12 ++ leBytes 8 13 ++ List.replicate 48 14 ++ [1]) ++
    List.replicate 32 15 ++ List.replicate 32 16

/-- What `input` returns on `b`, as the receipt's bytes, the parent and the offset. -/
def seen (b : Bytes) : Option (Bytes × Bytes × Nat) :=
  match Reader.at input b.toByteArray 0 with
  | .ok ((h, r), e) => some (r.encode, h.parent, e)
  | .error _ => none

#guard seen (demoHeld ++ demo.encode) =
  some (demo.encode, List.replicate 32 15, demoHeld.length + demo.encode.length)
#guard seen (demoHeld ++ demo.encode ++ [0]) = none
#guard seen (demoHeld ++ demo.encode.dropLast) = none
-- the byte after the slot, the BlockId and the notarize aggregate's count is an inclusion bit
#guard demo.encode.getD 44 0 = 1 ∧ seen (demoHeld ++ demo.encode.set 44 2) = none

end Example

#assert_std_axioms shared_iff shared_bytes shared_injective shared_fits shared_encode input_iff
  input_bytes input_injective receiveBytes_input demo_fits

end Solana.SlotReceipt
