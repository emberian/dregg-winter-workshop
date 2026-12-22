-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Solana.BankOpen

/-!
# The tree-opened bank step's key, from the bytes of its shape

The circuit of a tree-opened bank step (`BankOpen.stepCircuit s`) depends on the block: on the
shape `s` of its change table. A receiver of a slot's receipt takes the shape from the receipt and
computes the key itself. This module is that computation, on bytes:

* `encode` and `decode`, the shape's bytes. `decode_encode`: every shape reads back.
  `encode_decode`: bytes that read are the encoding of what they read to, so a shape has one byte
  form. A number is its base-128 digits, least first, `128` added to every digit but the last, and
  the last of several is not zero; an optional number is the byte `0`, or `1` and the number; a
  flag is the byte `0` or `1`; a list is its length and its members; the bytes end with the last
  change.
* `openChangeOk`, `openShapeOk`: what a shape must satisfy for a proof under its key to say anything
  (`BankOpen.Shape.Ok`, `Solana.BankKey`).
* `openKeyBytes limit before b`: the shape the bytes are and the key's `SLCL` bytes, for a shape that
  reads, checks, and whose circuit has at most `limit` words; `before` is the number of steps before
  it in its span, whose records it may read. `openKeyBytes_ok` is what an answer means;
  `Solana.BankKey` (`openKeyBytes_sound`) states it of `openKey`.

The shape comes from the prover, so nothing here does work the limit does not bound. Before the
bytes are read: a shape of `b.size` bytes is refused when `16 * b.size` passes the limit (a change
takes 320 words for a record, an opened chunk 256), and so is a number of more than nine
continued digits. Before the circuit is laid out: the changes (`Shape.count`), and the chunks of all its images
(`chunkCount`) are counted against the limit. Before a row is built: the circuit's words
(`stepWords`, `stepWords_eq`), which the layout gives without its rows.

`dww_slot_open_key` is `openKeyBytes` for `panzk-zkvm`'s receiver, which links this module compiled.
-/

namespace PanZk.Solana.BankOpen

open PanZk.Solana.Blake3 (chunks)

set_option autoImplicit false

/-! ## What a shape must satisfy -/

/-- The check of one change of a shape: it has a side, each image is 73 bytes to Agave's largest,
the differing word is within the circuit's 24, and an old side that is read is there. -/
def openChangeOk (c : Change) : Bool :=
  (c.old.isSome || c.new.isSome) &&
    (match c.old with | none => true | some l => decide (73 ≤ l ∧ l ≤ BankStep.maxImage)) &&
    (match c.new with | none => true | some l => decide (73 ≤ l ∧ l ≤ BankStep.maxImage)) &&
    decide (c.diff < 24) && (!c.read || c.old.isSome)

theorem openChangeOk_wf {c : Change} (h : openChangeOk c = true) : c.WF := by
  obtain ⟨o, n, op, d, r⟩ := c
  simp only [openChangeOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨hp, ho⟩, hn⟩, hd⟩, hr⟩ := h
  refine ⟨?_, ?_, ?_, hd, fun e => ?_⟩
  · rcases hp with hp | hp
    · left; intro e; simp [show o = none from e] at hp
    · right; intro e; simp [show n = none from e] at hp
  · intro l e
    simp only [show o = some l from e] at ho
    exact of_decide_eq_true ho
  · intro l e
    simp only [show n = some l from e] at hn
    exact of_decide_eq_true hn
  · intro eo
    simp only [show o = none from eo, show r = true from e] at hr
    simp at hr

/-- Every number below `n` is in `l`, and `l` has `n` members: `l` lists the numbers below `n` once
each (`Shape.Ok.order`). -/
def listsAll (n : Nat) (l : List Nat) : Bool := l.length == n && (marks n l).all id

/-- What a shape must satisfy for a step with `before` steps before it in its span: every group's
change checks, the order lists every change once, every read old side names the record it is
(`Shape.Ok`), and that record is of a step of the span. A step on its own (`before = 0`) reads
nothing (`openShapeOk_alone`). Whether the record's number is one that step added is checked where the
steps are together (`Solana.BankKey.Seamed`). -/
def openShapeOk (before : Nat) (s : Shape) : Bool :=
  s.groups.all (fun g => openChangeOk g.1) && listsAll s.count s.order && s.picks.length == s.reads &&
    s.picks.all fun p => decide (1 ≤ p.1 ∧ p.1 ≤ before)

theorem openShapeOk_alone {s : Shape} (h : openShapeOk 0 s = true) : s.reads = 0 := by
  simp only [openShapeOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨_, hp⟩, hb⟩ := h
  cases e : s.picks with
  | nil => rw [← hp, e]; rfl
  | cons p l => have := hb p (by rw [e]; exact List.mem_cons_self); omega

theorem openShapeOk_ok {n : Nat} {s : Shape} (h : openShapeOk n s = true) : s.Ok := by
  simp only [openShapeOk, listsAll, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Array.all_eq_true, id] at h
  obtain ⟨⟨⟨hg, hl, hm⟩, hp⟩, -⟩ := h
  refine ⟨fun g m => openChangeOk_wf (hg g m), hl, fun m lt => ?_, hp⟩
  have g := marks_get s.count s.order m lt
  have sz : (marks s.count s.order).size = s.count := by
    unfold marks
    generalize s.order = l
    have : ∀ (l : List Nat) (a : Array Bool), (l.foldl (·.setIfInBounds · true) a).size = a.size := by
      intro l; induction l with
      | nil => intro a; rfl
      | cons x l ih => intro a; rw [List.foldl_cons, ih]; simp
    rw [this]; simp
  have t := hm m (by omega)
  rw [getElem!_pos _ m (by omega)] at g
  rw [t] at g
  exact List.contains_iff_mem.1 g.symm

/-! ## The shape's bytes -/

/-- A byte form of `α`: a writer, a reader of a prefix, each the other's inverse. -/
structure Wire (α : Type) where
  put : α → List UInt8
  get : List UInt8 → Option (α × List UInt8)
  get_put : ∀ a r, get (put a ++ r) = some (a, r)
  put_get : ∀ b a r, get b = some (a, r) → b = put a ++ r

namespace Wire

def putNat (n : Nat) : List UInt8 :=
  if n < 128 then [UInt8.ofNat n] else UInt8.ofNat (n % 128 + 128) :: putNat (n / 128)
termination_by n
decreasing_by omega

def getNat : List UInt8 → Option (Nat × List UInt8)
  | [] => none
  | b :: r =>
    if b.toNat < 128 then some (b.toNat, r) else
      match getNat r with
      | some (m, r') => if m = 0 then none else some (b.toNat - 128 + 128 * m, r')
      | none => none

theorem getNat_putNat (n : Nat) (r : List UInt8) : getNat (putNat n ++ r) = some (n, r) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
  rw [putNat]
  split
  · next h =>
    have e : (UInt8.ofNat n).toNat = n := by simp only [UInt8.toNat_ofNat']; omega
    simp only [List.cons_append, List.nil_append, getNat, e, h, ↓reduceIte]
  · next h =>
    have e : (UInt8.ofNat (n % 128 + 128)).toNat = n % 128 + 128 := by simp only [UInt8.toNat_ofNat']; omega
    simp only [List.cons_append, getNat, e, ih (n / 128) (by omega)]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [Option.some.injEq, Prod.mk.injEq, and_true]
    omega

theorem putNat_getNat : ∀ (b : List UInt8) (n : Nat) (r : List UInt8), getNat b = some (n, r) → b = putNat n ++ r
  | [], _, _, h => by simp [getNat] at h
  | b :: t, n, r, h => by
    have lt := b.toNat_lt
    rw [getNat] at h
    split at h
    · next hb =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [putNat, ite_eq_left hb]
      simp
    · next hb =>
      split at h
      · next m r' hm =>
        split at h
        · cases h
        · next m0 =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have e1 : (b.toNat - 128 + 128 * m) % 128 + 128 = b.toNat := by omega
          have e2 : (b.toNat - 128 + 128 * m) / 128 = m := by omega
          rw [putNat, ite_eq_right (by omega), e1, e2, putNat_getNat t m r' hm]
          simp
      · cases h

def nat : Wire Nat := ⟨putNat, getNat, getNat_putNat, putNat_getNat⟩

def bool : Wire Bool where
  put b := [if b then 1 else 0]
  get
    | b :: r => if b = 0 then some (false, r) else if b = 1 then some (true, r) else none
    | [] => none
  get_put a r := by cases a <;> simp
  put_get b a r h := by
    cases b with
    | nil => simp at h
    | cons x t =>
      simp only at h
      split at h
      · next e => simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp [e]
      · split at h
        · next e => simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp [e]
        · cases h

/-- Two values, one after the other. -/
def pair {α β : Type} (A : Wire α) (B : Wire β) : Wire (α × β) where
  put x := A.put x.1 ++ B.put x.2
  get b := match A.get b with
    | some (a, r) => match B.get r with
      | some (c, r') => some ((a, c), r')
      | none => none
    | none => none
  get_put x r := by simp only [List.append_assoc, A.get_put, B.get_put]
  put_get b x r h := by
    split at h
    · next a r1 h1 =>
      split at h
      · next c r2 h2 =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [A.put_get _ _ _ h1, B.put_get _ _ _ h2, List.append_assoc]
      · cases h
    · cases h

/-- The same bytes read as another type. -/
def iso {α β : Type} (A : Wire α) (f : α → β) (g : β → α) (fg : ∀ b, f (g b) = b) (gf : ∀ a, g (f a) = a) : Wire β where
  put b := A.put (g b)
  get b := (A.get b).map fun (a, r) => (f a, r)
  get_put b r := by simp only [A.get_put, Option.map_some, fg]
  put_get b x r h := by
    simp only [Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h
    obtain ⟨a, r', h, rfl, rfl⟩ := h
    rw [gf, ← A.put_get _ _ _ h]

/-- A flag, then the value when it is set. -/
def opt {α : Type} (A : Wire α) : Wire (Option α) where
  put
    | none => bool.put false
    | some a => bool.put true ++ A.put a
  get b := match bool.get b with
    | some (true, r) => (A.get r).map fun (a, r) => (some a, r)
    | some (false, r) => some (none, r)
    | none => none
  get_put x r := by
    cases x with
    | none => simp only [bool.get_put]
    | some a => simp only [List.append_assoc, bool.get_put, A.get_put, Option.map_some]
  put_get b x r h := by
    split at h
    · next r1 h1 =>
      simp only [Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h
      obtain ⟨a, r', h, rfl, rfl⟩ := h
      rw [bool.put_get _ _ _ h1, A.put_get _ _ _ h, List.append_assoc]
    · next r1 h1 =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact bool.put_get _ _ _ h1
    · cases h

/-- `n` values, after those already read (latest first). A loop: the count is the bytes' own. -/
def getMany {α : Type} (A : Wire α) : Nat → List α → List UInt8 → Option (List α × List UInt8)
  | 0, acc, b => some (acc.reverse, b)
  | n + 1, acc, b => match A.get b with
    | some (a, r) => getMany A n (a :: acc) r
    | none => none

theorem getMany_put {α : Type} (A : Wire α) : ∀ (l acc : List α) (r : List UInt8),
    getMany A l.length acc (l.flatMap A.put ++ r) = some (acc.reverse ++ l, r)
  | [], acc, r => by simp [getMany]
  | a :: l, acc, r => by
    simp only [List.length_cons, getMany, List.flatMap_cons, List.append_assoc, A.get_put]
    rw [getMany_put A l]
    simp

theorem put_getMany {α : Type} (A : Wire α) : ∀ (n : Nat) (acc : List α) (b : List UInt8) (l : List α) (r : List UInt8),
    getMany A n acc b = some (l, r) → ∃ t, l = acc.reverse ++ t ∧ t.length = n ∧ b = t.flatMap A.put ++ r
  | 0, acc, b, l, r, h => by
    simp only [getMany, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], by simp⟩
  | n + 1, acc, b, l, r, h => by
    simp only [getMany] at h
    split at h
    · next a r1 h1 =>
      obtain ⟨t, rfl, rfl, e⟩ := put_getMany A n (a :: acc) r1 l r h
      refine ⟨a :: t, by simp, rfl, ?_⟩
      rw [A.put_get _ _ _ h1, e, List.flatMap_cons, List.append_assoc]
    · cases h

/-- A list: its length, then its members. -/
def list {α : Type} (A : Wire α) : Wire (List α) where
  put l := putNat l.length ++ l.flatMap A.put
  get b := match getNat b with
    | some (n, r) => getMany A n [] r
    | none => none
  get_put l r := by simp only [List.append_assoc, getNat_putNat, getMany_put, List.reverse_nil, List.nil_append]
  put_get b l r h := by
    split at h
    · next n r1 h1 =>
      obtain ⟨t, rfl, rfl, e⟩ := put_getMany A n [] r1 l r h
      rw [putNat_getNat _ _ _ h1, e]
      simp
    · cases h

/-- A change's fields in the order `Change` declares them. -/
def change : Wire Change :=
  (pair (opt nat) <| pair (opt nat) <| pair (list nat) <| pair nat <| pair bool <|
    pair (list (pair nat nat)) bool).iso
    (fun (old, new, opened, diff, read, parts, graft) => ⟨old, new, opened, diff, read, parts, graft⟩)
    (fun c => (c.old, c.new, c.opened, c.diff, c.read, c.parts, c.graft))
    (fun _ => rfl) (fun _ => rfl)

/-- A shape's fields in the order `Shape` declares them. -/
def shape : Wire Shape :=
  (pair (list (pair change nat)) <| pair (list nat) (list (pair nat nat))).iso
    (fun (groups, order, picks) => ⟨groups, order, picks⟩)
    (fun s => (s.groups, s.order, s.picks))
    (fun _ => rfl) (fun _ => rfl)

end Wire

/-- A shape's bytes (module docs). -/
def encode (s : Shape) : List UInt8 := Wire.shape.put s

/-- The shape bytes are exactly one encoding of. -/
def decode (b : List UInt8) : Option (Shape) :=
  match Wire.shape.get b with
  | some (s, []) => some s
  | _ => none

/-- **Every shape reads back from its bytes.** -/
theorem decode_encode (s : Shape) : decode (encode s) = some s := by
  have h := Wire.shape.get_put s []
  rw [List.append_nil] at h
  simp only [decode, encode, h]

/-- **A shape has one byte form**: bytes that read are the encoding of what they read to. -/
theorem encode_decode {b : List UInt8} {s : Shape} (h : decode b = some s) : b = encode s := by
  unfold decode at h
  split at h
  · next t e =>
    simp only [Option.some.injEq] at h
    subst h
    have := Wire.shape.put_get _ _ _ e
    rwa [List.append_nil] at this
  · cases h

/-! ## What the circuit costs, before it is built -/

/-- The chunks of a shape's images. -/
def chunkCount (s : Shape) : Nat :=
  s.groups.foldl (fun n g => n + g.2 * ((g.1.old.map chunks).getD 0 + (g.1.new.map chunks).getD 0)) 0

/-- The words of the shape's circuit, from its layout. -/
def stepWords (s : Shape) : Nat := openBase s + 800

theorem stepWords_eq (s : Shape) : (stepCircuit s).base.numWords = stepWords s := rfl

/-- No run of ten bytes of `128` or more: every number has at most nine continued digits, so a
number is read in few steps and is small. `n` bytes of the run before `b` are still allowed. -/
def digitsOk : Nat → List UInt8 → Bool
  | _, [] => true
  | n, b :: r => if b.toNat < 128 then digitsOk 9 r else match n with
    | 0 => false
    | n + 1 => digitsOk n r

/-! ## The key -/

/-- **The shape of a step's bytes and its key**, for a circuit of at most `limit` words and `before`
steps before it in its span: the shape the bytes are, and the `SLCL` bytes of its `stepCircuit`; or
why there is none. -/
def openKeyBytes (limit before : Nat) (b : ByteArray) : Except String (Shape × ByteArray) :=
  if limit < 16 * b.size then .error s!"the shape is {b.size} bytes, past what a circuit of {limit} words has" else
  let l := b.toList
  if digitsOk 9 l = false then .error "a number of the shape has more than ten digits" else
  match decode l with
  | none => .error "the bytes are not one shape"
  | some s =>
    if limit < s.count then .error s!"the shape has {s.count} changes, past the limit of {limit}" else
    if openShapeOk before s = false then .error "the shape does not check" else
    if limit < chunkCount s then .error s!"the shape's images are {chunkCount s} chunks, past the limit of {limit}" else
    if limit < stepWords s then .error s!"the shape's circuit is {stepWords s} words, past the limit of {limit}" else
    .ok (s, Dsig.Compiler.SlabCall.encode (stepCircuit s))

/-- **What an answer of `openKeyBytes` is**: the bytes are the encoding of the shape it gives, which
checks, and its key is the `SLCL` of that shape's circuit, of at most `limit` words. -/
theorem openKeyBytes_ok {limit before : Nat} {b k : ByteArray} {s : Shape} (h : openKeyBytes limit before b = .ok (s, k)) :
    decode b.toList = some s ∧ openShapeOk before s = true ∧ (stepCircuit s).base.numWords ≤ limit ∧
      k = Dsig.Compiler.SlabCall.encode (stepCircuit s) := by
  simp only [openKeyBytes] at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  next s' hs =>
  split at h
  · cases h
  split at h
  · cases h
  next ok =>
  split at h
  · cases h
  split at h
  · cases h
  next hw =>
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨hs, by simpa using ok, by rw [stepWords_eq]; omega, rfl⟩

/-- `x` in eight bytes, least first. -/
def pushU64 (b : ByteArray) (x : Nat) : ByteArray :=
  (List.range 8).foldl (fun b k => b.push (UInt8.ofNat (x >>> (8 * k)))) b

/-- The receiver's entry: a byte `0` and why there is no key; or a byte `1`, where the step's records
lie, and the key. The records, eight bytes a number: how many are added, read and opened, the first
word of the heads and of the lattice words (record `k` of the step has its head `headWords * k` and its
lattice words `latWords * k` on; the added ones come first, then the read ones), and the step back and
number each read one names. -/
@[export dww_slot_open_key]
def openKeyAnswer (limit before : UInt64) (b : ByteArray) : ByteArray :=
  match openKeyBytes limit.toNat before.toNat b with
  | .ok (s, k) =>
    let out := (ByteArray.emptyWithCapacity (k.size + 48 + 16 * s.reads)).push 1
    let out := [s.adds, s.reads, s.opens, headBase, latBase s].foldl pushU64 out
    s.picks.foldl (fun out p => pushU64 (pushU64 out p.1) p.2) out ++ k
  | .error e => ByteArray.empty.push 0 ++ e.toUTF8

end PanZk.Solana.BankOpen
