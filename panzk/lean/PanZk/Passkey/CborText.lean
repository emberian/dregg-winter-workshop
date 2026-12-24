-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tactics.StdAxioms

/-!
# What a CBOR item says, and what it says when some of its bytes and texts are hidden

A reader of definite-length CBOR (RFC 8949) with heads of one, two or three bytes, which is what an ISO/IEC 18013-5 security object
and its signed items are written with. Every string has its length before it, so nothing in a string can end it; what has to
hold is that the length is the string's.

The reader takes symbols, and so reads an item and a template alike: a byte, a hidden byte of a string (`any`), or a whole text with its
head, of a length that is hidden too (`text`). `read_fill`: whatever the hidden bytes and texts are, the filled item has the template's
tree with them in it.

`readItem` reads an ISO 18013-5 `IssuerSignedItemBytes`: tag 24 around a byte string of 24 to 255 bytes that is itself an item.
-/

namespace PanZk.Passkey.CborText

set_option autoImplicit false

inductive Sym where
  | byte (c : UInt8)
  /-- Byte `j` of the hidden bytes `i`. -/
  | any (i j : Nat)
  /-- The hidden text `i`, with its head. -/
  | text (i : Nat)
  deriving DecidableEq, Repr

/-- Whether a symbol stands for one byte. -/
def Sym.single : Sym → Bool
  | .text _ => false
  | _ => true

mutual
/-- A CBOR item. The bytes of strings are kept as they are; a map is its keys and values in turn. -/
inductive Tree where
  | uint (n : Nat)
  | nint (n : Nat)
  | bytes (l : List Sym)
  | text (l : List Sym)
  | arr (xs : Trees)
  | map (xs : Trees)
  | tag (n : Nat) (v : Tree)
  | simple (n : Nat)
inductive Trees where
  | nil
  | cons (v : Tree) (r : Trees)
end

/-- The major type and argument of a head. -/
def head : List Sym → Option (Nat × Nat × List Sym)
  | .byte b :: r =>
    if b.toNat % 32 < 24 then some (b.toNat / 32, b.toNat % 32, r)
    else if b.toNat % 32 = 24 then
      match r with
      | .byte x :: r => some (b.toNat / 32, x.toNat, r)
      | _ => none
    else if b.toNat % 32 = 25 then
      match r with
      | .byte x :: .byte y :: r => some (b.toNat / 32, x.toNat * 256 + y.toNat, r)
      | _ => none
    else none
  | _ => none

/-- `n` bytes. -/
def split : Nat → List Sym → Option (List Sym × List Sym)
  | 0, l => some ([], l)
  | n + 1, x :: l => if x.single then (split n l).map fun p => (x :: p.1, p.2) else none
  | _ + 1, [] => none

mutual
/-- One item, and what follows it. The first number is fuel. -/
def item : Nat → List Sym → Option (Tree × List Sym)
  | 0, _ => none
  | n + 1, s =>
    match s with
    | .text i :: r => some (.text [.text i], r)
    | s => (head s).bind fun h =>
      match h.1 with
      | 0 => some (.uint h.2.1, h.2.2)
      | 1 => some (.nint h.2.1, h.2.2)
      | 2 => (split h.2.1 h.2.2).map fun p => (.bytes p.1, p.2)
      | 3 => (split h.2.1 h.2.2).map fun p => (.text p.1, p.2)
      | 4 => (items n h.2.1 h.2.2).map fun p => (.arr p.1, p.2)
      | 5 => (items n (2 * h.2.1) h.2.2).map fun p => (.map p.1, p.2)
      | 6 => (item n h.2.2).map fun p => (.tag h.2.1 p.1, p.2)
      | _ => some (.simple h.2.1, h.2.2)
/-- `k` items. -/
def items : Nat → Nat → List Sym → Option (Trees × List Sym)
  | _, 0, s => some (.nil, s)
  | 0, _ + 1, _ => none
  | n + 1, k + 1, s => (item n s).bind fun v => (items n k v.2).map fun p => (.cons v.1 p.1, p.2)
end

/-- **What an item says**: the tree of all its bytes. -/
def read (s : List Sym) : Option Tree :=
  (item (s.length + 1) s).bind fun v => if v.2 = [] then some v.1 else none

/-! ## Filling -/

/-- The hidden bytes and texts. -/
abbrev Fill := Nat → List UInt8

def bytes (l : List UInt8) : List Sym := l.map .byte

/-- The head of a text of `n < 256` bytes, in shortest form. -/
def textHead (n : Nat) : List UInt8 := if n < 24 then [UInt8.ofNat (96 + n)] else [0x78, UInt8.ofNat n]

/-- What a symbol is written as. -/
def Sym.wire (σ : Fill) : Sym → List UInt8
  | .byte c => [c]
  | .any i j => [(σ i).getD j 0]
  | .text i => textHead (σ i).length ++ σ i

/-- The bytes of a filled template. -/
def wire (σ : Fill) (s : List Sym) : List UInt8 := s.flatMap (Sym.wire σ)

/-- What a symbol says inside a string: a text without its head. -/
def Sym.fill (σ : Fill) : Sym → List Sym
  | .text i => bytes (σ i)
  | x => bytes (x.wire σ)

def fill (σ : Fill) (s : List Sym) : List Sym := s.flatMap (Sym.fill σ)

mutual
def Tree.fill (σ : Fill) : Tree → Tree
  | .uint n => .uint n
  | .nint n => .nint n
  | .bytes l => .bytes (CborText.fill σ l)
  | .text l => .text (CborText.fill σ l)
  | .arr xs => .arr (xs.fill σ)
  | .map xs => .map (xs.fill σ)
  | .tag n v => .tag n (v.fill σ)
  | .simple n => .simple n
def Trees.fill (σ : Fill) : Trees → Trees
  | .nil => .nil
  | .cons v r => .cons (v.fill σ) (r.fill σ)
end

/-- The hidden texts are short enough for their heads. -/
def Good (σ : Fill) (s : List Sym) : Prop := ∀ i, Sym.text i ∈ s → (σ i).length < 256

def wires (σ : Fill) (s : List Sym) : List Sym := bytes (wire σ s)

theorem wires_cons (σ : Fill) (x : Sym) (s : List Sym) : wires σ (x :: s) = bytes (x.wire σ) ++ wires σ s := by
  simp [wires, wire, bytes]

theorem head_fill (σ : Fill) (s : List Sym) (h : Nat × Nat × List Sym) (hh : head s = some h) :
    head (wires σ s) = some (h.1, h.2.1, wires σ h.2.2) ∧ ∃ pre, s = pre ++ h.2.2 := by
  cases s with
  | nil => simp [head] at hh
  | cons x r =>
    cases x with
    | any i j => simp [head] at hh
    | text i => simp [head] at hh
    | byte b =>
      rw [wires_cons]
      simp only [head, Sym.wire, bytes, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at hh ⊢
      by_cases h1 : b.toNat % 32 < 24
      · simp only [h1, ↓reduceIte, Option.some.injEq] at hh ⊢
        subst hh; exact ⟨rfl, [.byte b], rfl⟩
      simp only [h1, ↓reduceIte] at hh ⊢
      by_cases h2 : b.toNat % 32 = 24
      · simp only [h2, ↓reduceIte] at hh ⊢
        cases r with
        | nil => simp at hh
        | cons y r =>
          cases y <;> simp only [reduceCtorEq, Option.some.injEq] at hh
          subst hh
          rw [wires_cons]
          exact ⟨rfl, [.byte b, .byte _], rfl⟩
      simp only [h2, ↓reduceIte] at hh ⊢
      by_cases h3 : b.toNat % 32 = 25
      · simp only [h3, ↓reduceIte] at hh ⊢
        cases r with
        | nil => simp at hh
        | cons y r =>
          cases y <;> try simp at hh
          cases r with
          | nil => simp at hh
          | cons z r =>
            cases z <;> simp only [reduceCtorEq, Option.some.injEq] at hh
            subst hh
            rw [wires_cons, wires_cons]
            exact ⟨rfl, [.byte b, .byte _, .byte _], rfl⟩
      · simp [h3] at hh

theorem split_fill (σ : Fill) : ∀ (n : Nat) (s : List Sym) (p : List Sym × List Sym), split n s = some p →
    split n (wires σ s) = some (fill σ p.1, wires σ p.2) ∧ ∃ pre, s = pre ++ p.2
  | 0, s, p, h => by
    simp only [split, Option.some.injEq] at h
    subst h; exact ⟨by simp [split, fill], [], rfl⟩
  | n + 1, [], p, h => by simp [split] at h
  | n + 1, x :: s, p, h => by
    simp only [split] at h
    cases hx : x.single with
    | false => simp [hx] at h
    | true =>
      simp only [hx, ↓reduceIte] at h
      cases hs : split n s with
      | none => simp [hs] at h
      | some q =>
        simp only [hs, Option.map_some, Option.some.injEq] at h
        subst h
        obtain ⟨ih, pre, hpre⟩ := split_fill σ n s q hs
        have one : ∃ c, x.wire σ = [c] ∧ x.fill σ = [.byte c] := by
          cases x with
          | byte c => exact ⟨c, rfl, rfl⟩
          | any i j => exact ⟨_, rfl, rfl⟩
          | text i => simp [Sym.single] at hx
        obtain ⟨c, h1, h2⟩ := one
        refine ⟨?_, x :: pre, by rw [hpre]; rfl⟩
        rw [wires_cons, h1]
        simp only [bytes, List.map_cons, List.map_nil, List.cons_append, List.nil_append, split, Sym.single, ↓reduceIte, ih,
          Option.map_some]
        simp [fill, h2]

theorem split_bytes : ∀ (v : List UInt8) (r : List Sym), split v.length (bytes v ++ r) = some (bytes v, r)
  | [], r => rfl
  | c :: v, r => by
    have ih := split_bytes v r
    simp only [bytes] at ih
    simp [bytes, split, Sym.single, ih]

/-- A text with its head is read as the text. -/
theorem item_text (n : Nat) (v : List UInt8) (hv : v.length < 256) (r : List Sym) :
    item (n + 1) (bytes (textHead v.length ++ v) ++ r) = some (.text (bytes v), r) := by
  unfold textHead
  by_cases h : v.length < 24
  · have e : (UInt8.ofNat (96 + v.length)).toNat = 96 + v.length := by rw [UInt8.toNat_ofNat']; omega
    simp only [h, ↓reduceIte, bytes, List.map_cons, List.cons_append, List.nil_append]
    simp only [item, head, e, show (96 + v.length) % 32 = v.length by omega, show (96 + v.length) / 32 = 3 by omega, h, ↓reduceIte,
      Option.bind_some]
    have := split_bytes v r
    simp only [bytes] at this
    rw [this]; rfl
  · have e : (UInt8.ofNat v.length).toNat = v.length := by rw [UInt8.toNat_ofNat']; omega
    have e2 : (0x78 : UInt8).toNat = 120 := rfl
    simp only [h, ↓reduceIte, bytes, List.map_cons, List.cons_append, List.nil_append]
    simp only [item, head, e2, e, show ¬ 120 % 32 < 24 by decide, show 120 % 32 = 24 by decide, show 120 / 32 = 3 by decide, ↓reduceIte,
      Option.bind_some]
    have := split_bytes v r
    simp only [bytes] at this
    rw [this]; rfl

theorem item_head (n : Nat) (s : List Sym) (hs : ¬ ∃ i r, s = .text i :: r) :
    item (n + 1) s = (head s).bind fun h =>
      match h.1 with
      | 0 => some (.uint h.2.1, h.2.2)
      | 1 => some (.nint h.2.1, h.2.2)
      | 2 => (split h.2.1 h.2.2).map fun p => (.bytes p.1, p.2)
      | 3 => (split h.2.1 h.2.2).map fun p => (.text p.1, p.2)
      | 4 => (items n h.2.1 h.2.2).map fun p => (.arr p.1, p.2)
      | 5 => (items n (2 * h.2.1) h.2.2).map fun p => (.map p.1, p.2)
      | 6 => (item n h.2.2).map fun p => (.tag h.2.1 p.1, p.2)
      | _ => some (.simple h.2.1, h.2.2) := by
  rw [item]
  intro i r hr
  exact hs ⟨i, r, hr⟩

theorem Good.suffix {σ : Fill} {pre s : List Sym} (h : Good σ (pre ++ s)) : Good σ s :=
  fun i hi => h i (List.mem_append_right _ hi)

theorem item_fill (σ : Fill) : ∀ (n : Nat),
    (∀ s v, Good σ s → item n s = some v →
      item n (wires σ s) = some (v.1.fill σ, wires σ v.2) ∧ ∃ pre, s = pre ++ v.2) ∧
    (∀ k s v, Good σ s → items n k s = some v →
      items n k (wires σ s) = some (v.1.fill σ, wires σ v.2) ∧ ∃ pre, s = pre ++ v.2)
  | 0 => by
    refine ⟨fun s v _ h => by simp [item] at h, fun k s v _ h => ?_⟩
    cases k with
    | zero => simp only [items, Option.some.injEq] at h ⊢; subst h; exact ⟨rfl, [], rfl⟩
    | succ k => simp [items] at h
  | n + 1 => by
    obtain ⟨ih1, ih2⟩ := item_fill σ n
    refine ⟨fun s v hg h => ?_, fun k s v hg h => ?_⟩
    · by_cases ht : ∃ i r, s = .text i :: r
      · obtain ⟨i, r, rfl⟩ := ht
        simp only [item, Option.some.injEq] at h
        subst h
        refine ⟨?_, [.text i], rfl⟩
        rw [wires_cons]
        show item (n + 1) (bytes (textHead (σ i).length ++ σ i) ++ wires σ r) = _
        rw [item_text n _ (hg i List.mem_cons_self)]
        simp [Tree.fill, fill, Sym.fill]
      · rw [item_head n s ht] at h
        cases hh : head s with
        | none => simp [hh] at h
        | some a =>
          simp only [hh, Option.bind_some] at h
          obtain ⟨hw, pre, hpre⟩ := head_fill σ s a hh
          have hg' : Good σ a.2.2 := by rw [hpre] at hg; exact hg.suffix
          have hnt : ¬ ∃ i r, wires σ s = .text i :: r := by
            rintro ⟨i, r, e⟩
            have : Sym.text i ∈ wires σ s := by rw [e]; exact List.mem_cons_self
            simp [wires, bytes] at this
          rw [item_head n _ hnt, hw]
          simp only [Option.bind_some]
          split at h
          · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, pre, hpre⟩
          · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, pre, hpre⟩
          · cases hs : split a.2.1 a.2.2 with
            | none => simp [hs] at h
            | some p =>
              simp only [hs, Option.map_some, Option.some.injEq] at h; subst h
              obtain ⟨h1, q, hq⟩ := split_fill σ _ _ p hs
              simp only [h1, Option.map_some]
              exact ⟨rfl, pre ++ q, by rw [hpre, List.append_assoc, ← hq]⟩
          · cases hs : split a.2.1 a.2.2 with
            | none => simp [hs] at h
            | some p =>
              simp only [hs, Option.map_some, Option.some.injEq] at h; subst h
              obtain ⟨h1, q, hq⟩ := split_fill σ _ _ p hs
              simp only [h1, Option.map_some]
              exact ⟨rfl, pre ++ q, by rw [hpre, List.append_assoc, ← hq]⟩
          · cases hs : items n a.2.1 a.2.2 with
            | none => simp [hs] at h
            | some p =>
              simp only [hs, Option.map_some, Option.some.injEq] at h; subst h
              obtain ⟨h1, q, hq⟩ := ih2 _ _ p hg' hs
              simp only [h1, Option.map_some]
              exact ⟨rfl, pre ++ q, by rw [hpre, List.append_assoc, ← hq]⟩
          · cases hs : items n (2 * a.2.1) a.2.2 with
            | none => simp [hs] at h
            | some p =>
              simp only [hs, Option.map_some, Option.some.injEq] at h; subst h
              obtain ⟨h1, q, hq⟩ := ih2 _ _ p hg' hs
              simp only [h1, Option.map_some]
              exact ⟨rfl, pre ++ q, by rw [hpre, List.append_assoc, ← hq]⟩
          · cases hs : item n a.2.2 with
            | none => simp [hs] at h
            | some p =>
              simp only [hs, Option.map_some, Option.some.injEq] at h; subst h
              obtain ⟨h1, q, hq⟩ := ih1 _ p hg' hs
              simp only [h1, Option.map_some]
              exact ⟨rfl, pre ++ q, by rw [hpre, List.append_assoc, ← hq]⟩
          · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, pre, hpre⟩
    · cases k with
      | zero => simp only [items, Option.some.injEq] at h ⊢; subst h; exact ⟨rfl, [], rfl⟩
      | succ k =>
        simp only [items] at h ⊢
        cases hv : item n s with
        | none => simp [hv] at h
        | some a =>
          simp only [hv, Option.bind_some] at h
          obtain ⟨h1, pre, hpre⟩ := ih1 s a hg hv
          have hg' : Good σ a.2 := by rw [hpre] at hg; exact hg.suffix
          cases hs : items n k a.2 with
          | none => simp [hs] at h
          | some p =>
            simp only [hs, Option.map_some, Option.some.injEq] at h; subst h
            obtain ⟨h2, q, hq⟩ := ih2 _ _ p hg' hs
            simp only [h1, Option.bind_some, h2, Option.map_some]
            exact ⟨rfl, pre ++ q, by rw [hpre, List.append_assoc, ← hq]⟩

/-- More fuel changes nothing. -/
theorem item_more : ∀ (n : Nat),
    (∀ s v, item n s = some v → item (n + 1) s = some v) ∧ (∀ k s v, items n k s = some v → items (n + 1) k s = some v)
  | 0 => by
    refine ⟨fun s v h => by simp [item] at h, fun k s v h => ?_⟩
    cases k with
    | zero => simpa [items] using h
    | succ k => simp [items] at h
  | n + 1 => by
    obtain ⟨ih1, ih2⟩ := item_more n
    refine ⟨fun s v h => ?_, fun k s v h => ?_⟩
    · by_cases ht : ∃ i r, s = .text i :: r
      · obtain ⟨i, r, rfl⟩ := ht
        simpa only [item] using h
      · rw [item_head _ s ht] at h ⊢
        cases hh : head s with
        | none => simp [hh] at h
        | some a =>
          simp only [hh, Option.bind_some] at h ⊢
          split at h
          · exact h
          · exact h
          · exact h
          · exact h
          · cases hs : items n a.2.1 a.2.2 with
            | none => simp [hs] at h
            | some p => rw [ih2 _ _ p hs]; rwa [hs] at h
          · cases hs : items n (2 * a.2.1) a.2.2 with
            | none => simp [hs] at h
            | some p => rw [ih2 _ _ p hs]; rwa [hs] at h
          · cases hs : item n a.2.2 with
            | none => simp [hs] at h
            | some p => rw [ih1 _ p hs]; rwa [hs] at h
          · exact h
    · cases k with
      | zero => simpa [items] using h
      | succ k =>
        simp only [items] at h ⊢
        cases hv : item n s with
        | none => simp [hv] at h
        | some a =>
          rw [ih1 s a hv]
          simp only [hv, Option.bind_some] at h ⊢
          cases hs : items n k a.2 with
          | none => simp [hs] at h
          | some p => rw [ih2 _ _ p hs]; rwa [hs] at h

theorem item_le {n m : Nat} (hnm : n ≤ m) (s : List Sym) (v : Tree × List Sym) (h : item n s = some v) : item m s = some v := by
  induction m with
  | zero => rwa [show n = 0 by omega] at h
  | succ m ih =>
    by_cases he : n = m + 1
    · rwa [he] at h
    · exact (item_more m).1 s v (ih (by omega))

theorem length_wires (σ : Fill) (s : List Sym) : s.length ≤ (wires σ s).length := by
  induction s with
  | nil => simp
  | cons x s ih =>
    have : 1 ≤ (x.wire σ).length := by
      cases x with
      | byte c => simp [Sym.wire]
      | any i j => simp [Sym.wire]
      | text i => simp only [Sym.wire, textHead, List.length_append]; by_cases h : (σ i).length < 24 <;> simp [h] <;> omega
    rw [wires_cons]; simp only [List.length_cons, List.length_append, bytes, List.length_map]; omega

/-- **A filled template says what the template says, with its holes filled.** -/
theorem read_fill (σ : Fill) (s : List Sym) (t : Tree) (hg : Good σ s) (h : read s = some t) :
    read (bytes (wire σ s)) = some (t.fill σ) := by
  unfold read at h ⊢
  cases hv : item (s.length + 1) s with
  | none => simp [hv] at h
  | some v =>
    simp only [hv, Option.bind_some] at h
    by_cases h2 : v.2 = []
    · simp only [h2, ↓reduceIte, Option.some.injEq] at h
      obtain ⟨h1, -⟩ := (item_fill σ _).1 s v hg hv
      have h3 := item_le (Nat.succ_le_succ (length_wires σ s)) _ _ h1
      show (item ((wires σ s).length + 1) (wires σ s)).bind _ = _
      rw [show (wires σ s).length + 1 = Nat.succ (wires σ s).length from rfl, h3]
      simp [h2, h, wires, wire, bytes]
    · simp [h2] at h

/-- **What a signed item says**: `D8 18 58 n`, then `n` bytes that are an item. -/
def readItem : List UInt8 → Option Tree
  | a :: b :: c :: n :: r => if a = 0xD8 ∧ b = 0x18 ∧ c = 0x58 ∧ n.toNat = r.length then read (bytes r) else none
  | _ => none

#assert_std_axioms read_fill

end PanZk.Passkey.CborText
