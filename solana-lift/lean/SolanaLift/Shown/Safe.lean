-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Bounds
import SolanaLift.Shown.Layout

/-!
# Where a handler writes, read off its text

The handlers that carry a message out are too long to be run on symbols. Where they write can be read off their text: `Stm.safe` goes over it once, with what is known of a few words of the heap at every
moment (`Slots`: the account's place, places in its head, how far a block of the hash is), and holds when each store is to the heap, to the account's head behind its name, or into the memory behind the
head right after a test that the place is there (`into`, `intoBy`). A word that is known is written only with a value that keeps it so.

`safe_ok`: a run of such a text, with whatever functions it calls that are such texts too, changes the heap and that account's data and nothing else, and leaves the account's name.
-/

namespace SolanaLift.Shown
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit

set_option autoImplicit false

/-! ## What is known of a word -/

/-- A number between two; a place so far into the account; or such a place, or a small number, as a pointer is that may be none. -/
inductive Ab where
  | num (lo hi : Nat)
  | acc (lo hi : Nat)
  | opt (lo hi : Nat)
  deriving DecidableEq, Repr, Inhabited

def Ab.top : Ab := .num 0 (2 ^ 64 - 1)

/-- `C` is where the account's header is. -/
def Is (C : Nat) (v : UInt64) : Ab → Prop
  | .num lo hi => lo ≤ v.toNat ∧ v.toNat ≤ hi
  | .acc lo hi => ∃ x, lo ≤ x ∧ x ≤ hi ∧ v.toNat = C + x
  | .opt lo hi => v.toNat ≤ hi ∨ ∃ x, lo ≤ x ∧ x ≤ hi ∧ v.toNat = C + x

theorem Is.top (C : Nat) (v : UInt64) : Is C v .top := ⟨Nat.zero_le _, Nat.le_of_lt_succ v.toNat_lt⟩

def Ab.le : Ab → Ab → Bool
  | .num a b, .num c d => c ≤ a && b ≤ d
  | .num _ b, .opt _ d => b ≤ d
  | .acc a b, .acc c d | .acc a b, .opt c d | .opt a b, .opt c d => c ≤ a && b ≤ d
  | _, _ => false

theorem Is.mono {C : Nat} {v : UInt64} {a b : Ab} (h : Is C v a) (l : a.le b = true) : Is C v b := by
  cases a <;> cases b <;> simp only [Ab.le, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at l <;> simp only [Is] at h ⊢
  · omega
  · exact .inl (by omega)
  · obtain ⟨x, h⟩ := h; exact ⟨x, by omega⟩
  · obtain ⟨x, h⟩ := h; exact .inr ⟨x, by omega⟩
  · rcases h with h | ⟨x, h⟩
    · exact .inl (by omega)
    · exact .inr ⟨x, by omega⟩

/-- A sum. Places are below 2^40 and what is added to them below 2^32. -/
def Ab.plus : Ab → Ab → Ab
  | .num a b, .num c d => if b + d < 2 ^ 64 then .num (a + c) (b + d) else .top
  | .acc a b, .num c d | .num c d, .acc a b => if b + d < 2 ^ 32 then .acc (a + c) (b + d) else .top
  | .opt a b, .num c d | .num c d, .opt a b => if b + d < 2 ^ 32 then .opt (a + c) (b + d) else .top
  | _, _ => .top

theorem Is.plus {C : Nat} (hC : C < 2 ^ 40) {u v : UInt64} {a b : Ab} (h : Is C u a) (k : Is C v b) : Is C (u + v) (a.plus b) := by
  have eu := u.toNat_lt; have ev := v.toNat_lt
  have ad : (u + v).toNat = (u.toNat + v.toNat) % 2 ^ 64 := UInt64.toNat_add u v
  cases a <;> cases b <;> simp only [Ab.plus] <;> (try split) <;> (try exact Is.top _ _) <;> simp only [Is] at h k ⊢
  · omega
  · obtain ⟨x, k⟩ := k; exact ⟨x + u.toNat, by omega⟩
  · rcases k with k | ⟨x, k⟩
    · exact .inl (by omega)
    · exact .inr ⟨x + u.toNat, by omega⟩
  · obtain ⟨x, h⟩ := h; exact ⟨x + v.toNat, by omega⟩
  · rcases h with h | ⟨x, h⟩
    · exact .inl (by omega)
    · exact .inr ⟨x + v.toNat, by omega⟩

/-- The words of the heap of which something is known all the while: where each is, and what. -/
abbrev Slots := List (Nat × Ab)
def Slots.at_ (T : Slots) (p : UInt64) : Option Ab := (T.find? fun x => decide (UInt64.ofNat x.1 = p)).map (·.2)

/-- A word at a constant address, and which. -/
def addr? (w : MemWidth) (a : E) (o : Nat) : Option UInt64 := match w, a, o with
  | .b8, .lit p, 0 => some p
  | _, _, _ => none

theorem addr?_some {w : MemWidth} {a : E} {o : Nat} {p : UInt64} (h : addr? w a o = some p) : w = .b8 ∧ a = .lit p ∧ o = 0 := by
  unfold addr? at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl⟩
  · cases h

def _root_.SolanaLift.Vault.E.ab (T : Slots) : E → Ab
  | .lit v => .num v.toNat v.toNat
  | .ld w a o => match addr? w a o with
    | some p => (T.at_ p).getD .top
    | none => .num 0 (topOf w)
  | .bin op a b => match op, b with
    | .add, b => (a.ab T).plus (b.ab T)
    | .and, .lit m => .num 0 m.toNat
    | .lsh, .lit s => match a.ab T with
      | .num lo hi => if s.toNat < 64 ∧ hi * 2 ^ s.toNat < 2 ^ 64 then .num (lo * 2 ^ s.toNat) (hi * 2 ^ s.toNat) else .top
      | _ => .top
    | .mul, b => match a.ab T, b.ab T with
      | .num a b, .num c d => if b * d < 2 ^ 64 then .num (a * c) (b * d) else .top
      | _, _ => .top
    | _, _ => .top

/-! ## The state that there is all the while -/

/-- Where the scratch of handlers begins: before it are the words that the walk of the accounts leaves. -/
def scratch : Nat := heap + 288
def heapEnd : Nat := heap + 32768
/-- The word that says which instruction it is (`tagAt`): no handler writes it. -/
def kindAt : Nat := heap + 1176

/-- The account's header is at `C`, it has `len` bytes, and each known word is what it is said to be. -/
structure Known_ (T : Slots) (C len : Nat) (g : GuestMem) : Prop where
  flat : Flat g
  slots : ∀ x ∈ T, ∃ v, wd g x.1 = some v ∧ Is C v x.2
  size : wd g (C + aLen) = some (.ofNat len)

/-- The account is in the input, and has a head of `head` bytes at least. -/
structure Placed (C len head : Nat) : Prop where
  low : input ≤ C
  high : C + aData + len + growth < 2 ^ 40
  long : head ≤ len
  most : len ≤ maxLen

/-- What a run may write: nothing that is mapped, the scratch but for the word that says which instruction it is, and the account's data from its byte `low` on. -/
def owns (C len low : Nat) : List (Nat × Nat) := [(0, 2 ^ 32), (scratch, kindAt - scratch), (kindAt + 8, heapEnd - (kindAt + 8)), (C + aData + low, len - low)]

section
variable {T : Slots} {C len head low : Nat} {g g' : GuestMem}

theorem Slots.at_ok (K : Known_ T C len g) {p : UInt64} {a : Ab} (h : T.at_ p = some a) : ∃ v, g.load .b8 p = some v ∧ Is C v a := by
  unfold Slots.at_ at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨x, hx, rfl⟩ := h
  have e : UInt64.ofNat x.1 = p := by simpa using List.find?_some hx
  obtain ⟨v, hv, is⟩ := K.slots x (List.mem_of_find?_eq_some hx)
  exact ⟨v, by rw [← e]; exact hv, is⟩

/-- **What an expression is said to be, it is.** -/
theorem ab_ok (K : Known_ T C len g) (hC : C < 2 ^ 40) : ∀ (e : E) {v : UInt64}, e.val g = some v → Is C v (e.ab T)
  | .lit x, v, h => by cases h; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | .ld w a o, v, h => by
    simp only [E.val, Option.bind_eq_some_iff] at h
    obtain ⟨p, hp, h⟩ := h
    have wide : Is C v (.num 0 (topOf w)) := ⟨Nat.zero_le _, by rw [(load_some K.flat h).2]; exact wordOf_most _ _ _⟩
    simp only [E.ab]
    cases e : addr? w a o with
    | none => exact wide
    | some q =>
      obtain ⟨rfl, rfl, rfl⟩ := addr?_some e
      cases hp
      dsimp only
      cases e : T.at_ p with
      | none => exact Is.top _ _
      | some x =>
        obtain ⟨u, hu, is⟩ := Slots.at_ok K e
        rw [show p + off (.ofNat 0) = p from by rw [off_nat (by decide)]; simp] at h
        rw [hu] at h; cases h; exact is
  | .bin op a b, v, h => by
    obtain ⟨x, y, hx, hy, rfl⟩ := E.bin_some h
    have ia := ab_ok K hC a hx
    have ib := ab_ok K hC b hy
    cases op with
    | add => simp only [E.ab]; exact ia.plus hC ib
    | and =>
      cases b with
      | lit m =>
        cases hy
        exact ⟨Nat.zero_le _, by show (x &&& y).toNat ≤ _; rw [UInt64.toNat_and]; exact Nat.and_le_right⟩
      | _ => exact Is.top _ _
    | lsh =>
      cases b with
      | lit s =>
        cases hy
        simp only [E.ab]
        cases e : a.ab T with
        | num lo hi =>
          dsimp only
          split
          · rename_i c
            rw [e] at ia
            simp only [Is] at ia ⊢
            have : (Bop.lsh.val x y).toNat = x.toNat * 2 ^ y.toNat := by
              show (x <<< (y &&& 63)).toNat = _
              rw [UInt64.toNat_shiftLeft, and63, Nat.shiftLeft_eq, Nat.mod_eq_of_lt c.1]
              exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ ia.2) c.2)
            rw [this]
            exact ⟨Nat.mul_le_mul_right _ ia.1, Nat.mul_le_mul_right _ ia.2⟩
          · exact Is.top _ _
        | _ => exact Is.top _ _
      | _ => exact Is.top _ _
    | mul =>
      simp only [E.ab]
      split
      · rename_i a' b' c' d' e1 e2
        split
        · rename_i c
          rw [e1] at ia; rw [e2] at ib
          simp only [Is] at ia ib ⊢
          have le := Nat.mul_le_mul ia.2 ib.2
          have : (Bop.mul.val x y).toNat = x.toNat * y.toNat := by
            show (x * y).toNat = _
            rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by omega)
          rw [this]
          exact ⟨Nat.mul_le_mul ia.1 ib.1, le⟩
        · exact Is.top _ _
      · exact Is.top _ _
    | _ => cases b <;> exact Is.top _ _

/-! ## Where a store may be -/

/-- `n` bytes at the place and `o` are in what a run may write, and none of them is of a word that is known. -/
def Ab.fine (T : Slots) (head low : Nat) (a : Ab) (o n : Nat) : Bool := match a with
  | .num lo hi => decide (hi + o + n ≤ 2 ^ 32) || (decide (scratch ≤ lo + o ∧ hi + o + n ≤ heapEnd ∧ (hi + o + n ≤ kindAt ∨ kindAt + 8 ≤ lo + o)) && T.all fun x => decide (x.1 + 8 ≤ lo + o ∨ hi + o + n ≤ x.1))
  | .acc lo hi => decide (aData + low ≤ lo + o ∧ hi + o + n ≤ aData + head)
  | .opt lo hi => decide (hi + o + n ≤ 2 ^ 32 ∧ aData + low ≤ lo + o ∧ hi + o + n ≤ aData + head)

/-- The known words are in the scratch, and none is the one that is not written. -/
def Slots.good (T : Slots) : Bool := T.all fun x => decide (scratch ≤ x.1 ∧ x.1 + 8 ≤ heapEnd ∧ (x.1 + 8 ≤ kindAt ∨ kindAt + 8 ≤ x.1))

/-- After writes to some places that are in what may be written, none of a known word, all is as before. -/
theorem kept_by (hT : T.good = true) (P : Placed C len head) (K : Known_ T C len g) {W : List (Nat × Nat)} (k : Keeps W g g')
    (w : ∀ x ∈ W, (∃ y ∈ owns C len low, y.1 ≤ x.1 ∧ x.1 + x.2 ≤ y.1 + y.2) ∧ ∀ t ∈ T, t.1 + 8 ≤ x.1 ∨ x.1 + x.2 ≤ t.1) : Known_ T C len g' ∧ Keeps (owns C len low) g g' := by
  have l := P.low; have h := P.high
  have ei : input = 0x400000000 := rfl
  have eh : heapEnd = 0x300008000 := rfl
  have es : scratch = 0x300000120 := rfl
  have ek : kindAt = 0x300000498 := rfl
  have ed : aData = 88 := rfl
  have el : aLen = 80 := rfl
  refine ⟨⟨k.flat, fun t ht => ?_, ?_⟩, k.widen fun x hx => (w x hx).1⟩
  · obtain ⟨v, hv, is⟩ := K.slots t ht
    have := of_decide_eq_true (List.all_eq_true.mp hT t ht)
    refine ⟨v, (k.wd K.flat (by omega) fun x hx => ?_).trans hv, is⟩
    have := (w x hx).2 t ht; omega
  · refine (k.wd K.flat (by omega) fun x hx => ?_).trans K.size
    obtain ⟨y, hy, a, b⟩ := (w x hx).1
    simp only [owns, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> dsimp only at a b <;> omega

/-- The bytes of one place. -/
theorem fine_ok (P : Placed C len head) {a : Ab} {o n : Nat} (ho : o < 32768) (f : a.fine T head low o n = true) {p : UInt64} (is : Is C p a) :
    (∃ y ∈ owns C len low, y.1 ≤ (p + off (.ofNat o)).toNat ∧ (p + off (.ofNat o)).toNat + n ≤ y.1 + y.2) ∧
      ∀ t ∈ T, t.1 + 8 ≤ (p + off (.ofNat o)).toNat ∨ (p + off (.ofNat o)).toNat + n ≤ t.1 ∨ (p + off (.ofNat o)).toNat + n ≤ 2 ^ 32 ∨ C ≤ (p + off (.ofNat o)).toNat := by
  have l := P.low; have h := P.high; have g_ := P.long
  have ei : input = 0x400000000 := rfl
  have eh : heapEnd = 0x300008000 := rfl
  have es : scratch = 0x300000120 := rfl
  have ek : kindAt = 0x300000498 := rfl
  have ed : aData = 88 := rfl
  have q : (p + off (.ofNat o)).toNat = (p.toNat + o) % 2 ^ 64 := by
    rw [off_nat ho, UInt64.toNat_add, lit_toNat (by omega)]
  have pt := p.toNat_lt
  cases a with
  | num lo hi =>
    simp only [Ab.fine, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at f
    simp only [Is] at is
    rcases f with f | ⟨f, t⟩
    · exact ⟨⟨(0, 2 ^ 32), by simp [owns], by dsimp only; omega⟩, fun _ _ => .inr (.inr (.inl (by omega)))⟩
    · refine ⟨?_, fun x hx => by have := t x hx; omega⟩
      rcases f.2.2 with c | c
      · exact ⟨(scratch, kindAt - scratch), by simp [owns], by dsimp only; omega⟩
      · exact ⟨(kindAt + 8, heapEnd - (kindAt + 8)), by simp [owns], by dsimp only; omega⟩
  | acc lo hi =>
    simp only [Ab.fine, decide_eq_true_eq] at f
    obtain ⟨x, is⟩ := is
    exact ⟨⟨(C + aData + low, len - low), by simp [owns], by dsimp only; omega⟩, fun _ _ => .inr (.inr (.inr (by omega)))⟩
  | opt lo hi =>
    simp only [Ab.fine, decide_eq_true_eq] at f
    rcases is with is | ⟨x, is⟩
    · exact ⟨⟨(0, 2 ^ 32), by simp [owns], by dsimp only; omega⟩, fun _ _ => .inr (.inr (.inl (by omega)))⟩
    · exact ⟨⟨(C + aData + low, len - low), by simp [owns], by dsimp only; omega⟩, fun _ _ => .inr (.inr (.inr (by omega)))⟩

/-- One write of `n` bytes at such a place. -/
theorem wrote (hT : T.good = true) (P : Placed C len head) (K : Known_ T C len g) {a : Ab} {o n : Nat} (ho : o < 32768) (f : a.fine T head low o n = true) {p : UInt64} (is : Is C p a)
    (k : Keeps [((p + off (.ofNat o)).toNat, n)] g g') : Known_ T C len g' ∧ Keeps (owns C len low) g g' := by
  obtain ⟨h1, h2⟩ := fine_ok P ho f is
  refine kept_by hT P K k fun x hx => ?_
  cases List.mem_singleton.1 hx
  refine ⟨h1, fun t ht => ?_⟩
  have := of_decide_eq_true (List.all_eq_true.mp hT t ht)
  have l := P.low
  have ei : input = 0x400000000 := rfl
  have eh : heapEnd = 0x300008000 := rfl
  have es : scratch = 0x300000120 := rfl
  have ek : kindAt = 0x300000498 := rfl
  rcases h2 t ht with h | h | h | h <;> dsimp only <;> omega

/-- The known word at this place, if it is one and no other has a byte of it. -/
def Slots.one (T : Slots) (p : UInt64) : Option (Nat × Ab) :=
  (T.find? fun x => decide (UInt64.ofNat x.1 = p)).bind fun x => if T.all fun t => decide (t = x ∨ t.1 + 8 ≤ x.1 ∨ x.1 + 8 ≤ t.1) then some x else none

/-- A known word is written with what it may be. -/
theorem slotted (hT : T.good = true) (P : Placed C len head) (K : Known_ T C len g) {p : UInt64} {x : Nat × Ab} (hp : T.one p = some x) {v : UInt64} {b : Ab} (is : Is C v b) (le : b.le x.2 = true)
    (s : g.store .b8 p v = some g') : Known_ T C len g' ∧ Keeps (owns C len low) g g' := by
  have l := P.low; have h := P.high
  have ei : input = 0x400000000 := rfl
  have eh : heapEnd = 0x300008000 := rfl
  have es : scratch = 0x300000120 := rfl
  have ek : kindAt = 0x300000498 := rfl
  have ed : aData = 88 := rfl
  have el : aLen = 80 := rfl
  have k := store_keeps K.flat s
  unfold Slots.one at hp
  simp only [Option.bind_eq_some_iff] at hp
  obtain ⟨y, hx, hp⟩ := hp
  split at hp
  · rename_i ap
    have hp := Option.some.inj hp
    subst hp
    have ex : UInt64.ofNat y.1 = p := by simpa using List.find?_some hx
    have mx := of_decide_eq_true (List.all_eq_true.mp hT y (List.mem_of_find?_eq_some hx))
    have pn : p.toNat = y.1 := by rw [← ex, lit_toNat (by omega)]
    refine ⟨⟨k.flat, fun t ht => ?_, ?_⟩, k.widen fun z hz => ?_⟩
    · have mt := of_decide_eq_true (List.all_eq_true.mp hT t ht)
      rcases of_decide_eq_true (List.all_eq_true.mp ap t ht) with e0 | e
      · rw [e0]; exact ⟨v, by show g'.load .b8 _ = _; rw [ex]; exact store_load K.flat s, is.mono le⟩
      · obtain ⟨u, hu, iu⟩ := K.slots t ht
        exact ⟨u, (k.wd K.flat (by omega) fun z hz => by cases List.mem_singleton.1 hz; dsimp only [size]; omega).trans hu, iu⟩
    · exact (k.wd K.flat (by omega) fun z hz => by cases List.mem_singleton.1 hz; dsimp only [size]; omega).trans K.size
    · cases List.mem_singleton.1 hz
      rcases mx.2.2 with c | c
      · exact ⟨(scratch, kindAt - scratch), by simp [owns], by dsimp only [size]; omega⟩
      · exact ⟨(kindAt + 8, heapEnd - (kindAt + 8)), by simp [owns], by dsimp only [size]; omega⟩
  · cases hp

/-! ## What the runtime writes -/

/-- The places that a function writes, with the most bytes of each, by its arguments. -/
def outsOf (T : Slots) (name : UInt32) (args : List E) : Option (List (E × Nat)) :=
  if name = Vault.sysMemset ∨ name = Vault.sysMemcpy ∨ name = sysMemmove then match args with
    | [d, _, n] => match n.ab T with | .num _ hi => some [(d, hi)] | _ => none
    | _ => none
  else if name = sysMemcmp then match args with | [_, _, _, o] => some [(o, 4)] | _ => none
  else if name = sysOnCurve_ then (if args.length = 3 then some [] else none)
  else (outArgs name).bind fun l => l.mapM fun (i, n) => (args[i]?).map (·, n)

/-! ## The text -/

/-- A test of `inside`: so many bytes at so far into the memory. -/
def guard? : Stm → Option (E × E)
  | .seq (.unless ⟨.le, n, l⟩ (.refuse _)) (.unless ⟨.le, off, .bin .sub l' n'⟩ (.refuse _)) => if l = memLen ∧ l' = memLen ∧ n' = n then some (off, n) else none
  | _ => none

/-- An expression that such a write leaves: it reads the heap before the input, and the account's head. -/
def _root_.SolanaLift.Vault.E.still (T : Slots) (head : Nat) : E → Bool
  | .lit _ => true
  | .ld w a o => a.still T head && decide (o < 32768) && (match a.ab T with
    | .num _ hi => decide (hi + o + size w ≤ input)
    | .acc _ hi => decide (hi + o + size w ≤ aData + head)
    | .opt _ hi => decide (hi + o + size w ≤ 2 ^ 32 ∧ hi + o + size w ≤ aData + head))
  | .bin _ a b => a.still T head && b.still T head

/-- Stores of no more than `n` bytes at `off` of the memory. -/
def _root_.SolanaLift.Vault.Stm.within (off : E) (n : Nat) : Stm → Bool
  | .skip => true
  | .st w a o _ => decide (a = mem + off) && decide (o + size w ≤ n ∧ o < 32768)
  | .seq a b => a.within off n && b.within off n
  | _ => false

/-- Instructions of `Stm.raw` after `r1` has the address `b`: it stays there, and each store is at an offset of it where that is fine. -/
def rawFine (T : Slots) (head low b : Nat) : List Insn → Bool
  | [] => true
  | .alu64Imm _ d _ :: l | .alu64Reg _ d _ :: l | .lddw d _ :: l | .ldx _ d _ _ :: l => decide (d ≠ r1) && rawFine T head low b l
  | .stx w d _ o :: l | .stImm w d o _ :: l => decide (d = r1 ∧ (off o).toNat < 32768) && (Ab.num b b).fine T head low (off o).toNat (size w) && rawFine T head low b l
  | _ => false

/-- **The text writes where it may.** `F` are the functions that are such texts themselves. -/
def _root_.SolanaLift.Vault.Stm.safe (T : Slots) (head low : Nat) (F : Nat → Bool) : Stm → Bool
  | .skip | .refuse _ => true
  | .st w a o v => match addr? w a o with
    | some p => match T.one p with
      | some x => (v.ab T).le x.2
      | none => (Ab.num p.toNat p.toNat).fine T head low 0 8
    | none => decide (o < 32768) && (a.ab T).fine T head low o (size w)
  | .sys name args => match outsOf T name args with
    | some l => l.all fun (e, n) => (e.ab T).fine T head low 0 n
    | none => false
  | .ask name args out => match outsOf T name args with
    | some l => (l.all fun (e, n) => (e.ab T).fine T head low 0 n) && (Ab.num out out).fine T head low 0 8
    | none => false
  | .seq a b => (decide (head = headLen ∧ low ≤ headLen ∧ T.at_ (.ofNat gClaims) = some (.acc 0 0)) && match guard? a with
      | some (off, n) => match b with
        | .sys name [d, _, m] => decide (name = Vault.sysMemset ∨ name = Vault.sysMemcpy ∨ name = sysMemmove) && decide (d = mem + off ∧ m = n)
        | b => match n with
          | .lit k => off.still T head && b.within off k.toNat
          | _ => false
      | none => false) || (a.safe T head low F && b.safe T head low F)
  | .unless _ s | .loop s _ => s.safe T head low F
  | .ite _ a b => a.safe T head low F && b.safe T head low F
  | .call f => F f
  | .raw (.lddw d b :: l) => decide (d = r1) && rawFine T head low b.toNat l
  | _ => false

/-! ## It is so -/

-- A number of the layout, here never computed.
attribute [local irreducible] headLen

theorem off0 (p : UInt64) : p + off (.ofNat 0) = p := by rw [off_nat (by decide)]; simp

/-- Bytes at places that are all fine. -/
theorem wrote_all (hT : T.good = true) (P : Placed C len head) (K : Known_ T C len g) {W : List (Nat × Nat)} (k : Keeps W g g')
    (w : ∀ x ∈ W, ∃ (a : Ab) (p : UInt64), a.fine T head low 0 x.2 = true ∧ Is C p a ∧ x.1 = p.toNat) : Known_ T C len g' ∧ Keeps (owns C len low) g g' := by
  refine kept_by hT P K k fun x hx => ?_
  obtain ⟨a, p, f, is, e⟩ := w x hx
  obtain ⟨h1, h2⟩ := fine_ok P (o := 0) (by decide) f is
  rw [off0, ← e] at h1 h2
  refine ⟨h1, fun t ht => ?_⟩
  have := of_decide_eq_true (List.all_eq_true.mp hT t ht)
  have l := P.low
  have ei : input = 0x400000000 := rfl
  have eh : heapEnd = 0x300008000 := rfl
  have es : scratch = 0x300000120 := rfl
  have ek : kindAt = 0x300000498 := rfl
  rcases h2 t ht with h | h | h | h <;> omega

theorem vals_at {g : GuestMem} : ∀ {es : List E} {vs : List UInt64}, vals g es = some vs → ∀ {i : Nat} {e : E}, es[i]? = some e → ∃ v, vs[i]? = some v ∧ e.val g = some v
  | [], _, _, _, _, h => by simp at h
  | e :: es, vs, h, i, e', hi => by
    simp only [vals, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, ws, hw, rfl⟩ := h
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; exact ⟨x, rfl, hx⟩
    | succ i => obtain ⟨v, a, b⟩ := vals_at hw (i := i) (by simpa using hi); exact ⟨v, by simpa using a, b⟩

theorem mapM_mem {α β : Type} {f : α → Option β} : ∀ {l : List α} {r : List β}, l.mapM f = some r → ∀ x ∈ l, ∃ y ∈ r, f x = some y
  | [], _, _, _, h => by cases h
  | a :: l, r, h, x, hx => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨b, List.mem_cons_self, hb⟩
    · obtain ⟨y, hy, e⟩ := mapM_mem hbs x hx
      exact ⟨y, List.mem_cons_of_mem _ hy, e⟩

theorem vals3 {g : GuestMem} {a b c : E} {vs : List UInt64} (h : vals g [a, b, c] = some vs) : ∃ x y z, a.val g = some x ∧ b.val g = some y ∧ c.val g = some z ∧ vs = [x, y, z] := by
  simp only [vals, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨x, hx, _, ⟨y, hy, _, ⟨z, hz, _, e, rfl⟩, rfl⟩, rfl⟩ := h
  cases e; exact ⟨x, y, z, hx, hy, hz, rfl⟩

/-- **A function of the runtime writes at the places that are read off its arguments.** -/
theorem outs_ok {S : Runtime} (N : Tidy' S) (hT : T.good = true) (P : Placed C len head) (K : Known_ T C len g) {name : UInt32} {args : List E} {l : List (E × Nat)} (h : outsOf T name args = some l)
    (f : (l.all fun (e, n) => (e.ab T).fine T head low 0 n) = true) {vs : List UInt64} (hv : vals g args = some vs) {r : UInt64} (hs : S name vs g = some (r, g')) :
    Known_ T C len g' ∧ Keeps (owns C len low) g g' := by
  have hC : C < 2 ^ 40 := by have := P.high; omega
  have one : ∀ {e : E} {n : Nat}, (e, n) ∈ l → ∀ {p : UInt64}, e.val g = some p → ∃ (a : Ab) (q : UInt64), a.fine T head low 0 n = true ∧ Is C q a ∧ p.toNat = q.toNat :=
by
    intro e n m p hp; exact ⟨_, p, List.all_eq_true.mp f _ m, ab_ok K hC _ hp, rfl⟩
  unfold outsOf at h
  split at h
  · rename_i nm
    split at h
    · rename_i d x n
      split at h
      · rename_i lo hi en
        cases h
        obtain ⟨p, y, m, hp, hy, hm, rfl⟩ := vals3 hv
        have im := ab_ok K hC n hm
        rw [en] at im
        have k : Keeps [(p.toNat, m.toNat)] g g' := by
          rcases nm with e | e | e
          · exact N.moves name p y m g r g' (.inl e) K.flat hs
          · exact N.moves name p y m g r g' (.inr e) K.flat hs
          · subst e; exact N.slides p y m g r g' K.flat hs
        refine wrote_all hT P K (k.widen (W' := [(p.toNat, hi)]) fun w hw => ?_) fun w hw => ?_
        · cases List.mem_singleton.1 hw; exact ⟨_, List.mem_singleton_self _, by dsimp only; have := im.2; omega⟩
        · cases List.mem_singleton.1 hw; exact one (List.mem_singleton_self _) hp
      · cases h
    · cases h
  · split at h
    · rename_i nm
      subst nm
      split at h
      · rename_i a b c o
        cases h
        obtain ⟨p, hp, ws, hw, rfl⟩ : ∃ p, a.val g = some p ∧ ∃ ws, vals g [b, c, o] = some ws ∧ p :: ws = vs := by
          simpa only [vals, Option.bind_eq_some_iff, Option.map_eq_some_iff] using hv
        obtain ⟨y, m, q, hy, hm, hq, rfl⟩ := vals3 hw
        refine wrote_all hT P K (N.compares p y m q g r g' K.flat hs) fun w hw => ?_
        cases List.mem_singleton.1 hw; exact one (List.mem_singleton_self _) hq
      · cases h
    · split at h
      · rename_i nm
        subst nm
        split at h
        · rename_i a3
          cases h
          have lv := (vals_length hv).trans a3
          obtain ⟨a, b, c, rfl⟩ : ∃ a b c, vs = [a, b, c] := by
            match vs, lv with
            | [a, b, c], _ => exact ⟨a, b, c, rfl⟩
          exact wrote_all hT P K (N.points a b c g r g' K.flat hs) fun w hw => by cases hw
        · cases h
      · simp only [Option.bind_eq_some_iff] at h
        obtain ⟨ps, hps, h⟩ := h
        refine wrote_all hT P K (N.tidy name vs ps g r g' K.flat hps hs) fun w hw => ?_
        obtain ⟨⟨i, n⟩, hi, rfl⟩ := List.mem_map.1 hw
        obtain ⟨⟨e, m⟩, hm, ei⟩ := mapM_mem h _ hi
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at ei
        obtain ⟨e', he, rfl, rfl⟩ := ei
        obtain ⟨v, hv1, hv2⟩ := vals_at hv he
        have := one hm hv2
        simpa only [List.getD_eq_getElem?_getD, hv1, Option.getD_some] using this

theorem sub_to {a : Nat} {v : UInt64} (ha : a < 2 ^ 64) (h : v.toNat ≤ a) : (UInt64.ofNat a - v).toNat = a - v.toNat := by
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [lit_toNat ha]; exact h)), lit_toNat ha]
theorem sub_nat {a b : Nat} (ha : a < 2 ^ 64) (h : b ≤ a) : UInt64.ofNat a - .ofNat b = .ofNat (a - b) := by
  apply UInt64.toNat_inj.mp
  rw [sub_to ha (by rw [lit_toNat (by omega)]; exact h), lit_toNat (by omega), lit_toNat (by omega)]

/-- What the tests of `inside` say. -/
theorem guard_ok {S : Runtime} {fs : List Stm} (P : Placed C len headLen) (K : Known_ T C len g) (gc : T.at_ (.ofNat gClaims) = some (.acc 0 0)) {a : Stm} {eo en : E} (h : guard? a = some (eo, en)) {n d : Nat}
    (r : a.eval S fs (n + 1) d g = .ok g') : g' = g ∧ ∃ vo vn, eo.val g = some vo ∧ en.val g = some vn ∧ headLen + vo.toNat + vn.toNat ≤ len ∧ (mem + eo).val g = some (.ofNat (C + aData + headLen + vo.toNat)) := by
  have hi := P.high; have ln := P.long
  have ec : claims.val g = some (.ofNat C) := by
    obtain ⟨v, hv, x, h1, h2, h3⟩ := Slots.at_ok K gc
    have : v = .ofNat C := UInt64.toNat_inj.mp (by rw [h3, lit_toNat (by omega)]; omega)
    subst this
    rw [show claims = at_ gClaims from rfl, at_val]; exact hv
  have el : memLen.val g = some (.ofNat (len - headLen)) := by
    have e1 : (w8 claims aLen).val g = some (.ofNat len) := by
      show (claims.val g).bind _ = _
      rw [ec, Option.bind_some, ofNat_off _ (by decide)]; exact K.size
    show ((w8 claims aLen).val g).bind _ = _
    rw [e1]
    show some (UInt64.ofNat len - UInt64.ofNat headLen) = _
    rw [sub_nat (by omega) ln]
  unfold guard? at h
  split at h
  · rename_i en' l r1 eo' l' n' r2
    split at h
    · rename_i c
      obtain ⟨rfl, rfl, rfl⟩ := c
      cases h
      obtain ⟨m, h1, h2⟩ := Res.bind_ok r
      obtain ⟨t1, rfl⟩ := must_ok (r := r1) (t := Kit.le en memLen) h1
      obtain ⟨t2, rfl⟩ := must_ok (r := r2) (t := Kit.le eo (memLen - en)) h2
      obtain ⟨vn, y, hn, hy, le1⟩ := le_held t1
      obtain ⟨vo, z, ho, hz, le2⟩ := le_held t2
      rw [el] at hy; cases hy
      have hz : some (UInt64.ofNat (len - headLen) - vn) = some z := by
        rw [← hz]; show _ = (memLen.val _).bind _; rw [el, Option.bind_some, hn]; rfl
      cases hz
      have big : len - headLen < 2 ^ 64 := by omega
      rw [lit_toNat big] at le1
      rw [sub_to big le1] at le2
      refine ⟨rfl, vo, vn, ho, hn, by omega, ?_⟩
      show ((mem).val _).bind _ = _
      have em : mem.val g' = some (.ofNat (C + (aData + headLen))) := by
        show (claims.val _).bind _ = _
        rw [ec, Option.bind_some, ← ofNat_add]; rfl
      rw [em, Option.bind_some, ho]
      show some (UInt64.ofNat (C + (aData + headLen)) + vo) = _
      congr 1
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, lit_toNat (by omega), lit_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    · cases h
  · cases h

/-- Such an expression is left by writes behind the head. -/
theorem still_ok (P : Placed C len head) (K : Known_ T C len g) {W : List (Nat × Nat)} (k : Keeps W g g') (hw : ∀ w ∈ W, C + aData + head ≤ w.1) : ∀ (e : E), e.still T head = true → e.val g' = e.val g
  | .lit _, _ => rfl
  | .bin op a b, h => by
    simp only [E.still, Bool.and_eq_true] at h
    simp only [E.val_bin, still_ok P K k hw a h.1, still_ok P K k hw b h.2]
  | .ld w a o, h => by
    simp only [E.still, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, ho⟩, h2⟩ := h
    simp only [E.val, still_ok P K k hw a h1]
    cases ea : a.val g with
    | none => rfl
    | some p =>
      have hC : C < 2 ^ 40 := by have := P.high; omega
      have is := ab_ok K hC a ea
      have lo := P.low; have hi := P.high
      have ei : input = 0x400000000 := rfl
      have pt := p.toNat_lt
      have q : (p + off (.ofNat o)).toNat = (p.toNat + o) % 2 ^ 64 := by rw [off_nat ho, UInt64.toNat_add, lit_toNat (by omega)]
      refine k.load K.flat fun w' hw' => ?_
      have := hw w' hw'
      left
      split at h2 <;> rename_i e <;> rw [e] at is <;> simp only [Is, decide_eq_true_eq] at is h2
      · omega
      · obtain ⟨x, is⟩ := is; omega
      · rcases is with is | ⟨x, is⟩ <;> omega

theorem within_ok {S : Runtime} {fs : List Stm} (hT : T.good = true) (P : Placed C len headLen) (hl : low ≤ headLen) {eo : E} (st : eo.still T headLen = true) {k : Nat} {vo : UInt64} (room : headLen + vo.toNat + k ≤ len) :
    ∀ (b : Stm), b.within eo k = true → ∀ {n d : Nat} {g g' : GuestMem}, Known_ T C len g → eo.val g = some vo → (mem + eo).val g = some (.ofNat (C + aData + headLen + vo.toNat)) →
      b.eval S fs (n + 1) d g = .ok g' → (Known_ T C len g' ∧ Keeps (owns C len low) g g') ∧ eo.val g' = some vo ∧ (mem + eo).val g' = some (.ofNat (C + aData + headLen + vo.toNat)) := by
  have lo := P.low; have hi := P.high
  have ei : input = 0x400000000 := rfl
  have eh : heapEnd = 0x300008000 := rfl
  intro b
  induction b with
  | skip => intro _ n d g g' K h1 h2 r; cases r; exact ⟨⟨K, .refl K.flat⟩, h1, h2⟩
  | seq a b iha ihb =>
    intro w n d g g' K h1 h2 r
    simp only [Stm.within, Bool.and_eq_true] at w
    obtain ⟨m, r1, r2⟩ := Res.bind_ok r
    obtain ⟨⟨K1, k1⟩, a1, a2⟩ := iha w.1 K h1 h2 r1
    obtain ⟨⟨K2, k2⟩, b1, b2⟩ := ihb w.2 K1 a1 a2 r2
    exact ⟨⟨K2, k1.trans k2⟩, b1, b2⟩
  | st w a o v =>
    intro h n d g g' K h1 h2 r
    simp only [Stm.within, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h, ho⟩ := h
    have r := Res.of_ok r
    simp only [h2, Option.bind_some, Option.bind_eq_some_iff] at r
    obtain ⟨x, -, r⟩ := r
    have k0 := store_keeps K.flat r
    rw [ofNat_off _ ho, lit_toNat (by omega)] at k0
    have far : ∀ z ∈ [(C + aData + headLen + vo.toNat + o, size w)], C + aData + headLen ≤ z.1 := fun z hz => by cases List.mem_singleton.1 hz; dsimp only; omega
    have res := kept_by (low := low) hT P K k0 fun x hx => by
      cases List.mem_singleton.1 hx
      refine ⟨⟨(C + aData + low, len - low), by simp [owns], by dsimp only; omega⟩, fun t ht => ?_⟩
      have := of_decide_eq_true (List.all_eq_true.mp hT t ht); dsimp only; omega
    have e1 := still_ok P K k0 far eo st
    refine ⟨res, e1.trans h1, ?_⟩
    -- The account's place is known still.
    have em : (mem + eo).val g' = (mem + eo).val g := by
      show (mem.val g').bind _ = (mem.val g).bind _
      rw [e1]
      congr 1
      show ((at_ gClaims).val g').bind _ = ((at_ gClaims).val g).bind _
      rw [at_val, at_val, k0.wd K.flat (by decide) fun x hx => by
        cases List.mem_singleton.1 hx
        have : gClaims + 8 ≤ input := by decide
        left; dsimp only; omega]
      simp only [lit, E.val]
    exact em.trans h2
  | _ => intro h; cases h

/-- Such a run of instructions. -/
theorem raw_ok (hT : T.good = true) (P : Placed C len head) {b : UInt64} : ∀ (l : List Insn), rawFine T head low b.toNat l = true → ∀ {R : Regs} {g : GuestMem} {x : Regs × GuestMem}, R r1 = b →
    Known_ T C len g → rawRun l (R, g) = some x → Known_ T C len x.2 ∧ Keeps (owns C len low) g x.2
  | [], _, _, _, _, _, K, h => by cases h; exact ⟨K, .refl K.flat⟩
  | i :: l, ok, R, g, x, e, K, h => by
    simp only [rawRun, Option.bind_eq_some_iff] at h
    obtain ⟨⟨R1, g1⟩, h1, h⟩ := h
    have reg : ∀ {d : Reg} {v : UInt64}, d ≠ r1 → (R.set d v) r1 = b := fun n => by simp [Regs.set, Ne.symm n, e]
    have stored : ∀ {w : MemWidth} {o : Int16} {v : UInt64} {g1 : GuestMem}, (off o).toNat < 32768 → (Ab.num b.toNat b.toNat).fine T head low (off o).toNat (size w) = true →
        g.store w (R r1 + off o) v = some g1 → Known_ T C len g1 ∧ Keeps (owns C len low) g g1 := fun {w o v g1} lt f s => by
      have eo : off (.ofNat (off o).toNat) = off o := by rw [off_nat lt]; exact UInt64.ofNat_toNat
      refine wrote hT P K lt f (p := b) ⟨Nat.le_refl _, Nat.le_refl _⟩ ?_
      rw [eo, ← e]; exact store_keeps K.flat s
    cases i <;> simp only [rawFine, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at ok <;> simp only [rawStep, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h1
    case alu64Imm => obtain ⟨v, -, rfl, rfl⟩ := h1; exact raw_ok hT P l ok.2 (reg ok.1) K h
    case alu64Reg => obtain ⟨v, -, rfl, rfl⟩ := h1; exact raw_ok hT P l ok.2 (reg ok.1) K h
    case lddw => obtain ⟨rfl, rfl⟩ := h1; exact raw_ok hT P l ok.2 (reg ok.1) K h
    case ldx => obtain ⟨v, -, rfl, rfl⟩ := h1; exact raw_ok hT P l ok.2 (reg ok.1) K h
    case stx =>
      obtain ⟨m, hs, rfl, rfl⟩ := h1
      obtain ⟨⟨⟨rfl, lt⟩, f⟩, ok⟩ := ok
      obtain ⟨K1, k1⟩ := stored lt f hs
      obtain ⟨K2, k2⟩ := raw_ok hT P l ok e K1 h
      exact ⟨K2, k1.trans k2⟩
    case stImm =>
      obtain ⟨m, hs, rfl, rfl⟩ := h1
      obtain ⟨⟨⟨rfl, lt⟩, f⟩, ok⟩ := ok
      obtain ⟨K1, k1⟩ := stored lt f hs
      obtain ⟨K2, k2⟩ := raw_ok hT P l ok e K1 h
      exact ⟨K2, k1.trans k2⟩

/-- **A run of such a text writes where it may**, whatever functions of its kind it calls. -/
theorem safe_ok {S : Runtime} {fs : List Stm} (N : Tidy' S) (hT : T.good = true) (P : Placed C len head) {F : Nat → Bool}
    (hF : ∀ f, F f = true → ∃ b, fs[f]? = some b ∧ (b.safe T head low F = true ∨
      ∀ n d g g', Known_ T C len g → b.eval S fs n d g = .ok g' → Known_ T C len g' ∧ Keeps (owns C len low) g g')) :
    ∀ (n d : Nat) (s : Stm), s.safe T head low F = true → ∀ {g g' : GuestMem}, Known_ T C len g → s.eval S fs n d g = .ok g' → Known_ T C len g' ∧ Keeps (owns C len low) g g'
  | 0, _, _, _, _, _, _, h => by cases h
  | n + 1, d, s, ok, g, g', K, h => by
    have again := safe_ok N hT P hF n
    have hC : C < 2 ^ 40 := by have := P.high; omega
    change s.evalWith S fs (Stm.eval S fs n) d g = .ok g' at h
    induction s generalizing g g' with
    | skip => cases h; exact ⟨K, .refl K.flat⟩
    | refuse => cases h
    | st w a o v =>
      have h := Res.of_ok h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨p, hp, x, hx, stored⟩ := h
      simp only [Stm.safe] at ok
      cases e : addr? w a o with
      | some q =>
        rw [e] at ok
        obtain ⟨rfl, rfl, rfl⟩ := addr?_some e
        cases hp
        rw [off0] at stored
        dsimp only at ok
        split at ok
        · rename_i y e
          exact slotted hT P K e (ab_ok K hC v hx) ok stored
        · exact wrote hT P K (o := 0) (n := 8) (by decide) ok ⟨Nat.le_refl _, Nat.le_refl _⟩ (by rw [off0]; exact store_keeps K.flat stored)
      | none =>
        rw [e] at ok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
        exact wrote hT P K ok.1 ok.2 (ab_ok K hC a hp) (store_keeps K.flat stored)
    | sys name args =>
      have h := Res.of_ok h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨vs, hv, ⟨r, m⟩, hs, h⟩ := h
      dsimp only at h
      split at h
      · cases h
        simp only [Stm.safe] at ok
        split at ok
        · rename_i l e; exact outs_ok N hT P K e ok hv hs
        · cases ok
      · cases h
    | ask name args out =>
      have h := Res.of_ok h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨vs, hv, ⟨r, m⟩, hs, h⟩ := h
      simp only [Stm.safe] at ok
      split at ok
      · rename_i l e
        simp only [Bool.and_eq_true] at ok
        obtain ⟨K1, k1⟩ := outs_ok N hT P K e ok.1 hv hs
        have so : out < 2 ^ 64 := by
          have f := ok.2
          have eh : heapEnd = 0x300008000 := rfl
          simp only [Ab.fine, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at f; omega
        have k := store_keeps K1.flat h
        obtain ⟨K2, k2⟩ := wrote hT P K1 (a := .num out out) (o := 0) (n := 8) (p := .ofNat out) (by decide) ok.2 ⟨by rw [lit_toNat so]; exact Nat.le_refl _, by rw [lit_toNat so]; exact Nat.le_refl _⟩ (by rw [off0]; exact k)
        exact ⟨K2, k1.trans k2⟩
      · cases ok
    | seq a b iha ihb =>
      simp only [Stm.safe, Bool.or_eq_true] at ok
      obtain ⟨m, h1, h2⟩ := Res.bind_ok h
      rcases ok with ok | ok
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
        obtain ⟨⟨rfl, hl, gc⟩, ok⟩ := ok
        split at ok
        · rename_i eo en e
          obtain ⟨rfl, vo, vn, ho, hn, room, hm⟩ := guard_ok P K gc e h1
          split at ok
          · rename_i name dst x sz
            simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
            obtain ⟨nm, rfl, rfl⟩ := ok
            have h2 := Res.of_ok h2
            simp only [Option.bind_eq_some_iff] at h2
            obtain ⟨vs, hv, ⟨r, u⟩, hs, h2⟩ := h2
            obtain ⟨p, y, z, hp, hy, hz, rfl⟩ := vals3 hv
            rw [hm] at hp; cases hp
            rw [hn] at hz; cases hz
            dsimp only at h2
            split at h2
            · cases h2
              have hi := P.high; have lo := P.low
              have ei : input = 0x400000000 := rfl
              have eh : heapEnd = 0x300008000 := rfl
              have k : Keeps [((UInt64.ofNat (C + aData + headLen + vo.toNat)).toNat, vn.toNat)] m g' := by
                rcases nm with e | e | e
                · exact N.moves name _ y vn m r g' (.inl e) K.flat hs
                · exact N.moves name _ y vn m r g' (.inr e) K.flat hs
                · subst e; exact N.slides _ y vn m r g' K.flat hs
              rw [lit_toNat (by omega)] at k
              refine kept_by hT P K k fun x hx => ?_
              cases List.mem_singleton.1 hx
              refine ⟨⟨(C + aData + low, len - low), by simp [owns], by dsimp only; omega⟩, fun t ht => ?_⟩
              have := of_decide_eq_true (List.all_eq_true.mp hT t ht); dsimp only; omega
            · cases h2
          · split at ok
            · rename_i k
              simp only [Bool.and_eq_true] at ok
              cases hn
              exact (within_ok hT P hl ok.1 room b ok.2 (n := n) K ho hm h2).1
            · cases ok
        · cases ok
      · simp only [Bool.and_eq_true] at ok
        obtain ⟨K1, k1⟩ := iha ok.1 _ _ K h1
        obtain ⟨K2, k2⟩ := ihb ok.2 _ _ K1 h2
        exact ⟨K2, k1.trans k2⟩
    | «unless» t s ih =>
      simp only [Stm.evalWith] at h
      split at h
      · cases h
      · cases h; exact ⟨K, .refl K.flat⟩
      · exact ih ok _ _ K h
    | ite t a b iha ihb =>
      simp only [Stm.safe, Bool.and_eq_true] at ok
      simp only [Stm.evalWith] at h
      split at h
      · cases h
      · exact iha ok.1 _ _ K h
      · exact ihb ok.2 _ _ K h
    | loop s t ih =>
      obtain ⟨m, h1, h2⟩ := Res.bind_ok h
      obtain ⟨K1, k1⟩ := ih ok _ _ K h1
      split at h2
      · cases h2
      · obtain ⟨K2, k2⟩ := again d (.loop s t) ok K1 h2
        exact ⟨K2, k1.trans k2⟩
      · cases h2; exact ⟨K1, k1⟩
    | call f =>
      obtain ⟨b, hb, q⟩ := hF f ok
      simp only [Stm.evalWith, hb] at h
      split at h
      · rcases q with q | q
        · exact again (d + 1) b q K h
        · exact q n (d + 1) g g' K h
      · cases h
    | raw is =>
      have ran := Res.of_ok h
      simp only [Option.map_eq_some_iff] at ran
      obtain ⟨⟨R, m⟩, ran, rfl⟩ := ran
      clear h
      cases is with
      | nil => cases ok
      | cons i l =>
        cases i with
        | lddw d b =>
          simp only [Stm.safe, Bool.and_eq_true, decide_eq_true_eq] at ok
          obtain ⟨rfl, ok⟩ := ok
          exact raw_ok hT P l ok (by simp [Regs.set]) K ran
        | _ => cases ok

#assert_std_axioms ab_ok outs_ok safe_ok
end
end SolanaLift.Shown
