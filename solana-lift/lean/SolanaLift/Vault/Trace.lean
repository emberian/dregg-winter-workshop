-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Walk

/-!
# Running a handler on symbols

What a handler leaves in the accounts is read off its text by running it once on symbols (`run`): the state is the list of its writes, newest first, each at a region and an offset (`Cell`): the
heap, an account, the instruction. A branch whose test is not known goes both ways, each with what was found. The run stops at every call of the runtime, whose effect is for the reader to say, and
goes on after it. `run_sound`: the machine's memory is one of the states that the run comes to.

`Holds` is the meaning of a state: a load that the list answers has that value, and nothing outside the list is written.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit

set_option autoImplicit false

/-! ## What a store leaves, by width -/

def zero8 : ByteArray := ⟨#[0, 0, 0, 0, 0, 0, 0, 0]⟩

/-- What is read where the low bytes of `v` were written. -/
def lowOf (w : MemWidth) (v : UInt64) : UInt64 := wordOf (fun x => (writeBytesLE zero8 0 w v).get! x.toNat) 0 w

theorem written_byte (d : ByteArray) (i k : Nat) (w : MemWidth) (v : UInt64) (hk : k < size w) (hi : i + size w ≤ d.size) :
    (writeBytesLE d i w v).get! (i + k) = (writeBytesLE zero8 0 w v).get! k := by
  have z : zero8.size = 8 := rfl
  cases w <;> simp only [size] at hk hi <;> simp only [writeBytesLE, get!_set!, z, ByteArray.size_set!]
  · obtain rfl : k = 0 := by omega
    ifs
  · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> ifs
  · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> ifs
  · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> ifs

/-- What was written is read, whatever the width. -/
theorem store_load_low {g g' : GuestMem} (F : Flat g) {a v : UInt64} {w : MemWidth} (h : g.store w a v = some g') : g'.load w a = some (lowOf w v) := by
  have := F.roSize; have := F.stackSize; have := F.heapSize; have := F.inputSize; have := size_pos w; have := a.toNat_lt
  have K := store_keeps F h
  have F' := K.flat
  unfold GuestMem.store at h
  simp only [offsetOf_eq, F.stack, F.heap, F.input, F.ext, UInt64.reduceToNat, size_bytes, F.stackW, F.heapW, F.inputW, ite_true, storeExtRegions] at h
  have fin : ∀ (d : ByteArray) (i lo : Nat), lo ≤ a.toNat → a.toNat - lo = i → i + size w ≤ d.size → a.toNat + size w < 2 ^ 40 →
      (∀ x : UInt64, lo ≤ x.toNat → x.toNat < lo + d.size → (memOf g').byte x = (writeBytesLE d i w v).get! (x.toNat - lo) ∧ (memOf g').rd x) → g'.load w a = some (lowOf w v) := by
    intro d i lo h1 h2 h3 h4 hb
    have nn : ∀ k, k < size w → (a + .ofNat k).toNat = a.toNat + k := fun k hk => by rw [UInt64.toNat_add, UInt64.toNat_ofNat']; omega
    rw [load_word F' (fun k hk => (hb _ (by rw [nn k hk]; omega) (by rw [nn k hk]; omega)).2)]
    unfold lowOf
    refine congrArg some ?_
    have e : ∀ k, k < size w → (memOf g').byte (a + .ofNat k) = (writeBytesLE zero8 0 w v).get! k := fun k hk => by
      rw [(hb _ (by rw [nn k hk]; omega) (by rw [nn k hk]; omega)).1, nn k hk, show a.toNat + k - lo = i + k by omega]
      exact written_byte d i k w v hk h3
    have z : ∀ k, k < size w → ((0 : UInt64) + .ofNat k).toNat = k := fun k hk => by rw [UInt64.zero_add, UInt64.toNat_ofNat']; omega
    have e0 := e 0 (size_pos w).1
    rw [show a + UInt64.ofNat 0 = a by simp] at e0
    have mv : ∀ k, k < size w → (memOf g').byte (a + .ofNat k) = (fun x : UInt64 => (writeBytesLE zero8 0 w v).get! x.toNat) (0 + .ofNat k) := fun k hk => by
      rw [e k hk]; exact (congrArg _ (z k hk)).symm
    have base : wordOf (memOf g').byte a w = wordOf (fun x : UInt64 => (memOf g').byte (a + x)) 0 w := by
      cases w <;> simp only [wordOf, UInt64.zero_add, UInt64.add_zero]
    rw [base]
    refine wordOf_congr fun k hk => ?_
    have := mv k hk
    rwa [show a + (0 + UInt64.ofNat k) = a + UInt64.ofNat k by rw [UInt64.zero_add]]
  by_cases r1 : 0x200000000 ≤ a.toNat ∧ a.toNat - 0x200000000 + size w ≤ g.stack.data.size
  · rw [ite_eq_left (by omega)] at h
    cases h
    refine fin g.stack.data _ 0x200000000 (by omega) rfl (by omega) (by omega) fun x h1 h2 => ⟨?_, ?_⟩
    · simp only [memOf, inStack, writeBytesLE_size]; rw [ite_eq_left ⟨h1, h2⟩]
    · simp only [memOf, inStack, writeBytesLE_size]; exact .inl ⟨h1, h2⟩
  rw [ite_eq_right (by omega)] at h
  by_cases r2 : 0x400000000 ≤ a.toNat ∧ a.toNat - 0x400000000 + size w ≤ g.input.data.size
  · rw [ite_eq_left (by omega)] at h
    cases h
    refine fin g.input.data _ 0x400000000 (by omega) rfl (by omega) (by omega) fun x h1 h2 => ⟨?_, ?_⟩
    · simp only [memOf, inStack, inInput, writeBytesLE_size]; ifs
    · simp only [memOf, inStack, inInput, writeBytesLE_size]; exact .inr (.inl ⟨h1, h2⟩)
  rw [ite_eq_right (by omega)] at h
  by_cases r3 : 0x300000000 ≤ a.toNat ∧ a.toNat - 0x300000000 + size w ≤ g.heap.data.size
  · rw [ite_eq_left (by omega)] at h
    cases h
    refine fin g.heap.data _ 0x300000000 (by omega) rfl (by omega) (by omega) fun x h1 h2 => ⟨?_, ?_⟩
    · simp only [memOf, inStack, inInput, inHeap, writeBytesLE_size]; ifs
    · simp only [memOf, inStack, inInput, inHeap, writeBytesLE_size]; exact .inr (.inr (.inl ⟨h1, h2⟩))
  rw [ite_eq_right (by omega)] at h
  simp at h

/-! ## Symbols -/

/-- A word: known, a place in a region, what a place had when the handler began, one that the runtime gave, the low bytes of one, or made of two. -/
inductive V where
  | lit (v : UInt64)
  | ptr (r o : Nat)
  | old (w : MemWidth) (r o : Nat)
  | new (k : Nat)
  | low (w : MemWidth) (a : V)
  | bin (op : Bop) (a b : V)
  deriving DecidableEq, Repr, Inhabited

/-- Where the regions begin, what the runtime gave, and the memory that the handler began with. -/
structure Env where
  base : Nat → Nat
  /-- How long each region is. -/
  ext : Nat → Nat
  gave : Nat → UInt64
  g0 : GuestMem

/-- The place `o` of region `r`. -/
def Env.at_ (ε : Env) (r o : Nat) : UInt64 := .ofNat (ε.base r + o)

def V.val (ε : Env) : V → UInt64
  | .lit v => v
  | .ptr r o => ε.at_ r o
  | .old w r o => (ε.g0.load w (ε.at_ r o)).getD 0
  | .new k => ε.gave k
  | .low w a => lowOf w (a.val ε)
  | .bin op a b => op.val (a.val ε) (b.val ε)

/-- One the runtime gave before the `k`-th. -/
def V.before (k : Nat) : V → Bool
  | .new j => j < k
  | .low _ a => a.before k
  | .bin _ a b => a.before k && b.before k
  | _ => true

/-- A write: a word, or `n` bytes of which nothing is said. -/
inductive Cell where
  | word (w : MemWidth) (r o : Nat) (v : V)
  | gone (r o n : Nat)
  /-- All of a region from `o` on. -/
  | tail (r o : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- What was found of a test. -/
structure Fact where
  op : JmpCond
  a : V
  b : V
  is : Bool
  deriving DecidableEq, Repr, Inhabited

def Fact.holds (ε : Env) (f : Fact) : Prop := evalJcc64 f.op (f.a.val ε) (f.b.val ε) = f.is

/-- The writes, newest first; what was found, of each entry that one of its tests is as it says; and how many words the runtime gave. -/
structure Sym where
  cells : List Cell
  facts : List (List Fact)
  given : Nat
  deriving DecidableEq, Repr, Inhabited

/-! ## Regions -/

/-- The heap is region 0, the accounts are 1 to 32, the instruction's data 33 and the program's address 34. -/
def rData := 33
def rProg := 34

/-- The bytes of a region that a handler may name. -/
def room (r : Nat) : Nat := if r = 0 then 32768 else if r ≤ 32 then aData + growth else 65536

/-- The regions `U` lie apart, but for the two that nobody writes. -/
structure Lay (base ext : Nat → Nat) (U : List Nat) : Prop where
  heap : base 0 = Vault.heap
  wide : ∀ r ∈ U, room r ≤ ext r
  small : ∀ r ∈ U, base r + ext r < 2 ^ 42
  apart : ∀ r ∈ U, ∀ q ∈ U, r ≠ q → r ≤ 32 → base r + ext r ≤ base q ∨ base q + ext q ≤ base r

/-! ## Reading and writing -/

/-- Whether the `n` bytes at `o` and the `m` at `p` have none in common. -/
def off_ (o n p m : Nat) : Bool := o + n ≤ p || p + m ≤ o

def Sym.lookOf (w : MemWidth) (r o : Nat) : List Cell → Option V
  | [] => some (.old w r o)
  | .word w' r' o' v :: l =>
    if r = r' then
      if o = o' && w = w' then some (if w = .b8 then v else .low w v)
      else if off_ o (size w) o' (size w') then lookOf w r o l else none
    else lookOf w r o l
  | .gone r' o' n :: l => if r = r' && !off_ o (size w) o' n then none else lookOf w r o l
  | .tail r' o' :: l => if r = r' && !(o + size w ≤ o') then none else lookOf w r o l

local macro "sel " b:term:max t:term:max e:term:max : term => `(Bool.rec (motive := fun _ => Option V) $e $t $b)

/-- What it is given. The kernel unfolds a definition in a loop and reduces a recursor by a call of itself, so a walk that comes to this at each step has no depth. -/
def Sym.onward (x : Option V) : Option V := x

/-- `Sym.lookOf`, in the form that costs the kernel least: most of what it does in a run on symbols is to walk the writes to the word that is read. Recursors stand here in place of matches and of `if`, and the comparisons
are those of numbers that it has built in. `look_nil` and the three after it say what it is, and are for proofs. -/
noncomputable def Sym.look (w : MemWidth) (r o : Nat) (l : List Cell) : Option V :=
  List.rec (motive := fun _ => Option V) (some (.old w r o)) (fun c _ rest =>
    Cell.rec (motive := fun _ => Option V)
      (fun w' r' o' v => sel (Nat.beq r r')
        (sel (Nat.beq o o')
          (sel (Nat.beq (size w) (size w')) (some (if w = .b8 then v else .low w v)) none)
          (sel (Nat.ble (o + size w) o') (Sym.onward rest) (sel (Nat.ble (o' + size w') o) (Sym.onward rest) none)))
        (Sym.onward rest))
      (fun r' o' n => sel (Nat.beq r r') (sel (Nat.ble (o + size w) o') (Sym.onward rest) (sel (Nat.ble (o' + n) o) (Sym.onward rest) none)) (Sym.onward rest))
      (fun r' o' => sel (Nat.beq r r') (sel (Nat.ble (o + size w) o') (Sym.onward rest) none) (Sym.onward rest)) c) l

section
variable {w : MemWidth} {r o : Nat} {l : List Cell}

theorem sel_ite {c : Prop} [Decidable c] {b : Bool} (h : b = true ↔ c) (x y : Option V) : (sel b x y) = if c then x else y := by
  cases b with
  | true => rw [ite_eq_left (h.1 rfl)]
  | false => rw [ite_eq_right fun k => Bool.false_ne_true (h.2 k)]

theorem sel_off {n p m : Nat} (x : Option V) : (sel (Nat.ble (o + n) p) x (sel (Nat.ble (p + m) o) x none)) = if off_ o n p m then x else none := by
  rw [sel_ite (c := o + n ≤ p) (by rw [Nat.ble_eq]), sel_ite (c := p + m ≤ o) (by rw [Nat.ble_eq])]
  unfold off_
  by_cases a : o + n ≤ p <;> by_cases b : p + m ≤ o <;> simp [a, b]

theorem size_one {w w' : MemWidth} : Nat.beq (size w) (size w') = true ↔ w = w' := by cases w <;> cases w' <;> decide

theorem Sym.look_nil : Sym.look w r o [] = some (.old w r o) := rfl
theorem Sym.look_word {w' : MemWidth} {r' o' : Nat} {v : V} : Sym.look w r o (.word w' r' o' v :: l) =
    if r = r' then
      if o = o' && w = w' then some (if w = .b8 then v else .low w v)
      else if off_ o (size w) o' (size w') then Sym.look w r o l else none
    else Sym.look w r o l := by
  show (sel (Nat.beq r r') (sel (Nat.beq o o') (sel (Nat.beq (size w) (size w')) (some (if w = .b8 then v else .low w v)) none)
    (sel (Nat.ble (o + size w) o') (Sym.look w r o l) (sel (Nat.ble (o' + size w') o) (Sym.look w r o l) none))) (Sym.look w r o l)) = _
  rw [sel_off, sel_ite (c := r = r') (by rw [Nat.beq_eq]), sel_ite (c := o = o') (by rw [Nat.beq_eq]), sel_ite (c := w = w') size_one]
  by_cases a : o = o'
  · subst a
    by_cases b : w = w'
    · simp [b]
    · have : off_ o (size w) o (size w') = false := by
        have := size_pos w; have := size_pos w'
        simp only [off_, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      simp [b, this]
  · simp [a]
theorem Sym.look_gone {r' o' n : Nat} : Sym.look w r o (.gone r' o' n :: l) = if r = r' && !off_ o (size w) o' n then none else Sym.look w r o l := by
  show (sel (Nat.beq r r') (sel (Nat.ble (o + size w) o') (Sym.look w r o l) (sel (Nat.ble (o' + n) o) (Sym.look w r o l) none)) (Sym.look w r o l)) = _
  rw [sel_off, sel_ite (c := r = r') (by rw [Nat.beq_eq])]
  by_cases a : r = r' <;> cases b : off_ o (size w) o' n <;> simp [a]
theorem Sym.look_tail {r' o' : Nat} : Sym.look w r o (.tail r' o' :: l) = if r = r' && !(o + size w ≤ o') then none else Sym.look w r o l := by
  show (sel (Nat.beq r r') (sel (Nat.ble (o + size w) o') (Sym.look w r o l) none) (Sym.look w r o l)) = _
  rw [sel_ite (c := r = r') (by rw [Nat.beq_eq]), sel_ite (c := o + size w ≤ o') (by rw [Nat.ble_eq])]
  by_cases a : r = r' <;> by_cases b : o + size w ≤ o' <;> simp [a, b]
end

/-- What is compiled is the plain one. -/
@[csimp] theorem Sym.look_compiled : @Sym.look = @Sym.lookOf := by
  funext w r o l
  induction l with
  | nil => rfl
  | cons c l ih => cases c <;> simp only [Sym.look_word, Sym.look_gone, Sym.look_tail, Sym.lookOf, ih]

/-- The place that a pointer and an offset name. -/
def locOf (U : List Nat) (w : MemWidth) (a : V) (o : Nat) : Option (Nat × Nat) :=
  if o < 32768 then
    match a with
    | .ptr r p => if U.contains r && p + o + size w ≤ room r then some (r, p + o) else none
    | .lit v => if U.contains 0 && heap ≤ v.toNat && v.toNat + o + size w ≤ heap + 32768 then some (0, v.toNat + o - heap) else none
    | _ => none
  else none

def mk (op : Bop) (a b : V) : V :=
  match op, a, b with
  | op, .lit x, .lit y => .lit (op.val x y)
  | .add, .ptr r o, .lit y => if o + y.toNat < 2 ^ 32 then .ptr r (o + y.toNat) else .bin .add (.ptr r o) (.lit y)
  | op, a, b => .bin op a b

def E.sym (U : List Nat) (l : List Cell) : E → Option V
  | .lit v => some (.lit v)
  | .ld w a o => (a.sym U l).bind fun a => (locOf U w a o).bind fun (r, p) => Sym.look w r p l
  | .bin op a b => (a.sym U l).bind fun a => (b.sym U l).map (mk op a)

/-! ## Running -/

/-- What a statement that only checks asks: of each entry, that one of its tests holds. `none` for a statement that does more. -/
def Stm.asks : Stm → Option (List (List Test))
  | .skip => some []
  | .refuse _ => some [[]]
  | .unless t s => s.asks.map (·.map (t :: ·))
  | .seq a b => a.asks.bind fun x => b.asks.map (x ++ ·)
  | _ => none

/-- The tests as they are found, without those known to fail; `none` within where one is known to hold. -/
def found (U : List Nat) (l : List Cell) : List Test → Option (Option (List Fact))
  | [] => some (some [])
  | t :: ts => do
    let x ← t.a.sym U l
    let y ← t.b.sym U l
    let r ← found U l ts
    match x, y with
    | .lit u, .lit v => some (if evalJcc64 t.op u v then none else r)
    | x, y => some (r.map (⟨t.op, x, y, true⟩ :: ·))

/-- Run what is left, `k`, to its end or to the first statement that is not to be run here: a call of the runtime, a loop, or a function in `stops`. `none` where the text goes beyond the
symbols. -/
def run (U : List Nat) (fs : List Stm) (stops : List Nat) : Nat → List Stm → Sym → Option (List (Sym × List Stm))
  | 0, _, _ => none
  | _ + 1, [], s => some [(s, [])]
  | n + 1, .skip :: k, s => run U fs stops n k s
  | _ + 1, .refuse _ :: _, _ => some []
  | n + 1, .st w a o v :: k, s => do
    let a ← a.sym U s.cells
    let v ← v.sym U s.cells
    let (r, p) ← locOf U w a o
    if r ≤ 32 then run U fs stops n k { s with cells := .word w r p v :: s.cells } else none
  | n + 1, .seq a b :: k, s => run U fs stops n (a :: b :: k) s
  | n + 1, .unless t b :: k, s =>
    match (Stm.unless t b).asks with
    | some cs => do
      let fs' ← cs.mapM (found U s.cells)
      let l := fs'.filterMap id
      if l.contains [] then some [] else run U fs stops n k { s with facts := l ++ s.facts }
    | none => do
      let x ← t.a.sym U s.cells
      let y ← t.b.sym U s.cells
      match x, y with
      | .lit u, .lit v => if evalJcc64 t.op u v then run U fs stops n k s else run U fs stops n (b :: k) s
      | x, y => do
        let yes ← run U fs stops n k { s with facts := [⟨t.op, x, y, true⟩] :: s.facts }
        let no ← run U fs stops n (b :: k) { s with facts := [⟨t.op, x, y, false⟩] :: s.facts }
        some (yes ++ no)
  | n + 1, .call f :: k, s => if stops.contains f then some [(s, .call f :: k)] else (fs[f]?).bind fun b => run U fs stops n (b :: k) s
  | _ + 1, s :: k, σ => some [(σ, s :: k)]

/-! ## Meaning -/

/-- The writes as ranges of addresses. -/
def Cell.range (base ext : Nat → Nat) : Cell → Nat × Nat
  | .word w r o _ => (base r + o, size w)
  | .gone r o n => (base r + o, n)
  | .tail r o => (base r + o, ext r - o)

structure Holds (ε : Env) (U : List Nat) (s : Sym) (g : GuestMem) : Prop where
  flat : Flat g
  flat0 : Flat ε.g0
  lay : Lay ε.base ε.ext U
  /-- A load that the list answers. -/
  reads : ∀ w r o v, r ∈ U → o + size w ≤ room r → Sym.look w r o s.cells = some v → ∀ x, g.load w (ε.at_ r o) = some x → x = v.val ε
  frame : Keeps (s.cells.map (·.range ε.base ε.ext)) ε.g0 g
  facts : ∀ l ∈ s.facts, ∃ f ∈ l, f.holds ε

/-- `k` one after another, each at some depth, from `g` to `g'`. -/
def Runs (S : Runtime) (fs : List Stm) : List Stm → GuestMem → GuestMem → Prop
  | [], g, g' => g' = g
  | s :: k, g, g' => ∃ n d m, s.eval S fs n d g = .ok m ∧ Runs S fs k m g'

section
variable {ε : Env} {U : List Nat} {s : Sym} {g g' : GuestMem} {S : Runtime} {fs : List Stm}

theorem at_nat (L : Lay ε.base ε.ext U) {r o n : Nat} (hr : r ∈ U) (ho : o + n ≤ room r) : (ε.at_ r o).toNat = ε.base r + o := by
  have := L.small r hr; have := L.wide r hr
  exact lit_toNat (by omega)

theorem mk_val (op : Bop) (a b : V) : (mk op a b).val ε = op.val (a.val ε) (b.val ε) := by
  unfold mk
  split
  · rfl
  · rename_i r o y
    split
    · show UInt64.ofNat (ε.base r + (o + y.toNat)) = UInt64.ofNat (ε.base r + o) + y
      rw [← Nat.add_assoc, ← ofNat_add, UInt64.ofNat_toNat]
    · rfl
  · rfl

theorem loc_val (L : Lay ε.base ε.ext U) {w : MemWidth} {a : V} {o r p : Nat} (h : locOf U w a o = some (r, p)) :
    r ∈ U ∧ p + size w ≤ room r ∧ a.val ε + off (.ofNat o) = ε.at_ r p := by
  unfold locOf at h
  split at h
  · rename_i ho
    split at h
    · split at h
      · rename_i q; cases h
        simp only [Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at q
        exact ⟨q.1, q.2, by show UInt64.ofNat _ + _ = _; rw [ofNat_off _ ho, Nat.add_assoc]; rfl⟩
      · cases h
    · split at h
      · rename_i v q; cases h
        simp only [Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at q
        refine ⟨q.1.1, by simp only [room, ite_true]; omega, ?_⟩
        show v + off (.ofNat o) = .ofNat (ε.base 0 + (v.toNat + o - heap))
        rw [L.heap, show heap + (v.toNat + o - heap) = v.toNat + o by omega, ← ofNat_off _ ho, UInt64.ofNat_toNat]
      · cases h
    · cases h
  · cases h

theorem E.sym_val (H : Holds ε U s g) : ∀ {e : E} {v : V}, e.sym U s.cells = some v → ∀ {x : UInt64}, e.val g = some x → x = v.val ε
  | .lit _, _, h, _, hx => by cases h; cases hx; rfl
  | .ld w a o, v, h, x, hx => by
    simp only [E.sym, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, ⟨r, p⟩, hl, hk⟩ := h
    simp only [E.val, Option.bind_eq_some_iff] at hx
    obtain ⟨y, hy, hx⟩ := hx
    obtain ⟨h1, h2, h3⟩ := loc_val H.lay hl
    rw [sym_val H hu hy, h3] at hx
    exact H.reads w r p v h1 h2 hk x hx
  | .bin op a b, v, h, x, hx => by
    simp only [E.sym, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨u, hu, t, ht, rfl⟩ := h
    obtain ⟨y, z, hy, hz, rfl⟩ := E.bin_some hx
    rw [mk_val, sym_val H hu hy, sym_val H ht hz]

/-- Two places of regions that lie apart, or of one where they have no byte in common. -/
theorem apart_at (L : Lay ε.base ε.ext U) {r o n q p m : Nat} (hr : r ∈ U) (hq : q ∈ U) (w : r ≤ 32 ∨ q ≤ 32) (ho : o + n ≤ room r) (hp : p + m ≤ room q) (d : r = q → off_ o n p m = true) :
    ε.base r + o + n ≤ ε.base q + p ∨ ε.base q + p + m ≤ ε.base r + o := by
  by_cases e : r = q
  · subst e
    have := d rfl
    simp only [off_, Bool.or_eq_true, decide_eq_true_eq] at this; omega
  · have := L.wide r hr; have := L.wide q hq
    rcases w with w | w
    · have := L.apart r hr q hq e w; omega
    · have := L.apart q hq r hr (Ne.symm e) w; omega

/-- **A store is a cell.** -/
theorem Holds.store (H : Holds ε U s g) {w : MemWidth} {r o : Nat} {v : V} (hr : r ∈ U) (wr : r ≤ 32) (ho : o + size w ≤ room r) (h : g.store w (ε.at_ r o) (v.val ε) = some g') :
    Holds ε U { s with cells := .word w r o v :: s.cells } g' := by
  have K := store_keeps H.flat h
  rw [at_nat H.lay hr ho] at K
  refine ⟨K.flat, H.flat0, H.lay, fun w' r' o' v' hr' ho' hl x hx => ?_, ?_, H.facts⟩
  · have go : (r' = r → off_ o' (size w') o (size w) = true) → Sym.look w' r' o' s.cells = some v' → x = v'.val ε := fun d e => by
      refine H.reads w' r' o' v' hr' ho' e x ?_
      rw [← hx]
      refine (K.load H.flat ?_).symm
      intro y hy
      cases List.mem_singleton.1 hy
      rw [at_nat H.lay hr' ho']
      exact apart_at H.lay hr' hr (.inr wr) ho' ho d
    simp only [Sym.look_word, Sym.look_gone, Sym.look_tail] at hl
    split at hl
    · rename_i e
      split at hl
      · rename_i e'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at e'
        obtain ⟨rfl, rfl⟩ := e'
        subst e
        have l := store_load_low H.flat h
        rw [l] at hx
        cases hx
        split at hl
        · rename_i e8; subst e8; cases hl
          have := store_load H.flat h
          rw [l] at this; exact Option.some.inj this
        · cases hl; rfl
      · split at hl
        · rename_i d; exact go (fun _ => d) hl
        · cases hl
    · rename_i e; exact go (fun q => absurd q e) hl
  · exact (H.frame.mono fun x hx => List.mem_cons_of_mem _ hx).trans (K.mono fun x hx => by cases List.mem_singleton.1 hx; exact List.mem_cons_self)

theorem Holds.found (H : Holds ε U s g) {l : List (List Fact)} (h : ∀ c ∈ l, ∃ f ∈ c, f.holds ε) : Holds ε U { s with facts := l ++ s.facts } g :=
  ⟨H.flat, H.flat0, H.lay, H.reads, H.frame, fun x hx => (List.mem_append.1 hx).elim (h x) (H.facts x)⟩

/-- A statement that only checks leaves the memory, and what it asks holds. -/
theorem asks_ok {n d : Nat} : ∀ {b : Stm} {cs : List (List Test)} {g m : GuestMem}, b.asks = some cs → b.eval S fs (n + 1) d g = .ok m → m = g ∧ ∀ c ∈ cs, ∃ t ∈ c, t.val g = some true
  | .skip, _, _, _, h, e => by cases h; cases e; exact ⟨rfl, fun _ h => by cases h⟩
  | .refuse _, _, _, _, _, e => by cases e
  | .unless t b, cs, g, m, h, e => by
    simp only [Stm.asks, Option.map_eq_some_iff] at h
    obtain ⟨cs', hb, rfl⟩ := h
    rcases unless_ok e with ⟨q, rfl⟩ | ⟨-, e⟩
    · exact ⟨rfl, fun c hc => by obtain ⟨c', -, rfl⟩ := List.mem_map.1 hc; exact ⟨t, List.mem_cons_self, q⟩⟩
    · obtain ⟨r, k⟩ := asks_ok hb e
      exact ⟨r, fun c hc => by
        obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
        obtain ⟨u, hu, q⟩ := k c' hc'; exact ⟨u, List.mem_cons_of_mem _ hu, q⟩⟩
  | .seq a b, cs, g, m, h, e => by
    simp only [Stm.asks, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    obtain ⟨u, e1, e2⟩ := Res.bind_ok e
    obtain ⟨rfl, k1⟩ := asks_ok hx e1
    obtain ⟨rfl, k2⟩ := asks_ok hy e2
    exact ⟨rfl, fun c hc => (List.mem_append.1 hc).elim (k1 c) (k2 c)⟩
  | .st .., _, _, _, h, _ | .sys .., _, _, _, h, _ | .ite .., _, _, _, h, _ | .loop .., _, _, _, h, _ | .call _, _, _, _, h, _ | .raw _, _, _, _, h, _ | .ask .., _, _, _, h, _ => by cases h

theorem found_ok (H : Holds ε U s g) : ∀ {c : List Test} {r : Option (List Fact)}, found U s.cells c = some r → (∃ t ∈ c, t.val g = some true) → ∀ l, r = some l → ∃ f ∈ l, f.holds ε
  | [], _, _, h, _, _ => by obtain ⟨_, h, _⟩ := h; cases h
  | t :: ts, r, h, q, l, hl => by
    simp only [found, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, r', hr, h⟩ := h
    have here : t.val g = some true → evalJcc64 t.op (x.val ε) (y.val ε) = true := fun q => by
      simp only [Test.val, Option.bind_eq_some_iff, Option.map_eq_some_iff] at q
      obtain ⟨u, hu, z, hz, q⟩ := q
      rw [← E.sym_val H hx hu, ← E.sym_val H hy hz]; exact q
    split at h
    · simp only [Option.some.injEq] at h
      split at h
      · subst h; cases hl
      · rename_i no; subst h
        obtain ⟨u, hu, q⟩ := q
        rcases List.mem_cons.1 hu with rfl | hu
        · exact absurd (here q) no
        · exact found_ok H hr ⟨u, hu, q⟩ l hl
    · simp only [Option.some.injEq] at h
      subst h
      simp only [Option.map_eq_some_iff] at hl
      obtain ⟨l', hl', rfl⟩ := hl
      obtain ⟨u, hu, q⟩ := q
      rcases List.mem_cons.1 hu with rfl | hu
      · exact ⟨_, List.mem_cons_self, here q⟩
      · obtain ⟨f, hf, k⟩ := found_ok H hr ⟨u, hu, q⟩ l' hl'
        exact ⟨f, List.mem_cons_of_mem _ hf, k⟩

theorem mapM_mem {α β : Type} {f : α → Option β} : ∀ {l : List α} {l' : List β}, l.mapM f = some l' → ∀ b ∈ l', ∃ a ∈ l, f a = some b
  | [], _, h, b, hb => by cases h; cases hb
  | a :: l, l', h, b, hb => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨x, hx, xs, hs, rfl⟩ := h
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨a, List.mem_cons_self, hx⟩
    · obtain ⟨a', h1, h2⟩ := mapM_mem hs b hb; exact ⟨a', List.mem_cons_of_mem _ h1, h2⟩


theorem Runs.seq {a b : Stm} {k : List Stm} (h : Runs S fs (.seq a b :: k) g g') : Runs S fs (a :: b :: k) g g' := by
  obtain ⟨n, d, m, e, r⟩ := h
  cases n with
  | zero => cases e
  | succ n => obtain ⟨u, e1, e2⟩ := Res.bind_ok e; exact ⟨n + 1, d, u, e1, n + 1, d, m, e2, r⟩

/-- **The machine's memory is one of the states that a run comes to**, and what is left of the text goes on from there. -/
theorem run_sound {stops : List Nat} : ∀ (n : Nat) (k : List Stm) (s : Sym) {out : List (Sym × List Stm)} {g : GuestMem}, run U fs stops n k s = some out → Holds ε U s g → Runs S fs k g g' →
    ∃ o ∈ out, ∃ m, Holds ε U o.1 m ∧ Runs S fs o.2 m g'
  | 0, _, _, _, _, h, _, _ => by cases h
  | n + 1, [], s, out, g, h, H, r => by cases h; exact ⟨_, List.mem_singleton_self _, g, H, r⟩
  | n + 1, .skip :: k, s, out, g, h, H, r => by
    obtain ⟨i, d, m, e, r⟩ := r
    cases i with
    | zero => cases e
    | succ i => cases e; exact run_sound n k s h H r
  | n + 1, .refuse _ :: k, s, out, g, h, H, r => by
    obtain ⟨i, d, m, e, r⟩ := r
    cases i <;> cases e
  | n + 1, .st w a o v :: k, s, out, g, h, H, r => by
    simp only [run, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, ⟨q, p⟩, hl, h⟩ := h
    split at h
    · rename_i wr
      obtain ⟨i, d, m, e, r⟩ := r
      cases i with
      | zero => cases e
      | succ i =>
        have e := Res.of_ok e
        simp only [Option.bind_eq_some_iff] at e
        obtain ⟨u, hu, t, ht, e⟩ := e
        obtain ⟨h1, h2, h3⟩ := loc_val H.lay hl
        rw [E.sym_val H hx hu, h3, E.sym_val H hy ht] at e
        exact run_sound n k _ h (H.store h1 wr h2 e) r
    · cases h
  | n + 1, .seq a b :: k, s, out, g, h, H, r => run_sound n (a :: b :: k) s h H r.seq
  | n + 1, .unless t b :: k, s, out, g, h, H, r => by
    simp only [run] at h
    obtain ⟨i, d, m, e, r⟩ := r
    cases i with
    | zero => cases e
    | succ i =>
      split at h
      · rename_i cs hc
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨l, hl, h⟩ := h
        obtain ⟨rfl, k'⟩ := asks_ok hc e
        have all : ∀ c ∈ l.filterMap id, ∃ f ∈ c, f.holds ε := fun c hm => by
          obtain ⟨r, hr, er⟩ := List.mem_filterMap.1 hm
          obtain ⟨ts, ht, q⟩ := mapM_mem hl r hr
          exact found_ok H q (k' ts ht) c er
        split at h
        · rename_i z
          obtain ⟨f, hf, -⟩ := all [] (by simpa using z); cases hf
        · exact run_sound n k _ h (H.found all) r
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, h⟩ := h
      have go : (∃ c, t.val g = some c ∧ evalJcc64 t.op (x.val ε) (y.val ε) = c) ∧ (t.val g = some true → m = g) ∧ (t.val g = some false → b.eval S fs (i + 1) d g = .ok m) := by
        change (match t.val g with | none => Res.no | some true => .ok g | some false => b.eval S fs (i + 1) d g) = _ at e
        refine ⟨?_, fun q => by rw [q] at e; cases e; rfl, fun q => by rw [q] at e; exact e⟩
        cases c : t.val g with
        | none => rw [c] at e; cases e
        | some c' =>
          refine ⟨c', rfl, ?_⟩
          simp only [Test.val, Option.bind_eq_some_iff, Option.map_eq_some_iff] at c
          obtain ⟨u, hu, z, hz, rfl⟩ := c
          rw [E.sym_val H hx hu, E.sym_val H hy hz]
      obtain ⟨⟨c, hc, ec⟩, yes, no⟩ := go
      have on : ∀ c', c' = c → (c' = true → Runs S fs k g g') ∧ (c' = false → Runs S fs (b :: k) g g') := fun c' q =>
        ⟨fun q' => by have := yes (by rw [hc, ← q, q']); subst this; exact r, fun q' => ⟨_, _, m, no (by rw [hc, ← q, q']), r⟩⟩
      split at h
      · split at h
        · rename_i q; exact run_sound n k s h H ((on true (q.symm.trans ec)).1 rfl)
        · rename_i q; exact run_sound n (b :: k) s h H ((on false ((Bool.eq_false_iff.2 q).symm.trans ec)).2 rfl)
      · simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨l1, h1, l2, h2, rfl⟩ := h
        cases c with
        | true =>
          obtain ⟨o, ho, z⟩ := run_sound n k _ h1 (H.found (l := [[⟨t.op, x, y, true⟩]]) fun c hc => by cases List.mem_singleton.1 hc; exact ⟨_, List.mem_singleton_self _, ec⟩) ((on true rfl).1 rfl)
          exact ⟨o, List.mem_append_left _ ho, z⟩
        | false =>
          obtain ⟨o, ho, z⟩ := run_sound n (b :: k) _ h2 (H.found (l := [[⟨t.op, x, y, false⟩]]) fun c hc => by cases List.mem_singleton.1 hc; exact ⟨_, List.mem_singleton_self _, ec⟩) ((on false rfl).2 rfl)
          exact ⟨o, List.mem_append_right _ ho, z⟩
  | n + 1, .call f :: k, s, out, g, h, H, r => by
    simp only [run] at h
    split at h
    · cases h; exact ⟨_, List.mem_singleton_self _, g, H, r⟩
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨b, hb, h⟩ := h
      obtain ⟨i, d, m, e, r⟩ := r
      cases i with
      | zero => cases e
      | succ i =>
        change (if d < 63 then match fs[f]? with | some b => b.eval S fs i (d + 1) g | none => Res.no else .no) = _ at e
        rw [hb] at e
        split at e
        · exact run_sound n (b :: k) s h H ⟨_, _, m, e, r⟩
        · cases e
  | n + 1, .sys .. :: k, s, out, g, h, H, r | n + 1, .loop .. :: k, s, out, g, h, H, r | n + 1, .raw .. :: k, s, out, g, h, H, r | n + 1, .ask .. :: k, s, out, g, h, H, r | n + 1, .ite .. :: k, s, out, g, h, H, r => by
    cases h; exact ⟨_, List.mem_singleton_self _, g, H, r⟩

/-! ## A call of the runtime -/

theorem Runs.sys {name : UInt32} {args : List E} {k : List Stm} (h : Runs S fs (.sys name args :: k) g g') : ∃ vs m, vals g args = some vs ∧ S name vs g = some (0, m) ∧ Runs S fs k m g' := by
  obtain ⟨n, d, m, e, r⟩ := h
  cases n with
  | zero => cases e
  | succ n =>
    have e := Res.of_ok e
    simp only [Option.bind_eq_some_iff] at e
    obtain ⟨vs, hv, ⟨x, u⟩, hs, e⟩ := e
    dsimp only at e
    split at e
    · rename_i z; subst z; cases e; exact ⟨vs, _, hv, hs, r⟩
    · cases e

/-- The arguments as symbols. -/
def symArgs (U : List Nat) (l : List Cell) : List E → Option (List V)
  | [] => some []
  | e :: es => (e.sym U l).bind fun v => (symArgs U l es).map (v :: ·)

theorem symArgs_val (H : Holds ε U s g) : ∀ {es : List E} {us : List V}, symArgs U s.cells es = some us → ∀ {vs : List UInt64}, vals g es = some vs → vs = us.map (V.val ε)
  | [], _, h, _, hv => by cases h; cases hv; rfl
  | e :: es, us, h, vs, hv => by
    simp only [symArgs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨u, hu, ws, hw, rfl⟩ := h
    simp only [vals, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hv
    obtain ⟨x, hx, ys, hy, rfl⟩ := hv
    rw [List.map_cons, E.sym_val H hu hx, symArgs_val H hw hy]

/-- A range of bytes in a region: `n` of them, or all to its end. -/
structure Span where
  r : Nat
  o : Nat
  n : Option Nat
  deriving DecidableEq, Repr, Inhabited

def Span.fits (U : List Nat) (x : Span) : Bool := U.contains x.r && x.r ≤ 32 && x.o + x.n.getD 0 ≤ room x.r
def Span.cell (x : Span) : Cell := match x.n with | some n => .gone x.r x.o n | none => .tail x.r x.o
def Span.range (base ext : Nat → Nat) (x : Span) : Nat × Nat := x.cell.range base ext
/-- The word at `o` of region `r` has no byte in it. -/
def Span.off (x : Span) (r o : Nat) (w : MemWidth) : Bool := r != x.r || match x.n with | some n => off_ o (size w) x.o n | none => o + size w ≤ x.o

/-- Nothing is known of these bytes any more. -/
def Sym.lose (s : Sym) (l : List Span) : Sym := { s with cells := l.map Span.cell ++ s.cells }

theorem look_lose {w : MemWidth} {r o : Nat} {v : V} : ∀ {l : List Span} {cs : List Cell}, Sym.look w r o (l.map Span.cell ++ cs) = some v →
    Sym.look w r o cs = some v ∧ ∀ x ∈ l, x.off r o w = true
  | [], _, h => ⟨h, fun _ h => by cases h⟩
  | ⟨q, p, n⟩ :: l, cs, h => by
    have this : Span.off ⟨q, p, n⟩ r o w = true ∧ Sym.look w r o (l.map Span.cell ++ cs) = some v := by
      cases n <;> simp only [List.map_cons, List.cons_append, Span.cell, Sym.look_word, Sym.look_gone, Sym.look_tail] at h <;> split at h
      · cases h
      · rename_i c; refine ⟨?_, h⟩
        by_cases e : r = q
        · subst e; simpa [Span.off] using c
        · simp [Span.off, e]
      · cases h
      · rename_i c; refine ⟨?_, h⟩
        by_cases e : r = q
        · subst e; simpa [Span.off] using c
        · simp [Span.off, e]
    obtain ⟨h1, h2⟩ := look_lose this.2
    exact ⟨h1, fun x hx => (List.mem_cons.1 hx).elim (fun e => e ▸ this.1) (h2 x)⟩

theorem Holds.lose (H : Holds ε U s g) {l : List Span} (fit : l.all (·.fits U) = true) (K : Keeps (l.map (·.range ε.base ε.ext)) g g') : Holds ε U (s.lose l) g' := by
  refine ⟨K.flat, H.flat0, H.lay, fun w r o v hr ho hl x hx => ?_, ?_, H.facts⟩
  · obtain ⟨h1, h2⟩ := look_lose hl
    refine H.reads w r o v hr ho h1 x ?_
    rw [← hx]
    refine (K.load H.flat fun y hy => ?_).symm
    obtain ⟨⟨q, p, n⟩, hz, rfl⟩ := List.mem_map.1 hy
    have f := List.all_eq_true.mp fit _ hz
    have d := h2 _ hz
    simp only [Span.fits, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at f
    rw [at_nat H.lay hr ho]
    cases n with
    | some n =>
      refine apart_at H.lay hr f.1.1 (.inr f.1.2) ho f.2 fun e => ?_
      subst e
      have d' : off_ o (size w) p n = true := by simpa [Span.off] using d
      exact d'
    | none =>
      show ε.base r + o + size w ≤ ε.base q + p ∨ ε.base q + p + (ε.ext q - p) ≤ ε.base r + o
      have f2 := f.2; simp only [Option.getD_none, Nat.add_zero] at f2
      have := H.lay.wide r hr; have := H.lay.wide q f.1.1
      by_cases e : r = q
      · subst e; simp [Span.off] at d; omega
      · have := H.lay.apart q f.1.1 r hr (Ne.symm e) f.1.2; omega
  · simp only [Sym.lose, List.map_append, List.map_map]
    refine (H.frame.mono fun x hx => List.mem_append_right _ hx).trans (K.mono fun x hx => List.mem_append_left _ ?_)
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    exact List.mem_map.2 ⟨z, hz, rfl⟩

/-! ### Words that the runtime gave -/

def Sym.scoped (s : Sym) : Bool := s.cells.all (fun c => match c with | .word _ _ _ v => v.before s.given | _ => true) && s.facts.all fun l => l.all fun f => f.a.before s.given && f.b.before s.given

/-- The word at this place is one that the runtime gave. -/
def Sym.give (s : Sym) (r o : Nat) : Sym := { s with cells := .word .b8 r o (.new s.given) :: s.cells, given := s.given + 1 }

def Env.with (ε : Env) (k : Nat) (x : UInt64) : Env := { ε with gave := fun j => if j = k then x else ε.gave j }

theorem V.val_with {k : Nat} {x : UInt64} : ∀ {v : V}, v.before k = true → v.val (ε.with k x) = v.val ε
  | .lit _, _ | .ptr .., _ | .old .., _ => rfl
  | .new j, h => by
    simp only [V.before, decide_eq_true_eq] at h
    show (if j = k then x else ε.gave j) = _
    rw [ite_eq_right (by omega)]; rfl
  | .low w a, h => congrArg (lowOf w) (V.val_with (v := a) h)
  | .bin op a b, h => by
    simp only [V.before, Bool.and_eq_true] at h
    simp only [V.val, V.val_with h.1, V.val_with h.2]

theorem look_before {k : Nat} {w : MemWidth} {r o : Nat} {v : V} : ∀ {l : List Cell}, l.all (fun c => match c with | .word _ _ _ v => v.before k | _ => true) = true →
    Sym.look w r o l = some v → v.before k = true
  | [], _, h => by cases h; rfl
  | .word w' r' o' u :: l, b, h => by
    simp only [List.all_cons, Bool.and_eq_true] at b
    simp only [Sym.look_word, Sym.look_gone, Sym.look_tail] at h
    split at h
    · split at h
      · split at h <;> cases h <;> exact b.1
      · split at h
        · exact look_before b.2 h
        · cases h
    · exact look_before b.2 h
  | .gone .. :: l, b, h | .tail .. :: l, b, h => by
    simp only [List.all_cons, Bool.and_eq_true] at b
    simp only [Sym.look_word, Sym.look_gone, Sym.look_tail] at h
    split at h
    · cases h
    · exact look_before b.2 h

theorem Holds.give (H : Holds ε U s g) (sc : s.scoped = true) {r o : Nat} (hr : r ∈ U) (ho : o + 8 ≤ room r) :
    Holds (ε.with s.given ((g.load .b8 (ε.at_ r o)).getD 0)) U (s.give r o) g := by
  simp only [Sym.scoped, Bool.and_eq_true] at sc
  refine ⟨H.flat, H.flat0, H.lay, fun w r' o' v hr' ho' hl x hx => ?_, H.frame.mono fun x hx => List.mem_cons_of_mem _ hx, fun f hf => ?_⟩
  · have go : Sym.look w r' o' s.cells = some v → x = v.val (ε.with s.given ((g.load .b8 (ε.at_ r o)).getD 0)) := fun h => by
      rw [V.val_with (look_before sc.1 h)]; exact H.reads w r' o' v hr' ho' h x hx
    simp only [Sym.give, Sym.look_word, Sym.look_gone, Sym.look_tail] at hl
    split at hl
    · rename_i e
      split at hl
      · rename_i e'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at e'
        obtain ⟨rfl, rfl⟩ := e'
        subst e
        cases hl
        show x = if s.given = s.given then (g.load .b8 (ε.at_ r' o')).getD 0 else _
        rw [ite_eq_left rfl]
        rw [show g.load .b8 (ε.at_ r' o') = some x from hx]; rfl
      · split at hl
        · exact go hl
        · cases hl
    · exact go hl
  · obtain ⟨p, hp, k⟩ := H.facts f hf
    have b := List.all_eq_true.mp (List.all_eq_true.mp sc.2 f hf) p hp
    simp only [Bool.and_eq_true] at b
    refine ⟨p, hp, ?_⟩
    show evalJcc64 _ _ _ = _
    rw [V.val_with b.1, V.val_with b.2]; exact k

/-! ## Where a handler begins -/

/-- The state of a handler that has `c` accounts, of which number `i` is number `who i`: itself, or one before it that is the same. -/
def start (c : Nat) (who : Nat → Nat) : Sym :=
  ⟨.word .b8 0 (countAt - heap) (.lit (.ofNat c)) :: .word .b8 0 (dataAt - heap) (.ptr rData 0) :: .word .b8 0 (idAt - heap) (.ptr rProg 0) ::
    (List.range c).map fun i => .word .b8 0 (table + 8 * i - heap) (.ptr (who i + 1) 0), [], 0⟩

/-- The regions it has. -/
def regions (c : Nat) (who : Nat → Nat) : List Nat := 0 :: rData :: rProg :: (List.range c).filterMap fun i => if who i = i then some (i + 1) else none

def extOf (L : Nat → Nat) (r : Nat) : Nat := if r = 0 ∨ r = rData ∨ r = rProg then room r else span (L (r - 1))

def baseOf (A : Nat → Nat) (D l r : Nat) : Nat := if r = 0 then heap else if r = rData then D else if r = rProg then D + l else A (r - 1)

/-- Which accounts are the same: `who i` is the first that number `i` is, and the firsts are different. -/
structure Same (c : Nat) (A : Nat → Nat) (who : Nat → Nat) : Prop where
  first : ∀ i, i < c → who i ≤ i ∧ who (who i) = who i ∧ A i = A (who i)
  apart : ∀ i j, i < c → j < c → who i = i → who j = j → i ≠ j → A i ≠ A j

theorem mem_regions {c : Nat} {who : Nat → Nat} {r : Nat} : r ∈ regions c who ↔ r = 0 ∨ r = rData ∨ r = rProg ∨ ∃ i, i < c ∧ who i = i ∧ r = i + 1 := by
  simp only [regions, List.mem_cons, List.mem_filterMap, List.mem_range]
  refine or_congr_right (or_congr_right (or_congr_right ⟨?_, ?_⟩))
  · rintro ⟨i, hi, h⟩
    split at h
    · rename_i e; cases h; exact ⟨i, hi, e, rfl⟩
    · cases h
  · rintro ⟨i, hi, e, rfl⟩; exact ⟨i, hi, by simp [e]⟩

/-- The regions of accounts that are not the same lie apart. -/
theorem lay_on {c : Nat} {A L : Nat → Nat} {D l : Nat} {U : List Nat} {g : GuestMem} (w : Walked g c A L D l) (mem : ∀ r ∈ U, r = 0 ∨ r = rData ∨ r = rProg ∨ ∃ i, i < c ∧ r = i + 1)
    (d : ∀ i j, i < c → j < c → i + 1 ∈ U → j + 1 ∈ U → i ≠ j → A i ≠ A j) : Lay (baseOf A D l) (extOf L) U := by
  have few := w.few; have high := w.high; have low := w.low
  have i0 : input = 17179869184 := rfl
  have h0 : heap = 12884901888 := rfl
  have b0 : baseOf A D l 0 = heap := rfl
  have b1 : baseOf A D l rData = D := rfl
  have b2 : baseOf A D l rProg = D + l := rfl
  have bi : ∀ i, i < 32 → baseOf A D l (i + 1) = A i := fun i hi => by
    unfold baseOf rData rProg; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
  have r0 : room 0 = 32768 := rfl
  have r1 : room rData = 65536 := rfl
  have r2 : room rProg = 65536 := rfl
  have ri : ∀ i, i < 32 → room (i + 1) = 10328 := fun i hi => by unfold room; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
  have e0 : extOf L 0 = 32768 := rfl
  have e1 : extOf L rData = 65536 := rfl
  have e2 : extOf L rProg = 65536 := rfl
  have xi : ∀ i, i < 32 → extOf L (i + 1) = L i + 10328 := fun i hi => by
    unfold extOf rData rProg; rw [ite_eq_right (by omega)]; show aData + L i + growth = _; simp only [aData, growth]; omega
  have at_ : ∀ i, i < c → input + 8 ≤ A i ∧ A i + (L i + 10328) ≤ D - 8 := fun i hi => by
    have := w.walk.low i (by omega); have t := w.walk.top i (by omega); simp only [span, aData, growth] at t; omega
  refine ⟨b0, fun r hr => ?_, fun r hr => ?_, fun r hr q' hq ne le => ?_⟩
  · rcases mem r hr with rfl | rfl | rfl | ⟨i, hi, rfl⟩
    · omega
    · omega
    · omega
    · rw [ri i (by omega), xi i (by omega)]; omega
  · rcases mem r hr with rfl | rfl | rfl | ⟨i, hi, rfl⟩
    · omega
    · omega
    · omega
    · rw [bi i (by omega), xi i (by omega)]; have := at_ i hi; omega
  · have rd : rData = 33 := rfl
    have rp : rProg = 34 := rfl
    rcases mem r hr with rfl | rfl | rfl | ⟨i, hi, rfl⟩
    · rcases mem q' hq with rfl | rfl | rfl | ⟨j, hj, rfl⟩
      · exact absurd rfl ne
      · omega
      · omega
      · rw [bi j (by omega)]; have := at_ j hj; omega
    · omega
    · omega
    · rw [bi i (by omega), xi i (by omega)]
      have := at_ i hi
      rcases mem q' hq with rfl | rfl | rfl | ⟨j, hj, rfl⟩
      · omega
      · omega
      · omega
      · rw [bi j (by omega), xi j (by omega)]
        have n := d i j hi hj hr hq (fun e => ne (by rw [e]))
        have := w.walk.apart i j (by omega) (by omega)
        simp only [span, aData, growth] at this
        omega

theorem lay_of {c : Nat} {A L : Nat → Nat} {D l : Nat} {who : Nat → Nat} {g : GuestMem} (w : Walked g c A L D l) (q : Same c A who) : Lay (baseOf A D l) (extOf L) (regions c who) :=
  lay_on w (fun r hr => (mem_regions.1 hr).imp_right (.imp_right (.imp_right fun ⟨i, h1, _, h2⟩ => ⟨i, h1, h2⟩))) fun i j hi hj mi mj ne => by
    have own : ∀ {i}, i < c → i + 1 ∈ regions c who → who i = i := fun {i} hi h => by
      have few := w.few
      have rd : rData = 33 := rfl
      have rp : rProg = 34 := rfl
      rcases mem_regions.1 h with h | h | h | ⟨k, -, e, h⟩
      · omega
      · omega
      · omega
      · obtain rfl : i = k := by omega
        exact e
    exact q.apart i j hi hj (own hi mi) (own hj mj) ne

theorem look_words {w : MemWidth} {o : Nat} {v : V} : ∀ {l : List (Nat × V)} {cs : List Cell}, Sym.look w 0 o (l.map (fun x => .word .b8 0 x.1 x.2) ++ cs) = some v → (∃ x ∈ l, x.1 = o ∧ w = .b8 ∧ x.2 = v) ∨ Sym.look w 0 o cs = some v
  | [], _, h => .inr h
  | y :: l, cs, h => by
    simp only [List.map_cons, List.cons_append, Sym.look_word, Sym.look_gone, Sym.look_tail, ite_true] at h
    split at h
    · rename_i e
      simp only [Bool.and_eq_true, decide_eq_true_eq] at e
      obtain ⟨rfl, rfl⟩ := e
      cases h; exact .inl ⟨y, List.mem_cons_self, rfl, rfl, rfl⟩
    · split at h
      · rcases look_words h with ⟨x, hx, r⟩ | r
        · exact .inl ⟨x, List.mem_cons_of_mem _ hx, r⟩
        · exact .inr r
      · cases h

/-- **A handler begins in the state `start`.** -/
theorem start_holds {c : Nat} {A L : Nat → Nat} {D l : Nat} {who : Nat → Nat} {g : GuestMem} (F : Flat g) (w : Walked g c A L D l) (q : Same c A who) :
    Holds ⟨baseOf A D l, extOf L, fun _ => 0, g⟩ (regions c who) (start c who) g := by
  have few := w.few
  have t0 : table = 12884901920 := rfl
  have h0 : heap = 12884901888 := rfl
  have c0 : countAt = 12884901888 := rfl
  have d0 : dataAt = 12884901896 := rfl
  have p0 : idAt = 12884901912 := rfl
  let ws : List (Nat × V) := (countAt - heap, .lit (.ofNat c)) :: (dataAt - heap, .ptr rData 0) :: (idAt - heap, .ptr rProg 0) :: (List.range c).map fun i => (table + 8 * i - heap, .ptr (who i + 1) 0)
  have cells : (start c who).cells = ws.map (fun x => .word .b8 0 x.1 x.2) ++ [] := by
    simp only [start, ws, List.map_cons, List.map_map, List.append_nil]; rfl
  have true_ : ∀ x ∈ ws, x.1 + 8 ≤ 32768 ∧ wd g (heap + x.1) = some (x.2.val ⟨baseOf A D l, extOf L, fun _ => 0, g⟩) := by
    intro x hx
    simp only [ws, List.mem_cons, List.mem_map, List.mem_range] at hx
    rcases hx with rfl | rfl | rfl | ⟨i, hi, rfl⟩
    · exact ⟨by simp only; omega, w.count⟩
    · exact ⟨by simp only; omega, w.data⟩
    · exact ⟨by simp only; omega, w.prog⟩
    · refine ⟨by simp only; omega, ?_⟩
      simp only [show heap + (table + 8 * i - heap) = table + 8 * i by omega]
      rw [w.walk.table i hi, (q.first i hi).2.2]
      have := (q.first i hi).1
      show _ = some (UInt64.ofNat (baseOf A D l (who i + 1) + 0))
      rw [show baseOf A D l (who i + 1) = A (who i) by unfold baseOf rData rProg; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; rfl]; rfl
  refine ⟨F, F, lay_of w q, fun wd' r o v hr ho hl x hx => ?_, .refl F, fun f hf => by cases hf⟩
  by_cases e : r = 0
  · subst e
    rw [cells] at hl
    rcases look_words hl with ⟨y, hy, rfl, rfl, rfl⟩ | h
    · have := (true_ y hy).2
      rw [show wd g (heap + y.1) = some x from hx] at this
      exact Option.some.inj this
    · cases h; show x = (g.load wd' _).getD 0; rw [show g.load wd' _ = some x from hx]; rfl
  · have : ∀ (l : List (Nat × V)), Sym.look wd' r o (l.map (fun x => .word .b8 0 x.1 x.2) ++ []) = some (.old wd' r o) := fun l => by
      induction l with
      | nil => rfl
      | cons y l ih => simp only [List.map_cons, List.cons_append, Sym.look_word, Sym.look_gone, Sym.look_tail, e, ite_false]; exact ih
    rw [cells, this] at hl
    cases hl; show x = (g.load wd' _).getD 0; rw [show g.load wd' _ = some x from hx]; rfl

/-! ## Through the calls that write where their arguments say -/

/-- Which arguments of a function say where it writes, and how many bytes there; none for the most that a region has. `sol_memset_` and `sol_memcpy_` write as many as their third argument. -/
def writesOf (name : UInt32) (us : List V) : Option (List (Nat × Option Nat)) :=
  if name = sysMemset ∨ name = sysMemcpy then
    match us with
    | [_, _, .lit n] => some [(0, some n.toNat)]
    | [.ptr r o, _, .old .b8 r' o'] => if r = r' ∧ o' = aLen ∧ o = aData ∧ 1 ≤ r ∧ r ≤ 32 then some [(0, none)] else none
    | _ => none
  else (outArgs name).map (·.map fun x => (x.1, some x.2))

/-- What the vault asks of the runtime's functions of memory: they write the bytes they are told to. -/
structure Tidy' (S : Runtime) : Prop where
  tidy : Tidy S
  moves : ∀ name a b n g r g', name = sysMemset ∨ name = sysMemcpy → Flat g → S name [a, b, n] g = some (r, g') → Keeps [(a.toNat, n.toNat)] g g'
  /-- `sol_memmove_`, `sol_memcmp_`, `sol_curve_validate_point`. -/
  slides : ∀ a b n g r g', Flat g → S 0x434371f8 [a, b, n] g = some (r, g') → Keeps [(a.toNat, n.toNat)] g g'
  compares : ∀ a b n o g r g', Flat g → S 0x5fdcde31 [a, b, n, o] g = some (r, g') → Keeps [(o.toNat, 4)] g g'
  points : ∀ a b c g r g', Flat g → S 0xaa2607ca [a, b, c] g = some (r, g') → Keeps [] g g'

/-- Which words of what it wrote are noted. -/
def notesOf (name : UInt32) : List (Nat × Nat) :=
  if name = sysClock then [(0, 0), (0, 32)] else if name = sysKeccak then [(2, 0), (2, 8), (2, 16), (2, 24)] else
  if name = sysFindPda ∨ name = sysCreatePda then [(3, 0), (3, 8), (3, 16), (3, 24)] else if name = sysRent then [(0, 0), (0, 8)] else []

/-- One call: of what, with what, from which state, and the places of the words that were noted, the first of them number `given`. -/
structure Call where
  name : UInt32
  args : List V
  cells : List Cell
  given : Nat
  notes : List (Nat × Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The runtime was called so, and gave those words. -/
def Call.holds (S : Runtime) (ε : Env) (U : List Nat) (c : Call) : Prop :=
  ∃ g m, Holds ε U ⟨c.cells, [], c.given⟩ g ∧ S c.name (c.args.map (V.val ε)) g = some (0, m) ∧ ∀ j r o, c.notes[j]? = some (r, o) → ε.gave (c.given + j) = (m.load .b8 (ε.at_ r o)).getD 0

def Call.scoped (n : Nat) (c : Call) : Bool :=
  c.args.all (·.before c.given) && c.cells.all (fun c' => match c' with | .word _ _ _ v => v.before c.given | _ => true) && decide (c.given + c.notes.length ≤ n)

/-- Where the arguments say. -/
def placeOf (U : List Nat) (us : List V) (i o : Nat) : Option (Nat × Nat) := (us[i]?).bind fun u => locOf U .b8 u o

structure After where
  sym : Sym
  log : List Call
  rest : List Stm
  deriving DecidableEq, Repr, Inhabited

/-- The state after a call that writes where its arguments say. -/
def call (U : List Nat) (a : After) : Option After :=
  match a.rest with
  | .sys name args :: k => do
    let us ← symArgs U a.sym.cells args
    let ws ← writesOf name us
    let outs ← ws.mapM fun (i, n) => (us[i]?).bind fun u => (locOf U .b1 u 0).map fun (r, p) => (⟨r, p, n⟩ : Span)
    let notes ← (notesOf name).mapM fun (i, o) => placeOf U us i o
    if outs.all (·.fits U) && a.sym.scoped && us.all (·.before a.sym.given) && a.log.all (·.scoped a.sym.given) then
      some ⟨notes.foldl (fun s x => s.give x.1 x.2) (a.sym.lose outs), ⟨name, us, a.sym.cells, a.sym.given, notes⟩ :: a.log, k⟩
    else none
  | _ => none

/-- Run on through such calls, `m` of them at most in a row; it stops where `run` does and the call is of another function. -/
def through (U : List Nat) (fs : List Stm) (stops : List Nat) (n : Nat) : Nat → After → Option (List After)
  | 0, _ => none
  | m + 1, a => do
    let outs ← run U fs stops n a.rest a.sym
    (outs.foldr (fun o acc => do
      let acc ← acc
      let b : After := ⟨o.1, a.log, o.2⟩
      match call U b with
      | some b => (through U fs stops n m b).map (· ++ acc)
      | none => some (b :: acc)) (some []))

theorem Lay.at_ext (L : Lay ε.base ε.ext U) {r o : Nat} (hr : r ∈ U) (ho : o ≤ room r) : (ε.at_ r o).toNat = ε.base r + o := at_nat L hr (n := 0) ho

/-- Two memories of names that agree on the words given before. -/
structure Env.Grows (ε ε' : Env) (n : Nat) : Prop where
  base : ε'.base = ε.base
  ext : ε'.ext = ε.ext
  g0 : ε'.g0 = ε.g0
  gave : ∀ j, j < n → ε'.gave j = ε.gave j

theorem Env.Grows.refl (ε : Env) (n : Nat) : ε.Grows ε n := ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
theorem Env.Grows.trans {a b c : Env} {n m : Nat} (x : a.Grows b n) (y : b.Grows c m) (h : n ≤ m) : a.Grows c n :=
  ⟨y.base.trans x.base, y.ext.trans x.ext, y.g0.trans x.g0, fun j hj => (y.gave j (by omega)).trans (x.gave j hj)⟩

theorem Env.Grows.val {ε ε' : Env} {n : Nat} (G : ε.Grows ε' n) : ∀ {v : V}, v.before n = true → v.val ε' = v.val ε
  | .lit _, _ => rfl
  | .ptr r o, _ => by show UInt64.ofNat (ε'.base r + o) = _; rw [G.base]; rfl
  | .old w r o, _ => by show (ε'.g0.load w (.ofNat (ε'.base r + o))).getD 0 = _; rw [G.base, G.g0]; rfl
  | .new j, h => G.gave j (by simpa [V.before] using h)
  | .low w a, h => congrArg (lowOf w) (Env.Grows.val G (v := a) h)
  | .bin op a b, h => by
    simp only [V.before, Bool.and_eq_true] at h
    simp only [V.val, Env.Grows.val G h.1, Env.Grows.val G h.2]

theorem Env.Grows.holds {ε ε' : Env} {n : Nat} (G : ε.Grows ε' n) (H : Holds ε U s g) (c : s.cells.all (fun c => match c with | .word _ _ _ v => v.before n | _ => true) = true)
    (f : s.facts.all (fun l => l.all fun f => f.a.before n && f.b.before n) = true) : Holds ε' U s g := by
  refine ⟨H.flat, by rw [G.g0]; exact H.flat0, by rw [G.base, G.ext]; exact H.lay, fun w r o v hr ho hl x hx => ?_, by rw [G.base, G.ext, G.g0]; exact H.frame, fun q hq => ?_⟩
  · rw [G.val (look_before c hl)]
    refine H.reads w r o v hr ho hl x ?_
    rw [← hx]; show _ = g.load w (.ofNat (ε'.base r + o)); rw [G.base]; rfl
  · obtain ⟨p, hp, k⟩ := H.facts q hq
    have := List.all_eq_true.mp (List.all_eq_true.mp f q hq) p hp
    simp only [Bool.and_eq_true] at this
    refine ⟨p, hp, ?_⟩
    show evalJcc64 _ _ _ = _
    rw [G.val this.1, G.val this.2]; exact k

theorem Env.Grows.call {ε ε' : Env} {n : Nat} (G : ε.Grows ε' n) {c : Call} (sc : c.scoped n = true) (h : c.holds S ε U) : c.holds S ε' U := by
  obtain ⟨g, m, H, e, k⟩ := h
  simp only [Call.scoped, Bool.and_eq_true, decide_eq_true_eq] at sc
  have G' : ε.Grows ε' c.given := ⟨G.base, G.ext, G.g0, fun j hj => G.gave j (by omega)⟩
  refine ⟨g, m, G'.holds H sc.1.2 rfl, ?_, fun j r o hj => ?_⟩
  · rw [← e]; congr 1
    exact List.map_congr_left fun v hv => G'.val (List.all_eq_true.mp sc.1.1 v hv)
  · have := (List.getElem?_eq_some_iff.1 hj).1
    rw [G.gave _ (by omega), k j r o hj]
    show _ = (m.load .b8 (.ofNat (ε'.base r + o))).getD 0; rw [G.base]; rfl

theorem before_mono {n m : Nat} (h : n ≤ m) : ∀ {v : V}, v.before n = true → v.before m = true
  | .lit _, _ | .ptr .., _ | .old .., _ => rfl
  | .new j, q => by simp only [V.before, decide_eq_true_eq] at *; omega
  | .low _ a, q => before_mono (v := a) h q
  | .bin _ a b, q => by simp only [V.before, Bool.and_eq_true] at *; exact ⟨before_mono h q.1, before_mono h q.2⟩

theorem give_scoped {r o : Nat} (sc : s.scoped = true) : (s.give r o).scoped = true := by
  simp only [Sym.scoped, Sym.give, List.all_cons, Bool.and_eq_true, List.all_eq_true] at *
  refine ⟨⟨by simp [V.before], fun x hx => ?_⟩, fun f hf => ?_⟩
  · have := sc.1 x hx; split at this
    · exact before_mono (by omega) this
    · rfl
  · intro p hp; exact ⟨before_mono (by omega) (sc.2 f hf p hp).1, before_mono (by omega) (sc.2 f hf p hp).2⟩

/-- Words noted one after another. -/
theorem gives_ok : ∀ (l : List (Nat × Nat)) {s : Sym} {ε : Env}, Holds ε U s g → s.scoped = true → (∀ x ∈ l, x.1 ∈ U ∧ x.2 + 8 ≤ room x.1) →
    ∃ ε', ε.Grows ε' s.given ∧ Holds ε' U (l.foldl (fun s x => s.give x.1 x.2) s) g ∧ (l.foldl (fun s x => s.give x.1 x.2) s).scoped = true ∧
      (l.foldl (fun s x => s.give x.1 x.2) s).given = s.given + l.length ∧ ∀ j r o, l[j]? = some (r, o) → ε'.gave (s.given + j) = (g.load .b8 (ε.at_ r o)).getD 0
  | [], s, ε, H, sc, _ => ⟨ε, .refl _ _, H, sc, rfl, fun j r o h => by simp at h⟩
  | (r, o) :: l, s, ε, H, sc, ok => by
    have h0 := ok _ List.mem_cons_self
    have G1 : ε.Grows (ε.with s.given ((g.load .b8 (ε.at_ r o)).getD 0)) s.given := ⟨rfl, rfl, rfl, fun j hj => by
      show (if j = s.given then _ else ε.gave j) = _; rw [ite_eq_right (by omega)]⟩
    obtain ⟨ε', G, H', sc', n, k⟩ := gives_ok l (H.give sc h0.1 h0.2) (give_scoped sc) fun x hx => ok x (List.mem_cons_of_mem _ hx)
    refine ⟨ε', G1.trans G (by show _ ≤ s.given + 1; omega), H', sc', by rw [List.foldl_cons, n]; show s.given + 1 + _ = _; rw [List.length_cons]; omega, fun j r' o' hj => ?_⟩
    cases j with
    | zero =>
      cases hj
      rw [Nat.add_zero, G.gave _ (by show _ < s.given + 1; omega)]
      show (if s.given = s.given then _ else _) = _; rw [ite_eq_left rfl]
    | succ j =>
      have := k j r' o' (by simpa using hj)
      rw [show s.given + (j + 1) = (s.give r o).given + j by show _ = s.given + 1 + j; omega, this]; rfl

theorem place_of (L : Lay ε.base ε.ext U) {us : List V} {i o r p : Nat} (h : placeOf U us i o = some (r, p)) : r ∈ U ∧ p + 8 ≤ room r := by
  simp only [placeOf, Option.bind_eq_some_iff] at h
  obtain ⟨u, -, hl⟩ := h
  exact ⟨(loc_val (ε := ε) L hl).1, (loc_val (ε := ε) L hl).2.1⟩

theorem mapM_all {α β : Type} {f : α → Option β} {P : β → Prop} : ∀ {l : List α} {l' : List β}, l.mapM f = some l' → (∀ a b, f a = some b → P b) → ∀ b ∈ l', P b
  | [], _, h, _, b, hb => by cases h; cases hb
  | a :: l, l', h, q, b, hb => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨x, hx, xs, hs, rfl⟩ := h
    rcases List.mem_cons.1 hb with rfl | hb
    · exact q _ _ hx
    · exact mapM_all hs q b hb

/-- What the lengths of the accounts say of the regions: the word at `aLen` of one, when the handler begins, is its data's length. -/
def Env.Long (ε : Env) (U : List Nat) : Prop := ∀ r ∈ U, 1 ≤ r → r ≤ 32 → aData + ((ε.g0.load .b8 (ε.at_ r aLen)).getD 0).toNat ≤ ε.ext r

theorem writes_ok (T : Tidy' S) (H : Holds ε U s g) (len : ε.Long U) {name : UInt32} {us : List V} {ws : List (Nat × Option Nat)} {outs : List Span} {m : GuestMem} (hw : writesOf name us = some ws)
    (ho : (ws.mapM fun (i, n) => (us[i]?).bind fun u => (locOf U .b1 u 0).map fun (r, p) => (⟨r, p, n⟩ : Span)) = some outs) (fit : outs.all (·.fits U) = true)
    (hs : S name (us.map (V.val ε)) g = some (0, m)) : Keeps (outs.map (·.range ε.base ε.ext)) g m := by
  have one : ∀ {i : Nat} {n : Option Nat} {x : Span}, ((us[i]?).bind fun u => (locOf U .b1 u 0).map fun (r, p) => (⟨r, p, n⟩ : Span)) = some x → x.fits U = true →
      ∃ u, us[i]? = some u ∧ (u.val ε).toNat = ε.base x.r + x.o ∧ x.n = n ∧ locOf U .b1 u 0 = some (x.r, x.o) := by
    intro i n x h f
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨u, hu, ⟨r, p⟩, hl, rfl⟩ := h
    simp only [Span.fits, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at f
    obtain ⟨h1, h2, h3⟩ := loc_val (ε := ε) H.lay hl
    rw [off_zero, UInt64.add_zero] at h3
    exact ⟨u, hu, by rw [h3, at_nat H.lay h1 (n := size .b1) h2], rfl, hl⟩
  unfold writesOf at hw
  split at hw
  · rename_i nm
    split at hw
    · rename_i a b n
      cases hw
      simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.pure_def, Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq] at ho
      obtain ⟨x, hx, rfl⟩ := ho
      simp only [List.all_cons, List.all_nil, Bool.and_true] at fit
      obtain ⟨u, hu, e, en, -⟩ := one (by simpa only [Option.bind_eq_some_iff] using hx) fit
      cases hu
      have K := T.moves name _ _ _ g 0 m nm H.flat hs
      obtain ⟨r, p, n'⟩ := x
      cases en
      simp only [e] at K; exact K
    · rename_i r o b r' o'
      split at hw
      · rename_i c
        obtain ⟨rfl, rfl, rfl, c1, c2⟩ := c
        cases hw
        simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.pure_def, Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq] at ho
        obtain ⟨x, hx, rfl⟩ := ho
        simp only [List.all_cons, List.all_nil, Bool.and_true] at fit
        obtain ⟨u, hu, e, en, hl⟩ := one (by simpa only [Option.bind_eq_some_iff] using hx) fit
        cases hu
        have K := T.moves name _ _ _ g 0 m nm H.flat hs
        obtain ⟨q, p, n'⟩ := x
        cases en
        obtain ⟨h1, -, -⟩ := loc_val (ε := ε) H.lay hl
        have qr : q = r := by
          unfold locOf at hl; simp only [show (0 : Nat) < 32768 from by decide, ite_true] at hl
          split at hl
          · cases hl; rfl
          · cases hl
        have po : p = aData := by
          unfold locOf at hl; simp only [show (0 : Nat) < 32768 from by decide, ite_true] at hl
          split at hl
          · cases hl; rfl
          · cases hl
        subst qr; subst po
        have ll := len q h1 c1 c2
        refine K.widen fun w hw => ⟨_, List.mem_singleton_self _, ?_⟩
        cases List.mem_singleton.1 hw
        simp only at e ⊢
        rw [e]
        show ε.base q + aData ≤ _ ∧ _ + ((ε.g0.load .b8 (ε.at_ q aLen)).getD 0).toNat ≤ ε.base q + aData + (ε.ext q - aData)
        omega
      · cases hw
    · cases hw
  · simp only [Option.map_eq_some_iff] at hw
    obtain ⟨l, hl, rfl⟩ := hw
    have K := T.tidy name _ l g 0 m H.flat hl hs
    have : ∀ (l : List (Nat × Nat)) (outs : List Span), ((l.map fun x => (x.1, some x.2)).mapM fun (i, n) => (us[i]?).bind fun u => (locOf U .b1 u 0).map fun (r, p) => (⟨r, p, n⟩ : Span)) = some outs →
        outs.all (·.fits U) = true → (l.map fun (i, n) => (((us.map (V.val ε)).getD i 0).toNat, n)) = outs.map (·.range ε.base ε.ext) := by
      intro l
      induction l with
      | nil => intro outs h _; cases h; rfl
      | cons x l ih =>
        intro outs h f
        simp only [List.map_cons, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
        obtain ⟨y, hy, ys, hs, rfl⟩ := h
        simp only [List.all_cons, Bool.and_eq_true] at f
        obtain ⟨u, hu, e, en, -⟩ := one (by simpa only [Option.bind_eq_some_iff] using hy) f.1
        simp only [List.map_cons, ih ys hs f.2, List.cons.injEq, and_true]
        have gd : (us.map (V.val ε)).getD x.1 0 = u.val ε := by simp [List.getD_eq_getElem?_getD, hu]
        obtain ⟨r, p, n'⟩ := y
        cases en
        rw [gd, e]; rfl
    rw [this l outs ho fit] at K
    exact K

theorem call_ok (T : Tidy' S) {a b : After} (h : call U a = some b) (H : Holds ε U a.sym g) (len : ε.Long U) (l : ∀ c ∈ a.log, c.holds S ε U) (r : Runs S fs a.rest g g') :
    ∃ ε' m, ε.Grows ε' a.sym.given ∧ Holds ε' U b.sym m ∧ (∀ c ∈ b.log, c.holds S ε' U) ∧ Runs S fs b.rest m g' ∧ a.sym.given ≤ b.sym.given := by
  unfold call at h
  split at h
  · rename_i name args k e
    rw [e] at r
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨us, hu, ws, hw, outs, ho, notes, hn, h⟩ := h
    split at h
    · rename_i c
      simp only [Bool.and_eq_true] at c
      obtain ⟨⟨⟨fit, sc⟩, ua⟩, la⟩ := c
      cases h
      obtain ⟨vs, m, hv, hs, r⟩ := r.sys
      rw [symArgs_val H hu hv] at hs
      have K := writes_ok T H len hw ho fit hs
      have H1 := H.lose fit K
      have sc1 : (a.sym.lose outs).scoped = true := by
        simp only [Sym.scoped, Sym.lose, List.all_append, Bool.and_eq_true] at sc ⊢
        refine ⟨⟨List.all_eq_true.mpr fun x hx => ?_, sc.1⟩, sc.2⟩
        obtain ⟨⟨q, p, n⟩, -, rfl⟩ := List.mem_map.1 hx
        cases n <;> rfl
      have ok := mapM_all (P := fun x : Nat × Nat => x.1 ∈ U ∧ x.2 + 8 ≤ room x.1) hn fun _ x hx => place_of (ε := ε) H.lay (r := x.1) (p := x.2) hx
      obtain ⟨ε', G, H2, -, n, given⟩ := gives_ok notes H1 sc1 ok
      have G : ε.Grows ε' a.sym.given := G
      refine ⟨ε', m, G, H2, fun c hc => ?_, r, (show _ ≤ _ from n ▸ Nat.le_add_right _ _)⟩
      rcases List.mem_cons.1 hc with rfl | hc
      · simp only [Sym.scoped, Bool.and_eq_true] at sc
        refine ⟨g, m, G.holds (s := ⟨a.sym.cells, [], a.sym.given⟩) ⟨H.flat, H.flat0, H.lay, H.reads, H.frame, fun _ h => by cases h⟩ sc.1 rfl, ?_, fun j r o hj => ?_⟩
        · rw [← hs]; congr 1; exact List.map_congr_left fun v hv => G.val (List.all_eq_true.mp ua v hv)
        · rw [show (Call.given _ + j) = (a.sym.lose outs).given + j from rfl, given j r o hj]
          show _ = (m.load .b8 (.ofNat (ε'.base r + o))).getD 0; rw [G.base]; rfl
      · exact G.call (List.all_eq_true.mp la c hc) (l c hc)
    · cases h
  · cases h

/-- **The machine's memory is one of the states that a run through such calls comes to**, and the runtime was called as the log says. -/
theorem through_sound (T : Tidy' S) {stops : List Nat} {n : Nat} : ∀ (m : Nat) {a : After} {outs : List After} {ε : Env} {g : GuestMem}, through U fs stops n m a = some outs → Holds ε U a.sym g → ε.Long U →
    (∀ c ∈ a.log, c.holds S ε U) → Runs S fs a.rest g g' → ∃ o ∈ outs, ∃ ε' u, ε'.base = ε.base ∧ ε'.ext = ε.ext ∧ ε'.g0 = ε.g0 ∧ Holds ε' U o.sym u ∧ (∀ c ∈ o.log, c.holds S ε' U) ∧ Runs S fs o.rest u g'
  | 0, _, _, _, _, h, _, _, _, _ => by cases h
  | m + 1, a, outs, ε, g, h, H, len, l, r => by
    simp only [through, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨os, ho, h⟩ := h
    obtain ⟨o, hm, u, Hu, ru⟩ := run_sound n _ _ ho H r
    have fold : ∀ (os : List (Sym × List Stm)) (outs : List After), os.foldr (fun o acc => acc.bind fun acc => match call U ⟨o.1, a.log, o.2⟩ with
        | some b => (through U fs stops n m b).map (· ++ acc) | none => some (⟨o.1, a.log, o.2⟩ :: acc)) (some []) = some outs → o ∈ os →
        (∃ b l', call U ⟨o.1, a.log, o.2⟩ = some b ∧ through U fs stops n m b = some l' ∧ ∀ x ∈ l', x ∈ outs) ∨ ⟨o.1, a.log, o.2⟩ ∈ outs := by
      intro os
      induction os with
      | nil => intro _ _ h; cases h
      | cons x os ih =>
        intro outs h hx
        simp only [List.foldr_cons, Option.bind_eq_some_iff] at h
        obtain ⟨acc, ha, h⟩ := h
        rcases List.mem_cons.1 hx with rfl | hx
        · split at h
          · rename_i b hb
            simp only [Option.map_eq_some_iff] at h
            obtain ⟨l', hl', rfl⟩ := h
            exact .inl ⟨b, l', hb, hl', fun x hx => List.mem_append_left _ hx⟩
          · cases h; exact .inr List.mem_cons_self
        · have more : ∀ y ∈ acc, y ∈ outs := by
            split at h
            · simp only [Option.map_eq_some_iff] at h
              obtain ⟨l', -, rfl⟩ := h; exact fun y hy => List.mem_append_right _ hy
            · cases h; exact fun y hy => List.mem_cons_of_mem _ hy
          rcases ih acc ha hx with ⟨b, l', h1, h2, h3⟩ | h1
          · exact .inl ⟨b, l', h1, h2, fun x hx => more x (h3 x hx)⟩
          · exact .inr (more _ h1)
    rcases fold os outs h hm with ⟨b, l', h1, h2, h3⟩ | h1
    · obtain ⟨ε1, u1, G, H1, l1, r1, -⟩ := call_ok T h1 Hu len l ru
      have len1 : ε1.Long U := by
        unfold Env.Long Env.at_; rw [G.base, G.ext, G.g0]; exact len
      obtain ⟨o', ho', ε2, u2, e1, e2, e3, H2, l2, r2⟩ := through_sound T m h2 H1 len1 l1 r1
      exact ⟨o', h3 o' ho', ε2, u2, e1.trans G.base, e2.trans G.ext, e3.trans G.g0, H2, l2, r2⟩
    · exact ⟨_, h1, ε, u, rfl, rfl, rfl, Hu, l, ru⟩

theorem Runs.one {s : Stm} {n d : Nat} (h : s.eval S fs n d g = .ok g') : Runs S fs [s] g g' := ⟨n, d, g', h, rfl⟩

/-- A word of the memory after a run, where the list answers for it. -/
theorem Holds.field (H : Holds ε U s g) {w : MemWidth} {r o : Nat} {v : V} {y : UInt64} (hr : r ∈ U) (ho : o + size w ≤ room r) (hl : Sym.look w r o s.cells = some v)
    (there : ε.g0.load w (ε.at_ r o) = some y) : g.load w (ε.at_ r o) = some (v.val ε) := by
  cases h : g.load w (ε.at_ r o) with
  | some x => rw [H.reads w r o v hr ho hl x h]
  | none =>
    exfalso
    have rd := H.frame.rd
    by_cases q : Readable g (ε.at_ r o) (size w)
    · rw [load_word H.flat q] at h; cases h
    · refine q ?_
      unfold Readable; rw [rd]
      exact (load_some H.flat0 there).1

/-- What was found holds. -/
theorem Holds.fact (H : Holds ε U s g) {f : Fact} (h : [f] ∈ s.facts) : f.holds ε := by
  obtain ⟨f', hf, k⟩ := H.facts _ h
  cases List.mem_singleton.1 hf; exact k

/-- What comes of a run, as a constant: the only state it comes to. -/
def only (x : Option (List After)) : After := match x with | some [o] => o | _ => default

theorem start_long {c : Nat} {A L : Nat → Nat} {D l : Nat} {who : Nat → Nat} {g : GuestMem} (w : Walked g c A L D l) : Env.Long ⟨baseOf A D l, extOf L, fun _ => 0, g⟩ (regions c who) := by
  intro r hr h1 h2
  have few := w.few
  rcases mem_regions.1 hr with rfl | rfl | rfl | ⟨i, hi, -, rfl⟩
  · omega
  · simp [rData] at h2
  · simp [rProg] at h2
  · have e : (g.load .b8 (.ofNat (baseOf A D l (i + 1) + aLen))).getD 0 = .ofNat (L i) := by
      rw [show baseOf A D l (i + 1) = A i by unfold baseOf rData rProg; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; rfl]
      rw [show g.load .b8 (.ofNat (A i + aLen)) = some (.ofNat (L i)) from w.walk.len i hi]; rfl
    show aData + ((g.load .b8 (.ofNat (baseOf A D l (i + 1) + aLen))).getD 0).toNat ≤ extOf L (i + 1)
    have := w.walk.most i hi; simp only [maxLen] at this
    rw [e, lit_toNat (by omega)]
    unfold extOf rData rProg; rw [ite_eq_right (by omega)]
    show aData + L i ≤ aData + L i + growth; omega

end
#assert_std_axioms store_load_low run_sound Holds.lose Holds.give start_holds through_sound
end SolanaLift.Vault
