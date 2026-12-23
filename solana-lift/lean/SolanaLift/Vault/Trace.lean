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
  deriving DecidableEq, Repr, Inhabited

/-- What was found of a test. -/
structure Fact where
  op : JmpCond
  a : V
  b : V
  is : Bool
  deriving DecidableEq, Repr, Inhabited

def Fact.holds (ε : Env) (f : Fact) : Prop := evalJcc64 f.op (f.a.val ε) (f.b.val ε) = f.is

/-- The writes, newest first; what was found; and how many words the runtime gave. -/
structure Sym where
  cells : List Cell
  facts : List Fact
  given : Nat
  deriving DecidableEq, Repr, Inhabited

/-! ## Regions -/

/-- The heap is region 0, the accounts are 1 to 32, the instruction's data 33 and the program's address 34. -/
def rData := 33
def rProg := 34

/-- The bytes of a region that a handler may name. -/
def room (r : Nat) : Nat := if r = 0 then 32768 else if r ≤ 32 then aData + growth else 65536

/-- The regions `U` lie apart, but for the two that nobody writes. -/
structure Lay (base : Nat → Nat) (U : List Nat) : Prop where
  heap : base 0 = Vault.heap
  small : ∀ r ∈ U, base r + room r < 2 ^ 42
  apart : ∀ r ∈ U, ∀ q ∈ U, r ≠ q → r ≤ 32 → base r + room r ≤ base q ∨ base q + room q ≤ base r

/-! ## Reading and writing -/

/-- Whether the `n` bytes at `o` and the `m` at `p` have none in common. -/
def off_ (o n p m : Nat) : Bool := o + n ≤ p || p + m ≤ o

def Sym.look (w : MemWidth) (r o : Nat) : List Cell → Option V
  | [] => some (.old w r o)
  | .word w' r' o' v :: l =>
    if r = r' then
      if o = o' && w = w' then some (if w = .b8 then v else .low w v)
      else if off_ o (size w) o' (size w') then look w r o l else none
    else look w r o l
  | .gone r' o' n :: l => if r = r' && !off_ o (size w) o' n then none else look w r o l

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
  | n + 1, .unless t b :: k, s => do
    let x ← t.a.sym U s.cells
    let y ← t.b.sym U s.cells
    match x, y with
    | .lit u, .lit v => if evalJcc64 t.op u v then run U fs stops n k s else run U fs stops n (b :: k) s
    | x, y => do
      let yes ← run U fs stops n k { s with facts := ⟨t.op, x, y, true⟩ :: s.facts }
      let no ← run U fs stops n (b :: k) { s with facts := ⟨t.op, x, y, false⟩ :: s.facts }
      some (yes ++ no)
  | n + 1, .call f :: k, s => if stops.contains f then some [(s, .call f :: k)] else (fs[f]?).bind fun b => run U fs stops n (b :: k) s
  | _ + 1, s :: k, σ => some [(σ, s :: k)]

/-! ## Meaning -/

/-- The writes as ranges of addresses. -/
def Cell.range (base : Nat → Nat) : Cell → Nat × Nat
  | .word w r o _ => (base r + o, size w)
  | .gone r o n => (base r + o, n)

structure Holds (ε : Env) (U : List Nat) (s : Sym) (g : GuestMem) : Prop where
  flat : Flat g
  lay : Lay ε.base U
  /-- A load that the list answers. -/
  reads : ∀ w r o v, r ∈ U → o + size w ≤ room r → Sym.look w r o s.cells = some v → ∀ x, g.load w (ε.at_ r o) = some x → x = v.val ε
  frame : Keeps (s.cells.map (·.range ε.base)) ε.g0 g
  facts : ∀ f ∈ s.facts, f.holds ε

/-- `k` one after another, each at some depth, from `g` to `g'`. -/
def Runs (S : Runtime) (fs : List Stm) : List Stm → GuestMem → GuestMem → Prop
  | [], g, g' => g' = g
  | s :: k, g, g' => ∃ n d m, s.eval S fs n d g = .ok m ∧ Runs S fs k m g'

section
variable {ε : Env} {U : List Nat} {s : Sym} {g g' : GuestMem} {S : Runtime} {fs : List Stm}

theorem at_nat (L : Lay ε.base U) {r o n : Nat} (hr : r ∈ U) (ho : o + n ≤ room r) : (ε.at_ r o).toNat = ε.base r + o := by
  have := L.small r hr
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

theorem loc_val (L : Lay ε.base U) {w : MemWidth} {a : V} {o r p : Nat} (h : locOf U w a o = some (r, p)) :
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
    simp only [E.val, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    rw [mk_val, sym_val H hu hy, sym_val H ht hz]

/-- Two places of regions that lie apart, or of one where they have no byte in common. -/
theorem apart_at (L : Lay ε.base U) {r o n q p m : Nat} (hr : r ∈ U) (hq : q ∈ U) (w : r ≤ 32 ∨ q ≤ 32) (ho : o + n ≤ room r) (hp : p + m ≤ room q) (d : r = q → off_ o n p m = true) :
    ε.base r + o + n ≤ ε.base q + p ∨ ε.base q + p + m ≤ ε.base r + o := by
  by_cases e : r = q
  · subst e
    have := d rfl
    simp only [off_, Bool.or_eq_true, decide_eq_true_eq] at this; omega
  · rcases w with w | w
    · have := L.apart r hr q hq e w; omega
    · have := L.apart q hq r hr (Ne.symm e) w; omega

/-- **A store is a cell.** -/
theorem Holds.store (H : Holds ε U s g) {w : MemWidth} {r o : Nat} {v : V} (hr : r ∈ U) (wr : r ≤ 32) (ho : o + size w ≤ room r) (h : g.store w (ε.at_ r o) (v.val ε) = some g') :
    Holds ε U { s with cells := .word w r o v :: s.cells } g' := by
  have K := store_keeps H.flat h
  rw [at_nat H.lay hr ho] at K
  refine ⟨K.flat, H.lay, fun w' r' o' v' hr' ho' hl x hx => ?_, ?_, H.facts⟩
  · have go : (r' = r → off_ o' (size w') o (size w) = true) → Sym.look w' r' o' s.cells = some v' → x = v'.val ε := fun d e => by
      refine H.reads w' r' o' v' hr' ho' e x ?_
      rw [← hx]
      refine (K.load H.flat ?_).symm
      intro y hy
      cases List.mem_singleton.1 hy
      rw [at_nat H.lay hr' ho']
      exact apart_at H.lay hr' hr (.inr wr) ho' ho d
    simp only [Sym.look] at hl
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

theorem Holds.found (H : Holds ε U s g) {f : Fact} (h : f.holds ε) : Holds ε U { s with facts := f :: s.facts } g :=
  ⟨H.flat, H.lay, H.reads, H.frame, fun x hx => (List.mem_cons.1 hx).elim (fun e => e ▸ h) (H.facts x)⟩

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
    simp only [run, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, h⟩ := h
    obtain ⟨i, d, m, e, r⟩ := r
    cases i with
    | zero => cases e
    | succ i =>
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
          obtain ⟨o, ho, z⟩ := run_sound n k _ h1 (H.found (f := ⟨t.op, x, y, true⟩) ec) ((on true rfl).1 rfl)
          exact ⟨o, List.mem_append_left _ ho, z⟩
        | false =>
          obtain ⟨o, ho, z⟩ := run_sound n (b :: k) _ h2 (H.found (f := ⟨t.op, x, y, false⟩) ec) ((on false rfl).2 rfl)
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
  | n + 1, .sys .. :: k, s, out, g, h, H, r | n + 1, .loop .. :: k, s, out, g, h, H, r | n + 1, .raw .. :: k, s, out, g, h, H, r => by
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

theorem symArgs_val (H : Holds ε U s g) : ∀ {es : List E} {us : List V}, symArgs U s.cells es = some us → ∀ {vs : List UInt64}, vals g es = some vs → vs = us.map (·.val ε)
  | [], _, h, _, hv => by cases h; cases hv; rfl
  | e :: es, us, h, vs, hv => by
    simp only [symArgs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨u, hu, ws, hw, rfl⟩ := h
    simp only [vals, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hv
    obtain ⟨x, hx, ys, hy, rfl⟩ := hv
    rw [List.map_cons, E.sym_val H hu hx, symArgs_val H hw hy]

/-- A range of bytes in a region. -/
structure Span where
  r : Nat
  o : Nat
  n : Nat
  deriving DecidableEq, Repr, Inhabited

def Span.fits (U : List Nat) (x : Span) : Bool := U.contains x.r && x.r ≤ 32 && x.o + x.n ≤ room x.r
def Span.range (base : Nat → Nat) (x : Span) : Nat × Nat := (base x.r + x.o, x.n)

/-- Nothing is known of these bytes any more. -/
def Sym.lose (s : Sym) (l : List Span) : Sym := { s with cells := l.map (fun x => .gone x.r x.o x.n) ++ s.cells }

theorem look_lose {w : MemWidth} {r o : Nat} {v : V} : ∀ {l : List Span} {cs : List Cell}, Sym.look w r o (l.map (fun x => .gone x.r x.o x.n) ++ cs) = some v →
    Sym.look w r o cs = some v ∧ ∀ x ∈ l, r = x.r → off_ o (size w) x.o x.n = true
  | [], _, h => ⟨h, fun _ h => by cases h⟩
  | y :: l, cs, h => by
    simp only [List.map_cons, List.cons_append, Sym.look] at h
    split at h
    · cases h
    · rename_i q
      obtain ⟨h1, h2⟩ := look_lose h
      refine ⟨h1, fun x hx e => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · simpa [e] using q
      · exact h2 x hx e

theorem Holds.lose (H : Holds ε U s g) {l : List Span} (fit : l.all (·.fits U) = true) (K : Keeps (l.map (·.range ε.base)) g g') : Holds ε U (s.lose l) g' := by
  refine ⟨K.flat, H.lay, fun w r o v hr ho hl x hx => ?_, ?_, H.facts⟩
  · obtain ⟨h1, h2⟩ := look_lose hl
    refine H.reads w r o v hr ho h1 x ?_
    rw [← hx]
    refine (K.load H.flat fun y hy => ?_).symm
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    have f := List.all_eq_true.mp fit z hz
    simp only [Span.fits, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at f
    rw [at_nat H.lay hr ho]
    exact apart_at H.lay hr f.1.1 (.inr f.1.2) ho f.2 (h2 z hz)
  · simp only [Sym.lose, List.map_append, List.map_map]
    refine (H.frame.mono fun x hx => List.mem_append_right _ hx).trans (K.mono fun x hx => List.mem_append_left _ ?_)
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    exact List.mem_map.2 ⟨z, hz, rfl⟩

/-! ### Words that the runtime gave -/

def Sym.scoped (s : Sym) : Bool := s.cells.all (fun c => match c with | .word _ _ _ v => v.before s.given | .gone .. => true) && s.facts.all fun f => f.a.before s.given && f.b.before s.given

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

theorem look_before {k : Nat} {w : MemWidth} {r o : Nat} {v : V} : ∀ {l : List Cell}, l.all (fun c => match c with | .word _ _ _ v => v.before k | .gone .. => true) = true →
    Sym.look w r o l = some v → v.before k = true
  | [], _, h => by cases h; rfl
  | .word w' r' o' u :: l, b, h => by
    simp only [List.all_cons, Bool.and_eq_true] at b
    simp only [Sym.look] at h
    split at h
    · split at h
      · split at h <;> cases h <;> exact b.1
      · split at h
        · exact look_before b.2 h
        · cases h
    · exact look_before b.2 h
  | .gone .. :: l, b, h => by
    simp only [List.all_cons, Bool.and_eq_true] at b
    simp only [Sym.look] at h
    split at h
    · cases h
    · exact look_before b.2 h

theorem Holds.give (H : Holds ε U s g) (sc : s.scoped = true) {r o : Nat} (hr : r ∈ U) (ho : o + 8 ≤ room r) :
    Holds (ε.with s.given ((g.load .b8 (ε.at_ r o)).getD 0)) U (s.give r o) g := by
  simp only [Sym.scoped, Bool.and_eq_true] at sc
  refine ⟨H.flat, H.lay, fun w r' o' v hr' ho' hl x hx => ?_, H.frame.mono fun x hx => List.mem_cons_of_mem _ hx, fun f hf => ?_⟩
  · have go : Sym.look w r' o' s.cells = some v → x = v.val (ε.with s.given ((g.load .b8 (ε.at_ r o)).getD 0)) := fun h => by
      rw [V.val_with (look_before sc.1 h)]; exact H.reads w r' o' v hr' ho' h x hx
    simp only [Sym.give, Sym.look] at hl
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
  · have b := List.all_eq_true.mp sc.2 f hf
    simp only [Bool.and_eq_true] at b
    show evalJcc64 _ _ _ = _
    rw [V.val_with b.1, V.val_with b.2]; exact H.facts f hf

/-! ## Where a handler begins -/

/-- The state of a handler that has `c` accounts, of which number `i` is number `who i`: itself, or one before it that is the same. -/
def start (c : Nat) (who : Nat → Nat) : Sym :=
  ⟨.word .b8 0 (countAt - heap) (.lit (.ofNat c)) :: .word .b8 0 (dataAt - heap) (.ptr rData 0) :: .word .b8 0 (idAt - heap) (.ptr rProg 0) ::
    (List.range c).map fun i => .word .b8 0 (table + 8 * i - heap) (.ptr (who i + 1) 0), [], 0⟩

/-- The regions it has. -/
def regions (c : Nat) (who : Nat → Nat) : List Nat := 0 :: rData :: rProg :: (List.range c).filterMap fun i => if who i = i then some (i + 1) else none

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

theorem lay_of {c : Nat} {A L : Nat → Nat} {D l : Nat} {who : Nat → Nat} {g : GuestMem} (w : Walked g c A L D l) (q : Same c A who) : Lay (baseOf A D l) (regions c who) := by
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
  have at_ : ∀ i, i < c → input + 8 ≤ A i ∧ A i + 10328 ≤ D - 8 := fun i hi => by
    have := w.walk.low i hi; have t := w.walk.top i hi; simp only [span, aData, growth] at t; omega
  refine ⟨b0, fun r hr => ?_, fun r hr q' hq ne le => ?_⟩
  · rcases mem_regions.1 hr with rfl | rfl | rfl | ⟨i, hi, -, rfl⟩
    · omega
    · omega
    · omega
    · rw [bi i (by omega), ri i (by omega)]; have := at_ i hi; omega
  · have rd : rData = 33 := rfl
    have rp : rProg = 34 := rfl
    rcases mem_regions.1 hr with rfl | rfl | rfl | ⟨i, hi, ei, rfl⟩
    · rcases mem_regions.1 hq with rfl | rfl | rfl | ⟨j, hj, ej, rfl⟩
      · exact absurd rfl ne
      · omega
      · omega
      · rw [bi j (by omega)]; have := at_ j hj; omega
    · omega
    · omega
    · rw [bi i (by omega), ri i (by omega)]
      have := at_ i hi
      rcases mem_regions.1 hq with rfl | rfl | rfl | ⟨j, hj, ej, rfl⟩
      · omega
      · omega
      · omega
      · rw [bi j (by omega), ri j (by omega)]
        have n := q.apart i j hi hj ei ej (fun e => ne (by rw [e]))
        have := w.walk.apart i j hi hj
        simp only [span, aData, growth] at this
        omega

theorem look_words {w : MemWidth} {o : Nat} {v : V} : ∀ {l : List (Nat × V)} {cs : List Cell}, Sym.look w 0 o (l.map (fun x => .word .b8 0 x.1 x.2) ++ cs) = some v → (∃ x ∈ l, x.1 = o ∧ w = .b8 ∧ x.2 = v) ∨ Sym.look w 0 o cs = some v
  | [], _, h => .inr h
  | y :: l, cs, h => by
    simp only [List.map_cons, List.cons_append, Sym.look, ite_true] at h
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
    Holds ⟨baseOf A D l, fun _ => 0, g⟩ (regions c who) (start c who) g := by
  have few := w.few
  have t0 : table = 12884901920 := rfl
  have h0 : heap = 12884901888 := rfl
  have c0 : countAt = 12884901888 := rfl
  have d0 : dataAt = 12884901896 := rfl
  have p0 : idAt = 12884901912 := rfl
  let ws : List (Nat × V) := (countAt - heap, .lit (.ofNat c)) :: (dataAt - heap, .ptr rData 0) :: (idAt - heap, .ptr rProg 0) :: (List.range c).map fun i => (table + 8 * i - heap, .ptr (who i + 1) 0)
  have cells : (start c who).cells = ws.map (fun x => .word .b8 0 x.1 x.2) ++ [] := by
    simp only [start, ws, List.map_cons, List.map_map, List.append_nil]; rfl
  have true_ : ∀ x ∈ ws, x.1 + 8 ≤ 32768 ∧ wd g (heap + x.1) = some (x.2.val ⟨baseOf A D l, fun _ => 0, g⟩) := by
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
  refine ⟨F, lay_of w q, fun wd' r o v hr ho hl x hx => ?_, .refl F, fun f hf => by cases hf⟩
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
      | cons y l ih => simp only [List.map_cons, List.cons_append, Sym.look, e, ite_false]; exact ih
    rw [cells, this] at hl
    cases hl; show x = (g.load wd' _).getD 0; rw [show g.load wd' _ = some x from hx]; rfl

end
#assert_std_axioms store_load_low run_sound Holds.lose Holds.give start_holds
end SolanaLift.Vault
