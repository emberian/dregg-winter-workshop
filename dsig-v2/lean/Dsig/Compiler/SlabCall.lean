import Dsig.Compiler.SlabCircuit

/-!
# `Dsig.Compiler.SlabCall` — slab circuits that call declared coprocessors, and the passes over them

A `SlabCircuit` says everything with AND rows over one array of committed words. A computation
that has a prover of its own (a Keccak permutation, a batch of add-rotate-xor programs, an
integer product) is then written out as rows, with every intermediate word committed. This
module is the form in which a circuit *calls* such a prover instead.

* A `Coprocessor` is a wire tag, parameter bytes and **the relation it enforces** between the
  input words and the output words of one instance (`Rel`). Declaring a coprocessor is writing
  that value next to the definition of what it computes; the wire format does not change.
* A `CallBlock` is a coprocessor and `Family`s of instances. Instance `r < count` of a family
  reads input port `j` from word `off_j + r * stride_j` and writes its outputs likewise, so `n`
  regular instances are one family, whatever `n` is. Nothing between the ports is a word of the
  circuit: what the coprocessor commits is its own business.
* A `Circuit` is a `SlabCircuit` (`base`: the glue rows) and call blocks. `Circuit.Sat` is
  `base.Sat` and every instance in its coprocessor's `Rel`.

## Passes

A pass is a function between circuits with a **backward simulation**: every satisfying witness
of its output gives a satisfying witness of its input for the same public words. A front end's
theorem `c.Sat pubIo w → Spec pubIo` then holds of the pass's output with no change to the front
end or its proof (`lift_carries`, `rename_carries`).

* `lift g bases c`: a `Gadget` is a coprocessor written as rows over a slot of words (its
  inputs, its outputs, and interior words only its own rows read), with the proof that the rows
  enforce `Rel` and that every pair in `Rel` extends to interior words satisfying them. `lift`
  removes the rows of the slots at `bases` from `c` and calls the coprocessor on their ports
  instead. It checks what its theorem needs (`liftOk`): the slots are disjoint, no public word,
  multiplication row, lookup read or witness-slice table names an interior word (they stay as
  they are), and every row that reads an interior word is one of that slot's rows. `bases` may
  come from any search: a wrong list fails the check.
* `Circuit.rename ρ n`: every word index sent through `ρ`, lookup reads and tables included; a
  witness-slice table must move as one piece (`tableMoves`). With `ρ` the rank of a word among
  the words still read (`compact`), the interior words a lift left behind are no longer in the
  witness, so they are no longer committed.

`Circuit.cost` counts what a circuit commits and constrains, so a pass's effect is a number in
Lean before any prover runs.

## Encoding (`SLCL` v1)

Little-endian `u32`s:

    "SLCL"  u32 1  u32 n  <n bytes: encodeSlabCircuitSlbc base>  u32 blocks
    per block:   u32 t  <t bytes: tag, UTF-8>  u32 p  <p bytes: params>
                 u32 ins  u32 outs  u32 families
    per family:  u32 count  then per input port and per output port  u32 off  u32 stride

A coprocessor new to the system is a new tag: one `Coprocessor` value in Lean and one arm of
the registry in `dsig_slab::slab_circuit`.
-/

namespace Dsig.Compiler.SlabCall

open Dsig.Compiler.SlabCircuit

set_option autoImplicit false

/-! ## Coprocessors, call blocks, circuits -/

/-- A prover of its own relation, as a circuit names it. `Rel ins outs` is what it enforces on
the input and output words of one instance; the soundness of the prover that runs under `tag`
against `Rel` is that prover's statement. -/
structure Coprocessor where
  tag : String
  params : List UInt8 := []
  ins : Nat
  outs : Nat
  Rel : List (BitVec 64) → List (BitVec 64) → Prop

/-- The word a port `(off, stride)` names in instance `r`. -/
def portWord (r : Nat) (p : Nat × Nat) : Nat := p.1 + r * p.2

/-- `count` instances with affine ports. -/
structure Family where
  count : Nat
  ins : List (Nat × Nat)
  outs : List (Nat × Nat)
  deriving DecidableEq, Repr, Inhabited

def Family.inWords (f : Family) (r : Nat) : List Nat := f.ins.map (portWord r)
def Family.outWords (f : Family) (r : Nat) : List Nat := f.outs.map (portWord r)

/-- One instance on explicit words. -/
def Family.one (ins outs : List Nat) : Family := ⟨1, ins.map (·, 0), outs.map (·, 0)⟩

structure CallBlock where
  co : Coprocessor
  families : List Family

def CallBlock.Sat (b : CallBlock) (w : Nat → BitVec 64) : Prop :=
  ∀ f ∈ b.families, ∀ r, r < f.count → b.co.Rel ((f.inWords r).map w) ((f.outWords r).map w)

/-- Port counts are the coprocessor's and every instance's words are below `numWords`. -/
def CallBlock.WF (numWords : Nat) (b : CallBlock) : Prop :=
  ∀ f ∈ b.families, f.ins.length = b.co.ins ∧ f.outs.length = b.co.outs ∧
    ∀ r, r < f.count → ∀ i ∈ f.inWords r ++ f.outWords r, i < numWords

def CallBlock.instances (b : CallBlock) : Nat := (b.families.map (·.count)).sum

structure Circuit where
  base : SlabCircuit
  calls : List CallBlock := []

def Circuit.Sat (c : Circuit) (pubIo : List (BitVec 64)) (w : Nat → BitVec 64) : Prop :=
  c.base.Sat pubIo w ∧ ∀ b ∈ c.calls, b.Sat w

def Circuit.WF (c : Circuit) : Prop := c.base.WF ∧ ∀ b ∈ c.calls, b.WF c.base.numWords

theorem Family.one_inWords (ins outs : List Nat) : (Family.one ins outs).inWords 0 = ins := by
  simp [Family.one, Family.inWords, portWord, Function.comp_def]

theorem Family.one_outWords (ins outs : List Nat) : (Family.one ins outs).outWords 0 = outs := by
  simp [Family.one, Family.outWords, portWord, Function.comp_def]

/-- A circuit without calls is its base. -/
theorem Circuit.sat_base (c : SlabCircuit) (pubIo : List (BitVec 64)) (w : Nat → BitVec 64) :
    (Circuit.mk c []).Sat pubIo w ↔ c.Sat pubIo w := by
  simp [Circuit.Sat]

/-! ## The words a row reads -/

def linWords (l : SlabLin) : List Nat := l.terms.map (·.1)

theorem memL {a b : List Nat} {i : Nat} (h : i ∈ a) : i ∈ a ++ b := List.mem_append.2 (.inl h)

theorem memR {a b : List Nat} {i : Nat} (h : i ∈ b) : i ∈ a ++ b := List.mem_append.2 (.inr h)

def rowWords (r : SlabAndRow) : List Nat := linWords r.a ++ linWords r.b ++ linWords r.c

theorem foldl_xor_congr (w w' : Nat → BitVec 64) :
    ∀ (ts : List (Nat × SlabShiftOp)) (acc : BitVec 64), (∀ t ∈ ts, w t.1 = w' t.1) →
      ts.foldl (fun acc t => acc ^^^ t.2.eval (w t.1)) acc =
        ts.foldl (fun acc t => acc ^^^ t.2.eval (w' t.1)) acc
  | [], _, _ => rfl
  | t :: ts, acc, h => by
    simp only [List.foldl_cons]
    rw [h t (List.mem_cons_self ..)]
    exact foldl_xor_congr w w' ts _ (fun t' ht' => h t' (List.mem_cons_of_mem _ ht'))

/-- A linear form has the same value under two witnesses that agree on the words it reads. -/
theorem eval_congr {l : SlabLin} {w w' : Nat → BitVec 64} (h : ∀ i ∈ linWords l, w i = w' i) :
    l.eval w = l.eval w' :=
  foldl_xor_congr w w' l.terms l.constWord
    (fun t ht => h t.1 (List.mem_map.2 ⟨t, ht, rfl⟩))

theorem row_sat_congr {r : SlabAndRow} {w w' : Nat → BitVec 64}
    (h : ∀ i ∈ rowWords r, w i = w' i) : r.Sat w ↔ r.Sat w' := by
  have ha : r.a.eval w = r.a.eval w' :=
    eval_congr fun i hi => h i (List.mem_append.2 (.inl (List.mem_append.2 (.inl hi))))
  have hb : r.b.eval w = r.b.eval w' :=
    eval_congr fun i hi => h i (List.mem_append.2 (.inl (List.mem_append.2 (.inr hi))))
  have hc : r.c.eval w = r.c.eval w' :=
    eval_congr fun i hi => h i (List.mem_append.2 (.inr hi))
  unfold SlabAndRow.Sat
  rw [ha, hb, hc]

def mulWords (r : SlabMul64Row) : List Nat :=
  linWords r.lhs ++ linWords r.rhs ++ linWords r.lo ++ linWords r.hi

theorem mul_sat_congr {r : SlabMul64Row} {w w' : Nat → BitVec 64}
    (h : ∀ i ∈ mulWords r, w i = w' i) :
    r.Sat w ↔ r.Sat w' := by
  have e1 : r.lhs.eval w = r.lhs.eval w' := eval_congr fun i hi => h i (by simp [mulWords, hi])
  have e2 : r.rhs.eval w = r.rhs.eval w' := eval_congr fun i hi => h i (by simp [mulWords, hi])
  have e3 : r.lo.eval w = r.lo.eval w' := eval_congr fun i hi => h i (by simp [mulWords, hi])
  have e4 : r.hi.eval w = r.hi.eval w' := eval_congr fun i hi => h i (by simp [mulWords, hi])
  unfold SlabMul64Row.Sat
  rw [e1, e2, e3, e4]

/-- The words a lookup read names: its address and its values. -/
def readWordsOf (rd : ShoutReadRow) : List Nat := linWords rd.addr ++ rd.vals.flatMap linWords

/-- The witness words a table holds: none for a public table, its slice for a witness slice. -/
def tableWords (t : ShoutTableDecl) : List Nat :=
  match t.source with
  | .publicTable _ => []
  | .witnessSlice off => (List.range (2 ^ t.addrBits * t.tupleWords)).map (off + ·)

theorem entry_lt {a ab j tw : Nat} (ha : a < 2 ^ ab) (hj : j < tw) : a * tw + j < 2 ^ ab * tw := by
  have h1 : (a + 1) * tw ≤ 2 ^ ab * tw := Nat.mul_le_mul_right _ ha
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

/-- A lookup read has the same truth under two witnesses that agree on the words it names and on
the words of every table. -/
theorem read_sat_agree {tables : List ShoutTableDecl} {rd : ShoutReadRow} {v v' : Nat → BitVec 64}
    (h1 : ∀ i ∈ readWordsOf rd, v' i = v i) (h2 : ∀ t ∈ tables, ∀ i ∈ tableWords t, v' i = v i)
    (h : rd.Sat tables v) : rd.Sat tables v' := by
  obtain ⟨decl, hd, hlen, haddr, hvals⟩ := h
  have ea : rd.addr.eval v' = rd.addr.eval v :=
    eval_congr fun i hi => h1 i (List.mem_append.2 (.inl hi))
  refine ⟨decl, hd, hlen, by rw [ea]; exact haddr, fun j hj => ?_⟩
  have ev : (rd.vals[j]).eval v' = (rd.vals[j]).eval v :=
    eval_congr fun i hi =>
      h1 i (List.mem_append.2 (.inr (List.mem_flatMap.2 ⟨_, List.getElem_mem hj, hi⟩)))
  rw [ev, ea, hvals j hj]
  have hmem := List.mem_of_getElem? hd
  obtain ⟨ab, tw, src⟩ := decl
  cases src with
  | publicTable rows => rfl
  | witnessSlice off =>
    simp only [ShoutTableDecl.entryWord]
    symm
    apply h2 _ hmem
    have hj' : j < tw := by simpa [hlen] using hj
    simp only [tableWords, List.mem_map, List.mem_range]
    exact ⟨_, entry_lt haddr hj', by omega⟩

/-! ## Gadgets: a coprocessor written as rows -/

/-- A slot of `size` words at a base: inputs and outputs at the offsets `ins`, `outs`, the other
words marked by `interior` read by the slot's rows alone. `rows base` are the slot's rows and
`fill w base j` the value interior word `j` takes when the slot's input words are those of `w`. -/
structure Slot where
  size : Nat
  ins : List Nat
  outs : List Nat
  interior : Nat → Bool
  rows : Nat → List SlabAndRow
  fill : (Nat → BitVec 64) → Nat → Nat → BitVec 64

/-- The rows of a slot enforce the coprocessor's relation on its ports (`sound`), and every pair
of port values in the relation satisfies the rows once the interior is filled (`complete`). -/
structure Gadget (co : Coprocessor) extends Slot where
  interior_lt : ∀ j, interior j = true → j < size
  sound : ∀ (base : Nat) (w : Nat → BitVec 64), (∀ r ∈ rows base, r.Sat w) →
    co.Rel (ins.map fun j => w (base + j)) (outs.map fun j => w (base + j))
  complete : ∀ (base : Nat) (w w' : Nat → BitVec 64),
    co.Rel (ins.map fun j => w (base + j)) (outs.map fun j => w (base + j)) →
    (∀ j, j < size → w' (base + j) = if interior j then fill w base j else w (base + j)) →
    ∀ r ∈ rows base, r.Sat w'

/-- The slot whose interior holds word `i`. -/
def slotOf (s : Slot) (bases : List Nat) (i : Nat) : Option Nat :=
  bases.find? fun b => decide (b ≤ i) && s.interior (i - b)

/-- The slot a row belongs to: that of the first interior word it reads. -/
def rowSlot (s : Slot) (bases : List Nat) (r : SlabAndRow) : Option Nat :=
  (rowWords r).findSome? (slotOf s bases)

def slotsDisjoint (size : Nat) (bases : List Nat) : Bool :=
  bases.all fun a => bases.all fun b => a == b || decide (a + size ≤ b ∨ b + size ≤ a)

/-- The rows that belong to a slot are exactly that slot's rows: each is one of them, and each
of them is present. Each slot's rows are built once. -/
def rowsOk (s : Slot) (bases : List Nat) (rows : List SlabAndRow) : Bool :=
  let tagged := rows.map fun r => (rowSlot s bases r, r)
  bases.all fun b =>
    let rb := s.rows b
    let mine := (tagged.filter fun t => t.1 == some b).map (·.2)
    mine.all rb.contains && rb.all mine.contains

theorem rowsOk_spec {s : Slot} {bases : List Nat} {rows : List SlabAndRow}
    (h : rowsOk s bases rows = true) {r : SlabAndRow} (hr : r ∈ rows) {b : Nat}
    (hb : rowSlot s bases r = some b) (hbm : b ∈ bases) : r ∈ s.rows b := by
  unfold rowsOk at h
  have h1 := List.all_eq_true.1 h b hbm
  simp only [Bool.and_eq_true] at h1
  have hm : r ∈ ((rows.map fun r => (rowSlot s bases r, r)).filter fun t => t.1 == some b).map (·.2) :=
    List.mem_map.2 ⟨(rowSlot s bases r, r),
      List.mem_filter.2 ⟨List.mem_map.2 ⟨r, hr, rfl⟩, by simp [hb]⟩, rfl⟩
  exact List.contains_iff_mem.1 (List.all_eq_true.1 h1.1 r hm)

/-- Every row of a slot is a row of the circuit. -/
theorem rowsOk_present {s : Slot} {bases : List Nat} {rows : List SlabAndRow}
    (h : rowsOk s bases rows = true) {b : Nat} (hbm : b ∈ bases) {r : SlabAndRow}
    (hr : r ∈ s.rows b) : r ∈ rows := by
  unfold rowsOk at h
  have h1 := List.all_eq_true.1 h b hbm
  simp only [Bool.and_eq_true] at h1
  have h3 := List.contains_iff_mem.1 (List.all_eq_true.1 h1.2 r hr)
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h3
  obtain ⟨r', hr', rfl⟩ := List.mem_map.1 (List.mem_filter.1 ht).1
  exact hr'

/-- The words of `c` other than its AND rows': public words, multiplication rows, lookup reads
and witness-slice tables. A lift leaves them where they are, so none may be interior. -/
def otherWords (c : SlabCircuit) : List Nat :=
  c.pubIoWords ++ c.mulRows.flatMap mulWords ++ c.shoutReads.flatMap readWordsOf ++
    c.shoutTables.flatMap tableWords

/-- What `lift` checks. Multiplication rows, lookup reads and tables stay as they are and may
name no interior word. -/
def liftOk (s : Slot) (bases : List Nat) (c : SlabCircuit) : Bool :=
  c.blocks.isEmpty && slotsDisjoint s.size bases &&
  (otherWords c).all (fun i => (slotOf s bases i).isNone) &&
  rowsOk s bases c.andRows

/-- Replace the rows of the slots at `bases` by calls on their ports. -/
def lift {co : Coprocessor} (g : Gadget co) (bases : List Nat) (c : SlabCircuit) : Option Circuit :=
  if liftOk g.toSlot bases c then
    some
      { base := { c with andRows := c.andRows.filter fun r => (rowSlot g.toSlot bases r).isNone }
        calls := [⟨co, bases.map fun b => Family.one (g.ins.map (b + ·)) (g.outs.map (b + ·))⟩] }
  else none

/-- The witness of the original circuit: interior words filled from their slot's inputs. -/
def fillW (s : Slot) (bases : List Nat) (w : Nat → BitVec 64) (i : Nat) : BitVec 64 :=
  match slotOf s bases i with
  | some b => s.fill w b (i - b)
  | none => w i

theorem find?_unique {α : Type} (p : α → Bool) : ∀ (l : List α) (a : α), a ∈ l → p a = true →
    (∀ x ∈ l, p x = true → x = a) → l.find? p = some a
  | [], _, hm, _, _ => by cases hm
  | x :: l, a, hm, hp, hu => by
    by_cases hx : p x = true
    · have := hu x (List.mem_cons_self ..) hx
      subst this
      simp [hx]
    · have hx' : p x = false := by simpa using hx
      rcases List.mem_cons.1 hm with rfl | hm'
      · exact absurd hp hx
      · simp only [List.find?_cons, hx']
        exact find?_unique p l a hm' hp (fun y hy => hu y (List.mem_cons_of_mem _ hy))

theorem slotsDisjoint_spec {size : Nat} {bases : List Nat} (h : slotsDisjoint size bases = true)
    {a b : Nat} (ha : a ∈ bases) (hb : b ∈ bases) : a = b ∨ a + size ≤ b ∨ b + size ≤ a := by
  have h1 := List.all_eq_true.1 h a ha
  have h2 := List.all_eq_true.1 h1 b hb
  rcases Bool.or_eq_true_iff.1 h2 with h3 | h3
  · exact .inl (by simpa using h3)
  · exact .inr (by simpa using h3)

/-- In a disjoint family of slots, word `j` of the slot at `b` belongs to that slot's interior or
to none. -/
theorem slotOf_base (s : Slot) (hlt : ∀ j, s.interior j = true → j < s.size) {bases : List Nat}
    (hd : slotsDisjoint s.size bases = true)
    {b : Nat} (hb : b ∈ bases) (j : Nat) (hj : j < s.size) :
    slotOf s bases (b + j) = if s.interior j then some b else none := by
  have key : ∀ b' ∈ bases, (decide (b' ≤ b + j) && s.interior (b + j - b')) = true → b' = b := by
    intro b' hb' hp
    have hp1 : b' ≤ b + j := by
      have := (Bool.and_eq_true_iff.1 hp).1
      simpa using this
    have hp2 : b + j - b' < s.size := hlt _ (Bool.and_eq_true_iff.1 hp).2
    rcases slotsDisjoint_spec hd hb' hb with h | h | h
    · exact h
    · omega
    · omega
  by_cases hi : s.interior j = true
  · simp only [hi, ↓reduceIte]
    exact find?_unique _ bases b hb (by simp [hi]) key
  · simp only [hi, Bool.false_eq_true, ↓reduceIte]
    apply List.find?_eq_none.2
    intro b' hb' hp
    have hp' : (decide (b' ≤ b + j) && s.interior (b + j - b')) = true := by simpa using hp
    have := key b' hb' hp'
    subst this
    rw [Nat.add_sub_cancel_left] at hp'
    exact hi (Bool.and_eq_true_iff.1 hp').2

theorem fillW_slot (s : Slot) (hlt : ∀ j, s.interior j = true → j < s.size) {bases : List Nat}
    (hd : slotsDisjoint s.size bases = true)
    (w : Nat → BitVec 64) {b : Nat} (hb : b ∈ bases) (j : Nat) (hj : j < s.size) :
    fillW s bases w (b + j) = if s.interior j then s.fill w b j else w (b + j) := by
  unfold fillW
  rw [slotOf_base s hlt hd hb j hj]
  by_cases hi : s.interior j = true
  · simp [hi]
  · simp [hi]

theorem fillW_outside (s : Slot) (bases : List Nat) (w : Nat → BitVec 64) {i : Nat}
    (h : slotOf s bases i = none) : fillW s bases w i = w i := by
  unfold fillW
  rw [h]

/-- **The lift is a backward simulation.** Every satisfying witness of the lifted circuit, with
the interiors filled, satisfies the original circuit on the same public words. It changes no word
outside the interiors. Who discharges `h`: the emitter, which writes a lifted circuit only when
`lift` returns one. -/
theorem lift_sound {co : Coprocessor} (g : Gadget co) (bases : List Nat) (c : SlabCircuit)
    (c' : Circuit) (h : lift g bases c = some c') (pubIo : List (BitVec 64))
    (w : Nat → BitVec 64) (hs : c'.Sat pubIo w) :
    c.Sat pubIo (fillW g.toSlot bases w) ∧
      ∀ i, slotOf g.toSlot bases i = none → fillW g.toSlot bases w i = w i := by
  refine ⟨?_, fun i hi => fillW_outside _ _ _ hi⟩
  unfold lift at h
  by_cases hok : liftOk g.toSlot bases c = true
  · simp only [hok, ↓reduceIte, Option.some.injEq] at h
    subst h
    unfold liftOk at hok
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hok
    obtain ⟨⟨⟨hblk, hd⟩, hout⟩, hrows⟩ := hok
    have hout : ∀ i ∈ otherWords c, fillW g.toSlot bases w i = w i := fun i hi =>
      fillW_outside _ _ _ (by simpa using List.all_eq_true.1 hout i hi)
    obtain ⟨⟨hlen, hpubw, hand, hmulw, hreadw⟩, hcalls⟩ := hs
    have hblock := hcalls _ (List.mem_singleton_self _)
    have hrel : ∀ b ∈ bases, co.Rel (g.ins.map fun j => w (b + j)) (g.outs.map fun j => w (b + j)) := by
      intro b hb
      have := hblock (Family.one (g.ins.map (b + ·)) (g.outs.map (b + ·)))
        (List.mem_map.2 ⟨b, hb, rfl⟩) 0 (by simp [Family.one])
      rw [Family.one_inWords, Family.one_outWords, List.map_map, List.map_map] at this
      exact this
    refine ⟨hlen, ?_, ?_, ?_, ?_⟩
    · intro k hk hkw
      rw [hout _ (memL (memL (memL (List.getElem_mem hkw))))]
      exact hpubw k hk hkw
    · intro r hr
      have hr' : r ∈ c.andRows := by
        simpa [SlabCircuit.allAndRows, hblk] using hr
      cases hrs : rowSlot g.toSlot bases r with
      | none =>
        have hsat : r.Sat w := by
          apply hand
          simp only [SlabCircuit.allAndRows, hblk, List.flatMap_nil, List.nil_append]
          exact List.mem_filter.2 ⟨hr', by simp [hrs]⟩
        refine (row_sat_congr ?_).1 hsat
        intro i hi
        have hnone : slotOf g.toSlot bases i = none := by
          have := List.findSome?_eq_none_iff.1 hrs
          exact this i hi
        exact (fillW_outside _ _ _ hnone).symm
      | some b =>
        have hb : b ∈ bases := by
          obtain ⟨i, _, hi⟩ := List.exists_of_findSome?_eq_some hrs
          exact List.mem_of_find?_eq_some hi
        have hmem : r ∈ g.rows b := rowsOk_spec hrows hr' hrs hb
        exact g.complete b w (fillW g.toSlot bases w) (hrel b hb)
          (fun j hj => fillW_slot g.toSlot g.interior_lt hd w hb j hj) r hmem
    · intro r hr
      refine (mul_sat_congr fun i hi => ?_).1 (hmulw r hr)
      exact (hout i (memL (memL (memR (List.mem_flatMap.2 ⟨r, hr, hi⟩))))).symm
    · intro rd hrd'
      have hrd : rd ∈ c.shoutReads := by
        simpa [SlabCircuit.allShoutReads, hblk] using hrd'
      refine read_sat_agree (fun i hi => hout i (memL (memR (List.mem_flatMap.2 ⟨rd, hrd, hi⟩))))
        (fun t ht i hi => hout i (memR (List.mem_flatMap.2 ⟨t, ht, hi⟩))) (hreadw rd ?_)
      simpa [SlabCircuit.allShoutReads, hblk] using hrd
  · simp [hok] at h

/-- A front end's theorem about `c` holds of the lifted circuit. -/
theorem lift_carries {co : Coprocessor} (g : Gadget co) (bases : List Nat) (c : SlabCircuit)
    (c' : Circuit) (h : lift g bases c = some c') (pubIo : List (BitVec 64)) (Spec : Prop)
    (hspec : ∀ w, c.Sat pubIo w → Spec) (w : Nat → BitVec 64) (hs : c'.Sat pubIo w) : Spec :=
  hspec _ (lift_sound g bases c c' h pubIo w hs).1

/-- **The lift is complete.** Every satisfying witness of the original circuit satisfies the
lifted circuit as it is: the calls ask of the ports what the slots' rows already enforce. -/
theorem lift_complete {co : Coprocessor} (g : Gadget co) (bases : List Nat) (c : SlabCircuit)
    (c' : Circuit) (h : lift g bases c = some c') (pubIo : List (BitVec 64))
    (w : Nat → BitVec 64) (hs : c.Sat pubIo w) : c'.Sat pubIo w := by
  unfold lift at h
  by_cases hok : liftOk g.toSlot bases c = true
  · simp only [hok, ↓reduceIte, Option.some.injEq] at h
    subst h
    unfold liftOk at hok
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hok
    obtain ⟨⟨⟨hblk, _⟩, _⟩, hrows⟩ := hok
    obtain ⟨hlen, hpubw, hand, hmulr, hreads⟩ := hs
    have handr : ∀ r ∈ c.andRows, r.Sat w := fun r hr =>
      hand r (by simpa [SlabCircuit.allAndRows, hblk] using hr)
    refine ⟨⟨hlen, hpubw, ?_, hmulr, hreads⟩, ?_⟩
    · intro r hr
      have hr' : r ∈ c.andRows.filter fun r => (rowSlot g.toSlot bases r).isNone := by
        simpa [SlabCircuit.allAndRows, hblk] using hr
      exact handr r (List.mem_filter.1 hr').1
    · intro b hb
      obtain rfl := List.mem_singleton.1 hb
      intro f hf r hr
      obtain ⟨base, hbase, rfl⟩ := List.mem_map.1 hf
      have hr0 : r = 0 := by
        have : r < 1 := hr
        omega
      subst hr0
      rw [Family.one_inWords, Family.one_outWords, List.map_map, List.map_map]
      exact g.sound base w fun row hrow => handr row (rowsOk_present hrows hbase hrow)
  · simp [hok] at h

/-! ## Renaming and compaction -/

def renLin (ρ : Nat → Nat) (l : SlabLin) : SlabLin := ⟨l.constWord, l.terms.map fun t => (ρ t.1, t.2)⟩

def renRow (ρ : Nat → Nat) (r : SlabAndRow) : SlabAndRow := ⟨renLin ρ r.a, renLin ρ r.b, renLin ρ r.c⟩

def renMul (ρ : Nat → Nat) (r : SlabMul64Row) : SlabMul64Row :=
  ⟨renLin ρ r.lhs, renLin ρ r.rhs, renLin ρ r.lo, renLin ρ r.hi⟩

/-- The instances of a family, one by one, on renamed words. -/
def renFamily (ρ : Nat → Nat) (f : Family) : List Family :=
  (List.range f.count).map fun r => Family.one ((f.inWords r).map ρ) ((f.outWords r).map ρ)

def renBlock (ρ : Nat → Nat) (b : CallBlock) : CallBlock := ⟨b.co, b.families.flatMap (renFamily ρ)⟩

theorem renLin_eval (ρ : Nat → Nat) (l : SlabLin) (w : Nat → BitVec 64) :
    (renLin ρ l).eval w = l.eval fun i => w (ρ i) := by
  simp only [renLin, SlabLin.eval, List.foldl_map]

theorem renRow_sat (ρ : Nat → Nat) (r : SlabAndRow) (w : Nat → BitVec 64) :
    (renRow ρ r).Sat w ↔ r.Sat fun i => w (ρ i) := by
  simp only [renRow, SlabAndRow.Sat, renLin_eval]

theorem renMul_sat (ρ : Nat → Nat) (r : SlabMul64Row) (w : Nat → BitVec 64) :
    (renMul ρ r).Sat w ↔ r.Sat fun i => w (ρ i) := by
  simp only [renMul, SlabMul64Row.Sat, renLin_eval]

theorem renBlock_sat (ρ : Nat → Nat) (b : CallBlock) (w : Nat → BitVec 64) :
    (renBlock ρ b).Sat w ↔ b.Sat fun i => w (ρ i) := by
  unfold CallBlock.Sat renBlock
  constructor
  · intro h f hf r hr
    have := h (Family.one ((f.inWords r).map ρ) ((f.outWords r).map ρ))
      (List.mem_flatMap.2 ⟨f, hf, List.mem_map.2 ⟨r, List.mem_range.2 hr, rfl⟩⟩) 0
      (by simp [Family.one])
    rw [Family.one_inWords, Family.one_outWords, List.map_map, List.map_map] at this
    exact this
  · intro h f' hf' r' hr'
    obtain ⟨f, hf, hf''⟩ := List.mem_flatMap.1 hf'
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hf''
    have hr0 : r' = 0 := by
      have : r' < 1 := hr'
      omega
    subst hr0
    rw [Family.one_inWords, Family.one_outWords, List.map_map, List.map_map]
    exact h f hf r (List.mem_range.1 hr)

def renRead (ρ : Nat → Nat) (rd : ShoutReadRow) : ShoutReadRow :=
  ⟨rd.tableId, renLin ρ rd.addr, rd.vals.map (renLin ρ)⟩

/-- A witness-slice table starts at its renamed first word; a public table stays. -/
def renTable (ρ : Nat → Nat) (t : ShoutTableDecl) : ShoutTableDecl :=
  { t with source := match t.source with
      | .publicTable rows => .publicTable rows
      | .witnessSlice off => .witnessSlice (ρ off) }

@[simp] theorem renTable_addrBits (ρ : Nat → Nat) (t : ShoutTableDecl) :
    (renTable ρ t).addrBits = t.addrBits := rfl

@[simp] theorem renTable_tupleWords (ρ : Nat → Nat) (t : ShoutTableDecl) :
    (renTable ρ t).tupleWords = t.tupleWords := rfl

/-- `ρ` moves the words of a witness-slice table as one piece: word `off + k` of the slice goes
to `ρ off + k`. -/
def tableMoves (ρ : Nat → Nat) (t : ShoutTableDecl) : Bool :=
  match t.source with
  | .publicTable _ => true
  | .witnessSlice off =>
    (List.range (2 ^ t.addrBits * t.tupleWords)).all fun k => ρ (off + k) == ρ off + k

theorem renTable_entry {ρ : Nat → Nat} {t : ShoutTableDecl} (h : tableMoves ρ t = true)
    (w : Nat → BitVec 64) (a j : Nat) (hk : a * t.tupleWords + j < 2 ^ t.addrBits * t.tupleWords) :
    (renTable ρ t).entryWord w a j = t.entryWord (fun i => w (ρ i)) a j := by
  obtain ⟨ab, tw, src⟩ := t
  cases src with
  | publicTable rows => rfl
  | witnessSlice off =>
    simp only [tableMoves, List.all_eq_true, List.mem_range, beq_iff_eq] at h
    show w (ρ off + a * tw + j) = w (ρ (off + a * tw + j))
    rw [Nat.add_assoc, Nat.add_assoc, h _ hk]

/-- A renamed read over the renamed tables holds of `w` exactly when the read holds of `w ∘ ρ`,
for tables `ρ` moves as one piece. -/
theorem renRead_sat (ρ : Nat → Nat) {tables : List ShoutTableDecl}
    (hmv : ∀ t ∈ tables, tableMoves ρ t = true) (rd : ShoutReadRow) (w : Nat → BitVec 64) :
    (renRead ρ rd).Sat (tables.map (renTable ρ)) w ↔ rd.Sat tables fun i => w (ρ i) := by
  unfold ShoutReadRow.Sat
  simp only [renRead, List.getElem?_map, Option.map_eq_some_iff, List.length_map, renLin_eval,
    List.getElem_map]
  constructor
  · rintro ⟨_, ⟨d, hd, rfl⟩, hlen, ha, hv⟩
    refine ⟨d, hd, by simpa using hlen, by simpa using ha, fun j hj => ?_⟩
    have hj' : j < d.tupleWords := by simpa [hlen] using hj
    rw [hv j hj, renTable_entry (hmv d (List.mem_of_getElem? hd)) w _ j
      (entry_lt (by simpa using ha) hj')]
  · rintro ⟨d, hd, hlen, ha, hv⟩
    refine ⟨_, ⟨d, hd, rfl⟩, by simpa using hlen, by simpa using ha, fun j hj => ?_⟩
    have hj' : j < d.tupleWords := by simpa [hlen] using hj
    rw [hv j hj, renTable_entry (hmv d (List.mem_of_getElem? hd)) w _ j (entry_lt ha hj')]

/-- Whether `rename ρ` applies: no uniform blocks (their words are not renamed), and every
witness-slice table moves as one piece. -/
def renameOk (ρ : Nat → Nat) (c : Circuit) : Bool :=
  c.base.blocks.isEmpty && c.base.shoutTables.all (tableMoves ρ)

/-- Every word index sent through `ρ`, in a witness of `n` words. -/
def Circuit.rename (ρ : Nat → Nat) (n : Nat) (c : Circuit) : Circuit where
  base :=
    { numWords := n
      pubIoWords := c.base.pubIoWords.map ρ
      andRows := c.base.andRows.map (renRow ρ)
      mulRows := c.base.mulRows.map (renMul ρ)
      shoutTables := c.base.shoutTables.map (renTable ρ)
      shoutReads := c.base.shoutReads.map (renRead ρ) }
  calls := c.calls.map (renBlock ρ)

theorem renameOk_spec {ρ : Nat → Nat} {c : Circuit} (hok : renameOk ρ c = true) :
    c.base.blocks = [] ∧ ∀ t ∈ c.base.shoutTables, tableMoves ρ t = true := by
  unfold renameOk at hok
  simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at hok
  exact hok

theorem rename_reads (ρ : Nat → Nat) (n : Nat) (c : Circuit) :
    (c.rename ρ n).base.allShoutReads = c.base.shoutReads.map (renRead ρ) := by
  simp [Circuit.rename, SlabCircuit.allShoutReads]

/-- **Renaming is a backward simulation**, for any `ρ` that `renameOk` accepts: a satisfying
witness `w` of the renamed circuit gives the satisfying witness `w ∘ ρ` of the original. -/
theorem rename_sound (ρ : Nat → Nat) (n : Nat) (c : Circuit) (hok : renameOk ρ c = true)
    (pubIo : List (BitVec 64)) (w : Nat → BitVec 64) (hs : (c.rename ρ n).Sat pubIo w) :
    c.Sat pubIo fun i => w (ρ i) := by
  obtain ⟨hblk, hmv⟩ := renameOk_spec hok
  obtain ⟨⟨hlen, hpub, hand, hmul, hreads⟩, hcalls⟩ := hs
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simpa [Circuit.rename] using hlen
  · intro k hk hkw
    have := hpub k hk (by simpa [Circuit.rename] using hkw)
    simpa [Circuit.rename] using this
  · intro r hr
    have hr' : r ∈ c.base.andRows := by simpa [SlabCircuit.allAndRows, hblk] using hr
    have := hand (renRow ρ r) (by
      simp only [Circuit.rename, SlabCircuit.allAndRows, List.flatMap_nil, List.nil_append]
      exact List.mem_map.2 ⟨r, hr', rfl⟩)
    exact (renRow_sat ρ r w).1 this
  · intro r hr
    have := hmul (renMul ρ r) (List.mem_map.2 ⟨r, hr, rfl⟩)
    exact (renMul_sat ρ r w).1 this
  · intro rd hrd'
    have hrd : rd ∈ c.base.shoutReads := by simpa [SlabCircuit.allShoutReads, hblk] using hrd'
    exact (renRead_sat ρ hmv rd w).1
      (hreads _ (by rw [rename_reads]; exact List.mem_map.2 ⟨rd, hrd, rfl⟩))
  · intro b hb
    exact (renBlock_sat ρ b w).1 (hcalls _ (List.mem_map.2 ⟨b, hb, rfl⟩))

theorem rename_carries (ρ : Nat → Nat) (n : Nat) (c : Circuit) (hok : renameOk ρ c = true)
    (pubIo : List (BitVec 64)) (Spec : Prop) (hspec : ∀ w, c.Sat pubIo w → Spec)
    (w : Nat → BitVec 64) (hs : (c.rename ρ n).Sat pubIo w) : Spec :=
  hspec _ (rename_sound ρ n c hok pubIo w hs)

/-- The words a circuit reads: its public words, its rows' words, its calls' ports, its lookup
reads' words and the words of its witness-slice tables. -/
def Circuit.readWords (c : Circuit) : List Nat :=
  c.base.pubIoWords ++ c.base.andRows.flatMap rowWords ++ c.base.mulRows.flatMap mulWords ++
    c.calls.flatMap (fun b => b.families.flatMap fun f =>
      (List.range f.count).flatMap fun r => f.inWords r ++ f.outWords r) ++
    c.base.shoutReads.flatMap readWordsOf ++ c.base.shoutTables.flatMap tableWords

/-- **Renaming is complete** for a witness that follows the words: if `w'` holds at `ρ i` what
`w` holds at `i`, for every word `i` the circuit reads, then `w'` satisfies the renamed circuit
whenever `w` satisfies the original. -/
theorem rename_complete (ρ : Nat → Nat) (n : Nat) (c : Circuit) (hok : renameOk ρ c = true)
    (pubIo : List (BitVec 64)) (w w' : Nat → BitVec 64)
    (hw : ∀ i ∈ c.readWords, w' (ρ i) = w i) (hs : c.Sat pubIo w) :
    (c.rename ρ n).Sat pubIo w' := by
  obtain ⟨hblk, hmv⟩ := renameOk_spec hok
  obtain ⟨⟨hlen, hpub, hand, hmul, hreads⟩, hcalls⟩ := hs
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simpa [Circuit.rename] using hlen
  · intro k hk hkw
    have hkw' : k < c.base.pubIoWords.length := by simpa [Circuit.rename] using hkw
    have hm : c.base.pubIoWords[k] ∈ c.readWords :=
      memL (memL (memL (memL (memL (List.getElem_mem hkw')))))
    simp only [Circuit.rename, List.getElem_map]
    rw [hw _ hm]
    exact hpub k hk hkw'
  · intro r hr
    have hr' : r ∈ c.base.andRows.map (renRow ρ) := by
      simpa [Circuit.rename, SlabCircuit.allAndRows] using hr
    obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 hr'
    rw [renRow_sat]
    have hs0 : r0.Sat w := hand r0 (by simpa [SlabCircuit.allAndRows, hblk] using hr0)
    refine (row_sat_congr fun i hi => ?_).2 hs0
    exact hw i (memL (memL (memL (memL (memR (List.mem_flatMap.2 ⟨r0, hr0, hi⟩))))))
  · intro r hr
    obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 (show r ∈ c.base.mulRows.map (renMul ρ) from hr)
    rw [renMul_sat]
    refine (mul_sat_congr fun i hi => ?_).2 (hmul r0 hr0)
    exact hw i (memL (memL (memL (memR (List.mem_flatMap.2 ⟨r0, hr0, hi⟩)))))
  · intro rd hrd'
    rw [rename_reads] at hrd'
    obtain ⟨rd0, hrd0, rfl⟩ := List.mem_map.1 hrd'
    refine (renRead_sat ρ hmv rd0 w').2 (read_sat_agree (v := w) (fun i hi => ?_) (fun t ht i hi => ?_)
      (hreads rd0 (by simpa [SlabCircuit.allShoutReads, hblk] using hrd0)))
    · exact hw i (memL (memR (List.mem_flatMap.2 ⟨rd0, hrd0, hi⟩)))
    · exact hw i (memR (List.mem_flatMap.2 ⟨t, ht, hi⟩))
  · intro b hb
    obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 (show b ∈ c.calls.map (renBlock ρ) from hb)
    rw [renBlock_sat]
    intro f hf r hr
    have hmem : ∀ i ∈ f.inWords r ++ f.outWords r, i ∈ c.readWords := fun i hi =>
      memL (memL (memR (List.mem_flatMap.2 ⟨b0, hb0, List.mem_flatMap.2 ⟨f, hf,
        List.mem_flatMap.2 ⟨r, List.mem_range.2 hr, hi⟩⟩⟩)))
    have e1 : (f.inWords r).map (fun i => w' (ρ i)) = (f.inWords r).map w :=
      List.map_congr_left fun i hi => hw i (hmem i (List.mem_append.2 (.inl hi)))
    have e2 : (f.outWords r).map (fun i => w' (ρ i)) = (f.outWords r).map w :=
      List.map_congr_left fun i hi => hw i (hmem i (List.mem_append.2 (.inr hi)))
    rw [e1, e2]
    exact hcalls b0 hb0 f hf r hr

/-- `keep[k]` is the old index of new word `k`: the read words in increasing order. -/
def Circuit.keep (c : Circuit) : Array Nat :=
  let marks := c.readWords.foldl (fun (m : Array Bool) i => if i < m.size then m.set! i true else m)
    (Array.replicate c.base.numWords false)
  (Array.range c.base.numWords).filter fun i => marks.getD i false

/-- The rank of each old word among the kept ones (`0` for a word that is not kept). -/
def rankTable (numWords : Nat) (keep : Array Nat) : Array Nat :=
  (List.range keep.size).foldl (fun (t : Array Nat) k => t.set! (keep.getD k 0) k)
    (Array.replicate numWords 0)

def Circuit.rank (c : Circuit) : Array Nat := rankTable c.base.numWords c.keep

/-- What `compact` checks: the circuit can be renamed, and every word it reads is the kept word
at its own rank. -/
def Circuit.compactOk (c : Circuit) : Bool :=
  let keep := c.keep
  let rank := c.rank
  renameOk (fun i => rank.getD i 0) c && c.readWords.all fun i => keep.getD (rank.getD i 0) 0 == i

/-- Drop the words nothing reads: new word `k` is old word `c.keep[k]`. `compact_carries` is the
direction a front end's theorem needs; `compact_complete` says a satisfying witness of `c`
restricted to `c.keep` satisfies the result. -/
def Circuit.compact (c : Circuit) : Option Circuit :=
  let rank := c.rank
  if c.compactOk then some (c.rename (fun i => rank.getD i 0) c.keep.size) else none

theorem compact_carries (c c' : Circuit) (h : c.compact = some c') (pubIo : List (BitVec 64))
    (Spec : Prop) (hspec : ∀ w, c.Sat pubIo w → Spec) (w : Nat → BitVec 64)
    (hs : c'.Sat pubIo w) : Spec := by
  unfold Circuit.compact at h
  by_cases hok : c.compactOk = true
  · simp only [hok, ↓reduceIte, Option.some.injEq] at h
    subst h
    unfold Circuit.compactOk at hok
    simp only [Bool.and_eq_true] at hok
    exact rename_carries _ _ c hok.1 pubIo Spec hspec w hs
  · simp [hok] at h

/-- **Compaction is complete**: a satisfying witness of `c`, restricted to the kept words,
satisfies the compacted circuit. -/
theorem compact_complete (c c' : Circuit) (h : c.compact = some c') (pubIo : List (BitVec 64))
    (w : Nat → BitVec 64) (hs : c.Sat pubIo w) : c'.Sat pubIo fun k => w (c.keep.getD k 0) := by
  unfold Circuit.compact at h
  by_cases hok : c.compactOk = true
  · simp only [hok, ↓reduceIte, Option.some.injEq] at h
    subst h
    unfold Circuit.compactOk at hok
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hok
    exact rename_complete _ _ c hok.1 pubIo w _ (fun i hi => congrArg w (hok.2 i hi)) hs
  · simp [hok] at h

/-! ## Cost -/

/-- What a circuit commits and constrains: witness words, AND rows (block instances counted),
multiplication rows, lookup reads, and instances per call block. -/
structure Cost where
  words : Nat
  andRows : Nat
  mulRows : Nat
  reads : Nat
  calls : List (String × Nat)
  deriving Repr, DecidableEq

def Circuit.cost (c : Circuit) : Cost where
  words := c.base.numWords
  andRows := c.base.andRows.length +
    (c.base.blocks.map fun b => b.count * b.templateAndRows.length).sum
  mulRows := c.base.mulRows.length
  reads := c.base.shoutReads.length +
    (c.base.blocks.map fun b => b.count * b.templateShoutReads.length).sum
  calls := c.calls.map fun b => (b.co.tag, b.instances)

/-! ## `SLCL` encoding -/

def encodeFamily (acc : ByteArray) (f : Family) : ByteArray :=
  (f.ins ++ f.outs).foldl (fun a p => pushU32LE (pushU32LE a p.1) p.2) (pushU32LE acc f.count)

def encodeCallBlock (acc : ByteArray) (b : CallBlock) : ByteArray :=
  let tag := b.co.tag.toUTF8
  let acc := tag.foldl ByteArray.push (pushU32LE acc tag.size)
  let acc := b.co.params.foldl ByteArray.push (pushU32LE acc b.co.params.length)
  let acc := pushU32LE (pushU32LE (pushU32LE acc b.co.ins) b.co.outs) b.families.length
  b.families.foldl encodeFamily acc

/-- `SLCL` v1 (module docs). -/
def encode (c : Circuit) : ByteArray :=
  let s := encodeSlabCircuitSlbc c.base
  let buf := pushU32LE (pushU32LE (ByteArray.mk #[0x53, 0x4C, 0x43, 0x4C]) 1) s.size
  let buf := s.foldl ByteArray.push buf
  c.calls.foldl encodeCallBlock (pushU32LE buf c.calls.length)

end Dsig.Compiler.SlabCall
