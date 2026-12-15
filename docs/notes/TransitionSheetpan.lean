import RecursiveContinuity
import PanZk.Zkvm.ScopedSheetpan
import PanZk.Zkvm.WordCompile

/-!
# Registered word transitions in recursive Sheetpan

A registration fixes a bounded, flat WPRG, two four-word port maps and
a number k of live transitions. Every physical lane satisfies the same
padded WordAnd relation. Only the first k lanes are linked. We use the
actual Lean WPRG denotation, and prove that padding preserves the relation.

The arithmetic theorem `chain_run` turns a height n−1 extracted chain into
exactly k·n applications of the original relation. `knowledge_sound` connects
it to the fixed-log Sheetpan extractor. The `Lowering` hypotheses identify
what a compiler, table verifier and recursive link implementation must
supply. The result is conditional on those obligations, the registered VK,
and the framing and soundness assumptions described in ScopedSheetpan.

Run `scripts/check-transition-sheetpan` from the workshop root. It uses
the PanZk toolchain, a temporary import path and warm Lean dependencies.
-/

namespace TransitionSheetpan

open RecursiveContinuity
open PanZk.Zkvm
open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.StraightlineIvcReduction
open PanZk.Zkvm.SheetpanStepSound
open Dsig.Spine

set_option autoImplicit false
set_option linter.unusedSectionVars false

abbrev Word := BitVec 64
abbrev State := Fin 4 → Word
abbrev Lane := Fin 64 → Word
abbrev Batch := Fin 64 → Lane

/-- Port maps may alias. The registered layout, rather than the advisory
input and output runs of a WPRG header, selects the public state. -/
structure Program where
  circuit : WordCircuit
  size : circuit.numWords ≤ 64
  nonempty : 0 < circuit.andRows.length
  rows : circuit.andRows.length ≤ 32
  flat : circuit.mulRows = []
  bounded : ∀ r ∈ circuit.andRows, r.Bounded circuit.numWords
  inputs : Fin 4 → Fin circuit.numWords
  outputs : Fin 4 → Fin circuit.numWords
  k : Nat
  pos : 0 < k
  bound : k ≤ 64

variable (p : Program)

def read (ports : Fin 4 → Fin p.circuit.numWords) (w : Nat → Word) : State :=
  fun i => w (ports i).val

/-- One application of the registered source relation. -/
def Step (a b : State) : Prop :=
  ∃ w, p.circuit.Sat w ∧ read p p.inputs w = a ∧ read p p.outputs w = b

def laneWords (l : Lane) (i : Nat) : Word := if h : i < 64 then l ⟨i, h⟩ else 0#64

def zeroRow : WordAndRow := ⟨.zero, .zero, .zero⟩

def paddedRows : List WordAndRow :=
  p.circuit.andRows ++ List.replicate (32 - p.circuit.andRows.length) zeroRow

theorem padded_rows_length : (paddedRows p).length = 32 := by
  have := p.rows
  rw [paddedRows, List.length_append, List.length_replicate]
  omega

/-- The actual padded rows are sufficient even with arbitrary extra
witness words in columns past the original circuit's extent. -/
theorem padded_exact (l : Lane) (w : Nat → Word)
    (agrees : ∀ i < p.circuit.numWords, laneWords l i = w i) :
    (∀ r ∈ paddedRows p, r.Sat (laneWords l)) ↔ p.circuit.Sat w := by
  constructor
  · intro h
    refine ⟨?_, by simp [p.flat]⟩
    intro r hr
    exact (WordAndRow.sat_congr (p.bounded r hr) agrees).mp (h r (List.mem_append_left _ hr))
  · intro h r hr
    rcases List.mem_append.mp hr with live | pad
    · exact (WordAndRow.sat_congr (p.bounded r live) agrees).mpr (h.1 r live)
    · have eq := (List.mem_replicate.mp pad).2
      subst r
      simp [zeroRow, WordAndRow.Sat]

def before (l : Lane) := read p p.inputs (laneWords l)
def after (l : Lane) := read p p.outputs (laneWords l)

/-- Wires connect four words at each boundary. Inactive lanes have valid
rows but no edges into the live path. -/
structure Linked (a b : State) (batch : Batch) : Prop where
  first : before p (batch 0) = a
  next : ∀ i (h : i + 1 < p.k),
    after p (batch ⟨i, by have := p.bound; omega⟩) =
    before p (batch ⟨i+1, by have := p.bound; omega⟩)
  last : after p (batch ⟨p.k-1, by have := p.bound; omega⟩) = b

def RowsHold (batch : Batch) : Prop :=
  ∀ i, ∀ r ∈ paddedRows p, r.Sat (laneWords (batch i))

def Block (a b : State) : Prop := ∃ batch, RowsHold p batch ∧ Linked p a b batch

open Classical in
noncomputable def blockOk (a b : State) : Bool := decide (Block p a b)

theorem block_iff (a b : State) : blockOk p a b = true ↔ Block p a b := by
  classical
  unfold blockOk
  exact ⟨of_decide_eq_true, decide_eq_true⟩

theorem lane_step {batch : Batch} (sat : RowsHold p batch) (i : Fin 64) :
    Step p (before p (batch i)) (after p (batch i)) :=
  ⟨laneWords (batch i), (padded_exact p _ _ (fun _ _ => rfl)).mp (sat i), rfl, rfl⟩

theorem block_run {a b : State} (block : Block p a b) : Run (Step p) p.k a b := by
  obtain ⟨batch, sat, links⟩ := block
  have bound := p.bound
  have pos := p.pos
  have prefixRun : ∀ i (hi : i < p.k),
      Run (Step p) (i+1) a (after p (batch ⟨i, by omega⟩)) := by
    intro i
    induction i with
    | zero =>
      intro hi
      rw [← links.first]
      exact .first (lane_step p sat 0)
    | succ i ih =>
      intro hi
      have earlier := ih (by omega)
      rw [links.next i hi] at earlier
      exact .more earlier (lane_step p sat ⟨i+1, by omega⟩)
  have full := prefixRun (p.k-1) (by omega)
  rw [links.last, Nat.sub_add_cancel pos] at full
  exact full

theorem join_runs {a b c : State} {j k : Nat}
    (left : Run (Step p) j a b) (right : Run (Step p) k b c) :
    Run (Step p) (j+k) a c := by
  induction right with
  | first edge => exact .more left edge
  | more _ edge ih => exact .more (ih left) edge

/-- The chain extractor orders states from genesis to the accepted tip. -/
theorem linked_run {a b c : State} {tail : List State}
    (ok : ChainOk (blockOk p) (a :: b :: tail))
    (last : (a :: b :: tail).getLast? = some c) :
    Run (Step p) (p.k * (tail.length+1)) a c := by
  induction tail generalizing a b with
  | nil =>
    simp at last
    subst c
    simp only [List.length_nil, Nat.zero_add, Nat.mul_one]
    exact block_run p ((block_iff p a b).mp ok.1)
  | cons x tail ih =>
    obtain ⟨ab, rest⟩ := ok
    have first := block_run p ((block_iff p a b).mp ab)
    have later := ih (a := b) (b := x) rest (by simpa using last)
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm]
    exact join_runs p first later

theorem chain_run {g cur : State} {ss : List State} {n : Nat}
    (positive : 0 < n) (valid : ValidChain (blockOk p) g cur (n-1) ss) :
    Run (Step p) (p.k * n) g cur := by
  obtain ⟨size, first, last, ok⟩ := valid
  match ss with
  | [] => simp at first
  | [_] => simp at size
  | a :: b :: tail =>
    simp at first
    subst a
    have run := linked_run p ok last
    simp only [List.length_cons] at size
    rw [show tail.length + 1 = n by omega] at run
    exact run


/-- The registered step has a flat 64×64 word table. The state wires
carry four words, with no disjointness requirement on input/output maps. -/
def lanes (table : Nat → Word) : Batch := fun i j => table (64 * i.val + j.val)

/-- The three physical ranges in `TransitionPorts::link`. Only the first
k-1 adjacent pairs are linked. -/
structure Ranges (a b : State) (table : Nat → Word) : Prop where
  start : ∀ w, table (p.inputs w).val = a w
  adjacent : ∀ i, i+1 < p.k → ∀ w,
    table (64*i + (p.outputs w).val) = table (64 + 64*i + (p.inputs w).val)
  finish : ∀ w, table (64*(p.k-1) + (p.outputs w).val) = b w

theorem ranges_link {a b : State} {table : Nat → Word} (h : Ranges p a b table) :
    Linked p a b (lanes table) := by
  have port (m : Fin p.circuit.numWords) : m.val < 64 := Nat.lt_of_lt_of_le m.isLt p.size
  constructor
  · funext w
    simpa [before, read, laneWords, lanes, port] using h.start w
  · intro i hi
    funext w
    simp only [before, after, read, laneWords, port, dite_true, lanes]
    rw [show 64 * (i+1) = 64 + 64*i by omega]
    exact h.adjacent i hi w
  · funext w
    simpa [after, read, laneWords, lanes, port] using h.finish w

/-- The public API takes a count of logical applications. The wire header
has a zero-based height and a physical count. Rust checks the multiplication
of the block count by 64 before constructing that header. -/
structure Counts (steps height total : Nat) : Prop where
  positive : 0 < steps
  whole : steps % p.k = 0
  heightEq : height = steps / p.k - 1
  slotsEq : total = 64 * (steps / p.k)
  checked : total < 2^64

theorem counts_exact {steps height total : Nat} (pins : Counts p steps height total) :
    steps = p.k * (height+1) ∧ total = 64 * (height+1) ∧ steps < 2^64 := by
  have eq := Nat.mod_add_div steps p.k
  rw [pins.whole, Nat.zero_add] at eq
  have pos := pins.positive
  have hb : 0 < steps / p.k := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h, Nat.mul_zero] at eq
    omega
  have h : height+1 = steps / p.k := by rw [pins.heightEq]; omega
  rw [h]
  exact ⟨eq.symm, pins.slotsEq, by
    have le := Nat.mul_le_mul_right (steps / p.k) p.bound
    rw [eq, ← pins.slotsEq] at le
    exact Nat.lt_of_le_of_lt le pins.checked⟩

variable {D : Type} [DecidableEq D]

/-- Rust writes the flattened lanes at `layout.word_range(segs.batch)`.
Read the corresponding 64-bit words from the PCS member at this fixed
registered base. -/
def tableAt (base : Nat) (b : SheetpanPcsBundle) (i : Nat) : Word :=
  BitVec.ofNat 64 (b.wTable (base + i)).val

/-- The statement selects a locally constructed VK for these rows, ports
and k. The caller supplies the compiler's batch segment offset. Each
accepted statement with true claims and a logged root has a matching
query. Both obligations refer to the same committed word table. -/
structure Lowering (pcs : ScopedSheetpan.Pcs State D) (log : ScopedSheetpan.Log State D)
    (coin : SheetpanCoin) (vk : D) (g : State) (base : Nat) : Prop where
  /-- Padded WordAnd opening soundness on all physical lanes for the
  chosen circuit, including the 64-word layout and all source shifts. -/
  rows : ∀ cur h root, ScopedSheetpan.Accepts pcs coin vk g cur h root →
    ScopedSheetpan.Holds (pcs vk g cur h root) →
    RowsHold p (lanes (tableAt base (pcs vk g cur h root)))
  /-- The same query carries the previous/current states wired into
  that table. It also enforces the VK and genesis or predecessor check. -/
  links : ∀ cur h root, ScopedSheetpan.Accepts pcs coin vk g cur h root →
    (∃ q, (q, root) ∈ log) → ScopedSheetpan.Holds (pcs vk g cur h root) →
    ∃ q, (q, root) ∈ log ∧
      StepLinkage (ScopedSheetpan.Accepts pcs coin) vk g cur (decodeSheetpan q) h ∧
      Ranges p (decodeSheetpan q).prev (decodeSheetpan q).next (tableAt base (pcs vk g cur h root))

variable {pcs : ScopedSheetpan.Pcs State D} {log : ScopedSheetpan.Log State D}
    {coin : SheetpanCoin} {vk : D} {g cur : State} {base : Nat}

theorem lowering_contract (lower : Lowering p pcs log coin vk g base) :
    ScopedSheetpan.Contract pcs log coin vk g (blockOk p) := by
  intro c h root acc found holds
  obtain ⟨q, mem, parent, ranges⟩ := lower.links c h root acc found holds
  exact ⟨q, mem, parent, (block_iff p _ _).mpr
    ⟨_, lower.rows c h root acc holds, ranges_link p ranges⟩⟩

/-- Unroll the accepted block itself. At height zero the path starts
at genesis. A higher block has a verified parent at exactly the previous
height, and runs k transitions from that parent's state. -/
theorem unroll (lower : Lowering p pcs log coin vk g base)
    {height : Nat} {root : D} (ok : ScopedSheetpan.Accepts pcs coin vk g cur height root)
    (good : ¬ ScopedSheetpan.Bad pcs log coin vk g height cur root) :
    match height with
    | 0 => Run (Step p) p.k g cur
    | h + 1 => ∃ prev parent, ScopedSheetpan.Accepts pcs coin vk g prev h parent ∧
        Run (Step p) p.k prev cur := by
  have logged : ∃ q, (q, root) ∈ log := by
    by_cases found : ∃ q, (q, root) ∈ log
    · exact found
    · exact (good ⟨ok, Or.inl (fun q mem => found ⟨q, mem⟩)⟩).elim
  have holds : ScopedSheetpan.Holds (pcs vk g cur height root) := by
    by_cases hall : ScopedSheetpan.Holds (pcs vk g cur height root)
    · exact hall
    · exact (good ⟨ok, Or.inr hall⟩).elim
  obtain ⟨q, _, link, block⟩ := lowering_contract p lower cur height root ok logged holds
  have run := block_run p ((block_iff p _ _).mp block)
  cases height with
  | zero =>
    obtain ⟨_, endpoint, origin, _⟩ := link
    rw [origin, endpoint] at run
    exact run
  | succ h =>
    obtain ⟨_, endpoint, parent, _, pred⟩ := link
    rw [endpoint] at run
    exact ⟨_, parent, pred, run⟩

open Classical in
/-- A fixed log and verification key suffice for the whole ancestry. The
extraction still admits the original collision or bad-opening event.
The source relation need not be deterministic, injective or reversible. -/
theorem knowledge_sound (Xof : List Nat → D)
    (consistent : LogConsistentWithXof Xof log)
    (lower : Lowering p pcs log coin vk g base)
    {height steps total : Nat} (pins : Counts p steps height total)
    {root : D} (ok : ScopedSheetpan.Accepts pcs coin vk g cur height root) :
    ((∃ ss, (extractIvcChain log decodeSheetpan (blockOk p) vk g height cur root).1 =
       .chain ss ∧ ValidChain (blockOk p) g cur height ss) ∧ Run (Step p) steps g cur) ∨
    Nonempty (FramedXofCollision Xof) ∨
    ∃ j c r, j ≤ height ∧ ScopedSheetpan.Bad pcs log coin vk g j c r := by
  rcases ScopedSheetpan.knowledge_sound Xof consistent (lowering_contract p lower) ok with
    ⟨ss, extracted, valid⟩ | exception
  · have run := chain_run p (n := height + 1) (by omega) valid
    rw [← (counts_exact p pins).1] at run
    exact Or.inl ⟨⟨ss, extracted, valid⟩, run⟩
  · exact Or.inr exception

#assert_std_axioms padded_exact
#assert_std_axioms ranges_link
#assert_std_axioms counts_exact
#assert_std_axioms chain_run
#assert_std_axioms unroll
#assert_std_axioms knowledge_sound

end TransitionSheetpan
