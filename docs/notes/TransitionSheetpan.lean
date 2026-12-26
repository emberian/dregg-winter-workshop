import RecursiveContinuity
import Dsig.Compiler.SlabKeccak
import PanZk.Zkvm.ScopedSheetpan
import PanZk.Zkvm.WordCompile

/-!
# Registered word transitions in recursive Sheetpan

A registration fixes a bounded, flat WPRG, two four-word port maps and
a number k of live transitions. At scale d in 0..6 each lane has
64·2^d words and 32·2^d rows, with 64/2^d physical lanes. Every lane
satisfies the same padded WordAnd relation. Only the first k lanes are linked. We use the
actual Lean WPRG denotation, and prove that padding preserves the relation.

The arithmetic theorem `chain_run` turns a height n−1 extracted chain into
exactly k·n applications of the original relation. `knowledge_sound` connects
it to the fixed-log Sheetpan extractor. The `Lowering` hypotheses identify
what a compiler, table verifier and recursive link implementation must
supply. The result is conditional on those obligations, the registered VK,
and the framing and soundness assumptions described in ScopedSheetpan.

Build it with `lake build WorkshopNotes` in `docs/`, which also builds
the Dsig and PanZk modules it imports.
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
abbrev Scale := Fin 7

def width (d : Scale) : Nat := 64 * 2 ^ d.val
def rowsPerLane (d : Scale) : Nat := 32 * 2 ^ d.val
def laneCount (d : Scale) : Nat := 64 / 2 ^ d.val

/-- Every supported scale occupies the same physical word and row tables.
The original 64×64 layout is scale zero. -/
theorem capacity : ∀ d : Scale,
    0 < laneCount d ∧ laneCount d ≤ 64 ∧
    width d * laneCount d = 4096 ∧ rowsPerLane d * laneCount d = 2048 := by
  decide

theorem default_shape : width 0 = 64 ∧ rowsPerLane 0 = 32 ∧ laneCount 0 = 64 := by
  decide

theorem widest_shape : width 6 = 4096 ∧ rowsPerLane 6 = 2048 ∧ laneCount 6 = 1 := by
  decide

instance (d : Scale) : NeZero (laneCount d) := ⟨Nat.ne_of_gt (capacity d).1⟩

abbrev Lane (d : Scale) := Fin (width d) → Word
abbrev Batch (d : Scale) := Fin (laneCount d) → Lane d

/-- The 8-word / 4-word application sponge. The domain, final rate
bit, and zero capacity are public constants of the registration. -/
def hashPair (a b : State) : State := fun i =>
  Dsig.Compiler.SlabKeccak.keccakP12 (fun j =>
    if h : j < 4 then a ⟨j,h⟩
    else if t : j < 8 then b ⟨j-4,by omega⟩
    else if j = 8 then 0x1f#64
    else if j = 16 then 0x8000000000000000#64
    else 0#64) i.val

structure HashPort (n : Nat) where
  left : Fin 4 → Fin n
  right : Fin 4 → Fin n
  result : Fin 4 → Fin n

/-- Port maps may alias. Registration fixes the port maps and the physical
scale. The proofs cover any permitted scale, including the smallest fit. -/
structure Program where
  circuit : WordCircuit
  scale : Scale := 0
  size : circuit.numWords ≤ width scale
  nonempty : 0 < circuit.andRows.length
  rows : circuit.andRows.length ≤ rowsPerLane scale
  flat : circuit.mulRows = []
  bounded : ∀ r ∈ circuit.andRows, r.Bounded circuit.numWords
  inputs : Fin 4 → Fin circuit.numWords
  outputs : Fin 4 → Fin circuit.numWords
  k : Nat
  pos : 0 < k
  bound : k ≤ laneCount scale
  hashes : List (HashPort circuit.numWords) := []

variable (p : Program)

/-- Rust picks the smallest scale satisfying both bounds. That choice
maximizes the legal live prefix among the fitting geometries. -/
def Fits (c : WordCircuit) (d : Scale) : Prop :=
  c.numWords ≤ width d ∧ c.andRows.length ≤ rowsPerLane d

theorem maximal_batch (smallest : ∀ d, Fits p.circuit d → p.scale ≤ d) :
    Fits p.circuit p.scale ∧
      ∀ d, Fits p.circuit d → laneCount d ≤ laneCount p.scale := by
  have monotone : ∀ d e : Scale, d ≤ e → laneCount e ≤ laneCount d := by decide
  exact ⟨⟨p.size, p.rows⟩, fun d fit => monotone p.scale d (smallest d fit)⟩

def read (ports : Fin 4 → Fin p.circuit.numWords) (w : Nat → Word) : State :=
  fun i => w (ports i).val

def HashesHold (w : Nat → Word) : Prop :=
  ∀ port ∈ p.hashes, read p port.result w =
    hashPair (read p port.left w) (read p port.right w)

def LaneSat (w : Nat → Word) : Prop := p.circuit.Sat w ∧ HashesHold p w

theorem hash_congr {u v : Nat → Word} (h : ∀ i < p.circuit.numWords, u i = v i)
    (ok : HashesHold p u) : HashesHold p v := by
  have rwPort (m : Fin 4 → Fin p.circuit.numWords) : read p m u = read p m v :=
    funext fun i => h _ (m i).isLt
  intro port mem
  rw [← rwPort, ← rwPort, ← rwPort]
  exact ok port mem

/-- One application of the registered source relation. -/
def Step (a b : State) : Prop :=
  ∃ w, LaneSat p w ∧ read p p.inputs w = a ∧ read p p.outputs w = b

def laneWords {d : Scale} (l : Lane d) (i : Nat) : Word :=
  if h : i < width d then l ⟨i, h⟩ else 0#64

def zeroRow : WordAndRow := ⟨.zero, .zero, .zero⟩

def paddedRows : List WordAndRow :=
  p.circuit.andRows ++ List.replicate (rowsPerLane p.scale - p.circuit.andRows.length) zeroRow

theorem padded_rows_length : (paddedRows p).length = rowsPerLane p.scale := by
  have := p.rows
  rw [paddedRows, List.length_append, List.length_replicate]
  omega

/-- The actual padded rows are sufficient even with arbitrary extra
witness words in columns past the original circuit's extent. -/
theorem padded_exact (l : Lane p.scale) (w : Nat → Word)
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

def before (l : Lane p.scale) := read p p.inputs (laneWords l)
def after (l : Lane p.scale) := read p p.outputs (laneWords l)

/-- Wires connect four words at each boundary. Inactive lanes have valid
rows but no edges into the live path. -/
structure Linked (a b : State) (batch : Batch p.scale) : Prop where
  first : before p (batch 0) = a
  next : ∀ i (h : i + 1 < p.k),
    after p (batch ⟨i, by have hk := p.bound; omega⟩) =
    before p (batch ⟨i+1, by have hk := p.bound; omega⟩)
  last : after p (batch ⟨p.k-1, by have hk := p.bound; have hp := p.pos; omega⟩) = b

def RowsHold (batch : Batch p.scale) : Prop :=
  (∀ i, ∀ r ∈ paddedRows p, r.Sat (laneWords (batch i))) ∧
  (∀ i : Fin (laneCount p.scale), i.val < p.k → HashesHold p (laneWords (batch i)))

/-- The prover fills spare physical lanes by repeating lane zero.
This construction works for every legal nonempty live prefix. -/
def fill (live : Fin p.k → Lane p.scale) : Batch p.scale :=
  fun i => if hi : i.val < p.k then live ⟨i.val, hi⟩ else live ⟨0, p.pos⟩

theorem fill_valid (live : Fin p.k → Lane p.scale)
    (valid : ∀ i, LaneSat p (laneWords (live i))) :
    RowsHold p (fill p live) ∧
      ∀ i : Fin p.k, fill p live ⟨i.val, Nat.lt_of_lt_of_le i.isLt p.bound⟩ = live i := by
  constructor
  · constructor
    · intro i
      apply (padded_exact p _ _ (fun _ _ => rfl)).mpr
      unfold fill
      split <;> exact (valid _).1
    · intro i hi
      simpa [fill,hi] using (valid ⟨i.val,hi⟩).2
  · intro i
    simp [fill, i.isLt]

def Block (a b : State) : Prop := ∃ batch, RowsHold p batch ∧ Linked p a b batch

open Classical in
noncomputable def blockOk (a b : State) : Bool := decide (Block p a b)

theorem block_iff (a b : State) : blockOk p a b = true ↔ Block p a b := by
  classical
  unfold blockOk
  exact ⟨of_decide_eq_true, decide_eq_true⟩

theorem lane_step {batch : Batch p.scale} (sat : RowsHold p batch) (i : Fin (laneCount p.scale)) (live : i.val < p.k) :
    Step p (before p (batch i)) (after p (batch i)) :=
  ⟨laneWords (batch i), ⟨(padded_exact p _ _ (fun _ _ => rfl)).mp (sat.1 i), sat.2 i live⟩, rfl, rfl⟩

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
      exact .first (lane_step p sat 0 pos)
    | succ i ih =>
      intro hi
      have earlier := ih (by omega)
      rw [links.next i hi] at earlier
      exact .more earlier (lane_step p sat ⟨i+1, by omega⟩ hi)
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


/-- The flattened word table has 4096 entries at every scale. -/
def lanes (table : Nat → Word) : Batch p.scale :=
  fun i j => table (width p.scale * i.val + j.val)

theorem lane_index_bound (d : Scale) (i : Fin (laneCount d)) (j : Fin (width d)) :
    width d * i.val + j.val < 4096 := by
  have h := Nat.mul_le_mul_left (width d) i.isLt
  rw [Nat.mul_succ, (capacity d).2.2.1] at h
  have := j.isLt
  omega

/-- Distinct lanes occupy disjoint ranges in the committed table. -/
theorem lane_order (d : Scale) (i k : Fin (laneCount d)) (j l : Fin (width d))
    (lt : i.val < k.val) : width d * i.val + j.val < width d * k.val + l.val := by
  have h := Nat.mul_le_mul_left (width d) lt
  rw [Nat.mul_succ] at h
  have := j.isLt
  omega

/-- The three physical ranges in `TransitionPorts::link`. Only the first
k-1 adjacent pairs are linked. -/
structure Ranges (a b : State) (table : Nat → Word) : Prop where
  start : ∀ w, table (p.inputs w).val = a w
  adjacent : ∀ i, i+1 < p.k → ∀ w,
    table (width p.scale * i + (p.outputs w).val) =
    table (width p.scale + width p.scale * i + (p.inputs w).val)
  finish : ∀ w, table (width p.scale * (p.k-1) + (p.outputs w).val) = b w

theorem ranges_link {a b : State} {table : Nat → Word} (h : Ranges p a b table) :
    Linked p a b (lanes p table) := by
  have port (m : Fin p.circuit.numWords) : m.val < width p.scale := Nat.lt_of_lt_of_le m.isLt p.size
  constructor
  · funext w
    simpa [before, read, laneWords, lanes, port] using h.start w
  · intro i hi
    funext w
    simp only [before, after, read, laneWords, port, dite_true, lanes]
    rw [Nat.mul_succ, Nat.add_comm (width p.scale * i) (width p.scale)]
    exact h.adjacent i hi w
  · funext w
    simpa [after, read, laneWords, lanes, port] using h.finish w

/-- The public API takes a count of logical applications. The wire header
has a zero-based height and charges a fixed 64 slots per block even at
scales with fewer physical lanes. Rust checks that product for overflow. -/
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
    have le := Nat.mul_le_mul_right (steps / p.k) (Nat.le_trans p.bound (capacity p.scale).2.1)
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
  chosen circuit, plus the linked Keccak inputs and outputs on live lanes. -/
  rows : ∀ cur h root, ScopedSheetpan.Accepts pcs coin vk g cur h root →
    ScopedSheetpan.Holds (pcs vk g cur h root) →
    RowsHold p (lanes p (tableAt base (pcs vk g cur h root)))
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
    ScopedSheetpan.Contract pcs (fun _ _ _ => False) log coin vk g (blockOk p) := by
  intro c h root acc found holds _
  obtain ⟨q, mem, parent, ranges⟩ := lower.links c h root acc found holds
  exact ⟨q, mem, parent, (block_iff p _ _).mpr
    ⟨_, lower.rows c h root acc holds, ranges_link p ranges⟩⟩

/-- Unroll the accepted block itself. At height zero the path starts
at genesis. A higher block has a verified parent at exactly the previous
height, and runs k transitions from that parent's state. -/
theorem unroll (lower : Lowering p pcs log coin vk g base)
    {height : Nat} {root : D} (ok : ScopedSheetpan.Accepts pcs coin vk g cur height root)
    (good : ¬ ScopedSheetpan.Bad pcs (fun _ _ _ => False) log coin vk g height cur root) :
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
    · exact (good ⟨ok, Or.inr (Or.inl hall)⟩).elim
  obtain ⟨q, _, link, block⟩ := lowering_contract p lower cur height root ok logged holds (fun h => h)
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
    Nonempty (FramedXofCollision Xof (loggedInputs log)) ∨
    ∃ j c r, j ≤ height ∧ ScopedSheetpan.Bad pcs (fun _ _ _ => False) log coin vk g j c r := by
  rcases ScopedSheetpan.knowledge_sound Xof consistent (lowering_contract p lower) ok with
    ⟨ss, extracted, valid⟩ | exception
  · have run := chain_run p (n := height + 1) (by omega) valid
    rw [← (counts_exact p pins).1] at run
    exact Or.inl ⟨⟨ss, extracted, valid⟩, run⟩
  · exact Or.inr exception

#assert_std_axioms capacity
#assert_std_axioms maximal_batch
#assert_std_axioms lane_order
#assert_std_axioms lane_index_bound
#assert_std_axioms padded_exact
#assert_std_axioms fill_valid
#assert_std_axioms ranges_link
#assert_std_axioms counts_exact
#assert_std_axioms chain_run
#assert_std_axioms unroll
#assert_std_axioms knowledge_sound

end TransitionSheetpan
