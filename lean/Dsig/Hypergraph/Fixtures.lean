import Dsig.Hypergraph.Net
import Dsig.Hypergraph.Terms
import Dsig.Hypergraph.Encode

/-! # `Dsig.Hypergraph.Fixtures`: generators of the hypergraph test circuits

* `SplitMix64` and the builder monad `Bld` mirror Rust `dsig_field::rng::SplitMix64` and
  `open_hypergraph::Builder` call for call: wire ids are allocated in the same order, every
  edge's targets are fresh wires, payload offsets are placed by `Net.toHg` as `edge_into` places
  them. `randomCircuit` and `layeredCircuit` replace the generators of the former
  `crates/dsig-hypergraph/tests/common/mod.rs` with the same draws in the same order; the same
  seed gave the same hypergraph, checked byte for byte against the Rust builders before they
  were deleted.
* `recurrenceNet` is `S_t = alpha S_{t-1} + u_t k_t^T` (with readouts `o_t = S_t q_t`) written
  as an explicit netlist in the Rust builder's wire order; `recurrence_step` and
  `recurrence_readout` state what every edge computes, `recurrence_init` that `S_{-1} = 0`.
* `hgFixtures` is the emitted bundle `crates/dsig-hypergraph/descriptors/test_circuits.dsig.cbor`
  and `hgKatLines` the known-answer evaluations written next to it.
-/
namespace Dsig.Hypergraph

open Dsig.Piop
open Dsig.Emit

set_option autoImplicit false

/-! ## SplitMix64 and the builder monad -/

def splitmix (s : UInt64) : UInt64 × UInt64 :=
  let s := s + 0x9E3779B97F4A7C15
  let z := s
  let z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  (z ^^^ (z >>> 31), s)

structure BState where
  wires : Array WSort := #[]
  edges : Array Edge := #[]
  inputs : Array Nat := #[]
  outputs : Array Nat := #[]
  rng : UInt64

abbrev Bld := StateM BState

namespace Bld

def wire (s : WSort) : Bld Nat :=
  modifyGet fun st => (st.wires.size, { st with wires := st.wires.push s })

def input (s : WSort) : Bld Nat := do
  let w ← wire s
  modify fun st => { st with inputs := st.inputs.push w }
  pure w

def output (w : Nat) : Bld Unit := modify fun st => { st with outputs := st.outputs.push w }

/-- `op` on `ins` with fresh target wires (Rust `Builder::edge`). -/
def edge (op : Op) (pl : List Fp61) (ins : List Nat) : Bld (List Nat) := do
  let outs ← (List.range op.arity.2).mapM fun _ => wire .field
  modify fun st => { st with edges := st.edges.push ⟨op, pl, ins, outs⟩ }
  pure outs

def next : Bld UInt64 := modifyGet fun st =>
  let (z, s) := splitmix st.rng
  (z, { st with rng := s })

def fp : Bld Fp61 := do
  let z ← next
  pure (Fp61.ofNat (z.toNat % p61))

def pick (pool : Array Nat) : Bld Nat := do
  let z ← next
  pure (pool.getD (z.toNat % pool.size) 0)

def picks (pool : Array Nat) (n : Nat) : Bld (List Nat) := (List.range n).mapM fun _ => pick pool

def toNet (st : BState) : Net :=
  ⟨st.wires.toList, st.edges.toList, st.inputs.toList, st.outputs.toList⟩

end Bld

/-- Run a generator from `rng` state `seed`; returns the netlist and the final `rng` state (the
Rust generators share one `rng` across calls). -/
def runBld {α : Type} (seed : UInt64) (b : Bld α) : Net × UInt64 :=
  let (_, st) := b.run { rng := seed }
  (Bld.toNet st, st.rng)

/-- `tests/common/mod.rs::random_circuit`. -/
def randomCircuit (inputs edges outputs : Nat) : Bld Unit := do
  let mut pool : Array Nat := #[]
  for _ in [0:inputs] do
    pool := pool.push (← Bld.input .field)
  for _ in [0:edges] do
    let window := pool.extract (pool.size - 12) pool.size
    let sel := (← Bld.next).toNat % 9
    let new ← match sel with
      | 0 => do
        let a ← Bld.pick window
        let b ← Bld.pick window
        Bld.edge .add [] [a, b]
      | 1 => do
        let a ← Bld.pick window
        let b ← Bld.pick window
        Bld.edge .mul [] [a, b]
      | 2 => do
        let c ← Bld.fp
        let a ← Bld.pick window
        Bld.edge (.scale c) [] [a]
      | 3 => do
        let c ← Bld.fp
        Bld.edge (.const c) [] []
      | 4 => do
        let m ← (List.range 6).mapM fun _ => Bld.fp
        let x ← Bld.picks window 3
        Bld.edge (.matVec 2 3 0) m x
      | 5 => do
        let t := (← Bld.next) &&& 1 == 1
        let m ← Bld.picks window 6
        let v ← Bld.picks window (if t then 2 else 3)
        Bld.edge (.varMatVec 2 3 t) [] (m ++ v)
      | 6 => do
        let a ← Bld.picks window 2
        let b ← Bld.picks window 2
        Bld.edge (.outer 2 2) [] (a ++ b)
      | 7 => do
        let s ← Bld.picks window 4
        let al ← Bld.fp
        let u ← Bld.picks window 2
        let k ← Bld.picks window 2
        Bld.edge (.rankOneUpdate 2 al) [] (s ++ u ++ k)
      | _ => do
        let a ← Bld.pick pool
        let b ← Bld.pick window
        Bld.edge .add [] [a, b]
    pool := pool ++ new.toArray
  for w in pool.extract (pool.size - outputs) pool.size do
    Bld.output w

/-- `tests/common/mod.rs::layered_circuit`. -/
def layeredCircuit (width depth : Nat) : Bld Unit := do
  let mut layer : List Nat ← (List.range width).mapM fun _ => Bld.input .field
  for l in [0:depth] do
    if l == depth / 2 then
      let m ← (List.range (width * width)).mapM fun _ => Bld.fp
      layer ← Bld.edge (.matVec width width 0) m layer
    else
      let cur := layer.toArray
      layer ← (List.range width).mapM fun _ => do
        let x ← Bld.pick cur
        let y ← Bld.pick cur
        let z ← Bld.next
        let outs ← if z &&& 1 == 0 then Bld.edge .add [] [x, y] else Bld.edge .mul [] [x, y]
        pure (outs.headD 0)
  for w in layer do
    Bld.output w

/-! ## The recurrence, as an explicit netlist -/

section Recurrence

variable (d : Nat) (ro : Bool)

/-- Wires per step: `u`, `k`, `S`, and with readouts `q`, `o`. -/
def recBlk : Nat := 2 * d + d * d + (if ro then 2 * d else 0)
def recBase (t : Nat) : Nat := 1 + t * recBlk d ro
def recU (t i : Nat) : Nat := recBase d ro t + i
def recK (t j : Nat) : Nat := recBase d ro t + d + j
def recS (t p : Nat) : Nat := recBase d ro t + 2 * d + p
def recQ (t i : Nat) : Nat := recBase d ro t + 2 * d + d * d + i
def recO (t i : Nat) : Nat := recBase d ro t + 2 * d + d * d + d + i
/-- `S_{t-1}`; `S_{-1}` is the zero wire `0`. -/
def recPrev : Nat → Nat → Nat
  | 0, _ => 0
  | t + 1, p => recS d ro t p

def recRank (alpha : Fp61) (t : Nat) : Edge :=
  ⟨.rankOneUpdate d alpha, [],
    (List.range (d * d)).map (recPrev d ro t) ++ (List.range d).map (recU d ro t) ++
      (List.range d).map (recK d ro t),
    (List.range (d * d)).map (recS d ro t)⟩

def recRead (t : Nat) : Edge :=
  ⟨.varMatVec d d false, [], (List.range (d * d)).map (recS d ro t) ++ (List.range d).map (recQ d ro t),
    (List.range d).map (recO d ro t)⟩

def recStep (alpha : Fp61) (t : Nat) : List Edge :=
  recRank d ro alpha t :: (if ro then [recRead d ro t] else [])

end Recurrence

/-- `tests/common/mod.rs::recurrence(T, d, alpha, readout)`. -/
def recurrenceNet (T d : Nat) (alpha : Fp61) (ro : Bool) : Net where
  wires := List.replicate (1 + T * recBlk d ro) .field
  edges := ⟨.const Fp61.zero, [], [], [0]⟩ :: (List.range T).flatMap (recStep d ro alpha)
  inputs := (List.range T).flatMap fun t =>
    (List.range d).map (recU d ro t) ++ (List.range d).map (recK d ro t) ++
      (if ro then (List.range d).map (recQ d ro t) else [])
  outputs :=
    if ro then (List.range T).flatMap fun t => (List.range d).map (recO d ro t)
    else match T with
      | 0 => List.replicate (d * d) 0
      | T + 1 => (List.range (d * d)).map (recS d ro T)

theorem getD_map_range {α : Type} (n : Nat) (f : Nat → α) (dflt : α) {k : Nat} (hk : k < n) :
    ((List.range n).map f).getD k dflt = f k := by
  simp [List.getD, hk]

theorem getD_append_left' {α : Type} (l₁ l₂ : List α) (dflt : α) {k : Nat} (hk : k < l₁.length) :
    (l₁ ++ l₂).getD k dflt = l₁.getD k dflt := by
  simp [List.getD, List.getElem?_append_left hk]

theorem getD_append_right' {α : Type} (l₁ l₂ : List α) (dflt : α) {m : Nat} (k : Nat)
    (hm : l₁.length = m) : (l₁ ++ l₂).getD (m + k) dflt = l₂.getD k dflt := by
  subst hm
  simp [List.getD, List.getElem?_append_right]

/-- An edge of the netlist holds as a polynomial edge. -/
theorem polyOk_of_mem {n : Net} {v : Assign} (h : n.Holds v) {ed : Edge} (hm : ed ∈ n.edges)
    (hnl : ed.op.lookupLen? = none) :
    ∀ k < ed.tgts.length, v (ed.tgts.getD k 0) = portVal (ed.op.terms ed.pl) (ed.srcs.map v) k := by
  have := h ed hm
  simp only [edgeOk, hnl, polyOk, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at this
  exact this.2

theorem recurrence_init {T d : Nat} {alpha : Fp61} {ro : Bool} {v : Assign}
    (h : (recurrenceNet T d alpha ro).Holds v) : v 0 = Fp61.zero := by
  have := polyOk_of_mem h (List.mem_cons_self ..) rfl 0 (by simp)
  simpa [portVal_const] using this

/-- **The recurrence step.** Every satisfying assignment has
`S_t[i, j] = alpha S_{t-1}[i, j] + u_t[i] k_t[j]`. -/
theorem recurrence_step {T d : Nat} {alpha : Fp61} {ro : Bool} {v : Assign}
    (h : (recurrenceNet T d alpha ro).Holds v) {t i j : Nat} (ht : t < T) (hi : i < d) (hj : j < d) :
    v (recS d ro t (i * d + j)) =
      Fp61.add (Fp61.mul alpha (v (recPrev d ro t (i * d + j))))
        (Fp61.mul (v (recU d ro t i)) (v (recK d ro t j))) := by
  have hm : recRank d ro alpha t ∈ (recurrenceNet T d alpha ro).edges := by
    simp only [recurrenceNet, List.mem_cons, List.mem_flatMap, List.mem_range]
    exact Or.inr ⟨t, ht, by simp [recStep]⟩
  have hp : i * d + j < d * d := idx_lt hi hj
  have := polyOk_of_mem h hm rfl (i * d + j) (by simp [recRank]; exact hp)
  simp only [recRank] at this
  rw [getD_map_range _ _ _ hp, portVal_rankOneUpdate d alpha [] _ hi hj] at this
  rw [this]
  simp only [List.map_append, List.map_map]
  rw [getD_append_left' _ _ _ (by simp; omega), getD_append_left' _ _ _ (by simp; exact hp),
    getD_map_range _ _ _ hp]
  rw [getD_append_left' _ _ _ (by simp; omega), getD_append_right' _ _ _ i (by simp),
    getD_map_range _ _ _ hi]
  rw [getD_append_right' _ _ _ j (by simp), getD_map_range _ _ _ hj]
  rfl

/-- **The readouts.** With readouts, `o_t[i] = Σ_j S_t[i, j] q_t[j]`. -/
theorem recurrence_readout {T d : Nat} {alpha : Fp61} {v : Assign}
    (h : (recurrenceNet T d alpha true).Holds v) {t i : Nat} (ht : t < T) (hi : i < d) :
    v (recO d true t i) =
      rsum d fun j => Fp61.mul (v (recS d true t (i * d + j))) (v (recQ d true t j)) := by
  have hm : recRead d true t ∈ (recurrenceNet T d alpha true).edges := by
    simp only [recurrenceNet, List.mem_cons, List.mem_flatMap, List.mem_range]
    exact Or.inr ⟨t, ht, by simp [recStep]⟩
  have := polyOk_of_mem h hm rfl i (by simp [recRead]; exact hi)
  simp only [recRead] at this
  rw [getD_map_range _ _ _ hi, portVal_varMatVec d d [] _ hi] at this
  rw [this]
  apply rsum_congr
  intro j hj
  have hp : i * d + j < d * d := idx_lt hi hj
  simp only [List.map_append, List.map_map]
  rw [getD_append_left' _ _ _ (by simp; exact hp), getD_map_range _ _ _ hp,
    getD_append_right' _ _ _ j (by simp), getD_map_range _ _ _ hj]
  rfl

theorem recurrence_payloadsOk (T d : Nat) (alpha : Fp61) (ro : Bool) :
    (recurrenceNet T d alpha ro).payloadsOk = true := by
  simp only [Net.payloadsOk, recurrenceNet, List.all_cons, List.all_flatMap, List.all_eq_true,
    List.mem_range, Bool.and_eq_true, beq_iff_eq]
  refine ⟨rfl, fun t _ => ?_⟩
  cases ro <;> simp [recStep, recRank, recRead, Op.payloadLen]

/-! ## The emitted bundle -/

/-- A lookup fixture: `table[i] * x` for the public table `[11, 22, 33, 44, 55]`. -/
def lookupNet : Net :=
  (runBld 0 (do
    let i ← Bld.input .index
    let x ← Bld.input .field
    let t ← Bld.edge (.lookup 5 0) ([11, 22, 33, 44, 55].map Fp61.ofNat) [i]
    let y ← Bld.edge .mul [] [t.headD 0, x]
    Bld.output (y.headD 0))).1

/-- `tests/optic_adjoint.rs` `residuals_are_minimal`: `w = 3 ((M x)_0 + (M x)_1)` with
`M = [[1, 2, 3, 4], [5, 6, 7, 8]]`, linear, so its optic saves nothing. -/
def opticLinearNet : Net :=
  (runBld 0 (do
    let x ← (List.range 4).mapM fun _ => Bld.input .field
    let y ← Bld.edge (.matVec 2 4 0) ((List.range 8).map fun i => Fp61.ofNat (i + 1)) x
    let z ← Bld.edge .add [] [y.getD 0 0, y.getD 1 0]
    let w ← Bld.edge (.scale (Fp61.ofNat 3)) [] [z.headD 0]
    Bld.output (w.headD 0))).1

/-- `tests/optic_adjoint.rs` `index_wires_carry_no_cotangent`: `T[i] * x` for the public table
`T[k] = 3 k + 1`, `k < 8`, with `i` an `Index` input. -/
def opticIndexNet : Net :=
  (runBld 0 (do
    let i ← Bld.input .index
    let x ← Bld.input .field
    let t ← Bld.edge (.lookup 8 0) ((List.range 8).map fun k => Fp61.ofNat (3 * k + 1)) [i]
    let y ← Bld.edge .mul [] [t.headD 0, x]
    Bld.output (y.headD 0))).1

/-! ### The hand-written circuits of `tests/open_hypergraph.rs` and `optic_adjoint.rs` -/

/-- `compose_is_a_pushout_on_wires`: the copy `x ↦ (x, x)`, its input listed twice as output. -/
def openCopyNet : Net :=
  (runBld 0 (do
    let x ← Bld.input .field
    Bld.output x
    Bld.output x)).1

/-- `non_functional_and_cyclic_graphs_are_refused`: `(x, y) ↦ (x + y, x y)`. -/
def openTwoNet : Net :=
  (runBld 0 (do
    let x ← Bld.input .field
    let y ← Bld.input .field
    let s ← Bld.edge .add [] [x, y]
    let p ← Bld.edge .mul [] [x, y]
    Bld.output (s.headD 0)
    Bld.output (p.headD 0))).1

/-- `lookups_evaluate_and_check_range`: `T[i] x` for `T[k] = k² + 3`, `k < 16`, `i` an `Index`
input. -/
def openLookupNet : Net :=
  (runBld 0 (do
    let i ← Bld.input .index
    let x ← Bld.input .field
    let t ← Bld.edge (.lookup 16 0) ((List.range 16).map fun k => Fp61.ofNat (k * k + 3)) [i]
    let y ← Bld.edge .mul [] [t.headD 0, x]
    Bld.output (y.headD 0))).1

/-- `specialization_folds_constants_and_shares_subterms`:
`((x y + y x) + c c) · 1 + 0`, plus a dead `x x`. -/
def openFoldNet : Net :=
  (runBld 0 (do
    let x ← Bld.input .field
    let y ← Bld.input .field
    let c ← Bld.input .field
    let p1 ← Bld.edge .mul [] [x, y]
    let p2 ← Bld.edge .mul [] [y, x]
    let s1 ← Bld.edge .add [] [p1.headD 0, p2.headD 0]
    let k ← Bld.edge .mul [] [c, c]
    let s2 ← Bld.edge .add [] [s1.headD 0, k.headD 0]
    let one ← Bld.edge (.const Fp61.one) [] []
    let s3 ← Bld.edge .mul [] [s2.headD 0, one.headD 0]
    let zero ← Bld.edge (.const Fp61.zero) [] []
    let s4 ← Bld.edge .add [] [s3.headD 0, zero.headD 0]
    let _ ← Bld.edge .mul [] [x, x]
    Bld.output (s4.headD 0))).1

/-- `specialization_turns_known_matrices_into_matvec_and_known_indices_into_constants`:
`y = M v` (`M` a `2 × 3` input), `z = y₀ T[i]` for `T[k] = 100 + k`, `k < 8`; outputs `z, y₁`. -/
def openSpecMatvecNet : Net :=
  (runBld 0 (do
    let m ← (List.range 6).mapM fun _ => Bld.input .field
    let v ← (List.range 3).mapM fun _ => Bld.input .field
    let i ← Bld.input .index
    let y ← Bld.edge (.varMatVec 2 3 false) [] (m ++ v)
    let t ← Bld.edge (.lookup 8 0) ((List.range 8).map fun k => Fp61.ofNat (100 + k)) [i]
    let z ← Bld.edge .mul [] [y.getD 0 0, t.headD 0]
    Bld.output (z.headD 0)
    Bld.output (y.getD 1 0))).1

/-- `optic_adjoint::tests::the_layer_check_stops_a_shifted_layer_claim`:
`(x₀ x₁)(x₂ x₃) + x₀` and `x₀ x₁`. -/
def openLayerCheatNet : Net :=
  (runBld 0 (do
    let x ← (List.range 4).mapM fun _ => Bld.input .field
    let p ← Bld.edge .mul [] [x.getD 0 0, x.getD 1 0]
    let q ← Bld.edge .mul [] [x.getD 2 0, x.getD 3 0]
    let r ← Bld.edge .mul [] [p.headD 0, q.headD 0]
    let s ← Bld.edge .add [] [r.headD 0, x.getD 0 0]
    Bld.output (s.headD 0)
    Bld.output (p.headD 0))).1

/-- One circuit generator call of a test; a test's calls share one `rng` stream. -/
inductive Gen where
  | rand (inputs edges outputs : Nat)
  | layered (width depth : Nat)

def Gen.run : Gen → Bld Unit
  | .rand i e o => randomCircuit i e o
  | .layered w d => layeredCircuit w d

/-- The netlists of `gs`, drawn in order from one `rng` stream seeded with `seed`. -/
def runGens (seed : UInt64) (gs : List Gen) : List Net :=
  (gs.foldl (fun (acc : List Net × UInt64) g =>
    let (n, s) := runBld acc.2 g.run
    (acc.1 ++ [n], s)) ([], seed)).1

/-- `name_k` for the `k`-th netlist of `runGens seed gs`. -/
def family (name : String) (seed : UInt64) (gs : List Gen) : List (String × Net) :=
  (runGens seed gs).zipIdx.map fun (n, k) => (s!"{name}_{k}", n)

/-- The test circuits, one family per test of `crates/dsig-hypergraph/tests`. -/
def testNets (_u : Unit := ()) : List (String × Net) :=
  [("random_s1_i6_e40_o4", (runBld 1 (randomCircuit 6 40 4)).1),
   ("layered_s2_w8_d6", (runBld 2 (layeredCircuit 8 6)).1),
   ("recurrence_t4_d3_a5", recurrenceNet 4 3 (Fp61.ofNat 5) false),
   ("recurrence_t3_d2_a7_readout", recurrenceNet 3 2 (Fp61.ofNat 7) true),
   ("lookup_table5", lookupNet)] ++
  family "open_eval" 11 (((List.range 20).map fun i => .rand 6 (40 + i) 5) ++ [.layered 256 4]) ++
  family "open_layers" 12 [.rand 5 200 3, .layered 64 6] ++
  family "open_tensor" 13 [.rand 4 30 3, .rand 3 30 2, .rand 2 20 4, .rand 4 10 1, .rand 4 10 2] ++
  family "open_pushout" 14 [.rand 3 15 2] ++
  family "open_spec" 15 ((List.range 30).map fun _ => .rand 8 60 4) ++
  family "open_sz" 17 [.rand 5 40 3] ++
  family "optic_adjoint" 21 ((List.range 25).map fun i => .rand 6 (30 + 3 * i) 4) ++
  family "optic_adjoint_layered" 1 [.layered 16 6] ++
  family "optic_deriv" 22 ((List.range 60).map fun i => .rand 5 (12 + i % 10) 3) ++
  family "optic_complete" 23 [.layered 64 8, .rand 10 120 6] ++
  family "optic_lying" 25 [.layered 32 6] ++
  family "optic_tamper" 26 [.layered 16 5] ++
  family "optic_tamper_other" 27 [.layered 16 5] ++
  family "grad" 5 ((List.range 8).map fun i => .rand 6 (25 + 4 * i) 3) ++
  [("recurrence_t6_d3_a7_readout", recurrenceNet 6 3 (Fp61.ofNat 7) true),
   ("recurrence_t8_d5_a3", recurrenceNet 8 5 (Fp61.ofNat 3) false),
   ("recurrence_t16_d4_a5_readout", recurrenceNet 16 4 (Fp61.ofNat 5) true),
   ("recurrence_t16_d4_a1", recurrenceNet 16 4 Fp61.one false),
   ("recurrence_t32_d8_a2_readout", recurrenceNet 32 8 (Fp61.ofNat 2) true),
   ("recurrence_t8_d3_a4_readout", recurrenceNet 8 3 (Fp61.ofNat 4) true),
   ("optic_linear", opticLinearNet),
   ("optic_index", opticIndexNet),
   ("open_copy", openCopyNet),
   ("open_two", openTwoNet),
   ("open_lookup_sq", openLookupNet),
   ("open_fold", openFoldNet),
   ("open_spec_matvec", openSpecMatvecNet),
   ("open_layer_cheat", openLayerCheatNet)]

/-- Name, netlist, KAT input (fixed in-range inputs for the fixtures with an `Index` input). -/
def hgFixtures (_u : Unit := ()) : List (String × Net × List Fp61) :=
  let inputsOf (seed : UInt64) (n : Nat) : List Fp61 :=
    ((List.range n).foldl (fun (acc : List Fp61 × UInt64) _ =>
      let (z, s) := splitmix acc.2
      (acc.1 ++ [Fp61.ofNat (z.toNat % p61)], s)) ([], seed)).1
  testNets.zipIdx.map fun ((name, n), k) =>
    if name = "lookup_table5" then (name, n, [Fp61.ofNat 2, Fp61.ofNat 9])
    else if name = "optic_index" then (name, n, [Fp61.ofNat 5, Fp61.ofNat 9])
    else if name = "open_lookup_sq" then (name, n, [Fp61.ofNat 5, Fp61.ofNat 2])
    else if name = "open_spec_matvec" then (name, n, (List.range 9).map (fun j => Fp61.ofNat (j + 2)) ++ [Fp61.ofNat 5])
    else (name, n, inputsOf (UInt64.ofNat (1000 + k)) n.inputs.length)

def encodeHgBundle (fs : List (String × Hg)) : Dcbor.Cbor :=
  .array (fs.map fun (n, g) => .array [.text n.toByteArray.data.toList, encodeHg g])

def decodeHgBundle : Dcbor.Cbor → Option (List (List UInt8 × Hg))
  | .array xs => Dsig.Ir.mapListOpt (fun
      | .array [.text n, cb] => (decodeHg cb).map fun g => (n, g)
      | _ => none) xs
  | _ => none

def hgBundle (_u : Unit := ()) : List (String × Hg) := hgFixtures.map fun (n, net, _) => (n, net.toHg)

/-- Every emitted fixture passes the emitter's checks: payload lengths, order, and `wf`. -/
def fixtureChecks (_u : Unit := ()) : List (String × Bool) :=
  hgFixtures.map fun (n, net, _) => (n, net.payloadsOk && net.ordered && net.toHg.wf)

private def natCsv (xs : List Nat) : String := String.intercalate "," (xs.map toString)

/-- `pin <file> <bytes> <pin>`, then `eval <name> <inputs> <outputs>` per fixture: the outputs are
`Hg.eval` of the CSR image, the evaluator of `Dsig.Hypergraph.Ir`. -/
def hgKatLines (_u : Unit := ()) : List String :=
  let (bytes, pin) := (ByteArray.mk (Dcbor.enc (encodeHgBundle hgBundle)).toArray,
    byteListToHexLower (turboShake256List (Dcbor.enc (encodeHgBundle hgBundle)) pinDomain 32))
  ["# Lean-computed known-answer evaluations of the hypergraph fixtures (written by `lake exe dsig-emit`; do not edit).",
   s!"pin test_circuits {bytes.size} {pin}"] ++
  hgFixtures.map fun (n, net, x) =>
    match net.toHg.eval x with
    | some y => s!"eval {n} {natCsv (x.map (·.val))} {natCsv (y.map (·.val))}"
    | none => s!"eval {n} {natCsv (x.map (·.val))} none"

/-! ## Falsifiers -/

/-- The recurrence fixtures are ordered and well formed. -/
example : (recurrenceNet 2 2 (Fp61.ofNat 3) false).ordered = true := by decide
example : (recurrenceNet 2 2 (Fp61.ofNat 3) true).toHg.wf = true := by decide

/-- A netlist that reads a wire before it is driven is not ordered. -/
example : (Net.mk [.field, .field, .field] [⟨.add, [], [0, 2], [1]⟩, ⟨.const Fp61.one, [], [], [2]⟩]
    [0] [1]).ordered = false := by decide

/-- A wire driven twice is not ordered. -/
example : (Net.mk [.field, .field] [⟨.const Fp61.one, [], [], [1]⟩, ⟨.const Fp61.zero, [], [], [1]⟩]
    [0] [1]).ordered = false := by decide

/-- The relation rejects a wrong product: `Mul` on `2, 3` with `7` on the target fails. -/
example : edgeOk ⟨.mul, [], [0, 1], [2]⟩
    (fun w => if w = 0 then Fp61.ofNat 2 else if w = 1 then Fp61.ofNat 3 else Fp61.ofNat 7) = false := by decide

/-- ...and accepts the right one. -/
example : edgeOk ⟨.mul, [], [0, 1], [2]⟩
    (fun w => if w = 0 then Fp61.ofNat 2 else if w = 1 then Fp61.ofNat 3 else Fp61.ofNat 6) = true := by decide

/-- An out-of-range lookup index fails the relation even with the "right" table entry. -/
example : edgeOk ⟨.lookup 2 0, [Fp61.ofNat 5, Fp61.ofNat 6], [0], [1]⟩
    (fun w => if w = 0 then Fp61.ofNat 2 else Fp61.zero) = false := by decide

end Dsig.Hypergraph
