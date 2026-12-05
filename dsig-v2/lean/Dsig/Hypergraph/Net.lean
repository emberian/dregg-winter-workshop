import Dsig.Hypergraph.Ir

/-! # `Dsig.Hypergraph.Net`: netlists and their CSR image

A `Net` is a hypergraph as a list of edges, each with its own payload; `Net.toHg` lays it out in
the CSR form of `Hg` exactly as Rust `Builder::edge_into` does (payloads appended to `params` in
edge order, each `MatVec`/`Lookup` offset set to the arena length at that point, CSR offsets the
prefix sums of the source and target counts).

`toHg_edgeList` reads the CSR back: the edges of `n.toHg` are the edges of `n` with their payload
offsets placed. Offsets do not enter the relation, the order or the evaluator, so
`holds_toHg_iff`, `ordered_toHg` and `evalWires_toHg` let a generator be reasoned about as the
list of edges it wrote.
-/
namespace Dsig.Hypergraph

open Dsig.Piop

set_option autoImplicit false

structure Net where
  wires : List WSort
  edges : List Edge
  inputs : List Nat
  outputs : List Nat
  deriving Repr

/-- `[acc, acc + n₀, acc + n₀ + n₁, ...]`. -/
def prefixOffsets : List Nat → Nat → List Nat
  | [], acc => [acc]
  | n :: ns, acc => acc :: prefixOffsets ns (acc + n)

/-- Each edge's op with its payload offset in the arena. -/
def placeEdges : List Edge → Nat → List Edge
  | [], _ => []
  | ed :: es, acc => { ed with op := ed.op.withAt acc } :: placeEdges es (acc + ed.pl.length)

/-- `prefixOffsets` and `placeEdges` with an accumulator: their compiled forms
(`prefixOffsets_eq_tr`, `placeEdges_eq_tr`), so the emitter does not recurse once per edge. -/
def prefixOffsetsGo : List Nat → Nat → Array Nat → Array Nat
  | [], acc, out => out.push acc
  | n :: ns, acc, out => prefixOffsetsGo ns (acc + n) (out.push acc)

theorem prefixOffsetsGo_eq : ∀ (ns : List Nat) (acc : Nat) (out : Array Nat),
    prefixOffsetsGo ns acc out = out ++ (prefixOffsets ns acc).toArray
  | [], acc, out => by simp [prefixOffsetsGo, prefixOffsets]
  | n :: ns, acc, out => by
    simp [prefixOffsetsGo, prefixOffsets, prefixOffsetsGo_eq ns]

def prefixOffsetsTR (ns : List Nat) (acc : Nat) : List Nat := (prefixOffsetsGo ns acc #[]).toList

@[csimp] theorem prefixOffsets_eq_tr : @prefixOffsets = @prefixOffsetsTR := by
  funext ns acc
  simp [prefixOffsetsTR, prefixOffsetsGo_eq]

def placeEdgesGo : List Edge → Nat → Array Edge → Array Edge
  | [], _, out => out
  | ed :: es, acc, out => placeEdgesGo es (acc + ed.pl.length) (out.push { ed with op := ed.op.withAt acc })

theorem placeEdgesGo_eq : ∀ (es : List Edge) (acc : Nat) (out : Array Edge),
    placeEdgesGo es acc out = out ++ (placeEdges es acc).toArray
  | [], acc, out => by simp [placeEdgesGo, placeEdges]
  | ed :: es, acc, out => by
    simp [placeEdgesGo, placeEdges, placeEdgesGo_eq es]

def placeEdgesTR (es : List Edge) (acc : Nat) : List Edge := (placeEdgesGo es acc #[]).toList

@[csimp] theorem placeEdges_eq_tr : @placeEdges = @placeEdgesTR := by
  funext es acc
  simp [placeEdgesTR, placeEdgesGo_eq]

def Net.toHg (n : Net) : Hg where
  wires := n.wires
  ops := (placeEdges n.edges 0).map (·.op)
  sOffsets := prefixOffsets (n.edges.map (·.srcs.length)) 0
  sWires := (n.edges.map (·.srcs)).flatten
  tOffsets := prefixOffsets (n.edges.map (·.tgts.length)) 0
  tWires := (n.edges.map (·.tgts)).flatten
  inputs := n.inputs
  outputs := n.outputs
  params := (n.edges.map (·.pl)).flatten

/-- Every payload has its operation's length (Rust `edge_into` asserts this). -/
def Net.payloadsOk (n : Net) : Bool := n.edges.all fun ed => ed.pl.length == ed.op.payloadLen

def Net.ordered (n : Net) : Bool :=
  decide n.inputs.Nodup && orderedFrom n.edges n.inputs &&
  (List.range n.wires.length).all (· ∈ definedAfter n.edges n.inputs)

/-- `Net.ordered` with the defined wires in a hash set; the compiled `Net.ordered`
(`ordered_eq_hash`), so emission checks large netlists in linear time. -/
def Net.orderedHash (n : Net) : Bool :=
  nodupHash n.inputs && orderedFrom n.edges n.inputs &&
  let h := Std.HashSet.ofList (definedAfter n.edges n.inputs)
  (List.range n.wires.length).all fun w => h.contains w

@[csimp] theorem Net.ordered_eq_hash : @Net.ordered = @Net.orderedHash := by
  funext n
  simp only [Net.ordered, Net.orderedHash, nodupHash_eq, Std.HashSet.contains_ofList, List.elem_eq_mem]

def Net.Holds (n : Net) (v : Assign) : Prop := ∀ ed ∈ n.edges, edgeOk ed v = true

def Net.evalWires (n : Net) (x : List Fp61) : Option Assign :=
  if x.length = n.inputs.length then evalEdges n.edges (writeAll (fun _ => Fp61.zero) n.inputs x)
  else none

/-- Like `Net.evalWires`, totalizing out-of-range `Lookup` reads to `0`. -/
def Net.evalWiresTotal (n : Net) (x : List Fp61) : Option Assign :=
  if x.length = n.inputs.length then evalEdgesTotal n.edges (writeAll (fun _ => Fp61.zero) n.inputs x)
  else none

theorem Net.evalWires_eq_total {n : Net} {x : List Fp61} {u : Assign}
    (h : n.evalWires x = some u) : n.evalWiresTotal x = some u := by
  unfold Net.evalWires at h
  unfold Net.evalWiresTotal
  split at h
  · rename_i hl; simp only [hl, ↓reduceIte]; exact evalEdges_eq_total _ _ _ h
  · cases h

/-! ## Placing offsets changes nothing the semantics sees -/

theorem lookupLen_withAt (o : Nat) (op : Op) : (op.withAt o).lookupLen? = op.lookupLen? := by
  cases op <;> rfl

theorem terms_withAt (o : Nat) (op : Op) (pl : List Fp61) : (op.withAt o).terms pl = op.terms pl := by
  cases op <;> rfl

theorem edgeOk_withAt (ed : Edge) (o : Nat) (v : Assign) :
    edgeOk { ed with op := ed.op.withAt o } v = edgeOk ed v := by
  simp only [edgeOk, lookupLen_withAt, lookupOk, polyOk, Op.arity_withAt, terms_withAt]

theorem outVals_withAt (ed : Edge) (o : Nat) (ins : List Fp61) :
    outVals { ed with op := ed.op.withAt o } ins = outVals ed ins := by
  simp only [outVals, lookupLen_withAt, Op.arity_withAt, terms_withAt]

theorem placeEdges_length : ∀ (es : List Edge) (acc : Nat), (placeEdges es acc).length = es.length
  | [], _ => rfl
  | _ :: es, acc => by simp [placeEdges, placeEdges_length es]

theorem orderedFrom_placeEdges : ∀ (es : List Edge) (acc : Nat) (d : List Nat),
    orderedFrom (placeEdges es acc) d = orderedFrom es d
  | [], _, _ => rfl
  | ed :: es, acc, d => by simp [placeEdges, orderedFrom, orderedFrom_placeEdges es]

theorem definedAfter_placeEdges : ∀ (es : List Edge) (acc : Nat) (d : List Nat),
    definedAfter (placeEdges es acc) d = definedAfter es d
  | [], _, _ => rfl
  | ed :: es, acc, d => by simp [placeEdges, definedAfter, definedAfter_placeEdges es]

theorem evalEdges_placeEdges : ∀ (es : List Edge) (acc : Nat) (v : Assign),
    evalEdges (placeEdges es acc) v = evalEdges es v
  | [], _, _ => rfl
  | ed :: es, acc, v => by
    simp only [placeEdges, evalEdges]
    rw [outVals_withAt]
    split <;> simp_all [evalEdges_placeEdges es]

theorem mem_placeEdges : ∀ (es : List Edge) (acc : Nat) (e : Edge), e ∈ placeEdges es acc →
    ∃ ed ∈ es, ∃ o, e = { ed with op := ed.op.withAt o }
  | [], _, _, h => by simp [placeEdges] at h
  | ed :: es, acc, e, h => by
    simp only [placeEdges, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨ed, List.mem_cons_self .., acc, rfl⟩
    · obtain ⟨ed', hm, o, rfl⟩ := mem_placeEdges es _ e h
      exact ⟨ed', List.mem_cons_of_mem _ hm, o, rfl⟩

theorem mem_placeEdges_of_mem : ∀ (es : List Edge) (acc : Nat) (ed : Edge), ed ∈ es →
    ∃ o, { ed with op := ed.op.withAt o } ∈ placeEdges es acc
  | [], _, _, h => by simp at h
  | e :: es, acc, ed, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨acc, by simp [placeEdges]⟩
    · obtain ⟨o, ho⟩ := mem_placeEdges_of_mem es (acc + e.pl.length) ed h
      exact ⟨o, by simp only [placeEdges, List.mem_cons]; exact Or.inr ho⟩

/-! ## Reading the CSR back -/

theorem prefixOffsets_getD : ∀ (ns : List Nat) (acc e : Nat), e ≤ ns.length →
    (prefixOffsets ns acc).getD e 0 = acc + (ns.take e).sum
  | [], acc, e, h => by
    have : e = 0 := by simpa using h
    subst this; simp [prefixOffsets]
  | n :: ns, acc, e, h => by
    cases e with
    | zero => simp [prefixOffsets]
    | succ e =>
      simp only [prefixOffsets, List.getD_cons_succ, List.take_succ_cons, List.sum_cons]
      rw [prefixOffsets_getD ns (acc + n) e (by simpa using h)]
      omega

theorem slice_flatten {α : Type} : ∀ (ls : List (List α)) (e : Nat) (h : e < ls.length),
    slice ls.flatten ((ls.map List.length).take e).sum ((ls.map List.length).take (e + 1)).sum = ls[e]
  | [], _, h => absurd h (by simp)
  | l :: ls, e, h => by
    cases e with
    | zero => simp [slice]
    | succ e =>
      have ih := slice_flatten ls e (by simpa using h)
      simp only [List.map_cons, List.take_succ_cons, List.sum_cons, List.flatten_cons,
        List.getElem_cons_succ]
      rw [← ih]
      unfold slice
      rw [List.drop_length_add_append, Nat.add_sub_add_left]

theorem placeEdges_getElem : ∀ (es : List Edge) (acc e : Nat) (h : e < es.length),
    (placeEdges es acc)[e]'(by rw [placeEdges_length]; exact h) =
      { es[e] with op := es[e].op.withAt (acc + ((es.map (fun x => x.pl.length)).take e).sum) }
  | [], _, _, h => absurd h (by simp)
  | ed :: es, acc, e, h => by
    cases e with
    | zero => simp [placeEdges]
    | succ e =>
      simp only [placeEdges, List.getElem_cons_succ]
      rw [placeEdges_getElem es _ e (by simpa using h)]
      simp only [List.map_cons, List.take_succ_cons, List.sum_cons, Nat.add_assoc]

theorem sum_take_le (ns : List Nat) (e : Nat) : (ns.take e).sum ≤ ns.sum := by
  induction ns generalizing e with
  | nil => simp
  | cons n ns ih => cases e <;> simp [List.take_succ_cons, List.sum_cons]; have := ih ‹_›; omega

/-- The CSR accessors of `n.toHg` recover the edges of `n` (with placed payload offsets). -/
theorem toHg_edgeList (n : Net) (hpl : n.payloadsOk = true) :
    n.toHg.edgeList = placeEdges n.edges 0 := by
  unfold Net.payloadsOk at hpl
  simp only [List.all_eq_true, beq_iff_eq] at hpl
  apply List.ext_getElem
  · simp [Hg.edgeList, Net.toHg, placeEdges_length]
  · intro e h1 h2
    have he : e < n.edges.length := by rw [placeEdges_length] at h2; exact h2
    rw [placeEdges_getElem n.edges 0 e he]
    simp only [Hg.edgeList, Net.toHg, List.getElem_zipWith, List.getElem_range, List.getElem_map]
    rw [placeEdges_getElem n.edges 0 e he]
    have hle : e ≤ n.edges.length := by omega
    have hle1 : e + 1 ≤ n.edges.length := by omega
    simp only [Hg.srcs, Hg.tgts, Hg.payload, Nat.zero_add]
    rw [prefixOffsets_getD (n.edges.map (fun x => x.srcs.length)) 0 e (by simpa using hle),
      prefixOffsets_getD (n.edges.map (fun x => x.srcs.length)) 0 (e + 1) (by simpa using hle1),
      prefixOffsets_getD (n.edges.map (fun x => x.tgts.length)) 0 e (by simpa using hle),
      prefixOffsets_getD (n.edges.map (fun x => x.tgts.length)) 0 (e + 1) (by simpa using hle1)]
    have hS := slice_flatten (n.edges.map (·.srcs)) e (by simpa using he)
    have hT := slice_flatten (n.edges.map (·.tgts)) e (by simpa using he)
    have hP := slice_flatten (n.edges.map (·.pl)) e (by simpa using he)
    simp only [List.map_map, Function.comp_def, List.getElem_map] at hS hT hP
    simp only [Nat.zero_add, hS, hT]
    have hlen := hpl n.edges[e] (List.getElem_mem he)
    congr 1
    rw [Op.payloadLen_withAt]
    by_cases hz : n.edges[e].op.payloadLen = 0
    · rw [hz]
      have : n.edges[e].pl = [] := List.eq_nil_of_length_eq_zero (by rw [hlen, hz])
      rw [this]; simp [slice]
    · rw [Op.payloadAt_withAt_of_pos _ _ (by omega), ← hlen]
      have hsucc : ((n.edges.map (fun x : Edge => x.pl.length)).take (e + 1)).sum =
          ((n.edges.map (fun x : Edge => x.pl.length)).take e).sum + n.edges[e].pl.length := by
        rw [List.take_add_one, List.sum_append]
        simp [List.getElem?_eq_getElem he]
      rw [← hsucc]
      exact hP

/-- The relation of the CSR image is the relation of the netlist. -/
theorem holds_toHg_iff (n : Net) (hpl : n.payloadsOk = true) (v : Assign) :
    n.toHg.Holds v ↔ n.Holds v := by
  unfold Hg.Holds Net.Holds
  rw [toHg_edgeList n hpl]
  constructor
  · intro h ed hed
    obtain ⟨o, ho⟩ := mem_placeEdges_of_mem n.edges 0 ed hed
    rw [← edgeOk_withAt ed o]
    exact h _ ho
  · intro h e he
    obtain ⟨ed, hm, o, rfl⟩ := mem_placeEdges n.edges 0 e he
    rw [edgeOk_withAt]
    exact h ed hm

theorem ordered_toHg (n : Net) (hpl : n.payloadsOk = true) : n.toHg.ordered = n.ordered := by
  simp only [Hg.ordered, Net.ordered, toHg_edgeList n hpl, orderedFrom_placeEdges,
    definedAfter_placeEdges]
  rfl

theorem evalWires_toHg (n : Net) (hpl : n.payloadsOk = true) (x : List Fp61) :
    n.toHg.evalWires x = n.evalWires x := by
  simp only [Hg.evalWires, Net.evalWires, toHg_edgeList n hpl, evalEdges_placeEdges]
  rfl

/-- The three evaluator theorems, for a netlist through its CSR image. -/
theorem Net.evalWires_spec {n : Net} {x : List Fp61} {v : Assign} (hpl : n.payloadsOk = true)
    (hord : n.ordered = true) (h : n.evalWires x = some v) :
    n.Holds v ∧ (∀ (k : Nat) (hk : k < n.inputs.length) (hx : k < x.length), v n.inputs[k] = x[k]) ∧
    ∀ u : Assign, n.Holds u → (∀ (k : Nat) (hk : k < n.inputs.length) (hx : k < x.length),
      u n.inputs[k] = x[k]) → ∀ w < n.wires.length, u w = v w := by
  rw [← ordered_toHg n hpl] at hord
  rw [← evalWires_toHg n hpl] at h
  obtain ⟨hh, hl, hin⟩ := evalWires_holds hord h
  refine ⟨(holds_toHg_iff n hpl v).mp hh, fun k hk _ => hin k hk, fun u hu hux w hw => ?_⟩
  exact evalWires_unique hord h ((holds_toHg_iff n hpl u).mpr hu) hux w hw

end Dsig.Hypergraph
