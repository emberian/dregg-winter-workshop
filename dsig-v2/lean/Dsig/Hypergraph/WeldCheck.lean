import Dsig.Hypergraph.WeldSound

/-! # `Dsig.Hypergraph.WeldCheck`: the checked lowering and its soundness on the CSR circuit

`lowerTop_sound` (`WeldSound.lean`) is a statement about the netlist `c.net`. The prover and the
verifier of the weld run on `c.hg`, the CSR form whose lookup tables are shared
(`dedup_lookup_params`, `dedupGo`). This file closes that gap:

* `dedupGo_rel`, `hg_edgeList_getElem`, `hg_holds_iff`: on a netlist whose payloads have their
  operations' lengths, `c.hg.Holds v ↔ c.net.Holds v` for every assignment `v` (the shared table
  read at an edge's new offset is that edge's own payload).
* `Region.check`: the Rust `Region::check` (port types of every node, `Gamma`/`Theta` boundaries
  and carries, `Box` argument sorts against the box's input sorts, field-sorted box outputs, the
  box netlist well formed).
* `lowerChecked`: `lower_impl` in the Rust's order: `Region.check`, the lowering, then the
  checks of `Builder::edge_into` (payload lengths) and of `OpenHypergraph::validate` (`Hg.wf`)
  on the shared-table circuit. `lowerChecked_wf` gives `Hg.wf c.hg` and `c.net.payloadsOk`.
* `lowerChecked_sound`: the soundness theorem on `c.hg`.

Falsifiers: `falsifier_box_index_arg_refused` (a `Box` whose input feeds a `Lookup` gets a word argument:
the unchecked lowering returns a circuit that is not well formed, the checked one refuses it at
`Region.check`) and `falsifier_dedup_needs_payload_lengths` (a netlist with a short lookup payload:
its shared-table form reads a neighbouring payload, so `Holds` of the two forms differ; this is
why `lowerChecked` checks payload lengths).

`Hg.wf c.hg` is decided by `lowerChecked`, as the Rust decides it by `validate`; it is not
proved from `Region.check`, and it does not follow from it: a `Gamma` whose arms return two
different `Index` arguments passes `Region.check`, and its merge multiplies `Index` wires, which
`validate` refuses (`falsifier_gamma_index_merge_fails_validate`).
-/
namespace Dsig.Hypergraph.Weld

open Dsig.Piop
open Dsig.Hypergraph

set_option autoImplicit false

/-! ## Shared lookup tables do not change the relation -/

theorem slice_append_of_le {α : Type} (P T : List α) (a n : Nat) (h : a + n ≤ P.length) :
    slice (P ++ T) a (a + n) = slice P a (a + n) := by
  simp only [slice, Nat.add_sub_cancel_left, List.drop_append]
  rw [List.take_append_of_le_length (by simp; omega)]

theorem slice_append_self {α : Type} (P pl : List α) :
    slice (P ++ pl) P.length (P.length + pl.length) = pl := by
  simp [slice]

theorem withAt_payloadAt (op : Op) : op.withAt op.payloadAt = op := by
  cases op <;> rfl

/-- An edge and its op in the shared-table circuit: the op at some offset `a`, and the
parameters read there are the edge's payload. -/
def DedupRel (P : List Fp61) (ed : Edge) (op : Op) : Prop :=
  ∃ a, op = ed.op.withAt a ∧ slice P a (a + ed.pl.length) = ed.pl

def SeenOk (P : List Fp61) (seen : List (List Fp61 × Nat)) : Prop :=
  ∀ q ∈ seen, q.2 + q.1.length ≤ P.length ∧ slice P q.2 (q.2 + q.1.length) = q.1

/-- A newly interned lookup payload begins at the old end of the parameter array. -/
theorem seen_payload (P pl : List Fp61) : SeenOk (P ++ pl) [(pl, P.length)] := by
  intro q hq
  obtain rfl := List.mem_singleton.mp hq
  exact ⟨by simp, slice_append_self P pl⟩

theorem SeenOk.append {P : List Fp61} {seen : List (List Fp61 × Nat)} (h : SeenOk P seen)
    (T : List Fp61) : SeenOk (P ++ T) seen := fun q hq => by
  obtain ⟨h1, h2⟩ := h q hq
  refine ⟨by simp; omega, ?_⟩
  rw [slice_append_of_le P T _ _ h1, h2]

theorem DedupRel.lift {P T : List Fp61} {ed : Edge} {op : Op}
    (a : Nat) (hop : op = ed.op.withAt a) (hle : a + ed.pl.length ≤ P.length)
    (hs : slice P a (a + ed.pl.length) = ed.pl) : DedupRel (P ++ T) ed op :=
  ⟨a, hop, by rw [slice_append_of_le P T _ _ hle, hs]⟩

/-- `dedupGo` lays out a prefix-extension of its parameters, and pairs every edge with an op
whose payload, read in the final parameters, is the edge's own. -/
theorem dedupGo_rel : ∀ (es : List Edge) (P : List Fp61) (seen : List (List Fp61 × Nat)) (acc : List Op),
    (∀ ed ∈ es, ed.pl.length = ed.op.payloadLen) → SeenOk P seen →
    ∃ T new, (dedupGo es P seen acc).1 = P ++ T ∧ (dedupGo es P seen acc).2 = acc.reverse ++ new ∧
      Forall2 (DedupRel (dedupGo es P seen acc).1) es new
  | [], P, seen, acc, _, _ => ⟨[], [], by simp [dedupGo], by simp [dedupGo], .nil⟩
  | ed :: es, P, seen, acc, hpl, hseen => by
    have hpl' : ∀ e ∈ es, e.pl.length = e.op.payloadLen := fun e he => hpl e (List.mem_cons_of_mem _ he)
    have hed := hpl ed List.mem_cons_self
    -- the step that appends `ed.pl` at the end of `P`
    have appendCase : ∀ (seen' : List (List Fp61 × Nat)), SeenOk (P ++ ed.pl) seen' →
        ∃ T new, (dedupGo es (P ++ ed.pl) seen' (ed.op.withAt P.length :: acc)).1 = P ++ T ∧
          (dedupGo es (P ++ ed.pl) seen' (ed.op.withAt P.length :: acc)).2 = acc.reverse ++ new ∧
          Forall2 (DedupRel (dedupGo es (P ++ ed.pl) seen' (ed.op.withAt P.length :: acc)).1) (ed :: es) new := by
      intro seen' hs'
      obtain ⟨T, new, hT, hn, hf⟩ := dedupGo_rel es (P ++ ed.pl) seen' (ed.op.withAt P.length :: acc) hpl' hs'
      refine ⟨ed.pl ++ T, ed.op.withAt P.length :: new, by rw [hT]; simp, by rw [hn]; simp, ?_⟩
      rw [hT] at hf ⊢
      exact .cons (DedupRel.lift (P := P ++ ed.pl) P.length rfl (by simp) (slice_append_self P ed.pl)) hf
    unfold dedupGo
    split
    · rename_i hz
      have hnil : ed.pl = [] := List.eq_nil_of_length_eq_zero (by rw [hed, hz])
      obtain ⟨T, new, hT, hn, hf⟩ := dedupGo_rel es P seen (ed.op :: acc) hpl' hseen
      refine ⟨T, ed.op :: new, hT, by rw [hn]; simp, .cons ⟨ed.op.payloadAt, (withAt_payloadAt _).symm, ?_⟩ hf⟩
      rw [hnil]; simp [slice]
    · split
      · rename_i len o
        split
        · rename_i q at_ hfind
          have hmem := List.mem_of_find?_eq_some hfind
          have hq := List.find?_some hfind
          simp only [beq_iff_eq] at hq
          obtain ⟨hle, hsl⟩ := hseen _ hmem
          simp only [hq] at hle hsl
          obtain ⟨T, new, hT, hn, hf⟩ := dedupGo_rel es P seen (ed.op.withAt at_ :: acc) hpl' hseen
          refine ⟨T, ed.op.withAt at_ :: new, hT, by rw [hn]; simp, ?_⟩
          rw [hT] at hf ⊢
          exact .cons (DedupRel.lift at_ rfl hle hsl) hf
        · apply appendCase
          intro q hq
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hq
          · exact seen_payload P ed.pl _ List.mem_cons_self
          · exact hseen.append ed.pl q hq
      · exact appendCase seen (hseen.append ed.pl)

theorem Forall2.getElem_rel {α β : Type} {P : α → β → Prop} {as : List α} {bs : List β}
    (h : Forall2 P as bs) (i : Nat) (hi : i < bs.length) :
    P (as[i]'(by rw [h.length_eq]; exact hi)) bs[i] :=
  h.get i _ hi

theorem dedup_facts (n : Net) (hpl : n.payloadsOk = true) :
    (dedupGo n.edges [] [] []).2.length = n.edges.length ∧
    Forall2 (DedupRel (dedupGo n.edges [] [] []).1) n.edges (dedupGo n.edges [] [] []).2 := by
  unfold Net.payloadsOk at hpl
  simp only [List.all_eq_true, beq_iff_eq] at hpl
  obtain ⟨_, new, _, hn, hf⟩ := dedupGo_rel n.edges [] [] [] hpl (fun _ h => by cases h)
  simp only [List.reverse_nil, List.nil_append] at hn
  rw [hn]
  exact ⟨hf.length_eq.symm, hf⟩

/-- The circuit the weld proves with, edge for edge: edge `e` of `c.hg` is edge `e` of the
netlist with its op moved to the offset of its (shared) table. -/
theorem hg_edgeList_getElem (c : RegionCircuit) (hpl : c.net.payloadsOk = true) :
    c.hg.edgeList.length = c.net.edges.length ∧
    ∀ (e : Nat) (h1 : e < c.hg.edgeList.length) (h2 : e < c.net.edges.length),
      ∃ a, c.hg.edgeList[e] = { c.net.edges[e] with op := c.net.edges[e].op.withAt a } := by
  obtain ⟨hlen, hrel⟩ := dedup_facts c.net hpl
  have hcsr := toHg_edgeList c.net hpl
  have hlen0 : c.net.toHg.edgeList.length = c.net.edges.length := by rw [hcsr, placeEdges_length]
  have hl : c.hg.edgeList.length = c.net.edges.length := by
    simp [RegionCircuit.hg, Hg.edgeList, hlen]
  refine ⟨hl, fun e h1 h2 => ?_⟩
  have h3 : e < (dedupGo c.net.edges [] [] []).2.length := by rw [hlen]; exact h2
  obtain ⟨a, hop, hsl⟩ := hrel.get e h2 h3
  have h0 : e < c.net.toHg.edgeList.length := by rw [hlen0]; exact h2
  -- sources and targets are those of the netlist
  have hst : c.net.toHg.edgeList[e] = { c.net.edges[e] with
      op := c.net.edges[e].op.withAt (0 + ((c.net.edges.map (fun x => x.pl.length)).take e).sum) } := by
    have := congrArg (fun l => l[e]?) hcsr
    rw [List.getElem?_eq_getElem h0, List.getElem?_eq_getElem (by rw [placeEdges_length]; exact h2),
      placeEdges_getElem c.net.edges 0 e h2] at this
    exact Option.some.inj this
  have hsrc : c.net.toHg.srcs e = c.net.edges[e].srcs := by
    have := congrArg Edge.srcs hst
    simpa [Hg.edgeList] using this
  have htgt : c.net.toHg.tgts e = c.net.edges[e].tgts := by
    have := congrArg Edge.tgts hst
    simpa [Hg.edgeList] using this
  refine ⟨a, ?_⟩
  unfold Net.payloadsOk at hpl
  simp only [List.all_eq_true, beq_iff_eq] at hpl
  have hle := hpl c.net.edges[e] (List.getElem_mem h2)
  simp only [RegionCircuit.hg, Hg.edgeList, List.getElem_zipWith, List.getElem_range]
  simp only [Hg.srcs, Hg.tgts] at hsrc htgt
  simp only [Hg.srcs, Hg.tgts, hsrc, htgt]
  rw [hop]
  congr 1
  · simp only [Hg.payload]
    rw [Op.payloadLen_withAt]
    by_cases hz : c.net.edges[e].op.payloadLen = 0
    · rw [hz]
      have : c.net.edges[e].pl = [] := List.eq_nil_of_length_eq_zero (by rw [hle, hz])
      rw [this]; simp [slice]
    · rw [Op.payloadAt_withAt_of_pos _ _ (by omega), ← hle]
      exact hsl

/-- **The shared-table circuit has the netlist's relation.** -/
theorem hg_holds_iff (c : RegionCircuit) (hpl : c.net.payloadsOk = true) (v : Assign) :
    c.hg.Holds v ↔ c.net.Holds v := by
  obtain ⟨hl, hget⟩ := hg_edgeList_getElem c hpl
  unfold Hg.Holds Net.Holds
  constructor
  · intro h ed hed
    obtain ⟨e, he, rfl⟩ := List.getElem_of_mem hed
    obtain ⟨a, ha⟩ := hget e (by rw [hl]; exact he) he
    rw [← edgeOk_withAt _ a, ← ha]
    exact h _ (List.getElem_mem _)
  · intro h ed hed
    obtain ⟨e, he, rfl⟩ := List.getElem_of_mem hed
    obtain ⟨a, ha⟩ := hget e he (by rw [← hl]; exact he)
    rw [ha, edgeOk_withAt]
    exact h _ (List.getElem_mem _)

theorem hg_inputs (c : RegionCircuit) : c.hg.inputs = c.net.inputs := rfl
theorem hg_outputs (c : RegionCircuit) : c.hg.outputs = c.net.outputs := rfl

/-! ## `Region::check` -/

/-- `box_in_ty`. -/
def boxInTy : WSort → Ty
  | .field => .field
  | .index => .index

/-- `port_ty` against the input types `tys` and the output types `nt` of the nodes before. -/
def portTy (tys : List Ty) (nt : List (List Ty)) : Port → Option Ty
  | .inp i => tys[i]?
  | .out n k => nt[n]? >>= (·[k]?)

def wantTy (tys : List Ty) (nt : List (List Ty)) (p : Port) (t : Ty) (what : String) : Except String Unit :=
  match portTy tys nt p with
  | some u => if u = t then .ok () else .error s!"{what}: expected {repr t}, found {repr u}"
  | none => .error s!"{what}: port out of range or used before definition"

def portTys (tys : List Ty) (nt : List (List Ty)) (ps : List Port) : Except String (List Ty) :=
  ps.mapM fun p => match portTy tys nt p with
    | some t => .ok t
    | none => .error "port out of range or used before definition"

/-- The input sorts of a box netlist (`input_sorts`; an out-of-range wire reads as `Index`, and
`Hg.wf` refuses it). -/
def boxInputSorts (g : Net) : List WSort := g.inputs.map fun w => g.wires.getD w .index

def boxArgsOk (tys : List Ty) (nt : List (List Ty)) : List Port → List WSort → Except String Unit
  | a :: as, s :: ss => do
    wantTy tys nt a (boxInTy s) "box argument"
    boxArgsOk tys nt as ss
  | _, _ => .ok ()

mutual
/-- `Region::check`: every port, boundary and loop carry has its type, recursively. -/
def Region.check : Region → Except String Unit
  | .mk tys nodes outs => do
    let nt ← checkNodes tys nodes []
    if outs.all fun p => (portTy tys nt p).isSome then .ok ()
    else .error "region output: port out of range"

def checkNodes (tys : List Ty) : List Node → List (List Ty) → Except String (List (List Ty))
  | [], nt => .ok nt
  | n :: ns, nt => do
    checkNode tys nt n
    checkNodes tys ns (nt ++ [nodeTy n])

def checkNode (tys : List Ty) (nt : List (List Ty)) : Node → Except String Unit
  | .const _ => .ok ()
  | .word _ a b => do
    wantTy tys nt a .word "word op"
    wantTy tys nt b .word "word op"
  | .shift _ a k => do
    wantTy tys nt a .word "shift"
    if 64 ≤ k then .error "shift by 64 or more" else .ok ()
  | .embed a => wantTy tys nt a .word "embed"
  | .narrow bits a => do
    wantTy tys nt a .field "narrow"
    if bits > maxBits then .error "narrow wider than 59 bits" else .ok ()
  | .gamma pred args t e => do
    wantTy tys nt pred .word "gamma predicate"
    let at_ ← portTys tys nt args
    if t.inputs ≠ at_ then .error "gamma arm inputs differ from its arguments"
    t.check
    if e.inputs ≠ at_ then .error "gamma arm inputs differ from its arguments"
    e.check
    if t.outTys ≠ e.outTys then .error "gamma arms disagree on outputs" else .ok ()
  | .theta _ args body => do
    let at_ ← portTys tys nt args
    if body.inputs ≠ at_ then .error "theta body inputs differ from its arguments"
    body.check
    if body.outTys ≠ body.inputs then .error "theta carries: body outputs differ from inputs" else .ok ()
  | .box hg args => do
    if !(hg.payloadsOk && hg.toHg.wf) then .error "box: netlist not well formed"
    if args.length ≠ hg.inputs.length then .error "box: argument count"
    boxArgsOk tys nt args (boxInputSorts hg)
    if hg.outputs.all (fun w => hg.wires.getD w .index == .field) then .ok ()
    else .error "box: index-sorted output"
end

/-! ## The checked lowering -/

/-- `lower_impl` without witness values, in the Rust's order: `Region::check`, the lowering, the
payload lengths `Builder::edge_into` asserts, and `validate` on the shared-table circuit. It
refuses more than the Rust: a `Box` netlist must be `Net.ordered` (distinct inputs, every target
fresh, every wire driven), where the Rust `splice` only refuses a wire read before it is driven. -/
def lowerChecked (r : Region) (bits : List Nat) : Except String RegionCircuit := do
  r.check
  let c ← lowerTop r bits
  if !c.net.payloadsOk then .error "edge payload of the wrong length"
  if !c.hg.wf then .error "the lowered circuit is not well formed"
  pure c

/-- What `lowerChecked` establishes: the region type-checks, the circuit is `lowerTop`'s, its
payloads have their lengths and its shared-table form is well formed. -/
theorem lowerChecked_wf {r : Region} {bits : List Nat} {c : RegionCircuit}
    (h : lowerChecked r bits = .ok c) :
    r.check = .ok () ∧ lowerTop r bits = .ok c ∧ c.net.payloadsOk = true ∧ c.hg.wf = true := by
  unfold lowerChecked at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i u hc
  split at h
  · cases h
  rename_i c' hl
  simp only [pure, Except.pure] at h
  by_cases hp : c'.net.payloadsOk = true
  · by_cases hw : c'.hg.wf = true
    · simp only [hp, hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
      subst h
      exact ⟨hc, hl, hp, hw⟩
    · simp [hp, hw] at h
  · simp [hp] at h

/-- **Soundness of the weld's circuit, on the circuit the prover runs on.** If
`lowerChecked r bits = c`, an assignment that satisfies every edge of `c.hg` (the CSR circuit
with shared lookup tables, which `Hg.wf` accepts) and carries `0` on every zero-check output,
with public inputs `xs` that `check_public` accepts, carries on its region outputs the values of
`Region.eval r xs`; a word output with a static width is below `2^width`. -/
theorem lowerChecked_sound (r : Region) (bits : List Nat) (c : RegionCircuit)
    (h : lowerChecked r bits = .ok c)
    (v : Assign) (xs : List Val) (hholds : c.hg.Holds v)
    (hzero : ∀ z ∈ c.hg.outputs.drop c.nOutputs, v z = Fp61.zero)
    (hpub : Forall2 (fun w x => (v w).val = Val.asWord x) (c.hg.inputs.take c.nPublic) xs)
    (hok : PubOk r.inputs bits xs) :
    c.hg.wf = true ∧ ∃ ys, r.eval xs = some ys ∧
      Forall2 (fun w y => (v w).val = Val.asWord y) (c.hg.outputs.take c.nOutputs) ys ∧
      ∀ (i b : Nat) (y : Val), c.outputBits[i]? = some (some b) → ys[i]? = some y → y.asWord < 2 ^ b := by
  obtain ⟨_, hl, hpl, hwf⟩ := lowerChecked_wf h
  exact ⟨hwf, lowerTop_sound r bits c hl v xs ((hg_holds_iff c hpl v).mp hholds) hzero hpub hok⟩

/-- The output types a checked circuit declares are the region's: a verifier reading an output as
a word, a field element or a table index reads it as `Region.eval` produces it. -/
theorem lowerTop_outputTys {r : Region} {bits : List Nat} {c : RegionCircuit}
    (h : lowerTop r bits = .ok c) : c.outputTys = r.outTys := by
  unfold lowerTop at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals (cases h; try rfl)

theorem lowerChecked_outputTys {r : Region} {bits : List Nat} {c : RegionCircuit}
    (h : lowerChecked r bits = .ok c) : c.outputTys = r.outTys :=
  lowerTop_outputTys (lowerChecked_wf h).2.1

/-! ## Receiver checks -/

/-- `public_input_fp` and `check_public` on the circuit's declared types and widths.
The three lists must end together. Index inputs are words below the field modulus. -/
def checkPublicInputs : List Ty → List Nat → List Val → Bool
  | [], [], [] => true
  | t :: ts, b :: bs, x :: xs =>
    (match t, x with
      | .word, .w n => decide (n < 2 ^ b)
      | .index, .w n => decide (n < p61)
      | .field, .f _ => true
      | _, _ => false) && checkPublicInputs ts bs xs
  | _, _, _ => false

def RegionCircuit.checkPublic (c : RegionCircuit) (xs : List Val) : Bool :=
  xs.length == c.nPublic && checkPublicInputs c.inputTys c.inputBits xs

theorem checkPublicInputs_sound : ∀ ts bs xs, checkPublicInputs ts bs xs = true → PubOk ts bs xs
  | [], [], [], _ => trivial
  | t :: ts, b :: bs, x :: xs, h => by
    simp only [checkPublicInputs, Bool.and_eq_true] at h
    refine ⟨?_, checkPublicInputs_sound ts bs xs h.2⟩
    intro ht
    subst t
    cases x <;> simp_all [Val.asWord]
  | [], [], _ :: _, h | [], _ :: _, _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by cases h

theorem checked_public_ok {r : Region} {bits : List Nat} {c : RegionCircuit} {xs : List Val}
    (h : lowerChecked r bits = .ok c) (hp : c.checkPublic xs = true) : PubOk r.inputs bits xs := by
  have hl := (lowerChecked_wf h).2.1
  have spec : c.inputTys = r.inputs ∧ c.inputBits = bits := by
    unfold lowerTop at hl
    simp only [bind, Except.bind, pure, Except.pure] at hl
    repeat' split at hl
    all_goals (cases hl <;> exact ⟨rfl, rfl⟩)
  unfold RegionCircuit.checkPublic at hp
  rw [spec.1, spec.2] at hp
  exact checkPublicInputs_sound _ _ _ (Bool.and_eq_true_iff.mp hp).2

/-- The CSR soundness statement for inputs checked against the very circuit received. -/
theorem checked_public_eval (r : Region) (bits : List Nat) (c : RegionCircuit)
    (h : lowerChecked r bits = .ok c) (v : Assign) (xs : List Val)
    (hp : c.checkPublic xs = true) (hholds : c.hg.Holds v)
    (hzero : ∀ z ∈ c.hg.outputs.drop c.nOutputs, v z = Fp61.zero)
    (hpub : Forall2 (fun w x => (v w).val = Val.asWord x) (c.hg.inputs.take c.nPublic) xs) :
    c.hg.wf = true ∧ ∃ ys, r.eval xs = some ys ∧
      Forall2 (fun w y => (v w).val = Val.asWord y) (c.hg.outputs.take c.nOutputs) ys ∧
      ∀ (i b : Nat) (y : Val), c.outputBits[i]? = some (some b) → ys[i]? = some y → y.asWord < 2 ^ b :=
  lowerChecked_sound r bits c h v xs hholds hzero hpub (checked_public_ok h hp)

/-- The selector of an outer Gamma, after checking its comparison edges and zeros. -/
theorem checkedSelector {p : Lv} {P : Val} {st : LSt} {v : Assign} (hi : Inv st) (hp : R v p P)
    (hs : satB (nonzeroH p none st).2 v = true) :
    IsBit v (nonzeroH p none st).1 ∧ (iv (v (nonzeroH p none st).1) = 1 ↔ P.asWord ≠ 0) :=
  nonzeroH_sound p none st hi v P ((satB_iff _ _).mp hs) trivial hp

/-- Both branches of the selection, including the zero branch where the subtraction
edge must produce one. The selector is also used to merge the results. -/
theorem checkedArm {p : Lv} {P : Val} {st : LSt} {v : Assign} (hi : Inv st) (hp : R v p P)
    (hs : satB (armActs (nonzeroH p none st).1 none (nonzeroH p none st).2).2 v = true) :
    let nz := nonzeroH p none st
    let arms := armActs nz.1 none nz.2
    On v (some (if P.asWord ≠ 0 then arms.1.1 else arms.1.2)) := by
  let nz := nonzeroH p none st
  have i1 := (nonzeroH_good p none st hi).2
  have hs2 := (satB_iff _ _).mp hs
  have hs1 := Sat.of_ext (armActs_good nz.1 none nz.2 i1).1 hs2
  obtain ⟨hb, he⟩ := checkedSelector hi hp ((satB_iff _ _).mpr hs1)
  obtain ⟨ht, hf⟩ := armActs_sound nz.1 none nz.2 i1 v hs2 trivial
  dsimp only
  split
  · rename_i hn
    exact ht (he.mpr hn)
  · rename_i hz
    exact hf (Or.resolve_right hb (fun h => hz (he.mp h)))

/-- Lower both arms in the order used by `lowerNode`. The then arm starts
after the activity gates, the else arm after the then arm. Check the final
state once and read the outputs of whichever arm was taken. -/
theorem checkedArm_eval {p : Lv} {P : Val} {st stT stE : LSt} {v : Assign}
    (hi : Inv st) (hp : R v p P) (t e : Region) (ins tv ev : List Lv) (xs : List Val)
    (ht : let nz := nonzeroH p none st
          let arms := armActs nz.1 none nz.2
          lowerRegion t ins (some arms.1.1) arms.2 = .ok (tv, stT))
    (he : let nz := nonzeroH p none st
          let arms := armActs nz.1 none nz.2
          lowerRegion e ins (some arms.1.2) stT = .ok (ev, stE))
    (hs : satB stE v = true) (hx : Forall2 (R v) ins xs) :
    ∃ ys, (if P.asWord ≠ 0 then t else e).eval xs = some ys ∧
      Forall2 (R v) (if P.asWord ≠ 0 then tv else ev) ys := by
  let nz := nonzeroH p none st
  let arms := armActs nz.1 none nz.2
  have i1 := (nonzeroH_good p none st hi).2
  have i2 := (armActs_good nz.1 none nz.2 i1).2
  obtain ⟨extT, iT, runT⟩ := lowerRegion_sound t ins (some arms.1.1) arms.2 stT tv ht i2
  obtain ⟨extE, _, runE⟩ := lowerRegion_sound e ins (some arms.1.2) stT stE ev he iT
  have satE := (satB_iff _ _).mp hs
  have satT := Sat.of_ext extE satE
  have taken : On v (some (if P.asWord ≠ 0 then arms.1.1 else arms.1.2)) :=
    checkedArm hi hp ((satB_iff _ _).mpr (Sat.of_ext extT satT))
  by_cases hn : P.asWord ≠ 0
  · rw [ite_eq_left hn] at taken
    rw [ite_eq_left hn, ite_eq_left hn]
    exact runT v xs satT taken hx
  · rw [ite_eq_right hn] at taken
    rw [ite_eq_right hn, ite_eq_right hn]
    exact runE v xs satE taken hx

/-- The word width, index modulus and value sort are each enforced. -/
example :
    checkPublicInputs [.word, .index] [3, 0] [.w 7, .w (p61 - 1)] = true ∧
    checkPublicInputs [.word, .index] [3, 0] [.w 8, .w 0] = false ∧
    checkPublicInputs [.word, .index] [3, 0] [.w 7, .w p61] = false ∧
    checkPublicInputs [.word, .index] [3, 0] [.f Fp61.one, .w 0] = false := by decide

/-! ## Falsifiers -/

/-- A box whose input is a table index: `y = [10, 20][i]`. -/
def lookupBox : Net :=
  { wires := [.index, .field],
    edges := [⟨.lookup 2 0, [Fp61.ofNat 10, Fp61.ofNat 20], [0], [1]⟩],
    inputs := [0], outputs := [1] }

/-- The box applied to a word input: a wrong-sort argument. -/
def rBoxWordArg : Region := .mk [.word] [.box lookupBox [.inp 0]] [.out 0 0]

/-- The same box applied to an index input: well sorted. -/
def rBoxIndexArg : Region := .mk [.index] [.box lookupBox [.inp 0]] [.out 0 0]

def isOk {α : Type} : Except String α → Bool
  | .ok _ => true
  | .error _ => false

def hgWfOf : Except String RegionCircuit → Bool
  | .ok c => c.hg.wf
  | .error _ => false

/-- The unchecked lowering accepts the word argument and returns a circuit whose `Lookup` reads a
`Field` wire (`Hg.wf` refuses it: the prover's range argument covers `Index` wires); the checked
lowering refuses the region at `Region.check`. With an `Index` argument both accept and the
circuit is well formed. -/
theorem falsifier_box_index_arg_refused :
    isOk (lowerTop rBoxWordArg [8]) = true ∧ hgWfOf (lowerTop rBoxWordArg [8]) = false ∧
    isOk (rBoxWordArg.check) = false ∧ isOk (lowerChecked rBoxWordArg [8]) = false ∧
    isOk (lowerChecked rBoxIndexArg [0]) = true ∧ hgWfOf (lowerChecked rBoxIndexArg [0]) = true := by
  decide +kernel

/-- A `Gamma` whose arms return two different `Index` arguments passes `Region.check`; its merge
multiplies `Index` wires, which `validate` refuses (so `Hg.wf` is not a consequence of
`Region.check`, and `lowerChecked` decides it, as the Rust does). -/
def rGammaIndex : Region :=
  .mk [.word, .index, .index]
    [.gamma (.inp 0) [.inp 1, .inp 2] (.mk [.index, .index] [] [.inp 0]) (.mk [.index, .index] [] [.inp 1])]
    [.out 0 0]

theorem falsifier_gamma_index_merge_fails_validate :
    isOk rGammaIndex.check = true ∧ isOk (lowerTop rGammaIndex [1, 0, 0]) = true ∧
    hgWfOf (lowerTop rGammaIndex [1, 0, 0]) = false ∧ isOk (lowerChecked rGammaIndex [1, 0, 0]) = false := by
  decide +kernel

/-- Two lookups, the first with a one-entry payload for a two-entry table. The netlist relation
refuses the short payload; the shared-table form reads the first entry of the next payload as
the second entry, so its relation holds on the same assignment. -/
def shortPayloadCircuit : RegionCircuit :=
  { net := { wires := [.index, .field, .index, .field],
             edges := [⟨.lookup 2 0, [Fp61.ofNat 7], [0], [1]⟩, ⟨.lookup 2 0, [Fp61.ofNat 9, Fp61.ofNat 5], [2], [3]⟩],
             inputs := [0, 2], outputs := [1, 3] },
    nPublic := 2, nOutputs := 2, inputTys := [.index, .index], inputBits := [0, 0],
    outputTys := [.field, .field], outputBits := [none, none], rangeLookups := 0, hints := [] }

def shortVals : Assign := fun w =>
  if w = 0 then Fp61.ofNat 1 else if w = 1 then Fp61.ofNat 9 else if w = 2 then Fp61.ofNat 0 else Fp61.ofNat 9

theorem falsifier_dedup_needs_payload_lengths :
    shortPayloadCircuit.net.payloadsOk = false ∧
    shortPayloadCircuit.hg.edgeList.all (fun ed => edgeOk ed shortVals) = true ∧
    shortPayloadCircuit.net.edges.all (fun ed => edgeOk ed shortVals) = false := by
  decide +kernel

/-- A `Gamma` whose then-arm reads `lookupBox` (`[10, 20]`) and whose else-arm returns `99`.
When the predicate is `0` (else-arm taken) and the index is `99` (out of bounds for `[10, 20]`):
* `Region.eval` returns `99` (and when the then-arm is taken with `idx = 99`, totalized
  `Region.eval` returns `0`);
* `lowerChecked` gates the lookup via `Op.gateIndex`, so the lowered circuit is well formed,
  evaluates cleanly with `0 * 99 = 0 < 2`, and outputs `99`. -/
def const99Box : Net :=
  { wires := [.index, .field],
    edges := [⟨.const (Fp61.ofNat 99), [], [], [1]⟩],
    inputs := [0], outputs := [1] }

def rGammaGatedLookup : Region :=
  .mk [.word, .index]
    [.gamma (.inp 0) [.inp 1]
      (.mk [.index] [.box lookupBox [.inp 0]] [.out 0 0])
      (.mk [.index] [.box const99Box [.inp 0]] [.out 0 0])]
    [.out 0 0]

theorem falsifier_gamma_untaken_oob_lookup_gated :
    rGammaGatedLookup.eval [.w 0, .w 99] = some [.f (Fp61.ofNat 99)] ∧
    rGammaGatedLookup.eval [.w 1, .w 99] = some [.f Fp61.zero] ∧
    rGammaGatedLookup.eval [.w 1, .w 1] = some [.f (Fp61.ofNat 20)] ∧
    (match lowerChecked rGammaGatedLookup [1, 0] with
     | .ok c => c.hg.wf && c.net.ordered &&
       (c.hg.eval [Fp61.zero, Fp61.ofNat 99] == some [Fp61.ofNat 99]) &&
       (c.hg.eval [Fp61.one, Fp61.ofNat 1] == some [Fp61.ofNat 20])
     | .error _ => false) = true := by
  decide +kernel

end Dsig.Hypergraph.Weld
