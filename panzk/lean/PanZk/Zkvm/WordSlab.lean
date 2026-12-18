import PanZk.Zkvm.CycleSound
import Dsig.Compiler.SlabLinElim

/-!
# Word circuits in the slab form, and the elimination pass on a registered step

A `WordCircuit` (`PanZk.Zkvm.WordCompile`) and a `SlabCircuit` (`Dsig.Compiler.SlabCircuit`)
are the same rows over the same words with the same shift tags; the word form also has the
32-bit lane rotations (`ShiftOp.laneRot32`), which the slab form lacks. `toSlab? c
ports` is `c` in the slab form with `ports` as its public words, for every circuit without lane
rotations (`toSlab?_sat`: the slab circuit holds at `w` on public values `v` exactly when `c`
holds at `w` and `v` is the ports' values).

So the verified passes over slab circuits apply to the step circuits of the recursive cycle,
the Bushel classes and the lifted paths. `stepElim c p extra` runs linear witness elimination
(`Dsig.Compiler.SlabLinElim.elimCompact`) on the step `c` with its ports `p` (and `extra` words
a prover needs to see, such as a constant-one word) as public words, and `stepElim_relation`
states what a satisfying witness of the result is: exactly a step of `Relation c p`.
-/

namespace PanZk.Zkvm.WordSlab

open PanZk.Zkvm.WordCompile PanZk.Zkvm.CycleSound
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabCall Dsig.Compiler.SlabGadgets
open Dsig.Compiler.SlabLinElim

set_option autoImplicit false

/-! ## Rows -/

def shiftToSlab? : ShiftOp → Option SlabShiftOp
  | .id => some .id
  | .sll s => some (.sll s)
  | .srl s => some (.srl s)
  | .sar s => some (.sar s)
  | .rotr32 s => some (.rotr32 s)
  | .rotr64 s => some (.rotr64 s)
  | .sll32 s => some (.sll32 s)
  | .srl32 s => some (.srl32 s)
  | .laneRot32 .. => none
  | .rsm r a m => some (.rsm r a m)

theorem shiftToSlab?_inv {op : ShiftOp} {s : SlabShiftOp} (h : shiftToSlab? op = some s) :
    slabShiftToWord s = op := by
  cases op <;> simp [shiftToSlab?] at h <;> subst h <;> rfl

/-- `f` on every element, when it gives one for each. -/
def optMap {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | a :: as =>
    match f a, optMap f as with
    | some b, some bs => some (b :: bs)
    | _, _ => none

theorem optMap_inv {α β : Type} {f : α → Option β} {g : β → α} (hfg : ∀ a b, f a = some b → g b = a) :
    ∀ (l : List α) (l' : List β), optMap f l = some l' → l'.map g = l
  | [], l', h => by simp [optMap] at h; subst h; rfl
  | a :: as, l', h => by
    unfold optMap at h
    split at h
    · rename_i b bs hb hbs
      cases h
      rw [List.map_cons, hfg a b hb, optMap_inv hfg as bs hbs]
    · cases h

def termToSlab? (t : Nat × ShiftOp) : Option (Nat × SlabShiftOp) :=
  (shiftToSlab? t.2).map (t.1, ·)

def linToSlab? (l : WordLin) : Option SlabLin :=
  (optMap termToSlab? l.terms).map (⟨l.constWord, ·⟩)

theorem linToSlab?_inv {l : WordLin} {s : SlabLin} (h : linToSlab? l = some s) :
    slabLinToWord s = l := by
  unfold linToSlab? at h
  cases ho : optMap termToSlab? l.terms with
  | none => simp [ho] at h
  | some ts =>
    simp only [ho, Option.map_some, Option.some.injEq] at h
    subst h
    have := optMap_inv (g := fun t => (t.1, slabShiftToWord t.2)) (fun a b hab => by
      unfold termToSlab? at hab
      cases hs : shiftToSlab? a.2 with
      | none => simp [hs] at hab
      | some s =>
        simp only [hs, Option.map_some, Option.some.injEq] at hab
        subst hab
        rw [shiftToSlab?_inv hs]) l.terms ts ho
    obtain ⟨c, terms⟩ := l
    simp only [slabLinToWord]
    rw [this]

def rowToSlab? (r : WordAndRow) : Option SlabAndRow :=
  match linToSlab? r.a, linToSlab? r.b, linToSlab? r.c with
  | some a, some b, some c => some ⟨a, b, c⟩
  | _, _, _ => none

theorem rowToSlab?_inv {r : WordAndRow} {s : SlabAndRow} (h : rowToSlab? r = some s) :
    slabRowToWord s = r := by
  unfold rowToSlab? at h
  split at h
  · rename_i a b c ha hb hc
    cases h
    obtain ⟨ra, rb, rc⟩ := r
    simp only [slabRowToWord, linToSlab?_inv ha, linToSlab?_inv hb, linToSlab?_inv hc]
  · cases h

def slabMulToWord (r : SlabMul64Row) : IntMul64Row :=
  ⟨slabLinToWord r.lhs, slabLinToWord r.rhs, slabLinToWord r.lo, slabLinToWord r.hi⟩

theorem slabMulToWord_sat_iff (r : SlabMul64Row) (w : Nat → BitVec 64) :
    (slabMulToWord r).Sat w ↔ r.Sat w := by
  simp only [IntMul64Row.Sat, SlabMul64Row.Sat, slabMulToWord, slabLinToWord_eval]

def mulToSlab? (r : IntMul64Row) : Option SlabMul64Row :=
  match linToSlab? r.lhs, linToSlab? r.rhs, linToSlab? r.lo, linToSlab? r.hi with
  | some a, some b, some c, some d => some ⟨a, b, c, d⟩
  | _, _, _, _ => none

theorem mulToSlab?_inv {r : IntMul64Row} {s : SlabMul64Row} (h : mulToSlab? r = some s) :
    slabMulToWord s = r := by
  unfold mulToSlab? at h
  split at h
  · rename_i a b c d ha hb hc hd
    cases h
    obtain ⟨ra, rb, rc, rd⟩ := r
    simp only [slabMulToWord, linToSlab?_inv ha, linToSlab?_inv hb, linToSlab?_inv hc,
      linToSlab?_inv hd]
  · cases h

/-! ## Circuits -/

/-- `c` in the slab form, with `ports` as its public words and the rows `more` added. -/
def toSlab? (c : WordCircuit) (ports : List Nat) (more : List SlabAndRow := []) :
    Option SlabCircuit :=
  match optMap rowToSlab? c.andRows, optMap mulToSlab? c.mulRows with
  | some rows, some muls =>
    some ⟨c.numWords, ports, rows ++ more, muls, [], [], []⟩
  | _, _ => none

theorem toSlab?_sat {c : WordCircuit} {ports : List Nat} {more : List SlabAndRow}
    {s : SlabCircuit} (h : toSlab? c ports more = some s) (v : List (BitVec 64))
    (w : Nat → BitVec 64) :
    s.Sat v w ↔ c.Sat w ∧ (∀ r ∈ more, r.Sat w) ∧ v = ports.map w := by
  unfold toSlab? at h
  split at h
  · rename_i rows muls hr hm
    cases h
    have er := optMap_inv (g := slabRowToWord) (fun _ _ hab => rowToSlab?_inv hab) _ _ hr
    have em := optMap_inv (g := slabMulToWord) (fun _ _ hab => mulToSlab?_inv hab) _ _ hm
    rw [sat_iff_pubIo]
    simp only [SlabCircuit.allAndRows, SlabCircuit.allShoutReads, List.flatMap_nil,
      List.nil_append, List.not_mem_nil, false_imp_iff, implies_true, and_true,
      List.forall_mem_append]
    unfold WordCircuit.Sat
    rw [← er, ← em]
    simp only [List.forall_mem_map, slabRowToWord_sat_iff, slabMulToWord_sat_iff]
    constructor
    · rintro ⟨h1, ⟨h2, h4⟩, h3⟩
      exact ⟨⟨h2, h3⟩, h4, h1⟩
    · rintro ⟨⟨h2, h3⟩, h4, h1⟩
      exact ⟨h1, ⟨h2, h4⟩, h3⟩
  · cases h

/-! ## A registered step, eliminated -/

/-- The public words of a step in the slab form: its input state, its published words, its
output state, then `extra`. -/
def portWords (p : Ports) (extra : List Nat) : List Nat := p.stateIn ++ p.pub ++ p.stateOut ++ extra

/-- A fixed word as a row: the word equals its constant. -/
def fixedRow (q : Nat × BitVec 64) : SlabAndRow :=
  SlabAndRow.eqLin (SlabLin.word q.1) (SlabLin.const q.2)

theorem fixedRows_sat (fixed : List (Nat × BitVec 64)) (w : Nat → BitVec 64) :
    (∀ r ∈ fixed.map fixedRow, r.Sat w) ↔ ∀ q ∈ fixed, w q.1 = q.2 := by
  simp only [List.forall_mem_map, fixedRow, eqLin_sat_iff, eval_word, eval_const]

/-- The step `c` under ports `p` in the slab form (ports and `extra` public, fixed words as
rows), then linearly eliminated and compacted; the array maps each word of the result to the
word of `c` it is. -/
def stepElim (c : WordCircuit) (p : Ports) (extra : List Nat) : Option (Circuit × Array Nat) :=
  (toSlab? c (portWords p extra) (p.fixed.map fixedRow)).bind fun s => elimCompact [] ⟨s, []⟩

theorem map_ports_eq {p : Ports} {extra : List Nat} {w : Nat → BitVec 64}
    {s x t vals : List (BitVec 64)} (hs : s.length = p.stateIn.length)
    (hx : x.length = p.pub.length) (ht : t.length = p.stateOut.length) :
    s ++ x ++ t ++ vals = (portWords p extra).map w ↔
      p.stateIn.map w = s ∧ p.pub.map w = x ∧ p.stateOut.map w = t ∧ extra.map w = vals := by
  simp only [portWords, List.map_append]
  constructor
  · intro h
    obtain ⟨h1, h4⟩ := List.append_inj h (by simp [hs, hx, ht])
    obtain ⟨h2, h3⟩ := List.append_inj h1 (by simp [hs, hx])
    obtain ⟨h5, h6⟩ := List.append_inj h2 (by simp [hs])
    exact ⟨h5.symm, h6.symm, h3.symm, h4.symm⟩
  · rintro ⟨h1, h2, h3, h4⟩
    rw [h1, h2, h3, h4]

/-- **The eliminated step registers the same relation.** For `extra` words that hold `vals` on
every satisfying witness (`hextra`; for a constant-one word, its defining row), a state `s`,
published words `x` and state `t` are a step of `Relation c p` exactly when the eliminated
circuit has a satisfying witness on public words `s ++ x ++ t ++ vals`. So a cycle that
registers the eliminated circuit with these public words registers `Relation c p`, and what is
proved of `Relation c p` (`Kit.Class.relation_step`, `Kit.Join.relation_join`) applies to it.
Who discharges `h`: the emitter, which writes the circuit only when `stepElim` returns it. -/
theorem stepElim_relation {c : WordCircuit} {p : Ports} {extra : List Nat}
    {vals : List (BitVec 64)} (hextra : ∀ w, c.Sat w → extra.map w = vals)
    {c2 : Circuit} {kept : Array Nat} (h : stepElim c p extra = some (c2, kept))
    {s x t : List (BitVec 64)} (hs : s.length = p.stateIn.length)
    (hx : x.length = p.pub.length) (ht : t.length = p.stateOut.length) :
    Relation c p s x t ↔ ∃ w, c2.Sat (s ++ x ++ t ++ vals) w := by
  unfold stepElim at h
  cases h0 : toSlab? c (portWords p extra) (p.fixed.map fixedRow) with
  | none => simp [h0] at h
  | some sc =>
    simp only [h0, Option.bind_some] at h
    constructor
    · rintro ⟨w, hc, hf, h1, h2, h3⟩
      refine ⟨_, elimCompact_complete h _ w ?_⟩
      rw [Circuit.sat_base, toSlab?_sat h0, map_ports_eq hs hx ht, fixedRows_sat]
      exact ⟨hc, hf, h1, h2, h3, hextra w hc⟩
    · rintro ⟨w, hw⟩
      have := elimCompact_sound h _ w hw
      rw [Circuit.sat_base, toSlab?_sat h0, map_ports_eq hs hx ht, fixedRows_sat] at this
      obtain ⟨hc, hf, h1, h2, h3, -⟩ := this
      exact ⟨_, hc, hf, h1, h2, h3⟩

/-- The lane form of a step: `stepElim`, then `Dsig.Compiler.SlabLinElim.lanes` with the roles
`findRoles` proposes: ports pinned to a constant and ports no row reads are no longer words, and
every port position has a form. The array maps each lane word to the word of `c` it is. -/
def stepLanes (c : WordCircuit) (p : Ports) (extra : List Nat) :
    Option (Circuit × List PortForm × Array Nat) :=
  match stepElim c p extra with
  | some (c2, kept) =>
    (lanes (findRoles c2) c2).map fun (c3, forms, kept3) =>
      (c3, forms, kept3.map fun k => kept.getD k 0)
  | none => none

/-- **The lane form registers the same relation.** `s, x, t` is a step of `Relation c p` exactly
when some lane witness `w` satisfies the lane circuit and some free values `f` make every port
position's form hold its value. A lane chain therefore links the word forms, and a receiver
checks the constant forms against the state and that positions naming one free value agree (for
a state word the step neither reads nor writes: the start's word equals the end's). Who
discharges `h`: the emitter, which writes the lane circuit only when `stepLanes` returns it. -/
theorem stepLanes_relation {c : WordCircuit} {p : Ports} {extra : List Nat}
    {vals : List (BitVec 64)} (hextra : ∀ w, c.Sat w → extra.map w = vals)
    {c3 : Circuit} {forms : List PortForm} {kept : Array Nat}
    (h : stepLanes c p extra = some (c3, forms, kept))
    {s x t : List (BitVec 64)} (hs : s.length = p.stateIn.length)
    (hx : x.length = p.pub.length) (ht : t.length = p.stateOut.length) :
    Relation c p s x t ↔
      ∃ w f, c3.Sat [] w ∧ s ++ x ++ t ++ vals = forms.map (·.eval w f) := by
  unfold stepLanes at h
  cases h1 : stepElim c p extra with
  | none => simp [h1] at h
  | some q =>
    obtain ⟨c2, k2⟩ := q
    cases h2 : lanes (findRoles c2) c2 with
    | none => simp [h1, h2] at h
    | some q3 =>
      obtain ⟨c3', forms', k3⟩ := q3
      simp only [h1, h2, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, -⟩ := h
      rw [stepElim_relation hextra h1 hs hx ht]
      constructor
      · rintro ⟨w2, hw2⟩
        obtain ⟨h3, hp⟩ := lanes_complete h2 _ w2 hw2
        exact ⟨_, w2, h3, hp⟩
      · rintro ⟨w, f, h3, hp⟩
        exact ⟨_, lanes_sound h2 w f h3 _ hp⟩

/-- Every lane witness and every choice of free values is a satisfying witness of the step whose
ports are the forms' values: the step's extra words need no check of their own. -/
theorem stepLanes_sound {c : WordCircuit} {p : Ports} {extra : List Nat}
    {c3 : Circuit} {forms : List PortForm} {kept : Array Nat}
    (h : stepLanes c p extra = some (c3, forms, kept)) (w f : Nat → BitVec 64)
    (hw : c3.Sat [] w) :
    ∃ w', c.Sat w' ∧ (∀ q ∈ p.fixed, w' q.1 = q.2) ∧
      forms.map (·.eval w f) = (portWords p extra).map w' := by
  unfold stepLanes at h
  cases h1 : stepElim c p extra with
  | none => simp [h1] at h
  | some q =>
    obtain ⟨c2, k2⟩ := q
    cases h2 : lanes (findRoles c2) c2 with
    | none => simp [h1, h2] at h
    | some q3 =>
      obtain ⟨c3', forms', k3⟩ := q3
      simp only [h1, h2, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, -⟩ := h
      have hs := lanes_sound h2 w f hw _ rfl
      unfold stepElim at h1
      cases h0 : toSlab? c (portWords p extra) (p.fixed.map fixedRow) with
      | none => simp [h0] at h1
      | some sc =>
        simp only [h0, Option.bind_some] at h1
        have := elimCompact_sound h1 _ _ hs
        rw [Circuit.sat_base, toSlab?_sat h0, fixedRows_sat] at this
        obtain ⟨hc, hf, hv⟩ := this
        exact ⟨_, hc, hf, hv⟩

/-! ## A chain of lanes, and what its receiver checks

A proof of `n` lanes of the lane form shows each lane's rows (`c3.Sat [] (w u)`), links the state
positions that are lane words from each lane to the next, binds lane 0's input words to the start
state, the last lane's output words to the end state and every lane's published words to its row
of the published table. Constant and free positions are no lane word, so the receiver checks them
itself, on the emitted forms and the statement it is given:

* `chainOk`: each state position is a lane word on both sides, one constant on both sides, or one
  free value on both sides (a state word the step passes through);
* `receiverOk`: a constant state position holds its constant at the start and at the end; a free
  value a state position names holds the start's value (at the first position naming it) at every
  state position naming it, at the start and the end, and at every lane's published positions
  naming it; a free value only published positions name holds one value within each lane; a
  constant published position holds its constant in every lane.

`stepLanes_chain`: then lane `u` is a step of `Relation c p` from `boundary u` to `boundary (u + 1)`,
publishing its row of the table; `boundary 0` is the start and `boundary n` the end. -/

/-- Port position `k`'s form. -/
def formAt (forms : List PortForm) (k : Nat) : PortForm := forms.getD k (.const 0)

/-- Each state position `j < a` is a word on both sides, one constant on both sides, or one free
value on both sides (input at `j`, output at `a + b + j`). -/
def chainOk (forms : List PortForm) (a b : Nat) : Bool :=
  (List.range a).all fun j =>
    match formAt forms j, formAt forms (a + b + j) with
    | .word _, .word _ => true
    | .const c, .const d => c == d
    | .free v, .free v' => v == v'
    | _, _ => false

/-- The first input state position naming free value `v`. -/
def throughPos (forms : List PortForm) (a v : Nat) : Option Nat :=
  (List.range a).find? fun j => formAt forms j == .free v

/-- The first published position naming free value `v`. -/
def ownPos (forms : List PortForm) (a b v : Nat) : Option Nat :=
  (List.range b).find? fun k => formAt forms (a + k) == .free v

/-- The free values of a lane publishing `x`: a value a state position names is the start's at the
first such position; a value only published positions name is the lane's at the first. -/
def laneFree (forms : List PortForm) (a b : Nat) (start x : List (BitVec 64)) (v : Nat) :
    BitVec 64 :=
  match throughPos forms a v with
  | some j => start.getD j 0
  | none =>
    match ownPos forms a b v with
    | some k => x.getD k 0
    | none => 0

/-- What the receiver checks itself, given the start and end states and each lane's published
words: the positions that are no lane word. -/
def receiverOk (forms : List PortForm) (a b : Nat) (start stop : List (BitVec 64))
    (xs : List (List (BitVec 64))) : Bool :=
  (List.range a).all (fun j =>
    match formAt forms j with
    | .word _ => true
    | .const c => start.getD j 0 == c && stop.getD j 0 == c
    | .free v => start.getD j 0 == laneFree forms a b start [] v &&
        stop.getD j 0 == laneFree forms a b start [] v) &&
  xs.all fun x => (List.range b).all fun k =>
    match formAt forms (a + k) with
    | .word _ => true
    | .const c => x.getD k 0 == c
    | .free v => x.getD k 0 == laneFree forms a b start x v

/-- The state between lane `u - 1` and lane `u` of `n` lanes: the start, the end, or lane `u`'s
input positions. -/
def boundary (forms : List PortForm) (a b n : Nat) (start stop : List (BitVec 64))
    (w : Nat → Nat → BitVec 64) (u : Nat) : List (BitVec 64) :=
  if u = 0 then start
  else if u = n then stop
  else (List.range a).map fun j => (formAt forms j).eval (w u) (laneFree forms a b start [])

theorem chainOk_pair {forms : List PortForm} {a b : Nat} (h : chainOk forms a b = true) {j : Nat}
    (hj : j < a) :
    (∃ i o, formAt forms j = .word i ∧ formAt forms (a + b + j) = .word o) ∨
    (∃ c, formAt forms j = .const c ∧ formAt forms (a + b + j) = .const c) ∨
    (∃ v, formAt forms j = .free v ∧ formAt forms (a + b + j) = .free v) := by
  unfold chainOk at h
  rw [List.all_eq_true] at h
  have := h j (List.mem_range.2 hj)
  revert this
  generalize formAt forms j = x
  generalize formAt forms (a + b + j) = y
  cases x <;> cases y <;> simp <;> exact fun e => e.symm

theorem laneFree_through {forms : List PortForm} {a b j v : Nat} (hj : j < a)
    (hf : formAt forms j = .free v) (start x y : List (BitVec 64)) :
    laneFree forms a b start x v = laneFree forms a b start y v := by
  unfold laneFree
  cases ht : throughPos forms a v with
  | some _ => rfl
  | none =>
    exfalso
    unfold throughPos at ht
    rw [List.find?_eq_none] at ht
    exact ht j (List.mem_range.2 hj) (by simp [hf])

theorem receiverOk_state {forms : List PortForm} {a b : Nat} {start stop : List (BitVec 64)}
    {xs : List (List (BitVec 64))} (h : receiverOk forms a b start stop xs = true) {j : Nat}
    (hj : j < a) :
    (∀ c, formAt forms j = .const c → start.getD j 0 = c ∧ stop.getD j 0 = c) ∧
    (∀ v, formAt forms j = .free v →
      start.getD j 0 = laneFree forms a b start [] v ∧
        stop.getD j 0 = laneFree forms a b start [] v) := by
  unfold receiverOk at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have := h.1 j hj
  refine ⟨fun c hc => ?_, fun v hv => ?_⟩
  · rw [hc] at this; simpa using this
  · rw [hv] at this; simpa using this

theorem receiverOk_pub {forms : List PortForm} {a b : Nat} {start stop : List (BitVec 64)}
    {xs : List (List (BitVec 64))} (h : receiverOk forms a b start stop xs = true)
    {x : List (BitVec 64)} (hx : x ∈ xs) {k : Nat} (hk : k < b) :
    (∀ c, formAt forms (a + k) = .const c → x.getD k 0 = c) ∧
    (∀ v, formAt forms (a + k) = .free v → x.getD k 0 = laneFree forms a b start x v) := by
  unfold receiverOk at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have := h.2 x hx k hk
  refine ⟨fun c hc => ?_, fun v hv => ?_⟩
  · rw [hc] at this; simpa using this
  · rw [hv] at this; simpa using this

theorem getD_eq {l : List (BitVec 64)} {j : Nat} (h : j < l.length) : l.getD j 0 = l[j] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem boundary_length {forms : List PortForm} {a b n : Nat} {start stop : List (BitVec 64)}
    {w : Nat → Nat → BitVec 64} (hstart : start.length = a) (hstop : stop.length = a) (u : Nat) :
    (boundary forms a b n start stop w u).length = a := by
  unfold boundary
  split
  · exact hstart
  · split
    · exact hstop
    · simp

/-- **The ports of a lane in a chain.** With the receiver's checks and the proof's links and
bindings, lane `u`'s forms, its free values those of `laneFree` on its published words, give
`boundary u` at its input positions, its published words, and `boundary (u + 1)` at its output
positions. -/
theorem chain_ports {forms : List PortForm} {a b : Nat} {start stop : List (BitVec 64)}
    {xs : List (List (BitVec 64))} {w : Nat → Nat → BitVec 64}
    (shape : chainOk forms a b = true) (recv : receiverOk forms a b start stop xs = true)
    (hstart : start.length = a) (hstop : stop.length = a) (hxs : ∀ x ∈ xs, x.length = b)
    (link : ∀ u, u + 1 < xs.length → ∀ j, j < a → ∀ i o, formAt forms j = .word i →
      formAt forms (a + b + j) = .word o → w (u + 1) i = w u o)
    (pubs : ∀ u (hu : u < xs.length), ∀ k, k < b → ∀ i, formAt forms (a + k) = .word i →
      w u i = xs[u].getD k 0)
    (first : ∀ j, j < a → ∀ i, formAt forms j = .word i → w 0 i = start.getD j 0)
    (last : ∀ j, j < a → ∀ o, formAt forms (a + b + j) = .word o →
      w (xs.length - 1) o = stop.getD j 0)
    {u : Nat} (hu : u < xs.length) :
    (List.range a).map (fun j => (formAt forms j).eval (w u) (laneFree forms a b start xs[u])) =
        boundary forms a b xs.length start stop w u ∧
      (List.range b).map (fun k =>
        (formAt forms (a + k)).eval (w u) (laneFree forms a b start xs[u])) = xs[u] ∧
      (List.range a).map (fun j =>
        (formAt forms (a + b + j)).eval (w u) (laneFree forms a b start xs[u])) =
        boundary forms a b xs.length start stop w (u + 1) := by
  have hxu : xs[u].length = b := hxs _ (List.getElem_mem _)
  refine ⟨?_, ?_, ?_⟩
  · apply List.ext_getElem
    · simp [boundary_length hstart hstop]
    · intro j h1 _
      have hj : j < a := by simpa using h1
      simp only [List.getElem_map, List.getElem_range]
      by_cases hu0 : u = 0
      · subst hu0
        simp only [boundary, ↓reduceIte]
        rw [← getD_eq (by omega)]
        have R := receiverOk_state recv hj
        cases hf : formAt forms j with
        | word i => exact first j hj i hf
        | const c => exact (R.1 c hf).1.symm
        | free v =>
          simp only [PortForm.eval]
          rw [laneFree_through hj hf start _ [], (R.2 v hf).1]
      · have hun : u ≠ xs.length := by omega
        simp only [boundary, hu0, hun, ↓reduceIte, List.getElem_map, List.getElem_range]
        cases hf : formAt forms j with
        | word i => rfl
        | const c => rfl
        | free v => exact laneFree_through hj hf start _ []
  · apply List.ext_getElem
    · simp [hxu]
    · intro k h1 _
      have hk : k < b := by simpa using h1
      simp only [List.getElem_map, List.getElem_range]
      rw [← getD_eq (by omega)]
      have R := receiverOk_pub recv (List.getElem_mem hu) hk
      cases hf : formAt forms (a + k) with
      | word i => exact pubs u hu k hk i hf
      | const c => exact (R.1 c hf).symm
      | free v => exact (R.2 v hf).symm
  · have R := fun {j} (hj : j < a) => receiverOk_state recv hj
    by_cases hn : u + 1 = xs.length
    · have hB : boundary forms a b xs.length start stop w (u + 1) = stop := by
        simp only [boundary, Nat.add_one_ne_zero, ↓reduceIte]; simp only [hn, ↓reduceIte]
      rw [hB]
      apply List.ext_getElem
      · simp [hstop]
      · intro j h1 _
        have hj : j < a := by simpa using h1
        simp only [List.getElem_map, List.getElem_range]
        rw [← getD_eq (by omega)]
        rcases chainOk_pair shape hj with ⟨i, o, hi, ho⟩ | ⟨c, hi, ho⟩ | ⟨v, hi, ho⟩
        · rw [ho]
          have := last j hj o ho
          rwa [show xs.length - 1 = u by omega] at this
        · rw [ho]; exact ((R hj).1 c hi).2.symm
        · rw [ho]
          simp only [PortForm.eval]
          rw [laneFree_through hj hi start _ [], ((R hj).2 v hi).2]
    · have hB : boundary forms a b xs.length start stop w (u + 1) =
          (List.range a).map fun j =>
            (formAt forms j).eval (w (u + 1)) (laneFree forms a b start []) := by
        simp only [boundary, Nat.add_one_ne_zero, ↓reduceIte]; simp only [hn, ↓reduceIte]
      rw [hB]
      apply List.ext_getElem
      · simp
      · intro j h1 _
        have hj : j < a := by simpa using h1
        simp only [List.getElem_map, List.getElem_range]
        rcases chainOk_pair shape hj with ⟨i, o, hi, ho⟩ | ⟨c, hi, ho⟩ | ⟨v, hi, ho⟩
        · rw [hi, ho]
          exact (link u (by omega) j hj i o hi ho).symm
        · rw [hi, ho]; rfl
        · rw [hi, ho]
          exact laneFree_through hj hi start _ []

theorem portWords_get {p : Ports} {extra : List Nat} {g : PortForm → BitVec 64}
    {w' : Nat → BitVec 64} {forms : List PortForm}
    (H : forms.map g = (portWords p extra).map w') {k : Nat}
    (hk : k < (portWords p extra).length) :
    g (formAt forms k) = w' (portWords p extra)[k] := by
  have hl : forms.length = (portWords p extra).length := by
    simpa using congrArg List.length H
  have e := congrArg (fun l => l[k]?) H
  simp only [List.getElem?_map, List.getElem?_eq_getElem hk,
    List.getElem?_eq_getElem (hl ▸ hk), Option.map_some, Option.some.injEq] at e
  rw [← e, formAt, getD_eq_forms (hl ▸ hk)]
where
  getD_eq_forms {k : Nat} (h : k < forms.length) : forms.getD k (.const 0) = forms[k] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- **A chain of lanes of the lane form is a chain of steps.** `n = xs.length` lanes, lane `u`
publishing `xs[u]`: lane `u` is a step of `Relation c p` from `boundary u` to `boundary (u + 1)`
publishing `xs[u]`, where `boundary 0` is the start and `boundary n` the end.

Who discharges each hypothesis: `h`, the emitter, which writes the lane circuit and its forms only
when `stepLanes` returns them; `shape` and `recv`, the receiver, which evaluates `chainOk` on the
emitted forms and `receiverOk` on them and the statement it is given (start, end, the published
words of every lane); `hstart`, `hstop`, `hxs`, the receiver's statement's shape; `sat`, the lane
proof of the rows (one SIMD word-AND proof of all lanes); `link`, the adjacent link from each lane's
output words to the next lane's input words, at the state positions that are words on both sides;
`pubs`, the link of each lane's published words to its row of the published table; `first` and
`last`, the links of lane 0's input words to the start and of the last lane's output words to the
end. -/
theorem stepLanes_chain {c : WordCircuit} {p : Ports} {extra : List Nat}
    {c3 : Circuit} {forms : List PortForm} {kept : Array Nat}
    (h : stepLanes c p extra = some (c3, forms, kept)) {a b : Nat}
    (ha : p.stateIn.length = a) (hb : p.pub.length = b) (hio : p.stateOut.length = a)
    {start stop : List (BitVec 64)} {xs : List (List (BitVec 64))} {w : Nat → Nat → BitVec 64}
    (shape : chainOk forms a b = true) (recv : receiverOk forms a b start stop xs = true)
    (hstart : start.length = a) (hstop : stop.length = a) (hxs : ∀ x ∈ xs, x.length = b)
    (sat : ∀ u, u < xs.length → c3.Sat [] (w u))
    (link : ∀ u, u + 1 < xs.length → ∀ j, j < a → ∀ i o, formAt forms j = .word i →
      formAt forms (a + b + j) = .word o → w (u + 1) i = w u o)
    (pubs : ∀ u (hu : u < xs.length), ∀ k, k < b → ∀ i, formAt forms (a + k) = .word i →
      w u i = xs[u].getD k 0)
    (first : ∀ j, j < a → ∀ i, formAt forms j = .word i → w 0 i = start.getD j 0)
    (last : ∀ j, j < a → ∀ o, formAt forms (a + b + j) = .word o →
      w (xs.length - 1) o = stop.getD j 0)
    (u : Nat) (hu : u < xs.length) :
    Relation c p (boundary forms a b xs.length start stop w u) xs[u]
      (boundary forms a b xs.length start stop w (u + 1)) := by
  obtain ⟨P1, P2, P3⟩ :=
    chain_ports shape recv hstart hstop hxs link pubs first last hu
  obtain ⟨w', hc, hf, H⟩ :=
    stepLanes_sound h (w u) (laneFree forms a b start xs[u]) (sat u hu)
  have hlen : (portWords p extra).length = a + b + a + extra.length := by
    simp [portWords, ha, hb, hio]; omega
  refine ⟨w', hc, hf, ?_, ?_, ?_⟩
  · rw [← P1]
    apply List.ext_getElem
    · simp [ha]
    · intro j h1 h2
      have hj : j < a := by simpa [ha] using h1
      simp only [List.getElem_map, List.getElem_range]
      rw [portWords_get H (by omega)]
      congr 1
      simp only [portWords]
      rw [List.getElem_append_left (by first | omega | (simp; omega)), List.getElem_append_left (by first | omega | (simp; omega)),
        List.getElem_append_left (by first | omega | (simp; omega))]
  · rw [← P2]
    apply List.ext_getElem
    · simp [hb]
    · intro k h1 h2
      have hk : k < b := by simpa [hb] using h1
      simp only [List.getElem_map, List.getElem_range]
      rw [portWords_get H (by omega)]
      congr 1
      simp only [portWords]
      rw [List.getElem_append_left (by first | omega | (simp; omega)), List.getElem_append_left (by first | omega | (simp; omega)),
        List.getElem_append_right (by first | omega | (simp; omega))]
      simp [ha]
  · rw [← P3]
    apply List.ext_getElem
    · simp [hio]
    · intro j h1 h2
      have hj : j < a := by simpa [hio] using h1
      simp only [List.getElem_map, List.getElem_range]
      rw [portWords_get H (by omega)]
      congr 1
      simp only [portWords]
      rw [List.getElem_append_left (by first | omega | (simp; omega)), List.getElem_append_right (by first | omega | (simp; omega))]
      simp [ha, hb]

end PanZk.Zkvm.WordSlab
