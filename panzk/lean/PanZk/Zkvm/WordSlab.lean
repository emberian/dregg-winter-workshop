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

end PanZk.Zkvm.WordSlab
