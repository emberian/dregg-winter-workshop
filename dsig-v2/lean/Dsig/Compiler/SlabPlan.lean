import Dsig.Compiler.SlabKey
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Compiler.SlabPlan` — the whole proof's key as a function of code and plan

`SlabKey.Canon` lets the key a proof is checked under be a total function of public code, with
one soundness theorem for every code. This module makes that code a *plan*: the prover cuts a
run into regions and chooses, region by region, which templates prove it. The key of the whole
proof is a function of (initial abstract state, plan), and soundness holds for every plan.

## The protocol

* **Instances.** A template (`Tmpl`) is a flat key whose public words are its ports, the first
  `nin` its inputs and the rest its outputs. An instance (`Inst`) names a template, says where
  each input word comes from (`AVal`: a constant, or output `q` of instance `k`) and may pin
  output words to constants. `Inst.Ok rel W k` is what instance `k` is worth when the instances'
  outputs are `W`: its template's relation of its linked inputs and its outputs, and its pins.
* **One interface, several tiers.** A machine names its states between instances through an
  `Iface`: abstract states the receiver computes, and `Desc a W s`, that `s` is the state `a`
  names under the outputs `W`. A `Tier` is one family of templates over that interface: a region
  expands to the next abstract state and its instances, and the tier's `sound` is the machine
  lane's local theorem for one region. `Tier.plan_run`: if every instance of a plan holds, the
  run from the initial state passes through a state the final abstract state describes.
  `Tier.sum` puts two tiers over one interface into one plan, so a region one tier cannot
  produce (a lifter that refuses a stretch) is produced by the other (one-instruction templates
  that never refuse), at the cost of that stretch's instances and never of the run.
* **The plan's key.** `planKey lib insts` is the plan's one key, with no public words. Its first
  words are a pool of the plan's distinct input constants (`constPool`), one row per pool word
  fixing its constant. Each instance's template then sits in its own slot of words, except that
  every input port is renamed onto the word its link names: an earlier instance's output word,
  or the pool word of its constant. A link is the renaming, not a row. A slot holds only the
  template's words that are not renamed, in order, and the next slot starts after them, so a
  linked word and a constant are each committed once and the key's words have no holes. Each pin
  is one row on an output word. The key is `none` when a template is missing or not flat, a link
  count is not the template's input count, a link names an instance that is not earlier or an
  output it does not have, two input ports on one word are linked to different words, or a pin
  names an output the template does not have. `planKey` is total and canonical: its arguments
  are the library and the instances, it takes no advice, and two receivers compute the same
  key. `planKey_sat`: any witness of the key makes every instance hold of the outputs it reads
  in that witness, because renaming by any map is a backward simulation (`renRow_sat`,
  `renMul_sat`, `renForm_sat`).
* **One rewriting.** `planCanon` is the `Canon` whose code is (initial abstract state, plan)
  and whose key is `planKey` of the expanded plan; its specification is that every state the
  initial abstract state describes runs to one the final abstract state describes, with every
  instance holding of the same outputs. `plan_received` is `planned_child` at it: a receiver that
  computes the key's wiring value from the code and checks the rest of the proof establishes the
  specification, or the proof system's failure event.

`Small` discharges every hypothesis for a machine whose step XORs one of two constants: two
tiers, their sum, the rewriting, and a three-region plan mixing both tiers whose key exists and
has a witness.

## What stays outside

* The layout that makes repeated templates uniform blocks: `planKey` writes each instance's
  rows out; a key with the repeated rows folded into a block is an equivalent key
  (`Dsig.Compiler.SlabCall.formBlock_sat`, in `SlabBlock`).
* The receiver's fast evaluator of the wiring value: it is `hw` of `plan_received`.
* Memory between instances: a hand-off through memory goes through a read/write table whose
  records are ordinary ports of the instances, linked like any other word.
* Completeness (template witnesses agreeing on linked words give a witness of `planKey`) is not
  proved here; `Small` exhibits a witness for its plan.
-/

namespace Dsig.Compiler.SlabPlan

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabCall
open Dsig.Compiler.SlabKey (Word Rels Key Canon CallForm Statement Refines planned_child)

set_option autoImplicit false

/-! ## Instances, links, pins -/

/-- What the receiver knows of a word between instances: a constant, or output word `q` of
instance `k`. -/
inductive AVal where
  | const (c : Word)
  | out (k q : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Every instance's output words: `W k q` is output word `q` of instance `k`. -/
abbrev Outs := Nat → Nat → Word

def AVal.eval (W : Outs) : AVal → Word
  | .const c => c
  | .out k q => W k q

/-- One instance as the receiver computes it: its template, where each input word comes from,
and the output words the receiver fixes. -/
structure Inst (T : Type) where
  tmpl : T
  links : List AVal
  pins : List (Nat × Word)
  deriving Repr

/-- What a template's proof establishes of its input words and its output words. -/
abbrev Rel (T : Type) := T → List Word → (Nat → Word) → Prop

/-- Instance `k` holds of the outputs `W`: its template's relation of its linked inputs and its
outputs, and its pins. -/
def Inst.Ok {T : Type} (rel : Rel T) (W : Outs) (k : Nat) (i : Inst T) : Prop :=
  rel i.tmpl (i.links.map (AVal.eval W)) (W k) ∧ ∀ p ∈ i.pins, W k p.1 = p.2

/-- The same instance with its template renamed. -/
def Inst.map {T T' : Type} (f : T → T') (i : Inst T) : Inst T' := ⟨f i.tmpl, i.links, i.pins⟩

/-! ## A machine's interface, tiers, plans -/

/-- How the receiver describes a machine state between instances: an abstract state `A`, and
`Desc a W s` that the concrete state `s` is what `a` names when the instances' outputs are `W`. -/
structure Iface (State : Type) where
  A : Type
  Desc : A → Outs → State → Prop

/-- A family of templates over one interface. A region of a plan expands, from the abstract state
and the number of instances so far, to the next abstract state and the region's instances (none,
one, or a loop body repeated). `sound` is the machine lane's local theorem: if the region's
instances hold, the run from a state the old abstract state describes passes through one the new
abstract state describes. -/
structure Tier {State : Type} (Leads : State → State → Prop) (I : Iface State) (T : Type)
    (rel : Rel T) where
  Region : Type
  next : I.A → Nat → Region → Option (I.A × List (Inst T))
  sound : ∀ a k g a' xs, next a k g = some (a', xs) → ∀ (W : Outs) (s : State),
    (∀ j (h : j < xs.length), (xs[j]).Ok rel W (k + j)) → I.Desc a W s →
      ∃ s', Leads s s' ∧ I.Desc a' W s'

namespace Tier

variable {State : Type} {Leads : State → State → Prop} {I : Iface State} {T : Type} {rel : Rel T}

/-- A plan: the regions in order, instances numbered consecutively from `k`. -/
def expand (t : Tier Leads I T rel) : I.A → Nat → List t.Region → Option (I.A × List (Inst T))
  | a, _, [] => some (a, [])
  | a, k, g :: gs =>
    match t.next a k g with
    | none => none
    | some (a₁, xs) =>
      match t.expand a₁ (k + xs.length) gs with
      | none => none
      | some (a₂, ys) => some (a₂, xs ++ ys)

/-- **A plan whose instances hold is a run.** For every plan the tier expands: if every instance
holds of `W`, the run from a state the initial abstract state describes passes through one the
final abstract state describes. Who discharges the hypotheses: `refl` and `trans` are the
machine's (`Leads` is a reflexive-transitive closure of its step, or equality of results);
`hok` is `planKey_sat`; `hd` is the receiver's description of the initial state. -/
theorem plan_run (t : Tier Leads I T rel) (refl : ∀ s, Leads s s)
    (trans : ∀ s₁ s₂ s₃, Leads s₁ s₂ → Leads s₂ s₃ → Leads s₁ s₃) :
    ∀ (plan : List t.Region) (a : I.A) (k : Nat) (a' : I.A) (insts : List (Inst T)),
      t.expand a k plan = some (a', insts) → ∀ (W : Outs) (s : State),
      (∀ j (h : j < insts.length), (insts[j]).Ok rel W (k + j)) → I.Desc a W s →
        ∃ s', Leads s s' ∧ I.Desc a' W s'
  | [], a, k, a', insts, h, W, s, _, hd => by
    simp only [expand, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨s, refl s, hd⟩
  | g :: gs, a, k, a', insts, h, W, s, hok, hd => by
    simp only [expand] at h
    split at h
    · cases h
    · next a₁ xs hn =>
      split at h
      · cases h
      · next a₂ ys he =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨s₁, h₁, hd₁⟩ := t.sound a k g a₁ xs hn W s (fun j hj => by
          have := hok j (by simp; omega)
          rwa [List.getElem_append_left hj] at this) hd
        obtain ⟨s₂, h₂, hd₂⟩ := plan_run t refl trans gs a₁ (k + xs.length) a₂ ys he W s₁
          (fun j hj => by
            have := hok (xs.length + j) (by simp; omega)
            rw [List.getElem_append_right (by omega)] at this
            simpa [Nat.add_assoc] using this) hd₁
        exact ⟨s₂, trans _ _ _ h₁ h₂, hd₂⟩

/-- A tier sound for a relation is sound for any relation that implies it. -/
def mono {rel' : Rel T} (t : Tier Leads I T rel) (h : ∀ x ins outs, rel' x ins outs → rel x ins outs) :
    Tier Leads I T rel' where
  Region := t.Region
  next := t.next
  sound := fun a k g a' xs hn W s hok hd =>
    t.sound a k g a' xs hn W s (fun j hj => ⟨h _ _ _ (hok j hj).1, (hok j hj).2⟩) hd

/-- The instances of a tier's region with their templates renamed. -/
def mapNext {T' : Type} (f : T → T') (r : Option (I.A × List (Inst T))) :
    Option (I.A × List (Inst T')) :=
  r.map fun r => (r.1, r.2.map (Inst.map f))

theorem mapNext_sound {T' : Type} {rel' : Rel T'} (f : T → T')
    (hf : ∀ x ins outs, rel' (f x) ins outs → rel x ins outs) (t : Tier Leads I T rel)
    {a : I.A} {k : Nat} {g : t.Region} {a' : I.A} {xs : List (Inst T')}
    (hn : mapNext f (t.next a k g) = some (a', xs)) (W : Outs) (s : State)
    (hok : ∀ j (h : j < xs.length), (xs[j]).Ok rel' W (k + j)) (hd : I.Desc a W s) :
    ∃ s', Leads s s' ∧ I.Desc a' W s' := by
  unfold mapNext at hn
  obtain ⟨⟨a₀, ys⟩, hy, he⟩ := Option.map_eq_some_iff.1 hn
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact t.sound a k g a₀ ys hy W s (fun j hj => by
    have := hok j (by simpa using hj)
    simp only [List.getElem_map, Inst.Ok, Inst.map] at this
    exact ⟨hf _ _ _ this.1, this.2⟩) hd

/-- **Two template families over one interface, in one plan.** A region is a region of either
tier; each keeps its own templates. A plan may then use the second tier wherever the first has
no region (a lifter that refuses a stretch), at the cost of that stretch's instances only. -/
def sum {T₁ T₂ : Type} {rel₁ : Rel T₁} {rel₂ : Rel T₂} (t₁ : Tier Leads I T₁ rel₁)
    (t₂ : Tier Leads I T₂ rel₂) : Tier Leads I (T₁ ⊕ T₂) (Sum.elim rel₁ rel₂) where
  Region := t₁.Region ⊕ t₂.Region
  next := fun a k g => match g with
    | .inl g => mapNext Sum.inl (t₁.next a k g)
    | .inr g => mapNext Sum.inr (t₂.next a k g)
  sound := by
    intro a k g a' xs hn W s hok hd
    cases g with
    | inl g => exact mapNext_sound Sum.inl (fun _ _ _ h => h) t₁ hn W s hok hd
    | inr g => exact mapNext_sound Sum.inr (fun _ _ _ h => h) t₂ hn W s hok hd

end Tier

/-! ## The plan's key -/

/-- A template: a key whose public words are its ports, the first `nin` its inputs and the rest
its outputs. -/
structure Tmpl where
  key : Key
  nin : Nat
  deriving DecidableEq, Repr, Inhabited

/-- What a proof under the template establishes of its input words and output words. -/
def Tmpl.rel (R : Rels) (t : Tmpl) : List Word → (Nat → Word) → Prop :=
  fun ins outs => t.key.proves R (ins ++ (List.range (t.key.base.pubIoWords.length - t.nin)).map outs)

/-- The relation of a library of templates: the template exists and its relation holds. -/
def libRel (R : Rels) {T : Type} (lib : T → Option Tmpl) : Rel T :=
  fun t ins outs => ∃ tm, lib t = some tm ∧ tm.rel R ins outs

/-- No uniform blocks, lookup tables or lookup reads: the key is rows and calls only, so renaming
its words is a backward simulation. -/
def flatKey (k : Key) : Bool :=
  k.base.blocks.isEmpty && k.base.shoutTables.isEmpty && k.base.shoutReads.isEmpty

/-- A call block on renamed words, one instance at a time. -/
def renForm (ρ : Nat → Nat) (b : CallForm) : CallForm :=
  { b with families := b.families.flatMap (renFamily ρ) }

theorem renForm_sat (R : Rels) (ρ : Nat → Nat) (b : CallForm) (w : Nat → Word) :
    (renForm ρ b).Sat R w ↔ b.Sat R fun i => w (ρ i) := by
  unfold SlabKey.CallForm.Sat renForm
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

/-- The row `word x = c`. -/
def eqConst (x : Nat) (c : Word) : SlabAndRow := SlabAndRow.eqLin (SlabLin.word x) (SlabLin.const c)

theorem eqConst_sat (x : Nat) (c : Word) (w : Nat → Word) : (eqConst x c).Sat w ↔ w x = c := by
  simp only [eqConst, SlabAndRow.eqLin, SlabAndRow.Sat, SlabLin.eval, SlabLin.zero, SlabLin.xor,
    SlabLin.word, SlabLin.const, List.foldl_nil, SlabShiftOp.eval]
  constructor
  · intro h
    have h' : w x ^^^ c = 0#64 := by simpa [BitVec.xor_comm] using h
    have := congrArg (· ^^^ c) h'
    simpa [BitVec.xor_assoc] using this
  · intro h
    subst h
    simp

/-- The first position of `x` in a list. -/
def posOf {α : Type} [DecidableEq α] (x : α) : List α → Option Nat
  | [] => none
  | y :: ys => if y = x then some 0 else (posOf x ys).map (· + 1)

theorem posOf_spec {α : Type} [DecidableEq α] (x : α) :
    ∀ (l : List α) (p : Nat), posOf x l = some p → ∃ h : p < l.length, l[p] = x
  | [], _, h => by cases h
  | y :: ys, p, h => by
    simp only [posOf] at h
    split at h
    · next hy =>
      cases h
      exact ⟨by simp, hy⟩
    · obtain ⟨p', hp', rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨hl, he⟩ := posOf_spec x ys p' hp'
      exact ⟨by simpa using hl, by simpa using he⟩

/-- The constants the plan's inputs are linked to, each once, in order of first use. -/
def constPool {T : Type} (insts : List (Inst T)) : List Word :=
  insts.foldl (fun acc i => i.links.foldl (fun acc l =>
    match l with
    | .const c => if c ∈ acc then acc else acc ++ [c]
    | .out _ _ => acc) acc) []

/-- One row per pool word: word `p` holds the pool's constant `p`. -/
def poolRows (pool : List Word) : List SlabAndRow :=
  (List.range pool.length).map fun p => eqConst p (pool.getD p 0)

/-- One instance placed in the plan: its template, where its slot starts, the template's words
the slot holds (slot word `base + r` holds word `free[r]`), the map from the template's words to
the plan's, the plan words of its outputs, and the rows of its pins. -/
structure Slot where
  tm : Tmpl
  base : Nat
  free : List Nat
  ρ : Nat → Nat
  outs : List Nat
  rows : List SlabAndRow

/-- The plan word a link names: the pool word of a constant, or output word `q` of an earlier
instance `j` (`none` for an output no earlier instance has). -/
def linkTarget (pool : List Word) (prev : List (List Nat)) : AVal → Option Nat
  | .const c => posOf c pool
  | .out j q => (prev[j]?).bind (·[q]?)

/-- The plan word an input port's word is renamed onto. -/
def aliasOf (ins : List Nat) (al : List (Option Nat)) (i : Nat) : Option Nat :=
  match (ins.zip al).find? (fun pa => pa.1 == i && pa.2.isSome) with
  | some (_, some x) => some x
  | _ => none

/-- The words of a template of `n` words that its slot holds: those not renamed, in order. -/
def slotFree (n : Nat) (ins : List Nat) (al : List (Option Nat)) : List Nat :=
  (List.range n).filter fun x => (aliasOf ins al x).isNone

/-- The word map of an instance whose slot starts at `base`: an input port is the word its link
names; every other word is `base` plus its rank among the slot's words, so the slots have no
holes. -/
def slotMap (base : Nat) (ins : List Nat) (al : List (Option Nat)) (free : List Nat) (i : Nat) :
    Nat :=
  match aliasOf ins al i with
  | some x => x
  | none => base + (posOf i free).getD free.length

/-- The template's input ports. -/
def Tmpl.ins (t : Tmpl) : List Nat := t.key.base.pubIoWords.take t.nin

/-- The template's output ports. -/
def Tmpl.outPorts (t : Tmpl) : List Nat := t.key.base.pubIoWords.drop t.nin

/-- The slot of template `tm` at `base` with links `links`, before its checks. -/
def mkSlot (pool : List Word) (base : Nat) (prev : List (List Nat)) (tm : Tmpl) (links : List AVal)
    (pins : List (Nat × Word)) : Slot :=
  let al := links.map (linkTarget pool prev)
  let free := slotFree tm.key.base.numWords tm.ins al
  let ρ := slotMap base tm.ins al free
  let outs := tm.outPorts.map ρ
  ⟨tm, base, free, ρ, outs, pins.map fun pn => eqConst (outs.getD pn.1 0) pn.2⟩

/-- Place one instance at `base`, after instances whose outputs are `prev`. `none` when its
template is missing or not flat, its link count is not the template's input count, a link names
a constant not in the pool, an instance that is not earlier or an output it does not have, two
input ports on one word are linked to different words, or a pin names an output the template
does not have. -/
def placeOne {T : Type} (lib : T → Option Tmpl) (pool : List Word) (base : Nat)
    (prev : List (List Nat)) (i : Inst T) : Option Slot :=
  match lib i.tmpl with
  | none => none
  | some tm =>
    if flatKey tm.key && i.links.length == tm.nin && decide (tm.nin ≤ tm.key.base.pubIoWords.length) &&
        (tm.ins.zip i.links).all (fun pl =>
          linkTarget pool prev pl.2 == some ((mkSlot pool base prev tm i.links i.pins).ρ pl.1)) &&
        i.pins.all (fun pn => decide (pn.1 < tm.key.base.pubIoWords.length - tm.nin))
    then some (mkSlot pool base prev tm i.links i.pins) else none

/-- Place every instance, each slot right after the previous one's. -/
def place {T : Type} (lib : T → Option Tmpl) (pool : List Word) :
    Nat → List (List Nat) → List (Inst T) → Option (List Slot)
  | _, _, [] => some []
  | base, prev, i :: rest =>
    match placeOne lib pool base prev i with
    | none => none
    | some s =>
      match place lib pool (base + s.free.length) (prev ++ [s.outs]) rest with
      | none => none
      | some ss => some (s :: ss)

/-- The key of placed instances: the pool's rows, then every template's rows, multiplication rows
and calls through its word map, and the rows of its pins. No public words. -/
def slotsKey (pool : List Word) (ss : List Slot) : Key :=
  ⟨{ numWords := pool.length + (ss.map fun s => s.free.length).sum
     pubIoWords := []
     andRows := poolRows pool ++ ss.flatMap fun s => s.tm.key.base.andRows.map (renRow s.ρ) ++ s.rows
     mulRows := ss.flatMap fun s => s.tm.key.base.mulRows.map (renMul s.ρ) },
   ss.flatMap fun s => s.tm.key.calls.map (renForm s.ρ)⟩

/-- The slots of a plan: the constant pool's words first, then the instances' slots. -/
def planSlots {T : Type} (lib : T → Option Tmpl) (insts : List (Inst T)) : Option (List Slot) :=
  place lib (constPool insts) (constPool insts).length [] insts

/-- **The plan's one key.** A function of the template library and the instances alone. -/
def planKey {T : Type} (lib : T → Option Tmpl) (insts : List (Inst T)) : Option Key :=
  (planSlots lib insts).map (slotsKey (constPool insts))

/-- The plan word of output `q` of instance `k`. -/
def outWord (ss : List Slot) (k q : Nat) : Nat :=
  match ss[k]? with
  | some s => s.outs.getD q 0
  | none => 0

/-- Every instance's output words, read in a witness of the plan's key. -/
def planOuts {T : Type} (lib : T → Option Tmpl) (insts : List (Inst T)) (w : Nat → Word) : Outs :=
  fun k q =>
    match planSlots lib insts with
    | some ss => w (outWord ss k q)
    | none => 0

theorem placeOne_spec {T : Type} {lib : T → Option Tmpl} {pool : List Word} {base : Nat}
    {prev : List (List Nat)} {i : Inst T} {s : Slot} (h : placeOne lib pool base prev i = some s) :
    lib i.tmpl = some s.tm ∧ s = mkSlot pool base prev s.tm i.links i.pins ∧
      flatKey s.tm.key = true ∧ i.links.length = s.tm.nin ∧
      s.tm.nin ≤ s.tm.key.base.pubIoWords.length ∧
      (∀ pl ∈ s.tm.ins.zip i.links, linkTarget pool prev pl.2 = some (s.ρ pl.1)) ∧
      (∀ pn ∈ i.pins, pn.1 < s.tm.key.base.pubIoWords.length - s.tm.nin) := by
  unfold placeOne at h
  split at h
  · cases h
  · next tm htm =>
    split at h
    · next hc =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hc
      obtain ⟨⟨⟨⟨hf, hl⟩, hn⟩, hp⟩, hpin⟩ := hc
      cases h
      exact ⟨htm, rfl, hf, hl, hn, hp, hpin⟩
    · cases h

@[simp] theorem mkSlot_tm (pool : List Word) (base : Nat) (prev : List (List Nat)) (tm : Tmpl)
    (links : List AVal) (pins : List (Nat × Word)) : (mkSlot pool base prev tm links pins).tm = tm :=
  rfl

theorem place_spec {T : Type} (lib : T → Option Tmpl) (pool : List Word) :
    ∀ (insts : List (Inst T)) (base : Nat) (prev : List (List Nat)) (ss : List Slot),
      place lib pool base prev insts = some ss → ss.length = insts.length ∧
        ∀ k (h₁ : k < insts.length) (h₂ : k < ss.length),
          ∃ b, placeOne lib pool b (prev ++ (ss.take k).map Slot.outs) insts[k] = some ss[k]
  | [], _, _, ss, h => by
    simp only [place, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun k h₁ => absurd h₁ (by simp)⟩
  | i :: rest, base, prev, ss, h => by
    simp only [place] at h
    split at h
    · cases h
    · next s hs =>
      split at h
      · cases h
      · next ss' hss =>
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨hlen, hall⟩ := place_spec lib pool rest _ _ ss' hss
        refine ⟨by simp [hlen], fun k h₁ h₂ => ?_⟩
        cases k with
        | zero => exact ⟨base, by simpa using hs⟩
        | succ k =>
          obtain ⟨b, hb⟩ := hall k (by simpa using h₁) (by simpa using h₂)
          exact ⟨b, by simpa using hb⟩

/-- Instance `k`'s statement holds of the plan's witness, given the plan's key holds of it. -/
theorem slot_ok {T : Type} (R : Rels) (lib : T → Option Tmpl) (pool : List Word) (ss : List Slot)
    (w : Nat → Word) (hK : (slotsKey pool ss).Sat R [] w) (k : Nat) (hk : k < ss.length)
    (i : Inst T) (b : Nat) (hp : placeOne lib pool b ((ss.take k).map Slot.outs) i = some ss[k]) :
    i.Ok (libRel R lib) (fun j q => w (outWord ss j q)) k := by
  generalize hsdef : ss[k] = s at hp
  obtain ⟨htm, hs, hflat, hl, hn, hport, _⟩ := placeOne_spec hp
  obtain ⟨⟨_, _, hand, hmul, _⟩, hcalls⟩ := hK
  have hsmem : s ∈ ss := hsdef ▸ List.getElem_mem hk
  have hand' : ∀ r ∈ poolRows pool ++ ss.flatMap (fun s => s.tm.key.base.andRows.map (renRow s.ρ) ++ s.rows),
      r.Sat w := fun r hr => hand r (by
        simpa only [slotsKey, SlabCircuit.allAndRows, List.flatMap_nil, List.nil_append] using hr)
  have hrow : ∀ r ∈ s.rows, r.Sat w := fun r hr =>
    hand' r (List.mem_append_right _ (List.mem_flatMap.2 ⟨s, hsmem, List.mem_append_right _ hr⟩))
  have hout : ∀ q, outWord ss k q = s.outs.getD q 0 := by
    intro q
    simp [outWord, ← hsdef, List.getElem?_eq_getElem hk]
  have houts : s.outs = s.tm.outPorts.map s.ρ := by rw [hs]; rfl
  have hrows : s.rows = i.pins.map (fun pn => eqConst (s.outs.getD pn.1 0) pn.2) := by
    rw [hs]; rfl
  simp only [flatKey, Bool.and_eq_true, List.isEmpty_iff] at hflat
  obtain ⟨⟨hblk, _⟩, hreads⟩ := hflat
  refine ⟨⟨s.tm, htm, ?_⟩, ?_⟩
  · -- the template's witness is `w` through the word map
    have hins : s.tm.ins.map (fun x => w (s.ρ x)) =
        i.links.map (AVal.eval fun j q => w (outWord ss j q)) := by
      apply List.ext_getElem
      · simp [hl, Tmpl.ins, Nat.min_eq_left hn]
      · intro p h₁ h₂
        simp only [List.getElem_map]
        have hp1 : p < s.tm.ins.length := by simpa using h₁
        have hp2 : p < i.links.length := by simpa using h₂
        have hz : p < (s.tm.ins.zip i.links).length := by
          rw [List.length_zip]; exact Nat.lt_min.2 ⟨hp1, hp2⟩
        have hmem := List.getElem_mem hz
        rw [List.getElem_zip] at hmem
        have hok := hport _ hmem
        generalize hlp : i.links[p] = l at hok hmem
        cases l with
        | const c =>
          obtain ⟨hlt, hc⟩ := posOf_spec c pool _ hok
          have := hand' (eqConst (s.ρ s.tm.ins[p]) (pool.getD (s.ρ s.tm.ins[p]) 0))
            (List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_range.2 hlt, rfl⟩))
          rw [eqConst_sat, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt] at this
          simpa [AVal.eval, hc] using this
        | out j q =>
          obtain ⟨o, ho, hoq⟩ := Option.bind_eq_some_iff.1 hok
          simp only [List.getElem?_map, List.getElem?_take, Option.map_eq_some_iff] at ho
          split at ho
          · next hjk =>
            obtain ⟨t, ht, rfl⟩ := ho
            simp only [AVal.eval, outWord, ht]
            simp [List.getD_eq_getElem?_getD, hoq]
          · simp at ho
    have houts' : s.tm.outPorts.map (fun x => w (s.ρ x)) =
        (List.range (s.tm.key.base.pubIoWords.length - s.tm.nin)).map fun q => w (outWord ss k q) := by
      apply List.ext_getElem
      · simp [Tmpl.outPorts]
      · intro q h₁ h₂
        simp only [List.getElem_map, List.getElem_range, hout, houts]
        have hq : q < (s.tm.outPorts.map s.ρ).length := by simpa using h₁
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq]
        simp
    refine ⟨fun x => w (s.ρ x), ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩⟩
    · simp [hl]
      omega
    · intro m hm hmw
      have hpub : (i.links.map (AVal.eval fun j q => w (outWord ss j q)) ++
          (List.range (s.tm.key.base.pubIoWords.length - s.tm.nin)).map fun q => w (outWord ss k q)) =
          s.tm.key.base.pubIoWords.map fun x => w (s.ρ x) := by
        rw [← hins, ← houts', ← List.map_append, Tmpl.ins, Tmpl.outPorts, List.take_append_drop]
      have key : ∀ (L : List Word), L = s.tm.key.base.pubIoWords.map (fun x => w (s.ρ x)) →
          ∀ (m : Nat) (hm : m < L.length) (hmw : m < s.tm.key.base.pubIoWords.length),
            w (s.ρ s.tm.key.base.pubIoWords[m]) = L[m] := by
        rintro L rfl m hm hmw
        simp
      exact key _ hpub m hm hmw
    · intro r hr
      have hr' : r ∈ s.tm.key.base.andRows := by simpa [SlabCircuit.allAndRows, hblk] using hr
      exact (renRow_sat s.ρ r w).1 (hand' _ (List.mem_append_right _
        (List.mem_flatMap.2 ⟨s, hsmem, List.mem_append_left _ (List.mem_map.2 ⟨r, hr', rfl⟩)⟩)))
    · intro r hr
      exact (renMul_sat s.ρ r w).1 (hmul _ (List.mem_flatMap.2 ⟨s, hsmem, List.mem_map.2 ⟨r, hr, rfl⟩⟩))
    · intro rd hrd
      simp [SlabCircuit.allShoutReads, hblk, hreads] at hrd
    · intro bf hbf
      exact (renForm_sat R s.ρ bf w).1 (hcalls _ (List.mem_flatMap.2 ⟨s, hsmem, List.mem_map.2 ⟨bf, hbf, rfl⟩⟩))
  · intro pn hpn
    have := hrow (eqConst (s.outs.getD pn.1 0) pn.2) (by
      rw [hrows]
      exact List.mem_map.2 ⟨pn, hpn, rfl⟩)
    show w (outWord ss k pn.1) = pn.2
    rw [hout]
    exact (eqConst_sat _ _ _).1 this

/-- **A witness of the plan's key makes every instance hold.** For every library and every list
of instances: if `planKey` gives a key and `w` satisfies it, every instance holds of the output
words `planOuts` reads in `w`, its template's relation of its linked inputs and its outputs, and
its pins. Who discharges the hypotheses: `h` is the receiver's computation of the key; `hs` is
the proof system's soundness for a proof under that key. -/
theorem planKey_sat {T : Type} (R : Rels) (lib : T → Option Tmpl) (insts : List (Inst T)) (K : Key)
    (w : Nat → Word) (h : planKey lib insts = some K) (hs : K.Sat R [] w) :
    ∀ k (hk : k < insts.length), (insts[k]).Ok (libRel R lib) (planOuts lib insts w) k := by
  unfold planKey at h
  obtain ⟨ss, hss, rfl⟩ := Option.map_eq_some_iff.1 h
  have hW : planOuts lib insts w = fun j q => w (outWord ss j q) := by
    funext j q
    simp [planOuts, hss]
  rw [hW]
  obtain ⟨hlen, hall⟩ := place_spec lib _ insts _ [] ss hss
  intro k hk
  obtain ⟨b, hb⟩ := hall k hk (hlen ▸ hk)
  exact slot_ok R lib _ ss w hs k (hlen ▸ hk) _ b (by simpa using hb)

theorem planKey_pub {T : Type} {lib : T → Option Tmpl} {insts : List (Inst T)} {K : Key}
    (h : planKey lib insts = some K) : K.base.pubIoWords = [] := by
  unfold planKey at h
  obtain ⟨ss, _, rfl⟩ := Option.map_eq_some_iff.1 h
  rfl

/-! ## One rewriting for the whole proof -/

/-- Two tiers over template libraries `lib₁` and `lib₂` are one tier over their union. -/
def Tier.sumLib {State : Type} {Leads : State → State → Prop} {I : Iface State} {R : Rels}
    {T₁ T₂ : Type} {lib₁ : T₁ → Option Tmpl} {lib₂ : T₂ → Option Tmpl}
    (t₁ : Tier Leads I T₁ (libRel R lib₁)) (t₂ : Tier Leads I T₂ (libRel R lib₂)) :
    Tier Leads I (T₁ ⊕ T₂) (libRel R (Sum.elim lib₁ lib₂)) :=
  (t₁.sum t₂).mono fun x _ _ h => by cases x <;> exact h

/-- **The rewriting of a whole proof.** The code is the initial abstract state and the plan (the
tier's regions, which the prover chooses); the key is the plan's one key; the specification is
that every state the initial abstract state describes runs to a state the final abstract state
describes, with every instance holding of the same outputs. -/
def planCanon {State : Type} {Leads : State → State → Prop} (R : Rels) (I : Iface State) {T : Type}
    (lib : T → Option Tmpl) (tier : Tier Leads I T (libRel R lib)) (refl : ∀ s, Leads s s)
    (trans : ∀ s₁ s₂ s₃, Leads s₁ s₂ → Leads s₂ s₃ → Leads s₁ s₃) :
    Canon R (I.A × List tier.Region) where
  spec := fun c _ => ∀ s, (∀ W, I.Desc c.1 W s) →
    ∃ a' insts W s', tier.expand c.1 0 c.2 = some (a', insts) ∧ Leads s s' ∧ I.Desc a' W s' ∧
      ∀ k (hk : k < insts.length), (insts[k]).Ok (libRel R lib) W k
  key := fun c => (tier.expand c.1 0 c.2).bind fun r => planKey lib r.2
  sound := by
    intro c K hK pub ⟨w, hw⟩ s hs
    obtain ⟨⟨a', insts⟩, hex, hk⟩ := Option.bind_eq_some_iff.1 hK
    have hpub : pub = [] := by
      have := hw.1.1
      rw [planKey_pub hk] at this
      exact List.eq_nil_of_length_eq_zero this
    subst hpub
    have hok := planKey_sat R lib insts K w hk hw
    obtain ⟨s', hlead, hd⟩ := tier.plan_run refl trans c.2 c.1 0 a' insts hex
      (planOuts lib insts w) s (fun j hj => by simpa using hok j hj) (hs _)
    exact ⟨a', insts, planOuts lib insts w, s', hex, hlead, hd, hok⟩

/-- **What a receiver establishes of a whole proof named by its plan.** The claim carries the
initial abstract state and the plan; the receiver computes the wiring value of the plan's key
at the proof's point from them and runs the rest of the verification with it. Then every state
the initial abstract state describes runs to one the final abstract state describes, with every
instance holding, or `Bad` occurred. Who discharges the hypotheses: `sound` is the proof system's
soundness with the key entering as its one wiring value (the verifier of
`dsig_slab::slab_circuit`); `hw` is the theorem of the receiver's evaluator (`SlabKey.expand_spec`
for the one that materialises `planKey`); the tier's `sound`, inside `tier`, is the machine
lane's local theorem (`Dreggference.Evm.Seg.segKey_inst` for EVM segments,
`RvLift.Arx.lift_sound` for RISC-V lifted segments, a one-instruction template's step theorem);
`refl` and `trans` are the machine's; `hval` and `hcheck` are the receiver's computation and
check. -/
theorem plan_received {State : Type} {Leads : State → State → Prop} {R : Rels} {I : Iface State}
    {T : Type} {lib : T → Option Tmpl} {tier : Tier Leads I T (libRel R lib)}
    (refl : ∀ s, Leads s s) (trans : ∀ s₁ s₂ s₃, Leads s₁ s₂ → Leads s₂ s₃ → Leads s₁ s₃)
    {Proof Pt Val : Type} {Bad : Prop} {wiring : Key → Pt → Val}
    {point : List Word → Proof → Pt} {check : List Word → Proof → Val → Prop}
    (sound : ∀ k pub π, check pub π (wiring k (point pub π)) → Bad ∨ k.proves R pub)
    {weight : I.A × List tier.Region → Pt → Option Val}
    (hw : ∀ c x v, weight c x = some v →
      ∃ K, ((tier.expand c.1 0 c.2).bind fun r => planKey lib r.2) = some K ∧ wiring K x = v)
    {c : I.A × List tier.Region} {pub : List Word} {π : Proof} {v : Val}
    (hval : weight c (point pub π) = some v) (hcheck : check pub π v) :
    Bad ∨ ∀ s, (∀ W, I.Desc c.1 W s) →
      ∃ a' insts W s', tier.expand c.1 0 c.2 = some (a', insts) ∧ Leads s s' ∧ I.Desc a' W s' ∧
        ∀ k (hk : k < insts.length), (insts[k]).Ok (libRel R lib) W k :=
  planned_child (C := planCanon R I lib tier refl trans) sound hw hval hcheck

/-! ## A small machine with every hypothesis discharged

The state is one word and a step XORs it with `c₁` or `c₂`. Each step has a template of one row
(`w₁ = w₀ ^^^ c`, ports `[in, out]`) and a tier of one-step regions; the plan below mixes the
two tiers. -/

namespace Small

def c₁ : Word := 0x5
def c₂ : Word := 0x30

/-- The run from `s` passes through `s'`: zero or more steps. -/
inductive Leads : Word → Word → Prop
  | refl (s : Word) : Leads s s
  | step₁ {s s' : Word} : Leads (s ^^^ c₁) s' → Leads s s'
  | step₂ {s s' : Word} : Leads (s ^^^ c₂) s' → Leads s s'

theorem Leads.trans : ∀ {s₁ s₂ s₃ : Word}, Leads s₁ s₂ → Leads s₂ s₃ → Leads s₁ s₃
  | _, _, _, .refl _, h => h
  | _, _, _, .step₁ h₁, h => .step₁ (Leads.trans h₁ h)
  | _, _, _, .step₂ h₁, h => .step₂ (Leads.trans h₁ h)

/-- XOR with `c`: port 0 the input, port 1 the output. -/
def xorTmpl (c : Word) : Tmpl :=
  ⟨⟨{ numWords := 2, pubIoWords := [0, 1],
      andRows := [SlabAndRow.eqLin (SlabLin.word 1) ((SlabLin.word 0).xor (SlabLin.const c))] }, []⟩, 1⟩

theorem xorTmpl_rel (R : Rels) (c x : Word) (outs : Nat → Word) (h : (xorTmpl c).rel R [x] outs) :
    outs 0 = x ^^^ c := by
  obtain ⟨w, ⟨_, hpub, hand, _⟩, _⟩ := h
  have h0 : w 0 = x := hpub 0 (by simp [xorTmpl]) (by simp [xorTmpl])
  have h1 : w 1 = outs 0 := hpub 1 (by simp [xorTmpl]) (by simp [xorTmpl])
  have hr := hand _ (List.mem_singleton_self _)
  simp only [SlabAndRow.eqLin, SlabAndRow.Sat, SlabLin.eval, SlabLin.zero, SlabLin.xor,
    SlabLin.word, SlabLin.const, List.foldl_cons, List.foldl_nil, List.cons_append, List.nil_append,
    SlabShiftOp.eval, BitVec.and_self, BitVec.zero_xor] at hr
  rw [← h1, ← h0]
  rw [← BitVec.xor_eq_zero_iff.1 hr, BitVec.xor_comm c, BitVec.xor_assoc, BitVec.xor_self,
    BitVec.xor_zero]

def iface : Iface Word := ⟨AVal, fun a W s => s = AVal.eval W a⟩

def lib (c : Word) : Unit → Option Tmpl := fun _ => some (xorTmpl c)

/-- One step XOR `c` per region: one instance, input the current word, output the next. -/
def xorTier (R : Rels) (c : Word) (hstep : ∀ s s', Leads (s ^^^ c) s' → Leads s s') :
    Tier Leads iface Unit (libRel R (lib c)) where
  Region := Unit
  next := fun a k _ => some (AVal.out k 0, [⟨(), [a], []⟩])
  sound := by
    intro a k _ a' xs hn W s hok hd
    simp only [Option.some.injEq] at hn
    obtain ⟨rfl, rfl⟩ := hn
    obtain ⟨⟨tm, htm, hrel⟩, _⟩ := hok 0 (by simp)
    cases htm
    have hW := xorTmpl_rel R c _ _ hrel
    refine ⟨s ^^^ c, hstep _ _ (Leads.refl _), ?_⟩
    show s ^^^ c = W k 0
    have hd' : s = AVal.eval W a := hd
    simpa [hd'] using hW.symm

def libSum : Unit ⊕ Unit → Option Tmpl := Sum.elim (lib c₁) (lib c₂)

def tierSum (R : Rels) : Tier Leads iface (Unit ⊕ Unit) (libRel R libSum) :=
  Tier.sumLib (xorTier R c₁ fun _ _ h => .step₁ h) (xorTier R c₂ fun _ _ h => .step₂ h)

def canon (R : Rels) : Canon R (AVal × List (Unit ⊕ Unit)) :=
  planCanon R iface libSum (tierSum R) Leads.refl fun _ _ _ => Leads.trans

/-- Start at 7, step with `c₁`, then `c₂`, then `c₁`. -/
def code : AVal × List (Unit ⊕ Unit) := (.const 7, [.inl (), .inr (), .inl ()])

/-- The instances the plan expands to. -/
def insts : List (Inst (Unit ⊕ Unit)) :=
  [⟨.inl (), [.const 7], []⟩, ⟨.inr (), [.out 0 0], []⟩, ⟨.inl (), [.out 1 0], []⟩]

example (R : Rels) : (tierSum R).expand code.1 0 code.2 = some (.out 2 0, insts) := rfl

/-- The plan's witness: the pool word 0 holds the constant 7 and is instance 0's input; the
outputs of instances 0, 1 and 2 are words 1, 2 and 3, each the next instance's input. -/
def wit (i : Nat) : Word :=
  [7, 7 ^^^ c₁, 7 ^^^ c₁ ^^^ c₂, 7 ^^^ c₁ ^^^ c₂ ^^^ c₁].getD i 0

def key : Key := (planKey libSum insts).getD default

/-- A key of AND rows only, no public words, each row holding of `w`, as one check. -/
def rowsOnly (k : Key) (w : Nat → Word) : Bool :=
  k.base.pubIoWords.isEmpty && k.base.mulRows.isEmpty && k.base.allShoutReads.isEmpty &&
    k.calls.isEmpty &&
    k.base.allAndRows.all fun r => decide ((r.a.eval w &&& r.b.eval w) ^^^ r.c.eval w = 0#64)

theorem rowsOnly_sat (R : Rels) (k : Key) (w : Nat → Word) (h : rowsOnly k w = true) :
    k.Sat R [] w := by
  simp only [rowsOnly, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hpub, hmul⟩, hrd⟩, hcalls⟩, hrows⟩ := h
  refine ⟨⟨by simp [hpub], fun k hk => absurd hk (by simp), hrows, ?_, ?_⟩, ?_⟩
  · intro r hr
    rw [hmul] at hr
    cases hr
  · intro rd hr
    rw [hrd] at hr
    cases hr
  · intro b hb
    rw [hcalls] at hb
    cases hb

/-- The plan has a key, and the key a satisfying witness. -/
example (R : Rels) : ∃ K w, planKey libSum insts = some K ∧ K.Sat R [] w :=
  ⟨key, wit, by decide, rowsOnly_sat R key wit (by decide)⟩

/-- The rewriting's specification of the code holds of a proof under its key. -/
example (R : Rels) : (canon R).spec code [] := by
  refine (canon R).sound code key ?_ [] ⟨wit, rowsOnly_sat R key wit (by decide)⟩
  show ((tierSum R).expand code.1 0 code.2).bind (fun r => planKey libSum r.2) = some key
  rw [show (tierSum R).expand code.1 0 code.2 = some (.out 2 0, insts) from rfl]
  decide

/-- The key has the pool's row and the three templates' rows and nothing else, and four words: a
linked input is the earlier output's word or the pool word itself, with no row copying it and no
word left for it in its slot. -/
example : key.base.andRows.length = 4 ∧ key.base.numWords = 4 := by decide

/-- A witness whose word 2 is not word 1 XOR `c₂` (instance 1 does not step) does not satisfy
the key. -/
example : rowsOnly key (fun i => if i = 2 then 0 else wit i) = false := by decide

/-- A link to a later instance has no key. -/
example : planKey libSum [⟨.inl (), [.out 1 0], []⟩, ⟨.inl (), [.const 3], []⟩] = none := by decide

/-- A pin on an output the template does not have has no key; one on its output gives
the key three rows: the pool's, the template's and the pin's. -/
example : planKey libSum [⟨.inl (), [.const 3], [(1, 3 ^^^ c₁)]⟩] = none := by decide
example : ((planKey libSum [⟨.inl (), [.const 3], [(0, 3 ^^^ c₁)]⟩]).map
    fun k => k.base.andRows.length) = some 3 := by decide

/-- Three instances reading the constant 3 share its one pool word: one pool word and three
output words. -/
example : ((planKey libSum [⟨.inl (), [.const 3], []⟩, ⟨.inr (), [.const 3], []⟩,
    ⟨.inl (), [.const 3], []⟩]).map fun k => (k.base.numWords, k.base.andRows.length)) =
    some (4, 4) := by decide

end Small

end Dsig.Compiler.SlabPlan

#assert_std_axioms Dsig.Compiler.SlabPlan.Tier.plan_run Dsig.Compiler.SlabPlan.Tier.sum
  Dsig.Compiler.SlabPlan.Tier.sumLib Dsig.Compiler.SlabPlan.renForm_sat
  Dsig.Compiler.SlabPlan.eqConst_sat Dsig.Compiler.SlabPlan.planKey_sat
  Dsig.Compiler.SlabPlan.planCanon Dsig.Compiler.SlabPlan.plan_received
  Dsig.Compiler.SlabPlan.Small.xorTmpl_rel Dsig.Compiler.SlabPlan.Small.tierSum
  Dsig.Compiler.SlabPlan.Small.canon Dsig.Compiler.SlabPlan.Small.rowsOnly_sat
