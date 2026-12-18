import Dsig.Compiler.SlabKey
import Dsig.Compiler.SlabGadgets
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
  template's words that are not input ports (`Tmpl.free`), in order, so a linked word and a
  constant are each committed once and the key's words have no holes. The instances are grouped
  by template (`groupsOf`: the distinct templates in order of first use, each with its instances
  in plan order), and a group's slots follow one another (`glayout`): the `j`-th instance of a
  template starts at the group's base plus `j · s`, where the stride `s` and the group's base
  are the layout's (`Layout`): `Layout.exact` (the default) packs slots of `s` words with no gap;
  `Layout.pow2` rounds each slot up to a power of two and starts each group at a multiple of its
  stride, so a slot word's position is (instance part) · `s` + (word part) and an evaluator can
  share one instance sum across a template's words, at the price of the padding words.
  Soundness and completeness hold for every layout. A template's rows
  that read only its slot (`Tmpl.pureRows`) are then one `UniformRowBlock` per group
  (`groupBlock`: `count` the group's instances, word `i` the `.affine (base + rank i) s` code),
  written once whatever the count; its rows that read an input port (`Tmpl.portRows`) are written
  per instance, renamed, since an input's word is no affine function of the instance. A
  template's call blocks are one block per group with every instance's families
  (`groupCalls`). Multiplication rows are per instance. Each pin is one row on an output word. The key is `none` when a template is missing or not flat, or
  reads a word at or past its `numWords` (`readsIn`), a link count is not the template's input
  count, a link names an instance that is not earlier or an
  output it does not have, two input ports on one word are linked to different words, or a pin
  names an output the template does not have. `planKey` is total and canonical: its arguments
  are the library and the instances, it takes no advice, and two receivers compute the same
  key. `planKey_sat`: any witness of the key makes every instance hold of the outputs it reads
  in that witness, because renaming by any map is a backward simulation (`renRow_sat`,
  `renMul_sat`, `renForm_sat`).
* **Completeness.** `planKey_complete`: if the key exists and every instance holds of some
  outputs `W`, the instances' own template witnesses assemble into a witness of the key
  (`planWit`: the pool's constants, then each slot's words), whose outputs are `W`. It rests on
  what the receiver's computation checks, not on hypotheses: slots are disjoint by construction,
  and a template reading a word at or past its `numWords` gets no key.
* **One rewriting.** `planCanon` is the `Canon` whose code is (initial abstract state, plan)
  and whose key is `planKey` of the expanded plan; its specification is that every state the
  initial abstract state describes runs to one the final abstract state describes, with every
  instance holding of the same outputs. `plan_received` is `planned_child` at it: a receiver that
  computes the key's wiring value from the code and checks the rest of the proof establishes the
  specification, or the proof system's failure event.

`Small` discharges every hypothesis for a machine whose step XORs one of two constants: two
tiers, their sum, the rewriting, and a three-region plan mixing both tiers whose key exists, with
its witness produced by `planKey_complete` from the instances' witnesses.

## What stays outside

* Rows that read an input port are written per instance. A run of one template whose input is
  the previous instance's output reads an affine word, so such a row could join the block; it is
  not done here.
* The receiver's evaluator of the wiring value is `hw` of `plan_received`;
  `Dsig.Compiler.SlabPlanWeight` discharges it for the word rows (`plan_received_words`) and
  counts what it evaluates (`planKey_evalCount`).
* Memory between instances: a hand-off through memory goes through a read/write table whose
  records are ordinary ports of the instances, linked like any other word.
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

/-- The template's input ports. -/
def Tmpl.ins (t : Tmpl) : List Nat := t.key.base.pubIoWords.take t.nin

/-- The template's output ports. -/
def Tmpl.outPorts (t : Tmpl) : List Nat := t.key.base.pubIoWords.drop t.nin

/-- The template's words a slot holds: those below its `numWords` that are not input ports, in
order. Every instance of the template has a slot of this many words. -/
def Tmpl.free (t : Tmpl) : List Nat :=
  (List.range t.key.base.numWords).filter fun x => !t.ins.contains x

/-- A row of the template reads one of its input ports. -/
def Tmpl.readsPort (t : Tmpl) (r : SlabAndRow) : Bool := (rowWords r).any t.ins.contains

/-- The template's rows that read only its own slot's words: one uniform block per template. -/
def Tmpl.pureRows (t : Tmpl) : List SlabAndRow := t.key.base.andRows.filter fun r => !t.readsPort r

/-- The template's rows that read an input port: written out for each instance. -/
def Tmpl.portRows (t : Tmpl) : List SlabAndRow := t.key.base.andRows.filter t.readsPort

/-- The word map of an instance whose slot starts at `base`: an input port is the word its link
names (`al`, the links' targets); every other word is `base` plus its rank among the slot's
words. -/
def slotMap (base : Nat) (ins : List Nat) (al : List (Option Nat)) (free : List Nat) (i : Nat) :
    Nat :=
  match posOf i ins with
  | some p => (al.getD p none).getD 0
  | none => base + (posOf i free).getD free.length

/-- The slot of template `tm` at `base` with links `links`, before its checks. -/
def mkSlot (pool : List Word) (base : Nat) (prev : List (List Nat)) (tm : Tmpl) (links : List AVal)
    (pins : List (Nat × Word)) : Slot :=
  let ρ := slotMap base tm.ins (links.map (linkTarget pool prev)) tm.free
  let outs := tm.outPorts.map ρ
  ⟨tm, base, tm.free, ρ, outs, pins.map fun pn => eqConst (outs.getD pn.1 0) pn.2⟩

/-- Every word a key reads: its public words, its rows' and multiplication rows' words, and its
calls' ports. -/
def keyWords (k : Key) : List Nat :=
  k.base.pubIoWords ++ k.base.andRows.flatMap rowWords ++ k.base.mulRows.flatMap mulWords ++
    k.calls.flatMap fun b => b.families.flatMap fun f =>
      (List.range f.count).flatMap fun r => f.inWords r ++ f.outWords r

/-- The key reads no word at or past its `numWords`. -/
def readsIn (k : Key) : Bool := (keyWords k).all fun x => decide (x < k.base.numWords)

/-- Place one instance at `base`, after instances whose outputs are `prev`. `none` when its
template is missing or not flat or reads a word at or past its `numWords`, its link count is not
the template's input count, a link names a constant not in the pool, an instance that is not
earlier or an output it does not have, two input ports on one word are linked to different
words, or a pin names an output the template does not have. -/
def placeOne {T : Type} (lib : T → Option Tmpl) (pool : List Word) (base : Nat)
    (prev : List (List Nat)) (i : Inst T) : Option Slot :=
  match lib i.tmpl with
  | none => none
  | some tm =>
    if flatKey tm.key && readsIn tm.key && i.links.length == tm.nin &&
        decide (tm.nin ≤ tm.key.base.pubIoWords.length) &&
        (tm.ins.zip i.links).all (fun pl =>
          linkTarget pool prev pl.2 == some ((mkSlot pool base prev tm i.links i.pins).ρ pl.1)) &&
        i.pins.all (fun pn => decide (pn.1 < tm.key.base.pubIoWords.length - tm.nin))
    then some (mkSlot pool base prev tm i.links i.pins) else none

/-! ### Instances grouped by template -/

/-- The instances' templates, `none` when one is missing from the library. -/
def tmplsOf {T : Type} (lib : T → Option Tmpl) (insts : List (Inst T)) : Option (List Tmpl) :=
  if insts.all (fun i => (lib i.tmpl).isSome) then some (insts.map fun i => (lib i.tmpl).getD default)
  else none

/-- Add instance `k` of template `tm` to its group, or open a group for it. -/
def addTo (k : Nat) (tm : Tmpl) : List (Tmpl × List Nat) → List (Tmpl × List Nat)
  | [] => [(tm, [k])]
  | g :: gs => if g.1 = tm then (g.1, g.2 ++ [k]) :: gs else g :: addTo k tm gs

def groupsFrom : Nat → List Tmpl → List (Tmpl × List Nat) → List (Tmpl × List Nat)
  | _, [], gs => gs
  | k, tm :: tms, gs => groupsFrom (k + 1) tms (addTo k tm gs)

/-- The distinct templates in order of first use, each with its instances in plan order. -/
def groupsOf (tms : List Tmpl) : List (Tmpl × List Nat) := groupsFrom 0 tms []

/-- How the groups' slots are laid out: the stride between consecutive instances of a template
whose slot has `n` words (at least `n`), and the word at or after `b` where a group of stride `s`
starts. Soundness and completeness hold for every layout: slots need only be disjoint. -/
structure Layout where
  stride : Nat → Nat
  align : Nat → Nat → Nat
  le_stride : ∀ n, n ≤ stride n
  le_align : ∀ s b, b ≤ align s b

/-- Slots one after another, groups one after another: no word between them. -/
def Layout.exact : Layout := ⟨fun n => n, fun _ b => b, fun _ => Nat.le_refl _, fun _ _ => Nat.le_refl _⟩

/-- `b` rounded up to a multiple of `s` (`b` itself for `s = 0`). -/
def roundUp (s b : Nat) : Nat := if s = 0 then b else (b + s - 1) / s * s

theorem le_roundUp (s b : Nat) : b ≤ roundUp s b := by
  unfold roundUp
  split
  · exact Nat.le_refl _
  · next hs =>
    have h1 := Nat.div_add_mod (b + s - 1) s
    have h2 := Nat.mod_lt (b + s - 1) (Nat.pos_of_ne_zero hs)
    rw [Nat.mul_comm] at h1
    omega

/-- Each slot rounded up to a power of two and each group starting at a multiple of its stride, so
word `i` of instance `j` of a group is `(base / s + j) · s + rank i` with `rank i < s`: its
position splits into high bits that depend on the instance only and low bits that depend on the
word only. -/
def Layout.pow2 : Layout where
  stride n := if n ≤ 1 then n else 2 ^ (Nat.log2 (n - 1) + 1)
  align := roundUp
  le_stride n := by
    split
    · omega
    · have := Nat.lt_log2_self (n := n - 1)
      omega
  le_align := le_roundUp

/-- A template's stride under a layout. -/
def Layout.sz (lay : Layout) (t : Tmpl) : Nat := lay.stride t.free.length

theorem Layout.free_le (lay : Layout) (t : Tmpl) : t.free.length ≤ lay.sz t := lay.le_stride _

/-- The groups' word regions from `b`: group `g` starts at `b` aligned for its stride, and its
instances' slots follow one another a stride apart. -/
def glayout (lay : Layout) : Nat → List (Tmpl × List Nat) → List (Tmpl × List Nat × Nat)
  | _, [] => []
  | b, g :: gs => (g.1, g.2, lay.align (lay.sz g.1) b) ::
      glayout lay (lay.align (lay.sz g.1) b + g.2.length * lay.sz g.1) gs

/-- The first word after the groups' regions (`b` when there are none). -/
def gend (lay : Layout) : Nat → List (Tmpl × List Nat × Nat) → Nat
  | b, [] => b
  | _, g :: L => gend lay (g.2.2 + g.2.1.length * lay.sz g.1) L

/-- Where instance `k`'s slot starts: its group's base plus its rank in the group times the
stride. -/
def baseIn (lay : Layout) (k : Nat) : List (Tmpl × List Nat × Nat) → Nat
  | [] => 0
  | g :: L =>
    match posOf k g.2.1 with
    | some j => g.2.2 + j * lay.sz g.1
    | none => baseIn lay k L

/-- Place every instance, instance `k` at its group's slot `baseIn lay k L`. -/
def place {T : Type} (lay : Layout) (lib : T → Option Tmpl) (pool : List Word)
    (L : List (Tmpl × List Nat × Nat)) :
    Nat → List (List Nat) → List (Inst T) → Option (List Slot)
  | _, _, [] => some []
  | k, prev, i :: rest =>
    match placeOne lib pool (baseIn lay k L) prev i with
    | none => none
    | some s =>
      match place lay lib pool L (k + 1) (prev ++ [s.outs]) rest with
      | none => none
      | some ss => some (s :: ss)

/-- A group's rows that read only slot words, as one uniform block: instance `j`'s word `i` is
`base + j · stride + rank i`. Input ports have no word here (`.index`, read by no row). -/
def groupBlock (lay : Layout) (g : Tmpl × List Nat × Nat) : UniformRowBlock where
  count := g.2.1.length
  idxBase := 0
  refs := (List.range g.1.key.base.numWords).map fun i =>
    match posOf i g.1.free with
    | some r => .affine (g.2.2 + r) (lay.sz g.1)
    | none => .index
  templateAndRows := g.1.pureRows

/-- A group's calls: each of the template's call blocks once, with the families of every
instance on its own words. -/
def groupCalls (ss : List Slot) (g : Tmpl × List Nat × Nat) : List CallForm :=
  g.1.key.calls.map fun b => { b with families := g.2.1.flatMap fun k =>
    match ss[k]? with
    | some s => b.families.flatMap (renFamily s.ρ)
    | none => [] }

/-- The key of placed instances: the pool's rows, each group's pure rows as one uniform block,
each instance's port-reading rows and pin rows, its multiplication rows, and each group's calls.
No public words. -/
def keyOf (lay : Layout) (pool : List Word) (L : List (Tmpl × List Nat × Nat)) (ss : List Slot) : Key :=
  ⟨{ numWords := gend lay pool.length L
     pubIoWords := []
     andRows := poolRows pool ++ ss.flatMap fun s => s.tm.portRows.map (renRow s.ρ) ++ s.rows
     mulRows := ss.flatMap fun s => s.tm.key.base.mulRows.map (renMul s.ρ)
     blocks := L.map (groupBlock lay) },
   L.flatMap (groupCalls ss)⟩

/-- The plan's layout: the pool, then the groups' regions. -/
def planLayout {T : Type} (lib : T → Option Tmpl) (insts : List (Inst T)) (lay : Layout := .exact) :
    Option (List (Tmpl × List Nat × Nat)) :=
  (tmplsOf lib insts).map fun tms => glayout lay (constPool insts).length (groupsOf tms)

/-- The plan's layout and its instances' slots. -/
def planParts {T : Type} (lib : T → Option Tmpl) (insts : List (Inst T)) (lay : Layout := .exact) :
    Option (List (Tmpl × List Nat × Nat) × List Slot) :=
  (planLayout lib insts lay).bind fun L =>
    (place lay lib (constPool insts) L 0 [] insts).map fun ss => (L, ss)

/-- **The plan's one key.** A function of the template library, the instances and the layout
(`Layout.exact` unless given) alone. -/
def planKey {T : Type} (lib : T → Option Tmpl) (insts : List (Inst T)) (lay : Layout := .exact) :
    Option Key :=
  (planParts lib insts lay).map fun p => keyOf lay (constPool insts) p.1 p.2

/-- The plan word of output `q` of instance `k`. -/
def outWord (ss : List Slot) (k q : Nat) : Nat :=
  match ss[k]? with
  | some s => s.outs.getD q 0
  | none => 0

/-- Every instance's output words, read in a witness of the plan's key. -/
def planOuts {T : Type} (lay : Layout) (lib : T → Option Tmpl) (insts : List (Inst T)) (w : Nat → Word) :
    Outs :=
  fun k q =>
    match planParts lib insts lay with
    | some p => w (outWord p.2 k q)
    | none => 0

/-! ### What the placement establishes -/

theorem placeOne_spec {T : Type} {lib : T → Option Tmpl} {pool : List Word} {base : Nat}
    {prev : List (List Nat)} {i : Inst T} {s : Slot} (h : placeOne lib pool base prev i = some s) :
    lib i.tmpl = some s.tm ∧ s = mkSlot pool base prev s.tm i.links i.pins ∧
      flatKey s.tm.key = true ∧ (∀ x ∈ keyWords s.tm.key, x < s.tm.key.base.numWords) ∧
      i.links.length = s.tm.nin ∧
      s.tm.nin ≤ s.tm.key.base.pubIoWords.length ∧
      (∀ pl ∈ s.tm.ins.zip i.links, linkTarget pool prev pl.2 = some (s.ρ pl.1)) ∧
      (∀ pn ∈ i.pins, pn.1 < s.tm.key.base.pubIoWords.length - s.tm.nin) := by
  unfold placeOne at h
  split at h
  · cases h
  · next tm htm =>
    split at h
    · next hc =>
      simp only [readsIn, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hc
      obtain ⟨⟨⟨⟨⟨hf, hr⟩, hl⟩, hn⟩, hp⟩, hpin⟩ := hc
      cases h
      exact ⟨htm, rfl, hf, hr, hl, hn, hp, hpin⟩
    · cases h

theorem place_spec {T : Type} (lay : Layout) (lib : T → Option Tmpl) (pool : List Word)
    (L : List (Tmpl × List Nat × Nat)) :
    ∀ (insts : List (Inst T)) (k₀ : Nat) (prev : List (List Nat)) (ss : List Slot),
      place lay lib pool L k₀ prev insts = some ss → ss.length = insts.length ∧
        ∀ k (h₁ : k < insts.length) (h₂ : k < ss.length),
          placeOne lib pool (baseIn lay (k₀ + k) L) (prev ++ (ss.take k).map Slot.outs) insts[k] =
            some ss[k]
  | [], _, _, ss, h => by
    simp only [place, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun k h₁ => absurd h₁ (by simp)⟩
  | i :: rest, k₀, prev, ss, h => by
    simp only [place] at h
    split at h
    · cases h
    · next s hs =>
      split at h
      · cases h
      · next ss' hss =>
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨hlen, hall⟩ := place_spec lay lib pool L rest _ _ ss' hss
        refine ⟨by simp [hlen], fun k h₁ h₂ => ?_⟩
        cases k with
        | zero => simpa using hs
        | succ k =>
          have hb := hall k (by simpa using h₁) (by simpa using h₂)
          rw [show k₀ + (k + 1) = k₀ + 1 + k by omega]
          simpa using hb

theorem tmplsOf_spec {T : Type} {lib : T → Option Tmpl} {insts : List (Inst T)}
    {tms : List Tmpl} (h : tmplsOf lib insts = some tms) :
    tms.length = insts.length ∧
      ∀ k (h₁ : k < insts.length) (h₂ : k < tms.length), lib (insts[k]).tmpl = some tms[k] := by
  unfold tmplsOf at h
  split at h
  · next hall =>
    cases h
    refine ⟨by simp, fun k h₁ h₂ => ?_⟩
    have := List.all_eq_true.1 hall _ (List.getElem_mem h₁)
    rw [List.getElem_map]
    cases hl : lib (insts[k]).tmpl with
    | none => simp [hl] at this
    | some t => rfl
  · cases h

theorem addTo_mem (k : Nat) (tm : Tmpl) : ∀ (gs : List (Tmpl × List Nat)),
    ∀ g ∈ addTo k tm gs, ∀ k' ∈ g.2, (∃ g₀ ∈ gs, g₀.1 = g.1 ∧ k' ∈ g₀.2) ∨ (k' = k ∧ g.1 = tm)
  | [], g, hg, k', hk => by
    simp only [addTo, List.mem_singleton] at hg
    subst hg
    simp only [List.mem_singleton] at hk
    exact .inr ⟨hk, rfl⟩
  | g₀ :: gs, g, hg, k', hk => by
    simp only [addTo] at hg
    split at hg
    · next he =>
      rcases List.mem_cons.1 hg with rfl | hg
      · rcases List.mem_append.1 hk with hk | hk
        · exact .inl ⟨g₀, List.mem_cons_self, rfl, hk⟩
        · simp only [List.mem_singleton] at hk
          exact .inr ⟨hk, he⟩
      · exact .inl ⟨g, List.mem_cons_of_mem _ hg, rfl, hk⟩
    · rcases List.mem_cons.1 hg with rfl | hg
      · exact .inl ⟨g, List.mem_cons_self, rfl, hk⟩
      · rcases addTo_mem k tm gs g hg k' hk with ⟨g₁, hg₁, he, hk₁⟩ | h
        · exact .inl ⟨g₁, List.mem_cons_of_mem _ hg₁, he, hk₁⟩
        · exact .inr h

theorem addTo_keeps (k : Nat) (tm : Tmpl) : ∀ (gs : List (Tmpl × List Nat)),
    ∀ g₀ ∈ gs, ∀ k' ∈ g₀.2, ∃ g ∈ addTo k tm gs, k' ∈ g.2
  | [], _, h, _, _ => by cases h
  | g₁ :: gs, g₀, hg₀, k', hk => by
    simp only [addTo]
    split
    · rcases List.mem_cons.1 hg₀ with rfl | hg₀
      · exact ⟨_, List.mem_cons_self, List.mem_append_left _ hk⟩
      · exact ⟨g₀, List.mem_cons_of_mem _ hg₀, hk⟩
    · rcases List.mem_cons.1 hg₀ with rfl | hg₀
      · exact ⟨g₀, List.mem_cons_self, hk⟩
      · obtain ⟨g, hg, hk'⟩ := addTo_keeps k tm gs g₀ hg₀ k' hk
        exact ⟨g, List.mem_cons_of_mem _ hg, hk'⟩

theorem addTo_new (k : Nat) (tm : Tmpl) : ∀ (gs : List (Tmpl × List Nat)),
    ∃ g ∈ addTo k tm gs, k ∈ g.2
  | [] => ⟨(tm, [k]), List.mem_singleton_self _, List.mem_singleton_self _⟩
  | g₁ :: gs => by
    simp only [addTo]
    split
    · exact ⟨_, List.mem_cons_self, List.mem_append_right _ (List.mem_singleton_self _)⟩
    · obtain ⟨g, hg, hk⟩ := addTo_new k tm gs
      exact ⟨g, List.mem_cons_of_mem _ hg, hk⟩

/-- Every member of a group is an instance of the group's template. -/
theorem groupsFrom_inv (P : Nat → Tmpl → Prop) : ∀ (k₀ : Nat) (tms : List Tmpl)
    (gs : List (Tmpl × List Nat)), (∀ g ∈ gs, ∀ k ∈ g.2, P k g.1) →
    (∀ j (hj : j < tms.length), P (k₀ + j) tms[j]) → ∀ g ∈ groupsFrom k₀ tms gs, ∀ k ∈ g.2, P k g.1
  | _, [], _, hgs, _ => hgs
  | k₀, tm :: tms, gs, hgs, htm => by
    refine groupsFrom_inv P (k₀ + 1) tms _ (fun g hg k hk => ?_) (fun j hj => ?_)
    · rcases addTo_mem k₀ tm gs g hg k hk with ⟨g₀, hg₀, he, hk₀⟩ | ⟨rfl, he⟩
      · exact he ▸ hgs g₀ hg₀ k hk₀
      · have := htm 0 (by simp)
        rw [Nat.add_zero, List.getElem_cons_zero] at this
        rw [he]; exact this
    · have := htm (j + 1) (by simpa using hj)
      rwa [show k₀ + (j + 1) = k₀ + 1 + j by omega] at this

/-- Every instance is a member of a group. -/
theorem groupsFrom_cover : ∀ (k₀ : Nat) (tms : List Tmpl) (gs : List (Tmpl × List Nat)),
    (∀ g₀ ∈ gs, ∀ k ∈ g₀.2, ∃ g ∈ groupsFrom k₀ tms gs, k ∈ g.2) ∧
      ∀ j, j < tms.length → ∃ g ∈ groupsFrom k₀ tms gs, k₀ + j ∈ g.2
  | _, [], _ => ⟨fun g₀ hg₀ _ hk => ⟨g₀, hg₀, hk⟩, fun _ hj => absurd hj (by simp)⟩
  | k₀, tm :: tms, gs => by
    simp only [groupsFrom]
    obtain ⟨hkeep, hnew⟩ := groupsFrom_cover (k₀ + 1) tms (addTo k₀ tm gs)
    refine ⟨fun g₀ hg₀ k hk => ?_, fun j hj => ?_⟩
    · obtain ⟨g, hg, hk'⟩ := addTo_keeps k₀ tm gs g₀ hg₀ k hk
      exact hkeep g hg k hk'
    · cases j with
      | zero =>
        obtain ⟨g, hg, hk⟩ := addTo_new k₀ tm gs
        exact hkeep g hg (k₀ + 0) hk
      | succ j =>
        have := hnew j (by simpa using hj)
        rwa [show k₀ + 1 + j = k₀ + (j + 1) by omega] at this

theorem glayout_mem (lay : Layout) : ∀ (b : Nat) (gs : List (Tmpl × List Nat)) (g : Tmpl × List Nat × Nat),
    g ∈ glayout lay b gs → (g.1, g.2.1) ∈ gs ∧ b ≤ g.2.2
  | _, [], _, h => by cases h
  | b, g₀ :: gs, g, h => by
    simp only [glayout, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨List.mem_cons_self, lay.le_align _ _⟩
    · obtain ⟨h1, h2⟩ := glayout_mem lay _ gs g h
      have := lay.le_align (lay.sz g₀.1) b
      exact ⟨List.mem_cons_of_mem _ h1, by omega⟩

theorem glayout_has (lay : Layout) : ∀ (b : Nat) (gs : List (Tmpl × List Nat)) (g₀ : Tmpl × List Nat),
    g₀ ∈ gs → ∃ b', (g₀.1, g₀.2, b') ∈ glayout lay b gs
  | _, [], _, h => by cases h
  | b, g₁ :: gs, g₀, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, List.mem_cons_self⟩
    · obtain ⟨b', hb'⟩ := glayout_has lay _ gs g₀ h
      exact ⟨b', List.mem_cons_of_mem _ hb'⟩

theorem addTo_keys (k : Nat) (tm : Tmpl) : ∀ (gs : List (Tmpl × List Nat)),
    ∀ g ∈ addTo k tm gs, (∃ g₀ ∈ gs, g₀.1 = g.1) ∨ g.1 = tm
  | [], g, hg => by
    simp only [addTo, List.mem_singleton] at hg
    exact .inr (by rw [hg])
  | g₀ :: gs, g, hg => by
    simp only [addTo] at hg
    split at hg
    · rcases List.mem_cons.1 hg with rfl | hg
      · exact .inl ⟨g₀, List.mem_cons_self, rfl⟩
      · exact .inl ⟨g, List.mem_cons_of_mem _ hg, rfl⟩
    · rcases List.mem_cons.1 hg with rfl | hg
      · exact .inl ⟨g, List.mem_cons_self, rfl⟩
      · rcases addTo_keys k tm gs g hg with ⟨g₁, hg₁, he⟩ | h
        · exact .inl ⟨g₁, List.mem_cons_of_mem _ hg₁, he⟩
        · exact .inr h

theorem addTo_groups (k : Nat) (tm : Tmpl) : ∀ (gs : List (Tmpl × List Nat)),
    (gs.map (·.1)).Nodup → (∀ g ∈ gs, g.2 ≠ []) →
      ((addTo k tm gs).map (·.1)).Nodup ∧ ∀ g ∈ addTo k tm gs, g.2 ≠ []
  | [], _, _ => ⟨by simp [addTo], by simp [addTo]⟩
  | g₀ :: gs, hnd, hne => by
    simp only [addTo]
    split
    · refine ⟨by simpa using hnd, fun g hg => ?_⟩
      rcases List.mem_cons.1 hg with rfl | hg
      · simp
      · exact hne g (List.mem_cons_of_mem _ hg)
    · next hne₀ =>
      rw [List.map_cons, List.nodup_cons] at hnd
      obtain ⟨ih₁, ih₂⟩ := addTo_groups k tm gs hnd.2 fun g hg => hne g (List.mem_cons_of_mem _ hg)
      refine ⟨List.nodup_cons.2 ⟨fun hm => ?_, ih₁⟩, fun g hg => ?_⟩
      · obtain ⟨g, hg, he⟩ := List.mem_map.1 hm
        rcases addTo_keys k tm gs g hg with ⟨g₁, hg₁, he₁⟩ | h
        · exact hnd.1 (List.mem_map.2 ⟨g₁, hg₁, he₁.trans he⟩)
        · exact hne₀ (he.symm.trans h)
      · rcases List.mem_cons.1 hg with rfl | hg
        · exact hne _ List.mem_cons_self
        · exact ih₂ g hg

theorem groupsFrom_groups : ∀ (k₀ : Nat) (tms : List Tmpl) (gs : List (Tmpl × List Nat)),
    (gs.map (·.1)).Nodup → (∀ g ∈ gs, g.2 ≠ []) →
      ((groupsFrom k₀ tms gs).map (·.1)).Nodup ∧ ∀ g ∈ groupsFrom k₀ tms gs, g.2 ≠ []
  | _, [], _, hnd, hne => ⟨hnd, hne⟩
  | k₀, tm :: tms, gs, hnd, hne => by
    obtain ⟨h₁, h₂⟩ := addTo_groups k₀ tm gs hnd hne
    exact groupsFrom_groups (k₀ + 1) tms _ h₁ h₂

theorem glayout_keys (lay : Layout) : ∀ (b : Nat) (gs : List (Tmpl × List Nat)),
    (glayout lay b gs).map (·.1) = gs.map (·.1) ∧ ∀ g ∈ glayout lay b gs, ∃ g₀ ∈ gs, g.2.1 = g₀.2
  | _, [] => ⟨rfl, fun _ h => by cases h⟩
  | b, g₀ :: gs => by
    obtain ⟨h₁, h₂⟩ := glayout_keys lay (lay.align (lay.sz g₀.1) b + g₀.2.length * lay.sz g₀.1) gs
    refine ⟨by simp [glayout, h₁], fun g hg => ?_⟩
    simp only [glayout, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact ⟨g₀, List.mem_cons_self, rfl⟩
    · obtain ⟨g₁, hg₁, he⟩ := h₂ g hg
      exact ⟨g₁, List.mem_cons_of_mem _ hg₁, he⟩

/-- **One group per distinct template, each with an instance.** -/
theorem parts_groups {T : Type} {lib : T → Option Tmpl} {insts : List (Inst T)} {lay : Layout}
    {L : List (Tmpl × List Nat × Nat)} {ss : List Slot} (h : planParts lib insts lay = some (L, ss)) :
    (L.map (·.1)).Nodup ∧ ∀ g ∈ L, g.2.1 ≠ [] := by
  unfold planParts at h
  obtain ⟨L', hL, hp⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨ss', _, he⟩ := Option.map_eq_some_iff.1 hp
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  unfold planLayout at hL
  obtain ⟨tms, _, rfl⟩ := Option.map_eq_some_iff.1 hL
  obtain ⟨hnd, hne⟩ := groupsFrom_groups 0 tms [] (by simp) (by simp)
  obtain ⟨hk, hm⟩ := glayout_keys lay (constPool insts).length (groupsOf tms)
  refine ⟨by rw [hk]; exact hnd, fun g hg => ?_⟩
  obtain ⟨g₀, hg₀, he⟩ := hm g hg
  rw [he]
  exact hne g₀ hg₀

theorem posOf_of_mem {α : Type} [DecidableEq α] (x : α) :
    ∀ (l : List α), x ∈ l → ∃ p, posOf x l = some p
  | [], h => by cases h
  | y :: ys, h => by
    simp only [posOf]
    split
    · exact ⟨0, rfl⟩
    · next hy =>
      rcases List.mem_cons.1 h with rfl | h
      · exact absurd rfl hy
      · obtain ⟨p, hp⟩ := posOf_of_mem x ys h
        exact ⟨p + 1, by simp [hp]⟩

theorem posOf_none {α : Type} [DecidableEq α] {x : α} {l : List α} (h : x ∉ l) : posOf x l = none := by
  cases hp : posOf x l with
  | none => rfl
  | some p =>
    obtain ⟨hl, he⟩ := posOf_spec x l p hp
    exact absurd (he ▸ List.getElem_mem hl) h

theorem baseIn_spec (lay : Layout) (k : Nat) : ∀ (L : List (Tmpl × List Nat × Nat)), (∃ g ∈ L, k ∈ g.2.1) →
    ∃ g ∈ L, ∃ (j : Nat) (hj : j < g.2.1.length), g.2.1[j] = k ∧
      baseIn lay k L = g.2.2 + j * lay.sz g.1
  | [], ⟨_, h, _⟩ => by cases h
  | g :: L, ⟨g', hg', hk⟩ => by
    simp only [baseIn]
    split
    · next j hj =>
      obtain ⟨hl, he⟩ := posOf_spec k _ j hj
      exact ⟨g, List.mem_cons_self, j, hl, he, rfl⟩
    · next hj =>
      rcases List.mem_cons.1 hg' with rfl | hg'
      · obtain ⟨p, hp⟩ := posOf_of_mem k _ hk
        rw [hj] at hp
        cases hp
      · obtain ⟨g₁, hg₁, rest⟩ := baseIn_spec lay k L ⟨g', hg', hk⟩
        exact ⟨g₁, List.mem_cons_of_mem _ hg₁, rest⟩

/-- What the plan's layout and slots satisfy. -/
structure PartsOk {T : Type} (lay : Layout) (lib : T → Option Tmpl) (insts : List (Inst T))
    (L : List (Tmpl × List Nat × Nat)) (ss : List Slot) : Prop where
  len : ss.length = insts.length
  placed : ∀ k (h₁ : k < insts.length) (h₂ : k < ss.length),
    placeOne lib (constPool insts) (baseIn lay k L) ((ss.take k).map Slot.outs) insts[k] = some ss[k]
  member : ∀ g ∈ L, ∀ k ∈ g.2.1, ∃ h : k < ss.length, ss[k].tm = g.1
  cover : ∀ k (_ : k < ss.length), ∃ g ∈ L, ∃ (j : Nat) (hj : j < g.2.1.length), g.2.1[j] = k ∧
    baseIn lay k L = g.2.2 + j * lay.sz g.1
  above : ∀ g ∈ L, (constPool insts).length ≤ g.2.2
  layout : ∃ gs, L = glayout lay (constPool insts).length gs

theorem parts_ok {T : Type} {lib : T → Option Tmpl} {insts : List (Inst T)} {lay : Layout}
    {L : List (Tmpl × List Nat × Nat)} {ss : List Slot} (h : planParts lib insts lay = some (L, ss)) :
    PartsOk lay lib insts L ss := by
  unfold planParts at h
  obtain ⟨L', hL, hp⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨ss', hss, he⟩ := Option.map_eq_some_iff.1 hp
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  unfold planLayout at hL
  obtain ⟨tms, htms, rfl⟩ := Option.map_eq_some_iff.1 hL
  obtain ⟨htl, htlib⟩ := tmplsOf_spec htms
  obtain ⟨hlen, hplace⟩ := place_spec lay lib _ _ insts 0 [] ss' hss
  have hplace' : ∀ k (h₁ : k < insts.length) (h₂ : k < ss'.length),
      placeOne lib (constPool insts) (baseIn lay k (glayout lay (constPool insts).length (groupsOf tms)))
        ((ss'.take k).map Slot.outs) insts[k] = some ss'[k] := fun k h₁ h₂ => by
    simpa using hplace k h₁ h₂
  have hinv := groupsFrom_inv (fun k t => ∃ h : k < tms.length, tms[k] = t) 0 tms []
    (fun _ h => by cases h) (fun j hj => ⟨by simpa using hj, by simp⟩)
  refine ⟨hlen, hplace', fun g hg k hk => ?_, fun k hk => ?_,
    fun g hg => (glayout_mem lay _ _ g hg).2, ⟨_, rfl⟩⟩
  · obtain ⟨hg', _⟩ := glayout_mem lay _ _ g hg
    obtain ⟨hkt, hte⟩ := hinv _ hg' k hk
    have hks : k < ss'.length := by omega
    refine ⟨hks, ?_⟩
    have h1 := (placeOne_spec (hplace' k (by omega) hks)).1
    rw [htlib k (by omega) hkt] at h1
    exact (Option.some.inj h1).symm.trans hte
  · obtain ⟨g₀, hg₀, hk₀⟩ := (groupsFrom_cover 0 tms []).2 k (by omega)
    obtain ⟨b', hb'⟩ := glayout_has lay (constPool insts).length _ g₀ hg₀
    exact baseIn_spec lay k _ ⟨_, hb', by simpa using hk₀⟩

/-! ### Soundness -/

theorem groupBlock_view (lay : Layout) (g : Tmpl × List Nat × Nat) (j : Nat) (w : Nat → Word) {i r : Nat}
    (hi : i < g.1.key.base.numWords) (hr : posOf i g.1.free = some r) :
    (groupBlock lay g).view j w i = w (g.2.2 + r + j * lay.sz g.1) := by
  simp [UniformRowBlock.view, groupBlock, List.getElem?_map, List.getElem?_range hi, hr,
    BlockRef.value]

/-- A word of a pure row is a slot word: below `numWords`, not an input port, and at some rank. -/
theorem pure_word {t : Tmpl} (hreads : ∀ x ∈ keyWords t.key, x < t.key.base.numWords)
    {r : SlabAndRow} (hr : r ∈ t.pureRows) {i : Nat} (hi : i ∈ rowWords r) :
    i < t.key.base.numWords ∧ i ∉ t.ins ∧ ∃ p, posOf i t.free = some p ∧
      ∃ h : p < t.free.length, t.free[p] = i := by
  obtain ⟨hr', hnp⟩ := List.mem_filter.1 hr
  have hlt : i < t.key.base.numWords := hreads i (by
    simp only [keyWords, List.mem_append, List.mem_flatMap]
    exact .inl (.inl (.inr ⟨r, hr', hi⟩)))
  have hni : i ∉ t.ins := by
    intro hin
    simp only [Tmpl.readsPort, Bool.not_eq_true', List.any_eq_false] at hnp
    exact hnp i hi (List.contains_iff_mem.2 hin)
  have hfree : i ∈ t.free := List.mem_filter.2 ⟨List.mem_range.2 hlt, by simpa using hni⟩
  obtain ⟨p, hp⟩ := posOf_of_mem i _ hfree
  obtain ⟨hpl, hpe⟩ := posOf_spec i _ p hp
  exact ⟨hlt, hni, p, hp, hpl, hpe⟩

/-- The word map of a slot sends a slot word to the slot's base plus its rank. -/
theorem slot_free_word {pool : List Word} {b : Nat} {prev : List (List Nat)} {tm : Tmpl}
    {links : List AVal} {pins : List (Nat × Word)} {i p : Nat} (hni : i ∉ tm.ins)
    (hp : posOf i tm.free = some p) : (mkSlot pool b prev tm links pins).ρ i = b + p := by
  simp [mkSlot, slotMap, posOf_none hni, hp]

theorem renForm_of_sub (R : Rels) (ρ : Nat → Nat) (b b' : CallForm) (w : Nat → Word)
    (htag : b'.tag = b.tag) (hpar : b'.params = b.params)
    (hsub : ∀ f ∈ b.families.flatMap (renFamily ρ), f ∈ b'.families) (h : b'.Sat R w) :
    b.Sat R fun i => w (ρ i) := by
  refine (renForm_sat R ρ b w).1 fun f hf r hr => ?_
  have := h f (hsub f hf) r hr
  simpa [renForm, htag, hpar] using this

/-- Instance `k`'s statement holds of `w`, given what the plan's key gives of `w`: the pool's
words, and each of the template's rows, multiplication rows and calls through the slot's word
map. -/
theorem slot_ok {T : Type} (R : Rels) (lib : T → Option Tmpl) (pool : List Word) (ss : List Slot)
    (w : Nat → Word) (k : Nat) (hk : k < ss.length) (i : Inst T) (b : Nat)
    (hp : placeOne lib pool b ((ss.take k).map Slot.outs) i = some ss[k])
    (hpool : ∀ p, p < pool.length → w p = pool.getD p 0)
    (hT : ∀ r ∈ ss[k].tm.key.base.andRows, r.Sat fun x => w (ss[k].ρ x))
    (hM : ∀ r ∈ ss[k].tm.key.base.mulRows, r.Sat fun x => w (ss[k].ρ x))
    (hC : ∀ b ∈ ss[k].tm.key.calls, b.Sat R fun x => w (ss[k].ρ x))
    (hrow : ∀ r ∈ ss[k].rows, r.Sat w) :
    i.Ok (libRel R lib) (fun j q => w (outWord ss j q)) k := by
  generalize hsdef : ss[k] = s at hp hT hM hC hrow
  obtain ⟨htm, hs, hflat, _, hl, hn, hport, _⟩ := placeOne_spec hp
  have hout : ∀ q, outWord ss k q = s.outs.getD q 0 := by
    intro q
    simp [outWord, ← hsdef, List.getElem?_eq_getElem hk]
  have houts : s.outs = s.tm.outPorts.map s.ρ := by rw [hs]; rfl
  have hrows : s.rows = i.pins.map (fun pn => eqConst (s.outs.getD pn.1 0) pn.2) := by
    rw [hs]; rfl
  simp only [flatKey, Bool.and_eq_true, List.isEmpty_iff] at hflat
  obtain ⟨⟨hblk, _⟩, hreads⟩ := hflat
  refine ⟨⟨s.tm, htm, ?_⟩, ?_⟩
  · have hins : s.tm.ins.map (fun x => w (s.ρ x)) =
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
          rw [hpool _ hlt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
          simpa [AVal.eval] using hc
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
    refine ⟨fun x => w (s.ρ x), ⟨⟨?_, ?_, ?_, hM, ?_⟩, hC⟩⟩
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
      exact hT r (by simpa [SlabCircuit.allAndRows, hblk] using hr)
    · intro rd hrd
      simp [SlabCircuit.allShoutReads, hblk, hreads] at hrd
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
theorem planKey_sat {T : Type} {lay : Layout} (R : Rels) (lib : T → Option Tmpl) (insts : List (Inst T))
    (K : Key) (w : Nat → Word) (h : planKey lib insts lay = some K) (hs : K.Sat R [] w) :
    ∀ k (hk : k < insts.length), (insts[k]).Ok (libRel R lib) (planOuts lay lib insts w) k := by
  unfold planKey at h
  obtain ⟨⟨L, ss⟩, hpp, rfl⟩ := Option.map_eq_some_iff.1 h
  have P := parts_ok hpp
  have hW : planOuts lay lib insts w = fun j q => w (outWord ss j q) := by
    funext j q
    simp [planOuts, hpp]
  rw [hW]
  obtain ⟨⟨_, _, hand, hmul, _⟩, hcalls⟩ := hs
  have hflat : ∀ r ∈ poolRows (constPool insts) ++
      ss.flatMap (fun s => s.tm.portRows.map (renRow s.ρ) ++ s.rows), r.Sat w :=
    fun r hr => hand r (List.mem_append_right _ hr)
  have hblock : ∀ g ∈ L, ∀ r ∈ (groupBlock lay g).unrollAnd, r.Sat w := fun g hg r hr =>
    hand r (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, List.mem_map.2 ⟨g, hg, rfl⟩, hr⟩))
  intro k hk
  have hk' : k < ss.length := P.len ▸ hk
  have hpl := P.placed k hk hk'
  obtain ⟨_, hs, _, hreads, -⟩ := placeOne_spec hpl
  have hsm : ss[k] ∈ ss := List.getElem_mem hk'
  obtain ⟨g, hg, j, hj, hgj, hbase⟩ := P.cover k hk'
  obtain ⟨_, hgt⟩ := P.member g hg k (hgj ▸ List.getElem_mem hj)
  refine slot_ok R lib _ ss w k hk' _ _ hpl ?_ ?_ ?_ ?_ ?_
  · intro p hp
    have := hflat _ (List.mem_append_left _ (List.mem_map.2 ⟨p, List.mem_range.2 hp, rfl⟩))
    exact (eqConst_sat _ _ _).1 this
  · intro r hr
    by_cases hpr : ss[k].tm.readsPort r = true
    · exact (renRow_sat _ r w).1 (hflat _ (List.mem_append_right _ (List.mem_flatMap.2
        ⟨ss[k], hsm, List.mem_append_left _ (List.mem_map.2 ⟨r, List.mem_filter.2 ⟨hr, hpr⟩, rfl⟩)⟩)))
    · have hpure : r ∈ ss[k].tm.pureRows := List.mem_filter.2 ⟨hr, by simpa using hpr⟩
      have hpure' : r ∈ g.1.pureRows := hgt ▸ hpure
      have hin := hblock g hg _ (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj,
        List.mem_map.2 ⟨r, hpure', rfl⟩⟩)
      rw [Dsig.Compiler.SlabGadgets.UniformRowBlock.instAnd_sat] at hin
      refine (row_sat_congr fun x hx => ?_).1 hin
      obtain ⟨hlt, hni, p, hp, -⟩ := pure_word hreads hpure hx
      have hlt' : x < g.1.key.base.numWords := hgt ▸ hlt
      have hp' : posOf x g.1.free = some p := hgt ▸ hp
      rw [groupBlock_view lay g j w hlt' hp', hs, slot_free_word hni hp, hbase]
      congr 1
      omega
  · intro r hr
    exact (renMul_sat _ r w).1 (hmul _ (List.mem_flatMap.2 ⟨ss[k], hsm, List.mem_map.2 ⟨r, hr, rfl⟩⟩))
  · intro b hb
    have hb' : b ∈ g.1.key.calls := hgt ▸ hb
    refine renForm_of_sub R _ b { b with families := g.2.1.flatMap fun k =>
        match ss[k]? with
        | some s => b.families.flatMap (renFamily s.ρ)
        | none => [] } w rfl rfl (fun f hf => ?_)
      (hcalls _ (List.mem_flatMap.2 ⟨g, hg, List.mem_map.2 ⟨b, hb', rfl⟩⟩))
    exact List.mem_flatMap.2 ⟨k, hgj ▸ List.getElem_mem hj, by
      simpa [List.getElem?_eq_getElem hk'] using hf⟩
  · intro r hr
    exact hflat _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨ss[k], hsm, List.mem_append_right _ hr⟩))

theorem planKey_pub {T : Type} {lib : T → Option Tmpl} {insts : List (Inst T)} {K : Key} {lay : Layout}
    (h : planKey lib insts lay = some K) : K.base.pubIoWords = [] := by
  unfold planKey at h
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h
  rfl

/-! ### Completeness -/

/-- The groups' words from each instance's template witness: slot word `r` of a group's `j`-th
instance `k` holds `wk k (free[r])`. -/
def groupWit (lay : Layout) (wk : Nat → Nat → Word) : List (Tmpl × List Nat × Nat) → Nat → Word
  | [], _ => 0
  | g :: L, x =>
    if g.2.2 ≤ x ∧ x < g.2.2 + g.2.1.length * lay.sz g.1 then
      wk (g.2.1.getD ((x - g.2.2) / lay.sz g.1) 0)
        (g.1.free.getD ((x - g.2.2) % lay.sz g.1) 0)
    else groupWit lay wk L x

theorem groupWit_at (lay : Layout) (wk : Nat → Nat → Word) : ∀ (b : Nat) (gs : List (Tmpl × List Nat)),
    ∀ g ∈ glayout lay b gs, ∀ j (hj : j < g.2.1.length) r (hr : r < g.1.free.length),
      groupWit lay wk (glayout lay b gs) (g.2.2 + j * lay.sz g.1 + r) = wk g.2.1[j] g.1.free[r]
  | _, [], _, h, _, _, _, _ => by cases h
  | b, g₀ :: gs, g, hg, j, hj, r, hr => by
    simp only [glayout, List.mem_cons] at hg
    simp only [glayout, groupWit]
    rcases hg with rfl | hg
    · dsimp only at hj hr ⊢
      have hrs : r < lay.sz g₀.1 := Nat.lt_of_lt_of_le hr (lay.free_le _)
      generalize lay.sz g₀.1 = s at hrs ⊢
      generalize lay.align s b = a
      have hlt : j * s + r < g₀.2.length * s := by
        have : (j + 1) * s ≤ g₀.2.length * s := Nat.mul_le_mul_right _ hj
        rw [Nat.succ_mul] at this
        omega
      have hpos : 0 < s := by omega
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega⟩)]
      have hd : a + j * s + r - a = r + j * s := by omega
      rw [hd, Nat.add_mul_div_right _ _ hpos, Nat.add_mul_mod_self_right, Nat.div_eq_of_lt hrs,
        Nat.mod_eq_of_lt hrs, Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some, Option.getD_some]
    · have hge := (glayout_mem lay _ gs g hg).2
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
      exact groupWit_at lay wk _ gs g hg j hj r hr

/-- The plan's witness built from each instance's template witness: the pool's constants, then
each group's slots. -/
def planWit (lay : Layout) (pool : List Word) (L : List (Tmpl × List Nat × Nat)) (wk : Nat → Nat → Word)
    (x : Nat) : Word :=
  if x < pool.length then pool.getD x 0 else groupWit lay wk L x

theorem planWit_slot {lay : Layout} {pool : List Word} {L : List (Tmpl × List Nat × Nat)}
    {wk : Nat → Nat → Word}
    (hL : ∃ gs, L = glayout lay pool.length gs) {g : Tmpl × List Nat × Nat} (hg : g ∈ L) {j r : Nat}
    (hj : j < g.2.1.length) (hr : r < g.1.free.length) :
    planWit lay pool L wk (g.2.2 + j * lay.sz g.1 + r) = wk g.2.1[j] g.1.free[r] := by
  obtain ⟨gs, rfl⟩ := hL
  have := (glayout_mem lay _ gs g hg).2
  unfold planWit
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  exact groupWit_at lay wk _ gs g hg j hj r hr

/-- A template's witness on (linked inputs ++ outputs) holds the linked values on its input
ports and the outputs on its output ports. -/
theorem tmpl_pub {R : Rels} {tm : Tmpl} {ins : List Word} {outs : Nat → Word} {v : Nat → Word}
    (hs : tm.key.Sat R (ins ++ (List.range (tm.key.base.pubIoWords.length - tm.nin)).map outs) v)
    (hl : ins.length = tm.nin) :
    tm.ins.map v = ins ∧
      tm.outPorts.map v = (List.range (tm.key.base.pubIoWords.length - tm.nin)).map outs := by
  obtain ⟨⟨hlen, hpub, -⟩, -⟩ := hs
  have hall : tm.key.base.pubIoWords.map v =
      ins ++ (List.range (tm.key.base.pubIoWords.length - tm.nin)).map outs := by
    apply List.ext_getElem
    · simpa using hlen.symm
    · intro m h₁ h₂
      simp only [List.getElem_map]
      exact hpub m h₂ (by simpa using h₁)
  exact ⟨by rw [Tmpl.ins, List.map_take, hall, List.take_left' hl],
    by rw [Tmpl.outPorts, List.map_drop, hall, List.drop_left' hl]⟩

theorem mem_keyWords_pub {k : Key} {x : Nat} (h : x ∈ k.base.pubIoWords) : x ∈ keyWords k := by
  simp only [keyWords, List.mem_append]
  exact .inl (.inl (.inl h))

/-- **Each template word's value through the word map is the instance's own witness's.** A slot
word holds it by `planWit`'s definition; an input port is renamed onto a pool word, which holds
the constant the template witness holds on the port, or onto an earlier instance's output word,
which holds that output (by induction over the instances). -/
theorem slot_wit {T : Type} {lay : Layout} {lib : T → Option Tmpl} {insts : List (Inst T)}
    {L : List (Tmpl × List Nat × Nat)} {ss : List Slot} (P : PartsOk lay lib insts L ss)
    (R : Rels) (W : Outs) (wk : Nat → Nat → Word)
    (hw : ∀ k (h₁ : k < insts.length) (h₂ : k < ss.length), ss[k].tm.key.Sat R
      ((insts[k]).links.map (AVal.eval W) ++
        (List.range (ss[k].tm.key.base.pubIoWords.length - ss[k].tm.nin)).map (W k)) (wk k)) :
    ∀ N k (hk : k < ss.length), k < N → ∀ x, x < ss[k].tm.key.base.numWords →
      planWit lay (constPool insts) L wk (ss[k].ρ x) = wk k x
  | 0, _, _, hN, _, _ => absurd hN (Nat.not_lt_zero _)
  | N + 1, k, hk, hN, x, hx => by
    have hk' : k < insts.length := P.len ▸ hk
    obtain ⟨_, hs, _, _, hl, hn, hport, _⟩ := placeOne_spec (P.placed k hk' hk)
    have hpubk := tmpl_pub (hw k hk' hk) (by simp [hl])
    cases hpx : posOf x ss[k].tm.ins with
    | some p =>
      obtain ⟨hp1, hip⟩ := posOf_spec x _ p hpx
      have hpl : p < (insts[k]).links.length := by
        have : p < ss[k].tm.ins.length := hp1
        simp only [Tmpl.ins, List.length_take] at this
        omega
      have hz : p < (ss[k].tm.ins.zip (insts[k]).links).length := by
        rw [List.length_zip]; exact Nat.lt_min.2 ⟨hp1, hpl⟩
      have hmem := List.getElem_mem hz
      rw [List.getElem_zip] at hmem
      have hok := hport _ hmem
      simp only [hip] at hok
      have hval : wk k x = AVal.eval W ((insts[k]).links[p]) := by
        have := congrArg (·[p]?) hpubk.1
        simp only [List.getElem?_map, List.getElem?_eq_getElem hp1, List.getElem?_eq_getElem hpl,
          Option.map_some, Option.some.injEq, hip] at this
        exact this
      rw [hval]
      generalize ss[k].ρ x = y at hok ⊢
      generalize (insts[k]).links[p] = l at hok
      cases l with
      | const c =>
        obtain ⟨hlt, hc⟩ := posOf_spec c _ y hok
        simp [planWit, hlt, List.getD_eq_getElem?_getD, hc, AVal.eval]
      | out j q =>
        obtain ⟨o, ho, hoq⟩ := Option.bind_eq_some_iff.1 hok
        simp only [List.getElem?_map, List.getElem?_take, Option.map_eq_some_iff] at ho
        split at ho
        · next hjk =>
          obtain ⟨t, ht, rfl⟩ := ho
          have hj : j < ss.length := by omega
          rw [List.getElem?_eq_getElem hj, Option.some.injEq] at ht
          subst ht
          have hj' : j < insts.length := P.len ▸ hj
          obtain ⟨_, hsj, _, hreadsj, hlj, _, _, _⟩ := placeOne_spec (P.placed j hj' hj)
          have houtsj : ss[j].outs = ss[j].tm.outPorts.map ss[j].ρ := by rw [hsj]; rfl
          have hpubj := tmpl_pub (hw j hj' hj) (by simp [hlj])
          rw [houtsj, List.getElem?_map, Option.map_eq_some_iff] at hoq
          obtain ⟨z, hz, rfl⟩ := hoq
          obtain ⟨hzq, hzeq⟩ := List.getElem?_eq_some_iff.1 hz
          subst hzeq
          have hzlt : ss[j].tm.outPorts[q] < ss[j].tm.key.base.numWords :=
            hreadsj _ (mem_keyWords_pub (List.mem_of_mem_drop (List.getElem_mem hzq)))
          rw [slot_wit P R W wk hw N j hj (by omega) _ hzlt]
          have := congrArg (·[q]?) hpubj.2
          simp only [List.getElem?_map, List.getElem?_eq_getElem hzq, Option.map_some,
            List.getElem?_range (by simpa [Tmpl.outPorts] using hzq), Option.some.injEq] at this
          simpa [AVal.eval] using this
        · simp at ho
    | none =>
      have hni : x ∉ ss[k].tm.ins := fun h => by
        obtain ⟨p, hp⟩ := posOf_of_mem x _ h
        rw [hpx] at hp
        cases hp
      have hfree : x ∈ ss[k].tm.free := List.mem_filter.2 ⟨List.mem_range.2 hx, by simpa using hni⟩
      obtain ⟨r, hr⟩ := posOf_of_mem x _ hfree
      obtain ⟨hrl, hrx⟩ := posOf_spec x _ r hr
      obtain ⟨g, hg, j, hj, hgj, hbase⟩ := P.cover k hk
      obtain ⟨_, hgt⟩ := P.member g hg k (hgj ▸ List.getElem_mem hj)
      rw [hs, slot_free_word hni hr, hbase]
      have hrl' : r < g.1.free.length := hgt ▸ hrl
      rw [planWit_slot P.layout hg hj hrl']
      have hfx : g.1.free[r] = x := by
        have : ∀ (t : Tmpl), t = ss[k].tm → ∀ h : r < t.free.length, t.free[r] = x := by
          rintro t rfl h; exact hrx
        exact this g.1 hgt.symm hrl'
      simp only [hgj, hfx]

/-- **Every plan whose instances can hold has a witness of its key.** For every library and every
list of instances: if `planKey` gives a key and every instance holds of some outputs `W` (its
template proved of its linked inputs and its outputs, and its pins), then a witness of the key
exists, and the outputs `planOuts` reads in it are `W` on every output the instance's template
has. The witness is `planWit` of the instances' template witnesses. What makes this hold is
checked by the receiver's computation of the key, not assumed: slots are disjoint by
construction, and a template that reads a word at or past its `numWords` (`readsIn`) gets no
plan key. Who discharges the hypotheses: `h` is the prover's computation of the key; `hok` the
prover's instance witnesses. -/
theorem planKey_complete {T : Type} {lay : Layout} (R : Rels) (lib : T → Option Tmpl) (insts : List (Inst T))
    (K : Key) (h : planKey lib insts lay = some K) (W : Outs)
    (hok : ∀ k (hk : k < insts.length), (insts[k]).Ok (libRel R lib) W k) :
    ∃ w, K.Sat R [] w ∧ ∀ k (hk : k < insts.length) (tm : Tmpl), lib (insts[k]).tmpl = some tm →
      ∀ q, q < tm.key.base.pubIoWords.length - tm.nin → planOuts lay lib insts w k q = W k q := by
  unfold planKey at h
  obtain ⟨⟨L, ss⟩, hpp, rfl⟩ := Option.map_eq_some_iff.1 h
  have P := parts_ok hpp
  have hlen := P.len
  have hlib : ∀ k (h₁ : k < insts.length) (h₂ : k < ss.length),
      lib (insts[k]).tmpl = some ss[k].tm := fun k h₁ h₂ => (placeOne_spec (P.placed k h₁ h₂)).1
  have hex : ∀ k (h₂ : k < ss.length), ∃ v, ss[k].tm.key.Sat R
      ((insts[k]'(hlen ▸ h₂)).links.map (AVal.eval W) ++
        (List.range (ss[k].tm.key.base.pubIoWords.length - ss[k].tm.nin)).map (W k)) v := by
    intro k h₂
    obtain ⟨⟨tm, htm, v, hv⟩, _⟩ := hok k (hlen ▸ h₂)
    rw [hlib k _ h₂] at htm
    cases htm
    exact ⟨v, hv⟩
  let wk : Nat → Nat → Word := fun k =>
    if h₂ : k < ss.length then Classical.choose (hex k h₂) else fun _ => 0
  have hwk : ∀ k (h₁ : k < insts.length) (h₂ : k < ss.length), ss[k].tm.key.Sat R
      ((insts[k]).links.map (AVal.eval W) ++
        (List.range (ss[k].tm.key.base.pubIoWords.length - ss[k].tm.nin)).map (W k)) (wk k) := by
    intro k h₁ h₂
    simp only [wk, h₂, ↓reduceDIte]
    exact Classical.choose_spec (hex k h₂)
  have hC : ∀ k (hk : k < ss.length) x, x < ss[k].tm.key.base.numWords →
      planWit lay (constPool insts) L wk (ss[k].ρ x) = wk k x := fun k hk x hx =>
    slot_wit P R W wk hwk (k + 1) k hk (Nat.lt_succ_self k) x hx
  have hfacts : ∀ k (hk : k < ss.length),
      (∀ x ∈ keyWords ss[k].tm.key, x < ss[k].tm.key.base.numWords) ∧
      ss[k].outs = ss[k].tm.outPorts.map ss[k].ρ ∧
      ss[k].rows = (insts[k]'(hlen ▸ hk)).pins.map (fun pn => eqConst (ss[k].outs.getD pn.1 0) pn.2) ∧
      (∀ pn ∈ (insts[k]'(hlen ▸ hk)).pins, pn.1 < ss[k].tm.key.base.pubIoWords.length - ss[k].tm.nin) := by
    intro k hk
    obtain ⟨_, hs, _, hreads, _, _, _, hpin⟩ := placeOne_spec (P.placed k (hlen ▸ hk) hk)
    exact ⟨hreads, by rw [hs]; rfl, by rw [hs]; rfl, hpin⟩
  have hout : ∀ k (hk : k < ss.length) q, q < ss[k].tm.key.base.pubIoWords.length - ss[k].tm.nin →
      planWit lay (constPool insts) L wk (ss[k].outs.getD q 0) = W k q := by
    intro k hk q hq
    obtain ⟨hreads, houts, -, -⟩ := hfacts k hk
    have hk' : k < insts.length := hlen ▸ hk
    have hpub := tmpl_pub (hwk k hk' hk) (by simp [(placeOne_spec (P.placed k hk' hk)).2.2.2.2.1])
    have hq' : q < ss[k].tm.outPorts.length := by simpa [Tmpl.outPorts] using hq
    rw [houts, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hq',
      Option.map_some, Option.getD_some,
      hC k hk _ (hreads _ (mem_keyWords_pub (List.mem_of_mem_drop (List.getElem_mem hq'))))]
    have := congrArg (·[q]?) hpub.2
    simp only [List.getElem?_map, List.getElem?_eq_getElem hq', Option.map_some,
      List.getElem?_range hq, Option.some.injEq] at this
    exact this
  refine ⟨planWit lay (constPool insts) L wk,
    ⟨⟨by simp [keyOf], fun m hm => absurd hm (by simp), ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro r hr
    simp only [keyOf, SlabCircuit.allAndRows] at hr
    rcases List.mem_append.1 hr with hb | hr'
    · obtain ⟨bk, hbk, hrb⟩ := List.mem_flatMap.1 hb
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hbk
      obtain ⟨j, hj, hrj⟩ := List.mem_flatMap.1 hrb
      obtain ⟨row, hrow, rfl⟩ := List.mem_map.1 hrj
      have hj' : j < g.2.1.length := List.mem_range.1 hj
      rw [Dsig.Compiler.SlabGadgets.UniformRowBlock.instAnd_sat]
      obtain ⟨hk2, hgt⟩ := P.member g hg _ (List.getElem_mem hj')
      have hk1 : g.2.1[j] < insts.length := hlen ▸ hk2
      obtain ⟨hreads, -, -, -⟩ := hfacts _ hk2
      have hrow' : row ∈ ss[g.2.1[j]].tm.pureRows := hgt ▸ hrow
      have hsat := (hwk _ hk1 hk2).1.2.2.1 row (by
        simp only [SlabCircuit.allAndRows]
        exact List.mem_append_right _ (List.mem_filter.1 hrow').1)
      refine (row_sat_congr fun x hx => ?_).2 hsat
      obtain ⟨hlt, -, p, hp, hpl, hpe⟩ := pure_word hreads hrow' hx
      have hlt' : x < g.1.key.base.numWords := hgt ▸ hlt
      have hp' : posOf x g.1.free = some p := hgt ▸ hp
      have hpl' : p < g.1.free.length := hgt ▸ hpl
      rw [groupBlock_view lay g j _ hlt' hp', show g.2.2 + p + j * lay.sz g.1 =
        g.2.2 + j * lay.sz g.1 + p by omega, planWit_slot P.layout hg hj' hpl']
      have hfx : g.1.free[p] = x := by
        have : ∀ (t : Tmpl), t = ss[g.2.1[j]].tm → ∀ h : p < t.free.length, t.free[p] = x := by
          rintro t rfl h; exact hpe
        exact this g.1 hgt.symm hpl'
      rw [hfx]
    · rcases List.mem_append.1 hr' with hp | hsr
      · obtain ⟨p, hpr, rfl⟩ := List.mem_map.1 hp
        rw [eqConst_sat]
        simp [planWit, List.mem_range.1 hpr]
      · obtain ⟨s, hsm, hrs⟩ := List.mem_flatMap.1 hsr
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hsm
        have hk' : k < insts.length := hlen ▸ hk
        obtain ⟨hreads, -, hrows, hpin⟩ := hfacts k hk
        rcases List.mem_append.1 hrs with ht | hpr
        · obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 ht
          rw [renRow_sat]
          have hr0' := (List.mem_filter.1 hr0).1
          have hblk := (hwk k hk' hk).1.2.2.1 r0 (by
            simp only [SlabCircuit.allAndRows]
            exact List.mem_append_right _ hr0')
          refine (row_sat_congr fun x hx => ?_).2 hblk
          refine hC k hk x (hreads x ?_)
          simp only [keyWords, List.mem_append, List.mem_flatMap]
          exact .inl (.inl (.inr ⟨r0, hr0', hx⟩))
        · rw [hrows] at hpr
          obtain ⟨pn, hpn, rfl⟩ := List.mem_map.1 hpr
          rw [eqConst_sat, hout k hk pn.1 (hpin pn hpn)]
          exact (hok k hk').2 pn hpn
  · intro r hr
    obtain ⟨s, hsm, hrs⟩ := List.mem_flatMap.1 hr
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hsm
    have hk' : k < insts.length := hlen ▸ hk
    obtain ⟨hreads, -, -, -⟩ := hfacts k hk
    obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 hrs
    rw [renMul_sat]
    refine (mul_sat_congr fun x hx => ?_).2 ((hwk k hk' hk).1.2.2.2.1 r0 hr0)
    refine hC k hk x (hreads x ?_)
    simp only [keyWords, List.mem_append, List.mem_flatMap]
    exact .inl (.inr ⟨r0, hr0, hx⟩)
  · intro rd hrd
    exfalso
    simp only [keyOf, SlabCircuit.allShoutReads, List.mem_append, List.mem_flatMap,
      List.mem_map] at hrd
    rcases hrd with ⟨_, ⟨g, _, rfl⟩, hm⟩ | hm
    · simp [UniformRowBlock.unrollReads, groupBlock] at hm
    · cases hm
  · intro bf hbf
    obtain ⟨g, hg, hbs⟩ := List.mem_flatMap.1 hbf
    obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 hbs
    intro f hf r hr
    obtain ⟨k, hkm, hf'⟩ := List.mem_flatMap.1 hf
    obtain ⟨hk, hgt⟩ := P.member g hg k hkm
    have hk' : k < insts.length := hlen ▸ hk
    rw [List.getElem?_eq_getElem hk] at hf'
    obtain ⟨hreads, -, -, -⟩ := hfacts k hk
    have hb0' : b0 ∈ ss[k].tm.key.calls := hgt ▸ hb0
    have hcall : b0.Sat R fun x => planWit lay (constPool insts) L wk (ss[k].ρ x) := by
      intro f0 hf0 r0 hr0
      have hcall := (hwk k hk' hk).2 b0 hb0' f0 hf0 r0 hr0
      have hcong : ∀ l : List Nat, (∀ x ∈ l, x ∈ keyWords ss[k].tm.key) →
          l.map (fun i => planWit lay (constPool insts) L wk (ss[k].ρ i)) = l.map (wk k) :=
        fun l hl => List.map_congr_left fun x hx => hC k hk x (hreads x (hl x hx))
      have hin : ∀ x ∈ f0.inWords r0 ++ f0.outWords r0, x ∈ keyWords ss[k].tm.key := by
        intro x hx
        simp only [keyWords, List.mem_append, List.mem_flatMap, List.mem_range]
        exact .inr ⟨b0, hb0', f0, hf0, r0, hr0, List.mem_append.1 hx⟩
      rw [hcong _ fun x hx => hin x (List.mem_append_left _ hx),
        hcong _ fun x hx => hin x (List.mem_append_right _ hx)]
      exact hcall
    exact (renForm_sat R ss[k].ρ b0 _).2 hcall f hf' r hr
  · intro k hk tm htm q hq
    have hk2 : k < ss.length := hlen ▸ hk
    rw [hlib k hk hk2, Option.some.injEq] at htm
    subst htm
    simp only [planOuts, hpp, outWord, List.getElem?_eq_getElem hk2]
    exact hout k hk2 q hq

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
    (trans : ∀ s₁ s₂ s₃, Leads s₁ s₂ → Leads s₂ s₃ → Leads s₁ s₃) (lay : Layout := .exact) :
    Canon R (I.A × List tier.Region) where
  spec := fun c _ => ∀ s, (∀ W, I.Desc c.1 W s) →
    ∃ a' insts W s', tier.expand c.1 0 c.2 = some (a', insts) ∧ Leads s s' ∧ I.Desc a' W s' ∧
      ∀ k (hk : k < insts.length), (insts[k]).Ok (libRel R lib) W k
  key := fun c => (tier.expand c.1 0 c.2).bind fun r => planKey lib r.2 lay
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
      (planOuts lay lib insts w) s (fun j hj => by simpa using hok j hj) (hs _)
    exact ⟨a', insts, planOuts lay lib insts w, s', hex, hlead, hd, hok⟩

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
    {T : Type} {lib : T → Option Tmpl} {tier : Tier Leads I T (libRel R lib)} {lay : Layout}
    (refl : ∀ s, Leads s s) (trans : ∀ s₁ s₂ s₃, Leads s₁ s₂ → Leads s₂ s₃ → Leads s₁ s₃)
    {Proof Pt Val : Type} {Bad : Prop} {wiring : Key → Pt → Val}
    {point : List Word → Proof → Pt} {check : List Word → Proof → Val → Prop}
    (sound : ∀ k pub π, check pub π (wiring k (point pub π)) → Bad ∨ k.proves R pub)
    {weight : I.A × List tier.Region → Pt → Option Val}
    (hw : ∀ c x v, weight c x = some v →
      ∃ K, ((tier.expand c.1 0 c.2).bind fun r => planKey lib r.2 lay) = some K ∧ wiring K x = v)
    {c : I.A × List tier.Region} {pub : List Word} {π : Proof} {v : Val}
    (hval : weight c (point pub π) = some v) (hcheck : check pub π v) :
    Bad ∨ ∀ s, (∀ W, I.Desc c.1 W s) →
      ∃ a' insts W s', tier.expand c.1 0 c.2 = some (a', insts) ∧ Leads s s' ∧ I.Desc a' W s' ∧
        ∀ k (hk : k < insts.length), (insts[k]).Ok (libRel R lib) W k :=
  planned_child (C := planCanon R I lib tier refl trans lay) sound hw hval hcheck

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

def key : Key := (planKey libSum insts).getD default

/-- The XOR-`c` template proves `x` to `x ^^^ c`. -/
theorem xorTmpl_rel_of (R : Rels) (c x : Word) (outs : Nat → Word) (h : outs 0 = x ^^^ c) :
    (xorTmpl c).rel R [x] outs := by
  refine ⟨fun i => if i = 0 then x else x ^^^ c, ⟨⟨by simp [xorTmpl], ?_, ?_, ?_, ?_⟩, ?_⟩⟩
  · intro k hk hkw
    match k, hkw with
    | 0, _ => rfl
    | 1, _ => simp [xorTmpl, h]
  · intro r hr
    simp only [xorTmpl, SlabCircuit.allAndRows, List.flatMap_nil, List.nil_append,
      List.mem_singleton] at hr
    subst hr
    simp only [SlabAndRow.eqLin, SlabAndRow.Sat, SlabLin.eval, SlabLin.zero, SlabLin.xor,
      SlabLin.word, SlabLin.const, List.foldl_cons, List.foldl_nil, List.cons_append,
      List.nil_append, SlabShiftOp.eval, BitVec.and_self, BitVec.zero_xor]
    simp only [Nat.one_ne_zero, ite_false, ite_true]
    rw [BitVec.xor_eq_zero_iff, BitVec.xor_comm c, BitVec.xor_assoc, BitVec.xor_self,
      BitVec.xor_zero]
  · intro r hr
    simp [xorTmpl] at hr
  · intro rd hr
    simp [xorTmpl, SlabCircuit.allShoutReads] at hr
  · intro b hb
    simp [xorTmpl] at hb

/-- The run's words from 7: the outputs of instances 0, 1 and 2. -/
def outs3 : Outs := fun k _ => [7 ^^^ c₁, 7 ^^^ c₁ ^^^ c₂, 7 ^^^ c₁ ^^^ c₂ ^^^ c₁].getD k 0

/-- The plan has a key; `planKey_complete` turns the instances' own witnesses into a witness of
it whose outputs are the run's words; and the rewriting's specification of the code follows
from a proof under the key. -/
example (R : Rels) : ∃ w, key.Sat R [] w ∧ planOuts .exact libSum insts w 2 0 = 7 ^^^ c₁ ^^^ c₂ ^^^ c₁ ∧
    (canon R).spec code [] := by
  have hkey : planKey libSum insts = some key := by decide
  have hok : ∀ k (hk : k < insts.length), (insts[k]).Ok (libRel R libSum) outs3 k := by
    intro k hk
    match k, hk with
    | 0, _ => exact ⟨⟨xorTmpl c₁, rfl, xorTmpl_rel_of R _ _ _ (by decide)⟩, fun _ hp => by
        simp [insts] at hp⟩
    | 1, _ => exact ⟨⟨xorTmpl c₂, rfl, xorTmpl_rel_of R _ _ _ (by decide)⟩, fun _ hp => by
        simp [insts] at hp⟩
    | 2, _ => exact ⟨⟨xorTmpl c₁, rfl, xorTmpl_rel_of R _ _ _ (by decide)⟩, fun _ hp => by
        simp [insts] at hp⟩
  obtain ⟨w, hw, hout⟩ := planKey_complete R libSum insts key hkey outs3 hok
  refine ⟨w, hw, hout 2 (by decide) (xorTmpl c₁) rfl 0 (by decide), ?_⟩
  refine (canon R).sound code key ?_ [] ⟨w, hw⟩
  show ((tierSum R).expand code.1 0 code.2).bind (fun r => planKey libSum r.2) = some key
  rw [show (tierSum R).expand code.1 0 code.2 = some (.out 2 0, insts) from rfl]
  exact hkey

/-- A key of AND rows only, no public words, each row holding of `w`, as one check. -/
def rowsOnly (k : Key) (w : Nat → Word) : Bool :=
  k.base.pubIoWords.isEmpty && k.base.mulRows.isEmpty && k.base.allShoutReads.isEmpty &&
    k.calls.isEmpty &&
    k.base.allAndRows.all fun r => decide ((r.a.eval w &&& r.b.eval w) ^^^ r.c.eval w = 0#64)

/-- The words are the pool's constant 7, then the `c₁` group's slots (instances 0 and 2, words 1
and 2), then the `c₂` group's (instance 1, word 3). The run satisfies the key's rows on them, and a
witness whose word 3 is not word 1 XOR `c₂` (instance 1 does not step) does not. -/
example : rowsOnly key (fun i => [7, 7 ^^^ c₁, 7 ^^^ c₁ ^^^ c₂ ^^^ c₁, 7 ^^^ c₁ ^^^ c₂].getD i 0) = true ∧
    rowsOnly key (fun i => [7, 7 ^^^ c₁, 7 ^^^ c₁ ^^^ c₂ ^^^ c₁, 0].getD i 0) = false := by decide

/-- The key has the pool's row and the three instances' rows (each reads its input port, so it is
written per instance) and nothing else, and four words: a linked input is the earlier output's
word or the pool word itself, with no row copying it and no word left for it in its slot. The two
groups' blocks hold no rows. -/
example : key.base.andRows.length = 4 ∧ key.base.numWords = 4 := by decide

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
  Dsig.Compiler.SlabPlan.planKey_complete Dsig.Compiler.SlabPlan.slot_wit
  Dsig.Compiler.SlabPlan.parts_groups
  Dsig.Compiler.SlabPlan.planCanon Dsig.Compiler.SlabPlan.plan_received
  Dsig.Compiler.SlabPlan.Small.xorTmpl_rel Dsig.Compiler.SlabPlan.Small.xorTmpl_rel_of
  Dsig.Compiler.SlabPlan.Small.tierSum Dsig.Compiler.SlabPlan.Small.canon
