import Dsig.Compiler.SlabKey
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Compiler.SlabPlan` — the whole proof's key as a function of code and plan

(module statement: written with Part 4.)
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

/-- One instance placed in the plan: its template, the map from the template's words to the
plan's, the plan words of its outputs, and the rows the plan adds for it (constant inputs and
pins). -/
structure Slot where
  tm : Tmpl
  ρ : Nat → Nat
  outs : List Nat
  rows : List SlabAndRow

/-- The plan word a link names, from the output words of the earlier instances (`none` for a
constant, or for an output no earlier instance has). -/
def linkTarget (prev : List (List Nat)) : AVal → Option Nat
  | .const _ => none
  | .out j q => (prev[j]?).bind (·[q]?)

/-- A linked input port sits on the word its link names. -/
def portOk (ρ : Nat → Nat) (prev : List (List Nat)) (port : Nat) : AVal → Bool
  | .const _ => true
  | .out j q =>
    match (prev[j]?).bind (·[q]?) with
    | some x => ρ port == x
    | none => false

/-- The word map of an instance whose slot starts at `base`: an input port linked to an earlier
output is that output's word; every other word `i` is `base + i`. -/
def slotMap (base : Nat) (ins : List Nat) (al : List (Option Nat)) (i : Nat) : Nat :=
  match (ins.zip al).find? (fun pa => pa.1 == i && pa.2.isSome) with
  | some (_, some x) => x
  | _ => base + i

/-- One row `word = c` per input port linked to a constant. -/
def linkRows (ρ : Nat → Nat) (ins : List Nat) (links : List AVal) : List SlabAndRow :=
  (ins.zip links).flatMap fun pl =>
    match pl.2 with
    | .const c => [eqConst (ρ pl.1) c]
    | .out _ _ => []

/-- Place one instance at `base`, after instances whose outputs are `prev`. `none` when its
template is missing or not flat, its link count is not the template's input count, a link names
an instance that is not earlier or an output it does not have, or a pin names an output it does
not have. -/
def placeOne {T : Type} (lib : T → Option Tmpl) (base : Nat) (prev : List (List Nat)) (i : Inst T) :
    Option Slot :=
  match lib i.tmpl with
  | none => none
  | some tm =>
    if flatKey tm.key && i.links.length == tm.nin && decide (tm.nin ≤ tm.key.base.pubIoWords.length) &&
        ((tm.key.base.pubIoWords.take tm.nin).zip i.links).all (fun pl =>
          portOk (slotMap base (tm.key.base.pubIoWords.take tm.nin) (i.links.map (linkTarget prev)))
            prev pl.1 pl.2) &&
        i.pins.all (fun pn => decide (pn.1 < tm.key.base.pubIoWords.length - tm.nin))
    then
      let ρ := slotMap base (tm.key.base.pubIoWords.take tm.nin) (i.links.map (linkTarget prev))
      let outs := (tm.key.base.pubIoWords.drop tm.nin).map ρ
      some ⟨tm, ρ, outs, linkRows ρ (tm.key.base.pubIoWords.take tm.nin) i.links ++
        i.pins.map fun pn => eqConst (outs.getD pn.1 0) pn.2⟩
    else none

/-- Place every instance, each slot after the previous one's. -/
def place {T : Type} (lib : T → Option Tmpl) : Nat → List (List Nat) → List (Inst T) → Option (List Slot)
  | _, _, [] => some []
  | base, prev, i :: rest =>
    match placeOne lib base prev i with
    | none => none
    | some s =>
      match place lib (base + s.tm.key.base.numWords) (prev ++ [s.outs]) rest with
      | none => none
      | some ss => some (s :: ss)

/-- The key of placed instances: every template's rows, multiplication rows and calls through its
word map, and the rows of constant inputs and pins. No public words. -/
def slotsKey (ss : List Slot) : Key :=
  ⟨{ numWords := (ss.map fun s => s.tm.key.base.numWords).sum
     pubIoWords := []
     andRows := ss.flatMap fun s => s.tm.key.base.andRows.map (renRow s.ρ) ++ s.rows
     mulRows := ss.flatMap fun s => s.tm.key.base.mulRows.map (renMul s.ρ) },
   ss.flatMap fun s => s.tm.key.calls.map (renForm s.ρ)⟩

/-- **The plan's one key.** A function of the template library and the instances alone. -/
def planKey {T : Type} (lib : T → Option Tmpl) (insts : List (Inst T)) : Option Key :=
  (place lib 0 [] insts).map slotsKey

/-- The plan word of output `q` of instance `k`. -/
def outWord (ss : List Slot) (k q : Nat) : Nat :=
  match ss[k]? with
  | some s => s.outs.getD q 0
  | none => 0

/-- Every instance's output words, read in a witness of the plan's key. -/
def planOuts {T : Type} (lib : T → Option Tmpl) (insts : List (Inst T)) (w : Nat → Word) : Outs :=
  fun k q =>
    match place lib 0 [] insts with
    | some ss => w (outWord ss k q)
    | none => 0

theorem placeOne_spec {T : Type} {lib : T → Option Tmpl} {base : Nat} {prev : List (List Nat)}
    {i : Inst T} {s : Slot} (h : placeOne lib base prev i = some s) :
    lib i.tmpl = some s.tm ∧ flatKey s.tm.key = true ∧ i.links.length = s.tm.nin ∧
      s.tm.nin ≤ s.tm.key.base.pubIoWords.length ∧
      s.outs = (s.tm.key.base.pubIoWords.drop s.tm.nin).map s.ρ ∧
      (∀ pl ∈ (s.tm.key.base.pubIoWords.take s.tm.nin).zip i.links,
        portOk s.ρ prev pl.1 pl.2 = true) ∧
      s.rows = linkRows s.ρ (s.tm.key.base.pubIoWords.take s.tm.nin) i.links ++
        i.pins.map (fun pn => eqConst (s.outs.getD pn.1 0) pn.2) := by
  unfold placeOne at h
  split at h
  · cases h
  · next tm htm =>
    split at h
    · next hc =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hc
      obtain ⟨⟨⟨⟨hf, hl⟩, hn⟩, hp⟩, _⟩ := hc
      cases h
      exact ⟨htm, hf, hl, hn, rfl, hp, rfl⟩
    · cases h

theorem place_spec {T : Type} (lib : T → Option Tmpl) :
    ∀ (insts : List (Inst T)) (base : Nat) (prev : List (List Nat)) (ss : List Slot),
      place lib base prev insts = some ss → ss.length = insts.length ∧
        ∀ k (h₁ : k < insts.length) (h₂ : k < ss.length),
          ∃ b, placeOne lib b (prev ++ (ss.take k).map Slot.outs) insts[k] = some ss[k]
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
        obtain ⟨hlen, hall⟩ := place_spec lib rest _ _ ss' hss
        refine ⟨by simp [hlen], fun k h₁ h₂ => ?_⟩
        cases k with
        | zero => exact ⟨base, by simpa using hs⟩
        | succ k =>
          obtain ⟨b, hb⟩ := hall k (by simpa using h₁) (by simpa using h₂)
          exact ⟨b, by simpa using hb⟩

/-- Instance `k`'s statement holds of the plan's witness, given the plan's key holds of it. -/
theorem slot_ok {T : Type} (R : Rels) (lib : T → Option Tmpl) (ss : List Slot) (w : Nat → Word)
    (hK : (slotsKey ss).Sat R [] w) (k : Nat) (hk : k < ss.length) (i : Inst T) (b : Nat)
    (hp : placeOne lib b ((ss.take k).map Slot.outs) i = some ss[k]) :
    i.Ok (libRel R lib) (fun j q => w (outWord ss j q)) k := by
  generalize hsdef : ss[k] = s at hp
  obtain ⟨htm, hflat, hl, hn, houts, hport, hrows⟩ := placeOne_spec hp
  obtain ⟨⟨_, _, hand, hmul, _⟩, hcalls⟩ := hK
  have hsmem : s ∈ ss := hsdef ▸ List.getElem_mem hk
  have hrow : ∀ r ∈ s.rows, r.Sat w := fun r hr =>
    hand r (by
      simp only [slotsKey, SlabCircuit.allAndRows, List.flatMap_nil, List.nil_append]
      exact List.mem_flatMap.2 ⟨s, hsmem, List.mem_append_right _ hr⟩)
  have hout : ∀ q, outWord ss k q = s.outs.getD q 0 := by
    intro q
    simp [outWord, ← hsdef, List.getElem?_eq_getElem hk]
  simp only [flatKey, Bool.and_eq_true, List.isEmpty_iff] at hflat
  obtain ⟨⟨hblk, _⟩, hreads⟩ := hflat
  refine ⟨⟨s.tm, htm, ?_⟩, ?_⟩
  · -- the template's witness is `w` through the word map
    have hins : (s.tm.key.base.pubIoWords.take s.tm.nin).map (fun x => w (s.ρ x)) =
        i.links.map (AVal.eval fun j q => w (outWord ss j q)) := by
      apply List.ext_getElem
      · simp [hl, Nat.min_eq_left hn]
      · intro p h₁ h₂
        simp only [List.getElem_map]
        have hp1 : p < (s.tm.key.base.pubIoWords.take s.tm.nin).length := by simpa using h₁
        have hp2 : p < i.links.length := by simpa using h₂
        have hz : p < ((s.tm.key.base.pubIoWords.take s.tm.nin).zip i.links).length := by
          rw [List.length_zip]; exact Nat.lt_min.2 ⟨hp1, hp2⟩
        have hmem := List.getElem_mem hz
        rw [List.getElem_zip] at hmem
        have hok := hport _ hmem
        generalize hlp : i.links[p] = l at hok hmem
        cases l with
        | const c =>
          have := hrow (eqConst (s.ρ (s.tm.key.base.pubIoWords.take s.tm.nin)[p]) c) (by
            rw [hrows]
            refine List.mem_append_left _ (List.mem_flatMap.2 ⟨_, hmem, ?_⟩)
            simp)
          exact (eqConst_sat _ _ _).1 this
        | out j q =>
          simp only [portOk] at hok
          split at hok
          · next x hx =>
            have hx' : s.ρ (s.tm.key.base.pubIoWords.take s.tm.nin)[p] = x := by simpa using hok
            obtain ⟨o, ho, hoq⟩ := Option.bind_eq_some_iff.1 hx
            simp only [List.getElem?_map, List.getElem?_take, Option.map_eq_some_iff] at ho
            split at ho
            · next hjk =>
              obtain ⟨t, ht, rfl⟩ := ho
              simp only [AVal.eval, outWord, ht, hx']
              simp [List.getD_eq_getElem?_getD, hoq]
            · simp at ho
          · cases hok
    have houts' : (s.tm.key.base.pubIoWords.drop s.tm.nin).map (fun x => w (s.ρ x)) =
        (List.range (s.tm.key.base.pubIoWords.length - s.tm.nin)).map fun q => w (outWord ss k q) := by
      apply List.ext_getElem
      · simp
      · intro q h₁ h₂
        simp only [List.getElem_map, List.getElem_range, hout, houts]
        have hq : q < ((s.tm.key.base.pubIoWords.drop s.tm.nin).map s.ρ).length := by simpa using h₁
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq]
        simp
    refine ⟨fun x => w (s.ρ x), ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩⟩
    · simp [hl]
      omega
    · intro m hm hmw
      have hpub : (i.links.map (AVal.eval fun j q => w (outWord ss j q)) ++
          (List.range (s.tm.key.base.pubIoWords.length - s.tm.nin)).map fun q => w (outWord ss k q)) =
          s.tm.key.base.pubIoWords.map fun x => w (s.ρ x) := by
        rw [← hins, ← houts', ← List.map_append, List.take_append_drop]
      have key : ∀ (L : List Word), L = s.tm.key.base.pubIoWords.map (fun x => w (s.ρ x)) →
          ∀ (m : Nat) (hm : m < L.length) (hmw : m < s.tm.key.base.pubIoWords.length),
            w (s.ρ s.tm.key.base.pubIoWords[m]) = L[m] := by
        rintro L rfl m hm hmw
        simp
      exact key _ hpub m hm hmw
    · intro r hr
      have hr' : r ∈ s.tm.key.base.andRows := by simpa [SlabCircuit.allAndRows, hblk] using hr
      exact (renRow_sat s.ρ r w).1 (hand _ (by
        simp only [slotsKey, SlabCircuit.allAndRows, List.flatMap_nil, List.nil_append]
        exact List.mem_flatMap.2 ⟨s, hsmem, List.mem_append_left _ (List.mem_map.2 ⟨r, hr', rfl⟩)⟩))
    · intro r hr
      exact (renMul_sat s.ρ r w).1 (hmul _ (List.mem_flatMap.2 ⟨s, hsmem, List.mem_map.2 ⟨r, hr, rfl⟩⟩))
    · intro rd hrd
      simp [SlabCircuit.allShoutReads, hblk, hreads] at hrd
    · intro bf hbf
      exact (renForm_sat R s.ρ bf w).1 (hcalls _ (List.mem_flatMap.2 ⟨s, hsmem, List.mem_map.2 ⟨bf, hbf, rfl⟩⟩))
  · intro pn hpn
    have := hrow (eqConst (s.outs.getD pn.1 0) pn.2) (by
      rw [hrows]
      exact List.mem_append_right _ (List.mem_map.2 ⟨pn, hpn, rfl⟩))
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
  obtain ⟨hlen, hall⟩ := place_spec lib insts 0 [] ss hss
  intro k hk
  obtain ⟨b, hb⟩ := hall k hk (hlen ▸ hk)
  exact slot_ok R lib ss w hs k (hlen ▸ hk) _ b (by simpa using hb)

end Dsig.Compiler.SlabPlan

#assert_std_axioms Dsig.Compiler.SlabPlan.Tier.plan_run Dsig.Compiler.SlabPlan.Tier.sum
  Dsig.Compiler.SlabPlan.renForm_sat Dsig.Compiler.SlabPlan.eqConst_sat Dsig.Compiler.SlabPlan.planKey_sat
