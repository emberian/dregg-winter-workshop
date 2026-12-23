import Dsig.Compiler.SlabPlanWeight
import Dsig.Verifier.StructSum
import Dsig.Tactics.StdAxioms
import Std.Data.HashMap

/-!
# `Dsig.Compiler.SlabPlanC` — the plan's key, computed with arrays and hash maps

`SlabPlan.planKey` is written for its proofs: lists, membership tests and positions found by
scanning. On a plan of tens of thousands of instances that is quadratic in several places.
This module computes the same key in time linear in the plan (plus each distinct template's
size once), and proves it equal: `planKeyC_eq : planKeyC lib insts = planKey lib insts`. Every
theorem about `planKey` (`planKey_sat`, `planKey_complete`, `planCanon`, `plan_received_words`,
`planKey_evalCount`) is then a theorem about what runs.

* **The constant pool** (`poolC`): an array of the constants in order of first use and a hash map
  from a constant to its index, so a link to a constant costs one lookup.
* **The grouping** (`GSt`): a hash map from template id to group, consulted per instance; the
  library is called once per distinct id, and a hash map from template to group, consulted once
  per distinct id, merges ids that name one template (the specification groups by template).
  Each instance's group and its rank in the group are recorded as it is added.
* **The layout** (`mkInfos`): one record per group with its first word, the layout's offset and
  stride of each slot rank (`GInfo.slot`), its slot words, its input
  ports, a table from template word to input port or slot rank (`slotTbl`), the template's
  checks, its port-reading rows and its output ports, computed once per group. Rank `r` of a
  group's `j`-th instance is the table's offset of `r` plus `j` times its stride.
* **The placement** (`placeC`): each instance's word map reads the table and its links' targets
  (hash map for constants, array for earlier outputs), and its rows are appended to arrays.
* **The key** (`keyOfC`): pool rows by one pass, each group's block from the table, each
  group's calls by array lookups.

The hash on templates (`Hashable Tmpl`, derived) affects speed only: a hash map is correct for
any hash, and equality of templates is decided structurally.

**Template ids.** `planKey_map`: renaming the instances' template ids by any function, with the
library read through it, gives the same key, because the specification groups by template and
not by id. So a receiver's plan names templates by small ids (`T = Nat`, an index into a table of
templates the claim carries, `lib := fun t => table[t]?`), costing one hash of a number per
instance and one library call and one template hash per table entry, while a lane states its tier
over its own ids (`Prog 64` for RISC-V) and the two plans have one key.

**Measured** (`slab-plan-bench`, `PlanBench.lean`): on a census-shaped plan of 87,282 instances of
7,970 templates the compiled key takes 0.37 s on one core (the specification takes 2.7 s already at
8,192 instances and grows quadratically); on the fib guest's shape (8,108 instances, 2 templates)
12 ms against 20.9 s. The compiled time is spent building the key's
per-instance rows, which it must return.
-/

namespace Dsig.Compiler.SlabPlanC

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabCall
open Dsig.Compiler.SlabKey (Word Key CallForm)
open Dsig.Compiler.SlabPlan

abbrev Slot := Dsig.Compiler.SlabPlan.Slot

set_option autoImplicit false

deriving instance Hashable for SlabShiftOp, SlabLin, SlabAndRow, SlabMul64Row, ShoutTableSource
deriving instance Hashable for ShoutTableDecl, ShoutReadRow, BlockRef, UniformRowBlock, SlabCircuit
deriving instance Hashable for Family, CallForm, Key, Tmpl

/-! ## Positions -/

theorem posOf_append {α : Type} [DecidableEq α] (x : α) : ∀ (l₁ l₂ : List α),
    posOf x (l₁ ++ l₂) = (posOf x l₁).or ((posOf x l₂).map (· + l₁.length))
  | [], l₂ => by simp [posOf]
  | y :: ys, l₂ => by
    simp only [List.cons_append, posOf]
    split
    · rfl
    · rw [posOf_append x ys l₂]
      cases posOf x ys <;> simp [Option.map_map, Function.comp_def, Nat.add_assoc]

theorem posOf_single {α : Type} [DecidableEq α] (x d : α) :
    posOf x [d] = if d = x then some 0 else none := by
  simp only [posOf]
  split <;> rfl

theorem posOf_mem {α : Type} [DecidableEq α] {x : α} {l : List α} {p : Nat} (h : posOf x l = some p) :
    x ∈ l := by
  obtain ⟨hl, he⟩ := posOf_spec x l p h
  exact he ▸ List.getElem_mem hl

theorem posOf_eq_none {α : Type} [DecidableEq α] {x : α} {l : List α} : posOf x l = none ↔ x ∉ l := by
  constructor
  · intro h hm
    obtain ⟨p, hp⟩ := posOf_of_mem x l hm
    rw [h] at hp
    cases hp
  · exact posOf_none

/-- In a strictly increasing list, the element at index `r` is found at `r`. -/
theorem posOf_sorted : ∀ (l : List Nat) (r k : Nat), l.Pairwise (· < ·) → l[r]? = some k →
    posOf k l = some r
  | [], _, _, _, h => by simp at h
  | y :: ys, 0, k, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [posOf]
  | y :: ys, r + 1, k, hs, h => by
    simp only [List.getElem?_cons_succ] at h
    rw [List.pairwise_cons] at hs
    have hk : y < k := hs.1 k (List.mem_of_getElem? h)
    simp only [posOf, show y ≠ k by omega, ite_false, posOf_sorted ys r k hs.2 h, Option.map_some]

/-! ## The constant pool -/

/-- The constants in order of first use, and each one's index. -/
structure Pool where
  arr : Array Word
  idx : Std.HashMap Word Nat

/-- The specification's step of `constPool`. -/
def poolStep (acc : List Word) : AVal → List Word
  | .const c => if c ∈ acc then acc else acc ++ [c]
  | .out _ _ => acc

theorem constPool_eq {T : Type} (insts : List (Inst T)) :
    constPool insts = insts.foldl (fun acc i => i.links.foldl poolStep acc) [] := by
  unfold constPool
  congr

def Pool.add (p : Pool) (l : AVal) : Pool :=
  match l with
  | .const c =>
    match p with
    | ⟨arr, idx⟩ =>
      match idx[c]? with
      | some _ => ⟨arr, idx⟩
      | none => ⟨arr.push c, idx.insert c arr.size⟩
  | .out _ _ => p

/-- The index map finds each constant at its first position. -/
def Pool.Inv (p : Pool) : Prop := ∀ c, p.idx[c]? = posOf c p.arr.toList

theorem Pool.add_spec (p : Pool) (hp : p.Inv) (l : AVal) :
    (p.add l).Inv ∧ (p.add l).arr.toList = poolStep p.arr.toList l := by
  rcases p with ⟨arr, idx⟩
  cases l with
  | out j q => exact ⟨hp, rfl⟩
  | const c =>
    simp only [Pool.add]
    have hc := hp c
    simp only at hc
    split
    · next n hn =>
      rw [hn] at hc
      exact ⟨hp, by simp [poolStep, posOf_mem hc.symm]⟩
    · next hn =>
      rw [hn] at hc
      have hnm : c ∉ arr.toList := posOf_eq_none.1 hc.symm
      refine ⟨fun c' => ?_, by simp [poolStep, hnm]⟩
      simp only [Std.HashMap.getElem?_insert, beq_iff_eq, Array.toList_push, posOf_append,
        posOf_single]
      by_cases he : c = c'
      · subst he
        simp [← hc]
      · simp [he, hp c']

/-- **The constant pool, by hash map.** -/
def poolC {T : Type} (insts : List (Inst T)) : Pool :=
  insts.foldl (fun p i => i.links.foldl Pool.add p) ⟨#[], {}⟩

theorem foldl_add (ls : List AVal) : ∀ (p : Pool), p.Inv →
    (ls.foldl Pool.add p).Inv ∧ (ls.foldl Pool.add p).arr.toList = ls.foldl poolStep p.arr.toList := by
  induction ls with
  | nil => exact fun p hp => ⟨hp, rfl⟩
  | cons l ls ih =>
    intro p hp
    obtain ⟨h1, h2⟩ := p.add_spec hp l
    obtain ⟨h3, h4⟩ := ih _ h1
    exact ⟨h3, by simp only [List.foldl_cons]; rw [h4, h2]⟩

theorem poolC_spec {T : Type} (insts : List (Inst T)) :
    (poolC insts).Inv ∧ (poolC insts).arr.toList = constPool insts := by
  rw [constPool_eq]
  unfold poolC
  suffices h : ∀ (p : Pool), p.Inv → (insts.foldl (fun p i => i.links.foldl Pool.add p) p).Inv ∧
      (insts.foldl (fun p i => i.links.foldl Pool.add p) p).arr.toList =
        insts.foldl (fun acc i => i.links.foldl poolStep acc) p.arr.toList from
    h _ (fun c => by simp [posOf])
  induction insts with
  | nil => exact fun p hp => ⟨hp, rfl⟩
  | cons i rest ih =>
    intro p hp
    obtain ⟨h1, h2⟩ := foldl_add i.links p hp
    obtain ⟨h3, h4⟩ := ih _ h1
    exact ⟨h3, by simp only [List.foldl_cons]; rw [h4, h2]⟩

/-! ## The grouping -/

theorem addTo_eq (k : Nat) (tm : Tmpl) : ∀ gs : List (Tmpl × List Nat),
    addTo k tm gs = match posOf tm (gs.map (·.1)) with
      | some g => gs.modify g (fun x => (x.1, x.2 ++ [k]))
      | none => gs ++ [(tm, [k])]
  | [] => rfl
  | g :: gs => by
    simp only [addTo, List.map_cons, posOf]
    by_cases h : g.1 = tm
    · simp [h]
    · simp only [h, ite_false]
      rw [addTo_eq k tm gs]
      cases posOf tm (gs.map (·.1)) <;> simp

theorem groupsFrom_append : ∀ (k₀ : Nat) (a b : List Tmpl) (gs : List (Tmpl × List Nat)),
    groupsFrom k₀ (a ++ b) gs = groupsFrom (k₀ + a.length) b (groupsFrom k₀ a gs)
  | k₀, [], b, gs => by simp [groupsFrom]
  | k₀, t :: a, b, gs => by
    simp only [List.cons_append, groupsFrom]
    rw [groupsFrom_append]
    simp [Nat.add_assoc, Nat.add_comm 1]

theorem map_modify {α β : Type} (φ : α → β) (f : α → α) (f' : β → β) (hf : ∀ a, φ (f a) = f' (φ a))
    (l : List α) (g : Nat) : (l.modify g f).map φ = (l.map φ).modify g f' := by
  apply List.ext_getElem?
  intro j
  simp only [List.getElem?_map, List.getElem?_modify]
  cases l[j]? <;> by_cases h : g = j <;> simp [h, hf]

theorem mem_modify {α : Type} (f : α → α) : ∀ (l : List α) (g : Nat) (x : α), x ∈ l.modify g f →
    ∃ y ∈ l, x = y ∨ x = f y
  | [], _, _, h => by simp at h
  | a :: l, 0, x, h => by
    simp only [List.modify_zero_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨a, List.mem_cons_self, .inr rfl⟩
    · exact ⟨x, List.mem_cons_of_mem _ h, .inl rfl⟩
  | a :: l, g + 1, x, h => by
    simp only [List.modify_succ_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨x, List.mem_cons_self, .inl rfl⟩
    · obtain ⟨y, hy, he⟩ := mem_modify f l g x h
      exact ⟨y, List.mem_cons_of_mem _ hy, he⟩

/-- The groups as the specification lists them. -/
def view (grp : Array (Tmpl × Array Nat)) : List (Tmpl × List Nat) :=
  grp.toList.map fun g => (g.1, g.2.toList)

theorem view_keys (grp : Array (Tmpl × Array Nat)) :
    (view grp).map (·.1) = grp.toList.map (·.1) := by
  simp [view, Function.comp_def]

/-- The instances' templates as `tmplsOf` gives them when none is missing. -/
def tmsOf {T : Type} (lib : T → Option Tmpl) (l : List (Inst T)) : List Tmpl :=
  l.map fun i => (lib i.tmpl).getD default

/-- The grouping as instances are added: the group of each template id seen, the group of each
template seen, each group's template and members, and each instance's group and rank. -/
structure GSt (T : Type) [BEq T] [Hashable T] where
  byT : Std.HashMap T Nat
  byTm : Std.HashMap Tmpl Nat
  grp : Array (Tmpl × Array Nat)
  gid : Array Nat
  rank : Array Nat

section Group

variable {T : Type} [BEq T] [Hashable T]

def GSt.empty : GSt T := ⟨{}, {}, #[], #[], #[]⟩

/-- Add the next instance to group `g`. -/
def GSt.join (byT : Std.HashMap T Nat) (byTm : Std.HashMap Tmpl Nat) (grp : Array (Tmpl × Array Nat))
    (gid rank : Array Nat) (g : Nat) : GSt T :=
  let r := (grp[g]?.map (·.2.size)).getD 0
  ⟨byT, byTm, grp.modify g (fun x => (x.1, x.2.push gid.size)), gid.push g, rank.push r⟩

/-- Add instance `i`: its id's group if the id was seen, else its template's group if the
template was seen (one library call), else a new group. `none` when the library has no template
for the id. -/
def GSt.step (lib : T → Option Tmpl) (st : GSt T) (i : Inst T) : Option (GSt T) :=
  match st with
  | ⟨byT, byTm, grp, gid, rank⟩ =>
    match byT[i.tmpl]? with
    | some g => some (GSt.join byT byTm grp gid rank g)
    | none =>
      match lib i.tmpl with
      | none => none
      | some tm =>
        match byTm[tm]? with
        | some g => some (GSt.join (byT.insert i.tmpl g) byTm grp gid rank g)
        | none =>
          some ⟨byT.insert i.tmpl grp.size, byTm.insert tm grp.size, grp.push (tm, #[gid.size]),
            gid.push grp.size, rank.push 0⟩

/-- What the grouping state is after the instances `pre`. -/
structure GSt.Inv (lib : T → Option Tmpl) (st : GSt T) (pre : List (Inst T)) : Prop where
  all : ∀ i ∈ pre, (lib i.tmpl).isSome
  view : view st.grp = groupsOf (tmsOf lib pre)
  byTm : ∀ tm, st.byTm[tm]? = posOf tm (st.grp.toList.map (·.1))
  byT : ∀ t g, st.byT[t]? = some g → ∃ tm, lib t = some tm ∧ posOf tm (st.grp.toList.map (·.1)) = some g
  gidSize : st.gid.size = pre.length
  rankSize : st.rank.size = pre.length
  pos : ∀ j (hj : j < pre.length), ∃ g r, st.gid[j]? = some g ∧ st.rank[j]? = some r ∧
    (st.grp[g]?).map (·.1) = lib (pre[j]).tmpl ∧ (st.grp[g]?).bind (·.2[r]?) = some j
  sorted : ∀ x ∈ st.grp.toList, x.2.toList.Pairwise (· < ·) ∧ ∀ m ∈ x.2.toList, m < pre.length

theorem GSt.empty_inv (lib : T → Option Tmpl) : (GSt.empty : GSt T).Inv lib [] where
  all := by simp
  view := rfl
  byTm := by simp [GSt.empty, posOf]
  byT := by simp [GSt.empty]
  gidSize := rfl
  rankSize := rfl
  pos := by simp
  sorted := by simp [GSt.empty]

theorem groupsOf_snoc {T : Type} (lib : T → Option Tmpl) (pre : List (Inst T)) (i : Inst T) :
    groupsOf (tmsOf lib (pre ++ [i])) =
      addTo pre.length ((lib i.tmpl).getD default) (groupsOf (tmsOf lib pre)) := by
  simp only [groupsOf, tmsOf, List.map_append, List.map_cons, List.map_nil]
  rw [groupsFrom_append]
  simp [groupsFrom]

theorem posOf_get {tm : Tmpl} {l : List (Tmpl × Array Nat)} {g : Nat}
    (h : posOf tm (l.map (·.1)) = some g) : (l[g]?).map (·.1) = some tm := by
  obtain ⟨hl, he⟩ := posOf_spec tm _ g h
  rw [List.length_map] at hl
  simp only [List.getElem_map] at he
  simp [List.getElem?_eq_getElem hl, he]

theorem GSt.join_inv [LawfulBEq T] {lib : T → Option Tmpl} {byT byT' : Std.HashMap T Nat}
    {byTm : Std.HashMap Tmpl Nat} {grp : Array (Tmpl × Array Nat)} {gid rank : Array Nat}
    {pre : List (Inst T)} {i : Inst T} {tm : Tmpl} {g : Nat}
    (hI : (GSt.mk byT byTm grp gid rank).Inv lib pre) (hlib : lib i.tmpl = some tm)
    (hg : posOf tm (grp.toList.map (·.1)) = some g)
    (hT : ∀ t g', byT'[t]? = some g' → ∃ tm, lib t = some tm ∧ posOf tm (grp.toList.map (·.1)) = some g') :
    (GSt.join byT' byTm grp gid rank g).Inv lib (pre ++ [i]) := by
  have hn : gid.size = pre.length := hI.gidSize
  have hkeys : (grp.modify g (fun x => (x.1, x.2.push gid.size))).toList.map (·.1) =
      grp.toList.map (·.1) := by
    rw [Array.toList_modify, map_modify (fun x : Tmpl × Array Nat => x.1)
      (fun x => (x.1, x.2.push gid.size)) id (fun _ => rfl)]
    simp
  have hget := posOf_get hg
  rw [Array.getElem?_toList] at hget
  obtain ⟨x, hx, hx1⟩ : ∃ x, grp[g]? = some x ∧ x.1 = tm := by
    cases h : grp[g]? with
    | none => rw [h] at hget; cases hget
    | some x => rw [h] at hget; exact ⟨x, rfl, Option.some.inj hget⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rcases List.mem_append.1 hj with hj | hj
    · exact hI.all j hj
    · simp only [List.mem_singleton] at hj; subst hj; simp [hlib]
  · simp only [GSt.join]
    rw [groupsOf_snoc, ← hI.view, hlib, Option.getD_some, addTo_eq, view_keys, hg]
    simp only [view, Array.toList_modify]
    rw [map_modify _ _ (fun x => (x.1, x.2 ++ [gid.size])) (fun _ => by simp), hn]
  · intro tm'
    simp only [GSt.join]
    rw [hkeys]
    exact hI.byTm tm'
  · intro t g' h
    simp only [GSt.join] at h ⊢
    rw [hkeys]
    exact hT t g' h
  · simp [GSt.join, hn]
  · simp [GSt.join, hI.rankSize]
  · intro j hj
    simp only [GSt.join]
    by_cases hjn : j < pre.length
    · obtain ⟨g', r, h1, h2, h3, h4⟩ := hI.pos j hjn
      refine ⟨g', r, ?_, ?_, ?_, ?_⟩
      · have : j ≠ gid.size := by omega
        simp [Array.getElem?_push, this, h1]
      · have : j ≠ rank.size := by have := hI.rankSize; simp only at this; omega
        simp [Array.getElem?_push, this, h2]
      · rw [Array.getElem?_modify, List.getElem_append_left hjn]
        split <;> simp_all
      · rw [Array.getElem?_modify]
        split
        · next he =>
          subst he
          rw [hx] at h4 ⊢
          simp only [Option.bind_some, Option.map_some] at h4 ⊢
          have hr : r ≠ x.2.size := by
            intro hr
            rw [hr] at h4
            simp at h4
          simpa [Array.getElem?_push, hr] using h4
        · exact h4
    · have hjn' : j = pre.length := by simp at hj; omega
      subst hjn'
      refine ⟨g, x.2.size, ?_, ?_, ?_, ?_⟩
      · rw [Array.getElem?_push, ← hn]; simp
      · have := hI.rankSize
        simp only at this
        rw [Array.getElem?_push, ← this]; simp [hx]
      · simp [Array.getElem?_modify, hx, hx1, hlib]
      · simp [Array.getElem?_modify, hx, hn]
  · intro y hy
    simp only [GSt.join, Array.toList_modify] at hy
    obtain ⟨z, hz, he | he⟩ := mem_modify _ _ _ _ hy
    · subst he
      obtain ⟨h1, h2⟩ := hI.sorted y hz
      exact ⟨h1, fun m hm => by have := h2 m hm; simp; omega⟩
    · subst he
      obtain ⟨h1, h2⟩ := hI.sorted z hz
      refine ⟨?_, fun m hm => ?_⟩
      · simp only [Array.toList_push]
        rw [List.pairwise_append]
        exact ⟨h1, by simp, fun a ha b hb => by simp at hb; subst hb; rw [hn]; exact h2 a ha⟩
      · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hm
        rcases hm with hm | rfl
        · have := h2 m hm; simp; omega
        · simp [hn]

theorem GSt.fresh_inv [LawfulBEq T] {lib : T → Option Tmpl} {byT : Std.HashMap T Nat}
    {byTm : Std.HashMap Tmpl Nat} {grp : Array (Tmpl × Array Nat)} {gid rank : Array Nat}
    {pre : List (Inst T)} {i : Inst T} {tm : Tmpl}
    (hI : (GSt.mk byT byTm grp gid rank).Inv lib pre) (hlib : lib i.tmpl = some tm)
    (hpos : posOf tm (grp.toList.map (·.1)) = none) :
    (GSt.mk (byT.insert i.tmpl grp.size) (byTm.insert tm grp.size) (grp.push (tm, #[gid.size]))
      (gid.push grp.size) (rank.push 0)).Inv lib (pre ++ [i]) := by
  have hn : gid.size = pre.length := hI.gidSize
  have hr : rank.size = pre.length := hI.rankSize
  have hkeys : (grp.push (tm, #[gid.size])).toList.map (·.1) = grp.toList.map (·.1) ++ [tm] := by
    simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rcases List.mem_append.1 hj with hj | hj
    · exact hI.all j hj
    · simp only [List.mem_singleton] at hj; subst hj; simp [hlib]
  · show view (grp.push (tm, #[gid.size])) = _
    rw [groupsOf_snoc, ← hI.view, hlib, Option.getD_some, addTo_eq, view_keys, hpos]
    simp [view, hn]
  · intro tm'
    show (byTm.insert tm grp.size)[tm']? = _
    rw [hkeys, Std.HashMap.getElem?_insert, posOf_append, posOf_single]
    by_cases he : tm = tm'
    · subst he
      simp [hpos]
    · have := hI.byTm tm'
      simp only at this
      simp [he, this]
  · intro t g' h
    simp only at h ⊢
    rw [hkeys]
    rw [Std.HashMap.getElem?_insert] at h
    split at h
    · next he =>
      cases h
      have := eq_of_beq he
      subst this
      exact ⟨tm, hlib, by simp [posOf_append, hpos, posOf_single]⟩
    · obtain ⟨tm', h1, h2⟩ := hI.byT t g' h
      exact ⟨tm', h1, by simp [posOf_append, h2]⟩
  · simp [hn]
  · simp [hr]
  · intro j hj
    by_cases hjn : j < pre.length
    · obtain ⟨g', r, h1, h2, h3, h4⟩ := hI.pos j hjn
      simp only at h1 h2 h3 h4
      have hsome := hI.all _ (List.getElem_mem hjn)
      have hg' : g' ≠ grp.size := by
        intro he
        subst he
        rw [← h3] at hsome
        simp at hsome
      refine ⟨g', r, ?_, ?_, ?_, ?_⟩
      · have : j ≠ gid.size := by omega
        simp [Array.getElem?_push, this, h1]
      · have : j ≠ rank.size := by omega
        simp [Array.getElem?_push, this, h2]
      · rw [Array.getElem?_push, ite_eq_right hg', List.getElem_append_left hjn]
        exact h3
      · rw [Array.getElem?_push, ite_eq_right hg']
        exact h4
    · have hjn' : j = pre.length := by simp at hj; omega
      subst hjn'
      refine ⟨grp.size, 0, ?_, ?_, ?_, ?_⟩
      · rw [Array.getElem?_push, ← hn]; simp
      · rw [Array.getElem?_push, ← hr]; simp
      · simp [hlib]
      · simp [hn]
  · intro y hy
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · obtain ⟨h1, h2⟩ := hI.sorted y hy
      exact ⟨h1, fun m hm => by have := h2 m hm; simp; omega⟩
    · simp [hn]

theorem GSt.step_spec [LawfulBEq T] (lib : T → Option Tmpl) {st : GSt T} {pre : List (Inst T)}
    (hI : st.Inv lib pre) (i : Inst T) :
    (st.step lib i).isSome = (lib i.tmpl).isSome ∧
      ∀ st', st.step lib i = some st' → st'.Inv lib (pre ++ [i]) := by
  rcases st with ⟨byT, byTm, grp, gid, rank⟩
  simp only [GSt.step]
  split
  · next g hg =>
    obtain ⟨tm, hlib, hpos⟩ := hI.byT _ g hg
    refine ⟨by simp [hlib], fun st' h => ?_⟩
    cases h
    exact GSt.join_inv hI hlib hpos hI.byT
  · next hg =>
    split
    · next hlib => exact ⟨by simp [hlib], fun _ h => by cases h⟩
    · next tm hlib =>
      have hbt := hI.byTm tm
      simp only at hbt
      split
      · next g hg' =>
        rw [hg'] at hbt
        refine ⟨by simp [hlib], fun st' h => ?_⟩
        cases h
        refine GSt.join_inv hI hlib hbt.symm (fun t g' h => ?_)
        rw [Std.HashMap.getElem?_insert] at h
        split at h
        · next he =>
          cases h
          have := eq_of_beq he
          subst this
          exact ⟨tm, hlib, hbt.symm⟩
        · exact hI.byT t g' h
      · next hg' =>
        rw [hg'] at hbt
        refine ⟨by simp [hlib], fun st' h => ?_⟩
        cases h
        exact GSt.fresh_inv hI hlib hbt.symm

theorem GSt.fold_spec [LawfulBEq T] (lib : T → Option Tmpl) : ∀ (rest pre : List (Inst T)) (st : GSt T),
    st.Inv lib pre →
      (rest.foldlM (GSt.step lib) st).isSome = rest.all (fun i => (lib i.tmpl).isSome) ∧
      ∀ st', rest.foldlM (GSt.step lib) st = some st' → st'.Inv lib (pre ++ rest)
  | [], pre, st, hI => ⟨rfl, fun st' h => by cases h; simpa using hI⟩
  | i :: rest, pre, st, hI => by
    obtain ⟨h1, h2⟩ := GSt.step_spec lib hI i
    simp only [List.foldlM_cons, List.all_cons]
    cases hs : st.step lib i with
    | none =>
      rw [hs] at h1
      refine ⟨by simp [← h1], fun _ h => by simp at h⟩
    | some st₁ =>
      rw [hs] at h1
      obtain ⟨h3, h4⟩ := GSt.fold_spec lib rest (pre ++ [i]) st₁ (h2 st₁ hs)
      refine ⟨by simp [← h1, h3], fun st' h => ?_⟩
      simpa using h4 st' h

end Group

/-! ## The slot table: each template word's input port or slot rank -/

/-- Each input port's word with its first position, so that a template of many ports costs one lookup a
word. -/
def portIdx (ins : List Nat) : Std.HashMap Nat Nat :=
  ins.zipIdx.foldl (fun m p => m.insertIfNew p.1 p.2) {}

theorem portIdx_go (i : Nat) : ∀ (l : List Nat) (k : Nat) (m : Std.HashMap Nat Nat),
    ((l.zipIdx k).foldl (fun m p => m.insertIfNew p.1 p.2) m)[i]? = (m[i]?).or ((posOf i l).map (· + k))
  | [], k, m => by simp [posOf]
  | y :: l, k, m => by
    rw [List.zipIdx_cons, List.foldl_cons, portIdx_go i l (k + 1), Std.HashMap.getElem?_insertIfNew,
      show posOf i (y :: l) = if y = i then some 0 else (posOf i l).map (· + 1) from rfl]
    by_cases hy : y = i
    · subst hy
      cases hm : m[y]? with
      | none =>
        have : y ∉ m := by rw [← Std.HashMap.isSome_getElem?_iff_mem, hm]; simp
        simp [this]
      | some v =>
        have : y ∈ m := by rw [← Std.HashMap.isSome_getElem?_iff_mem, hm]; rfl
        simp [this]
    · simp only [beq_iff_eq, hy, false_and, ite_false, Option.map_map]
      congr 2
      funext p; simp only [Function.comp]; omega

theorem portIdx_eq (ins : List Nat) (i : Nat) : (portIdx ins)[i]? = posOf i ins := by
  rw [portIdx, portIdx_go]; simp

def slotStep (ins : List Nat) (acc : Array (Nat ⊕ Nat) × Nat) (i : Nat) : Array (Nat ⊕ Nat) × Nat :=
  match posOf i ins with
  | some p => (acc.1.push (.inl p), acc.2)
  | none => (acc.1.push (.inr acc.2), acc.2 + 1)

/-- Word `i < n` of a template with input ports `ins`: `.inl p` for input port `p`, `.inr r` for
the `r`-th slot word. One pass. -/
def slotTbl (ins : List Nat) (n : Nat) : Array (Nat ⊕ Nat) :=
  ((List.range n).foldl (slotStep ins) (#[], 0)).1

/-- `slotTbl` with the ports looked up in `portIdx`. -/
def slotTblF (ins : List Nat) (n : Nat) : Array (Nat ⊕ Nat) :=
  let m := portIdx ins
  ((List.range n).foldl (fun (acc : Array (Nat ⊕ Nat) × Nat) i => match m[i]? with
    | some p => (acc.1.push (.inl p), acc.2)
    | none => (acc.1.push (.inr acc.2), acc.2 + 1)) (#[], 0)).1

@[csimp] theorem slotTbl_eq_F : @slotTbl = @slotTblF := by
  funext ins n
  simp only [slotTbl, slotTblF, portIdx_eq]
  rfl

/-- A template's slot words, its ports looked up in `portIdx`. -/
def freeC (tm : Tmpl) : List Nat :=
  let m := portIdx tm.ins
  (List.range tm.key.base.numWords).filter fun x => (m[x]?).isNone

@[csimp] theorem free_eq_C : @Tmpl.free = @freeC := by
  funext tm
  symm
  simp only [freeC, Tmpl.free, portIdx_eq]
  refine List.filter_congr fun x _ => ?_
  cases h : posOf x tm.ins with
  | none => have := posOf_eq_none.1 h; simp [this]
  | some p => have := posOf_mem h; simp [this]

/-- The table's entry for word `i`, as a formula. -/
def entry (ins : List Nat) (i : Nat) : Nat ⊕ Nat :=
  match posOf i ins with
  | some p => .inl p
  | none => .inr ((List.range i).filter fun x => !ins.contains x).length

theorem slotTbl_go (ins : List Nat) : ∀ m, (List.range m).foldl (slotStep ins) (#[], 0) =
    (((List.range m).map (entry ins)).toArray, ((List.range m).filter fun x => !ins.contains x).length)
  | 0 => rfl
  | m + 1 => by
    rw [List.range_succ, List.foldl_append, slotTbl_go ins m]
    simp only [List.foldl_cons, List.foldl_nil, slotStep, List.map_append, List.filter_append,
      List.length_append]
    cases hp : posOf m ins with
    | some p =>
      have hm : m ∈ ins := posOf_mem hp
      simp [entry, hp, hm]
    | none =>
      have hm : m ∉ ins := posOf_eq_none.1 hp
      simp [entry, hp, hm]

theorem slotTbl_eq (ins : List Nat) (n : Nat) :
    slotTbl ins n = ((List.range n).map (entry ins)).toArray := by
  simp [slotTbl, slotTbl_go]

/-- A slot word's position among the slot words is the number of slot words below it. -/
theorem posOf_free (ins : List Nat) : ∀ (n i : Nat), i < n → posOf i ins = none →
    posOf i ((List.range n).filter fun x => !ins.contains x) =
      some ((List.range i).filter fun x => !ins.contains x).length
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, i, hi, hp => by
    rw [List.range_succ, List.filter_append, posOf_append]
    by_cases hin : i < n
    · rw [posOf_free ins n i hin hp]
      rfl
    · have he : i = n := by omega
      subst he
      have hnot : posOf i ((List.range i).filter fun x => !ins.contains x) = none :=
        posOf_eq_none.2 fun hm => by simp at hm
      have hm : i ∉ ins := posOf_eq_none.1 hp
      have h1 : List.filter (fun x => !ins.contains x) [i] = [i] := by simp [hm]
      rw [hnot, h1, posOf_single]
      simp

theorem posOf_free_port (ins : List Nat) (n i : Nat) {p : Nat} (hp : posOf i ins = some p) :
    posOf i ((List.range n).filter fun x => !ins.contains x) = none := by
  apply posOf_eq_none.2
  intro hm
  have := (List.mem_filter.1 hm).2
  simp [posOf_mem hp] at this

/-- The word map of a slot `sp` through the table: an input port is its link's target, a slot word
the slot's word of its rank (`slotMap` for words past the table). -/
def slotMapC (tbl : Array (Nat ⊕ Nat)) (base : Nat → Nat) (ins : List Nat) (al : Array (Option Nat))
    (free : List Nat) (i : Nat) : Nat :=
  match tbl[i]? with
  | some (.inl p) => (al[p]?.getD none).getD 0
  | some (.inr r) => base r
  | none => slotMap base ins al.toList free i

theorem slotMapC_eq (ins : List Nat) (n : Nat) (base : Nat → Nat) (al : Array (Option Nat)) :
    slotMapC (slotTbl ins n) base ins al ((List.range n).filter fun x => !ins.contains x) =
      slotMap base ins al.toList ((List.range n).filter fun x => !ins.contains x) := by
  funext i
  unfold slotMapC
  rw [slotTbl_eq]
  by_cases hi : i < n
  · simp only [List.getElem?_toArray, List.getElem?_map, List.getElem?_range hi, Option.map_some]
    unfold entry slotMap
    cases hp : posOf i ins with
    | some p => simp [List.getD_eq_getElem?_getD]
    | none =>
      simp only
      rw [posOf_free ins n i hi hp]
      rfl
  · simp [hi]

/-- `gend` with each template's slot words counted by `freeC`. -/
def gendC (lay : Layout) : Nat → List (Tmpl × List Nat × Nat) → Nat
  | b, [] => b
  | _, g :: L => gendC lay (lay.fin (freeC g.1).length g.2.1.length g.2.2) L

@[csimp] theorem gend_eq_C : @gend = @gendC := by
  funext lay b L
  induction L generalizing b with
  | nil => rfl
  | cons g L ih => simp only [gend, gendC, ih, ← free_eq_C]; rfl

/-! ## The groups' records -/

/-- What a group's instances share, computed once: its template, members and first word, the
layout's offset and stride of each slot rank, the first word after it, its slot words, input ports and slot table, the template's checks, its rows that read an input port
and its output ports. -/
structure GInfo where
  tm : Tmpl
  mem : Array Nat
  start : Nat
  pt : Array (Nat × Nat)
  fin : Nat
  free : List Nat
  ins : List Nat
  tbl : Array (Nat ⊕ Nat)
  ok : Bool
  portRows : List SlabAndRow
  outPorts : List Nat

/-- The record of a group of template `tm` with members `mem` laid out from word `b`. -/
def GInfo.of (lay : Layout) (tm : Tmpl) (mem : Array Nat) (b : Nat) : GInfo :=
  let free := tm.free
  { tm, mem, start := b,
    pt := ((List.range free.length).map (lay.at free.length mem.size b)).toArray,
    fin := lay.fin free.length mem.size b, free, ins := tm.ins,
    tbl := slotTbl tm.ins tm.key.base.numWords, ok := flatKey tm.key && readsIn tm.key,
    portRows := tm.portRows, outPorts := tm.outPorts }

/-- The fields computed from the template are the template's. -/
structure GInfo.Good (lay : Layout) (g : GInfo) : Prop where
  pt : g.pt = ((List.range g.tm.free.length).map (lay.at g.tm.free.length g.mem.size g.start)).toArray
  fin : g.fin = lay.fin g.tm.free.length g.mem.size g.start
  free : g.free = g.tm.free
  ins : g.ins = g.tm.ins
  tbl : g.tbl = slotTbl g.tm.ins g.tm.key.base.numWords
  ok : g.ok = (flatKey g.tm.key && readsIn g.tm.key)
  portRows : g.portRows = g.tm.portRows
  outPorts : g.outPorts = g.tm.outPorts

theorem GInfo.of_good (lay : Layout) (tm : Tmpl) (mem : Array Nat) (b : Nat) :
    (GInfo.of lay tm mem b).Good lay := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A group as the specification's layout lists it. -/
def GInfo.view (g : GInfo) : Tmpl × List Nat × Nat := (g.tm, g.mem.toList, g.start)

def infoStep (lay : Layout) (acc : Array GInfo × Nat) (g : Tmpl × Array Nat) : Array GInfo × Nat :=
  let inf := GInfo.of lay g.1 g.2 acc.2
  (acc.1.push inf, inf.fin)

/-- **Every group's record, in one pass**, the pool's words first. -/
def mkInfos (lay : Layout) (b : Nat) (grp : Array (Tmpl × Array Nat)) : Array GInfo :=
  (grp.foldl (infoStep lay) (#[], b)).1

theorem infos_go (lay : Layout) : ∀ (l : List (Tmpl × Array Nat)) (acc : Array GInfo) (b : Nat),
    (l.foldl (infoStep lay) (acc, b)).1.toList.map GInfo.view =
        acc.toList.map GInfo.view ++ glayout lay b (l.map fun g => (g.1, g.2.toList)) ∧
      ∀ x ∈ (l.foldl (infoStep lay) (acc, b)).1.toList, x ∈ acc.toList ∨ x.Good lay
  | [], acc, b => ⟨by simp [glayout], fun x hx => .inl hx⟩
  | g :: l, acc, b => by
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := infos_go lay l _ _
    refine ⟨?_, fun x hx => ?_⟩
    · rw [h1]
      simp [infoStep, glayout, GInfo.view, GInfo.of]
    · rcases h2 x hx with h | h
      · simp only [infoStep, Array.toList_push, List.mem_append, List.mem_singleton] at h
        rcases h with h | rfl
        · exact .inl h
        · exact .inr (GInfo.of_good _ _ _ _)
      · exact .inr h

theorem mkInfos_spec (lay : Layout) (b : Nat) (grp : Array (Tmpl × Array Nat)) :
    (mkInfos lay b grp).toList.map GInfo.view = glayout lay b (view grp) ∧
      ∀ x ∈ (mkInfos lay b grp).toList, x.Good lay := by
  obtain ⟨h1, h2⟩ := infos_go lay grp.toList #[] b
  rw [Array.foldl_toList] at h1 h2
  refine ⟨by simpa [view, mkInfos] using h1, fun x hx => ?_⟩
  rcases h2 x (by simpa [mkInfos] using hx) with h | h
  · simp at h
  · exact h

/-- The slot of a group's `j`-th instance: rank `r`'s word from the group's table. -/
def GInfo.slot (lay : Layout) (info : GInfo) (j r : Nat) : Nat :=
  match info.pt[r]? with
  | some (o, s) => o + j * s
  | none => lay.gpos info.view j r

theorem GInfo.slot_eq {lay : Layout} {info : GInfo} (hg : info.Good lay) (j : Nat) :
    info.slot lay j = lay.gpos info.view j := by
  funext r
  unfold GInfo.slot
  rw [hg.pt]
  by_cases hr : r < info.tm.free.length
  · simp [List.getElem?_range hr, Layout.gpos, Layout.pos, Layout.at, piecePos, GInfo.view]
  · simp [hr]

/-! ## The placement -/

/-- The plan word a link names: the pool word of a constant by hash map, an earlier output by
array index. -/
def linkTargetC (pool : Pool) (acc : Array Slot) : AVal → Option Nat
  | .const c => pool.idx[c]?
  | .out j q => (acc[j]?).bind (·.outs[q]?)

theorem linkTargetC_eq {pool : Pool} (hp : pool.Inv) (acc : Array Slot) :
    linkTargetC pool acc = linkTarget pool.arr.toList (acc.toList.map SlabPlan.Slot.outs) := by
  funext l
  cases l with
  | const c => exact hp c
  | out j q =>
    simp only [linkTargetC, linkTarget, List.getElem?_map, Array.getElem?_toList]
    cases acc[j]? <;> rfl

section Place

variable {T : Type}

/-- Place one instance of the group `info` at `base`, after the slots `acc`: `placeOne` with the
template's checks and tables read from the group's record. -/
def placeOneC (pool : Pool) (info : GInfo) (base : Nat → Nat) (acc : Array Slot) (i : Inst T) :
    Option Slot :=
  let tm := info.tm
  let ρ := slotMapC info.tbl base info.ins (i.links.map (linkTargetC pool acc)).toArray info.free
  let outs := info.outPorts.map ρ
  if info.ok && i.links.length == tm.nin && decide (tm.nin ≤ tm.key.base.pubIoWords.length) &&
      (info.ins.zip i.links).all (fun pl => linkTargetC pool acc pl.2 == some (ρ pl.1)) &&
      i.pins.all (fun pn => decide (pn.1 < tm.key.base.pubIoWords.length - tm.nin))
  then some ⟨tm, base, info.free, ρ, outs, i.pins.map fun pn => eqConst (outs.getD pn.1 0) pn.2⟩
  else none

theorem placeOneC_eq {lay : Layout} {lib : T → Option Tmpl} {pool : Pool} (hp : pool.Inv)
    {info : GInfo} (hg : info.Good lay) (base : Nat → Nat) (acc : Array Slot) {i : Inst T}
    (hlib : lib i.tmpl = some info.tm) :
    placeOneC pool info base acc i = placeOne lib pool.arr.toList base (acc.toList.map SlabPlan.Slot.outs) i := by
  have hρ : slotMapC info.tbl base info.ins (i.links.map (linkTargetC pool acc)).toArray info.free =
      (mkSlot pool.arr.toList base (acc.toList.map SlabPlan.Slot.outs) info.tm i.links i.pins).ρ := by
    rw [hg.tbl, hg.ins, hg.free, linkTargetC_eq hp]
    exact slotMapC_eq _ _ _ _
  unfold placeOneC placeOne
  rw [hlib]
  simp only []
  rw [hρ, hg.ok, hg.ins, hg.outPorts, hg.free, linkTargetC_eq hp]
  rfl

theorem placeOneC_tm {pool : Pool} {info : GInfo} {base : Nat → Nat} {acc : Array Slot} {i : Inst T}
    {s : Slot} (h : placeOneC pool info base acc i = some s) : s.tm = info.tm := by
  unfold placeOneC at h
  dsimp only at h
  split at h
  · cases h; rfl
  · cases h

/-- The rows of one instance written per instance: its port-reading rows and pin rows. -/
def instRows (s : Slot) : List SlabAndRow := s.tm.portRows.map (renRow s.ρ) ++ s.rows

/-- Its multiplication rows. -/
def instMuls (s : Slot) : List SlabMul64Row := s.tm.key.base.mulRows.map (renMul s.ρ)

/-- **Place every instance**: instance `k` in its group's record, in the slot of its rank; its slot, rows and multiplication rows appended to arrays. -/
def placeC (lay : Layout) (pool : Pool) (infos : Array GInfo) (gid rank : Array Nat) :
    Nat → Array Slot → Array SlabAndRow → Array SlabMul64Row → List (Inst T) →
      Option (Array Slot × Array SlabAndRow × Array SlabMul64Row)
  | _, acc, rows, muls, [] => some (acc, rows, muls)
  | k, acc, rows, muls, i :: rest =>
    match infos[gid[k]?.getD 0]? with
    | none => none
    | some info =>
      match placeOneC pool info (info.slot lay (rank[k]?.getD 0)) acc i with
      | none => none
      | some s =>
        placeC lay pool infos gid rank (k + 1) (acc.push s)
          (rows ++ (info.portRows.map (renRow s.ρ) ++ s.rows))
          (muls ++ info.tm.key.base.mulRows.map (renMul s.ρ)) rest

theorem drop_cons {α : Type} {l : List α} {k : Nat} {a : α} {rest : List α} (h : l.drop k = a :: rest) :
    ∃ hk : k < l.length, l[k] = a ∧ l.drop (k + 1) = rest := by
  have hk : k < l.length := by
    rcases Nat.lt_or_ge k l.length with hk | hk
    · exact hk
    · rw [List.drop_eq_nil_of_le hk] at h
      cases h
  refine ⟨hk, ?_, ?_⟩
  · have := congrArg (·[0]?) h
    simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero, List.getElem?_eq_getElem hk,
      Option.some.injEq] at this
    exact this
  · rw [← List.drop_drop, h]
    rfl

theorem placeC_eq {lay : Layout} {lib : T → Option Tmpl} {pool : Pool} (hp : pool.Inv)
    {infos : Array GInfo} {gid rank : Array Nat} {L : List (Tmpl × List Nat × Nat)}
    {insts : List (Inst T)}
    (H : ∀ k (hk : k < insts.length), ∃ info, infos[gid[k]?.getD 0]? = some info ∧ info.Good lay ∧
      lib (insts[k]).tmpl = some info.tm ∧ info.slot lay (rank[k]?.getD 0) = slotIn lay k L) :
    ∀ (rest : List (Inst T)) (k : Nat) (acc : Array Slot) (rows : Array SlabAndRow)
      (muls : Array SlabMul64Row), insts.drop k = rest →
      placeC lay pool infos gid rank k acc rows muls rest =
        (place lay lib pool.arr.toList L k (acc.toList.map SlabPlan.Slot.outs) rest).map fun ss =>
          ((acc.toList ++ ss).toArray, (rows.toList ++ ss.flatMap instRows).toArray,
            (muls.toList ++ ss.flatMap instMuls).toArray)
  | [], k, acc, rows, muls, _ => by simp [placeC, place]
  | i :: rest, k, acc, rows, muls, hd => by
    obtain ⟨hk, hik, hdr⟩ := drop_cons hd
    obtain ⟨info, hinf, hg, hlib, hbase⟩ := H k hk
    rw [hik] at hlib
    simp only [placeC, place, hinf, hbase]
    rw [placeOneC_eq hp hg _ acc hlib]
    cases hs : placeOne lib pool.arr.toList (slotIn lay k L) (acc.toList.map SlabPlan.Slot.outs) i with
    | none => rfl
    | some s =>
      have htm : s.tm = info.tm := by
        rw [← placeOneC_eq hp hg _ acc hlib] at hs
        exact placeOneC_tm hs
      simp only []
      rw [placeC_eq hp H rest (k + 1) _ _ _ hdr]
      simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil]
      cases place lay lib pool.arr.toList L (k + 1) (acc.toList.map SlabPlan.Slot.outs ++ [s.outs]) rest with
      | none => rfl
      | some ss =>
        simp [instRows, instMuls, htm, hg.portRows]

end Place

/-! ## The key -/

/-- One row per pool word, in one pass. -/
def poolRowsFrom : Nat → List Word → List SlabAndRow
  | _, [] => []
  | p, c :: cs => eqConst p c :: poolRowsFrom (p + 1) cs

theorem poolRowsFrom_eq : ∀ (p : Nat) (cs : List Word),
    poolRowsFrom p cs = (List.range cs.length).map fun j => eqConst (p + j) (cs.getD j 0)
  | _, [] => rfl
  | p, c :: cs => by
    rw [poolRowsFrom, poolRowsFrom_eq (p + 1) cs, List.length_cons, List.range_succ_eq_map]
    simp [Function.comp_def, Nat.add_assoc, Nat.add_comm 1]

theorem poolRowsFrom_zero (pool : List Word) : poolRowsFrom 0 pool = poolRows pool := by
  simp [poolRowsFrom_eq, poolRows]

/-- A group's block from its record: the slot table gives each word's code. -/
def groupBlockC (info : GInfo) : UniformRowBlock where
  count := info.mem.size
  idxBase := 0
  refs := info.tbl.toList.map fun e => match e with
    | .inl _ => .index
    | .inr r => .affine (info.pt[r]?.getD (0, 0)).1 (info.pt[r]?.getD (0, 0)).2
  templateAndRows := info.tm.pureRows

theorem groupBlockC_eq {lay : Layout} {info : GInfo} (hg : info.Good lay) :
    groupBlockC info = groupBlock lay info.view := by
  simp only [groupBlockC, groupBlock, GInfo.view, Array.length_toList, hg.tbl, slotTbl_eq,
    List.toList_toArray, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.1 hi
  simp only [Function.comp, entry]
  cases hp : posOf i info.tm.ins with
  | some p =>
    rw [show posOf i info.tm.free = none from posOf_free_port _ _ _ hp]
  | none =>
    have hfr := posOf_free _ _ _ hi' hp
    have hrl := (posOf_spec _ _ _ hfr).1
    generalize (List.filter (fun x => !info.tm.ins.contains x) (List.range i)).length = R at hfr hrl
    have hrl' : R < info.tm.free.length := hrl
    rw [show posOf i info.tm.free = some R from hfr, hg.pt]
    simp [List.getElem?_range hrl']

/-- A group's calls from its record, each member's slot read by array index. -/
def groupCallsC (ss : Array Slot) (info : GInfo) : List CallForm :=
  info.tm.key.calls.map fun b => { b with families := info.mem.toList.flatMap fun k =>
    match ss[k]? with
    | some s => b.families.flatMap (renFamily s.ρ)
    | none => [] }

theorem groupCallsC_eq (ss : Array Slot) (info : GInfo) :
    groupCallsC ss info = groupCalls ss.toList info.view := by
  unfold groupCallsC groupCalls GInfo.view
  simp only [Array.getElem?_toList]
  rfl

/-- **The key of placed instances**, from the groups' records and the rows already gathered. -/
def keyOfC (lay : Layout) (pool : List Word) (infos : Array GInfo) (L : List (Tmpl × List Nat × Nat))
    (ss : Array Slot) (rows : Array SlabAndRow) (muls : Array SlabMul64Row) : Key :=
  ⟨{ numWords := gend lay pool.length L
     pubIoWords := []
     andRows := poolRowsFrom 0 pool ++ rows.toList
     mulRows := muls.toList
     blocks := infos.toList.map groupBlockC },
   infos.toList.flatMap (groupCallsC ss)⟩

theorem keyOfC_eq {lay : Layout} (pool : List Word) {infos : Array GInfo}
    (hg : ∀ x ∈ infos.toList, x.Good lay) (ss : List Slot) :
    keyOfC lay pool infos (infos.toList.map GInfo.view) ss.toArray (ss.flatMap instRows).toArray
      (ss.flatMap instMuls).toArray = keyOf lay pool (infos.toList.map GInfo.view) ss := by
  unfold keyOfC keyOf
  rw [poolRowsFrom_zero]
  have hb : infos.toList.map groupBlockC = (infos.toList.map GInfo.view).map (groupBlock lay) := by
    rw [List.map_map]
    exact List.map_congr_left fun x hx => groupBlockC_eq (hg x hx)
  have hc : infos.toList.flatMap (groupCallsC ss.toArray) =
      (infos.toList.map GInfo.view).flatMap (groupCalls ss) := by
    rw [List.flatMap_map]
    congr 1
    funext x
    rw [groupCallsC_eq]
  rw [hb, hc]
  rfl

/-! ## Instances' bases -/

/-- In a layout whose templates are distinct and whose members are instances of their group's
template, an instance's slot is its group's slot of its rank. -/
theorem slotIn_at (lay : Layout) (tms : List Tmpl) : ∀ (L : List (Tmpl × List Nat × Nat)),
    (L.map (·.1)).Nodup → (∀ g ∈ L, ∀ j ∈ g.2.1, tms[j]? = some g.1) →
    ∀ (i : Nat) (hi : i < L.length) (k r : Nat), tms[k]? = some L[i].1 →
      posOf k L[i].2.1 = some r → slotIn lay k L = lay.gpos L[i] r
  | [], _, _, _, hi, _, _, _, _ => absurd hi (Nat.not_lt_zero _)
  | g :: L, hnd, hmem, i, hi, k, r, htm, hr => by
    simp only [slotIn]
    rw [List.map_cons, List.nodup_cons] at hnd
    split
    · next j hj =>
      have hk := hmem g List.mem_cons_self k (posOf_mem hj)
      cases i with
      | zero => simp only [List.getElem_cons_zero] at hr ⊢; rw [hj] at hr; cases hr; rfl
      | succ i =>
        simp only [List.getElem_cons_succ] at htm
        rw [htm] at hk
        exact absurd (List.mem_map.2 ⟨L[i]'(by simpa using hi), List.getElem_mem _,
          Option.some.inj hk⟩) hnd.1
    · next hj =>
      cases i with
      | zero => simp only [List.getElem_cons_zero] at hr; rw [hj] at hr; cases hr
      | succ i =>
        exact slotIn_at lay tms L hnd.2 (fun g' hg' => hmem g' (List.mem_cons_of_mem _ hg')) i
          (by simpa using hi) k r htm hr

/-! ## The plan's key -/

/-- **The plan's key, compiled**: the pool by hash map, the grouping by hash maps on template ids
and templates, the groups' records and bases in one pass, the placement by arrays. -/
def planKeyC {T : Type} [BEq T] [Hashable T] (lay : Layout) (lib : T → Option Tmpl)
    (insts : List (Inst T)) : Option Key :=
  let pool := poolC insts
  match insts.foldlM (GSt.step lib) GSt.empty with
  | none => none
  | some st =>
    let infos := mkInfos lay pool.arr.size st.grp
    let L := infos.toList.map GInfo.view
    match placeC lay pool infos st.gid st.rank 0 #[] #[] #[] insts with
    | none => none
    | some (ss, rows, muls) => some (keyOfC lay pool.arr.toList infos L ss rows muls)

theorem glayout_get (lay : Layout) : ∀ (b : Nat) (gs : List (Tmpl × List Nat)) (g : Nat),
    (glayout lay b gs)[g]?.map (fun x => (x.1, x.2.1)) = gs[g]?
  | _, [], _ => rfl
  | b, x :: gs, 0 => rfl
  | b, x :: gs, g + 1 => by
    simp only [glayout, List.getElem?_cons_succ]
    exact glayout_get lay _ gs g

theorem members_tms {T : Type} (lay : Layout) (lib : T → Option Tmpl) (insts : List (Inst T)) (b : Nat) :
    ∀ g ∈ glayout lay b (groupsOf (tmsOf lib insts)), ∀ j ∈ g.2.1, (tmsOf lib insts)[j]? = some g.1 := by
  intro g hg j hj
  have hinv := groupsFrom_inv (fun j t => (tmsOf lib insts)[j]? = some t) 0 (tmsOf lib insts) []
    (fun _ h => by cases h) (fun j hj => by simp)
  exact hinv _ (glayout_mem lay _ _ g hg).1 j hj

theorem layout_nodup {T : Type} (lay : Layout) (lib : T → Option Tmpl) (insts : List (Inst T)) (b : Nat) :
    ((glayout lay b (groupsOf (tmsOf lib insts))).map (·.1)).Nodup := by
  rw [(glayout_keys lay b _).1]
  exact (groupsFrom_groups 0 _ [] (by simp) (by simp)).1

/-- **The compiled key is the plan's key**, for every layout, library and list of instances (and
`none` exactly when the specification's is). -/
theorem planKeyC_eq {T : Type} [BEq T] [Hashable T] [LawfulBEq T] (lay : Layout)
    (lib : T → Option Tmpl) (insts : List (Inst T)) :
    planKeyC lay lib insts = planKey lib insts lay := by
  obtain ⟨hpI, hpA⟩ := poolC_spec insts
  obtain ⟨hsome, hinv⟩ := GSt.fold_spec lib insts [] GSt.empty (GSt.empty_inv lib)
  unfold planKeyC planKey planParts planLayout
  cases hf : insts.foldlM (GSt.step lib) GSt.empty with
  | none =>
    rw [hf] at hsome
    have : tmplsOf lib insts = none := by
      unfold tmplsOf
      rw [← hsome]
      rfl
    simp [this]
  | some st =>
    have hI := hinv st hf
    simp only [List.nil_append] at hI
    have hall : insts.all (fun i => (lib i.tmpl).isSome) = true := List.all_eq_true.2 hI.all
    have htm : tmplsOf lib insts = some (tmsOf lib insts) := by
      unfold tmplsOf
      rw [ite_eq_left hall]
      rfl
    obtain ⟨hL, hgood⟩ := mkInfos_spec lay (poolC insts).arr.size st.grp
    have hsz : (poolC insts).arr.size = (constPool insts).length := by
      rw [← hpA, Array.length_toList]
    dsimp only
    generalize hinfos : mkInfos lay (poolC insts).arr.size st.grp = infos at hL hgood ⊢
    have hLeq : infos.toList.map GInfo.view =
        glayout lay (constPool insts).length (groupsOf (tmsOf lib insts)) := by
      rw [hL, hI.view, hsz]
    simp only [htm, Option.map_some, Option.bind_some]
    rw [← hLeq, ← hpA]
    have H : ∀ k (hk : k < insts.length), ∃ info, infos[st.gid[k]?.getD 0]? = some info ∧
        info.Good lay ∧ lib (insts[k]).tmpl = some info.tm ∧
        info.slot lay (st.rank[k]?.getD 0) = slotIn lay k (infos.toList.map GInfo.view) := by
      intro k hk
      obtain ⟨g, r, h1, h2, h3, h4⟩ := hI.pos k hk
      have hs := hI.all _ (List.getElem_mem hk)
      obtain ⟨x, hx⟩ : ∃ x, st.grp[g]? = some x := by
        cases h : st.grp[g]? with
        | none => rw [h] at h3; rw [← h3] at hs; simp at hs
        | some x => exact ⟨x, rfl⟩
      rw [hx] at h3 h4
      simp only [Option.map_some] at h3
      simp only [Option.bind_some] at h4
      have hLg := glayout_get lay (constPool insts).length (groupsOf (tmsOf lib insts)) g
      rw [← hLeq, ← hI.view] at hLg
      simp only [view, List.getElem?_map, Array.getElem?_toList, hx, Option.map_some] at hLg
      obtain ⟨info, hinf, hvw⟩ : ∃ info, infos[g]? = some info ∧ (info.tm, info.mem.toList) = (x.1, x.2.toList) := by
        cases h : infos[g]? with
        | none => rw [h] at hLg; simp at hLg
        | some info =>
          rw [h] at hLg
          simp only [Option.map_some, Option.some.injEq, GInfo.view] at hLg
          exact ⟨info, rfl, hLg⟩
      simp only [Prod.mk.injEq] at hvw
      obtain ⟨hvt, hvm⟩ := hvw
      have hgi : info.Good lay := hgood info (Array.mem_toList_iff.2 (Array.mem_of_getElem? hinf))
      refine ⟨info, by rw [h1]; exact hinf, hgi, by rw [← h3, hvt], ?_⟩
      have hgl : g < (infos.toList.map GInfo.view).length := by
        simp only [List.length_map, Array.length_toList]
        exact (Array.getElem?_eq_some_iff.1 hinf).1
      have hLget : (infos.toList.map GInfo.view)[g] = info.view := by
        simp only [List.getElem_map, Array.getElem_toList]
        rw [(Array.getElem?_eq_some_iff.1 hinf).2]
      rw [h2, Option.getD_some]
      have hb := slotIn_at lay (tmsOf lib insts) (infos.toList.map GInfo.view)
        (by rw [hLeq]; exact layout_nodup lay lib insts _)
        (by rw [hLeq]; exact members_tms lay lib insts _) g hgl k r
        (by
          rw [hLget]
          simp [tmsOf, List.getElem?_map, List.getElem?_eq_getElem hk, GInfo.view, hvt, ← h3])
        (by
          rw [hLget]
          simp only [GInfo.view, hvm]
          exact posOf_sorted _ r k (hI.sorted x (Array.mem_toList_iff.2 (Array.mem_of_getElem? hx))).1
            (by rw [Array.getElem?_toList]; exact h4))
      rw [hb, hLget, GInfo.slot_eq hgi]
    rw [placeC_eq hpI H insts 0 #[] #[] #[] rfl]
    simp only [List.map_nil, List.nil_append]
    cases place lay lib (poolC insts).arr.toList (infos.toList.map GInfo.view) 0 [] insts with
    | none => rfl
    | some ss => exact congrArg some (keyOfC_eq _ hgood ss)

/-! ## What runs carries the specification's theorems -/

open Dsig.Compiler.SlabKey (Rels Canon) in
/-- `planKey_sat` of the compiled key. -/
theorem planKeyC_sat {T : Type} [BEq T] [Hashable T] [LawfulBEq T] {lay : Layout} (R : Rels)
    (lib : T → Option Tmpl) (insts : List (Inst T)) (K : Key) (w : Nat → Word)
    (h : planKeyC lay lib insts = some K) (hs : K.Sat R [] w) :
    ∀ k (hk : k < insts.length), (insts[k]).Ok (libRel R lib) (planOuts lay lib insts w) k :=
  planKey_sat R lib insts K w (planKeyC_eq lay lib insts ▸ h) hs

open Dsig.Compiler.SlabKey (Rels) in
/-- `planKey_complete` of the compiled key. -/
theorem planKeyC_complete {T : Type} [BEq T] [Hashable T] [LawfulBEq T] {lay : Layout} (R : Rels)
    (lib : T → Option Tmpl) (insts : List (Inst T)) (K : Key) (h : planKeyC lay lib insts = some K)
    (W : Outs) (hok : ∀ k (hk : k < insts.length), (insts[k]).Ok (libRel R lib) W k) :
    ∃ w, K.Sat R [] w ∧ ∀ k (hk : k < insts.length) (tm : Tmpl), lib (insts[k]).tmpl = some tm →
      ∀ q, q < tm.key.base.pubIoWords.length - tm.nin → planOuts lay lib insts w k q = W k q :=
  planKey_complete R lib insts K (planKeyC_eq lay lib insts ▸ h) W hok

open Dsig.Compiler.SlabKey (Rels) in
/-- The rewriting's key of a code is the compiled key of its expanded plan. -/
theorem planCanon_keyC {State : Type} {Leads : State → State → Prop} (R : Rels) (I : Iface State)
    {T : Type} [BEq T] [Hashable T] [LawfulBEq T] (lib : T → Option Tmpl)
    (tier : Tier Leads I T (libRel R lib)) (refl : ∀ s, Leads s s)
    (trans : ∀ s₁ s₂ s₃, Leads s₁ s₂ → Leads s₂ s₃ → Leads s₁ s₃) (lay : Layout)
    (c : I.A × List tier.Region) :
    (planCanon R I lib tier refl trans lay).key c =
      (tier.expand c.1 0 c.2).bind fun r => planKeyC lay lib r.2 := by
  show ((tier.expand c.1 0 c.2).bind fun r => planKey lib r.2 lay) = _
  congr 1
  funext r
  exact (planKeyC_eq lay lib r.2).symm

section Eval

open Dsig.Piop Dsig.Piop.Twist
open Dsig.Compiler.SlabPlanWeight (WPt wordEval planEval)

/-- The receiver's evaluation of a plan's key, from the compiled key. -/
def planEvalC {F : Type} [LawfulCommRing F] {T : Type} [BEq T] [Hashable T] (lay : Layout)
    (lib : T → Option Tmpl) (insts : List (Inst T)) (x : WPt F) : Option ((F × F) × (F × F)) :=
  (planKeyC lay lib insts).bind fun K => wordEval K x

theorem planEvalC_eq {F : Type} [LawfulCommRing F] {T : Type} [BEq T] [Hashable T] [LawfulBEq T]
    (lay : Layout) (lib : T → Option Tmpl) (insts : List (Inst T)) (x : WPt F) :
    planEvalC lay lib insts x = planEval lib insts x lay := by
  unfold planEvalC planEval
  rw [planKeyC_eq]

end Eval

/-! ## Template ids are free

The key depends on an instance's template id only through the library, so renaming the ids
leaves it unchanged. A receiver may therefore name templates by small ids (an index into a table
the claim carries) while a lane states its tier over its own ids (`Prog 64` for RISC-V): the two
plans have one key. This holds because the specification groups by template, not by id. -/

theorem constPool_map {T T' : Type} (f : T' → T) (insts : List (Inst T')) :
    constPool (insts.map (Inst.map f)) = constPool insts := by
  unfold constPool
  rw [List.foldl_map]
  rfl

theorem tmplsOf_map {T T' : Type} (f : T' → T) (lib : T → Option Tmpl) (insts : List (Inst T')) :
    tmplsOf lib (insts.map (Inst.map f)) = tmplsOf (lib ∘ f) insts := by
  unfold tmplsOf
  simp only [List.all_map, List.map_map]
  rfl

theorem place_map {T T' : Type} (f : T' → T) (lay : Layout) (lib : T → Option Tmpl) (pool : List Word)
    (L : List (Tmpl × List Nat × Nat)) : ∀ (insts : List (Inst T')) (k : Nat) (prev : List (List Nat)),
      place lay lib pool L k prev (insts.map (Inst.map f)) = place lay (lib ∘ f) pool L k prev insts
  | [], _, _ => rfl
  | i :: rest, k, prev => by
    simp only [List.map_cons, place]
    show (match placeOne (lib ∘ f) pool (slotIn lay k L) prev i with
      | none => none
      | some s => match place lay lib pool L (k + 1) (prev ++ [s.outs]) (rest.map (Inst.map f)) with
        | none => none
        | some ss => some (s :: ss)) = _
    cases placeOne (lib ∘ f) pool (slotIn lay k L) prev i with
    | none => rfl
    | some s =>
      simp only [place_map f lay lib pool L rest]
      rfl

/-- **Renaming template ids does not change the key.** -/
theorem planKey_map {T T' : Type} (f : T' → T) (lib : T → Option Tmpl) (insts : List (Inst T'))
    (lay : Layout) : planKey lib (insts.map (Inst.map f)) lay = planKey (lib ∘ f) insts lay := by
  unfold planKey planParts planLayout
  rw [constPool_map, tmplsOf_map]
  cases tmplsOf (lib ∘ f) insts with
  | none => rfl
  | some tms => simp only [Option.map_some, Option.bind_some, place_map]

/-! ## The aligned layouts' blocks take one instance sum per piece

`StructSum.blockTerm` splits each affine code of a block at its own exponent (`Nat.log2` of its
stride): a code whose stride is `2^e` has the key `(e, off / 2^e, 1)`, and the codes of one key
share an instance sum (`StructSum.groupTerm_eval`). Under a layout that starts every piece at a
multiple of its power-of-two size (`Layout.pow2`, `Layout.pieces`) a rank in a piece of size `2^e`
starting at `a` lies at `a + rank + j · 2^e` with `rank < 2^e`, so its key is the piece's,
`(e, a / 2^e, 1)` (`pieceKeys`): a block's keys are its pieces' (`aligned_codeKeys`), one for
`Layout.pow2` (`pow2_codeKeys`) and at most one per binary digit of the slot's size for
`Layout.pieces` (`pieces_codeKeys`), and its other codes are index codes. -/

section Aligned

open Dsig.Verifier.StructSum (codeKey codeKeys uniq mem_uniq nodup_uniq)

/-- The exponent of `Layout.pow2`'s stride for a slot of `n` words. -/
def pow2Exp (n : Nat) : Nat := if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1

theorem pow2Above_eq (n : Nat) (h : 0 < n) : pow2Above n = 2 ^ pow2Exp n := by
  unfold pow2Above pow2Exp
  split
  · next h1 => have : n = 1 := by omega
               subst this; rfl
  · rfl

theorem roundUp_mul (s b : Nat) (hs : 0 < s) : ∃ q, roundUp s b = q * s := by
  unfold roundUp
  rw [ite_eq_right (by omega)]
  exact ⟨_, rfl⟩

/-- The keys of the pieces `ps` of `c` instances laid out from `b`, one per piece: its size's
exponent, its start in units of its size, and stride one. -/
def pieceKeys (al : Nat → Nat → Nat) : List Nat → Nat → Nat → List (Nat × Nat × Nat)
  | [], _, _ => []
  | p :: ps, c, b => (Nat.log2 p, al p b / p, 1) :: pieceKeys al ps c (al p b + c * p)

theorem length_pieceKeys (al : Nat → Nat → Nat) : ∀ (ps : List Nat) (c b : Nat),
    (pieceKeys al ps c b).length = ps.length
  | [], _, _ => rfl
  | p :: ps, c, b => by simp only [pieceKeys, List.length_cons, length_pieceKeys al ps]

/-- A rank's offset and stride in power-of-two pieces on aligned starts: the stride is a power of
two, and the key at its exponent is its piece's. -/
theorem pieceAt_key : ∀ (ps : List Nat) (c b r : Nat), (∀ p ∈ ps, ∃ e, p = 2 ^ e) → r < ps.sum →
    (pieceAt roundUp ps c b r).2 % 2 ^ Nat.log2 (pieceAt roundUp ps c b r).2 = 0 ∧
      (Nat.log2 (pieceAt roundUp ps c b r).2,
        (pieceAt roundUp ps c b r).1 / 2 ^ Nat.log2 (pieceAt roundUp ps c b r).2,
        (pieceAt roundUp ps c b r).2 / 2 ^ Nat.log2 (pieceAt roundUp ps c b r).2) ∈
          pieceKeys roundUp ps c b
  | [], _, _, _, _, hr => absurd hr (Nat.not_lt_zero _)
  | p :: ps, c, b, r, hp, hr => by
    simp only [pieceAt]
    split
    · next hrp =>
      obtain ⟨e, rfl⟩ := hp p List.mem_cons_self
      have hpos : 0 < 2 ^ e := Nat.two_pow_pos e
      obtain ⟨q, hq⟩ := roundUp_mul (2 ^ e) b hpos
      have h1 : (roundUp (2 ^ e) b + r) / 2 ^ e = roundUp (2 ^ e) b / 2 ^ e := by
        rw [hq, Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hrp, Nat.zero_add,
          Nat.mul_div_cancel _ hpos]
      simp only [Nat.log2_two_pow, Nat.mod_self, Nat.div_self hpos, pieceKeys, h1, true_and]
      exact List.mem_cons_self
    · next hrp =>
      have ih := pieceAt_key ps c (roundUp p b + c * p) (r - p)
        (fun x hx => hp x (List.mem_cons_of_mem _ hx)) (by simp only [List.sum_cons] at hr; omega)
      exact ⟨ih.1, List.mem_cons_of_mem _ ih.2⟩

/-- A slot word's code under a layout aligned by `roundUp`. -/
theorem aligned_ref (lay : Layout) (hal : lay.align = roundUp) (g : Tmpl × List Nat × Nat) {i r : Nat}
    (hi : i < g.1.key.base.numWords) (hr : posOf i g.1.free = some r) :
    (groupBlock lay g).refs[i]? = some (.affine
      (pieceAt roundUp (lay.sizes g.1.free.length) g.2.1.length g.2.2 r).1
      (pieceAt roundUp (lay.sizes g.1.free.length) g.2.1.length g.2.2 r).2) := by
  simp [groupBlock, List.getElem?_map, List.getElem?_range hi, hr, Layout.at, hal]

/-- A slot word's code has its piece's key. -/
theorem aligned_key (lay : Layout) (hal : lay.align = roundUp) (g : Tmpl × List Nat × Nat)
    (hp : ∀ p ∈ lay.sizes g.1.free.length, ∃ e, p = 2 ^ e) {i r : Nat}
    (hi : i < g.1.key.base.numWords) (hr : posOf i g.1.free = some r) :
    ∃ κ ∈ pieceKeys roundUp (lay.sizes g.1.free.length) g.2.1.length g.2.2,
      codeKey (groupBlock lay g).refs Nat.log2 i = some κ := by
  have hrn : r < (lay.sizes g.1.free.length).sum :=
    Nat.lt_of_lt_of_le (posOf_spec _ _ _ hr).1 (lay.le_sizes _)
  obtain ⟨h1, h2⟩ := pieceAt_key _ g.2.1.length g.2.2 r hp hrn
  refine ⟨_, h2, ?_⟩
  unfold codeKey
  rw [aligned_ref lay hal g hi hr]
  simp only [h1, ↓reduceIte]

/-- **A block's keys under an aligned layout are its pieces'.** For a layout that starts every
piece at a multiple of its size (`hal`) and a slot cut into powers of two (`hp`): every code of
the group's block with a key has one of the pieces' keys, the block has at most as many keys as
the slot has pieces, and a code with no key is not affine. With `StructSum.blockTerm_weightAt`
and `groupTerm_eval` the block's step weight takes one instance sum per key. Who discharges the
hypotheses: the layout (`rfl` and its sizes, as in `pow2_codeKeys` and `pieces_codeKeys`). -/
theorem aligned_codeKeys (lay : Layout) (hal : lay.align = roundUp) (g : Tmpl × List Nat × Nat)
    (hp : ∀ p ∈ lay.sizes g.1.free.length, ∃ e, p = 2 ^ e) :
    (∀ c κ, codeKey (groupBlock lay g).refs Nat.log2 c = some κ →
        κ ∈ pieceKeys roundUp (lay.sizes g.1.free.length) g.2.1.length g.2.2) ∧
      (codeKeys (groupBlock lay g).refs Nat.log2).length ≤ (lay.sizes g.1.free.length).length ∧
      ∀ c, codeKey (groupBlock lay g).refs Nat.log2 c = none →
        ∀ off st, (groupBlock lay g).refs[c]? ≠ some (.affine off st) := by
  have hcase : ∀ c, (∃ κ ∈ pieceKeys roundUp (lay.sizes g.1.free.length) g.2.1.length g.2.2,
        codeKey (groupBlock lay g).refs Nat.log2 c = some κ) ∨
      (codeKey (groupBlock lay g).refs Nat.log2 c = none ∧
        ∀ off st, (groupBlock lay g).refs[c]? ≠ some (.affine off st)) := by
    intro c
    by_cases hc : c < g.1.key.base.numWords
    · cases hpc : posOf c g.1.free with
      | none =>
        right
        have hidx : (groupBlock lay g).refs[c]? = some .index := by
          simp [groupBlock, List.getElem?_map, List.getElem?_range hc, hpc]
        exact ⟨by unfold codeKey; rw [hidx], fun off st h => by rw [hidx] at h; cases h⟩
      | some r => exact Or.inl (aligned_key lay hal g hp hc hpc)
    · right
      have hnone : (groupBlock lay g).refs[c]? = none :=
        List.getElem?_eq_none (by simp only [groupBlock, List.length_map, List.length_range]; omega)
      exact ⟨by unfold codeKey; rw [hnone], fun off st h => by rw [hnone] at h; cases h⟩
  have hmem : ∀ c κ, codeKey (groupBlock lay g).refs Nat.log2 c = some κ →
      κ ∈ pieceKeys roundUp (lay.sizes g.1.free.length) g.2.1.length g.2.2 := by
    intro c κ h
    rcases hcase c with ⟨κ', hm, he⟩ | ⟨hn, _⟩
    · rw [he] at h; cases h; exact hm
    · rw [hn] at h; cases h
  refine ⟨hmem, ?_, fun c h => ?_⟩
  · rw [← length_pieceKeys roundUp _ g.2.1.length g.2.2]
    apply (nodup_uniq _).length_le_of_subset
    intro κ hκ
    obtain ⟨c, _, hc⟩ := List.mem_filterMap.1 ((mem_uniq κ _).1 hκ)
    exact hmem c κ hc
  · rcases hcase c with ⟨κ', _, he⟩ | ⟨_, hna⟩
    · rw [he] at h; cases h
    · exact hna

theorem posOf_head {α : Type} [DecidableEq α] : ∀ (l : List α) (h : 0 < l.length), posOf l[0] l = some 0
  | [], h => absurd h (by simp)
  | y :: ys, _ => by simp [posOf]

theorem uniq_const {K : Type} [DecidableEq K] {κ : K} : ∀ (l : List K), (∀ x ∈ l, x = κ) → κ ∈ l →
    uniq l = [κ]
  | [], _, h => by cases h
  | x :: xs, hall, _ => by
    have hx : x = κ := hall x List.mem_cons_self
    subst hx
    unfold uniq
    by_cases hm : x ∈ xs
    · have ih := uniq_const xs (fun y hy => hall y (List.mem_cons_of_mem _ hy)) hm
      rw [ih]
      simp
    · have hnil : xs = [] := by
        cases xs with
        | nil => rfl
        | cons y ys => exact absurd (hall y (by simp) ▸ List.mem_cons_self) hm
      subst hnil
      rfl

/-- **Under `Layout.pow2` a group's block is one group of codes.** For a template with slot words:
the keys of `groupBlock .pow2 g`, each code at its stride's exponent, are the one key
`(e, roundUp P base / P, 1)`, `P = 2^e` the slot's stride, and a code with no key is not affine.
With `StructSum.blockTerm_weightAt` and `groupTerm_eval` the block's step weight takes one
instance sum. -/
theorem pow2_codeKeys (g : Tmpl × List Nat × Nat) (hn : 0 < g.1.free.length) :
    codeKeys (groupBlock .pow2 g).refs Nat.log2 =
        [(pow2Exp g.1.free.length,
          roundUp (pow2Above g.1.free.length) g.2.2 / pow2Above g.1.free.length, 1)] ∧
      ∀ c, codeKey (groupBlock .pow2 g).refs Nat.log2 c = none →
        ∀ off st, (groupBlock .pow2 g).refs[c]? ≠ some (.affine off st) := by
  have hP := pow2Above_eq _ hn
  have hp : ∀ p ∈ Layout.pow2.sizes g.1.free.length, ∃ e, p = 2 ^ e := by
    intro p hpm
    have : p = pow2Above g.1.free.length := List.mem_singleton.1 hpm
    exact ⟨_, this ▸ hP⟩
  obtain ⟨hmem, _, hnone⟩ := aligned_codeKeys .pow2 rfl g hp
  have hks : pieceKeys roundUp (Layout.pow2.sizes g.1.free.length) g.2.1.length g.2.2 =
      [(pow2Exp g.1.free.length,
        roundUp (pow2Above g.1.free.length) g.2.2 / pow2Above g.1.free.length, 1)] := by
    show [(Nat.log2 (pow2Above g.1.free.length), _, 1)] = _
    rw [hP, Nat.log2_two_pow]
  rw [hks] at hmem
  refine ⟨?_, hnone⟩
  apply uniq_const
  · intro x hx
    obtain ⟨c, _, hcx⟩ := List.mem_filterMap.1 hx
    exact List.mem_singleton.1 (hmem c x hcx)
  · have hf0 : g.1.free[0] < g.1.key.base.numWords :=
      List.mem_range.1 (List.mem_filter.1 (List.getElem_mem hn)).1
    obtain ⟨κ, hκ, he⟩ := aligned_key .pow2 rfl g hp hf0 (posOf_head _ hn)
    rw [hks] at hκ
    rw [List.mem_singleton.1 hκ] at he
    exact List.mem_filterMap.2 ⟨g.1.free[0], List.mem_range.2 (by
      simp only [groupBlock, List.length_map, List.length_range]; exact hf0), he⟩

theorem bitPieces_pow : ∀ (e n : Nat), ∀ p ∈ bitPieces e n, ∃ k, p = 2 ^ k
  | 0, _, _, h => by simp [bitPieces] at h
  | e + 1, n, p, h => by
    rw [bitPieces, List.mem_append] at h
    rcases h with h | h
    · split at h
      · exact ⟨e, List.mem_singleton.1 h⟩
      · cases h
    · exact bitPieces_pow e n p h

/-- **Under `Layout.pieces` a group's block has at most one group of codes per piece.** The slot
of `n` words is cut into the powers of two of `n`'s binary digits: every code of
`groupBlock .pieces g` with a key, each code at its stride's exponent, has the key of its piece
(`pieceKeys`: the piece's exponent and its start in units of its size), the block has at most as
many keys as `n` has binary digits set, and a code with no key is not affine. With
`StructSum.blockTerm_weightAt` and `groupTerm_eval` the block's step weight takes one instance sum
per piece. -/
theorem pieces_codeKeys (g : Tmpl × List Nat × Nat) :
    (∀ c κ, codeKey (groupBlock .pieces g).refs Nat.log2 c = some κ →
        κ ∈ pieceKeys roundUp (binPieces g.1.free.length) g.2.1.length g.2.2) ∧
      (codeKeys (groupBlock .pieces g).refs Nat.log2).length ≤ (binPieces g.1.free.length).length ∧
      ∀ c, codeKey (groupBlock .pieces g).refs Nat.log2 c = none →
        ∀ off st, (groupBlock .pieces g).refs[c]? ≠ some (.affine off st) :=
  aligned_codeKeys .pieces rfl g (bitPieces_pow _ _)

/-- A slot of 18 words is pieces of 16 and 2: two keys for its group, whatever its instances. -/
example : binPieces 18 = [16, 2] ∧
    pieceKeys roundUp (binPieces 18) 100 4090 = [(4, 256, 1), (1, 2848, 1)] := by decide

end Aligned

/-! ## Checks on the specification's examples -/

open Dsig.Compiler.SlabPlanWeight.Example in
#guard planKeyC .exact lib insts == planKey lib insts && planKeyC .pow2 lib insts == planKey lib insts .pow2 &&
  planKeyC .pieces lib insts == planKey lib insts .pieces

instance : Hashable (Unit ⊕ Unit) := ⟨fun x => match x with | .inl _ => 0 | .inr _ => 1⟩

open Dsig.Compiler.SlabPlan.Small in
#guard planKeyC .exact libSum insts == planKey libSum insts

end Dsig.Compiler.SlabPlanC

#assert_std_axioms Dsig.Compiler.SlabPlanC.planKeyC_eq Dsig.Compiler.SlabPlanC.planKeyC_sat
  Dsig.Compiler.SlabPlanC.planKeyC_complete Dsig.Compiler.SlabPlanC.planCanon_keyC
  Dsig.Compiler.SlabPlanC.planEvalC_eq Dsig.Compiler.SlabPlanC.poolC_spec
  Dsig.Compiler.SlabPlanC.GSt.fold_spec Dsig.Compiler.SlabPlanC.placeC_eq
  Dsig.Compiler.SlabPlanC.keyOfC_eq Dsig.Compiler.SlabPlanC.planKey_map
  Dsig.Compiler.SlabPlanC.pow2_codeKeys Dsig.Compiler.SlabPlanC.aligned_codeKeys
  Dsig.Compiler.SlabPlanC.pieces_codeKeys
