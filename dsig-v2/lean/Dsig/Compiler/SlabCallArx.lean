import Dsig.Compiler.SlabArx
import Dsig.Compiler.SlabCall

/-!
# `Dsig.Compiler.SlabCallArx` — an add-rotate-xor block is a call block

`SlabArx.ArxBlock` (a program and, per instance, the words of its inputs and outputs) is the
call of one declared coprocessor: `arxCo width prog`, whose relation is "the low `width` bits of
the output words are `prog.eval` of the low `width` bits of the input words", with the program's
`ARXP` bytes as its parameters. `ofSlabArx c` is a `SlabArxCircuit` as a `SlabCall.Circuit`, and
`ofSlabArx_sat` says the two have the same satisfying witnesses, so every theorem about a
`SlabArxCircuit` (`SlabArx.sha256_sound`, the bank step's, ...) is a theorem about its
`SlabCall.encode` bytes, which `dsig_slab::slab_circuit` loads under the tag `arx`.

`ofArxBlock` writes the instances as strided families (`group`): consecutive instances whose port
words advance by the same stride on every port are one family, so `n` regular compressions cost
one family's bytes, not `n`. `group_expand` says the families list exactly the instances, in
order, so the call block means the same thing (`sat_iff_expand`) and the instance order the
prover and `SlabCallDefer.CallBlock.ports` see is unchanged.
-/

namespace Dsig.Compiler.SlabCall

open Dsig.Compiler.SlabArx

set_option autoImplicit false

/-- A batched add-rotate-xor program as a declared coprocessor. -/
def arxCo (width : Nat) (prog : Arx.Prog width) : Coprocessor where
  tag := "arx"
  params := (Arx.encode prog).data.toList
  ins := prog.inputs
  outs := prog.outputs.length
  Rel := fun i o => o.map (·.setWidth width) = prog.eval (i.map (·.setWidth width))

/-! ## Strided families from an instance list -/

/-- The instances a family stands for, in order. -/
def Family.expand (f : Family) : List (List Nat × List Nat) :=
  (List.range f.count).map fun r => (f.inWords r, f.outWords r)

def expandAll (fs : List Family) : List (List Nat × List Nat) := fs.flatMap Family.expand

/-- A call block is satisfied exactly when every instance its families stand for is in the
relation. -/
theorem sat_iff_expand (co : Coprocessor) (fs : List Family) (w : Nat → BitVec 64) :
    CallBlock.Sat ⟨co, fs⟩ w ↔ ∀ p ∈ expandAll fs, co.Rel (p.1.map w) (p.2.map w) := by
  unfold CallBlock.Sat expandAll Family.expand
  constructor
  · intro h p hp
    obtain ⟨f, hf, hp⟩ := List.mem_flatMap.1 hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
    exact h f hf r (List.mem_range.1 hr)
  · intro h f hf r hr
    exact h _ (List.mem_flatMap.2 ⟨f, hf, List.mem_map.2 ⟨r, List.mem_range.2 hr, rfl⟩⟩)

/-- Per-port strides from `a` to `b`, when every port advances. -/
def portStrides (a b : List Nat) : Option (List Nat) :=
  if a.length = b.length ∧ (List.zip a b).all (fun p => decide (p.1 ≤ p.2)) then
    some ((List.zip a b).map fun p => p.2 - p.1)
  else none

/-- How many leading instances of `rest` continue the progression from `x` with strides `si`,
`so` (instance `k` of `rest` is step `k + 1`). -/
def runLength (x : List Nat × List Nat) (si so : List Nat) :
    Nat → List (List Nat × List Nat) → Nat
  | _, [] => 0
  | k, y :: ys =>
    if y = ((List.zip x.1 si).map fun p => p.1 + (k + 1) * p.2,
        (List.zip x.2 so).map fun p => p.1 + (k + 1) * p.2) then 1 + runLength x si so (k + 1) ys
    else 0

/-- Greedy runs of a progression; `fuel` bounds the recursion. -/
def groupRuns : Nat → List (List Nat × List Nat) → List Family
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, x :: rest =>
    match rest with
    | [] => [Family.one x.1 x.2]
    | y :: _ =>
      match portStrides x.1 y.1, portStrides x.2 y.2 with
      | some si, some so =>
        let n := runLength x si so 0 rest
        ⟨n + 1, List.zip x.1 si, List.zip x.2 so⟩ :: groupRuns fuel (rest.drop n)
      | _, _ => Family.one x.1 x.2 :: groupRuns fuel rest

/-- **The instances as strided families**, checked: the greedy runs when they expand to exactly
the instance list, one family per instance otherwise. -/
def group (xs : List (List Nat × List Nat)) : List Family :=
  if expandAll (groupRuns xs.length xs) = xs then groupRuns xs.length xs
  else xs.map fun x => Family.one x.1 x.2

theorem expand_one (ins outs : List Nat) : (Family.one ins outs).expand = [(ins, outs)] := by
  simp [Family.expand, Family.one, Family.inWords, Family.outWords, portWord, Function.comp_def]

/-- **The families stand for exactly the instances, in order.** -/
theorem group_expand (xs : List (List Nat × List Nat)) : expandAll (group xs) = xs := by
  unfold group
  split
  · assumption
  · simp only [expandAll, List.flatMap_map, expand_one]
    induction xs with
    | nil => rfl
    | cons x xs ih => simp

def ofArxBlock (b : ArxBlock) : CallBlock :=
  ⟨arxCo b.width b.prog, group b.instances⟩

def ofSlabArx (c : SlabArxCircuit) : Circuit := ⟨c.base, c.arx.map ofArxBlock⟩

theorem ofArxBlock_sat (b : ArxBlock) (w : Nat → BitVec 64) : (ofArxBlock b).Sat w ↔ b.Sat w := by
  unfold ofArxBlock ArxBlock.Sat
  rw [sat_iff_expand, group_expand]
  have e : ∀ l : List Nat, (l.map w).map (·.setWidth b.width) = l.map (low b.width w) := fun l => by
    simp [low, List.map_map, Function.comp_def]
  constructor
  · intro h x hx
    have := h x hx
    show x.2.map (low b.width w) = b.prog.eval (x.1.map (low b.width w))
    rw [← e, ← e]
    exact this
  · intro h x hx
    show (x.2.map w).map (·.setWidth b.width) = b.prog.eval ((x.1.map w).map (·.setWidth b.width))
    rw [e, e]
    exact h x hx

/-- **A slab circuit with arx blocks and its call form have the same satisfying witnesses.** -/
theorem ofSlabArx_sat (c : SlabArxCircuit) (pubIo : List (BitVec 64)) (w : Nat → BitVec 64) :
    (ofSlabArx c).Sat pubIo w ↔ c.Sat pubIo w := by
  unfold Circuit.Sat SlabArxCircuit.Sat ofSlabArx
  constructor
  · rintro ⟨hb, hc⟩
    exact ⟨hb, fun b hb' => (ofArxBlock_sat b w).1 (hc _ (List.mem_map.2 ⟨b, hb', rfl⟩))⟩
  · rintro ⟨hb, hc⟩
    refine ⟨hb, fun b hb' => ?_⟩
    obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 hb'
    exact (ofArxBlock_sat b0 w).2 (hc b0 hb0)

end Dsig.Compiler.SlabCall
