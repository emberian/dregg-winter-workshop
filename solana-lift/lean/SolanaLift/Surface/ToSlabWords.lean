-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Surface.ToSlabTop

/-!
# A program on given words, by the kernel

The compiler folds constants, so on a region whose every word is given it is an interpreter that makes no rows.
`Program.evalWords` is the region it leaves, and `Program.refusesWords` says that it refuses; the theorems about the
compiler make both facts about the program's meaning, which `decide +kernel` can then settle for a call: the memory of the
meaning is an array of bytes, on which the kernel is too slow. `Program.compilesTo` is the compiler itself, on the words of a
layout: that it gives a circuit, and how large, the kernel settles too.
-/

namespace SolanaLift.Surface
open Trjitt.Sbpf Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler
open Dsig.Compiler.WRegion.Slab
open SolanaLift.Asm (Flat)
open ToSlab

set_option autoImplicit false

/-- The compiler on given words. -/
def Program.onWords (p : Program) (N : Nat) (l : List (BitVec 64)) : Except String (ToSlab.Out (l.map SlabLin.const)) :=
  stepOf _ N p.body 0 (SlabLin.const ones) ⟨(List.range p.vars).map fun x => some (SlabLin.const (start x).toBitVec), []⟩ { next := 0 }

/-- The words `cs`, the first at place `k`, with what was written since. -/
def ToSlab.Over.walk (O : ToSlab.Over) : Nat → List SlabLin → List SlabLin
  | _, [] => []
  | k, c :: cs => (match O.find k with | some v => v | none => c) :: walk O (k + 1) cs

theorem walk_get (O : Over) : ∀ (cs : List SlabLin) (k i : Nat), (O.walk k cs)[i]? = (cs[i]?).map fun c => match O.find (k + i) with | some v => v | none => c
  | [], _, _ => rfl
  | c :: cs, k, 0 => rfl
  | c :: cs, k, i + 1 => by
    rw [ToSlab.Over.walk, List.getElem?_cons_succ, walk_get O cs (k + 1) i, List.getElem?_cons_succ, show k + 1 + i = k + (i + 1) by omega]

theorem walk_eq (B : List SlabLin) (O : Over) : O.walk 0 B = O.list B := by
  apply List.ext_getElem?
  intro i
  rw [walk_get, ToSlab.Over.list, List.getElem?_map, Nat.zero_add]
  by_cases h : i < B.length
  · rw [List.getElem?_range h, List.getElem?_eq_getElem h]
    show some _ = some (ToSlab.Over.at B O i)
    unfold ToSlab.Over.at
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [List.length_range]; omega)]; rfl

def consts : List SlabLin → Option (List (BitVec 64))
  | [] => some []
  | c :: cs => (const? c).bind fun v => (consts cs).map (v :: ·)

/-- The region after a call on the region `l`, if the program accepts it. -/
def Program.evalWords (p : Program) (N : Nat) (l : List (BitVec 64)) : Option (List (BitVec 64)) :=
  match p.onWords N l with
  | .ok (some (σ, t), s) => if const? t = some ones ∧ s.rows.isEmpty ∧ s.muls.isEmpty ∧ s.reads.isEmpty then consts (σ.mem.walk 0 (l.map SlabLin.const)) else none
  | _ => none

/-- The program refuses the region `l`, or needs more than `N` rounds of a loop. -/
def Program.refusesWords (p : Program) (N : Nat) (l : List (BitVec 64)) : Bool :=
  match p.onWords N l with
  | .ok (_, s) => s.rows.any fun r => const? r.a == some ones && const? r.b == some ones && r.c == SlabLin.zero
  | _ => false

theorem consts_eval (w : Wit) : ∀ {cs : List SlabLin} {l : List (BitVec 64)}, consts cs = some l → (cs.map fun c => c.eval w) = l
  | [], _, h => by cases h; rfl
  | c :: cs, l, h => by
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨l', hl, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [List.map_cons, const?_eval hv, consts_eval w hl]

section
variable {p : Program} {N : Nat} {l : List (BitVec 64)} {G : GuestMem}

theorem onWords_runs (F : Flat G) (hG : G.input.data.size = 8 * l.length) {o : ToSlab.Out (l.map SlabLin.const)} (h : p.onWords N l = .ok o) :
    Runs (fun _ => True) (SlabLin.const ones) { next := 0 } o.2 (ToSlab.Good (p.body.eval noCalls N start (upI G (memOf l))))
      (Post G o.1 (p.body.eval noCalls N start (upI G (memOf l)))) := by
  have none_ : ∀ (x : Var) (v : SlabLin), ((List.range p.vars).map fun x => some (SlabLin.const (start x).toBitVec)).getD x none = some v → v = SlabLin.const (start x).toBitVec := fun x v hv => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map] at hv
    cases hx : (List.range p.vars)[x]? with
    | none => rw [hx] at hv; cases hv
    | some y =>
      rw [hx] at hv
      cases hv
      have := (List.getElem?_eq_some_iff.mp hx).2
      rw [List.getElem_range] at this
      rw [this]
  refine ((stepOf_execs F N p.body 0) h (start_inv 0) (bounded_const _ _) ⟨fun x v hv => by rw [none_ x v hv]; exact bounded_const _ _, fun i => ?_⟩).2
    start _ (fun _ => True) (fun _ _ _ _ => trivial) fun w _ => ⟨fun x v hv => by rw [none_ x v hv]; rfl, by rw [Sym.list, list_nil, List.length_map]; exact hG, ?_⟩
  · exact AllB.getD (fun c hc => by obtain ⟨v, _, rfl⟩ := List.mem_map.mp hc; exact bounded_const _ _) i
  · rw [Sym.list, list_nil, List.map_map]
    exact congrArg (fun l => upI G (memOf l)) (List.map_id l).symm

theorem Program.evalWords_meaning (F : Flat G) (hG : G.input.data.size = 8 * l.length) {l' : List (BitVec 64)} (h : p.evalWords N l = some l') :
    p.meaning noCalls N (upI G (memOf l)) = .ok (upI G (memOf l')) := by
  unfold Program.evalWords at h
  split at h
  · rename_i σ t s ho
    rw [Option.ite_none_right_eq_some] at h
    obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
    have q := (onWords_runs F hG ho).sound (fun _ => 0#64) ⟨fun r hr => (by rw [List.isEmpty_iff.mp h2] at hr; cases hr),
      fun r hr => (by rw [List.isEmpty_iff.mp h3] at hr; cases hr), fun r hr => by rw [List.isEmpty_iff.mp h4] at hr; cases hr⟩ (eval_const _ _) trivial
    rw [Post, ite_eq_left (by rw [const?_eval h1]; decide)] at q
    obtain ⟨M, q1, _, q2⟩ := q
    rw [show σ.mem.walk 0 (l.map SlabLin.const) = σ.list from walk_eq _ _] at h5
    rw [meaning_ok, q1, q2, consts_eval _ h5]
  · cases h

theorem Program.refusesWords_meaning (F : Flat G) (hG : G.input.data.size = 8 * l.length) (h : p.refusesWords N l = true) (M : GuestMem) :
    p.meaning noCalls N (upI G (memOf l)) ≠ .ok M := fun e => by
  unfold Program.refusesWords at h
  split at h
  · rename_i x s ho
    obtain ⟨w, _, k⟩ := (onWords_runs F hG ho).complete (fun _ => 0#64) ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), fun _ h => nomatch h⟩
      ⟨.inr (eval_const _ _), fun _ => ⟨trivial, .inr ⟨M, meaning_ok.mp e⟩⟩⟩
    obtain ⟨r, hr, c⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, beq_iff_eq] at c
    have := k.rows r hr
    rw [SlabAndRow.Sat, const?_eval c.1.1, const?_eval c.1.2, c.2, eval_zero] at this
    exact absurd this (by decide)
  · cases h
end

/-- A memory with room for `n` words of input and nothing else. -/
def blank (n : Nat) : GuestMem :=
  { rodata := ⟨0, .empty, false⟩, stack := ⟨0x200000000, .empty, true⟩, heap := ⟨0x300000000, .empty, true⟩, input := ⟨0x400000000, bytesOf (fun _ => 0#64) n, true⟩ }

theorem blank_flat {n : Nat} (h : 8 * n + 8 ≤ 2 ^ 32) : Flat (blank n) ∧ (blank n).input.data.size = 8 * n :=
  have e : ByteArray.empty.size + 8 ≤ 2 ^ 32 := by decide
  ⟨⟨rfl, rfl, rfl, rfl, rfl, e, e, e, by rw [blank, bytesOf_size]; exact h, rfl, rfl, rfl⟩, bytesOf_size _ _⟩

section
variable {p : Program} {N : Nat} {L : Layout} {c : SlabCall.Circuit} {ds : List SlabCall.Def} {as pre post : List (BitVec 64)}

/-- A call that the interpreter carries through: the run of the circuit's order satisfies it, and no other state after the
call has a witness. -/
theorem Program.accepts_words (h : p.compileSlab N L = .ok (c, ds)) (hL : 8 * L.length + 8 ≤ 2 ^ 32) (ha : as.length = L.args) (hp : pre.length = L.states)
    (hq : post.length = L.states) (e : p.evalWords N (L.words as pre) = some (L.words as post)) :
    c.Sat (as ++ pre ++ post) (slabRun c ds (as ++ pre)) ∧ ∀ post', post'.length = L.states → post' ≠ post → ¬ ∃ w, c.Sat (as ++ pre ++ post') w := by
  obtain ⟨F, hG⟩ := blank_flat hL
  have m := evalWords_meaning F (by rw [Layout.words_length]; exact hG) e
  exact ⟨(compileSlab_witness h F hG ha hp hq).mpr m, fun _ hq' d => compileSlab_tampered h F hG ha hp hq m hq' d⟩

/-- A call that the interpreter refuses has no witness. -/
theorem Program.refuses_words (h : p.compileSlab N L = .ok (c, ds)) (hL : 8 * L.length + 8 ≤ 2 ^ 32) (ha : as.length = L.args) (hp : pre.length = L.states)
    (e : p.refusesWords N (L.words as pre) = true) (post : List (BitVec 64)) (hq : post.length = L.states) : ¬ ∃ w, c.Sat (as ++ pre ++ post) w := by
  obtain ⟨F, hG⟩ := blank_flat hL
  exact compileSlab_refused h F hG ha hp hq (refusesWords_meaning F (by rw [Layout.words_length]; exact hG) e)
end

/-! ## That there is a circuit -/

/-- The compiler gives a circuit, with at most `rows` AND rows and `muls` products. -/
def Program.compilesTo (p : Program) (N : Nat) (L : Layout) (rows muls : Nat) : Bool :=
  match p.compileSlab N L with
  | .ok (c, _) => decide (c.base.andRows.length ≤ rows) && decide (c.base.mulRows.length ≤ muls)
  | .error _ => false

theorem Program.compilesTo_ok {p : Program} {N : Nat} {L : Layout} {rows muls : Nat} (h : p.compilesTo N L rows muls = true) :
    ∃ c ds, p.compileSlab N L = .ok (c, ds) ∧ c.base.andRows.length ≤ rows ∧ c.base.mulRows.length ≤ muls := by
  unfold Program.compilesTo at h
  split at h
  · rename_i c ds e
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    exact ⟨c, ds, e, h⟩
  · cases h

#assert_std_axioms Program.accepts_words Program.refuses_words Program.compilesTo_ok

end SolanaLift.Surface
