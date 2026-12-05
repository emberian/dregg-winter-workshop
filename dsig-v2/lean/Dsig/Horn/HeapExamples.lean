import Dsig.Horn.Heap

/-! # Why the heap rules must be linear, and a program the circuit runs

`uafProg` allocates a cell, frees it, then loads from it: a use after free. Read as positive
Datalog (`contract`: each linear rule becomes one Datalog rule per conclusion, with the linear
premises kept as ordinary premises), the rules derive that the program reaches its `halt`
(`datalog_reading_accepts_use_after_free`): the freed `pt` fact is still there to load from. Read
linearly, no run reaches the halt (`linear_rejects_use_after_free`), because `heap_sound` turns any
such run into a machine run, and the machine is stuck at the load.

`safeProg` is the fixture the circuit proves: allocate, store, load back, free, halt. -/
namespace Dsig.Horn.Heap

open Dsig.Datalog.Positive Dsig.Horn.Linear

set_option autoImplicit false

/-- The rules with contraction and weakening: linear premises are kept, conclusions added. -/
def contract (P : LProgram) : Program :=
  ⟨P.width, P.rules.flatMap fun r => r.prod.map fun h => ⟨h, r.pers ++ r.cons⟩⟩

def uafProg : List Instr := [.alloc 0, .free 0, .load 1 0, .halt]
def uafStart : Mach := ⟨0, [0, 0], [none]⟩

def envOfList (l : List Nat) : Nat → Nat := fun i => l.getD i 0

theorem mem_contract {r : LRule} (hr : r ∈ heapProg.rules) {h : Atom} (hh : h ∈ r.prod) :
    (⟨h, r.pers ++ r.cons⟩ : Rule) ∈ (contract heapProg).rules :=
  List.mem_flatMap.2 ⟨r, hr, List.mem_map.2 ⟨h, hh, rfl⟩⟩

/-- Read as positive Datalog, the heap rules let `uafProg` load from its freed cell and halt. -/
theorem datalog_reading_accepts_use_after_free :
    Derives (contract heapProg) (progEdb uafProg ++ enc uafStart) (mk pcR [3]) := by
  let E := progEdb uafProg ++ enc uafStart
  have edb : ∀ f, f ∈ E → Derives (contract heapProg) E f := fun f hf => .edb hf
  -- alloc 0 at pc 0, taking cell 0: K = 0, N = 1, A = 0, L = 0, X = 0
  let e1 := envOfList [0, 1, 0, 0, 0, 0, 0]
  have body1 : ∀ a ∈ allocRule.pers ++ allocRule.cons, Derives (contract heapProg) E (a.ground W e1) := by
    intro a ha
    simp only [allocRule, insA, pcA, freeA, regA, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> exact edb _ (by decide)
  have pc1 : Derives (contract heapProg) E (mk pcR [1]) := by
    have := Derives.fire (P := contract heapProg) e1 (mem_contract (List.mem_cons_self) (List.mem_cons_self)) body1
    exact this
  have pt0 : Derives (contract heapProg) E (mk ptR [0, 0]) := by
    have := Derives.fire (P := contract heapProg) e1
      (mem_contract (List.mem_cons_self) (List.mem_cons_of_mem _ List.mem_cons_self)) body1
    exact this
  -- free 0 at pc 1: K = 1, N = 2, A = 0, L = 0, V = 0
  let e2 := envOfList [1, 2, 0, 0, 0, 0, 0]
  have pc2 : Derives (contract heapProg) E (mk pcR [2]) := by
    have := Derives.fire (P := contract heapProg) e2
      (mem_contract (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self) (by
        intro a ha
        simp only [freeRule, insA, pcA, regA, ptA, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl
        · exact edb _ (by decide)
        · exact pc1
        · exact edb _ (by decide)
        · exact pt0)
    exact this
  -- load 1 0 at pc 2, through the freed cell 0: K = 2, N = 3, A = 1, B = 0, L = 0, V = 0, X = 0
  let e3 := envOfList [2, 3, 1, 0, 0, 0, 0]
  have := Derives.fire (P := contract heapProg) e3
    (mem_contract (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) List.mem_cons_self) (by
      intro a ha
      simp only [loadRule, insA, pcA, regA, ptA, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl
      · exact edb _ (by decide)
      · exact pc2
      · exact edb _ (by decide)
      · exact edb _ (by decide)
      · exact pt0)
  exact this

def uaf1 : Mach := ⟨1, [0, 0], [some 0]⟩
def uaf2 : Mach := ⟨2, [0, 0], [none]⟩

theorem uaf_step {s s' : Mach} (hs : s = uafStart ∨ s = uaf1 ∨ s = uaf2) (h : MStep uafProg s s') :
    s' = uaf1 ∨ s' = uaf2 := by
  rcases hs with rfl | rfl | rfl
  · cases h with
    | alloc hi _ hl _ =>
      simp only [uafProg, uafStart] at hi hl
      cases hi
      have : _ = 0 := Nat.lt_one_iff.1 hl
      subst this
      exact .inl rfl
    | free hi => simp [uafProg, uafStart] at hi
    | load hi => simp [uafProg, uafStart] at hi
    | store hi => simp [uafProg, uafStart] at hi
    | goto hi => simp [uafProg, uafStart] at hi
  · cases h with
    | free hi _ _ =>
      simp only [uafProg, uaf1] at hi
      cases hi
      exact .inr rfl
    | alloc hi => simp [uafProg, uaf1] at hi
    | load hi => simp [uafProg, uaf1] at hi
    | store hi => simp [uafProg, uaf1] at hi
    | goto hi => simp [uafProg, uaf1] at hi
  · cases h with
    | load hi _ _ hv =>
      simp only [uafProg, uaf2] at hi
      cases hi
      simp [uaf2, Mach.cell, Mach.reg] at hv
    | alloc hi => simp [uafProg, uaf2] at hi
    | free hi => simp [uafProg, uaf2] at hi
    | store hi => simp [uafProg, uaf2] at hi
    | goto hi => simp [uafProg, uaf2] at hi

theorem uaf_reach {s t : Mach} (h : MStar uafProg s t) :
    (s = uafStart ∨ s = uaf1 ∨ s = uaf2) → (t = uafStart ∨ t = uaf1 ∨ t = uaf2) := by
  induction h with
  | refl => exact id
  | step hst _ ih => exact fun hs => ih ((uaf_step hs hst).elim (fun h => .inr (.inl h)) (fun h => .inr (.inr h)))

/-- Read linearly, no run of `uafProg` from its start reaches its `halt` at pc 3. -/
theorem linear_rejects_use_after_free (t : Mach) (ht : t.pc = 3) :
    ¬ Reaches heapProg (progEdb uafProg) (enc uafStart) (enc t) := by
  intro h
  rcases uaf_reach (heap_sound _ _ _ h) (.inl rfl) with rfl | rfl | rfl <;> simp [uafStart, uaf1, uaf2] at ht

/-- The fixture: allocate a cell into r0, store r1 there, load it back into r2, free it, halt. -/
def safeProg : List Instr := [.alloc 0, .store 0 1, .load 2 0, .free 0, .halt]
def safeStart : Mach := ⟨0, [0, 7, 0], [none, none]⟩
def safeEnd : Mach := ⟨4, [0, 7, 7], [none, none]⟩

end Dsig.Horn.Heap
