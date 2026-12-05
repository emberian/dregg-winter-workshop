import Dsig.Horn.Linear

/-! # Heap programs as linear Horn clauses

A small heap machine: a program counter, registers holding naturals, and a heap of cells that are
either allocated (`some v`) or free (`none`). `alloc` takes any free cell, `free` returns an
allocated one, `load` and `store` go through a register holding a cell's address. `MStep` is the
machine's own semantics: every heap access requires the cell to be allocated, so a run of
`MStep` is memory-safe (no use after free, no double free, no access to an unallocated cell).

`heapProg` encodes the machine as seven linear Horn rules in the style of separation logic's small
axioms (one per instruction, plus `load r r` and `store r r`, whose single register fact is consumed
once): a state is the multiset `enc s` holding one fact per key: `pc(k)`, `reg(r, v)` for every
register, and `pt(l, v)` (allocated) or `free(l)` for every cell. Each instruction consumes the
facts of the keys it touches and produces their new facts. The frame (every other key) is left
alone, which is the frame rule. The program text is the persistent EDB `progEdb`.

`heap_sound`: a linear run from `enc s` to `enc t` is a run of the machine from `s` to `t`.
`datalog_reading_accepts_use_after_free` shows why the rules must be linear: read as positive
Datalog, so that a fact is never used up, the same rules let a program load from a cell it has
freed and halt; `linear_rejects_use_after_free` shows the linear reading refuses that run. -/
namespace Dsig.Horn.Heap

open Dsig.Datalog.Positive Dsig.Horn.Linear

set_option autoImplicit false

/-! ## The machine -/

inductive Instr where
  | alloc (rd : Nat)
  | free (rs : Nat)
  | load (rd rs : Nat)
  | store (ra rv : Nat)
  | goto (t : Nat)
  | halt
  deriving Repr, DecidableEq

structure Mach where
  pc : Nat
  regs : List Nat
  heap : List (Option Nat)
  deriving Repr, DecidableEq

def Mach.reg (s : Mach) (r : Nat) : Nat := s.regs.getD r 0
def Mach.cell (s : Mach) (l : Nat) : Option Nat := s.heap.getD l none

inductive MStep (prog : List Instr) : Mach → Mach → Prop where
  | alloc {s : Mach} {rd l : Nat} : prog[s.pc]? = some (.alloc rd) → rd < s.regs.length →
      l < s.heap.length → s.cell l = none →
      MStep prog s ⟨s.pc + 1, s.regs.set rd l, s.heap.set l (some 0)⟩
  | free {s : Mach} {rs v : Nat} : prog[s.pc]? = some (.free rs) → rs < s.regs.length →
      s.cell (s.reg rs) = some v →
      MStep prog s ⟨s.pc + 1, s.regs, s.heap.set (s.reg rs) none⟩
  | load {s : Mach} {rd rs v : Nat} : prog[s.pc]? = some (.load rd rs) → rd < s.regs.length →
      rs < s.regs.length → s.cell (s.reg rs) = some v →
      MStep prog s ⟨s.pc + 1, s.regs.set rd v, s.heap⟩
  | store {s : Mach} {ra rv v : Nat} : prog[s.pc]? = some (.store ra rv) → ra < s.regs.length →
      rv < s.regs.length → s.cell (s.reg ra) = some v →
      MStep prog s ⟨s.pc + 1, s.regs, s.heap.set (s.reg ra) (some (s.reg rv))⟩
  | goto {s : Mach} {t : Nat} : prog[s.pc]? = some (.goto t) → MStep prog s ⟨t, s.regs, s.heap⟩

inductive MStar (prog : List Instr) : Mach → Mach → Prop where
  | refl (s : Mach) : MStar prog s s
  | step {s t u : Mach} : MStep prog s t → MStar prog t u → MStar prog s u

/-! ## Facts -/

/-- Every fact has five arguments, zero-padded, as `Atom.ground 5` produces. -/
def W : Nat := 5

def mk (rel : Nat) (args : List Nat) : Fact := (rel, (List.range W).map fun j => args.getD j 0)

def pcR : Nat := 1
def regR : Nat := 2
def ptR : Nat := 3
def freeR : Nat := 4
def insR : Nat := 5

theorem mk_inj {r r' : Nat} {a a' : List Nat} (hl : a.length = a'.length) (h5 : a.length ≤ W)
    (h : mk r a = mk r' a') : r = r' ∧ a = a' := by
  simp only [mk, Prod.mk.injEq] at h
  refine ⟨h.1, List.ext_getElem hl fun j h1 h2 => ?_⟩
  have := congrArg (fun l => l[j]?) h.2
  simp only [List.getElem?_map, List.getElem?_range (Nat.lt_of_lt_of_le h1 h5), Option.map_some,
    Option.some.injEq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2, Option.getD_some] at this
  exact this

theorem mk_rel {r r' : Nat} {a a' : List Nat} (h : mk r a = mk r' a') : r = r' := congrArg Prod.fst h

/-! ## The encoding -/

inductive Key where
  | pc
  | reg (r : Nat)
  | cell (l : Nat)
  deriving Repr, DecidableEq

def keys (s : Mach) : List Key :=
  .pc :: ((List.range s.regs.length).map Key.reg ++ (List.range s.heap.length).map Key.cell)

def factOf (s : Mach) : Key → Fact
  | .pc => mk pcR [s.pc]
  | .reg r => mk regR [r, s.reg r]
  | .cell l => match s.cell l with
    | some v => mk ptR [l, v]
    | none => mk freeR [l]

def keyOf (f : Fact) : Key :=
  if f.1 = pcR then .pc else if f.1 = regR then .reg (f.2.getD 0 0) else .cell (f.2.getD 0 0)

theorem keyOf_factOf (s : Mach) (k : Key) : keyOf (factOf s k) = k := by
  cases k with
  | pc => rfl
  | reg r => rfl
  | cell l => simp only [factOf]; cases s.cell l <;> rfl

def enc (s : Mach) : List Fact := (keys s).map (factOf s)

theorem keys_nodup (s : Mach) : (keys s).Nodup := by
  unfold keys
  refine List.nodup_cons.2 ⟨by simp, List.nodup_append.2 ⟨?_, ?_, ?_⟩⟩
  · exact List.Pairwise.map _ (fun _ _ h e => h (Key.reg.inj e)) List.nodup_range
  · exact List.Pairwise.map _ (fun _ _ h e => h (Key.cell.inj e)) List.nodup_range
  · intro a ha b hb hab
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 ha
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hb
    cases hab

theorem map_keyOf_enc (s : Mach) : (enc s).map keyOf = keys s := by
  unfold enc; rw [List.map_map]
  conv => rhs; rw [← List.map_id (keys s)]
  exact List.map_congr_left fun k _ => keyOf_factOf s k

/-- A state splits into the facts of some distinct keys and the facts of the rest. -/
theorem enc_split (s : Mach) {ks : List Key} (hks : ks.Nodup) (hsub : ∀ k ∈ ks, k ∈ keys s) :
    (enc s).Perm (ks.map (factOf s) ++ ((keys s).filter fun k => k ∉ ks).map (factOf s)) := by
  have h1 : ((keys s).filter fun k => k ∈ ks).Perm ks :=
    (List.perm_ext_iff_of_nodup ((keys_nodup s).sublist List.filter_sublist) hks).2 fun k => by
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨hsub k h, h⟩⟩
  have h2 := (List.filter_append_perm (fun k => decide (k ∈ ks)) (keys s)).symm
  unfold enc
  refine (h2.map (factOf s)).trans ?_
  rw [List.map_append]
  refine (h1.map (factOf s)).append_right _ |>.trans ?_
  simp only [Bool.not]
  exact List.Perm.refl _

theorem mem_keys_reg {s : Mach} {r : Nat} : Key.reg r ∈ keys s ↔ r < s.regs.length := by
  simp [keys]

theorem mem_keys_cell {s : Mach} {l : Nat} : Key.cell l ∈ keys s ↔ l < s.heap.length := by
  simp [keys]

theorem mem_enc {s : Mach} {f : Fact} (h : f ∈ enc s) : ∃ k ∈ keys s, factOf s k = f := List.mem_map.1 h

theorem mem_pc {s : Mach} {k : Nat} (h : mk pcR [k] ∈ enc s) : s.pc = k := by
  obtain ⟨key, -, he⟩ := mem_enc h
  cases key with
  | pc =>
    have he' : mk pcR [s.pc] = mk pcR [k] := he
    have := (mk_inj (a := [s.pc]) (a' := [k]) rfl (by simp [W]) he').2
    simpa using this
  | reg r => exact absurd (mk_rel he) (by decide)
  | cell l =>
    simp only [factOf] at he
    split at he <;> exact absurd (mk_rel he) (by decide)

theorem mem_reg {s : Mach} {r x : Nat} (h : mk regR [r, x] ∈ enc s) : r < s.regs.length ∧ s.reg r = x := by
  obtain ⟨key, hk, he⟩ := mem_enc h
  cases key with
  | pc => exact absurd (mk_rel he) (by decide)
  | reg r' =>
    have he' : mk regR [r', s.reg r'] = mk regR [r, x] := he
    have := (mk_inj (a := [r', s.reg r']) (a' := [r, x]) rfl (by simp [W]) he').2
    simp only [List.cons.injEq] at this
    obtain ⟨rfl, rfl, -⟩ := this
    exact ⟨mem_keys_reg.1 hk, rfl⟩
  | cell l =>
    simp only [factOf] at he
    split at he <;> exact absurd (mk_rel he) (by decide)

theorem mem_pt {s : Mach} {l v : Nat} (h : mk ptR [l, v] ∈ enc s) : l < s.heap.length ∧ s.cell l = some v := by
  obtain ⟨key, hk, he⟩ := mem_enc h
  cases key with
  | pc => exact absurd (mk_rel he) (by decide)
  | reg r => exact absurd (mk_rel he) (by decide)
  | cell l' =>
    simp only [factOf] at he
    split at he
    · rename_i v' hv
      have := (mk_inj (a := [l', v']) (a' := [l, v]) rfl (by simp [W]) he).2
      simp only [List.cons.injEq] at this
      obtain ⟨rfl, rfl, -⟩ := this
      exact ⟨mem_keys_cell.1 hk, hv⟩
    · exact absurd (mk_rel he) (by decide)

theorem mem_free {s : Mach} {l : Nat} (h : mk freeR [l] ∈ enc s) : l < s.heap.length ∧ s.cell l = none := by
  obtain ⟨key, hk, he⟩ := mem_enc h
  cases key with
  | pc => exact absurd (mk_rel he) (by decide)
  | reg r => exact absurd (mk_rel he) (by decide)
  | cell l' =>
    simp only [factOf] at he
    split at he
    · exact absurd (mk_rel he) (by decide)
    · rename_i hv
      have := (mk_inj (a := [l']) (a' := [l]) rfl (by simp [W]) he).2
      simp only [List.cons.injEq] at this
      obtain ⟨rfl, -⟩ := this
      exact ⟨mem_keys_cell.1 hk, hv⟩

/-- **The frame rule.** If a linear step consumes the facts of keys `ks` from an encoded state and
`s'` differs from `s` only on `ks`, then the facts of `ks` in `s'` plus what was left is the
encoding of `s'`. The keys a step consumes are distinct. -/
theorem keyed_step {s s' : Mach} {M R : List Fact} {ks : List Key}
    (hM : M.Perm (enc s)) (hc : M.Perm (ks.map (factOf s) ++ R))
    (hkeys : keys s' = keys s) (hframe : ∀ k ∈ keys s, k ∉ ks → factOf s' k = factOf s k) :
    ks.Nodup ∧ (ks.map (factOf s') ++ R).Perm (enc s') := by
  have hcs := hc.symm.trans hM
  have hnd : ks.Nodup := by
    have := (hcs.map keyOf).nodup_iff.2 (by rw [map_keyOf_enc]; exact keys_nodup s)
    rw [List.map_append, List.map_map] at this
    have h2 := (List.nodup_append.1 this).1
    rwa [show (keyOf ∘ factOf s) = id from funext (keyOf_factOf s), List.map_id] at h2
  have hsub : ∀ k ∈ ks, k ∈ keys s := fun k hk => by
    obtain ⟨k', hk', he⟩ := mem_enc (hcs.subset (List.mem_append_left _ (List.mem_map.2 ⟨k, hk, rfl⟩)))
    rw [← keyOf_factOf s k, ← he, keyOf_factOf]; exact hk'
  refine ⟨hnd, ?_⟩
  have hR : R.Perm (((keys s).filter fun k => k ∉ ks).map (factOf s)) :=
    (List.perm_append_left_iff _).1 (hcs.trans (enc_split s hnd hsub))
  have hs' := enc_split s' hnd (fun k hk => hkeys ▸ hsub k hk)
  rw [hkeys] at hs'
  refine (hR.append_left _).trans (List.Perm.trans ?_ hs'.symm)
  refine List.Perm.append_left _ (List.Perm.of_eq (List.map_congr_left fun k hk => ?_))
  have hk := List.mem_filter.1 hk
  exact (hframe k hk.1 (by simpa using hk.2)).symm

/-! ## The rules

Variables: `K = 0` (this pc), `N = 1` (next pc), `A = 2`, `B = 3` (register operands),
`L = 4` (a cell), `V = 5` (its new or loaded value), `X = 6` (a value overwritten). -/

def v (i : Nat) : Term := .var i
def k (n : Nat) : Term := .const n

def insA (op : Nat) (a b : Term) : Atom := ⟨insR, [v 0, k op, a, b, v 1]⟩
def pcA (t : Term) : Atom := ⟨pcR, [t]⟩
def regA (r x : Term) : Atom := ⟨regR, [r, x]⟩
def ptA (l x : Term) : Atom := ⟨ptR, [l, x]⟩
def freeA (l : Term) : Atom := ⟨freeR, [l]⟩

/-- `{pc K * free L * reg A _} alloc A {pc N * L ↦ 0 * reg A L}` -/
def allocRule : LRule :=
  ⟨[insA 1 (v 2) (k 0)], [pcA (v 0), freeA (v 4), regA (v 2) (v 6)], [pcA (v 1), ptA (v 4) (k 0), regA (v 2) (v 4)]⟩
/-- `{pc K * reg A L * L ↦ _} free A {pc N * reg A L * free L}` -/
def freeRule : LRule :=
  ⟨[insA 2 (v 2) (k 0)], [pcA (v 0), regA (v 2) (v 4), ptA (v 4) (v 5)], [pcA (v 1), regA (v 2) (v 4), freeA (v 4)]⟩
/-- `{pc K * reg A _ * reg B L * L ↦ V} load A B {pc N * reg A V * reg B L * L ↦ V}` -/
def loadRule : LRule :=
  ⟨[insA 3 (v 2) (v 3)], [pcA (v 0), regA (v 2) (v 6), regA (v 3) (v 4), ptA (v 4) (v 5)],
    [pcA (v 1), regA (v 2) (v 5), regA (v 3) (v 4), ptA (v 4) (v 5)]⟩
/-- `{pc K * reg A L * reg B V * L ↦ _} store A B {pc N * reg A L * reg B V * L ↦ V}` -/
def storeRule : LRule :=
  ⟨[insA 4 (v 2) (v 3)], [pcA (v 0), regA (v 2) (v 4), regA (v 3) (v 5), ptA (v 4) (v 6)],
    [pcA (v 1), regA (v 2) (v 4), regA (v 3) (v 5), ptA (v 4) (v 5)]⟩
/-- `{pc K} goto {pc N}` -/
def gotoRule : LRule := ⟨[insA 5 (k 0) (k 0)], [pcA (v 0)], [pcA (v 1)]⟩

/-- `{pc K * reg A L * L ↦ V} load A A {pc N * reg A V * L ↦ V}`: the address register is the
destination, so its fact is consumed once. -/
def loadSelfRule : LRule :=
  ⟨[insA 3 (v 2) (v 2)], [pcA (v 0), regA (v 2) (v 4), ptA (v 4) (v 5)], [pcA (v 1), regA (v 2) (v 5), ptA (v 4) (v 5)]⟩
/-- `{pc K * reg A L * L ↦ _} store A A {pc N * reg A L * L ↦ L}` -/
def storeSelfRule : LRule :=
  ⟨[insA 4 (v 2) (v 2)], [pcA (v 0), regA (v 2) (v 4), ptA (v 4) (v 6)], [pcA (v 1), regA (v 2) (v 4), ptA (v 4) (v 4)]⟩

def heapProg : LProgram :=
  ⟨W, [allocRule, freeRule, loadRule, storeRule, gotoRule, loadSelfRule, storeSelfRule]⟩

def insFact (pc : Nat) : Instr → Fact
  | .alloc rd => mk insR [pc, 1, rd, 0, pc + 1]
  | .free rs => mk insR [pc, 2, rs, 0, pc + 1]
  | .load rd rs => mk insR [pc, 3, rd, rs, pc + 1]
  | .store ra rv => mk insR [pc, 4, ra, rv, pc + 1]
  | .goto t => mk insR [pc, 5, 0, 0, t]
  | .halt => mk insR [pc, 6, 0, 0, 0]

/-- The program text as persistent facts. -/
def progEdb (prog : List Instr) : List Fact :=
  (List.range prog.length).map fun pc => insFact pc (prog.getD pc .halt)

theorem ground_eq (env : Nat → Nat) (rel : Nat) (ts : List Term) :
    Atom.ground W env ⟨rel, ts⟩ = mk rel (ts.map (Term.eval env)) := by
  unfold Atom.ground mk
  congr 1
  refine List.map_congr_left fun j _ => ?_
  simp only [Atom.termAt, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases ts[j]? <;> rfl

theorem mk_args (r : Nat) (a : List Nat) :
    (mk r a).2 = [a.getD 0 0, a.getD 1 0, a.getD 2 0, a.getD 3 0, a.getD 4 0] := rfl

theorem insFact_pc (pc : Nat) (i : Instr) : (insFact pc i).2.getD 0 0 = pc := by
  cases i <;> rfl

theorem mem_progEdb {prog : List Instr} {pc op a b n : Nat} (h : mk insR [pc, op, a, b, n] ∈ progEdb prog) :
    ∃ i, prog[pc]? = some i ∧ insFact pc i = mk insR [pc, op, a, b, n] := by
  obtain ⟨pc', hpc, he⟩ := List.mem_map.1 h
  have hpc := List.mem_range.1 hpc
  have hpc' : pc' = pc := by
    have := congrArg (fun f : Fact => f.2.getD 0 0) he
    simp only [insFact_pc] at this
    exact this
  subst hpc'
  refine ⟨_, ?_, he⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpc]
  simp

theorem insFact_args {pc op a b n : Nat} {i : Instr} (h : insFact pc i = mk insR [pc, op, a, b, n]) :
    (op = 1 → i = .alloc a ∧ b = 0 ∧ n = pc + 1) ∧ (op = 2 → i = .free a ∧ b = 0 ∧ n = pc + 1) ∧
      (op = 3 → i = .load a b ∧ n = pc + 1) ∧ (op = 4 → i = .store a b ∧ n = pc + 1) ∧
      (op = 5 → i = .goto n ∧ a = 0 ∧ b = 0) := by
  have h2 := congrArg Prod.snd h
  cases i <;> simp only [insFact, mk_args, List.getD_cons_zero, List.getD_cons_succ] at h2 <;>
    simp only [List.cons.injEq] at h2 <;> obtain ⟨-, rfl, rfl, rfl, rfl, -⟩ := h2 <;> simp

/-! ## One step -/

theorem getD_set_eq {α : Type} {l : List α} {i : Nat} {a d : α} (h : i < l.length) : (l.set i a).getD i d = a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set]; simp [h]

theorem getD_set_ne {α : Type} {l : List α} {i j : Nat} {a d : α} (h : i ≠ j) :
    (l.set i a).getD j d = l.getD j d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set, ite_eq_right_iff.2 (fun h' => absurd h' h), ← List.getD_eq_getElem?_getD]

theorem keys_eq {s s' : Mach} (hr : s'.regs.length = s.regs.length) (hh : s'.heap.length = s.heap.length) :
    keys s' = keys s := by
  simp only [keys, hr, hh]

/-- The facts a step consumes are in the state. -/
theorem consumed_mem {s : Mach} {M R c : List Fact} (hM : M.Perm (enc s)) (hc : M.Perm (c ++ R))
    {f : Fact} (hf : f ∈ c) : f ∈ enc s :=
  hM.subset (hc.symm.subset (List.mem_append_left _ hf))

theorem step_alloc {prog : List Instr} {s : Mach} {M R : List Fact} (env : Nat → Nat)
    (hpers : ∀ a ∈ allocRule.pers, a.ground W env ∈ progEdb prog) (hM : M.Perm (enc s))
    (hc : M.Perm ((allocRule.event W env).1 ++ R)) :
    ∃ s', MStep prog s s' ∧ ((allocRule.event W env).2 ++ R).Perm (enc s') := by
  simp only [LRule.event, allocRule, insA, pcA, freeA, regA, ptA, List.map_cons, List.map_nil, ground_eq,
    Term.eval, v, k] at hc ⊢
  have hins := hpers _ List.mem_cons_self
  simp only [insA, ground_eq, List.map_cons, List.map_nil, Term.eval, v, k] at hins
  obtain ⟨i, hi, hie⟩ := mem_progEdb hins
  obtain ⟨rfl, -, hn⟩ := (insFact_args hie).1 rfl
  have hpc := mem_pc (consumed_mem (f := mk pcR [env 0]) hM hc (by simp))
  obtain ⟨hl, hfree⟩ := mem_free (consumed_mem (f := mk freeR [env 4]) hM hc (by simp))
  obtain ⟨hrd, hreg⟩ := mem_reg (consumed_mem (f := mk regR [env 2, env 6]) hM hc (by simp))
  let s' : Mach := ⟨env 1, s.regs.set (env 2) (env 4), s.heap.set (env 4) (some 0)⟩
  have hcons : [mk pcR [env 0], mk freeR [env 4], mk regR [env 2, env 6]] =
      [Key.pc, .cell (env 4), .reg (env 2)].map (factOf s) := by
    simp only [List.map_cons, List.map_nil, factOf, hpc, hfree, hreg]
  rw [hcons] at hc
  obtain ⟨hnd, hperm⟩ := keyed_step (s' := s') hM hc (keys_eq (by simp [s']) (by simp [s'])) (by
    intro key _ hk
    cases key with
    | pc => simp at hk
    | reg r => simp only [factOf, Mach.reg, s']; rw [getD_set_ne (by intro h; subst h; simp at hk)]
    | cell l => simp only [factOf, Mach.cell, s']; rw [getD_set_ne (by intro h; subst h; simp at hk)])
  refine ⟨s', ?_, ?_⟩
  · have := MStep.alloc (prog := prog) (s := s) (rd := env 2) (l := env 4) (by rw [hpc]; exact hi) hrd hl hfree
    rw [hpc, ← hn] at this
    exact this
  · have c4 : s'.cell (env 4) = some 0 := getD_set_eq hl
    have r2 : s'.reg (env 2) = env 4 := getD_set_eq hrd
    refine List.Perm.trans (List.Perm.of_eq ?_) hperm
    simp only [List.map_cons, List.map_nil, factOf, c4, r2]
    rfl

theorem step_free {prog : List Instr} {s : Mach} {M R : List Fact} (env : Nat → Nat)
    (hpers : ∀ a ∈ freeRule.pers, a.ground W env ∈ progEdb prog) (hM : M.Perm (enc s))
    (hc : M.Perm ((freeRule.event W env).1 ++ R)) :
    ∃ s', MStep prog s s' ∧ ((freeRule.event W env).2 ++ R).Perm (enc s') := by
  simp only [LRule.event, freeRule, insA, pcA, freeA, regA, ptA, List.map_cons, List.map_nil, ground_eq,
    Term.eval, v, k] at hc ⊢
  have hins := hpers _ List.mem_cons_self
  simp only [insA, ground_eq, List.map_cons, List.map_nil, Term.eval, v, k] at hins
  obtain ⟨i, hi, hie⟩ := mem_progEdb hins
  obtain ⟨rfl, -, hn⟩ := (insFact_args hie).2.1 rfl
  have hpc := mem_pc (consumed_mem (f := mk pcR [env 0]) hM hc (by simp))
  obtain ⟨hrs, hreg⟩ := mem_reg (consumed_mem (f := mk regR [env 2, env 4]) hM hc (by simp))
  obtain ⟨hl, hpt⟩ := mem_pt (consumed_mem (f := mk ptR [env 4, env 5]) hM hc (by simp))
  let s' : Mach := ⟨env 1, s.regs, s.heap.set (env 4) none⟩
  have hcons : [mk pcR [env 0], mk regR [env 2, env 4], mk ptR [env 4, env 5]] =
      [Key.pc, .reg (env 2), .cell (env 4)].map (factOf s) := by
    simp only [List.map_cons, List.map_nil, factOf, hpc, hreg, hpt]
  rw [hcons] at hc
  obtain ⟨-, hperm⟩ := keyed_step (s' := s') hM hc (keys_eq (by simp [s']) (by simp [s'])) (by
    intro key _ hk
    cases key with
    | pc => simp at hk
    | reg r => rfl
    | cell l => simp only [factOf, Mach.cell, s']; rw [getD_set_ne (by intro h; subst h; simp at hk)])
  refine ⟨s', ?_, ?_⟩
  · have := MStep.free (prog := prog) (s := s) (rs := env 2) (v := env 5) (by rw [hpc]; exact hi) hrs
      (by rw [hreg]; exact hpt)
    rw [hpc, hreg, ← hn] at this
    exact this
  · have c4 : s'.cell (env 4) = none := getD_set_eq hl
    have r2 : s'.reg (env 2) = env 4 := hreg
    refine List.Perm.trans (List.Perm.of_eq ?_) hperm
    simp only [List.map_cons, List.map_nil, factOf, c4, r2]
    rfl

theorem step_load {prog : List Instr} {s : Mach} {M R : List Fact} (env : Nat → Nat)
    (hpers : ∀ a ∈ loadRule.pers, a.ground W env ∈ progEdb prog) (hM : M.Perm (enc s))
    (hc : M.Perm ((loadRule.event W env).1 ++ R)) :
    ∃ s', MStep prog s s' ∧ ((loadRule.event W env).2 ++ R).Perm (enc s') := by
  simp only [LRule.event, loadRule, insA, pcA, regA, ptA, List.map_cons, List.map_nil, ground_eq,
    Term.eval, v, k] at hc ⊢
  have hins := hpers _ List.mem_cons_self
  simp only [insA, ground_eq, List.map_cons, List.map_nil, Term.eval, v, k] at hins
  obtain ⟨i, hi, hie⟩ := mem_progEdb hins
  obtain ⟨rfl, hn⟩ := (insFact_args hie).2.2.1 rfl
  have hpc := mem_pc (consumed_mem (f := mk pcR [env 0]) hM hc (by simp))
  obtain ⟨hrd, -⟩ := mem_reg (consumed_mem (f := mk regR [env 2, env 6]) hM hc (by simp))
  have hreg2 := (mem_reg (consumed_mem (f := mk regR [env 2, env 6]) hM hc (by simp))).2
  obtain ⟨hrs, hreg3⟩ := mem_reg (consumed_mem (f := mk regR [env 3, env 4]) hM hc (by simp))
  obtain ⟨-, hpt⟩ := mem_pt (consumed_mem (f := mk ptR [env 4, env 5]) hM hc (by simp))
  let s' : Mach := ⟨env 1, s.regs.set (env 2) (env 5), s.heap⟩
  have hcons : [mk pcR [env 0], mk regR [env 2, env 6], mk regR [env 3, env 4], mk ptR [env 4, env 5]] =
      [Key.pc, .reg (env 2), .reg (env 3), .cell (env 4)].map (factOf s) := by
    simp only [List.map_cons, List.map_nil, factOf, hpc, hreg2, hreg3, hpt]
  rw [hcons] at hc
  obtain ⟨hnd, hperm⟩ := keyed_step (s' := s') hM hc (keys_eq (by simp [s']) (by simp [s'])) (by
    intro key _ hk
    cases key with
    | pc => simp at hk
    | reg r => simp only [factOf, Mach.reg, s']; rw [getD_set_ne (by intro h; subst h; simp at hk)]
    | cell l => rfl)
  have h23 : env 2 ≠ env 3 := by intro h; rw [h] at hnd; simp at hnd
  refine ⟨s', ?_, ?_⟩
  · have := MStep.load (prog := prog) (s := s) (rd := env 2) (rs := env 3) (v := env 5)
      (by rw [hpc]; exact hi) hrd hrs (by rw [hreg3]; exact hpt)
    rw [hpc, ← hn] at this
    exact this
  · have r2 : s'.reg (env 2) = env 5 := getD_set_eq hrd
    have r3 : s'.reg (env 3) = env 4 := (getD_set_ne h23).trans hreg3
    have c4 : s'.cell (env 4) = some (env 5) := hpt
    refine List.Perm.trans (List.Perm.of_eq ?_) hperm
    simp only [List.map_cons, List.map_nil, factOf, c4, r2, r3]
    rfl

theorem step_store {prog : List Instr} {s : Mach} {M R : List Fact} (env : Nat → Nat)
    (hpers : ∀ a ∈ storeRule.pers, a.ground W env ∈ progEdb prog) (hM : M.Perm (enc s))
    (hc : M.Perm ((storeRule.event W env).1 ++ R)) :
    ∃ s', MStep prog s s' ∧ ((storeRule.event W env).2 ++ R).Perm (enc s') := by
  simp only [LRule.event, storeRule, insA, pcA, regA, ptA, List.map_cons, List.map_nil, ground_eq,
    Term.eval, v, k] at hc ⊢
  have hins := hpers _ List.mem_cons_self
  simp only [insA, ground_eq, List.map_cons, List.map_nil, Term.eval, v, k] at hins
  obtain ⟨i, hi, hie⟩ := mem_progEdb hins
  obtain ⟨rfl, hn⟩ := (insFact_args hie).2.2.2.1 rfl
  have hpc := mem_pc (consumed_mem (f := mk pcR [env 0]) hM hc (by simp))
  obtain ⟨hra, hreg2⟩ := mem_reg (consumed_mem (f := mk regR [env 2, env 4]) hM hc (by simp))
  obtain ⟨hrv, hreg3⟩ := mem_reg (consumed_mem (f := mk regR [env 3, env 5]) hM hc (by simp))
  obtain ⟨hl, hpt⟩ := mem_pt (consumed_mem (f := mk ptR [env 4, env 6]) hM hc (by simp))
  let s' : Mach := ⟨env 1, s.regs, s.heap.set (env 4) (some (env 5))⟩
  have hcons : [mk pcR [env 0], mk regR [env 2, env 4], mk regR [env 3, env 5], mk ptR [env 4, env 6]] =
      [Key.pc, .reg (env 2), .reg (env 3), .cell (env 4)].map (factOf s) := by
    simp only [List.map_cons, List.map_nil, factOf, hpc, hreg2, hreg3, hpt]
  rw [hcons] at hc
  obtain ⟨-, hperm⟩ := keyed_step (s' := s') hM hc (keys_eq (by simp [s']) (by simp [s'])) (by
    intro key _ hk
    cases key with
    | pc => simp at hk
    | reg r => rfl
    | cell l => simp only [factOf, Mach.cell, s']; rw [getD_set_ne (by intro h; subst h; simp at hk)])
  refine ⟨s', ?_, ?_⟩
  · have := MStep.store (prog := prog) (s := s) (ra := env 2) (rv := env 3) (v := env 6)
      (by rw [hpc]; exact hi) hra hrv (by rw [hreg2]; exact hpt)
    rw [hpc, hreg2, hreg3, ← hn] at this
    exact this
  · have c4 : s'.cell (env 4) = some (env 5) := getD_set_eq hl
    have r2 : s'.reg (env 2) = env 4 := hreg2
    have r3 : s'.reg (env 3) = env 5 := hreg3
    refine List.Perm.trans (List.Perm.of_eq ?_) hperm
    simp only [List.map_cons, List.map_nil, factOf, c4, r2, r3]
    rfl

theorem step_goto {prog : List Instr} {s : Mach} {M R : List Fact} (env : Nat → Nat)
    (hpers : ∀ a ∈ gotoRule.pers, a.ground W env ∈ progEdb prog) (hM : M.Perm (enc s))
    (hc : M.Perm ((gotoRule.event W env).1 ++ R)) :
    ∃ s', MStep prog s s' ∧ ((gotoRule.event W env).2 ++ R).Perm (enc s') := by
  simp only [LRule.event, gotoRule, insA, pcA, List.map_cons, List.map_nil, ground_eq, Term.eval, v, k] at hc ⊢
  have hins := hpers _ List.mem_cons_self
  simp only [insA, ground_eq, List.map_cons, List.map_nil, Term.eval, v, k] at hins
  obtain ⟨i, hi, hie⟩ := mem_progEdb hins
  obtain ⟨rfl, -, -⟩ := (insFact_args hie).2.2.2.2 rfl
  have hpc := mem_pc (consumed_mem (f := mk pcR [env 0]) hM hc (by simp))
  let s' : Mach := ⟨env 1, s.regs, s.heap⟩
  have hcons : [mk pcR [env 0]] = [Key.pc].map (factOf s) := by
    simp only [List.map_cons, List.map_nil, factOf, hpc]
  rw [hcons] at hc
  obtain ⟨-, hperm⟩ := keyed_step (s' := s') hM hc (keys_eq rfl rfl) (by
    intro key _ hk
    cases key with
    | pc => simp at hk
    | reg r => rfl
    | cell l => rfl)
  exact ⟨s', MStep.goto (by rw [hpc]; exact hi), hperm⟩

theorem step_loadSelf {prog : List Instr} {s : Mach} {M R : List Fact} (env : Nat → Nat)
    (hpers : ∀ a ∈ loadSelfRule.pers, a.ground W env ∈ progEdb prog) (hM : M.Perm (enc s))
    (hc : M.Perm ((loadSelfRule.event W env).1 ++ R)) :
    ∃ s', MStep prog s s' ∧ ((loadSelfRule.event W env).2 ++ R).Perm (enc s') := by
  simp only [LRule.event, loadSelfRule, insA, pcA, regA, ptA, List.map_cons, List.map_nil, ground_eq,
    Term.eval, v, k] at hc ⊢
  have hins := hpers _ List.mem_cons_self
  simp only [insA, ground_eq, List.map_cons, List.map_nil, Term.eval, v, k] at hins
  obtain ⟨i, hi, hie⟩ := mem_progEdb hins
  obtain ⟨rfl, hn⟩ := (insFact_args hie).2.2.1 rfl
  have hpc := mem_pc (consumed_mem (f := mk pcR [env 0]) hM hc (by simp))
  obtain ⟨hra, hreg⟩ := mem_reg (consumed_mem (f := mk regR [env 2, env 4]) hM hc (by simp))
  obtain ⟨-, hpt⟩ := mem_pt (consumed_mem (f := mk ptR [env 4, env 5]) hM hc (by simp))
  let s' : Mach := ⟨env 1, s.regs.set (env 2) (env 5), s.heap⟩
  have hcons : [mk pcR [env 0], mk regR [env 2, env 4], mk ptR [env 4, env 5]] =
      [Key.pc, .reg (env 2), .cell (env 4)].map (factOf s) := by
    simp only [List.map_cons, List.map_nil, factOf, hpc, hreg, hpt]
  rw [hcons] at hc
  obtain ⟨-, hperm⟩ := keyed_step (s' := s') hM hc (keys_eq (by simp [s']) (by simp [s'])) (by
    intro key _ hk
    cases key with
    | pc => simp at hk
    | reg r => simp only [factOf, Mach.reg, s']; rw [getD_set_ne (by intro h; subst h; simp at hk)]
    | cell l => rfl)
  refine ⟨s', ?_, ?_⟩
  · have := MStep.load (prog := prog) (s := s) (rd := env 2) (rs := env 2) (v := env 5)
      (by rw [hpc]; exact hi) hra hra (by rw [hreg]; exact hpt)
    rw [hpc, ← hn] at this
    exact this
  · have r2 : s'.reg (env 2) = env 5 := getD_set_eq hra
    have c4 : s'.cell (env 4) = some (env 5) := hpt
    refine List.Perm.trans (List.Perm.of_eq ?_) hperm
    simp only [List.map_cons, List.map_nil, factOf, c4, r2]
    rfl

theorem step_storeSelf {prog : List Instr} {s : Mach} {M R : List Fact} (env : Nat → Nat)
    (hpers : ∀ a ∈ storeSelfRule.pers, a.ground W env ∈ progEdb prog) (hM : M.Perm (enc s))
    (hc : M.Perm ((storeSelfRule.event W env).1 ++ R)) :
    ∃ s', MStep prog s s' ∧ ((storeSelfRule.event W env).2 ++ R).Perm (enc s') := by
  simp only [LRule.event, storeSelfRule, insA, pcA, regA, ptA, List.map_cons, List.map_nil, ground_eq,
    Term.eval, v, k] at hc ⊢
  have hins := hpers _ List.mem_cons_self
  simp only [insA, ground_eq, List.map_cons, List.map_nil, Term.eval, v, k] at hins
  obtain ⟨i, hi, hie⟩ := mem_progEdb hins
  obtain ⟨rfl, hn⟩ := (insFact_args hie).2.2.2.1 rfl
  have hpc := mem_pc (consumed_mem (f := mk pcR [env 0]) hM hc (by simp))
  obtain ⟨hra, hreg⟩ := mem_reg (consumed_mem (f := mk regR [env 2, env 4]) hM hc (by simp))
  obtain ⟨hl, hpt⟩ := mem_pt (consumed_mem (f := mk ptR [env 4, env 6]) hM hc (by simp))
  let s' : Mach := ⟨env 1, s.regs, s.heap.set (env 4) (some (env 4))⟩
  have hcons : [mk pcR [env 0], mk regR [env 2, env 4], mk ptR [env 4, env 6]] =
      [Key.pc, .reg (env 2), .cell (env 4)].map (factOf s) := by
    simp only [List.map_cons, List.map_nil, factOf, hpc, hreg, hpt]
  rw [hcons] at hc
  obtain ⟨-, hperm⟩ := keyed_step (s' := s') hM hc (keys_eq (by simp [s']) (by simp [s'])) (by
    intro key _ hk
    cases key with
    | pc => simp at hk
    | reg r => rfl
    | cell l => simp only [factOf, Mach.cell, s']; rw [getD_set_ne (by intro h; subst h; simp at hk)])
  refine ⟨s', ?_, ?_⟩
  · have := MStep.store (prog := prog) (s := s) (ra := env 2) (rv := env 2) (v := env 6)
      (by rw [hpc]; exact hi) hra hra (by rw [hreg]; exact hpt)
    rw [hpc, hreg, ← hn] at this
    exact this
  · have c4 : s'.cell (env 4) = some (env 4) := getD_set_eq hl
    have r2 : s'.reg (env 2) = env 4 := hreg
    refine List.Perm.trans (List.Perm.of_eq ?_) hperm
    simp only [List.map_cons, List.map_nil, factOf, c4, r2]
    rfl

/-- **A linear step on an encoded state is a machine step.** -/
theorem heap_step {prog : List Instr} {s : Mach} {M R c p : List Fact}
    (hf : Fires heapProg (progEdb prog) (c, p)) (hM : M.Perm (enc s)) (hc : M.Perm (c ++ R)) :
    ∃ s', MStep prog s s' ∧ (p ++ R).Perm (enc s') := by
  obtain ⟨r, hr, env, hpers, hev⟩ := hf
  simp only [heapProg, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h1 := congrArg Prod.fst hev; have h2 := congrArg Prod.snd hev; subst h1 h2
    exact step_alloc env hpers hM hc
  · have h1 := congrArg Prod.fst hev; have h2 := congrArg Prod.snd hev; subst h1 h2
    exact step_free env hpers hM hc
  · have h1 := congrArg Prod.fst hev; have h2 := congrArg Prod.snd hev; subst h1 h2
    exact step_load env hpers hM hc
  · have h1 := congrArg Prod.fst hev; have h2 := congrArg Prod.snd hev; subst h1 h2
    exact step_store env hpers hM hc
  · have h1 := congrArg Prod.fst hev; have h2 := congrArg Prod.snd hev; subst h1 h2
    exact step_goto env hpers hM hc
  · have h1 := congrArg Prod.fst hev; have h2 := congrArg Prod.snd hev; subst h1 h2
    exact step_loadSelf env hpers hM hc
  · have h1 := congrArg Prod.fst hev; have h2 := congrArg Prod.snd hev; subst h1 h2
    exact step_storeSelf env hpers hM hc

theorem heap_run {prog : List Instr} :
    ∀ {M M' : List Fact} {es : List (List Fact × List Fact)}, LRun M es M' →
      (∀ e ∈ es, Fires heapProg (progEdb prog) e) → ∀ {s : Mach}, M.Perm (enc s) →
        ∃ t, MStar prog s t ∧ M'.Perm (enc t)
  | _, _, _, .done h, _, s, hM => ⟨s, .refl s, h.symm.trans hM⟩
  | _, _, (c, p) :: _, .fire hc hr, hes, _, hM => by
    obtain ⟨s', hstep, hp⟩ := heap_step (hes _ List.mem_cons_self) hM hc
    obtain ⟨t, hstar, ht⟩ := heap_run hr (fun e he => hes e (List.mem_cons_of_mem _ he)) hp
    exact ⟨t, .step hstep hstar, ht⟩

/-! ## The theorem -/

theorem len_eq_of_iff {a b : Nat} (h : ∀ r, r < a ↔ r < b) : a = b := by
  rcases Nat.lt_trichotomy a b with hab | hab | hab
  · exact absurd ((h a).2 hab) (Nat.lt_irrefl a)
  · exact hab
  · exact absurd ((h b).1 hab) (Nat.lt_irrefl b)

/-- Encodings are equal as multisets only for equal states. -/
theorem enc_perm_eq {s t : Mach} (h : (enc s).Perm (enc t)) : s = t := by
  have hmem : ∀ key ∈ keys t, factOf t key ∈ enc s := fun key hk => h.symm.subset (List.mem_map.2 ⟨key, hk, rfl⟩)
  have hkeys : (keys s).Perm (keys t) := by
    have := h.map keyOf; rwa [map_keyOf_enc, map_keyOf_enc] at this
  have hpc : s.pc = t.pc := mem_pc (hmem .pc (by simp [keys]))
  have hrl : s.regs.length = t.regs.length := len_eq_of_iff fun r => by
    rw [← mem_keys_reg, ← mem_keys_reg]; exact hkeys.mem_iff
  have hhl : s.heap.length = t.heap.length := len_eq_of_iff fun l => by
    rw [← mem_keys_cell, ← mem_keys_cell]; exact hkeys.mem_iff
  have hregs : s.regs = t.regs := by
    refine List.ext_getElem hrl fun r h1 h2 => ?_
    have := (mem_reg (hmem (.reg r) (mem_keys_reg.2 h2))).2
    simp only [Mach.reg, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
      List.getElem?_eq_getElem h2, Option.getD_some] at this
    exact this
  have hheap : s.heap = t.heap := by
    refine List.ext_getElem hhl fun l h1 h2 => ?_
    have hm := hmem (.cell l) (mem_keys_cell.2 h2)
    have hc : s.cell l = t.cell l := by
      simp only [factOf] at hm
      cases hv : t.cell l with
      | some v => rw [hv] at hm; exact (mem_pt hm).2
      | none => rw [hv] at hm; exact (mem_free hm).2
    simp only [Mach.cell, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
      List.getElem?_eq_getElem h2, Option.getD_some] at hc
    exact hc
  cases s; cases t
  simp only at hpc hregs hheap
  subst hpc hregs hheap
  rfl

/-- **Soundness of the heap encoding.** A linear run of `heapProg` over the program text from the
encoding of `s` to the encoding of `t` is a run of the machine from `s` to `t`: every heap access
on the way was to an allocated cell. -/
theorem heap_sound (prog : List Instr) (s t : Mach)
    (h : Reaches heapProg (progEdb prog) (enc s) (enc t)) : MStar prog s t := by
  obtain ⟨es, hes, hrun⟩ := h
  obtain ⟨t', hstar, ht⟩ := heap_run hrun hes (List.Perm.refl _)
  rw [enc_perm_eq ht]
  exact hstar

end Dsig.Horn.Heap
