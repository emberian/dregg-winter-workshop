-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.Placed
import SolanaLift.LastProof.Sim
import SolanaLift.LastProof.StepsQueries
import SolanaLift.LastProof.Contracts
import SolanaLift.Asm.Back

/-!
# `SolanaLift.LastProof.Machine` — a run of the ELF the verifier assembles to, from its first instruction to success

`verifier p cap` is assembled by `SolanaLift.Asm.assemble` into the ELF that Solana loads; `assemble` succeeds only where trjitt's loader
and verifier read back from the bytes it wrote the program it was given. `verifier_accepts`: where Solana's machine (trjitt's
`runFuel` under the handler of the program's system calls), started at the program's first instruction with the stack's first frame and
a memory laid out as sBPF v3 lays it out, ends with success, the facts of the steps over the values hold of the memory it started from,
wherever those steps found known what they read. `verifier_step_ok` derives the contracts of all of the generated calls, including
the per-round query functions. The memory follows the values by `sim`.

The way there: `Is.accepts_exec` turns the run into an `Exec` of the main function, which `main_facts` takes with the placement of the
steps (`mainSteps_placed`) and the machine's context (`ctx_of_vm`). It asks of the program that every instruction is one the semantics
describes and every jump fits its field; for the main function and the parts this holds of every step's code (`step_checked`), for the
others it is the kernel's evaluation, one per plan (`plan6_checked` …), which also says the check is in one call.
-/

namespace SolanaLift.LastProof
open Trjitt Trjitt.Sbpf SolanaLift.Asm

set_option autoImplicit false

open Lean Meta Elab Tactic in
/-- `kernel_rfl` closes `a = b` by the kernel's evaluation alone, over the goal's free variables: it adds the theorem `∀ xs, a = b` with
the proof `fun xs => rfl`, which only the kernel checks, and applies it to them. What is evaluated may hold free variables wherever the
evaluation does not look into them (here a circuit's commitment, which only names the transcript). -/
elab "kernel_rfl" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    if t.hasMVar then throwError "kernel_rfl: the goal has metavariables{indentExpr t}"
    let some (_, lhs, _) := t.eq? | throwError "kernel_rfl: the goal is not an equation{indentExpr t}"
    let fvs ← sortFVarIds (collectFVars {} t).fvarIds
    let xs := fvs.map mkFVar
    let ty ← mkForallFVars xs t
    if ty.hasFVar then throwError "kernel_rfl: the free variables' types have free variables{indentExpr ty}"
    let pf ← mkLambdaFVars xs (← mkEqRefl lhs)
    let lvls := (collectLevelParams {} ty).params
    let lemmaLevels := (← Term.getLevelNames).reverse.filter lvls.contains
    let n ← withOptions (Elab.async.set · false) do mkAuxLemma lemmaLevels ty pf
    g.assign (mkAppN (mkConst n (lemmaLevels.map .param)) xs)
    replaceMainGoal []

/-! ## What `assemble` asks of the code -/

/-- What `Is` and `Is.accepts_exec` ask of a function's code. -/
def codeChecked (c : Code) : Bool := c.ok && c.short && c.described

theorem all_ok : ∀ cs : List Code, (∀ c ∈ cs, c.ok = true) → (Code.all cs).ok = true
  | [], _ => rfl
  | [c], h => h c (by simp)
  | c :: d :: cs, h => by
    show (c.ok && (Code.all (d :: cs)).ok) = true
    rw [h c (by simp), all_ok (d :: cs) fun x hx => h x (by simp [hx])]
    rfl

theorem all_described : ∀ cs : List Code, (∀ c ∈ cs, c.described = true) → (Code.all cs).described = true
  | [], _ => rfl
  | [c], h => h c (by simp)
  | c :: d :: cs, h => by
    show (c.described && (Code.all (d :: cs)).described) = true
    rw [h c (by simp), all_described (d :: cs) fun x hx => h x (by simp [hx])]
    rfl

theorem all_outs : ∀ cs : List Code, (∀ c ∈ cs, c.outs = []) → (Code.all cs).outs = []
  | [], _ => rfl
  | [c], h => h c (by simp)
  | c :: d :: cs, h => by
    show c.outs ++ (Code.all (d :: cs)).outs = []
    rw [h c (by simp), all_outs (d :: cs) fun x hx => h x (by simp [hx])]
    rfl

theorem name_ok (ws : List UInt64) : (Step.name ws).code.ok = true := by
  simp only [Step.code, Code.ok, List.all_cons, List.all_eq_true, List.mem_flatMap]
  refine Bool.and_eq_true_iff.mpr ⟨rfl, ?_⟩
  simp only [List.all_eq_true, List.mem_flatMap]
  rintro x ⟨⟨v, i⟩, -, hx⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl <;> rfl

theorem name_described (ws : List UInt64) : (Step.name ws).code.described = true := by
  simp only [Step.code, Code.described]
  refine Bool.or_eq_true_iff.mpr (.inl ?_)
  simp only [List.all_cons, List.all_eq_true, List.mem_flatMap]
  refine Bool.and_eq_true_iff.mpr ⟨rfl, ?_⟩
  simp only [List.all_eq_true, List.mem_flatMap]
  rintro x ⟨⟨v, i⟩, -, hx⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl <;> rfl

/-- **Every step's code is of instructions the semantics describes, with registers that exist and jumps that fit, and no return.** -/
theorem step_checked (st : Step) : st.code.ok = true ∧ st.code.described = true ∧ st.code.outs = [] := by
  cases st
  case name ws => exact ⟨name_ok ws, name_described ws, rfl⟩
  all_goals exact ⟨rfl, rfl, rfl⟩

/-- A function of steps one after another passes. -/
theorem steps_checked (l : List Step) : codeChecked (Code.all (l.map Step.code)) = true := by
  have ho := all_ok (l.map Step.code) fun c hc => by
    obtain ⟨st, -, rfl⟩ := List.mem_map.mp hc; exact (step_checked st).1
  have hd := all_described (l.map Step.code) fun c hc => by
    obtain ⟨st, -, rfl⟩ := List.mem_map.mp hc; exact (step_checked st).2.1
  have hs := all_outs (l.map Step.code) fun c hc => by
    obtain ⟨st, -, rfl⟩ := List.mem_map.mp hc; exact (step_checked st).2.2
  simp only [codeChecked, Code.short, ho, hd, hs, List.isEmpty_nil, Bool.true_or, Bool.and_self]

theorem mainOne_checked (p : Plan) (cap : ByteArray) (marks : Bool) : codeChecked (mainOne p cap marks) = true := by
  have ho := all_ok ((mainSteps p cap marks).map Step.code) fun c hc => by
    obtain ⟨st, -, rfl⟩ := List.mem_map.mp hc; exact (step_checked st).1
  have hd := all_described ((mainSteps p cap marks).map Step.code) fun c hc => by
    obtain ⟨st, -, rfl⟩ := List.mem_map.mp hc; exact (step_checked st).2.1
  have hs := all_outs ((mainSteps p cap marks).map Step.code) fun c hc => by
    obtain ⟨st, -, rfl⟩ := List.mem_map.mp hc; exact (step_checked st).2.2
  simp only [mainOne, codeChecked, Code.short, Code.ok, Code.described, Code.outs, ho, hd, hs]
  rfl

theorem mainOne_straight (p : Plan) (cap : ByteArray) (marks : Bool) : (mainOne p cap marks).straight = true := by
  show ((Code.all ((mainSteps p cap marks).map Step.code)).straight && true) = true
  rw [all_straight _ fun c hc => by obtain ⟨st, -, rfl⟩ := List.mem_map.mp hc; exact step_straight st]
  rfl

/-! ## The functions that are not steps, by the kernel, one plan at a time

`built p cap false` is evaluated with the circuit's commitment `cap` a variable: it only names the transcript, which none of these looks
into. -/

/-- What the kernel decides of a plan's program: the check is in one call, and its rows' functions and the three after them pass. -/
def OneCall (p : Plan) (cap : ByteArray) : Bool :=
  (built p cap false).2.cuts.isEmpty && (built p cap false).1.1.all codeChecked &&
    [roundF (p.nch + 1), roundF 5, shiftF].all codeChecked

theorem plan6_one (cap : ByteArray) : OneCall plan6 cap = true := by kernel_rfl
theorem plan7_one (cap : ByteArray) : OneCall plan7 cap = true := by kernel_rfl
theorem plan8_one (cap : ByteArray) : OneCall plan8 cap = true := by kernel_rfl

/-- The fixed functions pass. -/
theorem fixed_checked (e : Nat) : (fixedFns e).all codeChecked = true := by kernel_rfl

/-- **The program of a check in one call passes `assemble`'s and `accepts_exec`'s conditions.** -/
theorem verifier_checked (p : Plan) (cap : ByteArray) (h : OneCall p cap = true) :
    (verifier p cap).functions.all codeChecked = true := by
  simp only [OneCall, Bool.and_eq_true] at h
  obtain ⟨⟨hc, hq⟩, hl⟩ := h
  have hf : (verifier p cap).functions = mainOne p cap false :: (verifier p cap).functions.tail := by
    rw [verifier_functions p cap false hc]; rfl
  rw [hf, List.all_cons, verifier_tail p cap false, mainOne_checked]
  simp only [List.all_append, fixed_checked, hq, hl, Bool.true_and]
  exact List.all_eq_true.mpr fun c hc => by
    obtain ⟨l, rfl⟩ := (built_outer p cap false).parts c hc
    exact steps_checked l

/-! ## The machine -/

/-- The machine's first state is a context of the steps: the stack's first frame, and the check's fault not readable. -/
theorem ctx_of_vm {vm : VmState} {s : St} (R : VRel vm s) (h1 : 0x200000000 ≤ (vm.getReg fp).toNat)
    (h2 : (vm.getReg fp).toNat ≤ 0x200000000 + 4096 * 64) : Ctx 65 s := by
  have e1 : s.reg fp = vm.getReg fp := (R.reg fp (by decide)).symm
  refine ⟨fun hr => ?_, by rw [e1]; exact h1, by rw [e1]; omega⟩
  have r := hr 0 (by decide)
  have e : (rejectAt + 0 : UInt64).toNat = 0xdead00000000 := by decide
  have F := R.flat
  have := F.roSize; have := F.stackSize; have := F.heapSize; have := F.inputSize
  rw [← R.mem] at r
  simp only [memOf, e] at r
  rcases r with r | r | r | r <;> omega

/-- Resolve the field, hash, path, power and merge callees at their actual
indices in the verifier's fixed function table. -/
theorem verifier_query_functions (p : Plan) (cap : ByteArray) : Query.Functions (verifier p cap).functions := by
  have h := verifier_tail p cap false
  generalize (verifier p cap false).functions = fs at h ⊢
  refine ⟨⟨tail_fixed h (k := 0) (by decide),tail_fixed h (k := 18) (by decide),
      tail_fixed h (k := 1) (by decide),tail_fixed h (k := 2) (by decide)⟩,
    tail_fixed h (k := 3) (by decide),tail_fixed h (k := 4) (by decide),
    tail_fixed h (k := 5) (by decide),tail_fixed h (k := 8) (by decide),
    tail_fixed h (k := 11) (by decide),tail_fixed h (k := 13) (by decide),
    tail_fixed h (k := 17) (by decide),tail_fixed h (k := 20) (by decide)⟩

/-- All placed query calls satisfy their contracts in the generated program.
This applies to the one-call verifier and to every partitioned verifier. -/
theorem verifier_queries (p : Plan) (cap : ByteArray) :
    QueryContracts (envOf p cap false) (verifier p cap).functions :=
  stepOk_queries _ (verifier_query_functions p cap)

/-- Every non-part step has its contract for the functions emitted by this
verifier, including all placed queries. -/
theorem verifier_step_ok (p : Plan) (cap : ByteArray) :
    ∀ st, st.isPart = false → StepOk (envOf p cap false) (verifier p cap).functions st := by
  exact verifier_contracts p cap (verifier_queries p cap)

#assert_std_axioms SolanaLift.LastProof.verifier_query_functions SolanaLift.LastProof.verifier_queries
  SolanaLift.LastProof.verifier_step_ok

set_option linter.constructorNameAsVariable false in
/-- **A run of the ELF of a check in one call that ends with success leaves the facts of the steps over the values true of the memory it
started from**, wherever those steps found known what they read. The ELF is `out`, the bytes `assemble` wrote for `verifier p cap`; the
machine is trjitt's, under the handler of the program's system calls, started at its first instruction with no frames, in a state `s`
of a memory laid out as sBPF v3 lays it out (`VRel`), with the stack's first frame. The known-read obligation remains explicit. -/
theorem verifier_accepts (p : Plan) (cap : ByteArray) (h1 : OneCall p cap = true) {out : Assembled}
    (ha : assemble (verifier p cap).functions (verifier p cap).data = .ok out)
    {vm v : VmState} {s : St} (R : VRel vm s) (hpc : vm.pc = 0) (hfr : vm.frames = #[])
    (hfp1 : 0x200000000 ≤ (vm.getReg fp).toNat) (hfp2 : (vm.getReg fp).toNat ≤ 0x200000000 + 4096 * 64)
    {k : Nat} (h : runFuel out.prog (Refine.asmHandler (.ofProgram out.prog)) k vm = .halt .ok v)
    (hok : (runV (envOf p cap false) s.mem.byte (mainSteps p cap false) (initV s.mem.byte)).ok) :
    (runV (envOf p cap false) s.mem.byte (mainSteps p cap false) (initV s.mem.byte)).facts := by
  have hc : (built p cap false).2.cuts.isEmpty = true := by
    simp only [OneCall, Bool.and_eq_true] at h1; exact h1.1.1
  have K := verifier_step_ok p cap
  have C := verifier_checked p cap h1
  have hok' : (verifier p cap).functions.all Code.ok = true :=
    List.all_eq_true.mpr fun c hc => by
      have := List.all_eq_true.mp C c hc; simp only [codeChecked, Bool.and_eq_true] at this; exact this.1.1
  have hs : (verifier p cap).functions.all Code.short = true :=
    List.all_eq_true.mpr fun c hc => by
      have := List.all_eq_true.mp C c hc; simp only [codeChecked, Bool.and_eq_true] at this; exact this.1.2
  have hd : (verifier p cap).functions.all Code.described = true :=
    List.all_eq_true.mpr fun c hc => by
      have := List.all_eq_true.mp C c hc; simp only [codeChecked, Bool.and_eq_true] at this; exact this.2
  have P := (assemble_is ha hok' hs).1
  have hf : (verifier p cap).functions[0]? = some (.seq (.all ((mainSteps p cap false).map Step.code)) [movi r0 0]) := by
    rw [verifier_functions p cap false hc]; rfl
  have hst : (Code.seq (.all ((mainSteps p cap false).map Step.code)) [movi r0 0]).straight = true := mainOne_straight p cap false
  have Cx := ctx_of_vm R hfp1 hfp2
  have hp := mainSteps_placed p cap false
  have S := sim (envOf p cap false) s.mem.byte
  generalize mainSteps p cap false = steps at hp hst hf hok ⊢
  generalize envOf p cap false = E at K hp S hok ⊢
  generalize (verifier p cap).functions = fs at K hp P hd hf
  obtain ⟨d, n, t, X, -⟩ := Is.accepts_exec P hd hf hst R hpc hfr h
  obtain ⟨u, n1, n2, h1, -, -⟩ := exec_seq X
  exact (S steps _ u.mem.byte (initV _) (steps_exec K steps hp s n1 u h1 Cx) (rep_init _) trivial hok).2

/-- The plans whose check is in one call. -/
theorem plans_one (cap : ByteArray) : ∀ p ∈ [plan6, plan7, plan8], OneCall p cap = true := by
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact plan6_one cap
  · exact plan7_one cap
  · exact plan8_one cap

#assert_std_axioms SolanaLift.LastProof.verifier_accepts SolanaLift.LastProof.plans_one

end SolanaLift.LastProof
