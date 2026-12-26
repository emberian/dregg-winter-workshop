-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.Placed
import SolanaLift.LastProof.Sim
import SolanaLift.LastProof.StepsQueries
import SolanaLift.LastProof.Contracts
import SolanaLift.Asm.Back
import SolanaLift.Asm.System
import Dsig.Tooth
import Init.Internal.Order.While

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

/-! ## The verifier's read-only segment -/

/-- Expose the accumulator in the emitter's square-and-multiply loop. -/
private def rootAcc (acc base exp : Nat) : Nat := Id.run do
  let mut (r, b, e) := (acc, base, exp)
  while e > 0 do
    if e % 2 == 1 then r := r * b % prime
    b := b * b % prime
    e := e / 2
  return r

private theorem rootAcc_eq (r b e : Nat) :
    rootAcc r b e = if 0 < e then
      rootAcc (if e % 2 = 1 then r * b % prime else r) (b * b % prime) (e / 2)
      else r := by
  unfold rootAcc
  simp only [ForIn.forIn]
  rw [Lean.Loop.forIn_eq_of_monadTail]
  by_cases zero : 0 < e
  · by_cases odd : e % 2 = 1 <;> simp [zero, odd]
  · simp [zero]

private theorem rootAcc_spec (r b e : Nat) (hr : r < prime) : rootAcc r b e = r * b ^ e % prime := by
  rw [rootAcc_eq]
  split
  · split
    · have odd : 2 * (e / 2) + 1 = e := by omega
      rw [rootAcc_spec _ _ _ (Nat.mod_lt _ (by decide)), Nat.mod_mul_mod,
        ← Nat.mul_mod_mod (r * b) ((b * b % prime) ^ (e / 2)) prime, ← Nat.pow_mod, Nat.mul_mod_mod, ← Nat.pow_two, ← Nat.pow_mul, Nat.mul_assoc,
        Nat.mul_comm b (b ^ _), ← Nat.pow_succ, Nat.succ_eq_add_one, odd]
    · have even : 2 * (e / 2) = e := by omega
      rw [rootAcc_spec _ _ _ hr, ← Nat.mul_mod_mod r ((b * b % prime) ^ (e / 2)) prime, ← Nat.pow_mod, Nat.mul_mod_mod, ← Nat.pow_two, ← Nat.pow_mul, even]
  · rw [show e = 0 by omega, Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt hr]
termination_by e
decreasing_by all_goals omega

private theorem powMod_spec (b e : Nat) : powMod b e = Nat.powMod b e prime := by
  change rootAcc 1 (b % prime) e = _
  rw [rootAcc_spec _ _ _ (by decide), Nat.one_mul, ← Nat.pow_mod, Nat.powMod_def]

/-- The generator's modular powers have the exact order used by the query proof. -/
theorem emitted_root (j : Nat) (hj : j ≤ 27) :
    root j = rootWord j ∧ ∀ n, root j ^ n % prime = 1 ↔ 2 ^ j ∣ n := by
  unfold root
  rw [powMod_spec, powMod_spec]
  exact ⟨rfl, rootWord_order j hj⟩

private def wordTable : ByteArray :=
  ⟨((List.range 28).flatMap fun i => (List.range 8).map fun b =>
    UInt8.ofNat (rootWord i >>> (8 * b))).toArray⟩

private theorem rootTable_eq : rootTable = wordTable := by
  unfold rootTable root
  simp only [powMod_spec, wordTable, rootWord]

theorem rootTable_size : rootTable.size = 224 := by rw [rootTable_eq]; decide +kernel

/-- Check the little-endian encoding of every byte in the generated table. -/
theorem rootTable_byte (z : UInt64) (hz : z.toNat < 224) :
    rootTable.get! z.toNat = rootWordByte z := by
  rw [rootTable_eq]
  have bytes : (List.range 224).all (fun i =>
      decide (wordTable.get! i = rootWordByte (adr i))) = true := by decide +kernel
  have e := of_decide_eq_true (List.all_eq_true.mp bytes z.toNat (List.mem_range.mpr hz))
  simpa only [adr, UInt64.ofNat_toNat] using e

/-- Both the roots and the following circuit commitment are present at their
program addresses. The end of the commitment fits in the read-only region. -/
structure Installed (cap : ByteArray) (M : Bytes) : Prop where
  rootBytes : ∀ z : UInt64, z.toNat < 224 → M z = rootWordByte z
  capBytes : ∀ j, j < cap.size → M (adr (224 + j)) = cap.get! j
  fit : 224 + cap.size + 8 ≤ 2^32

theorem Installed.roots {cap : ByteArray} {M : Bytes} (h : Installed cap M) : LoadedRoots M :=
  loadedRoots_of_bytes h.rootBytes

/-- Reconstruct the entire commitment from the program addresses. The digest
used to name this circuit therefore uses exactly the bytes present in memory. -/
theorem Installed.commitment {cap : ByteArray} {M : Bytes} (h : Installed cap M) (p : Plan) :
    let loaded : ByteArray := ⟨(bytesAt M (adr 224) cap.size).toArray⟩
    loaded = cap ∧ circuitName p loaded = circuitName p cap := by
  have read : bytesAt M (adr 224) cap.size = cap.data.toList := by
    refine List.ext_getElem (by simp [bytesAt]) fun i hi _ => ?_
    have bound : i < cap.size := by simpa [bytesAt] using hi
    simp only [bytesAt, List.getElem_map, List.getElem_range, adr, ← UInt64.ofNat_add, Array.getElem_toList]
    exact (h.capBytes i bound).trans (getElem!_pos cap.data i bound)
  have eq : (⟨(bytesAt M (adr 224) cap.size).toArray⟩ : ByteArray) = cap :=
    ByteArray.ext (by change (bytesAt M (adr 224) cap.size).toArray = cap.data; rw [read])
  exact ⟨eq, congrArg (circuitName p) eq⟩

private theorem verifier_data (p : Plan) (cap : ByteArray) :
    (verifier p cap).data = rootTable ++ cap := by
  dsimp only [verifier]
  generalize (mainG p (circuitName p cap) rootTable.size).run { marks := false, partsAt := fParts p } = R
  obtain ⟨⟨qs, ends⟩, b⟩ := R
  rfl

/-- Read back the two generated sections through the assembler and the actual VM
memory relation. Only identification of the loaded segment with the assembled
image is an external load condition. -/
theorem verifier_installed {p : Plan} {cap : ByteArray} {out : Assembled}
    (ha : assemble (verifier p cap).functions (verifier p cap).data = .ok out)
    (hc : (verifier p cap).functions.all codeChecked = true)
    {vm : VmState} {s : St} (R : VRel vm s) (hro : vm.mem.rodata.data = out.image.rodata) :
    Installed cap s.mem.byte := by
  have hok : (verifier p cap).functions.all Code.ok = true :=
    List.all_eq_true.mpr fun c h => by
      have := List.all_eq_true.mp hc c h; simp only [codeChecked, Bool.and_eq_true] at this; exact this.1.1
  have hs : (verifier p cap).functions.all Code.short = true :=
    List.all_eq_true.mpr fun c h => by
      have := List.all_eq_true.mp hc c h; simp only [codeChecked, Bool.and_eq_true] at this; exact this.1.2
  have fw : out.image.rodata = (verifier p cap).data := ByteArray.ext (assemble_is ha hok hs).2
  have ro : vm.mem.rodata.data = rootTable ++ cap := hro.trans (fw.trans (verifier_data p cap))
  have fit := R.flat.roSize
  rw [ro, ByteArray.size_append, rootTable_size] at fit
  have read (z : UInt64) (hz : z.toNat < 224 + cap.size) :
      s.mem.byte z = (rootTable ++ cap).get! z.toNat := by
    rw [← R.mem, byte_ro R.flat (by rw [ro, ByteArray.size_append, rootTable_size]; exact hz), ro]
  refine ⟨?_, ?_, fit⟩
  · intro z hz
    rw [read z (by omega), get!_append_left _ _ _ (by rw [rootTable_size]; exact hz), rootTable_byte z hz]
  · intro j hj
    have a : (adr (224 + j)).toNat = 224 + j := toNat_adr (by omega)
    rw [read _ (by rw [a]; omega), a, get!_append_right _ _ _ (by rw [rootTable_size]; omega)
      (by rw [rootTable_size]; omega), rootTable_size, Nat.add_sub_cancel_left]

#tooth changed_root_word : ∀ (cap : ByteArray) (M : Bytes) (j : Nat), j ≤ 27 →
    (get64 M (adr (8 * j))).toNat ≠ root j → ¬ Installed cap M := by
  intro cap M j hj changed h
  exact changed ((h.roots j hj).trans (emitted_root j hj).1.symm)

#tooth changed_commitment_byte : ∀ (cap other : ByteArray) (M : Bytes) (j : Nat),
    j < cap.size → j < other.size → cap.get! j ≠ other.get! j → Installed cap M → ¬ Installed other M := by
  intro cap other M j hj hk diff h h'
  exact diff ((h.capBytes j hj).symm.trans (h'.capBytes j hk))

#assert_std_axioms SolanaLift.LastProof.emitted_root SolanaLift.LastProof.rootTable_size
  SolanaLift.LastProof.rootTable_byte SolanaLift.LastProof.Installed.roots
  SolanaLift.LastProof.Installed.commitment SolanaLift.LastProof.verifier_installed

set_option linter.constructorNameAsVariable false in
/-- **A run of the ELF of a check in one call that ends with success leaves the facts of the steps over the values true of the memory it
started from**, wherever those steps found known what they read. The ELF is `out`, the bytes `assemble` wrote for `verifier p cap`; the
machine is trjitt's, under the handler of the program's system calls, started at its first instruction with no frames, in a state `s`
of a memory laid out as sBPF v3 lays it out (`VRel`), with the stack's first frame and the image's read-only
segment loaded. The initial memory holds the exact roots and commitment. The known-read obligation remains explicit. -/
theorem verifier_accepts (p : Plan) (cap : ByteArray) (h1 : OneCall p cap = true) {out : Assembled}
    (ha : assemble (verifier p cap).functions (verifier p cap).data = .ok out)
    {vm v : VmState} {s : St} (R : VRel vm s) (hro : vm.mem.rodata.data = out.image.rodata)
    (hpc : vm.pc = 0) (hfr : vm.frames = #[])
    (hfp1 : 0x200000000 ≤ (vm.getReg fp).toNat) (hfp2 : (vm.getReg fp).toNat ≤ 0x200000000 + 4096 * 64)
    {k : Nat} (h : runFuel out.prog (Refine.asmHandler (.ofProgram out.prog)) k vm = .halt .ok v)
    (hok : (runV (envOf p cap false) s.mem.byte (mainSteps p cap false) (initV s.mem.byte)).ok) :
    Installed cap s.mem.byte ∧
    (runV (envOf p cap false) s.mem.byte (mainSteps p cap false) (initV s.mem.byte)).facts := by
  have hc : (built p cap false).2.cuts.isEmpty = true := by
    simp only [OneCall, Bool.and_eq_true] at h1; exact h1.1.1
  have K := verifier_step_ok p cap
  have C := verifier_checked p cap h1
  refine ⟨verifier_installed ha C R hro, ?_⟩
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
