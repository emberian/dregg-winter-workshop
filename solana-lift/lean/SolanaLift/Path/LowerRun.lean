import SolanaLift.Path.LowerPath

/-!
# A satisfied path circuit is a run of the reference machine

For a run of the symbolic executor to the outermost exit (`ran`, the hypothesis of
`SolanaLift.Path.path_run`), `runSpec` is the path the circuit proves: its recorded conditions,
and as outputs register 0 and one word per region the path wrote into the input (`writes`: the
offset and width of each store, without repeats), whose expression is the executor's own
reassembly (`mkCat`) of the region's final cells. A store's region reassembles to the stored
value whenever no later store overlaps it, so a written `u64` is one output word and costs no
row beyond its binding. Unwritten cells are no outputs: they are the input's bytes.

`lowerPath_run`: for every program, path and witness, if the lowering built the circuit and the
witness satisfies it with first public words the path's atoms on input `b` and register 2 `r2`,
then the reference machine's run from `scenarioVm loaded prog b cu r2` halts successfully with
register 0 the first output, every written byte the corresponding byte of its output word,
and every other byte of the input region `b`'s.
-/

namespace SolanaLift.Path
open Trjitt Trjitt.Sbpf Trjitt.MainnetBench Trjitt.Decompile Trjitt.Decompile.Sym
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl

set_option autoImplicit false

/-! ## Written regions -/

/-- `l` with each entry of `xs` appended unless already present. -/
def uniqInto {α : Type} [DecidableEq α] : List α → List α → List α
  | acc, [] => acc
  | acc, x :: xs => uniqInto (if x ∈ acc then acc else acc ++ [x]) xs

theorem mem_uniqInto {α : Type} [DecidableEq α] (a : α) :
    ∀ (acc xs : List α), a ∈ uniqInto acc xs ↔ a ∈ acc ∨ a ∈ xs
  | acc, [] => by simp [uniqInto]
  | acc, x :: xs => by
    rw [uniqInto, mem_uniqInto a _ xs]
    by_cases h : x ∈ acc
    · by_cases ha : a = x
      · subst ha; simp [h]
      · simp [h, ha]
    · by_cases ha : a = x
      · subst ha; simp [h]
      · simp [h, ha]

/-- The offset and width of each store into the input region, without repeats. -/
def writes (final : St) : List (Nat × MemWidth) :=
  uniqInto [] (final.input.map fun e => (e.1, e.2.1))

/-- A region's final contents, reassembled as the executor reassembles a load. -/
def pieceE (cx : Ctx) (final : St) (p : Nat × MemWidth) : E :=
  let c := fun i => final.cell cx .input (p.1 + i)
  mkCat p.2 (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7)

/-- The path a finished run asks the circuit to prove. -/
def runSpec (cx : Ctx) (final : St) (conds : List Cond) : PathSpec :=
  { ver := cx.ver, conds, outs := final.regs[0]! :: (writes final).map (pieceE cx final) }

/-! ## Bytes of a reassembled region -/

theorem window_byte (x0 x1 x2 x3 x4 x5 x6 x7 : UInt8) (wd : MemWidth) (i : Nat)
    (hi : i < wd.bytes.toNat) :
    (readInput (window x0 x1 x2 x3 x4 x5 x6 x7) wd 0).toBitVec.extractLsb' (8 * i) 8 =
      ([x0, x1, x2, x3, x4, x5, x6, x7].getD i 0).toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_extractLsb', window_bit]
  simp only [hj, decide_true, Bool.true_and, show 8 * i + j < 8 * wd.bytes.toNat by omega,
    show (8 * i + j) / 8 = i by omega, show (8 * i + j) % 8 = j by omega]

theorem getD8 {α : Type} (f : Nat → α) (d : α) (i : Nat) (hi : i < 8) :
    [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7].getD i d = f i := by
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl

theorem pieceE_byte (ρ : Env) (cx : Ctx) (final : St) (p : Nat × MemWidth) (i : Nat)
    (hi : i < p.2.bytes.toNat) :
    ((pieceE cx final p).eval ρ).toBitVec.extractLsb' (8 * i) 8 =
      ((final.cell cx .input (p.1 + i)).eval ρ).toUInt8.toBitVec := by
  have hw : p.2.bytes.toNat ≤ 8 := by cases p.2 <;> decide
  unfold pieceE
  rw [mkCat_eval, E.eval, window_byte _ _ _ _ _ _ _ _ _ i hi,
    getD8 (fun m => ((final.cell cx .input (p.1 + m)).eval ρ).toUInt8) 0 i (by omega)]

/-! ## Unwritten cells -/

theorem byteAt_none : ∀ (log : Log) (j : Nat),
    (∀ p ∈ log.map (fun e => (e.1, e.2.1)), ¬ (p.1 ≤ j ∧ j < p.1 + p.2.bytes.toNat)) →
    Log.byteAt log j = none
  | [], _, _ => rfl
  | (o, w, v) :: l, j, h => by
    simp only [Log.byteAt]
    rw [if_neg (h (o, w) List.mem_cons_self)]
    exact byteAt_none l j fun p hp => h p (List.mem_cons_of_mem _ hp)

theorem unwritten_cell (loaded : LoadedElf) (prog : VerifiedProgram) {size : Nat}
    {known : List (Nat × UInt8)} {b : ByteArray} (r2 : UInt64)
    (hknown : ∀ j v, lookup known j = some v → b.get! j = v) (final : St) (j : Nat)
    (hj : ∀ p ∈ writes final, ¬ (p.1 ≤ j ∧ j < p.1 + p.2.bytes.toNat)) :
    ((final.cell (entryCtx loaded prog size known) .input j).eval (envOf prog b r2)).toUInt8 =
      b.get! j := by
  have hn : Log.byteAt final.input j = none :=
    byteAt_none _ j fun p hp => hj p ((mem_uniqInto p [] _).mpr (Or.inr hp))
  simp only [St.cell, hn, entryCtx]
  cases hk : lookup known j with
  | some v => simp only [E.eval]; rw [toUInt8_toUInt64]; exact (hknown j v hk).symm
  | none => simp only [E.eval, envOf]; rw [toUInt8_toUInt64]

/-! ## The run -/

/-- **A satisfied path circuit is a run of the reference machine.**

`ran` is a successful symbolic run to the outermost exit from the runtime's entry state on
inputs of `size` bytes with the bytes of `known` fixed; `hc` says the lowering built the
circuit of that path. Both are computations. `hsat` is what the proof system's verifier
establishes of public words `pubIo` and a witness `w`. `slots` and `hsys` are facts of the
program certificate and of the syscall handler (`sys_ok_builtin` for the built-in one). The
receiver discharges the rest from its input `b`, register 2 `r2` and units `cu`: `hsize`,
`hknown` (the layout), `hbud` (the units cover the path's budget), `hreq` (the published requests of the path's
call records meet the hash and curve decision, `ReqsHold`: the hash coprocessor's and curve
sidecar's proofs) and `hin` (the first public
words are the path's atoms on `b` and `r2`).

Then the reference machine halts successfully from `scenarioVm loaded prog b cu r2` in a state
whose register 0 is the first output (`PathSpec.outputs`: a constant output is its constant and
has no public word), whose units are `cu` less the path's charge, whose
input region keeps its size, holds byte `i` of the `k`-th written region's output word at that
region's offset plus `i`, and holds `b`'s byte at every offset no store of the path covers. -/
theorem lowerPath_run {loaded : LoadedElf} {prog : VerifiedProgram} {sys : SyscallHandler}
    (slots : prog.insns.size = prog.numSlots) {sv : Trjitt.SvmSyscalls.SysvarTable} (hsys : SysOk prog.cfg sv 1 {} sys) {size : Nat}
    {known : List (Nat × UInt8)} {budget fuel : Nat} {hints rest : List Bool} {final : St}
    {conds : List Cond}
    (ran : run (entryCtx loaded prog size known) none (fun _ => false) budget fuel
      (entrySt loaded prog) hints [] = .ok (.exit final, rest, conds))
    {c : SlabCircuit}
    (hc : pathCircuit? (runSpec (entryCtx loaded prog size known) final conds) = some c)
    {pubIo : List (BitVec 64)} {w : Nat → BitVec 64} (hsat : c.Sat pubIo w)
    {b : ByteArray} (cu : Int64) (r2 : UInt64) (hsize : b.size = size)
    (hknown : ∀ j v, lookup known j = some v → b.get! j = v) (hbud : (budget : Int) ≤ cu.toInt)
    (hin : AtomsHold pubIo (envOf prog b r2)
      (runSpec (entryCtx loaded prog size known) final conds).atoms)
    (hreq : ReqsHold {} pubIo (runSpec (entryCtx loaded prog size known) final conds)) :
    ∃ out k, (∀ F, runFuel prog sys (k + F) (scenarioVm loaded prog b cu r2) = .halt .ok out) ∧
      out.regs[0]!.toBitVec =
        ((runSpec (entryCtx loaded prog size known) final conds).outputs pubIo).getD 0 0#64 ∧
      out.cu.toInt = cu.toInt - final.used ∧
      out.mem.input.data.size = size ∧
      (∀ k, k < (writes final).length → ∀ i, i < ((writes final).getD k (0, .b1)).2.bytes.toNat →
        ((writes final).getD k (0, .b1)).1 + i < size →
        (out.mem.input.data.get! (((writes final).getD k (0, .b1)).1 + i)).toBitVec =
          (((runSpec (entryCtx loaded prog size known) final conds).outputs pubIo).getD (k + 1)
            0#64).extractLsb' (8 * i) 8) ∧
      (∀ j, j < size → (∀ p ∈ writes final, ¬ (p.1 ≤ j ∧ j < p.1 + p.2.bytes.toNat)) →
        out.mem.input.data.get! j = b.get! j) := by
  obtain ⟨hconds, houts⟩ := pathCircuit_sound hc hsat (envOf prog b r2) rfl hin hreq
  obtain ⟨out, k, hrun, hr0, hcu, hsz, hbytes⟩ :=
    path_run slots hsys ran cu r2 hsize hknown hbud hconds
  refine ⟨out, k, hrun, ?_, hcu, hsz, ?_, ?_⟩
  · have := houts 0 (by simp [runSpec])
    rw [this, hr0]
    rfl
  · intro m hm i hi hsz'
    have hwm : (writes final).getD m (0, .b1) = (writes final)[m] := by
      simp [List.getD_eq_getElem?_getD, hm]
    rw [hwm] at hi hsz' ⊢
    have hout : (runSpec (entryCtx loaded prog size known) final conds).outs.getD (m + 1) (.k 0) =
        pieceE (entryCtx loaded prog size known) final (writes final)[m] := by
      simp [runSpec, List.getD_eq_getElem?_getD, hm]
    have := houts (m + 1) (by simp [runSpec]; omega)
    rw [this, hout, pieceE_byte _ _ _ _ i hi, hbytes _ hsz']
  · intro j hj hcov
    rw [hbytes j hj]
    exact unwritten_cell loaded prog r2 hknown final j hcov

end SolanaLift.Path
