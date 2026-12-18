import Trjitt.Decompile.SymStep
import Trjitt.MainnetInputs

/-!
# A path of any program, from the runtime's entry state

`Trjitt.Decompile.Sym.run` executes a program symbolically along one path:
registers and memory contents are expressions over the bytes of the
serialized input, every address is concrete, and each branch that depends on
the input records the condition the path took. Its soundness (`run_sound`)
is stated from any related pair of states. This file supplies the pair every
instruction starts from, for every program: the state the runtime enters a
program in (`MainnetBench.scenarioVm`: registers, an all-zero stack and heap,
the read-only image, the serialized input), and the executor's entry state
for it.

* `entryCtx`, `entrySt`: the executor's context and entry state. The input
  bytes listed in `known` are fixed (the layout: account count, duplicate
  markers, data lengths, instruction length); every other input byte is a
  variable of the path. Register 2 is the variable `var 0`, since the runtime
  passes either zero or the address of the instruction data there.
* `entry_rel`: the runtime's entry state on any input of that size holding
  the known bytes is related to `entrySt`.
* `path_run`: **a path the executor accepts is a run.** If `Sym.run` reaches
  the outermost exit from `entrySt`, then on every input of the path's layout
  that satisfies the recorded conditions, the reference machine halts
  successfully from the runtime's entry state, with register 0, the units
  left and every byte of the input region given by the path's final
  expressions over the input bytes.

Nothing in the conclusion mentions the stack or the heap: along a path every
load is answered by the store that wrote the bytes or by the input, so the
only memory a path's relation has is the input region, read and written at
fixed offsets.

The run is under any syscall handler that meets the executor's assumption
(`SysOk`: the copy and log syscalls behave as the executor models them);
`sys_ok_builtin` is that fact for trjitt's built-in handler.
-/

namespace SolanaLift.Path
open Trjitt Trjitt.Sbpf Trjitt.MainnetBench Trjitt.Decompile.Sym

set_option autoImplicit false

/-- Register 10 at entry, as `scenarioVm` sets it. -/
def entryR10 (loaded : LoadedElf) (prog : VerifiedProgram) : UInt64 :=
  (scenarioVm loaded prog ByteArray.empty 0).regs[10]!

/-- Every byte of the read-only image, as the executor's table. -/
def roOf (loaded : LoadedElf) : List (Nat × UInt8) :=
  (List.range loaded.rodata.size).map fun j => (j, loaded.rodata.get! j)

/-- The size of the stack `scenarioVm` gives a program. -/
def entryStackSize (loaded : LoadedElf) (prog : VerifiedProgram) : Nat :=
  let hasInternalCalls := prog.insns.any fun o => match o with
    | some (.callImm _) | some (.callReg _) => true
    | _ => false
  if !hasInternalCalls then 4096
  else if loaded.version.stackFrameGaps then 131072
  else 65536

/-- The executor's context for a program entered by the runtime on an input
of `size` bytes whose bytes at the offsets in `known` are fixed. -/
def entryCtx (loaded : LoadedElf) (prog : VerifiedProgram) (size : Nat)
    (known : List (Nat × UInt8)) : Ctx :=
  let vm := scenarioVm loaded prog ByteArray.empty 0
  { ver := prog.version, cfg := prog.cfg, code := [(0, prog.insns)]
    stack := ⟨0x200000000, entryStackSize loaded prog⟩
    heap := ⟨0x300000000, 32768⟩
    input := ⟨0x400000000, size⟩
    rodata := ⟨vm.mem.rodata.vaddr, vm.mem.rodata.data.size⟩
    known, ro := roOf loaded }

/-- The executor's entry state: the runtime's registers, register 2 a variable. -/
def entrySt (loaded : LoadedElf) (prog : VerifiedProgram) : St :=
  { pc := prog.entryPc
    regs := #[.k 0, .k 0x400000000, .var 0, .k 0, .k 0, .k 0, .k 0, .k 0, .k 0, .k 0,
      .k (entryR10 loaded prog)]
    frames := #[], stack := [], heap := [], input := [], used := 0, steps := 0 }

/-- The environment of a path on input `b`: the input bytes, and the value
the runtime passes in register 2. -/
def envOf (prog : VerifiedProgram) (b : ByteArray) (r2 : UInt64) : Env :=
  { ver := prog.version, input := b, vars := [r2] }

theorem lookup_map (f : Nat → UInt8) : ∀ (l : List Nat) (j : Nat) (v : UInt8),
    lookup (l.map fun i => (i, f i)) j = some v → v = f j
  | [], _, _, h => by cases h
  | i :: l, j, v, h => by
    simp only [List.map_cons, lookup] at h
    split at h
    · rename_i e
      cases h
      rw [e]
    · exact lookup_map f l j v h

theorem pushZeroBytes_get! : ∀ (k : Nat) (buf : ByteArray) (i : Nat),
    (∀ j, buf.get! j = 0) → (Trjitt.ElfReloc.pushZeroBytes k buf).get! i = 0
  | 0, _, i, h => h i
  | k + 1, buf, i, h => by
    unfold Trjitt.ElfReloc.pushZeroBytes
    apply pushZeroBytes_get! k (buf.push 0) i
    intro j
    cases buf with
    | mk data =>
      have hz : ∀ j : Nat, data[j]! = 0 := fun j => h j
      show (data.push 0)[j]! = 0
      by_cases hj : j < data.size
      · rw [getElem!_pos _ j (by rw [Array.size_push]; omega), Array.getElem_push_lt hj,
          ← getElem!_pos _ j hj]
        exact hz j
      · by_cases heq : j = data.size
        · subst heq
          rw [getElem!_pos _ _ (by rw [Array.size_push]; omega), Array.getElem_push_eq]
        · rw [getElem!_neg _ j (by rw [Array.size_push]; omega)]; rfl

/-- A zero-filled buffer reads zero everywhere. -/
theorem zeros_get! (n i : Nat) : (Trjitt.Sbpf.zeroByteArray n).get! i = 0 := by
  show (Trjitt.ElfReloc.pushZeroBytes n (ByteArray.emptyWithCapacity n)).get! i = 0
  apply pushZeroBytes_get!
  intro j
  show (ByteArray.emptyWithCapacity n).data[j]! = 0
  have hsz : (ByteArray.emptyWithCapacity n).data.size = 0 := rfl
  rw [getElem!_neg _ j (by omega)]; rfl

theorem toUInt8_toUInt64 (x : UInt8) : x.toUInt64.toUInt8 = x := by
  apply UInt8.toNat_inj.mp
  simp

/-- A zero-filled writable region is a region whose cells all evaluate to zero. -/
theorem zero_region (ρ : Env) (vaddr : UInt64) (n : Nat) (r : MemRegion) (cell : Nat → E)
    (hv : r.vaddr = vaddr) (hd : r.data = Trjitt.Sbpf.zeroByteArray n) (hw : r.writable = true)
    (hc : ∀ j, (cell j).eval ρ = 0) : Region ρ ⟨vaddr, n⟩ r cell :=
  ⟨hv, by rw [hd]; exact Trjitt.Sbpf.zeroByteArray_size n, hw,
    fun j _ => by rw [hd, zeros_get!, hc]; rfl⟩

/-- The context describes the program, when its slot table has one entry per slot. -/
theorem entry_agrees (loaded : LoadedElf) (prog : VerifiedProgram) (size : Nat)
    (known : List (Nat × UInt8)) (slots : prog.insns.size = prog.numSlots) :
    Agrees (entryCtx loaded prog size known) prog := by
  refine ⟨rfl, rfl, ?_⟩
  intro pc i h
  simp only [entryCtx, Code.fetch] at h
  split at h
  · rename_i hpc
    refine ⟨by omega, ?_⟩
    simp only [Nat.sub_zero] at h
    cases hx : prog.insns[pc]! with
    | none => rw [hx] at h; simp [Option.join] at h
    | some x =>
      rw [hx] at h
      have e : x = i := by simpa [Option.join] using h
      rw [e]
  · cases h

/-- **The entry states are related.** On any input of `size` bytes holding the
known bytes, with any units and any register 2. -/
theorem entry_rel (loaded : LoadedElf) (prog : VerifiedProgram) {size : Nat}
    {known : List (Nat × UInt8)} {b : ByteArray} (cu : Int64) (r2 : UInt64)
    (hsize : b.size = size) (hknown : ∀ j v, lookup known j = some v → b.get! j = v) :
    Rel (entryCtx loaded prog size known) (envOf prog b r2) cu.toInt (entrySt loaded prog)
      (scenarioVm loaded prog b cu r2) := by
  refine ⟨rfl, rfl, rfl, ?_, rfl, ?_, ?_,
    zero_region _ _ (entryStackSize loaded prog) _ _ rfl
      (by simp only [scenarioVm, entryStackSize]; rfl) rfl (fun _ => rfl),
    zero_region _ _ 32768 _ _ rfl (by simp only [scenarioVm]) rfl (fun _ => rfl),
    ⟨rfl, hsize, rfl, ?_⟩, ⟨rfl, rfl, ?_⟩, rfl, fun i h => absurd h (Nat.not_lt_zero i)⟩
  · intro i hi
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
    | 5, _ => rfl
    | 6, _ => rfl
    | 7, _ => rfl
    | 8, _ => rfl
    | 9, _ => rfl
    | 10, _ => rfl
    | n + 11, h => exact absurd h (by omega)
  · intro i h
    exact absurd h (Nat.not_lt_zero i)
  · show cu.toInt = cu.toInt - ((0 : Nat) : Int)
    omega
  · intro j _
    show b.get! j = ((St.cell (entryCtx loaded prog size known) (entrySt loaded prog) .input j).eval
      (envOf prog b r2)).toUInt8
    simp only [St.cell, entrySt, Log.byteAt, entryCtx]
    cases hk : lookup known j with
    | some v => simp only [E.eval]; rw [toUInt8_toUInt64]; exact hknown j v hk
    | none => simp only [E.eval, envOf]; rw [toUInt8_toUInt64]
  · intro j v h _
    exact (lookup_map (fun i => loaded.rodata.get! i) _ j v h).symm

/-- **A path the executor accepts is a run.** `ran` is a successful symbolic
run to the outermost exit from the runtime's entry state, for inputs of
`size` bytes with the bytes of `known` fixed. Then for every input `b` of that
layout on which the path's recorded conditions hold, every units `cu` covering
the path's budget, and every register 2, the reference machine halts
successfully from `scenarioVm`, and the state it halts in has register 0, the
units and the whole input region given by the path's final expressions.

Who discharges the hypotheses: `slots` and `hsys` are facts of the program
certificate and of the handler (`sys_ok_builtin` for the built-in one); `ran`
is the evaluation of `Sym.run`, a computation; `hsize`, `hknown` and `hc` are
what the path's circuit states of its input words. -/
theorem path_run {loaded : LoadedElf} {prog : VerifiedProgram} {sys : SyscallHandler}
    (slots : prog.insns.size = prog.numSlots) {sv : Trjitt.SvmSyscalls.SysvarTable} (hsys : SysOk prog.cfg sv 1 {} sys) {size : Nat}
    {known : List (Nat × UInt8)} {budget fuel : Nat} {hints rest : List Bool} {final : St}
    {conds : List Cond}
    (ran : run (entryCtx loaded prog size known) none (fun _ => false) budget fuel
      (entrySt loaded prog) hints [] = .ok (.exit final, rest, conds))
    {b : ByteArray} (cu : Int64) (r2 : UInt64) (hsize : b.size = size)
    (hknown : ∀ j v, lookup known j = some v → b.get! j = v) (hbud : (budget : Int) ≤ cu.toInt)
    (hc : ∀ x ∈ conds, x.holds (envOf prog b r2)) :
    ∃ out k, (∀ F, runFuel prog sys (k + F) (scenarioVm loaded prog b cu r2) = .halt .ok out) ∧
      out.regs[0]! = (final.regs[0]!).eval (envOf prog b r2) ∧
      out.cu.toInt = cu.toInt - final.used ∧
      out.mem.input.data.size = size ∧
      ∀ j, j < size → out.mem.input.data.get! j =
        ((final.cell (entryCtx loaded prog size known) .input j).eval (envOf prog b r2)).toUInt8 := by
  obtain ⟨out, rel, k, hk⟩ :=
    run_sound (p := prog) (sys := sys) (ρ := envOf prog b r2) (c0 := cu.toInt)
      (entry_agrees loaded prog size known slots) rfl hsys (Trjitt.Decompile.Sym.SvRel.nil rfl _ _) rfl hbud fuel _ _ hints [] _ rest conds
      (entry_rel loaded prog cu r2 hsize hknown) ran hc
  exact ⟨out, k, hk, rel.regs 0 (by omega), rel.cu, rel.input.size, rel.input.bytes⟩

end SolanaLift.Path
