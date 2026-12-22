-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Cpi.Join

/-!
# The caller at a call, and what keeps its layout

`callerAt` is the caller as `join` sees it: the layout of its memory with the bytes the record read.
`step_layout`: without `virtual_address_space_adjustments` an instruction changes no region's size,
place or writability, so the layout at the start is the layout at every call.
`handler_invoke`: the runtime's handler at the two invocation numbers.
-/

namespace SolanaLift.Cpi
open PanZk.Zkvm Trjitt Svm Svm.Sys

set_option autoImplicit false

/-! ## The two syscall numbers -/

def abiOf (h : BitVec 32) : Option CpiAbi :=
  if h = 0xa22b9c85#32 then some .c else if h = 0xd7449092#32 then some .rust else none

def isInvoke (h : BitVec 32) : Bool := (abiOf h).isSome

theorem key_invoke_c (f : FeatureSet) : syscallByKey f false 0xa22b9c85 = some "sol_invoke_signed_c" := by
  unfold syscallByKey registeredSyscalls
  cases f.active .enable_sha512_syscall <;> cases f.active .get_sysvar_syscall_enabled <;>
    cases f.active .enable_get_epoch_stake_syscall <;>
    cases f.active .enable_big_mod_exp_syscall <;> decide +kernel

theorem key_invoke_rust (f : FeatureSet) :
    syscallByKey f false 0xd7449092 = some "sol_invoke_signed_rust" := by
  unfold syscallByKey registeredSyscalls
  cases f.active .enable_sha512_syscall <;> cases f.active .get_sysvar_syscall_enabled <;>
    cases f.active .enable_get_epoch_stake_syscall <;>
    cases f.active .enable_big_mod_exp_syscall <;> decide +kernel

/-- The runtime's handler at an invocation. -/
theorem handler_invoke {f : FeatureSet} {c : MemCfg} {invoke : Invoker} {h : BitVec 32} {abi : CpiAbi}
    (ha : abiOf h = some abi) {S S' : Svm.VmState} {env env' : InvokeCtx}
    (run : exec (Sys.invokeSigned abi invoke (S.getReg 1).toNat (S.getReg 2).toNat (S.getReg 3).toNat
      (S.getReg 4).toNat (S.getReg 5).toNat) { vm := S, ctx := env, memCfg := c } =
      (.ok (), { vm := S', ctx := env', memCfg := c })) :
    syscallHandler f c invoke (UInt32.ofBitVec h) S env = .exit S' env' := by
  unfold abiOf at ha
  split at ha
  · rename_i e; subst e; cases ha
    exact Refine.handler_exit (key_invoke_c f) rfl run
  split at ha
  · rename_i e; subst e; cases ha
    exact Refine.handler_exit (key_invoke_rust f) rfl run
  · cases ha

/-! ## The caller at a call -/

/-- A chunk put where a load of its address reads, whatever the region. -/
def fillAt (m : Memory) (l : Loc) (b : ByteArray) : Memory :=
  match l.region with
  | .rodata => { m with rodata := b.copySlice 0 m.rodata l.off b.size }
  | _ => put m l b

/-- The layout `L` with the chunks a record read. -/
def fill (c : MemCfg) : Memory → List Chunk → Memory
  | m, [] => m
  | m, k :: ks =>
    match m.translate c (addrOf k) k.2.length false with
    | some l =>
      if l.off + (bytesOf k).size ≤ (m.bytes l.region).size then fill c (fillAt m l (bytesOf k)) ks
      else fill c m ks
    | none => fill c m ks

theorem Shape.put {a : Memory} {l : Loc} {b : ByteArray} (h : l.off + b.size ≤ (a.bytes l.region).size) :
    Shape (Cpi.put a l b) a := by
  have hs := size_copy b (a.bytes l.region) l.off (by omega)
  unfold Cpi.put
  generalize b.copySlice 0 (a.bytes l.region) l.off b.size = x at hs
  have hs : x.size = (a.bytes l.region).size := by omega
  cases hr : l.region with
  | unmapped => exact .refl a
  | rodata => exact .refl a
  | stack => rw [hr] at hs; exact { Shape.refl a with stack := hs }
  | heap => rw [hr] at hs; exact { Shape.refl a with heap := hs }
  | input i =>
    rw [hr] at hs
    refine { Shape.refl a with input := ?_ }
    apply Array.ext_getElem?
    intro k
    simp only [Memory.setBytes, Array.getElem?_map, Array.getElem?_modify]
    split
    · rename_i e; subst e
      simp only [Memory.bytes] at hs
      cases hb : a.input[i]? <;> simp_all [meta_]
    · rfl

theorem fill_shape (c : MemCfg) : ∀ (ks : List Chunk) (m : Memory), Shape (fill c m ks) m
  | [], m => .refl m
  | k :: ks, m => by
    unfold fill
    split
    · split
      · rename_i l _ hf
        refine (fill_shape c ks _).trans ?_
        unfold fillAt
        split
        · rename_i hr
          rw [hr] at hf
          have hf : l.off + (bytesOf k).size ≤ m.rodata.size := hf
          have e : ((bytesOf k).copySlice 0 m.rodata l.off (bytesOf k).size).size = m.rodata.size := by
            have := size_copy (bytesOf k) m.rodata l.off (by omega)
            omega
          exact { Shape.refl m with rodata := e }
        · exact Shape.put hf
      · exact fill_shape c ks m
    · exact fill_shape c ks m

/-- The caller at the call `r` describes: the layout `L`, the bytes the record read, the context `env`
and what is left of `budget`. -/
def callerAt (L : Memory) (c : MemCfg) (budget : Nat) (env : InvokeCtx) (r : SbpfWordSem.CallRecord) :
    SysState where
  vm := { reg := (Vector.replicate 16 0).set 0 1, pc := 0, frames := [],
          mem := fill c { L with resizeDelta := env.txn.resizeDelta } r.reads, cu := budget - r.spent.toNat }
  ctx := env
  memCfg := c

/-- The context after the invocations of a tape, each joined with what answers for its callee. -/
def joins (L : Memory) (c : MemCfg) (budget : Nat) :
    InvokeCtx → List (SbpfWordSem.CallRecord × Invoker) → Option InvokeCtx
  | env, [] => some env
  | env, (r, o) :: rest =>
    (abiOf r.hash).bind fun abi => (join abi o r (callerAt L c budget env r)).bind fun env' =>
      joins L c budget env' rest

/-! ## Steps keep the layout -/

theorem shape_store (m : Memory) (l : Loc) (n : Nat) (v : UInt64) : Shape (m.store l n v) m := by
  have hs : (storeLE64 (m.bytes l.region) l.off v n).size = (m.bytes l.region).size := storeLE_size _ _ _ _
  unfold Memory.store
  generalize storeLE64 (m.bytes l.region) l.off v n = x at hs
  cases hr : l.region with
  | unmapped => exact .refl m
  | rodata => exact .refl m
  | stack => rw [hr] at hs; exact { Shape.refl m with stack := hs }
  | heap => rw [hr] at hs; exact { Shape.refl m with heap := hs }
  | input i =>
    rw [hr] at hs
    refine { Shape.refl m with input := ?_ }
    apply Array.ext_getElem?
    intro k
    simp only [Memory.setBytes, Array.getElem?_map, Array.getElem?_modify]
    split
    · rename_i e; subst e
      simp only [Memory.bytes] at hs
      cases hb : m.input[i]? <;> simp_all [meta_]
    · rfl

/-- The memory an instruction leaves has the layout it found, when no store grows a region. -/
def KeepsLayout (m : Memory) : ExecResult → Prop
  | .next x | .syscall _ x | .exit x => Shape x.mem m
  | .fault _ => True

theorem exec_layout (p : Program) (hv : p.vasAdjust = false) (m : Machine) (i : Svm.Instr) :
    KeepsLayout m.mem (Svm.exec p m i) := by
  have push : ∀ (x : Machine) (n : Nat), pushFrame p m = .ok x → Shape (x.setPc n).mem m.mem := by
    intro x n h
    unfold pushFrame at h
    split at h
    · cases h
    · cases h; exact .refl _
  cases i with
  | store sz d off src =>
    have g : ∀ va n, m.mem.growForWrite p.memCfg va n = m.mem := fun va n => growForWrite_flat _ hv _ _ _
    simp only [Svm.exec, g]
    split
    · trivial
    · exact shape_store _ _ _ _
  | _ =>
    simp only [Svm.exec]
    repeat' split
    all_goals first
      | trivial
      | exact .refl _
      | exact push _ _ ‹_›

/-- `KeepsLayout` of a step. -/
def KeptBy (m : Memory) : StepResult → Prop
  | .next x | .syscall _ x | .exit x => Shape x.mem m
  | .fault _ _ => True

theorem step_layout (p : Program) (hv : p.vasAdjust = false) {S : Svm.VmState} {r : StepResult}
    (h : Svm.step p S = r) : KeptBy S.mem r := by
  subst h
  unfold Svm.step
  split
  · trivial
  split
  · trivial
  split
  · trivial
  rename_i i _
  have := exec_layout p hv S.toMachine i
  revert this
  cases Svm.exec p S.toMachine i <;> exact id

end SolanaLift.Cpi
