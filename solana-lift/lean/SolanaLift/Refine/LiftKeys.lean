import SolanaLift.Refine.PdaKeys

/-!
# The handler lifted paths run under

`liftHandler c` is trjitt's built-in handler under `c` on the keys whose runtime bodies are proved
to match (`liftKeys`): the memory and log keys, the three sysvar getters, the two derivations and
`sol_get_stack_height`, with `sol_memcmp_`'s result and the typed getters' destinations on the stack or the heap and the
derivations' seed descriptors on the stack, the heap or the read-only image (`cmpOnFrame`,
`svOnFrame`, `descsOnFrame`).

* `sysOk_lift`: the symbolic executor's assumption holds of `liftHandler` on every key it has a
  rule for among `liftSymKeys`.
* `HandlerCtx`: what `liftHandler` needs of the runtime's invocation context: the slot's table
  serves its sysvar cache (`SysvarCtx`) and its stack height is the configuration's.
* `stackHeight_keyRel`: `sol_get_stack_height` is the runtime's on such contexts.
* `keyRel_lift`: every key of `liftHandler` is the runtime's, on those contexts, when the
  configuration computes the runtime's hash and curve decision.
* `svmCfg`, `handlerCtx_svm`: the configuration of a verified program in a bank, and the
  invocation contexts of a top-level instruction it describes.
-/

namespace SolanaLift.Refine
open Trjitt Trjitt.Sbpf Trjitt.SvmSyscalls

set_option autoImplicit false

/-- What `liftHandler` under `c` needs of the runtime's invocation context `env`: the slot's table
    serves what the context's sysvar cache serves (`SysvarCtx`), and the context's stack height is
    the one the configuration returns for `sol_get_stack_height`. Who discharges it:
    `handlerCtx_svm` for a top-level instruction. -/
structure HandlerCtx (c : SyscallCfg) (env : Svm.InvokeCtx) : Prop where
  sysvars : SysvarCtx c env
  height : env.txn.stackHeight = c.stackHeight

theorem key_stackHeight (f : Svm.FeatureSet) :
    Svm.syscallByKey f false SYS_SOL_GET_STACK_HEIGHT = some "sol_get_stack_height" := by
  unfold Svm.syscallByKey Svm.registeredSyscalls
  cases f.active .enable_sha512_syscall <;> cases f.active .get_sysvar_syscall_enabled <;>
    cases f.active .enable_get_epoch_stake_syscall <;>
    cases f.active .enable_big_mod_exp_syscall <;> decide +kernel

/-- **`sol_get_stack_height`.** On every context whose stack height is the configuration's, the
    runtime's body charges the same 100 units and sets the same `r0`. -/
theorem stackHeight_keyRel {p : Svm.Program} {c : SyscallCfg} (f : Svm.FeatureSet) (invoke : Svm.Invoker) :
    KeyRelOn (fun _ env => env.txn.stackHeight = c.stackHeight) p Eq SYS_SOL_GET_STACK_HEIGHT
      (solanaBuiltinSyscallHandler c) (Svm.syscallHandler f p.memCfg invoke) := by
  intro j s env hs hh
  have e : solanaBuiltinSyscallHandler c SYS_SOL_GET_STACK_HEIGHT j =
      match consumeCu j 100 with
      | none => .halt .outOfCompute { j with cu := -1 }
      | some st1 => .cont (st1.setReg 0 c.stackHeight.toUInt64) := rfl
  rw [e]
  cases h1 : consumeCu j 100 with
  | none => trivial
  | some s1 =>
  obtain ⟨e1, hpos, e3⟩ := Decompile.Contract.consume_some h1
  have hcu := hs.cu_toInt
  have hc : 100 ≤ s.cu := by simp at e3; omega
  refine ⟨_, _, handler_exit (key_stackHeight f) rfl
    (st := Sys.withR0 (Sys.withCu ⟨s, env, p.memCfg⟩ 100) env.txn.stackHeight)
    (Sys.Ret.bind (Sys.Ret.charge hc) (Sys.Ret.bind (Sys.Ret.getCtx _) (Sys.Ret.setR0 _ _))), rfl, ?_, rfl⟩
  rw [e1, show c.stackHeight.toUInt64 = UInt64.ofNat env.txn.stackHeight by rw [hh]]
  exact rel_withR0 hs (by rw [e3]; rfl) hc _

/-- The syscalls whose runtime bodies are proved to match trjitt's: the memory and log keys, the
    three sysvar getters, the two derivations and `sol_get_stack_height`. -/
def liftKeys : List UInt32 :=
  memLogKeys ++ [SYS_SOL_GET_CLOCK_SYSVAR, SYS_SOL_GET_RENT_SYSVAR, SYS_SOL_GET_SYSVAR,
    SYS_SOL_CREATE_PROGRAM_ADDRESS, SYS_SOL_TRY_FIND_PROGRAM_ADDRESS, SYS_SOL_GET_STACK_HEIGHT]

/-- The executor's syscall rules `liftHandler` meets with a runtime body proved to match: the
    memory and log rules, the three sysvar getters, the two derivations and
    `sol_get_stack_height`. A context for paths that reach `Svm.bpfExecute`
    (`SolanaLift.Path.liftCtx`) has these keys. -/
def liftSymKeys : List UInt32 :=
  [SYS_SOL_MEMCPY, SYS_SOL_MEMMOVE, SYS_SOL_MEMSET, SYS_SOL_MEMCMP, SYS_SOL_LOG,
    SYS_SOL_GET_CLOCK_SYSVAR, SYS_SOL_GET_RENT_SYSVAR, SYS_SOL_GET_SYSVAR,
    SYS_SOL_CREATE_PROGRAM_ADDRESS, SYS_SOL_TRY_FIND_PROGRAM_ADDRESS, SYS_SOL_GET_STACK_HEIGHT]

/-- trjitt's built-in handler under `c` on `liftKeys`, `sol_memcmp_`'s result, the typed getters'
    destinations on the stack or the heap, and the derivations' seed descriptors on the stack, the heap or the read-only image. -/
def liftHandler (c : SyscallCfg) : SyscallHandler :=
  restrict liftKeys (cmpOnFrame c.vm (svOnFrame c.vm (descsOnFrame c.vm (solanaBuiltinSyscallHandler c))))

/-- The symbolic executor's assumption holds of `liftHandler` on every key it has a rule for. -/
theorem sysOk_lift (c : SyscallCfg) (hal : c.checkAligned = true) :
    Decompile.Sym.SysOkOn liftSymKeys c.vm c.sysvars c.stackHeight c.crypto (liftHandler c) :=
  sysOk_restrict (sysOk_cmpOnFrame (sysOk_svOnFrame (sysOk_descsOnFrame
    (Decompile.Sym.sys_ok_builtin_on _ c hal)))) (by
    intro k hk
    simp only [liftSymKeys, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [liftKeys, memLogKeys])

/-- **Every key of `liftHandler` is the runtime's**, on contexts `HandlerCtx` describes, with the
    feature `get_sysvar_syscall_enabled` active (`hf`), when the configuration computes the
    runtime's hash and curve decision (`hcy`). Who discharges the hypotheses: `hcr` the program
    certificate (`ProgRel.cfgRel`); `hal`, `hcy` the syscall configuration (`svmCfg` meets both);
    `hf` the bank's feature set. -/
theorem keyRel_lift {p : Svm.Program} {c : SyscallCfg} (hcr : CfgRel c.vm p) (hal : c.checkAligned = true)
    (hcy : c.crypto = svmCrypto) (f : Svm.FeatureSet) (hf : f.active .get_sysvar_syscall_enabled = true)
    (invoke : Svm.Invoker) (key : UInt32) :
    KeyRelOn (fun _ env => HandlerCtx c env) p Eq key (liftHandler c) (Svm.syscallHandler f p.memCfg invoke) := by
  refine keyRelOn_restrict (fun k hk => ?_) key
  by_cases hsh : k = SYS_SOL_GET_STACK_HEIGHT
  · subst hsh
    exact keyRelOn_cmpOnFrame (by decide) (keyRelOn_svOnFrame (by decide) (by decide)
      (keyRelOn_congr (fun t => (descsOnFrame_ne (by decide) (by decide) (by decide) t).symm)
        ((stackHeight_keyRel f invoke).mono (fun _ _ h => h.height))))
  refine KeyRelOn.mono (P := fun _ env => SysvarCtx c env) (fun _ _ h => h.sysvars) ?_
  have hpda : ∀ k, k ≠ SYS_SOL_CREATE_PROGRAM_ADDRESS → k ≠ SYS_SOL_TRY_FIND_PROGRAM_ADDRESS →
      k ≠ SYS_SOL_LOG_DATA → ∀ t,
      svOnFrame c.vm (solanaBuiltinSyscallHandler c) k t =
        svOnFrame c.vm (descsOnFrame c.vm (solanaBuiltinSyscallHandler c)) k t := by
    intro k h3 h4 h5 t
    simp only [svOnFrame, descsOnFrame_ne h3 h4 h5]
  have hsv : ∀ k, k ≠ SYS_SOL_GET_CLOCK_SYSVAR → k ≠ SYS_SOL_GET_RENT_SYSVAR →
      k ≠ SYS_SOL_CREATE_PROGRAM_ADDRESS → k ≠ SYS_SOL_TRY_FIND_PROGRAM_ADDRESS → k ≠ SYS_SOL_LOG_DATA → ∀ t,
      cmpOnFrame c.vm (solanaBuiltinSyscallHandler c) k t =
        cmpOnFrame c.vm (svOnFrame c.vm (descsOnFrame c.vm (solanaBuiltinSyscallHandler c))) k t := by
    intro k h1 h2 h3 h4 h5 t
    unfold cmpOnFrame
    rw [svOnFrame_ne h1 h2, descsOnFrame_ne h3 h4 h5]
  have hm : ∀ k, k ≠ SYS_SOL_GET_CLOCK_SYSVAR → k ≠ SYS_SOL_GET_RENT_SYSVAR →
      k ≠ SYS_SOL_CREATE_PROGRAM_ADDRESS → k ≠ SYS_SOL_TRY_FIND_PROGRAM_ADDRESS → k ≠ SYS_SOL_LOG_DATA →
      KeyRel p Eq k (cmpOnFrame c.vm (solanaBuiltinSyscallHandler c)) (Svm.syscallHandler f p.memCfg invoke) →
      KeyRelOn (fun _ env => SysvarCtx c env) p Eq k
        (cmpOnFrame c.vm (svOnFrame c.vm (descsOnFrame c.vm (solanaBuiltinSyscallHandler c))))
        (Svm.syscallHandler f p.memCfg invoke) :=
    fun k h1 h2 h3 h4 h5 hr => keyRelOn_congr (hsv k h1 h2 h3 h4 h5) (KeyRel.on hr _)
  have hs : ∀ k, k ≠ SYS_SOL_MEMCMP → k ≠ SYS_SOL_CREATE_PROGRAM_ADDRESS →
      k ≠ SYS_SOL_TRY_FIND_PROGRAM_ADDRESS → k ≠ SYS_SOL_LOG_DATA →
      KeyRelOn (fun _ env => SysvarCtx c env) p Eq k (svOnFrame c.vm (solanaBuiltinSyscallHandler c))
        (Svm.syscallHandler f p.memCfg invoke) →
      KeyRelOn (fun _ env => SysvarCtx c env) p Eq k
        (cmpOnFrame c.vm (svOnFrame c.vm (descsOnFrame c.vm (solanaBuiltinSyscallHandler c))))
        (Svm.syscallHandler f p.memCfg invoke) :=
    fun k h0 h3 h4 h5 hr => keyRelOn_cmpOnFrame h0 (keyRelOn_congr (hpda k h3 h4 h5) hr)
  have hd : ∀ k, k ≠ SYS_SOL_MEMCMP → k ≠ SYS_SOL_GET_CLOCK_SYSVAR → k ≠ SYS_SOL_GET_RENT_SYSVAR →
      KeyRel p Eq k (descsOnFrame c.vm (solanaBuiltinSyscallHandler c)) (Svm.syscallHandler f p.memCfg invoke) →
      KeyRelOn (fun _ env => SysvarCtx c env) p Eq k
        (cmpOnFrame c.vm (svOnFrame c.vm (descsOnFrame c.vm (solanaBuiltinSyscallHandler c))))
        (Svm.syscallHandler f p.memCfg invoke) :=
    fun k h0 h1 h2 hr => keyRelOn_cmpOnFrame h0 (keyRelOn_svOnFrame h1 h2 (KeyRel.on hr _))
  simp only [liftKeys, memLogKeys, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hm _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (keyRel_cmpOnFrame (by decide) (memcpy_keyRel hcr f invoke))
  · exact hm _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (keyRel_cmpOnFrame (by decide) (log_keyRel hcr f invoke))
  · exact hm _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (keyRel_cmpOnFrame (by decide) (memmove_keyRel hcr f invoke))
  · exact hm _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (keyRel_cmpOnFrame (by decide) (memset_keyRel hcr f invoke))
  · exact hm _ (by decide) (by decide) (by decide) (by decide) (by decide) (memcmp_keyRel hcr hal f invoke)
  · exact hm _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (keyRel_cmpOnFrame (by decide) (log64_keyRel f invoke))
  · exact hm _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (keyRel_cmpOnFrame (by decide) (logComputeUnits_keyRel f invoke))
  · exact hm _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (keyRel_cmpOnFrame (by decide) (logPubkey_keyRel hcr f invoke))
  · exact hs _ (by decide) (by decide) (by decide) (by decide) (clock_keyRel hcr f invoke)
  · exact hs _ (by decide) (by decide) (by decide) (by decide) (rent_keyRel hcr f invoke)
  · exact hs _ (by decide) (by decide) (by decide) (by decide) (getSysvar_keyRel hcr f hf invoke)
  · exact hd _ (by decide) (by decide) (by decide) (create_keyRel hcr hal hcy f invoke)
  · exact hd _ (by decide) (by decide) (by decide) (find_keyRel hcr hal hcy f invoke)
  · exact absurd rfl hsh

/-- The syscall configuration of a verified program in a bank with feature set `f` and sysvar
    cache `sv`, computing the runtime's hash and curve decision. -/
def svmCfg (prog : VerifiedProgram) (f : Svm.FeatureSet) (sv : Svm.SysvarCache) : SyscallCfg :=
  { vm := prog.cfg, sysvars := tableOf sv,
    paramAddrRestrict := f.active .syscall_parameter_address_restrictions, crypto := svmCrypto }

/-- The invocation context of a top-level instruction (stack height 1) of a program not owned by
    the deprecated loader, in a bank whose cache is coherent, is one `svmCfg` describes. -/
theorem handlerCtx_svm (prog : VerifiedProgram) {f : Svm.FeatureSet} {sv : Svm.SysvarCache}
    (hco : sv.Coherent) {env : Svm.InvokeCtx} (hf : env.features = f) (hs : env.sysvars = sv)
    (hd : env.isDeprecated = false) (hh : env.txn.stackHeight = 1) : HandlerCtx (svmCfg prog f sv) env :=
  ⟨⟨fun id => by rw [hs]; exact find_tableOf sv id, hs ▸ hco, hd, by rw [hf]; rfl⟩, hh⟩

end SolanaLift.Refine
