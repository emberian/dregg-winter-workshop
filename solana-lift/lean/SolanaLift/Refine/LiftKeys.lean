import SolanaLift.Refine.PdaKeys

/-!
# The handler lifted paths run under

`liftHandler c` is trjitt's built-in handler under `c` on the keys whose runtime bodies are proved
to match (`liftKeys`): the memory and log keys, the three sysvar getters and the two derivations,
with `sol_memcmp_`'s result, the typed getters' destinations and the derivations' seed descriptors
on the stack or the heap (`cmpOnFrame`, `svOnFrame`, `pdaOnFrame`).

* `sysOk_lift`: the symbolic executor's assumption holds of `liftHandler` on every key it has a
  rule for among `liftSymKeys`.
* `keyRel_lift`: every key of `liftHandler` is the runtime's, on contexts the slot's table
  describes, when the configuration computes the runtime's hash and curve decision.
* `svmCfg`, `sysvarCtx_svm`: the configuration of a verified program in a bank, and the
  invocation contexts it describes.
-/

namespace SolanaLift.Refine
open Trjitt Trjitt.Sbpf Trjitt.SvmSyscalls

set_option autoImplicit false

/-- The syscalls whose runtime bodies are proved to match trjitt's: the memory and log keys, the
    three sysvar getters and the two derivations. -/
def liftKeys : List UInt32 :=
  memLogKeys ++ [SYS_SOL_GET_CLOCK_SYSVAR, SYS_SOL_GET_RENT_SYSVAR, SYS_SOL_GET_SYSVAR,
    SYS_SOL_CREATE_PROGRAM_ADDRESS, SYS_SOL_TRY_FIND_PROGRAM_ADDRESS]

/-- The executor's syscall rules `liftHandler` meets with a runtime body proved to match: the
    memory and log rules, the three sysvar getters and the two derivations. A context for paths
    that reach `Svm.bpfExecute` (`SolanaLift.Path.liftCtx`) has these keys. -/
def liftSymKeys : List UInt32 :=
  [SYS_SOL_MEMCPY, SYS_SOL_MEMMOVE, SYS_SOL_MEMSET, SYS_SOL_MEMCMP, SYS_SOL_LOG,
    SYS_SOL_GET_CLOCK_SYSVAR, SYS_SOL_GET_RENT_SYSVAR, SYS_SOL_GET_SYSVAR,
    SYS_SOL_CREATE_PROGRAM_ADDRESS, SYS_SOL_TRY_FIND_PROGRAM_ADDRESS]

/-- trjitt's built-in handler under `c` on `liftKeys`, `sol_memcmp_`'s result, the typed getters'
    destinations and the derivations' seed descriptors on the stack or the heap. -/
def liftHandler (c : SyscallCfg) : SyscallHandler :=
  restrict liftKeys (cmpOnFrame c.vm (svOnFrame c.vm (pdaOnFrame c.vm (solanaBuiltinSyscallHandler c))))

/-- The symbolic executor's assumption holds of `liftHandler` on every key it has a rule for. -/
theorem sysOk_lift (c : SyscallCfg) (hal : c.checkAligned = true) :
    Decompile.Sym.SysOkOn liftSymKeys c.vm c.sysvars c.stackHeight c.crypto (liftHandler c) :=
  sysOk_restrict (sysOk_cmpOnFrame (sysOk_svOnFrame (sysOk_pdaOnFrame
    (Decompile.Sym.sys_ok_builtin_on _ c hal)))) (by
    intro k hk
    simp only [liftSymKeys, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [liftKeys, memLogKeys])

/-- **Every key of `liftHandler` is the runtime's**, on contexts the table describes, with the
    feature `get_sysvar_syscall_enabled` active (`hf`), when the configuration computes the
    runtime's hash and curve decision (`hcy`). Who discharges the hypotheses: `hcr` the program
    certificate (`ProgRel.cfgRel`); `hal`, `hcy` the syscall configuration (`svmCfg` meets both);
    `hf` the bank's feature set. -/
theorem keyRel_lift {p : Svm.Program} {c : SyscallCfg} (hcr : CfgRel c.vm p) (hal : c.checkAligned = true)
    (hcy : c.crypto = svmCrypto) (f : Svm.FeatureSet) (hf : f.active .get_sysvar_syscall_enabled = true)
    (invoke : Svm.Invoker) (key : UInt32) :
    KeyRelOn (fun _ env => SysvarCtx c env) p Eq key (liftHandler c) (Svm.syscallHandler f p.memCfg invoke) := by
  refine keyRelOn_restrict (fun k hk => ?_) key
  have hpda : ∀ k, k ≠ SYS_SOL_CREATE_PROGRAM_ADDRESS → k ≠ SYS_SOL_TRY_FIND_PROGRAM_ADDRESS → ∀ t,
      svOnFrame c.vm (solanaBuiltinSyscallHandler c) k t =
        svOnFrame c.vm (pdaOnFrame c.vm (solanaBuiltinSyscallHandler c)) k t := by
    intro k h3 h4 t
    simp only [svOnFrame, pdaOnFrame_ne h3 h4]
  have hsv : ∀ k, k ≠ SYS_SOL_GET_CLOCK_SYSVAR → k ≠ SYS_SOL_GET_RENT_SYSVAR →
      k ≠ SYS_SOL_CREATE_PROGRAM_ADDRESS → k ≠ SYS_SOL_TRY_FIND_PROGRAM_ADDRESS → ∀ t,
      cmpOnFrame c.vm (solanaBuiltinSyscallHandler c) k t =
        cmpOnFrame c.vm (svOnFrame c.vm (pdaOnFrame c.vm (solanaBuiltinSyscallHandler c))) k t := by
    intro k h1 h2 h3 h4 t
    unfold cmpOnFrame
    rw [svOnFrame_ne h1 h2, pdaOnFrame_ne h3 h4]
  have hm : ∀ k, k ≠ SYS_SOL_GET_CLOCK_SYSVAR → k ≠ SYS_SOL_GET_RENT_SYSVAR →
      k ≠ SYS_SOL_CREATE_PROGRAM_ADDRESS → k ≠ SYS_SOL_TRY_FIND_PROGRAM_ADDRESS →
      KeyRel p Eq k (cmpOnFrame c.vm (solanaBuiltinSyscallHandler c)) (Svm.syscallHandler f p.memCfg invoke) →
      KeyRelOn (fun _ env => SysvarCtx c env) p Eq k
        (cmpOnFrame c.vm (svOnFrame c.vm (pdaOnFrame c.vm (solanaBuiltinSyscallHandler c))))
        (Svm.syscallHandler f p.memCfg invoke) :=
    fun k h1 h2 h3 h4 hr => keyRelOn_congr (hsv k h1 h2 h3 h4) (KeyRel.on hr _)
  have hs : ∀ k, k ≠ SYS_SOL_MEMCMP → k ≠ SYS_SOL_CREATE_PROGRAM_ADDRESS →
      k ≠ SYS_SOL_TRY_FIND_PROGRAM_ADDRESS →
      KeyRelOn (fun _ env => SysvarCtx c env) p Eq k (svOnFrame c.vm (solanaBuiltinSyscallHandler c))
        (Svm.syscallHandler f p.memCfg invoke) →
      KeyRelOn (fun _ env => SysvarCtx c env) p Eq k
        (cmpOnFrame c.vm (svOnFrame c.vm (pdaOnFrame c.vm (solanaBuiltinSyscallHandler c))))
        (Svm.syscallHandler f p.memCfg invoke) :=
    fun k h0 h3 h4 hr => keyRelOn_cmpOnFrame h0 (keyRelOn_congr (hpda k h3 h4) hr)
  have hd : ∀ k, k ≠ SYS_SOL_MEMCMP → k ≠ SYS_SOL_GET_CLOCK_SYSVAR → k ≠ SYS_SOL_GET_RENT_SYSVAR →
      KeyRel p Eq k (pdaOnFrame c.vm (solanaBuiltinSyscallHandler c)) (Svm.syscallHandler f p.memCfg invoke) →
      KeyRelOn (fun _ env => SysvarCtx c env) p Eq k
        (cmpOnFrame c.vm (svOnFrame c.vm (pdaOnFrame c.vm (solanaBuiltinSyscallHandler c))))
        (Svm.syscallHandler f p.memCfg invoke) :=
    fun k h0 h1 h2 hr => keyRelOn_cmpOnFrame h0 (keyRelOn_svOnFrame h1 h2 (KeyRel.on hr _))
  simp only [liftKeys, memLogKeys, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hm _ (by decide) (by decide) (by decide) (by decide)
      (keyRel_cmpOnFrame (by decide) (memcpy_keyRel hcr f invoke))
  · exact hm _ (by decide) (by decide) (by decide) (by decide)
      (keyRel_cmpOnFrame (by decide) (log_keyRel hcr f invoke))
  · exact hm _ (by decide) (by decide) (by decide) (by decide)
      (keyRel_cmpOnFrame (by decide) (memmove_keyRel hcr f invoke))
  · exact hm _ (by decide) (by decide) (by decide) (by decide)
      (keyRel_cmpOnFrame (by decide) (memset_keyRel hcr f invoke))
  · exact hm _ (by decide) (by decide) (by decide) (by decide) (memcmp_keyRel hcr hal f invoke)
  · exact hm _ (by decide) (by decide) (by decide) (by decide)
      (keyRel_cmpOnFrame (by decide) (log64_keyRel f invoke))
  · exact hm _ (by decide) (by decide) (by decide) (by decide)
      (keyRel_cmpOnFrame (by decide) (logComputeUnits_keyRel f invoke))
  · exact hm _ (by decide) (by decide) (by decide) (by decide)
      (keyRel_cmpOnFrame (by decide) (logPubkey_keyRel hcr f invoke))
  · exact hs _ (by decide) (by decide) (by decide) (clock_keyRel hcr f invoke)
  · exact hs _ (by decide) (by decide) (by decide) (rent_keyRel hcr f invoke)
  · exact hs _ (by decide) (by decide) (by decide) (getSysvar_keyRel hcr f hf invoke)
  · exact hd _ (by decide) (by decide) (by decide) (create_keyRel hcr hal hcy f invoke)
  · exact hd _ (by decide) (by decide) (by decide) (find_keyRel hcr hal hcy f invoke)

/-- The syscall configuration of a verified program in a bank with feature set `f` and sysvar
    cache `sv`, computing the runtime's hash and curve decision. -/
def svmCfg (prog : VerifiedProgram) (f : Svm.FeatureSet) (sv : Svm.SysvarCache) : SyscallCfg :=
  { vm := prog.cfg, sysvars := tableOf sv,
    paramAddrRestrict := f.active .syscall_parameter_address_restrictions, crypto := svmCrypto }

/-- The invocation context of a program not owned by the deprecated loader, in a bank whose cache
    is coherent, is one `svmCfg` describes. -/
theorem sysvarCtx_svm (prog : VerifiedProgram) {f : Svm.FeatureSet} {sv : Svm.SysvarCache}
    (hco : sv.Coherent) {env : Svm.InvokeCtx} (hf : env.features = f) (hs : env.sysvars = sv)
    (hd : env.isDeprecated = false) : SysvarCtx (svmCfg prog f sv) env :=
  ⟨fun id => by rw [hs]; exact find_tableOf sv id, hs ▸ hco, hd, by rw [hf]; rfl⟩

end SolanaLift.Refine
