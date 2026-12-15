-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.CompileSound
import Dreggference.Evm.Tactics
import Dreggference.Evm.DreggFiVault
import Dreggference.Evm.KeccakReceiptVerifier
import Dreggference.Evm.DreggFiSpineBridge
import Dreggference.Evm.PikkuFoldVerifier
import Dreggference.Evm.DreggPortal
import Dreggference.Evm.DreggFiVaultJoinSplit
import Dsig.Tactics.StdAxioms
import Dsig.Tooth

/-!
# DreggFi EVM Artifacts: Direct `emberian/jaune` Refinement & Tactic-Driven Contract Proofs

`dreggFiArtifacts` lists every single-source DreggFi EVM contract (`KeccakReceiptVerifier`,
`DreggFiVault`, `DreggFiSpineBridge`). `emit-dreggfi-evm` (`Dreggference.Evm.EmitMain`) writes
`<name>.bin` only when `EvmProg.compile prog` returns `.ok code`, and writes exactly that `code`.

## Direct `Jaune` Refinement (Zero Homemade EVM Semantics)
- `dreggFiArtifacts_refine_exit`: `ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) (prog.eval ctx s)`
- `dreggFiArtifacts_refine`: exact settled equality
  `(Jaune.Frame.run ⟨0, f.message.context, s⟩ >>= Jaune.settle f) = (prog.eval f.message.context s >>= Jaune.settle f)`
- `dreggFiArtifacts_refine_entered`: full `Jaune.enter` + `Jaune.Frame.run` + `Jaune.settle`
  equality with zero stack or PC side-conditions.

## Tactic-Verified Contract Security & Frame Properties (`evm_frame`, `evm_vcgen`)
Using the compositional Hoare / frame tactics in `Dreggference.Evm.Tactics`, we also prove:
- View purity (`EvmWorldPure`, neither persistent nor EIP-1153 transient storage mutated) for
  `krvVerifyReceipt`, `krvReceiptLeafExpr`, `krvReceiptNodeExpr`, `eSpendStatementsRootAt4`,
  and the nested disjoint-scratch `eFlashFillStatementsRootNestedM`;
- Storage purity (`EvmStoragePure`) for EIP-1153 `TSTORE` mutex acquisition (`vAcquireOuterMutex`),
  and transient-storage purity (`EvmTStoragePure`) for `krvInitialize`, `krvRegisterBatchRoot`,
  and `bridgeInitialize`;
- Unconditional non-payable revert guards (`IsRevertOrHalt` whenever `ctx.value ≠ 0`) for
  `krvInitialize`, `krvRegisterBatchRoot`, `krvVerifyReceipt`, `vaultInitialize`, and
  `bridgeInitialize`;
- Unconditional EIP-1153 `TSTORE` reentrancy revert guards (`IsRevertOrHalt` whenever the
  transient mutex slot is non-zero) for `vAcquireOuterMutex`, `vWithOuterMutex`, and
  `vWithSettleMutex`.
-/

namespace Dreggference.Evm

set_option autoImplicit false

open Tactics Elab

/-- Every single-source DreggFi EVM contract, in emission order. -/
def dreggFiArtifacts : List (String × EvmProg) := [
  ("KeccakReceiptVerifier", keccakReceiptVerifierProg),
  ("DreggFiVault", dreggFiVaultProg),
  ("DreggFiSpineBridge", dreggFiSpineBridgeProg),
  ("PikkuFoldVerifier", pikkuFoldVerifierProg),
  ("DreggPortal", dreggPortalProg),
  ("DreggFiJoinSplitVault", dreggFiJoinSplitVaultProg)
]

/-! ## 1. Direct `emberian/jaune` Refinement Theorems -/

/-- Observational-exit refinement directly against `Jaune.Frame.run` for every listed artifact. -/
theorem dreggFiArtifacts_refine_exit (name : String) (prog : EvmProg)
    (_hMem : (name, prog) ∈ dreggFiArtifacts) (code : ByteArray)
    (hComp : EvmProg.compile prog = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code)
    (s : Jaune.Frame.State) (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) (prog.eval ctx s) :=
  evmCompile_sound_jaune_exit prog code hComp ctx hCode s hEmpty

/-- Exact settled-result refinement (`=`) directly against `Jaune.Frame.run >>= Jaune.settle` for
    every listed artifact. -/
theorem dreggFiArtifacts_refine (name : String) (prog : EvmProg)
    (_hMem : (name, prog) ∈ dreggFiArtifacts) (code : ByteArray)
    (hComp : EvmProg.compile prog = .ok code)
    (f : Jaune.Frame) (hCode : f.message.context.code = code)
    (s : Jaune.Frame.State) (hEmpty : s.machine.stack = []) :
    (Jaune.Frame.run ⟨0, f.message.context, s⟩ >>= Jaune.settle f) =
      (prog.eval f.message.context s >>= Jaune.settle f) :=
  evmCompile_sound_jaune prog code hComp f hCode s hEmpty

/-- Full `Jaune.enter` + `Jaune.Frame.run` + `Jaune.settle` refinement with zero stack/PC
    side-conditions for every listed artifact. -/
theorem dreggFiArtifacts_refine_entered (name : String) (prog : EvmProg)
    (_hMem : (name, prog) ∈ dreggFiArtifacts) (code : ByteArray)
    (hComp : EvmProg.compile prog = .ok code)
    (f : Jaune.Frame) (r : Jaune.Frame.Running)
    (hEnter : Jaune.enter f = .run r) (hCode : f.message.context.code = code) :
    (Jaune.Frame.run r >>= Jaune.settle f) = (prog.eval r.context r.state >>= Jaune.settle f) :=
  evmCompile_sound_jaune_entered prog code hComp f r hEnter hCode

/-- The emitted `DreggFiVault.bin` refines `dreggFiVaultProg` directly under `Jaune`. -/
theorem dreggFiVault_refine (code : ByteArray)
    (hComp : EvmProg.compile dreggFiVaultProg = .ok code)
    (f : Jaune.Frame) (hCode : f.message.context.code = code)
    (s : Jaune.Frame.State) (hEmpty : s.machine.stack = []) :
    (Jaune.Frame.run ⟨0, f.message.context, s⟩ >>= Jaune.settle f) =
      (dreggFiVaultProg.eval f.message.context s >>= Jaune.settle f) :=
  evmCompile_sound_jaune dreggFiVaultProg code hComp f hCode s hEmpty

/-- The emitted `DreggFiVault.bin` refines `dreggFiVaultProg` from any `Jaune.enter` call frame. -/
theorem dreggFiVault_refine_entered (code : ByteArray)
    (hComp : EvmProg.compile dreggFiVaultProg = .ok code)
    (f : Jaune.Frame) (r : Jaune.Frame.Running)
    (hEnter : Jaune.enter f = .run r) (hCode : f.message.context.code = code) :
    (Jaune.Frame.run r >>= Jaune.settle f) =
      (dreggFiVaultProg.eval r.context r.state >>= Jaune.settle f) :=
  evmCompile_sound_jaune_entered dreggFiVaultProg code hComp f r hEnter hCode

/-- The emitted `DreggFiSpineBridge.bin` refines `dreggFiSpineBridgeProg` directly under `Jaune`. -/
theorem dreggFiSpineBridge_refine (code : ByteArray)
    (hComp : EvmProg.compile dreggFiSpineBridgeProg = .ok code)
    (f : Jaune.Frame) (hCode : f.message.context.code = code)
    (s : Jaune.Frame.State) (hEmpty : s.machine.stack = []) :
    (Jaune.Frame.run ⟨0, f.message.context, s⟩ >>= Jaune.settle f) =
      (dreggFiSpineBridgeProg.eval f.message.context s >>= Jaune.settle f) :=
  evmCompile_sound_jaune dreggFiSpineBridgeProg code hComp f hCode s hEmpty

/-- The emitted `KeccakReceiptVerifier.bin` refines `keccakReceiptVerifierProg` under `Jaune`. -/
theorem keccakReceiptVerifier_refine (code : ByteArray)
    (hComp : EvmProg.compile keccakReceiptVerifierProg = .ok code)
    (f : Jaune.Frame) (hCode : f.message.context.code = code)
    (s : Jaune.Frame.State) (hEmpty : s.machine.stack = []) :
    (Jaune.Frame.run ⟨0, f.message.context, s⟩ >>= Jaune.settle f) =
      (keccakReceiptVerifierProg.eval f.message.context s >>= Jaune.settle f) :=
  evmCompile_sound_jaune keccakReceiptVerifierProg code hComp f hCode s hEmpty

/-- The emitted `PikkuFoldVerifier.bin` refines `pikkuFoldVerifierProg` directly under `Jaune`. -/
theorem pikkuFoldVerifier_refine (code : ByteArray)
    (hComp : EvmProg.compile pikkuFoldVerifierProg = .ok code)
    (f : Jaune.Frame) (hCode : f.message.context.code = code)
    (s : Jaune.Frame.State) (hEmpty : s.machine.stack = []) :
    (Jaune.Frame.run ⟨0, f.message.context, s⟩ >>= Jaune.settle f) =
      (pikkuFoldVerifierProg.eval f.message.context s >>= Jaune.settle f) :=
  evmCompile_sound_jaune pikkuFoldVerifierProg code hComp f hCode s hEmpty

/-- The emitted `PikkuFoldVerifier.bin` refines `pikkuFoldVerifierProg` from any `Jaune.enter` call frame. -/
theorem pikkuFoldVerifier_refine_entered (code : ByteArray)
    (hComp : EvmProg.compile pikkuFoldVerifierProg = .ok code)
    (f : Jaune.Frame) (r : Jaune.Frame.Running)
    (hEnter : Jaune.enter f = .run r) (hCode : f.message.context.code = code) :
    (Jaune.Frame.run r >>= Jaune.settle f) =
      (pikkuFoldVerifierProg.eval r.context r.state >>= Jaune.settle f) :=
  evmCompile_sound_jaune_entered pikkuFoldVerifierProg code hComp f r hEnter hCode

/-- The emitted `DreggPortal.bin` (`IDreggPortal` Anchorcall + Powercall ABI) refines
    `dreggPortalProg` directly under `Jaune`. -/
theorem dreggPortal_refine (code : ByteArray)
    (hComp : EvmProg.compile dreggPortalProg = .ok code)
    (f : Jaune.Frame) (hCode : f.message.context.code = code)
    (s : Jaune.Frame.State) (hEmpty : s.machine.stack = []) :
    (Jaune.Frame.run ⟨0, f.message.context, s⟩ >>= Jaune.settle f) =
      (dreggPortalProg.eval f.message.context s >>= Jaune.settle f) :=
  evmCompile_sound_jaune dreggPortalProg code hComp f hCode s hEmpty

/-- The emitted `DreggPortal.bin` refines `dreggPortalProg` from any `Jaune.enter` call frame. -/
theorem dreggPortal_refine_entered (code : ByteArray)
    (hComp : EvmProg.compile dreggPortalProg = .ok code)
    (f : Jaune.Frame) (r : Jaune.Frame.Running)
    (hEnter : Jaune.enter f = .run r) (hCode : f.message.context.code = code) :
    (Jaune.Frame.run r >>= Jaune.settle f) =
      (dreggPortalProg.eval r.context r.state >>= Jaune.settle f) :=
  evmCompile_sound_jaune_entered dreggPortalProg code hComp f r hEnter hCode

/-! ## 2. `evm_frame` World, Persistent-Storage & Transient-Storage Frame-Purity Proofs -/

/-- `KeccakReceiptVerifier.verifyReceipt` is strictly world-pure (never modifies persistent
    storage or EIP-1153 transient storage on any calldata, depth, or gas budget). -/
theorem krvVerifyReceipt_worldPure (ctx : Jaune.CallContext) :
    EvmWorldPure #[] ctx 0 0 krvVerifyReceipt := by
  unfold krvVerifyReceipt krvReceiptLeafM krvReceiptNodeM
  evm_frame

/-- `eSpendStatementsRootAt4` is strictly world-pure (zero storage or transient writes). -/
theorem spendStatementsRoot_worldPure (fns : Array EvmFn) (ctx : Jaune.CallContext)
    (rank hidden : Nat) :
    EvmWorldPure fns ctx rank hidden eSpendStatementsRootAt4 := by
  unfold eSpendStatementsRootAt4 eSpendStatementsRoot
  evm_frame

/-- Nested disjoint-scratch `eFlashFillStatementsRootNestedM` is strictly world-pure. -/
theorem flashFillStatementsRootNested_worldPure (fns : Array EvmFn) (ctx : Jaune.CallContext)
    (rank hidden : Nat) :
    EvmWorldPure fns ctx rank hidden
      (evm_expr { eFlashFillStatementsRootNestedM (EvmDsl.pushNat 0) (EvmDsl.pushNat 0) }) := by
  unfold eFlashFillStatementsRootNestedM eLocalCoReceiptAppTagM
  evm_frame

/-- Acquiring the EIP-1153 `TSTORE` outer reentrancy mutex never mutates persistent `world.state`. -/
theorem vAcquireOuterMutex_storagePure (fns : Array EvmFn) (ctx : Jaune.CallContext)
    (rank hidden : Nat) :
    EvmStoragePure fns ctx rank hidden vAcquireOuterMutex := by
  unfold vAcquireOuterMutex
  evm_frame

/-- `KeccakReceiptVerifier.initialize` never touches EIP-1153 transient storage. -/
theorem krvInitialize_tstoragePure (ctx : Jaune.CallContext) :
    EvmTStoragePure #[] ctx 0 0 krvInitialize := by
  unfold krvInitialize
  evm_frame

/-- `KeccakReceiptVerifier.registerBatchRoot` never touches EIP-1153 transient storage. -/
theorem krvRegisterBatchRoot_tstoragePure (ctx : Jaune.CallContext) :
    EvmTStoragePure #[] ctx 0 0 krvRegisterBatchRoot := by
  unfold krvRegisterBatchRoot
  evm_frame

/-- `DreggFiSpineBridge.initialize` never touches EIP-1153 transient storage. -/
theorem bridgeInitialize_tstoragePure (fns : Array EvmFn) (ctx : Jaune.CallContext)
    (rank hidden : Nat) :
    EvmTStoragePure fns ctx rank hidden bridgeInitialize := by
  simp only [bridgeInitialize, bSl, tipF, eNz, eAny]
  evm_frame

/-! ## 3. `evm_vcgen` Non-Payable & EIP-1153 Reentrancy Guard Proofs -/

/-- `KeccakReceiptVerifier.initialize` unconditionally reverts/halts whenever `msg.value ≠ 0`. -/
theorem krvInitialize_reverts_on_value (ctx : Jaune.CallContext) (hVal : ctx.value ≠ 0) :
    EvmHaltsWhen #[] ctx 0 0 (fun _ => True) IsRevertOrHalt krvInitialize := by
  unfold krvInitialize
  evm_vcgen

/-- `KeccakReceiptVerifier.registerBatchRoot` unconditionally reverts/halts whenever `msg.value ≠ 0`. -/
theorem krvRegisterBatchRoot_reverts_on_value (ctx : Jaune.CallContext) (hVal : ctx.value ≠ 0) :
    EvmHaltsWhen #[] ctx 0 0 (fun _ => True) IsRevertOrHalt krvRegisterBatchRoot := by
  unfold krvRegisterBatchRoot
  evm_vcgen

/-- `KeccakReceiptVerifier.verifyReceipt` unconditionally reverts/halts whenever `msg.value ≠ 0`. -/
theorem krvVerifyReceipt_reverts_on_value (ctx : Jaune.CallContext) (hVal : ctx.value ≠ 0) :
    EvmHaltsWhen #[] ctx 0 0 (fun _ => True) IsRevertOrHalt krvVerifyReceipt := by
  unfold krvVerifyReceipt krvReceiptLeafM krvReceiptNodeM
  evm_vcgen

/-- `DreggFiVault.initialize` unconditionally reverts/halts whenever `msg.value ≠ 0`. -/
theorem vaultInitialize_reverts_on_value (fns : Array EvmFn) (ctx : Jaune.CallContext)
    (rank hidden : Nat) (hVal : ctx.value ≠ 0) :
    EvmHaltsWhen fns ctx rank hidden (fun _ => True) IsRevertOrHalt vaultInitialize := by
  unfold vaultInitialize
  evm_vcgen

/-- `DreggFiSpineBridge.initialize` unconditionally reverts/halts whenever `msg.value ≠ 0`. -/
theorem bridgeInitialize_reverts_on_value (fns : Array EvmFn) (ctx : Jaune.CallContext)
    (rank hidden : Nat) (hVal : ctx.value ≠ 0) :
    EvmHaltsWhen fns ctx rank hidden (fun _ => True) IsRevertOrHalt bridgeInitialize := by
  unfold bridgeInitialize
  evm_vcgen

/-- Re-entering `vAcquireOuterMutex` while transient slot `vTSlotOuterMutex` (`1`) is non-zero
    unconditionally reverts/halts directly under `Jaune` EIP-1153 `TLOAD` semantics. -/
theorem vAcquireOuterMutex_reverts_on_reentrancy (fns : Array EvmFn) (ctx : Jaune.CallContext)
    (rank hidden : Nat) :
    EvmHaltsWhen fns ctx rank hidden
      (fun s => (s.world.transientStorage.getD ctx.recipient .empty).get
        (Jaune.Nat.toU256 vTSlotOuterMutex) ≠ 0)
      IsRevertOrHalt vAcquireOuterMutex := by
  unfold vAcquireOuterMutex
  evm_vcgen

/-- Any entrypoint body guarded by `vWithOuterMutex` unconditionally reverts/halts on re-entry. -/
theorem vWithOuterMutex_reverts_on_reentrancy (fns : Array EvmFn) (ctx : Jaune.CallContext)
    (rank hidden : Nat) (body : EvmStmt) :
    EvmHaltsWhen fns ctx rank hidden
      (fun s => (s.world.transientStorage.getD ctx.recipient .empty).get
        (Jaune.Nat.toU256 vTSlotOuterMutex) ≠ 0)
      IsRevertOrHalt (vWithOuterMutex body) := by
  unfold vWithOuterMutex
  evm_vcgen

/-- Any entrypoint body guarded by `vWithSettleMutex` unconditionally reverts/halts on re-entry. -/
theorem vWithSettleMutex_reverts_on_reentrancy (fns : Array EvmFn) (ctx : Jaune.CallContext)
    (rank hidden : Nat) (body : EvmStmt) :
    EvmHaltsWhen fns ctx rank hidden
      (fun s => (s.world.transientStorage.getD ctx.recipient .empty).get
        (Jaune.Nat.toU256 vTSlotSettleMutex) ≠ 0)
      IsRevertOrHalt (vWithSettleMutex body) := by
  unfold vWithSettleMutex
  evm_vcgen

/-! ## 4. Chained spine rotation

`DreggPortal.rotateSpineTip` packs, under `DRG/SPINE/ROTATE/v1`, the portal's scope and
`vkKernel`, the era and roots it holds (read from storage, never from the caller), and the next
era and roots with `batchDaRoot`, `outboxRoot` and `reserveDelta`; it stores the next roots only
after `verifyReceipt(vkKernel, statement, proof)`. `RotateStmt` is that statement, field for field.
The model takes the statement digest `H` and the verifier `verify` as parameters, and states the
two cryptographic assumptions as hypotheses where they are used: `H` is collision resistant
(injective on statements), and a proof that verifies attests one digest (`attest`). Under them a
proof made from one set of roots moves only those roots (`rotate_chained`). The tooth is the
contract this replaces: a statement without the previous roots accepts a proof made from other
roots (`tooth_unchained_rotation_accepts_foreign_prev`). -/

/-- The era and roots a portal pins. -/
structure PortalRoots where
  era : Nat
  stateRoot : Nat
  gapRoot : Nat
  wheelRoot : Nat
  deriving DecidableEq

/-- What a rotation claims beyond where it starts. -/
structure RotateNext where
  next : PortalRoots
  batchDaRoot : Nat
  outboxRoot : Nat
  reserveDelta : Nat
  deriving DecidableEq

/-- The statement `rotateSpineTip` packs, in its order. -/
structure RotateStmt where
  scope : Nat
  vk : Nat
  prev : PortalRoots
  step : RotateNext
  deriving DecidableEq

/-- One rotation of the pinned roots `cur`: the era does not go back, the next state root is not
zero, and the proof verifies the statement built from `cur`. -/
def rotateStep {D P : Type} (H : RotateStmt → D) (verify : Nat → D → P → Bool) (scope vk : Nat)
    (cur : PortalRoots) (step : RotateNext) (proof : P) : Option PortalRoots :=
  if cur.era ≤ step.next.era ∧ step.next.stateRoot ≠ 0 ∧
      verify vk (H ⟨scope, vk, cur, step⟩) proof = true then
    some step.next
  else none

theorem rotateStep_some {D P : Type} {H : RotateStmt → D} {verify : Nat → D → P → Bool}
    {scope vk : Nat} {cur : PortalRoots} {step : RotateNext} {proof : P} {r : PortalRoots}
    (h : rotateStep H verify scope vk cur step proof = some r) :
    cur.era ≤ step.next.era ∧ step.next.stateRoot ≠ 0 ∧
      verify vk (H ⟨scope, vk, cur, step⟩) proof = true ∧ r = step.next := by
  unfold rotateStep at h
  split at h
  · rename_i hc
    exact ⟨hc.1, hc.2.1, hc.2.2, (Option.some.inj h).symm⟩
  · cases h

/-- **A rotation proof moves only the roots it was made from.** If `proof` attests the
statement of a rotation from `prev`, and it rotates the pinned roots `cur`, then `cur = prev`
(and the scope, key and step are the ones it was made for). -/
theorem rotate_chained {D P : Type} (H : RotateStmt → D) (verify : Nat → D → P → Bool)
    (attest : P → D) (hsound : ∀ vk d p, verify vk d p = true → d = attest p)
    (hcr : ∀ a b, H a = H b → a = b) (scope vk : Nat) (cur : PortalRoots) (step : RotateNext)
    (proof : P) (made : RotateStmt) (hmade : attest proof = H made) (r : PortalRoots)
    (h : rotateStep H verify scope vk cur step proof = some r) :
    made = ⟨scope, vk, cur, step⟩ ∧ made.prev = cur ∧ r = made.step.next := by
  obtain ⟨_, _, hv, hr⟩ := rotateStep_some h
  have e := hcr _ _ ((hsound _ _ _ hv).trans hmade)
  subst e
  exact ⟨rfl, rfl, hr⟩

/-- An accepted rotation never takes the era back and never pins a zero state root. -/
theorem rotate_monotone {D P : Type} (H : RotateStmt → D) (verify : Nat → D → P → Bool)
    (scope vk : Nat) (cur : PortalRoots) (step : RotateNext) (proof : P) (r : PortalRoots)
    (h : rotateStep H verify scope vk cur step proof = some r) :
    cur.era ≤ r.era ∧ r.stateRoot ≠ 0 := by
  obtain ⟨he, hz, _, rfl⟩ := rotateStep_some h
  exact ⟨he, hz⟩

/-- **A chain of accepted rotations is a chain.** Each proof was made from the roots the one
before it left pinned. -/
theorem rotate_two_steps_chain {D P : Type} (H : RotateStmt → D) (verify : Nat → D → P → Bool)
    (attest : P → D) (hsound : ∀ vk d p, verify vk d p = true → d = attest p)
    (hcr : ∀ a b, H a = H b → a = b) (scope vk : Nat) (r0 r1 r2 : PortalRoots)
    (s1 s2 : RotateNext) (p1 p2 : P) (m1 m2 : RotateStmt)
    (hm1 : attest p1 = H m1) (hm2 : attest p2 = H m2)
    (h1 : rotateStep H verify scope vk r0 s1 p1 = some r1)
    (h2 : rotateStep H verify scope vk r1 s2 p2 = some r2) :
    m1.prev = r0 ∧ m2.prev = m1.step.next ∧ r2 = m2.step.next := by
  obtain ⟨_, e1, n1⟩ := rotate_chained H verify attest hsound hcr scope vk r0 s1 p1 m1 hm1 r1 h1
  obtain ⟨_, e2, n2⟩ := rotate_chained H verify attest hsound hcr scope vk r1 s2 p2 m2 hm2 r2 h2
  exact ⟨e1, e2.trans n1, n2⟩

/-- An anchorcall reads the pinned roots: it is admitted only when its frame names them, and it
leaves them pinned. -/
def anchorcallAdmits (cur frame : PortalRoots) : Bool := decide (frame = cur)

/-- **The unchained rotation.** The statement the portal used to sign over: the next roots and
the rest, with no previous roots in it. -/
def unchainedRotateStep {D P : Type} (H : Nat × Nat × RotateNext → D)
    (verify : Nat → D → P → Bool) (scope vk : Nat) (_cur : PortalRoots) (step : RotateNext)
    (proof : P) : Option PortalRoots :=
  if step.next.stateRoot ≠ 0 ∧ verify vk (H (scope, vk, step)) proof = true then some step.next
  else none

/-- **A statement without the previous roots accepts a proof made from other roots; the chained
statement refuses it.** Digests are the statements themselves (so `H` is injective) and a proof
is the statement it attests. A proof made for the rotation from `prev` is accepted by the
unchained rotation at pinned roots `cur ≠ prev`, overwriting them, and refused by
`rotateStep`. -/
#tooth tooth_unchained_rotation_accepts_foreign_prev :
    let prev : PortalRoots := ⟨5, 11, 12, 13⟩
    let cur : PortalRoots := ⟨5, 21, 22, 23⟩
    let step : RotateNext := ⟨⟨6, 31, 32, 33⟩, 1, 2, 3⟩
    let verifyU : Nat → (Nat × Nat × RotateNext) → (Nat × Nat × RotateNext) → Bool :=
      fun _ d p => decide (d = p)
    let verifyC : Nat → RotateStmt → RotateStmt → Bool := fun _ d p => decide (d = p)
    unchainedRotateStep id verifyU 7 9 cur step (7, 9, step) = some step.next ∧
      prev ≠ cur ∧
      rotateStep id verifyC 7 9 prev step ⟨7, 9, prev, step⟩ = some step.next ∧
      rotateStep id verifyC 7 9 cur step ⟨7, 9, prev, step⟩ = none := by
  decide

end Dreggference.Evm

#assert_std_axioms
  Dreggference.Evm.dreggFiJoinSplitVault_refine
  Dreggference.Evm.dreggFiJoinSplitVault_refine_entered
  Dreggference.Evm.jsInitialize_reverts_on_value
  Dreggference.Evm.jsSpendJoinSplit_reverts_on_reentrancy
  Dreggference.Evm.jsDepositEth_reverts_on_reentrancy
  Dreggference.Evm.jsDepositErc20_reverts_on_reentrancy
  Dreggference.Evm.dreggFiArtifacts_refine_exit
  Dreggference.Evm.dreggFiArtifacts_refine
  Dreggference.Evm.dreggFiArtifacts_refine_entered
  Dreggference.Evm.dreggFiVault_refine
  Dreggference.Evm.dreggFiVault_refine_entered
  Dreggference.Evm.dreggFiSpineBridge_refine
  Dreggference.Evm.keccakReceiptVerifier_refine
  Dreggference.Evm.pikkuFoldVerifier_refine
  Dreggference.Evm.pikkuFoldVerifier_refine_entered
  Dreggference.Evm.dreggPortal_refine
  Dreggference.Evm.dreggPortal_refine_entered
  Dreggference.Evm.EvmDsl.dsl_ascii_chunks_and_max_stack_depth_teeth
  Dreggference.Evm.Elab.runEntrypointChecked_bounds
  Dreggference.Evm.Elab.elab_allocator_hard_limit_teeth
  Dreggference.Evm.evmCompile_sound_jaune_exit
  Dreggference.Evm.evmCompile_sound_jaune
  Dreggference.Evm.evmCompile_sound_jaune_entered
  Dreggference.Evm.jaune_compiled_tstore_loop_tooth
  Dreggference.Evm.jaune_primOp_runNextOp_suffix
  Dreggference.Evm.jaune_haltOp_suffix
  Dreggference.Evm.jaune_run_at_nextOp
  Dreggference.Evm.jaune_run_at_haltOp
  Dreggference.Evm.jaune_run_at_iszero
  Dreggference.Evm.jaune_run_at_push2
  Dreggference.Evm.jaune_run_at_jumpdest
  Dreggference.Evm.jaune_run_at_jump
  Dreggference.Evm.jaune_run_at_jumpi
  Dreggference.Evm.FnsAt.mono
  Dreggference.Evm.fnsAt_of_compile
  Dreggference.Evm.Elab.keccakPackM_nested_disjoint
  Dreggference.Evm.Elab.nestedKeccakDemo_disjoint
  Dreggference.Evm.Elab.allocVarM_distinct
  Dreggference.Evm.Elab.entrypoint_subroutine_var_disjoint
  Dreggference.Evm.flashFillStatementsRoot_nested_disjoint
  Dreggference.Evm.Tactics.stmtWorldPure_sound
  Dreggference.Evm.Tactics.stmtStoragePure_sound
  Dreggference.Evm.Tactics.stmtTStoragePure_sound
  Dreggference.Evm.Tactics.jaune_run_worldPure
  Dreggference.Evm.Tactics.revertErr_halts
  Dreggference.Evm.Tactics.requireNonPayable_halts_on_value
  Dreggference.Evm.Tactics.requireTMutexZero_halts_when_locked
  Dreggference.Evm.krvVerifyReceipt_worldPure
  Dreggference.Evm.spendStatementsRoot_worldPure
  Dreggference.Evm.flashFillStatementsRootNested_worldPure
  Dreggference.Evm.vAcquireOuterMutex_storagePure
  Dreggference.Evm.krvInitialize_tstoragePure
  Dreggference.Evm.krvRegisterBatchRoot_tstoragePure
  Dreggference.Evm.bridgeInitialize_tstoragePure
  Dreggference.Evm.krvInitialize_reverts_on_value
  Dreggference.Evm.krvRegisterBatchRoot_reverts_on_value
  Dreggference.Evm.krvVerifyReceipt_reverts_on_value
  Dreggference.Evm.vaultInitialize_reverts_on_value
  Dreggference.Evm.bridgeInitialize_reverts_on_value
  Dreggference.Evm.vAcquireOuterMutex_reverts_on_reentrancy
  Dreggference.Evm.vWithOuterMutex_reverts_on_reentrancy
  Dreggference.Evm.vWithSettleMutex_reverts_on_reentrancy
  Dreggference.Evm.rotateStep_some
  Dreggference.Evm.rotate_chained
  Dreggference.Evm.rotate_monotone
  Dreggference.Evm.rotate_two_steps_chain
  Dreggference.Evm.tooth_unchained_rotation_accepts_foreign_prev
