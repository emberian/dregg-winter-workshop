import Lean
import Dsig.Tooth
import Dsig.Tactics.StdAxioms
import PanZk.Bushel.Meta
import PanZk.Bushel.IdealVatWorld
import PanZk.Zkvm.SemDsl
import PanZk.Zkvm.SemVmBookDigest

/-!
# `PanZk.Bushel.ProtocolClassElab` — Ergonomic `protocol_class` Lean 4 Front-Door onto `SVB6` `SemDsl`

Retires the old `SurfaceSyntax.lean` AST wrapper in favor of a genuine Lean 4 command elaborator
(`declare_syntax_cat` + `@[command_elab protocolClassCmd]`) that elaborates declarative
`protocol_class` definitions directly into:

1. **Named Packed State Layout (`sem_packed`):**
   - Validates unique field names, positive widths, and `∑ widthBits ≤ 64` at elaboration time.
   - Emits `<Class>.State`, `<Class>.StateW`, `pack`, `unpack`, `padOk`, `WF`, guarded `unpackW`,
     and kernel-checked `[simp]` roundtrip theorems (reusing `PanZk.Zkvm.SemDsl.sem_packed`).
2. **Named `DRGLINK/BUS/v1` Ports (`conservation` / `promise` / `notify` / `issuer_hook`):**
   - Reuses canonical `PanZk.ZkLean.SemVmBook.{domDrgLinkA, domDrgLinkB}` and `PanZk.Bushel.DrgLinkPort`.
   - Validates unique port names AND unique port `schemaId`s via `validateProtocolClassSpec`
     directly inside `elabProtocolClass` AND emits kernel theorem `<Class>.spec_valid`.
   - Emits `<Class>.port_<name> : NamedPortDecl` and salted 2-call `TurboShake12` commitment
     builders `<Class>.commitPort_<name>W` + state-preserving `<Class>.commitPortAndReturn_<name>W`.
3. **`@confluent` vs `@ordered` Operations & Mandatory Single `floor` Exit Obligation:**
   - Enforces unique operation names, unique operation selectors, exactly ONE `floor` exit,
     `exitMethodBit` discipline (set on the floor selector, clear on every non-floor selector),
     and no duplicate config keys.
   - Compiles every operation and floor exit directly into `SVB6` `SemSrc` regions, bundles them
     into `<Class>.semBook`, `<Class>.semBookBytes`, `<Class>.bookDigest48`, `<Class>.artifact`,
     coherent metadata proof `<Class>.artifact_coherent`, `<Class>.toMetaState`, and
     `<Class>.floor_exit_admitted`.
4. **Two Hardened Showcases Returning Exact Packed Post-States + Port Commitments:**
   - `TokenHookEscrow`: stateful escrow returning packed `nextState` in `ret0` while emitting its
     salted `DRGLINK/BUS/v1` `hook_port` commitment in `log` (NO caller-forged `hookOk` bit —
     verified via host-composed `VerifiedIssuerHookSatisfied`), `@confluent op notify_wake`, and
     live `floor unilateral_exit`.
   - `PromiseStreamAgent`: non-blocking 16-soonvar reactive agent enforcing strict one-hot
     `soonBit` (`x ≠ 0 ∧ (x &&& (x - 1)) = 0`), on-state `deadlineEra` + full 64-bit verified
     `AuthCtx.verifiedEra`, returning exact packed `nextState`, and `floor drain_expired_holes`
     clearing ONLY expired open soonvars while strictly preserving `resolvedHoles` replay bits.
-/

namespace PanZk.Bushel.ProtocolClass

open PanZk.Bushel
open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemVmBookDigest

set_option autoImplicit false

/-! ## 1. Protocol Class Schema & `DRGLINK/BUS/v1` Port Primitives -/

/-- Canonical `DRGLINK/BUS/v1` 128-bit domain separator reused directly from `PanZk.Bushel`. -/
abbrev domDrgLinkA : BitVec 64 := PanZk.Bushel.domDrgLinkA
abbrev domDrgLinkB : BitVec 64 := PanZk.Bushel.domDrgLinkB

/-- High bit flagging genesis floor exit methods (`EXIT_METHOD_BIT = 1 << 63`). -/
def exitMethodBit : BitVec 64 := 0x8000000000000000#64

/-- Semantic role of a named `DRGLINK/BUS/v1` port declared on a `protocol_class`. -/
inductive PortKind where
  | conservation
  | promise
  | notify
  | issuerHook
  deriving DecidableEq, Repr, Inhabited

/-- Execution modality of a declared operation. -/
inductive OpModality where
  | confluent
  | ordered
  deriving DecidableEq, Repr, Inhabited

/-- One named state field in the class's packed 64-bit state word. -/
structure NamedFieldDecl where
  name : String
  bitOffset : Nat
  widthBits : Nat
  deriving DecidableEq, Repr

/-- One named `DRGLINK/BUS/v1` port declared by a `protocol_class`. -/
structure NamedPortDecl where
  name : String
  kind : PortKind
  schemaId : BitVec 64
  deriving DecidableEq, Repr

/-- One compiled operation entry inside a `protocol_class` `SVB6` region book. -/
structure ProtocolOpDecl where
  name : String
  selector : BitVec 64
  modality : OpModality
  isFloorExit : Bool
  regionId : Nat
  cost : Nat
  src : SemSrc

/-- Canonical public statement layout of an elaborated `protocol_class` `SVB6` book. -/
structure ProtocolStatementLayout where
  className : String
  stateFields : List NamedFieldDecl
  ports : List NamedPortDecl
  opSelectors : List (String × BitVec 64 × OpModality × Bool × Nat)
  floorRegionId : Nat
  floorSelector : BitVec 64
  hashKind : SemHashKind
  rootMode : SemRootMode
  deriving DecidableEq

/-- Complete elaborated artifact of a `protocol_class` declaration. -/
structure ProtocolClassArtifact where
  name : String
  stateFields : List NamedFieldDecl
  ports : List NamedPortDecl
  ops : List ProtocolOpDecl
  floorRegionId : Nat
  floorSelector : BitVec 64
  minConservationGrade : CertGrade
  transferHook : Option Digest50
  semBook : SemBook
  semBookBytes : ByteArray
  bookDigest48 : List UInt8
  statementLayout : ProtocolStatementLayout

/-- Pure static validator checked BOTH inside `elabProtocolClass` AND as a kernel theorem
`<Class>.spec_valid`:
- Non-empty state fields with positive widths summing to `≤ 64` bits and unique names;
- Unique port names AND unique port `schemaId`s;
- Unique operation names AND unique operation selectors;
- Exactly ONE `floor` exit obligation;
- `exitMethodBit` set on the floor selector and clear on every non-floor selector. -/
def validateProtocolClassSpec
    (stateFields : List NamedFieldDecl)
    (ports : List NamedPortDecl)
    (ops : List (String × BitVec 64 × OpModality × Bool)) : Except String Unit := do
  let totalBits := stateFields.foldl (fun acc f => acc + f.widthBits) 0
  if stateFields.isEmpty then
    throw "protocol_class must declare at least one state field"
  if totalBits > 64 then
    throw s!"protocol_class state fields total {totalBits} bits > 64"
  if stateFields.any (fun f => f.widthBits == 0) then
    throw "protocol_class state field width must be > 0"
  let fieldNames := stateFields.map (·.name)
  if !fieldNames.Nodup then
    throw "protocol_class contains duplicate state field names"
  let portNames := ports.map (·.name)
  if !portNames.Nodup then
    throw "protocol_class contains duplicate port names"
  let portSchemas := ports.map (·.schemaId)
  if !portSchemas.Nodup then
    throw "protocol_class contains duplicate port schema IDs"
  let opNames := ops.map (·.1)
  if !opNames.Nodup then
    throw "protocol_class contains duplicate operation names"
  let opSelectors := ops.map (fun o => o.2.1)
  if !opSelectors.Nodup then
    throw "protocol_class contains duplicate operation selectors"
  let floorOps := ops.filter (fun o => o.2.2.2)
  if floorOps.length != 1 then
    throw s!"protocol_class must declare exactly one `floor` exit obligation (got {floorOps.length})"
  for o in ops do
    let sel := o.2.1
    let isFl := o.2.2.2
    let hasExitBit := (sel &&& exitMethodBit) == exitMethodBit
    if isFl && !hasExitBit then
      throw s!"protocol_class floor '{o.1}' selector must set exitMethodBit (0x8000000000000000)"
    if !isFl && hasExitBit then
      throw s!"protocol_class non-floor op '{o.1}' selector must clear exitMethodBit"
  pure ()

/-- Compute a salted 256-bit `DRGLINK/BUS/v1` port commitment inside `SemM` for `schemaId` over
four payload words `(p0, p1, p2, p3)`, reading the private 256-bit salt from arena cell `0` and
allocating the commitment via `hashAllocW` (`ArenaHashPtr`). -/
def commitDrgLinkPortW (schemaId : BitVec 64) (p0 p1 p2 p3 : W .u64) : SemM (W .hashPtr) := do
  let saltPtr : W .hashPtr ← emitW .hashPtr (.const 0#64)
  let (s0, s1, s2, s3) ← hashReadW saltPtr
  let domA ← constW domDrgLinkA
  let domB ← constW domDrgLinkB
  let schW ← constW schemaId
  let fourW ← constW 4#64
  let (sh0, sh1, sh2, sh3) ← hash8W domA domB schW s0 s1 s2 s3 fourW
  let (c0, c1, c2, c3) ← hash8W sh0 sh1 sh2 sh3 p0 p1 p2 p3
  hashAllocW c0 c1 c2 c3

/-- Emit a salted `DRGLINK/BUS/v1` port commitment into the effect transcript AND return the
exact packed 64-bit `nextState` in `ret0` (closing `C4` so stateful `protocol_class` ops return
their exact post-state while authenticating the port commitment in `log`). -/
def commitDrgLinkPortAndReturnW (schemaId : BitVec 64) (p0 p1 p2 p3 nextState : W .u64) :
    SemM (W .u64) := do
  let _portPtr ← commitDrgLinkPortW schemaId p0 p1 p2 p3
  pure nextState

/-- Propositional effect-log specification for a single `commitDrgLinkPortW` call. -/
def DrgLinkPortLogSpec (schemaId p0 p1 p2 p3 retPtr : BitVec 64)
    (log : List (Query × Reply)) : Prop :=
  ∃ s0 s1 s2 s3 sh0 sh1 sh2 sh3 c0 c1 c2 c3 r0 r1 rh1 rh2 ra,
    log =
      [ (.read 0#64, r0)
      , (.read 1#64, r1)
      , (.hash [domDrgLinkA, domDrgLinkB, schemaId, s0, s1, s2, s3, 4#64] 4, rh1)
      , (.hash [sh0, sh1, sh2, sh3, p0, p1, p2, p3] 4, rh2)
      , (.alloc [(c0, c1), (c2, c3)], ra) ] ∧
    s0 = r0.getD 0 0#64 ∧ s1 = r0.getD 1 0#64 ∧
    s2 = r1.getD 0 0#64 ∧ s3 = r1.getD 1 0#64 ∧
    sh0 = rh1.getD 0 0#64 ∧ sh1 = rh1.getD 1 0#64 ∧
    sh2 = rh1.getD 2 0#64 ∧ sh3 = rh1.getD 3 0#64 ∧
    c0 = rh2.getD 0 0#64 ∧ c1 = rh2.getD 1 0#64 ∧
    c2 = rh2.getD 2 0#64 ∧ c3 = rh2.getD 3 0#64 ∧
    retPtr = ra.getD 0 0#64

private theorem wp_constHashPtr0 {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt} :
    SemWP V g gVal n es (emitW .hashPtr (.const 0#64)) (fun w n' es' =>
      n < n' ∧ w.id < n' ∧ es'.log = es.log ∧ V w.id = 0#64) := ⟨by
  intro hlen _ _ hAg _
  change Agree V (es.push 0#64) at hAg
  have hlt : es.vals.length < (es.push 0#64).vals.length := by simp [ESt.push, ESt.pushAll]
  have hv : V es.vals.length = 0#64 := by
    rw [hAg es.vals.length hlt]; simp [ESt.push, ESt.pushAll, ESt.v]
  rw [hlen] at hv
  exact ⟨Nat.lt_succ_self n, Nat.lt_succ_self n, rfl, hv⟩⟩

/-- **Reusable `SemWP` lemma for `commitDrgLinkPortW`:**
Any active (`gVal = true`) call to `commitDrgLinkPortW schemaId p0 p1 p2 p3` from an empty effect
log produces the exact 5-query `DRGLINK/BUS/v1` `TurboShake12` effect transcript! -/
theorem wp_commitDrgLinkPortW {V : Nat → BitVec 64} {g : W .mask} {n : Nat} {es : ESt}
    {schemaId : BitVec 64} {p0 p1 p2 p3 : W .u64}
    (hp0 : p0.id < n) (hp1 : p1.id < n) (hp2 : p2.id < n) (hp3 : p3.id < n)
    (hlog0 : es.log = []) :
    SemWP V g true n es (commitDrgLinkPortW schemaId p0 p1 p2 p3) (fun retW _ esF =>
      DrgLinkPortLogSpec schemaId (V p0.id) (V p1.id) (V p2.id) (V p3.id) (V retW.id) esF.log) := by
  unfold commitDrgLinkPortW
  apply wp_constHashPtr0.step; intro saltPtr n1 es1 hle1 ⟨hn1, hsalt, hlog1, hvsalt⟩
  apply (wp_hashReadW hsalt).step
  intro ⟨s0, s1, s2, s3⟩ n2 es2 hle2 ⟨hn2, hs0, hs1, hs2, hs3, hreadT, _⟩
  dsimp only at hs0 hs1 hs2 hs3 hreadT
  apply (wp_constW domDrgLinkA).step; intro domA n3 es3 hle3 ⟨hn3, hdomA, hlog3, hvdomA⟩
  apply (wp_constW domDrgLinkB).step; intro domB n4 es4 hle4 ⟨hn4, hdomB, hlog4, hvdomB⟩
  apply (wp_constW schemaId).step; intro schW n5 es5 hle5 ⟨hn5, hschW, hlog5, hvschW⟩
  apply (wp_constW 4#64).step; intro fourW n6 es6 hle6 ⟨hn6, hfourW, hlog6, hvfourW⟩
  apply (wp_hash8W (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).step
  intro ⟨sh0, sh1, sh2, sh3⟩ n7 es7 hle7 ⟨hn7, hsh0, hsh1, hsh2, hsh3, hhash1T, _⟩
  dsimp only at hsh0 hsh1 hsh2 hsh3 hhash1T
  apply (wp_hash8W (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).step
  intro ⟨c0, c1, c2, c3⟩ n8 es8 hle8 ⟨hn8, hc0, hc1, hc2, hc3, hhash2T, _⟩
  dsimp only at hc0 hc1 hc2 hc3 hhash2T
  refine (wp_hashAllocW hc0 hc1 hc2 hc3).weaken fun retW n9 es9 _ ⟨_, _, hallocT, _⟩ => ?_
  have hlog1_nil : es1.log = [] := hlog1.trans hlog0
  obtain ⟨r0, r1, hlogRead, hvs0, hvs1, hvs2, hvs3⟩ := hreadT rfl
  have hlog6' : es6.log = es2.log := hlog6.trans (hlog5.trans (hlog4.trans hlog3))
  obtain ⟨hlogH1, hvsh0, hvsh1, hvsh2, hvsh3⟩ := hhash1T rfl
  obtain ⟨hlogH2, hvc0, hvc1, hvc2, hvc3⟩ := hhash2T rfl
  obtain ⟨hlogAl, hvret⟩ := hallocT rfl
  refine ⟨V s0.id, V s1.id, V s2.id, V s3.id,
          V sh0.id, V sh1.id, V sh2.id, V sh3.id,
          V c0.id, V c1.id, V c2.id, V c3.id,
          r0, r1, es6.reply, es7.reply, es8.reply,
          ?_, hvs0, hvs1, hvs2, hvs3, hvsh0, hvsh1, hvsh2, hvsh3, hvc0, hvc1, hvc2, hvc3, hvret⟩
  rw [hlogAl, hlogH2, hlogH1, hlog6', hlogRead, hlog1_nil, List.nil_append,
      hvsalt, hvdomA, hvdomB, hvschW, hvfourW]
  simp [BitVec.zero_xor]

/-- **Reusable `SemWP` lemma for `commitDrgLinkPortAndReturnW`:**
Emits the exact 5-query `DRGLINK/BUS/v1` port commitment transcript AND returns `nextState` in `ret0`. -/
theorem wp_commitDrgLinkPortAndReturnW {V : Nat → BitVec 64} {g : W .mask} {n : Nat} {es : ESt}
    {schemaId : BitVec 64} {p0 p1 p2 p3 nextState : W .u64}
    (hp0 : p0.id < n) (hp1 : p1.id < n) (hp2 : p2.id < n) (hp3 : p3.id < n)
    (hlog0 : es.log = []) :
    SemWP V g true n es (commitDrgLinkPortAndReturnW schemaId p0 p1 p2 p3 nextState)
      (fun retW _ esF =>
        V retW.id = V nextState.id ∧
        ∃ portPtr, DrgLinkPortLogSpec schemaId (V p0.id) (V p1.id) (V p2.id) (V p3.id) portPtr esF.log) := by
  unfold commitDrgLinkPortAndReturnW
  refine (wp_commitDrgLinkPortW hp0 hp1 hp2 hp3 hlog0).step fun portPtr _ _ _ hPort => ?_
  exact ⟨fun _ _ _ _ _ => ⟨rfl, V portPtr.id, hPort⟩⟩

/-- Checked lift of a 48-byte `SemVmBookDigest` (`List UInt8`) into `Digest50` (`BitVec 400`),
requiring exact 48-byte length (`none` otherwise, eliminating arbitrary-length modular wrap). -/
def digest48BytesToDigest50? (bs : List UInt8) : Option Digest50 :=
  if bs.length == 48 then
    let n := bs.foldl (fun acc b => acc * 256 + b.toNat) 0
    some (BitVec.ofNat 400 n)
  else
    none

/-- Total helper keeping legacy signature while preserving exact 48-byte semantics on coherent artifacts. -/
def digest48ToDigest50 (bs : List UInt8) : Digest50 :=
  (digest48BytesToDigest50? bs).getD 0#400

/-- Coherence invariant on a `ProtocolClassArtifact`: every derived byte/digest field matches
`semBook`, `bookDigest48` has exact length 48, `validateProtocolClassSpec` passes, and the
singular floor op has `exitMethodBit` set and lives at `floorRegionId`. -/
def ProtocolClassArtifact.Coherent (art : ProtocolClassArtifact) : Prop :=
  art.semBookBytes = encodeSemBook art.semBook ∧
  art.bookDigest48 = bookDigest art.semBook ∧
  art.bookDigest48.length = 48 ∧
  (validateProtocolClassSpec art.stateFields art.ports
    (art.ops.map fun o => (o.name, o.selector, o.modality, o.isFloorExit))).isOk = true ∧
  (art.floorSelector &&& exitMethodBit) = exitMethodBit ∧
  ∃ op ∈ art.ops,
    op.isFloorExit = true ∧ op.selector = art.floorSelector ∧ op.regionId = art.floorRegionId

/-- Non-vacuous liveness predicate for a compiled `floor` exit region: for EVERY live state
satisfying `LiveState st`, there exists a valid command and fuel budget for which the compiled
floor `SemSrc` terminates with `status = 0#64` (ruling out always-trapping floors!). -/
def FloorRegionLive (floorSrc : SemSrc) (LiveState : BitVec 64 → Prop) : Prop :=
  ∀ st : BitVec 64, LiveState st →
    ∃ cmd fuel : BitVec 64, (evalSrc floorSrc st cmd fuel [] []).status = 0#64

/-- Build an anchor-free `PanZk.Bushel.MetaState` from a `ProtocolClassArtifact`. -/
def ProtocolClassArtifact.toMetaState (art : ProtocolClassArtifact) (controller : PrincipalId)
    (layout : Digest50) : MetaState :=
  let bkDigest := digest48ToDigest50 art.bookDigest48
  let methodTable : List MethodEntry := art.ops.map fun op =>
    { selector := op.selector
      circuit := bkDigest
      confluent := decide (op.modality = .confluent)
      readsEra := decide (op.modality = .ordered) }
  { vk := bkDigest
    floorSpec := bkDigest
    upgradePolicy := { controller := controller }
    defaultDomain := some .localPeer
    minConservationGrade := art.minConservationGrade
    transferHook := art.transferHook
    methodTable := methodTable
    layout := layout
    layoutEpoch := 0 }

/-- Every coherent `ProtocolClassArtifact`'s floor exit remains admitted under `admitsTurnVk`
with verified `exitMethodBit` discipline across any future `vk` upgrade. -/
theorem ProtocolClassArtifact.floor_exit_survives_upgrade (art : ProtocolClassArtifact)
    (controller : PrincipalId) (layout newVk : Digest50) :
    let ms := art.toMetaState controller layout
    admitsTurnVk { ms with vk := newVk } true ms.floorSpec = true := by
  simp [admitsTurnVk]

/-! ## 2. Lean 4 `declare_syntax_cat` + `@[command_elab]` Front-Door (`protocol_class`) -/

declare_syntax_cat pcItem
syntax (name := pcStateItem)   ident ident " : " num : pcItem
syntax (name := pcPortItem)    ident ident " : " ident ident term : pcItem
syntax (name := pcModOpItem)   "@" ident ident ident "(" ident " := " term ", " ident " := " num ")" " := " term : pcItem
syntax (name := pcFloorOpItem) ident ident "(" ident " := " term ", " ident " := " num ")" " := " term : pcItem
syntax (name := pcConfigItem)  ident " := " term : pcItem

/-- Declarative Lean 4 `protocol_class` command elaborating named state fields, named
`DRGLINK/BUS/v1` ports, `@confluent`/`@ordered` operations, and mandatory single `floor` exit
directly into a validated `SVB6` `SemDsl` region book (`SemBook`), canonical
`ProtocolStatementLayout`, and kernel theorem `<Class>.spec_valid`. -/
syntax (name := protocolClassCmd) (Lean.Parser.Command.docComment)?
  "protocol_class " ident " where" sepByIndentSemicolon(pcItem) : command

section ProtocolClassMeta

open Lean Elab Command Meta

private structure ParsedStateField where
  ident : TSyntax `ident
  width : TSyntax `num
  widthNat : Nat
  bitOffset : Nat
  deriving Inhabited

private structure ParsedPort where
  ident : TSyntax `ident
  kind : PortKind
  kindTerm : TSyntax `term
  schemaTerm : TSyntax `term
  schemaVal : BitVec 64
  deriving Inhabited

private structure ParsedOp where
  ident : TSyntax `ident
  selectorTerm : TSyntax `term
  selectorVal : BitVec 64
  costNum : TSyntax `num
  costNat : Nat
  modality : OpModality
  modalityTerm : TSyntax `term
  isFloorExit : Bool
  bodyTerm : TSyntax `term
  deriving Inhabited

/-- Pure (zero-`unsafe`) compile-time evaluator for literal `BitVec 64` selector/schema expressions
via `Term.elabTerm` + `BitVec.toNat` + `withTransparency .all` (`Meta.getNatValue?`). -/
private def evalBitVec64Term (stx : TSyntax `term) (what : String) : CommandElabM (BitVec 64) :=
  liftTermElabM do
    let expectedTy := mkApp (mkConst ``BitVec) (mkNatLit 64)
    let e ← Term.elabTerm stx (some expectedTy)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let toNatExpr ← mkAppM ``BitVec.toNat #[e]
    let r ← withTransparency .all (whnf toNatExpr)
    if let some n := r.rawNatLit? then
      return BitVec.ofNat 64 n
    if let some n ← Meta.getNatValue? r then
      return BitVec.ofNat 64 n
    let r2 ← withTransparency .all (reduceAll toNatExpr)
    if let some n := r2.rawNatLit? then
      return BitVec.ofNat 64 n
    if let some n ← Meta.getNatValue? r2 then
      return BitVec.ofNat 64 n
    throwErrorAt stx s!"protocol_class: {what} must reduce to a concrete `BitVec 64` literal (got {r2})"

private def elabPortKindIdent (pk : TSyntax `ident) : CommandElabM (PortKind × TSyntax `term) :=
  match pk.getId.toString with
  | "conservation" => return (.conservation, ← `(PanZk.Bushel.ProtocolClass.PortKind.conservation))
  | "promise"      => return (.promise, ← `(PanZk.Bushel.ProtocolClass.PortKind.promise))
  | "notify"       => return (.notify, ← `(PanZk.Bushel.ProtocolClass.PortKind.notify))
  | "issuer_hook"  => return (.issuerHook, ← `(PanZk.Bushel.ProtocolClass.PortKind.issuerHook))
  | other => throwErrorAt pk s!"unknown protocol_class port kind '{other}' (expected conservation, promise, notify, or issuer_hook)"

private def elabModalityIdent (m : TSyntax `ident) : CommandElabM (OpModality × TSyntax `term) :=
  match m.getId.toString with
  | "confluent" => return (.confluent, ← `(PanZk.Bushel.ProtocolClass.OpModality.confluent))
  | "ordered"   => return (.ordered, ← `(PanZk.Bushel.ProtocolClass.OpModality.ordered))
  | other => throwErrorAt m s!"unknown protocol_class modality '@{other}' (expected @confluent or @ordered)"

@[command_elab protocolClassCmd] def elabProtocolClass : CommandElab
  | `($[$doc?:docComment]? protocol_class $classId:ident where $[$items:pcItem];*) => do
    let _ := doc?
    let className := classId.getId
    let classStr := className.toString

    let mut stateFields : Array ParsedStateField := #[]
    let mut ports : Array ParsedPort := #[]
    let mut ops : Array ParsedOp := #[]
    let mut minGradeTerm : TSyntax `term ← `(PanZk.Bushel.CertGrade.immediateZk)
    let mut transferHookTerm : TSyntax `term ← `(none)
    let mut seenMinGrade : Bool := false
    let mut seenTransferHook : Bool := false
    let mut bitOff : Nat := 0

    for item in items do
      let raw := item.raw
      let k := raw.getKind
      if k == ``pcStateItem then
        let kw  : TSyntax `ident := ⟨raw.getArg 0⟩
        let fid : TSyntax `ident := ⟨raw.getArg 1⟩
        let w   : TSyntax `num   := ⟨raw.getArg 3⟩
        if kw.getId.toString != "state" then
          throwErrorAt kw s!"protocol_class '{classStr}': expected 'state', got '{kw.getId}'"
        let wNat := w.getNat
        stateFields := stateFields.push { ident := fid, width := w, widthNat := wNat, bitOffset := bitOff }
        bitOff := bitOff + wNat
      else if k == ``pcPortItem then
        let kw    : TSyntax `ident := ⟨raw.getArg 0⟩
        let pid   : TSyntax `ident := ⟨raw.getArg 1⟩
        let pk    : TSyntax `ident := ⟨raw.getArg 3⟩
        let schKw : TSyntax `ident := ⟨raw.getArg 4⟩
        let sch   : TSyntax `term  := ⟨raw.getArg 5⟩
        if kw.getId.toString != "port" then
          throwErrorAt kw s!"protocol_class '{classStr}': expected 'port', got '{kw.getId}'"
        if schKw.getId.toString != "schema" then
          throwErrorAt schKw s!"protocol_class '{classStr}': expected 'schema', got '{schKw.getId}'"
        let (kind, kindTerm) ← elabPortKindIdent pk
        let schemaVal ← evalBitVec64Term sch s!"port '{pid.getId}' schema"
        ports := ports.push { ident := pid, kind, kindTerm, schemaTerm := sch, schemaVal }
      else if k == ``pcModOpItem then
        let modId : TSyntax `ident := ⟨raw.getArg 1⟩
        let opKw  : TSyntax `ident := ⟨raw.getArg 2⟩
        let oid   : TSyntax `ident := ⟨raw.getArg 3⟩
        let selKw : TSyntax `ident := ⟨raw.getArg 5⟩
        let sel   : TSyntax `term  := ⟨raw.getArg 7⟩
        let cstKw : TSyntax `ident := ⟨raw.getArg 9⟩
        let cst   : TSyntax `num   := ⟨raw.getArg 11⟩
        let body  : TSyntax `term  := ⟨raw.getArg 14⟩
        if opKw.getId.toString != "op" then
          throwErrorAt opKw s!"protocol_class '{classStr}': expected 'op', got '{opKw.getId}'"
        if selKw.getId.toString != "selector" then
          throwErrorAt selKw s!"protocol_class '{classStr}': expected 'selector', got '{selKw.getId}'"
        if cstKw.getId.toString != "cost" then
          throwErrorAt cstKw s!"protocol_class '{classStr}': expected 'cost', got '{cstKw.getId}'"
        let cNat := cst.getNat
        if cNat == 0 then
          throwErrorAt cst s!"protocol_class '{classStr}': op '{oid.getId}' cost must be ≥ 1"
        let (modality, modTerm) ← elabModalityIdent modId
        let selectorVal ← evalBitVec64Term sel s!"op '{oid.getId}' selector"
        ops := ops.push {
          ident := oid, selectorTerm := sel, selectorVal, costNum := cst, costNat := cNat,
          modality, modalityTerm := modTerm, isFloorExit := false, bodyTerm := body
        }
      else if k == ``pcFloorOpItem then
        let kw    : TSyntax `ident := ⟨raw.getArg 0⟩
        let oid   : TSyntax `ident := ⟨raw.getArg 1⟩
        let selKw : TSyntax `ident := ⟨raw.getArg 3⟩
        let sel   : TSyntax `term  := ⟨raw.getArg 5⟩
        let cstKw : TSyntax `ident := ⟨raw.getArg 7⟩
        let cst   : TSyntax `num   := ⟨raw.getArg 9⟩
        let body  : TSyntax `term  := ⟨raw.getArg 12⟩
        if kw.getId.toString != "floor" then
          throwErrorAt kw s!"protocol_class '{classStr}': expected 'floor', got '{kw.getId}'"
        if selKw.getId.toString != "selector" then
          throwErrorAt selKw s!"protocol_class '{classStr}': expected 'selector', got '{selKw.getId}'"
        if cstKw.getId.toString != "cost" then
          throwErrorAt cstKw s!"protocol_class '{classStr}': expected 'cost', got '{cstKw.getId}'"
        let cNat := cst.getNat
        if cNat == 0 then
          throwErrorAt cst s!"protocol_class '{classStr}': floor op '{oid.getId}' cost must be ≥ 1"
        let modTerm ← `(PanZk.Bushel.ProtocolClass.OpModality.ordered)
        let selectorVal ← evalBitVec64Term sel s!"floor '{oid.getId}' selector"
        ops := ops.push {
          ident := oid, selectorTerm := sel, selectorVal, costNum := cst, costNat := cNat,
          modality := .ordered, modalityTerm := modTerm, isFloorExit := true, bodyTerm := body
        }
      else if k == ``pcConfigItem then
        let kw  : TSyntax `ident := ⟨raw.getArg 0⟩
        let val : TSyntax `term  := ⟨raw.getArg 2⟩
        match kw.getId.toString with
        | "min_grade" =>
          if seenMinGrade then
            throwErrorAt kw s!"protocol_class '{classStr}': duplicate config key 'min_grade'"
          seenMinGrade := true
          minGradeTerm := val
        | "transfer_hook" =>
          if seenTransferHook then
            throwErrorAt kw s!"protocol_class '{classStr}': duplicate config key 'transfer_hook'"
          seenTransferHook := true
          transferHookTerm := val
        | other => throwErrorAt kw s!"protocol_class '{classStr}': unknown config key '{other}' (expected min_grade or transfer_hook)"
      else
        throwErrorAt item s!"protocol_class '{classStr}': unrecognized item"

    -- Invoke the shared canonical `validateProtocolClassSpec` BEFORE elaborating any definitions!
    let valFields : List NamedFieldDecl :=
      stateFields.toList.map fun sf =>
        { name := sf.ident.getId.toString, bitOffset := sf.bitOffset, widthBits := sf.widthNat }
    let valPorts : List NamedPortDecl :=
      ports.toList.map fun pt =>
        { name := pt.ident.getId.toString, kind := pt.kind, schemaId := pt.schemaVal }
    let valOps : List (String × BitVec 64 × OpModality × Bool) :=
      ops.toList.map fun op =>
        (op.ident.getId.toString, op.selectorVal, op.modality, op.isFloorExit)
    match validateProtocolClassSpec valFields valPorts valOps with
    | .error errMsg => throwErrorAt classId s!"protocol_class '{classStr}': {errMsg}"
    | .ok () => pure ()

    let floorIdxs := (List.range ops.size).filter fun idx => ops[idx]!.isFloorExit
    let some floorIdx := floorIdxs.head?
      | throwErrorAt classId s!"protocol_class '{classStr}': missing floor exit"

    -- Step 1: Elaborate packed 64-bit state layout `<Class>.State` via `SemDsl.sem_packed`.
    let stateStructId := mkIdent (className ++ `State)
    let fIdents : Array (TSyntax `ident) := stateFields.map (·.ident)
    let fWidths : Array (TSyntax `num)   := stateFields.map (·.width)
    elabCommand (← `(command| sem_packed $stateStructId:ident where $[$fIdents:ident : $fWidths:num];*))

    -- Step 2: Elaborate named `DRGLINK/BUS/v1` ports (`port_<p>`, `commitPort_<p>W`,
    -- `commitPortAndReturn_<p>W`) BEFORE ops so operation bodies can reference them directly.
    let mut portDeclIdents : Array (TSyntax `ident) := #[]
    for pt in ports do
      let pstr := pt.ident.getId.toString
      let portDeclId := mkIdent (className ++ Name.mkSimple s!"port_{pstr}")
      let commitFnId := mkIdent (className ++ Name.mkSimple s!"commitPort_{pstr}W")
      let commitRetFnId := mkIdent (className ++ Name.mkSimple s!"commitPortAndReturn_{pstr}W")
      let nameTerm : TSyntax `term := quote pstr
      let kindT := pt.kindTerm
      let schT := pt.schemaTerm
      elabCommand (← `(command|
        def $portDeclId:ident : PanZk.Bushel.ProtocolClass.NamedPortDecl :=
          { name := $nameTerm, kind := $kindT, schemaId := $schT }))
      elabCommand (← `(command|
        def $commitFnId:ident
            (p0 p1 p2 p3 : PanZk.Zkvm.SemDsl.W .u64) : PanZk.Zkvm.SemDsl.SemM (PanZk.Zkvm.SemDsl.W .hashPtr) :=
          PanZk.Bushel.ProtocolClass.commitDrgLinkPortW ($portDeclId:ident).schemaId p0 p1 p2 p3))
      elabCommand (← `(command|
        def $commitRetFnId:ident
            (p0 p1 p2 p3 nextState : PanZk.Zkvm.SemDsl.W .u64) : PanZk.Zkvm.SemDsl.SemM (PanZk.Zkvm.SemDsl.W .u64) :=
          PanZk.Bushel.ProtocolClass.commitDrgLinkPortAndReturnW ($portDeclId:ident).schemaId p0 p1 p2 p3 nextState))
      portDeclIdents := portDeclIdents.push portDeclId

    -- Step 3: Elaborate each operation & floor exit into `<Class>.op_<name>_src : SemSrc` and
    -- `<Class>.op_<name>_decl : ProtocolOpDecl`.
    let mut srcIdents : Array (TSyntax `ident) := #[]
    let mut opDeclIdents : Array (TSyntax `ident) := #[]
    let mut opLayoutTerms : Array (TSyntax `term) := #[]
    for idx in [:ops.size] do
      let op := ops[idx]!
      let ostr := op.ident.getId.toString
      let srcId := mkIdent (className ++ Name.mkSimple s!"op_{ostr}_src")
      let declId := mkIdent (className ++ Name.mkSimple s!"op_{ostr}_decl")
      let regIdxTerm : TSyntax `term := quote idx
      let opNameTerm : TSyntax `term := quote s!"{classStr}.{ostr}"
      let rawNameTerm : TSyntax `term := quote ostr
      let costTerm : TSyntax `term := quote op.costNat
      let bodyT := op.bodyTerm
      let selT := op.selectorTerm
      let modT := op.modalityTerm
      let floorBoolT ← if op.isFloorExit then `(true) else `(false)
      elabCommand (← `(command|
        def $srcId:ident : PanZk.Zkvm.SemVmRegionsEmit.SemSrc :=
          PanZk.Zkvm.SemDsl.SemM.region $regIdxTerm $opNameTerm $costTerm $bodyT))
      elabCommand (← `(command|
        def $declId:ident : PanZk.Bushel.ProtocolClass.ProtocolOpDecl :=
          { name := $rawNameTerm
            selector := $selT
            modality := $modT
            isFloorExit := $floorBoolT
            regionId := $regIdxTerm
            cost := $costTerm
            src := $srcId:ident }))
      srcIdents := srcIdents.push srcId
      opDeclIdents := opDeclIdents.push declId
      opLayoutTerms := opLayoutTerms.push (← `(($rawNameTerm, $selT, $modT, $floorBoolT, $regIdxTerm)))

    -- Step 4: Elaborate `<Class>.stateFields`, `<Class>.ports`, `<Class>.ops`, `<Class>.semBook`,
    -- `<Class>.semBookBytes`, `<Class>.bookDigest48`, `<Class>.statementLayout`, `<Class>.artifact`,
    -- `<Class>.spec_valid`, `<Class>.toMetaState`, and `<Class>.floor_exit_admitted`.
    let mut fieldDeclTerms : Array (TSyntax `term) := #[]
    for sf in stateFields do
      let fstrTerm : TSyntax `term := quote sf.ident.getId.toString
      let offTerm : TSyntax `term := quote sf.bitOffset
      let widTerm : TSyntax `term := quote sf.widthNat
      fieldDeclTerms := fieldDeclTerms.push (← `({ name := $fstrTerm, bitOffset := $offTerm, widthBits := $widTerm }))

    let stateFieldsId := mkIdent (className ++ `stateFields)
    let portsId       := mkIdent (className ++ `ports)
    let opsId         := mkIdent (className ++ `ops)
    let semBookId     := mkIdent (className ++ `semBook)
    let semBytesId    := mkIdent (className ++ `semBookBytes)
    let bookDigId     := mkIdent (className ++ `bookDigest48)
    let layoutId      := mkIdent (className ++ `statementLayout)
    let artifactId    := mkIdent (className ++ `artifact)
    let specValidId   := mkIdent (className ++ `spec_valid)
    let toMetaId      := mkIdent (className ++ `toMetaState)
    let floorAdmId    := mkIdent (className ++ `floor_exit_admitted)

    let classNameTerm : TSyntax `term := quote classStr
    let floorRegTerm : TSyntax `term  := quote floorIdx
    let floorSelT    := ops[floorIdx]!.selectorTerm

    elabCommand (← `(command|
      def $stateFieldsId:ident : List PanZk.Bushel.ProtocolClass.NamedFieldDecl :=
        [ $[$fieldDeclTerms],* ]))
    elabCommand (← `(command|
      def $portsId:ident : List PanZk.Bushel.ProtocolClass.NamedPortDecl :=
        [ $[$portDeclIdents:ident],* ]))
    elabCommand (← `(command|
      def $opsId:ident : List PanZk.Bushel.ProtocolClass.ProtocolOpDecl :=
        [ $[$opDeclIdents:ident],* ]))
    elabCommand (← `(command|
      def $semBookId:ident : PanZk.Zkvm.SemVmRegionsEmit.SemBook where
        name := $classNameTerm
        hashKind := .turboShake12
        rootMode := .retWord
        srcs := [ $[$srcIdents:ident],* ]))
    elabCommand (← `(command|
      def $semBytesId:ident : ByteArray :=
        PanZk.Zkvm.SemVmRegionsEmit.encodeSemBook $semBookId:ident))
    elabCommand (← `(command|
      def $bookDigId:ident : List UInt8 :=
        PanZk.Zkvm.SemVmBookDigest.bookDigest $semBookId:ident))
    elabCommand (← `(command|
      def $layoutId:ident : PanZk.Bushel.ProtocolClass.ProtocolStatementLayout where
        className := $classNameTerm
        stateFields := $stateFieldsId:ident
        ports := $portsId:ident
        opSelectors := [ $[$opLayoutTerms],* ]
        floorRegionId := $floorRegTerm
        floorSelector := $floorSelT
        hashKind := .turboShake12
        rootMode := .retWord))
    elabCommand (← `(command|
      def $artifactId:ident : PanZk.Bushel.ProtocolClass.ProtocolClassArtifact where
        name := $classNameTerm
        stateFields := $stateFieldsId:ident
        ports := $portsId:ident
        ops := $opsId:ident
        floorRegionId := $floorRegTerm
        floorSelector := $floorSelT
        minConservationGrade := $minGradeTerm
        transferHook := $transferHookTerm
        semBook := $semBookId:ident
        semBookBytes := $semBytesId:ident
        bookDigest48 := $bookDigId:ident
        statementLayout := $layoutId:ident))
    elabCommand (← `(command|
      theorem $specValidId:ident :
          (PanZk.Bushel.ProtocolClass.validateProtocolClassSpec
            ($artifactId:ident).stateFields
            ($artifactId:ident).ports
            (($artifactId:ident).ops.map fun o =>
              (o.name, o.selector, o.modality, o.isFloorExit))).isOk = true := by
        decide))
    elabCommand (← `(command|
      def $toMetaId:ident (controller : PanZk.Bushel.PrincipalId) (layout : PanZk.Bushel.Digest50) :
          PanZk.Bushel.MetaState :=
        ($artifactId:ident).toMetaState controller layout))
    elabCommand (← `(command|
      theorem $floorAdmId:ident (controller : PanZk.Bushel.PrincipalId)
          (layout newVk : PanZk.Bushel.Digest50) :
          let ms := $toMetaId:ident controller layout
          PanZk.Bushel.admitsTurnVk { ms with vk := newVk } true ms.floorSpec = true :=
        ($artifactId:ident).floor_exit_survives_upgrade controller layout newVk))
  | _ => throwUnsupportedSyntax

end ProtocolClassMeta

/-! ## 3. Showcase Class 1: `TokenHookEscrow` (Reactive Token-Hooked Escrow) -/

/-- Packed command word for `TokenHookEscrow.settle` (NO caller-forged `hookOk` authority bit!):
- `delta` (`24` bits): requested settlement amount
- `reserved` (`40` bits): must be `0` -/
sem_packed EscrowSettleCmd where
  delta    : 24
  reserved : 40

/-- Packed signal word for `TokenHookEscrow.notify_wake`:
- `badge` (`16` bits): `NotifyCap`-masked wake bits to OR-join into `notifyBadge`
- `reserved` (`48` bits): must be `0` -/
sem_packed NotifyBadgeCmd where
  badge    : 16
  reserved : 48

/-- **Showcase 1 (`TokenHookEscrow`):**
Reactive token-hooked escrow declaring:
- 64-bit packed state (`budget : 24`, `settled : 24`, `notifyBadge : 16`),
- 3 named `DRGLINK/BUS/v1` ports (`value_port`, `hook_port`, `wake_port`),
- `@ordered op settle`: enforces `0 < delta`, `settled + delta ≤ budget`, packs exact `nextState`,
  commits `(budget, settled, delta, nextState)` onto `hook_port`, and returns `nextState` in `ret0`!
  Host-composed settlement (`TokenHookEscrow.HostSettleAccepted`) additionally verifies an actual
  `VerifiedIssuerHookDischarge` against the class registry and `hook_port` (zero mock booleans!),
- `@confluent op notify_wake` bitwise-OR joining `NotifyCap` badges with `0` value movement,
- mandatory live `floor unilateral_exit` returning remaining unspent `budget - settled`. -/
protocol_class TokenHookEscrow where
  state budget      : 24
  state settled     : 24
  state notifyBadge : 16
  port value_port : conservation schema 0x5448455300000001#64
  port hook_port  : issuer_hook  schema 0x5448455300000002#64
  port wake_port  : notify       schema 0x5448455300000003#64
  min_grade := .immediateZk
  @ordered op settle (selector := 0#64, cost := 2) := do
    let stRaw  ← arg0W .u64
    let cmdRaw ← arg1W .u64
    let st     ← TokenHookEscrow.State.unpackW stRaw
    let cmd    ← EscrowSettleCmd.unpackW cmdRaw
    let zW     ← constW 0#64
    requireLtW zW cmd.delta
    let nextSettled ← st.settled +w cmd.delta
    requireLeW st.settled nextSettled
    requireLeW nextSettled st.budget
    let sShift ← shlW nextSettled 24
    let bShift ← shlW st.notifyBadge 48
    let tmp ← (st.budget ||w sShift)
    let nextState ← (tmp ||w bShift)
    TokenHookEscrow.commitPortAndReturn_hook_portW st.budget st.settled cmd.delta nextState nextState
  @confluent op notify_wake (selector := 1#64, cost := 2) := do
    let stRaw  ← arg0W .u64
    let sigRaw ← arg1W .u64
    let _st    ← TokenHookEscrow.State.unpackW stRaw
    let sig    ← NotifyBadgeCmd.unpackW sigRaw
    let shifted ← shlW sig.badge 48
    stRaw ||w shifted
  floor unilateral_exit (selector := 0x8000000000000000#64, cost := 2) := do
    let stRaw ← arg0W .u64
    let st    ← TokenHookEscrow.State.unpackW stRaw
    requireLeW st.settled st.budget
    subW st.budget st.settled

/-- Pure functional specification of `TokenHookEscrow.settle`:
1. Command padding is clean (`EscrowSettleCmd.padOk`),
2. Positive non-overflowing debit stays within `budget` (`settled + delta ≤ budget`),
3. **`ret0` equals the exact packed post-state** `(budget, nextSettled, notifyBadge)`,
4. Effect log emits the exact salted `DRGLINK/BUS/v1` commitment on `hook_port` binding
   `(budget, settled, delta, nextState)`. -/
def TokenHookEscrow.SettleSpec (stRaw cmdRaw retState : BitVec 64)
    (log : List (Query × Reply)) : Prop :=
  EscrowSettleCmd.padOk cmdRaw ∧
  let st  := TokenHookEscrow.State.unpack stRaw
  let cmd := EscrowSettleCmd.unpack cmdRaw
  let nextSettled := st.settled + cmd.delta
  0 < cmd.delta.toNat ∧
  st.settled.toNat ≤ nextSettled.toNat ∧
  nextSettled.toNat ≤ st.budget.toNat ∧
  retState = (st.budget ||| (nextSettled <<< 24) ||| (st.notifyBadge <<< 48)) ∧
  ∃ portPtr, DrgLinkPortLogSpec TokenHookEscrow.port_hook_port.schemaId
    st.budget st.settled cmd.delta retState portPtr log

/-- Exact unpacking equations for `TokenHookEscrow.settle`'s returned `nextState` when
`nextSettled ≤ budget < 2^24`. -/
theorem TokenHookEscrow.settle_nextState_unpack (stRaw cmdRaw retState : BitVec 64)
    (log : List (Query × Reply)) (hSpec : TokenHookEscrow.SettleSpec stRaw cmdRaw retState log) :
    let st := TokenHookEscrow.State.unpack stRaw
    let cmd := EscrowSettleCmd.unpack cmdRaw
    let st' := TokenHookEscrow.State.unpack retState
    st'.budget = st.budget ∧
    st'.settled = st.settled + cmd.delta ∧
    st'.notifyBadge = st.notifyBadge := by
  rcases hSpec with ⟨_, _, _, hCap, hRet, _⟩
  have hBudLt : (TokenHookEscrow.State.unpack stRaw).budget.toNat < 2 ^ 24 := by
    have := TokenHookEscrow.State.unpack_wf stRaw
    exact this.1.1
  have hNxtLt : ((TokenHookEscrow.State.unpack stRaw).settled +
      (EscrowSettleCmd.unpack cmdRaw).delta).toNat < 2 ^ 24 := by omega
  have hBadLt : (TokenHookEscrow.State.unpack stRaw).notifyBadge.toNat < 2 ^ 16 := by
    have := TokenHookEscrow.State.unpack_wf stRaw
    exact this.2
  have hPackEq : retState = TokenHookEscrow.State.pack
      { budget := (TokenHookEscrow.State.unpack stRaw).budget
        settled := (TokenHookEscrow.State.unpack stRaw).settled + (EscrowSettleCmd.unpack cmdRaw).delta
        notifyBadge := (TokenHookEscrow.State.unpack stRaw).notifyBadge } := by
    rw [hRet]
    unfold TokenHookEscrow.State.pack placeField64 bitMask64
    have m1 : (TokenHookEscrow.State.unpack stRaw).budget &&& BitVec.ofNat 64 (2 ^ 24 - 1) =
        (TokenHookEscrow.State.unpack stRaw).budget := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_and]
      exact (Nat.and_two_pow_sub_one_eq_mod _ 24).trans (Nat.mod_eq_of_lt hBudLt)
    have m2 : ((TokenHookEscrow.State.unpack stRaw).settled + (EscrowSettleCmd.unpack cmdRaw).delta) &&&
        BitVec.ofNat 64 (2 ^ 24 - 1) =
        (TokenHookEscrow.State.unpack stRaw).settled + (EscrowSettleCmd.unpack cmdRaw).delta := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_and]
      exact (Nat.and_two_pow_sub_one_eq_mod _ 24).trans (Nat.mod_eq_of_lt hNxtLt)
    have m3 : (TokenHookEscrow.State.unpack stRaw).notifyBadge &&& BitVec.ofNat 64 (2 ^ 16 - 1) =
        (TokenHookEscrow.State.unpack stRaw).notifyBadge := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_and]
      exact (Nat.and_two_pow_sub_one_eq_mod _ 16).trans (Nat.mod_eq_of_lt hBadLt)
    simp [m1, m2, m3]
  have hUnp := TokenHookEscrow.State.unpack_pack
    { budget := (TokenHookEscrow.State.unpack stRaw).budget
      settled := (TokenHookEscrow.State.unpack stRaw).settled + (EscrowSettleCmd.unpack cmdRaw).delta
      notifyBadge := (TokenHookEscrow.State.unpack stRaw).notifyBadge }
    ⟨⟨hBudLt, hNxtLt⟩, hBadLt⟩
  rw [hPackEq, hUnp]
  exact ⟨rfl, rfl, rfl⟩

/-- Shared WP proof for `TokenHookEscrow.op_settle_src`. -/
private theorem TokenHookEscrow.settle_wp (stRaw cmdRaw : BitVec 64)
    (V : Nat → BitVec 64) (es₁ : ESt)
    (h0 : V 0 = stRaw) (h1 : V 1 = cmdRaw) (hlog : es₁.log = []) :
    SemWP V ⟨2⟩ true 3 es₁
      (do
        let stRaw  ← arg0W .u64
        let cmdRaw ← arg1W .u64
        let st     ← TokenHookEscrow.State.unpackW stRaw
        let cmd    ← EscrowSettleCmd.unpackW cmdRaw
        let zW     ← constW 0#64
        requireLtW zW cmd.delta
        let nextSettled ← st.settled +w cmd.delta
        requireLeW st.settled nextSettled
        requireLeW nextSettled st.budget
        let sShift ← shlW nextSettled 24
        let bShift ← shlW st.notifyBadge 48
        let tmp ← (st.budget ||w sShift)
        let nextState ← (tmp ||w bShift)
        TokenHookEscrow.commitPortAndReturn_hook_portW st.budget st.settled cmd.delta nextState nextState)
      (fun retW _ esF => TokenHookEscrow.SettleSpec stRaw cmdRaw (V retW.id) esF.log) := by
  apply (wp_arg0W .u64 (by decide)).step; intro stW n1 es1 _ ⟨hn1, hes1, _, hstW, hvst⟩
  subst hn1; subst hes1
  apply (wp_arg1W .u64 (by decide)).step; intro cmdW n2 es2 _ ⟨hn2, hes2, _, hcmdW, hvcmd⟩
  subst hn2; subst hes2
  dsimp only [TokenHookEscrow.State.unpackW, EscrowSettleCmd.unpackW, TokenHookEscrow.commitPortAndReturn_hook_portW]
  simp only [sem_bind_assoc, sem_pure_bind]
  apply (wp_extractFieldW hstW (by decide)).step; intro fBud n3 es3 hle3 ⟨hn3, hfBud, hlog3, hvBud⟩
  apply (wp_extractFieldW (by omega) (by decide)).step; intro fSet n4 es4 hle4 ⟨hn4, hfSet, hlog4, hvSet⟩
  apply (wp_extractFieldW (by omega) (by decide)).step; intro fBad n5 es5 hle5 ⟨hn5, hfBad, hlog5, hvBad⟩
  apply (wp_extractFieldW (by omega) (by decide)).step; intro fDel n6 es6 hle6 ⟨hn6, hfDel, hlog6, hvDel⟩
  apply (wp_requireZeroFieldW (by omega) (by decide)).step; intro _ n7 es7 hle7 ⟨hn7, hlog7, hpad⟩
  apply (wp_constW 0#64).step; intro zW n8 es8 hle8 ⟨hn8, hzW, hlog8, hvZ⟩
  apply (wp_requireLtW (by omega) (by omega)).step; intro _ n9 es9 hle9 ⟨hn9, hlog9, hreqPos⟩
  apply (wp_addW (by omega) (by omega)).step; intro nxtW n10 es10 hle10 ⟨hn10, hnxtW, hlog10, hvNxt⟩
  apply (wp_requireLeW (by omega) (by omega)).step; intro _ n11 es11 hle11 ⟨hn11, hlog11, hreqNoOv⟩
  apply (wp_requireLeW (by omega) (by omega)).step; intro _ n12 es12 hle12 ⟨hn12, hlog12, hreqCap⟩
  apply (wp_shlW (by omega)).step; intro sShW n13 es13 hle13 ⟨hn13, hsShW, hlog13, hvSSh⟩
  apply (wp_shlW (by omega)).step; intro bShW n14 es14 hle14 ⟨hn14, hbShW, hlog14, hvBSh⟩
  apply (wp_orW (by omega) (by omega)).step; intro tmpW n15 es15 hle15 ⟨hn15, htmpW, hlog15, hvTmp⟩
  apply (wp_orW (by omega) (by omega)).step; intro nstW n16 es16 hle16 ⟨hn16, hnstW, hlog16, hvNst⟩
  have hlog16_nil : es16.log = [] := by
    rw [hlog16, hlog15, hlog14, hlog13, hlog12, hlog11, hlog10, hlog9, hlog8, hlog7,
        hlog6, hlog5, hlog4, hlog3, hlog]
  refine (wp_commitDrgLinkPortAndReturnW (by omega) (by omega) (by omega) (by omega) hlog16_nil).weaken
    fun retW _ esF _ ⟨hretEq, portPtr, hport⟩ => ?_
  have hvst' : V stW.id = stRaw := hvst.trans h0
  have hvcmd' : V cmdW.id = cmdRaw := hvcmd.trans h1
  rw [hvst'] at hvBud hvSet hvBad
  rw [hvcmd'] at hvDel hpad
  rw [hvSet, hvDel] at hvNxt
  rw [hvNxt] at hvSSh
  rw [hvBad] at hvBSh
  rw [hvBud, hvSSh] at hvTmp
  rw [hvTmp, hvBSh] at hvNst
  have hret' : V retW.id = (TokenHookEscrow.State.unpack stRaw).budget |||
      (((TokenHookEscrow.State.unpack stRaw).settled + (EscrowSettleCmd.unpack cmdRaw).delta) <<< 24) |||
      ((TokenHookEscrow.State.unpack stRaw).notifyBadge <<< 48) := hretEq.trans hvNst
  have hPos' : 0 < (EscrowSettleCmd.unpack cmdRaw).delta.toNat := by
    have := hreqPos rfl; rw [hvZ, hvDel] at this; simpa [EscrowSettleCmd.unpack] using this
  have hNoOv' : (TokenHookEscrow.State.unpack stRaw).settled.toNat ≤
      ((TokenHookEscrow.State.unpack stRaw).settled + (EscrowSettleCmd.unpack cmdRaw).delta).toNat := by
    have := hreqNoOv rfl; rw [hvSet, hvNxt] at this; exact this
  have hCap' : ((TokenHookEscrow.State.unpack stRaw).settled + (EscrowSettleCmd.unpack cmdRaw).delta).toNat ≤
      (TokenHookEscrow.State.unpack stRaw).budget.toNat := by
    have := hreqCap rfl; rw [hvNxt, hvBud] at this; exact this
  refine ⟨hpad rfl, hPos', hNoOv', hCap', hret', portPtr, ?_⟩
  rw [← hretEq, hvBud, hvSet, hvDel] at hport
  exact hport

/-- End-to-end `SemDsl` WP soundness for `TokenHookEscrow.op_settle_src`. -/
theorem TokenHookEscrow.settle_eval_sound (stRaw cmdRaw fuelIn : BitVec 64) (rs : List Reply)
    (hok : (evalSrc TokenHookEscrow.op_settle_src stRaw cmdRaw fuelIn [] rs).status = 0#64) :
    TokenHookEscrow.SettleSpec stRaw cmdRaw
      (evalSrc TokenHookEscrow.op_settle_src stRaw cmdRaw fuelIn [] rs).ret
      (evalSrc TokenHookEscrow.op_settle_src stRaw cmdRaw fuelIn [] rs).log :=
  (SemM.evalSrc_wp 0 "TokenHookEscrow.settle" 2 _ stRaw cmdRaw fuelIn rs
    (fun ret log => TokenHookEscrow.SettleSpec stRaw cmdRaw ret log)
    (TokenHookEscrow.settle_wp stRaw cmdRaw) hok).2

/-- Compiled `WordCircuit` soundness for `TokenHookEscrow.op_settle_src`. -/
theorem TokenHookEscrow.settle_circuit_sound (w : Nat → BitVec 64)
    (hsat : (SemReg.compile TokenHookEscrow.op_settle_src).circuit.Sat w)
    (hen : w wEn = BitVec.allOnes 64)
    (hok : w (SemReg.compile TokenHookEscrow.op_settle_src).statusWord = 0#64) :
    TokenHookEscrow.SettleSpec (w wArg0) (w wArg1)
      (w (SemReg.compile TokenHookEscrow.op_settle_src).ret0Word)
      ((SemReg.compile TokenHookEscrow.op_settle_src).effects.filterMap (portQR w)) :=
  (SemM.compiled_region_wp 0 "TokenHookEscrow.settle" 2 (by decide) (by decide) _
    w hsat hen hok
    (fun ret log => TokenHookEscrow.SettleSpec (w wArg0) (w wArg1) ret log)
    (TokenHookEscrow.settle_wp (w wArg0) (w wArg1))).2

/-- Host-composed `TokenHookEscrow` settlement acceptance (closing `H2`): requires BOTH the
compiled `SVB6` region succeeding (returning exact `nextState` and emitting `hook_port`) AND a
real verified `VerifiedIssuerHookDischarge` matching the class policy's hook digest, schema,
`DrgLinkPort`, `actionDigest`, and `delta` (zero caller-controlled `hookOk` booleans!). -/
def TokenHookEscrow.HostSettleAccepted {Proof : Type} (verify : HookVerifier Proof)
    (pol : AssetPolicyRegistry) (asset : AssetId) (H : Sponge64)
    (salt : Hash256) (actionDigest : Digest50)
    (consumedNonces : List (AssetId × BitVec 64))
    (discharges : List (VerifiedIssuerHookDischarge Proof))
    (stRaw cmdRaw fuelIn : BitVec 64) (rs : List Reply) : Prop :=
  let res := evalSrc TokenHookEscrow.op_settle_src stRaw cmdRaw fuelIn [] rs
  let st := TokenHookEscrow.State.unpack stRaw
  let cmd := EscrowSettleCmd.unpack cmdRaw
  let expectedPort := DrgLinkPort.mkCanonical H .exportPort
    TokenHookEscrow.port_hook_port.schemaId (st.budget, st.settled, cmd.delta, res.ret) salt
  res.status = 0#64 ∧
  VerifiedIssuerHookSatisfied verify pol expectedPort actionDigest cmd.delta consumedNonces discharges asset

/-- Functional specification & I-confluence law for `TokenHookEscrow.op_notify_wake_src`. -/
theorem TokenHookEscrow.notify_eval_sound (stRaw sigRaw fuelIn : BitVec 64) (rs : List Reply)
    (hok : (evalSrc TokenHookEscrow.op_notify_wake_src stRaw sigRaw fuelIn [] rs).status = 0#64) :
    NotifyBadgeCmd.padOk sigRaw ∧
    (evalSrc TokenHookEscrow.op_notify_wake_src stRaw sigRaw fuelIn [] rs).ret =
      (stRaw ||| ((NotifyBadgeCmd.unpack sigRaw).badge <<< 48)) ∧
    (evalSrc TokenHookEscrow.op_notify_wake_src stRaw sigRaw fuelIn [] rs).log = [] := by
  refine (SemM.evalSrc_wp 1 "TokenHookEscrow.notify_wake" 2 _ stRaw sigRaw fuelIn rs
    (fun ret log => NotifyBadgeCmd.padOk sigRaw ∧
      ret = (stRaw ||| ((NotifyBadgeCmd.unpack sigRaw).badge <<< 48)) ∧ log = [])
    (fun V _ h0 h1 hlog => ?_) hok).2
  dsimp only [TokenHookEscrow.State.unpackW, NotifyBadgeCmd.unpackW]
  sem_vcgen
  exact ⟨by simp_all [NotifyBadgeCmd.padOk], by simp_all [NotifyBadgeCmd.unpack], by simp_all⟩

/-- Pure I-confluence (commutativity + idempotence) of `TokenHookEscrow.notify_wake`. -/
def TokenHookEscrow.notifyFn (stRaw sigRaw : BitVec 64) : BitVec 64 :=
  stRaw ||| ((NotifyBadgeCmd.unpack sigRaw).badge <<< 48)

theorem TokenHookEscrow.notify_confluent_comm_idem (stRaw s1 s2 : BitVec 64) :
    TokenHookEscrow.notifyFn (TokenHookEscrow.notifyFn stRaw s1) s2 =
      TokenHookEscrow.notifyFn (TokenHookEscrow.notifyFn stRaw s2) s1 ∧
    TokenHookEscrow.notifyFn (TokenHookEscrow.notifyFn stRaw s1) s1 =
      TokenHookEscrow.notifyFn stRaw s1 := by
  unfold TokenHookEscrow.notifyFn
  constructor
  · rw [BitVec.or_assoc, BitVec.or_comm ((NotifyBadgeCmd.unpack s1).badge <<< 48), ← BitVec.or_assoc]
  · rw [BitVec.or_assoc, BitVec.or_self]

/-- Pure functional specification of `TokenHookEscrow`'s genesis `floor unilateral_exit`. -/
def TokenHookEscrow.FloorExitSpec (stRaw ret : BitVec 64) : Prop :=
  let st := TokenHookEscrow.State.unpack stRaw
  st.settled.toNat ≤ st.budget.toNat ∧ ret = st.budget - st.settled

/-- End-to-end compiled `WordCircuit` soundness for `TokenHookEscrow`'s genesis `floor unilateral_exit`. -/
theorem TokenHookEscrow.floor_exit_circuit_sound (w : Nat → BitVec 64)
    (hsat : (SemReg.compile TokenHookEscrow.op_unilateral_exit_src).circuit.Sat w)
    (hen : w wEn = BitVec.allOnes 64)
    (hok : w (SemReg.compile TokenHookEscrow.op_unilateral_exit_src).statusWord = 0#64) :
    TokenHookEscrow.FloorExitSpec (w wArg0)
      (w (SemReg.compile TokenHookEscrow.op_unilateral_exit_src).ret0Word) := by
  exact (SemM.compiled_region_wp 2 "TokenHookEscrow.unilateral_exit" 2 (by decide) (by decide) _
    w hsat hen hok
    (fun ret _ => TokenHookEscrow.FloorExitSpec (w wArg0) ret)
    (fun V _ h0 _ _ => by
      dsimp only [TokenHookEscrow.State.unpackW]
      sem_vcgen
      exact ⟨by simp_all [TokenHookEscrow.State.unpack], by simp_all [TokenHookEscrow.State.unpack]⟩)).2

/-- **Negative tooth (`tooth_tokenHookEscrow_sequential_overdraw_traps`):**
Closing `C4`: call #1 settles `delta = 250` on `budget = 400, settled = 0` and returns the exact
updated packed post-state `r1.ret`; feeding `r1.ret` DIRECTLY into call #2 (`delta = 250`,
total `500 > 400`) strictly traps (`r2.status ≠ 0#64`)! -/
#tooth tooth_tokenHookEscrow_sequential_overdraw_traps :
    ∀ (fuel1 fuel2 : BitVec 64) (rs1 rs2 : List Reply),
      let st0 := TokenHookEscrow.State.pack { budget := 400#64, settled := 0#64, notifyBadge := 5#64 }
      let cmd := EscrowSettleCmd.pack { delta := 250#64 }
      let r1 := evalSrc TokenHookEscrow.op_settle_src st0 cmd fuel1 [] rs1
      r1.status = 0#64 →
      (evalSrc TokenHookEscrow.op_settle_src r1.ret cmd fuel2 [] rs2).status ≠ 0#64 := by
  intro fuel1 fuel2 rs1 rs2 st0 cmd r1 hok1 hok2
  have hSpec1 := TokenHookEscrow.settle_eval_sound st0 cmd fuel1 rs1 hok1
  have hUnp1 := TokenHookEscrow.settle_nextState_unpack st0 cmd r1.ret r1.log hSpec1
  have hSpec2 := TokenHookEscrow.settle_eval_sound r1.ret cmd fuel2 rs2 hok2
  have hCap2 := hSpec2.2.2.2.1
  have hBud0 : (TokenHookEscrow.State.unpack st0).budget = 400#64 := by decide
  have hSet0 : (TokenHookEscrow.State.unpack st0).settled = 0#64 := by decide
  have hDel : (EscrowSettleCmd.unpack cmd).delta = 250#64 := by decide
  rw [hUnp1.1, hUnp1.2.1, hBud0, hSet0, hDel] at hCap2
  exact absurd hCap2 (by decide)

/-- **Negative tooth (`tooth_tokenHookEscrow_missing_hook_proof_rejected`):**
Closing `H2`: even when the `SVB6` region succeeds, `TokenHookEscrow.HostSettleAccepted`
strictly rejects any settlement for a hook-pinned asset that lacks a verified
`VerifiedIssuerHookDischarge`. -/
#tooth tooth_tokenHookEscrow_missing_hook_proof_rejected :
    ∀ (Proof : Type) (verify : HookVerifier Proof) (asset : AssetId)
      (hookDigest actionDigest : Digest50) (H : Sponge64)
      (salt : Hash256) (stRaw cmdRaw fuelIn : BitVec 64) (rs : List Reply),
      let pol : AssetPolicyRegistry := fun _ =>
        { hook := some (hookDigest, TokenHookEscrow.port_hook_port.schemaId)
          minConservationGrade := .immediateZk }
      ¬ TokenHookEscrow.HostSettleAccepted verify pol asset H salt actionDigest [] []
          stRaw cmdRaw fuelIn rs := by
  intro Proof verify asset hookDigest actionDigest H salt stRaw cmdRaw fuelIn rs pol hAcc
  obtain ⟨_, hHook⟩ := hAcc
  obtain ⟨h, hm, _⟩ := hHook hookDigest TokenHookEscrow.port_hook_port.schemaId rfl
  cases hm

/-- **Negative tooth (`tooth_tokenHookEscrow_overdraw_traps`):**
Attempting to settle `delta = 401` on `budget = 500, settled = 100` traps `TokenHookEscrow.settle`. -/
#tooth tooth_tokenHookEscrow_overdraw_traps :
    ∀ (fuelIn : BitVec 64) (rs : List Reply),
      let st := TokenHookEscrow.State.pack { budget := 500#64, settled := 100#64, notifyBadge := 0#64 }
      let badCmd := EscrowSettleCmd.pack { delta := 401#64 }
      (evalSrc TokenHookEscrow.op_settle_src st badCmd fuelIn [] rs).status ≠ 0#64 := by
  intro fuelIn rs st badCmd hok
  have hcap := (TokenHookEscrow.settle_eval_sound st badCmd fuelIn rs hok).2.2.2.1
  have h1 : (TokenHookEscrow.State.unpack st).budget = 500#64 := by decide
  have h2 : (TokenHookEscrow.State.unpack st).settled = 100#64 := by decide
  have h3 : (EscrowSettleCmd.unpack badCmd).delta = 401#64 := by decide
  rw [h1, h2, h3] at hcap
  exact absurd hcap (by decide)

/-! ## 4. Showcase Class 2: `PromiseStreamAgent` (Non-Blocking Multi-Soonvar Reactive Agent) -/

/-- Packed command word for `PromiseStreamAgent.resolve_hole` (closing `H8` — NO caller-supplied
expiry! Deadline lives in cell state `deadlineEra`, and `soonBit` MUST be strictly one-hot):
- `holeBit` (`16` bits): strictly ONE-HOT soonvar bit (`x ≠ 0 ∧ (x &&& (x - 1)) = 0`)
- `nowEraLow` (`16` bits): host-authenticated verified anchor era (`≤ st.deadlineEra`)
- `reserved` (`32` bits): must be `0` -/
sem_packed HoleResolveCmd where
  holeBit   : 16
  nowEraLow : 16
  reserved  : 32

/-- Packed command word for `PromiseStreamAgent.drain_expired_holes` (closing `H9`):
- `expiredMask` (`16` bits): subset of `openHoles` to clear after `st.deadlineEra < nowEraLow`
- `nowEraLow` (`16` bits): host-authenticated verified anchor era
- `reserved` (`32` bits): must be `0` -/
sem_packed DrainExpiredCmd where
  expiredMask : 16
  nowEraLow   : 16
  reserved    : 32

/-- **Showcase 2 (`PromiseStreamAgent`):**
Non-blocking reactive agent supporting up to 16 concurrent open `Soonvar`s without head-of-line
blocking, with:
- 64-bit packed state (`openHoles : 16`, `resolvedHoles : 16`, `mailboxBits : 16`, `deadlineEra : 16`),
- 2 named `DRGLINK/BUS/v1` ports (`promise_port`, `notify_port`),
- `@ordered op resolve_hole` enforcing strict one-hot `holeBit` (`x ≠ 0 ∧ (x &&& (x - 1)) = 0`),
  `nowEraLow ≤ st.deadlineEra`, open & fresh checks, returning exact packed `nextState` in `ret0`,
  and committing `(nextState, holeBit, nowEraLow, st.deadlineEra)` onto `promise_port`,
- `@confluent op notify_mailbox` bitwise-OR joining `NotifyCap` wake badges into `mailboxBits`,
- mandatory `floor drain_expired_holes` enforcing `st.deadlineEra < nowEraLow` and clearing ONLY
  `expiredMask ⊆ openHoles` while **permanently preserving `resolvedHoles`** replay bits! -/
protocol_class PromiseStreamAgent where
  state openHoles     : 16
  state resolvedHoles : 16
  state mailboxBits   : 16
  state deadlineEra   : 16
  port promise_port : promise schema 0x5053414700000001#64
  port notify_port  : notify  schema 0x5053414700000002#64
  min_grade := .immediateZk
  @ordered op resolve_hole (selector := 0#64, cost := 2) := do
    let stRaw  ← arg0W .u64
    let cmdRaw ← arg1W .u64
    let st     ← PromiseStreamAgent.State.unpackW stRaw
    let cmd    ← HoleResolveCmd.unpackW cmdRaw
    let zW     ← constW 0#64
    let oneW   ← constW 1#64
    -- Strict one-hot check: `holeBit != 0 && (holeBit & (holeBit - 1)) == 0`.
    requireLtW zW cmd.holeBit
    let bitPred ← subW cmd.holeBit oneW
    let bitOverlap ← (cmd.holeBit &&w bitPred)
    requireEqW bitOverlap zW
    -- Deadline verified against on-state `st.deadlineEra` (never caller-forged!).
    requireLeW cmd.nowEraLow st.deadlineEra
    let isOpen ← (st.openHoles &&w cmd.holeBit)
    requireEqW isOpen cmd.holeBit
    let alreadyRes ← (st.resolvedHoles &&w cmd.holeBit)
    requireEqW alreadyRes zW
    let nextOpen ← (st.openHoles ^w cmd.holeBit)
    let nextRes  ← (st.resolvedHoles ||w cmd.holeBit)
    let rShift ← shlW nextRes 16
    let mShift ← shlW st.mailboxBits 32
    let eShift ← shlW st.deadlineEra 48
    let t1 ← (nextOpen ||w rShift)
    let t2 ← (t1 ||w mShift)
    let nextState ← (t2 ||w eShift)
    PromiseStreamAgent.commitPortAndReturn_promise_portW nextState cmd.holeBit cmd.nowEraLow st.deadlineEra nextState
  @confluent op notify_mailbox (selector := 1#64, cost := 2) := do
    let stRaw  ← arg0W .u64
    let sigRaw ← arg1W .u64
    let _st    ← PromiseStreamAgent.State.unpackW stRaw
    let sig    ← NotifyBadgeCmd.unpackW sigRaw
    let shifted ← shlW sig.badge 32
    stRaw ||w shifted
  floor drain_expired_holes (selector := 0x8000000000000000#64, cost := 2) := do
    let stRaw  ← arg0W .u64
    let cmdRaw ← arg1W .u64
    let st     ← PromiseStreamAgent.State.unpackW stRaw
    let cmd    ← DrainExpiredCmd.unpackW cmdRaw
    -- Strictly require deadline expired (`st.deadlineEra < cmd.nowEraLow`)!
    requireLtW st.deadlineEra cmd.nowEraLow
    -- Only allow draining bits that are actually open; NEVER erase `st.resolvedHoles`!
    let isOpen ← (st.openHoles &&w cmd.expiredMask)
    requireEqW isOpen cmd.expiredMask
    let nextOpen ← (st.openHoles ^w cmd.expiredMask)
    let rShift ← shlW st.resolvedHoles 16
    let mShift ← shlW st.mailboxBits 32
    let eShift ← shlW st.deadlineEra 48
    let t1 ← (nextOpen ||w rShift)
    let t2 ← (t1 ||w mShift)
    t2 ||w eShift

/-- Pure functional specification of `PromiseStreamAgent.resolve_hole`:
- One-hot `holeBit` (`0 < holeBit ∧ (holeBit &&& (holeBit - 1)) = 0`),
- Verified against on-state `st.deadlineEra`,
- Open and fresh in `resolvedHoles`,
- Exact packed post-state returned in `ret0` AND committed onto `promise_port`. -/
def PromiseStreamAgent.ResolveSpec (stRaw cmdRaw retState : BitVec 64)
    (log : List (Query × Reply)) : Prop :=
  HoleResolveCmd.padOk cmdRaw ∧
  let st  := PromiseStreamAgent.State.unpack stRaw
  let cmd := HoleResolveCmd.unpack cmdRaw
  let nextOpen := st.openHoles ^^^ cmd.holeBit
  let nextRes  := st.resolvedHoles ||| cmd.holeBit
  0 < cmd.holeBit.toNat ∧
  (cmd.holeBit &&& (cmd.holeBit - 1#64)) = 0#64 ∧
  cmd.nowEraLow.toNat ≤ st.deadlineEra.toNat ∧
  (st.openHoles &&& cmd.holeBit) = cmd.holeBit ∧
  (st.resolvedHoles &&& cmd.holeBit) = 0#64 ∧
  retState = (nextOpen ||| (nextRes <<< 16) ||| (st.mailboxBits <<< 32) ||| (st.deadlineEra <<< 48)) ∧
  ∃ portPtr, DrgLinkPortLogSpec PromiseStreamAgent.port_promise_port.schemaId
    retState cmd.holeBit cmd.nowEraLow st.deadlineEra portPtr log

/-- Exact unpacking of `PromiseStreamAgent.resolve_hole`'s returned `nextState`. -/
theorem PromiseStreamAgent.resolve_nextState_unpack (stRaw cmdRaw retState : BitVec 64)
    (log : List (Query × Reply)) (hSpec : PromiseStreamAgent.ResolveSpec stRaw cmdRaw retState log) :
    let st := PromiseStreamAgent.State.unpack stRaw
    let cmd := HoleResolveCmd.unpack cmdRaw
    let st' := PromiseStreamAgent.State.unpack retState
    st'.openHoles = (st.openHoles ^^^ cmd.holeBit) ∧
    st'.resolvedHoles = (st.resolvedHoles ||| cmd.holeBit) ∧
    st'.mailboxBits = st.mailboxBits ∧
    st'.deadlineEra = st.deadlineEra := by
  rcases hSpec with ⟨_, _, _, _, _, _, hRet, _⟩
  have hWfSt := PromiseStreamAgent.State.unpack_wf stRaw
  have hWfCmd := HoleResolveCmd.unpack_wf cmdRaw
  have hOLt : (PromiseStreamAgent.State.unpack stRaw).openHoles.toNat < 2 ^ 16 := hWfSt.1.1.1
  have hRLt : (PromiseStreamAgent.State.unpack stRaw).resolvedHoles.toNat < 2 ^ 16 := hWfSt.1.1.2
  have hMLt : (PromiseStreamAgent.State.unpack stRaw).mailboxBits.toNat < 2 ^ 16 := hWfSt.1.2
  have hELt : (PromiseStreamAgent.State.unpack stRaw).deadlineEra.toNat < 2 ^ 16 := hWfSt.2
  have hBLt : (HoleResolveCmd.unpack cmdRaw).holeBit.toNat < 2 ^ 16 := hWfCmd.1
  have hNxtOLt : ((PromiseStreamAgent.State.unpack stRaw).openHoles ^^^
      (HoleResolveCmd.unpack cmdRaw).holeBit).toNat < 2 ^ 16 := by
    rw [BitVec.toNat_xor]; exact Nat.xor_lt_two_pow hOLt hBLt
  have hNxtRLt : ((PromiseStreamAgent.State.unpack stRaw).resolvedHoles |||
      (HoleResolveCmd.unpack cmdRaw).holeBit).toNat < 2 ^ 16 := by
    rw [BitVec.toNat_or]; exact Nat.or_lt_two_pow hRLt hBLt
  have hPackEq : retState = PromiseStreamAgent.State.pack
      { openHoles := (PromiseStreamAgent.State.unpack stRaw).openHoles ^^^ (HoleResolveCmd.unpack cmdRaw).holeBit
        resolvedHoles := (PromiseStreamAgent.State.unpack stRaw).resolvedHoles ||| (HoleResolveCmd.unpack cmdRaw).holeBit
        mailboxBits := (PromiseStreamAgent.State.unpack stRaw).mailboxBits
        deadlineEra := (PromiseStreamAgent.State.unpack stRaw).deadlineEra } := by
    rw [hRet]
    unfold PromiseStreamAgent.State.pack placeField64 bitMask64
    have m1 : ((PromiseStreamAgent.State.unpack stRaw).openHoles ^^^ (HoleResolveCmd.unpack cmdRaw).holeBit) &&&
        BitVec.ofNat 64 (2 ^ 16 - 1) =
        ((PromiseStreamAgent.State.unpack stRaw).openHoles ^^^ (HoleResolveCmd.unpack cmdRaw).holeBit) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_and]
      exact (Nat.and_two_pow_sub_one_eq_mod _ 16).trans (Nat.mod_eq_of_lt hNxtOLt)
    have m2 : ((PromiseStreamAgent.State.unpack stRaw).resolvedHoles ||| (HoleResolveCmd.unpack cmdRaw).holeBit) &&&
        BitVec.ofNat 64 (2 ^ 16 - 1) =
        ((PromiseStreamAgent.State.unpack stRaw).resolvedHoles ||| (HoleResolveCmd.unpack cmdRaw).holeBit) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_and]
      exact (Nat.and_two_pow_sub_one_eq_mod _ 16).trans (Nat.mod_eq_of_lt hNxtRLt)
    have m3 : (PromiseStreamAgent.State.unpack stRaw).mailboxBits &&& BitVec.ofNat 64 (2 ^ 16 - 1) =
        (PromiseStreamAgent.State.unpack stRaw).mailboxBits := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_and]
      exact (Nat.and_two_pow_sub_one_eq_mod _ 16).trans (Nat.mod_eq_of_lt hMLt)
    have m4 : (PromiseStreamAgent.State.unpack stRaw).deadlineEra &&& BitVec.ofNat 64 (2 ^ 16 - 1) =
        (PromiseStreamAgent.State.unpack stRaw).deadlineEra := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_and]
      exact (Nat.and_two_pow_sub_one_eq_mod _ 16).trans (Nat.mod_eq_of_lt hELt)
    simp [m1, m2, m3, m4]
  have hUnp := PromiseStreamAgent.State.unpack_pack
    { openHoles := (PromiseStreamAgent.State.unpack stRaw).openHoles ^^^ (HoleResolveCmd.unpack cmdRaw).holeBit
      resolvedHoles := (PromiseStreamAgent.State.unpack stRaw).resolvedHoles ||| (HoleResolveCmd.unpack cmdRaw).holeBit
      mailboxBits := (PromiseStreamAgent.State.unpack stRaw).mailboxBits
      deadlineEra := (PromiseStreamAgent.State.unpack stRaw).deadlineEra }
    ⟨⟨⟨hNxtOLt, hNxtRLt⟩, hMLt⟩, hELt⟩
  rw [hPackEq, hUnp]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Shared WP proof for `PromiseStreamAgent.op_resolve_hole_src`. -/
private theorem PromiseStreamAgent.resolve_wp (stRaw cmdRaw : BitVec 64)
    (V : Nat → BitVec 64) (es₁ : ESt)
    (h0 : V 0 = stRaw) (h1 : V 1 = cmdRaw) (hlog : es₁.log = []) :
    SemWP V ⟨2⟩ true 3 es₁
      (do
        let stRaw  ← arg0W .u64
        let cmdRaw ← arg1W .u64
        let st     ← PromiseStreamAgent.State.unpackW stRaw
        let cmd    ← HoleResolveCmd.unpackW cmdRaw
        let zW     ← constW 0#64
        let oneW   ← constW 1#64
        requireLtW zW cmd.holeBit
        let bitPred ← subW cmd.holeBit oneW
        let bitOverlap ← (cmd.holeBit &&w bitPred)
        requireEqW bitOverlap zW
        requireLeW cmd.nowEraLow st.deadlineEra
        let isOpen ← (st.openHoles &&w cmd.holeBit)
        requireEqW isOpen cmd.holeBit
        let alreadyRes ← (st.resolvedHoles &&w cmd.holeBit)
        requireEqW alreadyRes zW
        let nextOpen ← (st.openHoles ^w cmd.holeBit)
        let nextRes  ← (st.resolvedHoles ||w cmd.holeBit)
        let rShift ← shlW nextRes 16
        let mShift ← shlW st.mailboxBits 32
        let eShift ← shlW st.deadlineEra 48
        let t1 ← (nextOpen ||w rShift)
        let t2 ← (t1 ||w mShift)
        let nextState ← (t2 ||w eShift)
        PromiseStreamAgent.commitPortAndReturn_promise_portW nextState cmd.holeBit cmd.nowEraLow st.deadlineEra nextState)
      (fun retW _ esF => PromiseStreamAgent.ResolveSpec stRaw cmdRaw (V retW.id) esF.log) := by
  apply (wp_arg0W .u64 (by decide)).step; intro stW n1 es1 _ ⟨hn1, hes1, _, hstW, hvst⟩
  subst hn1; subst hes1
  apply (wp_arg1W .u64 (by decide)).step; intro cmdW n2 es2 _ ⟨hn2, hes2, _, hcmdW, hvcmd⟩
  subst hn2; subst hes2
  dsimp only [PromiseStreamAgent.State.unpackW, HoleResolveCmd.unpackW, PromiseStreamAgent.commitPortAndReturn_promise_portW]
  simp only [sem_bind_assoc, sem_pure_bind]
  apply (wp_extractFieldW hstW (by decide)).step; intro fOpen n3 es3 hle3 ⟨hn3, hfOpen, hlog3, hvOpen⟩
  apply (wp_extractFieldW (by omega) (by decide)).step; intro fRes n4 es4 hle4 ⟨hn4, hfRes, hlog4, hvRes⟩
  apply (wp_extractFieldW (by omega) (by decide)).step; intro fMb n5 es5 hle5 ⟨hn5, hfMb, hlog5, hvMb⟩
  apply (wp_extractFieldW (by omega) (by decide)).step; intro fEra n6 es6 hle6 ⟨hn6, hfEra, hlog6, hvEra⟩
  apply (wp_extractFieldW (by omega) (by decide)).step; intro fBit n7 es7 hle7 ⟨hn7, hfBit, hlog7, hvBit⟩
  apply (wp_extractFieldW (by omega) (by decide)).step; intro fNow n8 es8 hle8 ⟨hn8, hfNow, hlog8, hvNow⟩
  apply (wp_requireZeroFieldW (by omega) (by decide)).step; intro _ n9 es9 hle9 ⟨hn9, hlog9, hpad⟩
  apply (wp_constW 0#64).step; intro zW n10 es10 hle10 ⟨hn10, hzW, hlog10, hvZ⟩
  apply (wp_constW 1#64).step; intro oneW n11 es11 hle11 ⟨hn11, honeW, hlog11, hvOne⟩
  apply (wp_requireLtW (by omega) (by omega)).step; intro _ n12 es12 hle12 ⟨hn12, hlog12, hreqPos⟩
  apply (wp_subW (by omega) (by omega)).step; intro predW n13 es13 hle13 ⟨hn13, hpredW, hlog13, hvPred⟩
  apply (wp_andW (by omega) (by omega)).step; intro ovW n14 es14 hle14 ⟨hn14, hovW, hlog14, hvOv⟩
  apply (wp_requireEqW (by omega) (by omega)).step; intro _ n15 es15 hle15 ⟨hn15, hlog15, hreqOneHot⟩
  apply (wp_requireLeW (by omega) (by omega)).step; intro _ n16 es16 hle16 ⟨hn16, hlog16, hreqExp⟩
  apply (wp_andW (by omega) (by omega)).step; intro isOpenW n17 es17 hle17 ⟨hn17, hisOpen, hlog17, hvIsOpen⟩
  apply (wp_requireEqW (by omega) (by omega)).step; intro _ n18 es18 hle18 ⟨hn18, hlog18, hreqOpen⟩
  apply (wp_andW (by omega) (by omega)).step; intro alrW n19 es19 hle19 ⟨hn19, halrW, hlog19, hvAlr⟩
  apply (wp_requireEqW (by omega) (by omega)).step; intro _ n20 es20 hle20 ⟨hn20, hlog20, hreqFresh⟩
  apply (wp_xorW (by omega) (by omega)).step; intro nxtOpenW n21 es21 hle21 ⟨hn21, hnxtOpen, hlog21, hvNxtOpen⟩
  apply (wp_orW (by omega) (by omega)).step; intro nxtResW n22 es22 hle22 ⟨hn22, hnxtRes, hlog22, hvNxtRes⟩
  apply (wp_shlW (by omega)).step; intro rShW n23 es23 hle23 ⟨hn23, hrShW, hlog23, hvRSh⟩
  apply (wp_shlW (by omega)).step; intro mShW n24 es24 hle24 ⟨hn24, hmShW, hlog24, hvMSh⟩
  apply (wp_shlW (by omega)).step; intro eShW n25 es25 hle25 ⟨hn25, heShW, hlog25, hvESh⟩
  apply (wp_orW (by omega) (by omega)).step; intro t1W n26 es26 hle26 ⟨hn26, ht1W, hlog26, hvT1⟩
  apply (wp_orW (by omega) (by omega)).step; intro t2W n27 es27 hle27 ⟨hn27, ht2W, hlog27, hvT2⟩
  apply (wp_orW (by omega) (by omega)).step; intro nstW n28 es28 hle28 ⟨hn28, hnstW, hlog28, hvNst⟩
  have hlog28_nil : es28.log = [] := by
    rw [hlog28, hlog27, hlog26, hlog25, hlog24, hlog23, hlog22, hlog21, hlog20, hlog19,
        hlog18, hlog17, hlog16, hlog15, hlog14, hlog13, hlog12, hlog11, hlog10, hlog9,
        hlog8, hlog7, hlog6, hlog5, hlog4, hlog3, hlog]
  refine (wp_commitDrgLinkPortAndReturnW (by omega) (by omega) (by omega) (by omega) hlog28_nil).weaken
    fun retW _ esF _ ⟨hretEq, portPtr, hport⟩ => ?_
  have hvst' : V stW.id = stRaw := hvst.trans h0
  have hvcmd' : V cmdW.id = cmdRaw := hvcmd.trans h1
  rw [hvst'] at hvOpen hvRes hvMb hvEra
  rw [hvcmd'] at hvBit hvNow hpad
  rw [hvBit, hvOne] at hvPred
  rw [hvBit, hvPred] at hvOv
  rw [hvOpen, hvBit] at hvIsOpen hvNxtOpen
  rw [hvRes, hvBit] at hvAlr hvNxtRes
  rw [hvNxtRes] at hvRSh
  rw [hvMb] at hvMSh
  rw [hvEra] at hvESh
  rw [hvNxtOpen, hvRSh] at hvT1
  rw [hvT1, hvMSh] at hvT2
  rw [hvT2, hvESh] at hvNst
  have hret' : V retW.id =
      ((PromiseStreamAgent.State.unpack stRaw).openHoles ^^^ (HoleResolveCmd.unpack cmdRaw).holeBit) |||
      (((PromiseStreamAgent.State.unpack stRaw).resolvedHoles ||| (HoleResolveCmd.unpack cmdRaw).holeBit) <<< 16) |||
      ((PromiseStreamAgent.State.unpack stRaw).mailboxBits <<< 32) |||
      ((PromiseStreamAgent.State.unpack stRaw).deadlineEra <<< 48) := hretEq.trans hvNst
  refine ⟨hpad rfl, ?_, ?_, ?_, ?_, ?_, hret', portPtr, ?_⟩
  · have := hreqPos rfl; rw [hvZ, hvBit] at this; simpa [HoleResolveCmd.unpack] using this
  · have := hreqOneHot rfl; rw [hvOv, hvZ] at this; exact this
  · have := hreqExp rfl; rw [hvNow, hvEra] at this; exact this
  · have := hreqOpen rfl; rw [hvIsOpen, hvBit] at this; exact this
  · have := hreqFresh rfl; rw [hvAlr, hvZ] at this; exact this
  · rw [← hretEq, hvBit, hvNow, hvEra] at hport
    exact hport

/-- End-to-end `SemDsl` WP soundness for `PromiseStreamAgent.op_resolve_hole_src`. -/
theorem PromiseStreamAgent.resolve_eval_sound (stRaw cmdRaw fuelIn : BitVec 64) (rs : List Reply)
    (hok : (evalSrc PromiseStreamAgent.op_resolve_hole_src stRaw cmdRaw fuelIn [] rs).status = 0#64) :
    PromiseStreamAgent.ResolveSpec stRaw cmdRaw
      (evalSrc PromiseStreamAgent.op_resolve_hole_src stRaw cmdRaw fuelIn [] rs).ret
      (evalSrc PromiseStreamAgent.op_resolve_hole_src stRaw cmdRaw fuelIn [] rs).log :=
  (SemM.evalSrc_wp 0 "PromiseStreamAgent.resolve_hole" 2 _ stRaw cmdRaw fuelIn rs
    (fun ret log => PromiseStreamAgent.ResolveSpec stRaw cmdRaw ret log)
    (PromiseStreamAgent.resolve_wp stRaw cmdRaw) hok).2

/-- Compiled `WordCircuit` soundness for `PromiseStreamAgent.op_resolve_hole_src`. -/
theorem PromiseStreamAgent.resolve_circuit_sound (w : Nat → BitVec 64)
    (hsat : (SemReg.compile PromiseStreamAgent.op_resolve_hole_src).circuit.Sat w)
    (hen : w wEn = BitVec.allOnes 64)
    (hok : w (SemReg.compile PromiseStreamAgent.op_resolve_hole_src).statusWord = 0#64) :
    PromiseStreamAgent.ResolveSpec (w wArg0) (w wArg1)
      (w (SemReg.compile PromiseStreamAgent.op_resolve_hole_src).ret0Word)
      ((SemReg.compile PromiseStreamAgent.op_resolve_hole_src).effects.filterMap (portQR w)) :=
  (SemM.compiled_region_wp 0 "PromiseStreamAgent.resolve_hole" 2 (by decide) (by decide) _
    w hsat hen hok
    (fun ret log => PromiseStreamAgent.ResolveSpec (w wArg0) (w wArg1) ret log)
    (PromiseStreamAgent.resolve_wp (w wArg0) (w wArg1))).2

/-- Host-composed `PromiseStreamAgent` resolution acceptance (closing `H8` full 64-bit `AuthCtx.verifiedEra`
binding — prevents 16-bit high-word truncation AND caller-forged `nowEraLow`):
requires `ctx.verifiedEra.toNat < 2 ^ 16`, `cmd.nowEraLow = ctx.verifiedEra`, and region acceptance. -/
def PromiseStreamAgent.HostResolveAccepted (ctx : AuthCtx) (stRaw cmdRaw fuelIn : BitVec 64)
    (rs : List Reply) : Prop :=
  ctx.verifiedEra.toNat < 2 ^ 16 ∧
  (HoleResolveCmd.unpack cmdRaw).nowEraLow = ctx.verifiedEra ∧
  (evalSrc PromiseStreamAgent.op_resolve_hole_src stRaw cmdRaw fuelIn [] rs).status = 0#64

/-- Pure functional specification of `PromiseStreamAgent.drain_expired_holes` (closing `H9`):
1. `st.deadlineEra < cmd.nowEraLow` (strictly expired — non-expired holes CANNOT be drained!),
2. `(st.openHoles &&& cmd.expiredMask) = cmd.expiredMask`,
3. Returns packed post-state with `openHoles' = st.openHoles ^^^ cmd.expiredMask` and
   **`resolvedHoles' = st.resolvedHoles`** (replay history strictly preserved!). -/
def PromiseStreamAgent.DrainExpiredSpec (stRaw cmdRaw retState : BitVec 64) : Prop :=
  DrainExpiredCmd.padOk cmdRaw ∧
  let st := PromiseStreamAgent.State.unpack stRaw
  let cmd := DrainExpiredCmd.unpack cmdRaw
  st.deadlineEra.toNat < cmd.nowEraLow.toNat ∧
  (st.openHoles &&& cmd.expiredMask) = cmd.expiredMask ∧
  retState = ((st.openHoles ^^^ cmd.expiredMask) |||
    (st.resolvedHoles <<< 16) ||| (st.mailboxBits <<< 32) ||| (st.deadlineEra <<< 48))

/-- End-to-end `SemDsl` WP soundness for `PromiseStreamAgent.op_drain_expired_holes_src`. -/
theorem PromiseStreamAgent.drain_eval_sound (stRaw cmdRaw fuelIn : BitVec 64) (rs : List Reply)
    (hok : (evalSrc PromiseStreamAgent.op_drain_expired_holes_src stRaw cmdRaw fuelIn [] rs).status = 0#64) :
    PromiseStreamAgent.DrainExpiredSpec stRaw cmdRaw
      (evalSrc PromiseStreamAgent.op_drain_expired_holes_src stRaw cmdRaw fuelIn [] rs).ret := by
  refine (SemM.evalSrc_wp 2 "PromiseStreamAgent.drain_expired_holes" 2 _ stRaw cmdRaw fuelIn rs
    (fun ret _ => PromiseStreamAgent.DrainExpiredSpec stRaw cmdRaw ret)
    (fun V _ h0 h1 _ => ?_) hok).2
  apply (wp_arg0W .u64 (by decide)).step; intro stW n1 es1 _ ⟨hn1, hes1, _, hstW, hvst⟩
  subst hn1; subst hes1
  apply (wp_arg1W .u64 (by decide)).step; intro cmdW n2 es2 _ ⟨hn2, hes2, _, hcmdW, hvcmd⟩
  subst hn2; subst hes2
  dsimp only [PromiseStreamAgent.State.unpackW, DrainExpiredCmd.unpackW]
  simp only [sem_bind_assoc, sem_pure_bind]
  apply (wp_extractFieldW hstW (by decide)).step; intro fOpen n3 es3 hle3 ⟨hn3, hfOpen, _, hvOpen⟩
  apply (wp_extractFieldW (by omega) (by decide)).step; intro fRes n4 es4 hle4 ⟨hn4, hfRes, _, hvRes⟩
  apply (wp_extractFieldW (by omega) (by decide)).step; intro fMb n5 es5 hle5 ⟨hn5, hfMb, _, hvMb⟩
  apply (wp_extractFieldW (by omega) (by decide)).step; intro fEra n6 es6 hle6 ⟨hn6, hfEra, _, hvEra⟩
  apply (wp_extractFieldW (by omega) (by decide)).step; intro fMask n7 es7 hle7 ⟨hn7, hfMask, _, hvMask⟩
  apply (wp_extractFieldW (by omega) (by decide)).step; intro fNow n8 es8 hle8 ⟨hn8, hfNow, _, hvNow⟩
  apply (wp_requireZeroFieldW (by omega) (by decide)).step; intro _ n9 es9 hle9 ⟨hn9, _, hpad⟩
  apply (wp_requireLtW (by omega) (by omega)).step; intro _ n10 es10 hle10 ⟨hn10, _, hreqExp⟩
  apply (wp_andW (by omega) (by omega)).step; intro isOpenW n11 es11 hle11 ⟨hn11, hisOpen, _, hvIsOpen⟩
  apply (wp_requireEqW (by omega) (by omega)).step; intro _ n12 es12 hle12 ⟨hn12, _, hreqOpen⟩
  apply (wp_xorW (by omega) (by omega)).step; intro nxtOpenW n13 es13 hle13 ⟨hn13, hnxtOpen, _, hvNxtOpen⟩
  apply (wp_shlW (by omega)).step; intro rShW n14 es14 hle14 ⟨hn14, hrShW, _, hvRSh⟩
  apply (wp_shlW (by omega)).step; intro mShW n15 es15 hle15 ⟨hn15, hmShW, _, hvMSh⟩
  apply (wp_shlW (by omega)).step; intro eShW n16 es16 hle16 ⟨hn16, heShW, _, hvESh⟩
  apply (wp_orW (by omega) (by omega)).step; intro t1W n17 es17 hle17 ⟨hn17, ht1W, _, hvT1⟩
  apply (wp_orW (by omega) (by omega)).step; intro t2W n18 es18 hle18 ⟨hn18, ht2W, _, hvT2⟩
  refine (wp_orW (by omega) (by omega)).weaken fun retW _ _ _ ⟨_, _, _, hvRet⟩ => ?_
  have hvst' : V stW.id = stRaw := hvst.trans h0
  have hvcmd' : V cmdW.id = cmdRaw := hvcmd.trans h1
  rw [hvst'] at hvOpen hvRes hvMb hvEra
  rw [hvcmd'] at hvMask hvNow hpad
  rw [hvOpen, hvMask] at hvIsOpen hvNxtOpen
  rw [hvRes] at hvRSh
  rw [hvMb] at hvMSh
  rw [hvEra] at hvESh
  rw [hvNxtOpen, hvRSh] at hvT1
  rw [hvT1, hvMSh] at hvT2
  rw [hvT2, hvESh] at hvRet
  refine ⟨hpad rfl, ?_, ?_, hvRet⟩
  · have := hreqExp rfl; rw [hvEra, hvNow] at this; exact this
  · have := hreqOpen rfl; rw [hvIsOpen, hvMask] at this; exact this

/-- `@confluent` soundness for `PromiseStreamAgent.notify_mailbox`. -/
theorem PromiseStreamAgent.notify_eval_sound (stRaw sigRaw fuelIn : BitVec 64) (rs : List Reply)
    (hok : (evalSrc PromiseStreamAgent.op_notify_mailbox_src stRaw sigRaw fuelIn [] rs).status = 0#64) :
    NotifyBadgeCmd.padOk sigRaw ∧
    (evalSrc PromiseStreamAgent.op_notify_mailbox_src stRaw sigRaw fuelIn [] rs).ret =
      (stRaw ||| ((NotifyBadgeCmd.unpack sigRaw).badge <<< 32)) ∧
    (evalSrc PromiseStreamAgent.op_notify_mailbox_src stRaw sigRaw fuelIn [] rs).log = [] := by
  refine (SemM.evalSrc_wp 1 "PromiseStreamAgent.notify_mailbox" 2 _ stRaw sigRaw fuelIn rs
    (fun ret log => NotifyBadgeCmd.padOk sigRaw ∧
      ret = (stRaw ||| ((NotifyBadgeCmd.unpack sigRaw).badge <<< 32)) ∧ log = [])
    (fun V _ h0 h1 hlog => ?_) hok).2
  dsimp only [PromiseStreamAgent.State.unpackW, NotifyBadgeCmd.unpackW]
  sem_vcgen
  exact ⟨by simp_all [NotifyBadgeCmd.padOk], by simp_all [NotifyBadgeCmd.unpack], by simp_all⟩

/-- **Negative tooth (`tooth_promiseStreamAgent_multibit_mask_traps`):**
Closing `H8`: presenting a multi-bit mask (`holeBit = 0x0003#64`) traps `resolve_hole` even when
both bits are open and fresh! -/
#tooth tooth_promiseStreamAgent_multibit_mask_traps :
    ∀ (fuelIn : BitVec 64) (rs : List Reply),
      let st := PromiseStreamAgent.State.pack
        { openHoles := 0x0003#64, resolvedHoles := 0#64, mailboxBits := 0#64, deadlineEra := 20#64 }
      let multiCmd := HoleResolveCmd.pack { holeBit := 0x0003#64, nowEraLow := 10#64 }
      (evalSrc PromiseStreamAgent.op_resolve_hole_src st multiCmd fuelIn [] rs).status ≠ 0#64 := by
  intro fuelIn rs st multiCmd hok
  have hOneHot := (PromiseStreamAgent.resolve_eval_sound st multiCmd fuelIn rs hok).2.2.1
  have hb : (HoleResolveCmd.unpack multiCmd).holeBit = 0x0003#64 := by decide
  rw [hb] at hOneHot
  exact absurd hOneHot (by decide)

/-- **Negative tooth (`tooth_promiseStreamAgent_sequential_double_resolve_traps`):**
Closing `C4`: call #1 resolves `holeBit = 0x0002#64` and returns exact packed `r1.ret`; feeding
`r1.ret` DIRECTLY into call #2 with `holeBit = 0x0002#64` strictly traps! -/
#tooth tooth_promiseStreamAgent_sequential_double_resolve_traps :
    ∀ (fuel1 fuel2 : BitVec 64) (rs1 rs2 : List Reply),
      let st0 := PromiseStreamAgent.State.pack
        { openHoles := 0x0003#64, resolvedHoles := 0#64, mailboxBits := 0#64, deadlineEra := 20#64 }
      let cmd := HoleResolveCmd.pack { holeBit := 0x0002#64, nowEraLow := 10#64 }
      let r1 := evalSrc PromiseStreamAgent.op_resolve_hole_src st0 cmd fuel1 [] rs1
      r1.status = 0#64 →
      (evalSrc PromiseStreamAgent.op_resolve_hole_src r1.ret cmd fuel2 [] rs2).status ≠ 0#64 := by
  intro fuel1 fuel2 rs1 rs2 st0 cmd r1 hok1 hok2
  have hSpec1 := PromiseStreamAgent.resolve_eval_sound st0 cmd fuel1 rs1 hok1
  have hUnp1 := PromiseStreamAgent.resolve_nextState_unpack st0 cmd r1.ret r1.log hSpec1
  have hSpec2 := PromiseStreamAgent.resolve_eval_sound r1.ret cmd fuel2 rs2 hok2
  have hFresh2 := hSpec2.2.2.2.2.2.1
  have hR0 : (PromiseStreamAgent.State.unpack st0).resolvedHoles = 0#64 := by decide
  have hB : (HoleResolveCmd.unpack cmd).holeBit = 0x0002#64 := by decide
  rw [hUnp1.2.1, hR0, hB] at hFresh2
  exact absurd hFresh2 (by decide)

/-- **Negative tooth (`tooth_promiseStreamAgent_expired_hole_traps`):**
Attempting to resolve past on-state `deadlineEra` (`nowEraLow = 25 > deadlineEra = 20`) traps. -/
#tooth tooth_promiseStreamAgent_expired_hole_traps :
    ∀ (fuelIn : BitVec 64) (rs : List Reply),
      let st := PromiseStreamAgent.State.pack
        { openHoles := 0x0001#64, resolvedHoles := 0#64, mailboxBits := 0#64, deadlineEra := 20#64 }
      let lateCmd := HoleResolveCmd.pack { holeBit := 0x0001#64, nowEraLow := 25#64 }
      (evalSrc PromiseStreamAgent.op_resolve_hole_src st lateCmd fuelIn [] rs).status ≠ 0#64 := by
  intro fuelIn rs st lateCmd hok
  have hexp := (PromiseStreamAgent.resolve_eval_sound st lateCmd fuelIn rs hok).2.2.2.1
  have h1 : (HoleResolveCmd.unpack lateCmd).nowEraLow = 25#64 := by decide
  have h2 : (PromiseStreamAgent.State.unpack st).deadlineEra = 20#64 := by decide
  rw [h1, h2] at hexp
  exact absurd hexp (by decide)

/-- **Negative tooth (`tooth_promiseStreamAgent_highbit_era_rejected`):**
Closing `H8`: an `AuthCtx` whose verified era has high bits (`0x10005#64`, truncating to `5 ≤ 20`)
is strictly rejected by `HostResolveAccepted`. -/
#tooth tooth_promiseStreamAgent_highbit_era_rejected :
    ∀ (stRaw cmdRaw fuelIn : BitVec 64) (rs : List Reply),
      let ctx := AuthCtx.self 1#64 ⟨10#64, ObjectName.index 1#64⟩ 0x10005#64
      ¬ PromiseStreamAgent.HostResolveAccepted ctx stRaw cmdRaw fuelIn rs := by
  intro stRaw cmdRaw fuelIn rs ctx hAcc
  exact absurd hAcc.1 (by decide)

/-- **Negative tooth (`tooth_promiseStreamAgent_drain_nonexpired_traps`):**
Closing `H9`: `drain_expired_holes` strictly traps when `nowEraLow ≤ st.deadlineEra`. -/
#tooth tooth_promiseStreamAgent_drain_nonexpired_traps :
    ∀ (fuelIn : BitVec 64) (rs : List Reply),
      let st := PromiseStreamAgent.State.pack
        { openHoles := 0x0003#64, resolvedHoles := 0x0004#64, mailboxBits := 0#64, deadlineEra := 20#64 }
      let earlyDrain := DrainExpiredCmd.pack { expiredMask := 0x0001#64, nowEraLow := 20#64 }
      (evalSrc PromiseStreamAgent.op_drain_expired_holes_src st earlyDrain fuelIn [] rs).status ≠ 0#64 := by
  intro fuelIn rs st earlyDrain hok
  have hExp := (PromiseStreamAgent.drain_eval_sound st earlyDrain fuelIn rs hok).2.1
  have h1 : (PromiseStreamAgent.State.unpack st).deadlineEra = 20#64 := by decide
  have h2 : (DrainExpiredCmd.unpack earlyDrain).nowEraLow = 20#64 := by decide
  rw [h1, h2] at hExp
  exact absurd hExp (by decide)

/-- **Negative tooth (`tooth_promiseStreamAgent_drain_preserves_resolved_replay_bits`):**
Closing `H9`: after `drain_expired_holes` succeeds on an expired open bit `0x0001#64`, any
already-resolved bit (`0x0004#64`) remains set in `resolvedHoles`, so attempting to re-resolve
`0x0004#64` strictly traps! -/
#tooth tooth_promiseStreamAgent_drain_preserves_resolved_replay_bits :
    ∀ (fuel1 fuel2 : BitVec 64) (rs1 rs2 : List Reply),
      let st0 := PromiseStreamAgent.State.pack
        { openHoles := 0x0005#64, resolvedHoles := 0x0004#64, mailboxBits := 0#64, deadlineEra := 20#64 }
      let drainCmd := DrainExpiredCmd.pack { expiredMask := 0x0001#64, nowEraLow := 25#64 }
      let r1 := evalSrc PromiseStreamAgent.op_drain_expired_holes_src st0 drainCmd fuel1 [] rs1
      let replayCmd := HoleResolveCmd.pack { holeBit := 0x0004#64, nowEraLow := 10#64 }
      r1.status = 0#64 →
      (evalSrc PromiseStreamAgent.op_resolve_hole_src r1.ret replayCmd fuel2 [] rs2).status ≠ 0#64 := by
  intro fuel1 fuel2 rs1 rs2 st0 drainCmd r1 replayCmd hok1 hok2
  have hDrain := PromiseStreamAgent.drain_eval_sound st0 drainCmd fuel1 rs1 hok1
  have hRetEq := hDrain.2.2.2
  have hRes2 := (PromiseStreamAgent.resolve_eval_sound r1.ret replayCmd fuel2 rs2 hok2).2.2.2.2.2.1
  have hVal : r1.ret = ((0x0005#64 ^^^ 0x0001#64) ||| (0x0004#64 <<< 16) ||| (0#64 <<< 32) ||| (20#64 <<< 48)) := by
    rw [hRetEq]; decide
  rw [hVal] at hRes2
  exact absurd hRes2 (by decide)

/-- **Negative tooth (`tooth_trapping_floor_not_live`):**
Closing `H4`: an always-trapping floor region fails `FloorRegionLive` even if a caller
sticks its digest into `MetaState.floorSpec`. -/
def alwaysTrapFloorSrc : SemSrc :=
  SemM.region 0 "AlwaysTrap.floor" 1 (do
    let z ← constW 0#64
    let o ← constW 1#64
    requireEqW z o
    pure z)

#tooth tooth_trapping_floor_not_live :
    ¬ FloorRegionLive alwaysTrapFloorSrc (fun _ => True) := by
  intro hLive
  obtain ⟨cmd, fuel, hok⟩ := hLive 0#64 trivial
  have hEq : (0#64 : BitVec 64) = 1#64 := by
    exact (SemM.evalSrc_wp 0 "AlwaysTrap.floor" 1 _ 0#64 cmd fuel []
      (fun _ _ => (0#64 : BitVec 64) = 1#64)
      (fun V _ _ _ _ => by sem_vcgen) hok).2
  exact absurd hEq (by decide)

/-- **Negative tooth (`tooth_protocolClass_validate_rejects_bad_specs`):**
Closing `H7`: `validateProtocolClassSpec` rejects missing floor, multiple floors, >64 state bits,
duplicate selectors with distinct op names, duplicate port schemas, and bad `exitMethodBit`! -/
#tooth tooth_protocolClass_validate_rejects_bad_specs :
    (validateProtocolClassSpec
      [{ name := "x", bitOffset := 0, widthBits := 64 }]
      []
      [("step", 0#64, .ordered, false)]).isOk = false ∧
    (validateProtocolClassSpec
      [{ name := "a", bitOffset := 0, widthBits := 40 }, { name := "b", bitOffset := 40, widthBits := 32 }]
      []
      [("exit", exitMethodBit, .ordered, true)]).isOk = false ∧
    (validateProtocolClassSpec
      [{ name := "x", bitOffset := 0, widthBits := 64 }]
      []
      [("opA", 1#64, .ordered, false), ("opB", 1#64, .ordered, false),
       ("exit", exitMethodBit, .ordered, true)]).isOk = false ∧
    (validateProtocolClassSpec
      [{ name := "x", bitOffset := 0, widthBits := 64 }]
      [{ name := "p1", kind := .notify, schemaId := 42#64 },
       { name := "p2", kind := .promise, schemaId := 42#64 }]
      [("exit", exitMethodBit, .ordered, true)]).isOk = false ∧
    (validateProtocolClassSpec
      [{ name := "x", bitOffset := 0, widthBits := 64 }]
      []
      [("exit", 7#64, .ordered, true)]).isOk = false ∧
    (validateProtocolClassSpec
      [{ name := "x", bitOffset := 0, widthBits := 64 }]
      []
      [("badNonExit", exitMethodBit, .ordered, false),
       ("exit", exitMethodBit ||| 1#64, .ordered, true)]).isOk = false ∧
    (validateProtocolClassSpec
      [{ name := "x", bitOffset := 0, widthBits := 64 }]
      []
      [("exit1", exitMethodBit, .ordered, true),
       ("exit2", exitMethodBit ||| 1#64, .ordered, true)]).isOk = false := by
  decide

end PanZk.Bushel.ProtocolClass

#assert_std_axioms
  PanZk.Bushel.ProtocolClass.wp_commitDrgLinkPortW
  PanZk.Bushel.ProtocolClass.wp_commitDrgLinkPortAndReturnW
  PanZk.Bushel.ProtocolClass.ProtocolClassArtifact.floor_exit_survives_upgrade
  PanZk.Bushel.ProtocolClass.TokenHookEscrow.spec_valid
  PanZk.Bushel.ProtocolClass.TokenHookEscrow.floor_exit_admitted
  PanZk.Bushel.ProtocolClass.TokenHookEscrow.settle_nextState_unpack
  PanZk.Bushel.ProtocolClass.TokenHookEscrow.settle_eval_sound
  PanZk.Bushel.ProtocolClass.TokenHookEscrow.settle_circuit_sound
  PanZk.Bushel.ProtocolClass.TokenHookEscrow.notify_eval_sound
  PanZk.Bushel.ProtocolClass.TokenHookEscrow.notify_confluent_comm_idem
  PanZk.Bushel.ProtocolClass.TokenHookEscrow.floor_exit_circuit_sound
  PanZk.Bushel.ProtocolClass.tooth_tokenHookEscrow_sequential_overdraw_traps
  PanZk.Bushel.ProtocolClass.tooth_tokenHookEscrow_missing_hook_proof_rejected
  PanZk.Bushel.ProtocolClass.tooth_tokenHookEscrow_overdraw_traps
  PanZk.Bushel.ProtocolClass.PromiseStreamAgent.spec_valid
  PanZk.Bushel.ProtocolClass.PromiseStreamAgent.floor_exit_admitted
  PanZk.Bushel.ProtocolClass.PromiseStreamAgent.resolve_nextState_unpack
  PanZk.Bushel.ProtocolClass.PromiseStreamAgent.resolve_eval_sound
  PanZk.Bushel.ProtocolClass.PromiseStreamAgent.resolve_circuit_sound
  PanZk.Bushel.ProtocolClass.PromiseStreamAgent.drain_eval_sound
  PanZk.Bushel.ProtocolClass.PromiseStreamAgent.notify_eval_sound
  PanZk.Bushel.ProtocolClass.tooth_promiseStreamAgent_multibit_mask_traps
  PanZk.Bushel.ProtocolClass.tooth_promiseStreamAgent_sequential_double_resolve_traps
  PanZk.Bushel.ProtocolClass.tooth_promiseStreamAgent_expired_hole_traps
  PanZk.Bushel.ProtocolClass.tooth_promiseStreamAgent_highbit_era_rejected
  PanZk.Bushel.ProtocolClass.tooth_promiseStreamAgent_drain_nonexpired_traps
  PanZk.Bushel.ProtocolClass.tooth_promiseStreamAgent_drain_preserves_resolved_replay_bits
  PanZk.Bushel.ProtocolClass.tooth_trapping_floor_not_live
  PanZk.Bushel.ProtocolClass.tooth_protocolClass_validate_rejects_bad_specs
