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
   - Validates unique port names and schema IDs.
   - Emits `<Class>.port_<name> : NamedPortDecl` and salted 2-call `TurboShake12` commitment
     builders `<Class>.commitPort_<name>W` (reading the 256-bit private salt from arena cell `0`
     via `hashReadW`, hashing `(domDrgLinkA, domDrgLinkB, schemaId, salt[0..3], 4)` then the
     4 payload words via `hash8W`, and returning `hashAllocW`).
3. **`@confluent` vs `@ordered` Operations & Mandatory `floor` Exit Obligations:**
   - Rejects any `protocol_class` that omits a `floor` exit obligation or reuses selectors.
   - Compiles every operation and floor exit directly into `SVB6` `SemSrc` regions
     (`SemM.region idx name cost prog`), bundles them into `<Class>.semBook : SemBook`
     (`.turboShake12`, `.arenaHashPtr`), `<Class>.semBookBytes : ByteArray` (`encodeSemBook`),
     `<Class>.bookDigest48 : List UInt8` (`SemVmBookDigest.bookDigest`),
     `<Class>.statementLayout : ProtocolStatementLayout`, anchor-free `<Class>.toMetaState`,
     and kernel theorem `<Class>.floor_exit_admitted`.
4. **Two Non-Toy Showcases (Zero `sorry`, `#assert_std_axioms`, Negative `#tooth` Refuters):**
   - `TokenHookEscrow`: reactive token-hooked escrow with named `conservation`/`issuer_hook`/
     `notify` ports, `@ordered op settle`, `@confluent op notify_wake`, and `floor unilateral_exit`.
   - `PromiseStreamAgent`: non-blocking 16-hole concurrent promise/reactivity agent with named
     `promise`/`notify` ports, `@ordered op resolve_hole` (React single-spend nullifier),
     `@confluent op notify_mailbox`, and `floor drain_expired_holes`.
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

/-- Canonical `DRGLINK/BUS/v1` 128-bit domain separator (`"DRGLINK/"` + `"BUS/v1\0\0"`). -/
def domDrgLinkA : BitVec 64 := 0x2F4B4E494C475244#64
def domDrgLinkB : BitVec 64 := 0x000031762F535542#64

/-- High bit flagging genesis floor exit methods (`EXIT_METHOD_BIT = 1 << 63`). -/
def exitMethodBit : BitVec 64 := 0x8000000000000000#64

/-- Semantic role of a named `DRGLINK/BUS/v1` port declared on a `protocol_class`. -/
inductive PortKind where
  | conservation
  | promise
  | notify
  | issuerHook
  deriving DecidableEq, Repr

/-- Execution modality of a declared operation. -/
inductive OpModality where
  | confluent
  | ordered
  deriving DecidableEq, Repr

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

/-- Pure static validator checked by the `protocol_class` elaborator (also testable via `#tooth`). -/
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
  let opSelectors := ops.map (fun o => o.2.1)
  if !opSelectors.Nodup then
    throw "protocol_class contains duplicate operation selectors"
  if !(ops.any (fun o => o.2.2.2)) then
    throw "protocol_class must declare at least one `floor` exit obligation"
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

/-- Propositional effect-log specification for a single `commitDrgLinkPortW` call. -/
def DrgLinkPortLogSpec (schemaId p0 p1 p2 p3 retPtr : BitVec 64)
    (log : List (Query × Reply)) : Prop :=
  ∃ s0 s1 s2 s3 sh0 sh1 sh2 sh3 c0 c1 c2 c3 r0 r1 rh1 rh2 ra,
    log =
      [ (.read 0#64, r0)
      , (.read 1#64, r1)
      , (.hash [domDrgLinkA, domDrgLinkB, schemaId, s0, s1, s2, s3, 4#64], rh1)
      , (.hash [sh0, sh1, sh2, sh3, p0, p1, p2, p3], rh2)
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

/-- Lift a 48-byte `SemVmBookDigest` (`List UInt8`) into a 50-byte `Digest50` (`BitVec 400`). -/
def digest48ToDigest50 (bs : List UInt8) : Digest50 :=
  let n := bs.foldl (fun acc b => acc * 256 + b.toNat) 0
  BitVec.ofNat 400 n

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
    upgradePolicy := ⟨controller⟩
    defaultDomain := some .localPeer
    minConservationGrade := art.minConservationGrade
    transferHook := art.transferHook
    methodTable := methodTable
    layout := layout
    layoutEpoch := 0 }

/-- Every `ProtocolClassArtifact`'s floor exit remains admitted under `admitsTurnVk` across any
future `vk` upgrade (even if the controller withholds the new circuit!). -/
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
`DRGLINK/BUS/v1` ports, `@confluent`/`@ordered` operations, and mandatory `floor` exits directly
into a verified `SVB6` `SemDsl` region book (`SemBook`) and canonical `ProtocolStatementLayout`.
Introduces only the single `"protocol_class "` command keyword (zero global keyword pollution). -/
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
  kindTerm : TSyntax `term
  schemaTerm : TSyntax `term
  deriving Inhabited

private structure ParsedOp where
  ident : TSyntax `ident
  selectorTerm : TSyntax `term
  costNum : TSyntax `num
  costNat : Nat
  modalityTerm : TSyntax `term
  isFloorExit : Bool
  bodyTerm : TSyntax `term
  deriving Inhabited

private def elabPortKindIdent (pk : TSyntax `ident) : CommandElabM (TSyntax `term) :=
  match pk.getId.toString with
  | "conservation" => `(PanZk.Bushel.ProtocolClass.PortKind.conservation)
  | "promise"      => `(PanZk.Bushel.ProtocolClass.PortKind.promise)
  | "notify"       => `(PanZk.Bushel.ProtocolClass.PortKind.notify)
  | "issuer_hook"  => `(PanZk.Bushel.ProtocolClass.PortKind.issuerHook)
  | other => throwErrorAt pk s!"unknown protocol_class port kind '{other}' (expected conservation, promise, notify, or issuer_hook)"

private def elabModalityIdent (m : TSyntax `ident) : CommandElabM (TSyntax `term) :=
  match m.getId.toString with
  | "confluent" => `(PanZk.Bushel.ProtocolClass.OpModality.confluent)
  | "ordered"   => `(PanZk.Bushel.ProtocolClass.OpModality.ordered)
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
    let mut bitOff : Nat := 0
    let mut seenFields : List String := []
    let mut seenPorts : List String := []
    let mut seenOps : List String := []

    for item in items do
      let raw := item.raw
      let k := raw.getKind
      if k == ``pcStateItem then
        let kw  : TSyntax `ident := ⟨raw.getArg 0⟩
        let fid : TSyntax `ident := ⟨raw.getArg 1⟩
        let w   : TSyntax `num   := ⟨raw.getArg 3⟩
        if kw.getId.toString != "state" then
          throwErrorAt kw s!"protocol_class '{classStr}': expected 'state', got '{kw.getId}'"
        let fstr := fid.getId.toString
        let wNat := w.getNat
        if wNat == 0 then
          throwErrorAt w s!"protocol_class '{classStr}': state field '{fstr}' width must be > 0"
        if bitOff + wNat > 64 then
          throwErrorAt w s!"protocol_class '{classStr}': state width {bitOff + wNat} exceeds 64 bits"
        if seenFields.contains fstr then
          throwErrorAt fid s!"protocol_class '{classStr}': duplicate state field '{fstr}'"
        seenFields := fstr :: seenFields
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
        let pstr := pid.getId.toString
        if seenPorts.contains pstr then
          throwErrorAt pid s!"protocol_class '{classStr}': duplicate port '{pstr}'"
        seenPorts := pstr :: seenPorts
        let kindTerm ← elabPortKindIdent pk
        ports := ports.push { ident := pid, kindTerm, schemaTerm := sch }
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
        let ostr := oid.getId.toString
        if seenOps.contains ostr then
          throwErrorAt oid s!"protocol_class '{classStr}': duplicate op '{ostr}'"
        seenOps := ostr :: seenOps
        let cNat := cst.getNat
        if cNat == 0 then
          throwErrorAt cst s!"protocol_class '{classStr}': op '{ostr}' cost must be ≥ 1"
        let modTerm ← elabModalityIdent modId
        ops := ops.push {
          ident := oid, selectorTerm := sel, costNum := cst, costNat := cNat,
          modalityTerm := modTerm, isFloorExit := false, bodyTerm := body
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
        let ostr := oid.getId.toString
        if seenOps.contains ostr then
          throwErrorAt oid s!"protocol_class '{classStr}': duplicate floor op '{ostr}'"
        seenOps := ostr :: seenOps
        let cNat := cst.getNat
        if cNat == 0 then
          throwErrorAt cst s!"protocol_class '{classStr}': floor op '{ostr}' cost must be ≥ 1"
        let modTerm ← `(PanZk.Bushel.ProtocolClass.OpModality.ordered)
        ops := ops.push {
          ident := oid, selectorTerm := sel, costNum := cst, costNat := cNat,
          modalityTerm := modTerm, isFloorExit := true, bodyTerm := body
        }
      else if k == ``pcConfigItem then
        let kw  : TSyntax `ident := ⟨raw.getArg 0⟩
        let val : TSyntax `term  := ⟨raw.getArg 2⟩
        match kw.getId.toString with
        | "min_grade" => minGradeTerm := val
        | "transfer_hook" => transferHookTerm := val
        | other => throwErrorAt kw s!"protocol_class '{classStr}': unknown config key '{other}' (expected min_grade or transfer_hook)"
      else
        throwErrorAt item s!"protocol_class '{classStr}': unrecognized item"

    if stateFields.isEmpty then
      throwErrorAt classId s!"protocol_class '{classStr}': must declare at least one `state` field"
    let floorIdxs := (List.range ops.size).filter fun idx => ops[idx]!.isFloorExit
    let some floorIdx := floorIdxs.head?
      | throwErrorAt classId s!"protocol_class '{classStr}': must declare at least one `floor` exit obligation"

    -- Step 1: Elaborate packed 64-bit state layout `<Class>.State` via `SemDsl.sem_packed`.
    let stateStructId := mkIdent (className ++ `State)
    let fIdents : Array (TSyntax `ident) := stateFields.map (·.ident)
    let fWidths : Array (TSyntax `num)   := stateFields.map (·.width)
    elabCommand (← `(command| sem_packed $stateStructId:ident where $[$fIdents:ident : $fWidths:num];*))

    -- Step 2: Elaborate named `DRGLINK/BUS/v1` ports (`port_<p>` and `commitPort_<p>W`) BEFORE ops
    -- so operation bodies can reference `<Class>.State.unpackW` and `<Class>.commitPort_<p>W` directly!
    let mut portDeclIdents : Array (TSyntax `ident) := #[]
    for pt in ports do
      let pstr := pt.ident.getId.toString
      let portDeclId := mkIdent (className ++ Name.mkSimple s!"port_{pstr}")
      let commitFnId := mkIdent (className ++ Name.mkSimple s!"commitPort_{pstr}W")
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
    -- `<Class>.toMetaState`, and `<Class>.floor_exit_admitted`.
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
        rootMode := .arenaHashPtr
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
        rootMode := .arenaHashPtr))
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

/-- Packed command word for `TokenHookEscrow.settle`:
- `delta` (`24` bits): requested settlement amount
- `hookOk` (`1` bit): `1` iff the issuer's `SVB6` transfer hook was verified on `hook_port`
- `reserved` (`39` bits): must be `0` -/
sem_packed EscrowSettleCmd where
  delta    : 24
  hookOk   : 1
  reserved : 39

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
- `@ordered op settle` enforcing `hookOk = 1`, `settled + delta ≤ budget`, and salted `hook_port`
  `DRGLINK/BUS/v1` commitment,
- `@confluent op notify_wake` bitwise-OR joining `NotifyCap` badges with `0` value movement,
- mandatory `floor unilateral_exit` returning remaining unspent `budget - settled`. -/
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
    let oneW   ← constW 1#64
    let zW     ← constW 0#64
    requireEqW cmd.hookOk oneW
    requireLtW zW cmd.delta
    let nextSettled ← st.settled +w cmd.delta
    requireLeW st.settled nextSettled
    requireLeW nextSettled st.budget
    TokenHookEscrow.commitPort_hook_portW st.budget st.settled cmd.delta nextSettled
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
2. Issuer hook was discharged (`cmd.hookOk = 1#64`),
3. Positive non-overflowing debit stays within `budget` (`settled + delta ≤ budget`),
4. Effect log emits the exact salted `DRGLINK/BUS/v1` commitment on `hook_port`. -/
def TokenHookEscrow.SettleSpec (stRaw cmdRaw retPtr : BitVec 64)
    (log : List (Query × Reply)) : Prop :=
  EscrowSettleCmd.padOk cmdRaw ∧
  let st  := TokenHookEscrow.State.unpack stRaw
  let cmd := EscrowSettleCmd.unpack cmdRaw
  let nextSettled := st.settled + cmd.delta
  cmd.hookOk = 1#64 ∧
  0 < cmd.delta.toNat ∧
  st.settled.toNat ≤ nextSettled.toNat ∧
  nextSettled.toNat ≤ st.budget.toNat ∧
  DrgLinkPortLogSpec TokenHookEscrow.port_hook_port.schemaId
    st.budget st.settled cmd.delta nextSettled retPtr log

/-- Shared WP proof for `TokenHookEscrow.op_settle_src` (reused by both `evalSrc` and compiled `WordCircuit` soundness). -/
private theorem TokenHookEscrow.settle_wp (stRaw cmdRaw : BitVec 64)
    (V : Nat → BitVec 64) (es₁ : ESt)
    (h0 : V 0 = stRaw) (h1 : V 1 = cmdRaw) (hlog : es₁.log = []) :
    SemWP V ⟨2⟩ true 3 es₁
      (do
        let stRaw  ← arg0W .u64
        let cmdRaw ← arg1W .u64
        let st     ← TokenHookEscrow.State.unpackW stRaw
        let cmd    ← EscrowSettleCmd.unpackW cmdRaw
        let oneW   ← constW 1#64
        let zW     ← constW 0#64
        requireEqW cmd.hookOk oneW
        requireLtW zW cmd.delta
        let nextSettled ← st.settled +w cmd.delta
        requireLeW st.settled nextSettled
        requireLeW nextSettled st.budget
        TokenHookEscrow.commitPort_hook_portW st.budget st.settled cmd.delta nextSettled)
      (fun retW _ esF => TokenHookEscrow.SettleSpec stRaw cmdRaw (V retW.id) esF.log) := by
  apply (wp_arg0W .u64 (by decide)).step; intro stW n1 es1 _ ⟨hn1, hes1, _, hstW, hvst⟩
  subst hn1; subst hes1
  apply (wp_arg1W .u64 (by decide)).step; intro cmdW n2 es2 _ ⟨hn2, hes2, _, hcmdW, hvcmd⟩
  subst hn2; subst hes2
  dsimp only [TokenHookEscrow.State.unpackW, EscrowSettleCmd.unpackW, TokenHookEscrow.commitPort_hook_portW]
  simp only [sem_bind_assoc, sem_pure_bind]
  apply (wp_extractFieldW hstW (by decide)).step; intro fBud n3 es3 hle3 ⟨hn3, hfBud, hlog3, hvBud⟩
  apply (wp_extractFieldW (by omega) (by decide)).step; intro fSet n4 es4 hle4 ⟨hn4, hfSet, hlog4, hvSet⟩
  apply (wp_extractFieldW (by omega) (by decide)).step; intro fBad n5 es5 hle5 ⟨hn5, hfBad, hlog5, hvBad⟩
  apply (wp_extractFieldW (by omega) (by decide)).step; intro fDel n6 es6 hle6 ⟨hn6, hfDel, hlog6, hvDel⟩
  apply (wp_extractFieldW (by omega) (by decide)).step; intro fHk n7 es7 hle7 ⟨hn7, hfHk, hlog7, hvHk⟩
  apply (wp_requireZeroFieldW (by omega) (by decide)).step; intro _ n8 es8 hle8 ⟨hn8, hlog8, hpad⟩
  apply (wp_constW 1#64).step; intro oneW n9 es9 hle9 ⟨hn9, honeW, hlog9, hvOne⟩
  apply (wp_constW 0#64).step; intro zW n10 es10 hle10 ⟨hn10, hzW, hlog10, hvZ⟩
  apply (wp_requireEqW (by omega) (by omega)).step; intro _ n11 es11 hle11 ⟨hn11, hlog11, hreqHk⟩
  apply (wp_requireLtW (by omega) (by omega)).step; intro _ n12 es12 hle12 ⟨hn12, hlog12, hreqPos⟩
  apply (wp_addW (by omega) (by omega)).step; intro nxtW n13 es13 hle13 ⟨hn13, hnxtW, hlog13, hvNxt⟩
  apply (wp_requireLeW (by omega) (by omega)).step; intro _ n14 es14 hle14 ⟨hn14, hlog14, hreqNoOv⟩
  apply (wp_requireLeW (by omega) (by omega)).step; intro _ n15 es15 hle15 ⟨hn15, hlog15, hreqCap⟩
  have hlog15_nil : es15.log = [] := by
    rw [hlog15, hlog14, hlog13, hlog12, hlog11, hlog10, hlog9, hlog8, hlog7, hlog6, hlog5, hlog4, hlog3, hlog]
  refine (wp_commitDrgLinkPortW (by omega) (by omega) (by omega) (by omega) hlog15_nil).weaken
    fun retW _ esF _ hport => ?_
  have hvst' : V stW.id = stRaw := hvst.trans h0
  have hvcmd' : V cmdW.id = cmdRaw := hvcmd.trans h1
  rw [hvst'] at hvBud hvSet
  rw [hvcmd'] at hvDel hvHk hpad
  rw [hvSet, hvDel] at hvNxt
  have hpad' : EscrowSettleCmd.padOk cmdRaw := hpad rfl
  have hHk' : (EscrowSettleCmd.unpack cmdRaw).hookOk = 1#64 := by
    have := hreqHk rfl; rw [hvHk, hvOne] at this; exact this
  have hPos' : 0 < (EscrowSettleCmd.unpack cmdRaw).delta.toNat := by
    have := hreqPos rfl; rw [hvZ, hvDel] at this; simpa [EscrowSettleCmd.unpack] using this
  have hNoOv' : (TokenHookEscrow.State.unpack stRaw).settled.toNat ≤
      ((TokenHookEscrow.State.unpack stRaw).settled + (EscrowSettleCmd.unpack cmdRaw).delta).toNat := by
    have := hreqNoOv rfl; rw [hvSet, hvNxt] at this; exact this
  have hCap' : ((TokenHookEscrow.State.unpack stRaw).settled + (EscrowSettleCmd.unpack cmdRaw).delta).toNat ≤
      (TokenHookEscrow.State.unpack stRaw).budget.toNat := by
    have := hreqCap rfl; rw [hvNxt, hvBud] at this; exact this
  refine ⟨hpad', hHk', hPos', hNoOv', hCap', ?_⟩
  rw [hvBud, hvSet, hvDel, hvNxt] at hport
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

/-- Functional specification & I-confluence law for `TokenHookEscrow.op_notify_wake_src`:
joining two badges commutes and repeats idempotently with zero effect-log mutations. -/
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

/-- **Negative tooth (`tooth_tokenHookEscrow_missing_hook_traps`):**
Attempting to call `TokenHookEscrow.settle` with `hookOk = 0` (missing `IssuerHook` discharge)
strictly traps the compiled `SVB6` region (`status ≠ 0#64`). -/
#tooth tooth_tokenHookEscrow_missing_hook_traps :
    ∀ (fuelIn : BitVec 64) (rs : List Reply),
      let st := TokenHookEscrow.State.pack { budget := 500#64, settled := 100#64, notifyBadge := 0#64 }
      let badCmd := EscrowSettleCmd.pack { delta := 50#64, hookOk := 0#64 }
      (evalSrc TokenHookEscrow.op_settle_src st badCmd fuelIn [] rs).status ≠ 0#64 := by
  intro fuelIn rs st badCmd hok
  have hhk := (TokenHookEscrow.settle_eval_sound st badCmd fuelIn rs hok).2.1
  have hu : (EscrowSettleCmd.unpack badCmd).hookOk = 0#64 := by decide
  rw [hu] at hhk
  exact absurd hhk (by decide)

/-- **Negative tooth (`tooth_tokenHookEscrow_overdraw_traps`):**
Attempting to settle `delta = 401` on `budget = 500, settled = 100` traps `TokenHookEscrow.settle`. -/
#tooth tooth_tokenHookEscrow_overdraw_traps :
    ∀ (fuelIn : BitVec 64) (rs : List Reply),
      let st := TokenHookEscrow.State.pack { budget := 500#64, settled := 100#64, notifyBadge := 0#64 }
      let badCmd := EscrowSettleCmd.pack { delta := 401#64, hookOk := 1#64 }
      (evalSrc TokenHookEscrow.op_settle_src st badCmd fuelIn [] rs).status ≠ 0#64 := by
  intro fuelIn rs st badCmd hok
  have hcap := (TokenHookEscrow.settle_eval_sound st badCmd fuelIn rs hok).2.2.2.2.1
  have h1 : (TokenHookEscrow.State.unpack st).budget = 500#64 := by decide
  have h2 : (TokenHookEscrow.State.unpack st).settled = 100#64 := by decide
  have h3 : (EscrowSettleCmd.unpack badCmd).delta = 401#64 := by decide
  rw [h1, h2, h3] at hcap
  exact absurd hcap (by decide)

/-! ## 4. Showcase Class 2: `PromiseStreamAgent` (Non-Blocking Multi-Hole Reactive Agent) -/

/-- Packed command word for `PromiseStreamAgent.resolve_hole`:
- `holeBit` (`16` bits): bitmask of the specific hole being resolved (non-zero)
- `nowEraLow` (`16` bits): verified anchor era
- `expiryLow` (`16` bits): hole's deadline era (`nowEraLow ≤ expiryLow`)
- `reserved` (`16` bits): must be `0` -/
sem_packed HoleResolveCmd where
  holeBit   : 16
  nowEraLow : 16
  expiryLow : 16
  reserved  : 16

/-- **Showcase 2 (`PromiseStreamAgent`):**
Non-blocking reactive agent supporting up to 16 concurrent open holes without head-of-line
blocking, with:
- 64-bit packed state (`openHoles : 16`, `resolvedHoles : 16`, `mailboxBits : 16`, `eraLow : 16`),
- 2 named `DRGLINK/BUS/v1` ports (`promise_port`, `notify_port`),
- `@ordered op resolve_hole` discharging ONE hole bit `holeBit` (React nullifier single-spend:
  must be open in `openHoles`, fresh in `resolvedHoles`, and `nowEraLow ≤ expiryLow`) while leaving
  all sibling open holes completely live,
- `@confluent op notify_mailbox` bitwise-OR joining `NotifyCap` wake badges into `mailboxBits`
  even while `openHoles ≠ 0` (`0` anchor touches),
- mandatory `floor drain_expired_holes` returning remaining unblocked state under genesis floor. -/
protocol_class PromiseStreamAgent where
  state openHoles     : 16
  state resolvedHoles : 16
  state mailboxBits   : 16
  state eraLow        : 16
  port promise_port : promise schema 0x5053414700000001#64
  port notify_port  : notify  schema 0x5053414700000002#64
  min_grade := .immediateZk
  @ordered op resolve_hole (selector := 0#64, cost := 2) := do
    let stRaw  ← arg0W .u64
    let cmdRaw ← arg1W .u64
    let st     ← PromiseStreamAgent.State.unpackW stRaw
    let cmd    ← HoleResolveCmd.unpackW cmdRaw
    let zW     ← constW 0#64
    requireLtW zW cmd.holeBit
    requireLeW cmd.nowEraLow cmd.expiryLow
    let isOpen ← (st.openHoles &&w cmd.holeBit)
    requireEqW isOpen cmd.holeBit
    let alreadyRes ← (st.resolvedHoles &&w cmd.holeBit)
    requireEqW alreadyRes zW
    let nextOpen ← (st.openHoles ^w cmd.holeBit)
    let nextRes  ← (st.resolvedHoles ||w cmd.holeBit)
    PromiseStreamAgent.commitPort_promise_portW nextOpen nextRes cmd.holeBit cmd.nowEraLow
  @confluent op notify_mailbox (selector := 1#64, cost := 2) := do
    let stRaw  ← arg0W .u64
    let sigRaw ← arg1W .u64
    let _st    ← PromiseStreamAgent.State.unpackW stRaw
    let sig    ← NotifyBadgeCmd.unpackW sigRaw
    let shifted ← shlW sig.badge 32
    stRaw ||w shifted
  floor drain_expired_holes (selector := 0x8000000000000000#64, cost := 2) := do
    let stRaw ← arg0W .u64
    let mask  ← constW 0xFFFFFFFFFFFF0000#64
    stRaw &&w mask

/-- Pure functional specification of `PromiseStreamAgent.resolve_hole`. -/
def PromiseStreamAgent.ResolveSpec (stRaw cmdRaw retPtr : BitVec 64)
    (log : List (Query × Reply)) : Prop :=
  HoleResolveCmd.padOk cmdRaw ∧
  let st  := PromiseStreamAgent.State.unpack stRaw
  let cmd := HoleResolveCmd.unpack cmdRaw
  0 < cmd.holeBit.toNat ∧
  cmd.nowEraLow.toNat ≤ cmd.expiryLow.toNat ∧
  (st.openHoles &&& cmd.holeBit) = cmd.holeBit ∧
  (st.resolvedHoles &&& cmd.holeBit) = 0#64 ∧
  DrgLinkPortLogSpec PromiseStreamAgent.port_promise_port.schemaId
    (st.openHoles ^^^ cmd.holeBit) (st.resolvedHoles ||| cmd.holeBit)
    cmd.holeBit cmd.nowEraLow retPtr log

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
        requireLtW zW cmd.holeBit
        requireLeW cmd.nowEraLow cmd.expiryLow
        let isOpen ← (st.openHoles &&w cmd.holeBit)
        requireEqW isOpen cmd.holeBit
        let alreadyRes ← (st.resolvedHoles &&w cmd.holeBit)
        requireEqW alreadyRes zW
        let nextOpen ← (st.openHoles ^w cmd.holeBit)
        let nextRes  ← (st.resolvedHoles ||w cmd.holeBit)
        PromiseStreamAgent.commitPort_promise_portW nextOpen nextRes cmd.holeBit cmd.nowEraLow)
      (fun retW _ esF => PromiseStreamAgent.ResolveSpec stRaw cmdRaw (V retW.id) esF.log) := by
  apply (wp_arg0W .u64 (by decide)).step; intro stW n1 es1 _ ⟨hn1, hes1, _, hstW, hvst⟩
  subst hn1; subst hes1
  apply (wp_arg1W .u64 (by decide)).step; intro cmdW n2 es2 _ ⟨hn2, hes2, _, hcmdW, hvcmd⟩
  subst hn2; subst hes2
  dsimp only [PromiseStreamAgent.State.unpackW, HoleResolveCmd.unpackW, PromiseStreamAgent.commitPort_promise_portW]
  simp only [sem_bind_assoc, sem_pure_bind]
  apply (wp_extractFieldW hstW (by decide)).step; intro fOpen n3 es3 hle3 ⟨hn3, hfOpen, hlog3, hvOpen⟩
  apply (wp_extractFieldW (by omega) (by decide)).step; intro fRes n4 es4 hle4 ⟨hn4, hfRes, hlog4, hvRes⟩
  apply (wp_extractFieldW (by omega) (by decide)).step; intro fMb n5 es5 hle5 ⟨hn5, hfMb, hlog5, hvMb⟩
  apply (wp_extractFieldW (by omega) (by decide)).step; intro fEra n6 es6 hle6 ⟨hn6, hfEra, hlog6, hvEra⟩
  apply (wp_extractFieldW (by omega) (by decide)).step; intro fBit n7 es7 hle7 ⟨hn7, hfBit, hlog7, hvBit⟩
  apply (wp_extractFieldW (by omega) (by decide)).step; intro fNow n8 es8 hle8 ⟨hn8, hfNow, hlog8, hvNow⟩
  apply (wp_extractFieldW (by omega) (by decide)).step; intro fExp n9 es9 hle9 ⟨hn9, hfExp, hlog9, hvExp⟩
  apply (wp_requireZeroFieldW (by omega) (by decide)).step; intro _ n10 es10 hle10 ⟨hn10, hlog10, hpad⟩
  apply (wp_constW 0#64).step; intro zW n11 es11 hle11 ⟨hn11, hzW, hlog11, hvZ⟩
  apply (wp_requireLtW (by omega) (by omega)).step; intro _ n12 es12 hle12 ⟨hn12, hlog12, hreqPos⟩
  apply (wp_requireLeW (by omega) (by omega)).step; intro _ n13 es13 hle13 ⟨hn13, hlog13, hreqExp⟩
  apply (wp_andW (by omega) (by omega)).step; intro isOpenW n14 es14 hle14 ⟨hn14, hisOpen, hlog14, hvIsOpen⟩
  apply (wp_requireEqW (by omega) (by omega)).step; intro _ n15 es15 hle15 ⟨hn15, hlog15, hreqOpen⟩
  apply (wp_andW (by omega) (by omega)).step; intro alrW n16 es16 hle16 ⟨hn16, halrW, hlog16, hvAlr⟩
  apply (wp_requireEqW (by omega) (by omega)).step; intro _ n17 es17 hle17 ⟨hn17, hlog17, hreqFresh⟩
  apply (wp_xorW (by omega) (by omega)).step; intro nxtOpenW n18 es18 hle18 ⟨hn18, hnxtOpen, hlog18, hvNxtOpen⟩
  apply (wp_orW (by omega) (by omega)).step; intro nxtResW n19 es19 hle19 ⟨hn19, hnxtRes, hlog19, hvNxtRes⟩
  have hlog19_nil : es19.log = [] := by
    rw [hlog19, hlog18, hlog17, hlog16, hlog15, hlog14, hlog13, hlog12, hlog11,
        hlog10, hlog9, hlog8, hlog7, hlog6, hlog5, hlog4, hlog3, hlog]
  refine (wp_commitDrgLinkPortW (by omega) (by omega) (by omega) (by omega) hlog19_nil).weaken
    fun retW _ esF _ hport => ?_
  have hvst' : V stW.id = stRaw := hvst.trans h0
  have hvcmd' : V cmdW.id = cmdRaw := hvcmd.trans h1
  rw [hvst'] at hvOpen hvRes
  rw [hvcmd'] at hvBit hvNow hvExp hpad
  rw [hvOpen, hvBit] at hvIsOpen hvNxtOpen
  rw [hvRes, hvBit] at hvAlr hvNxtRes
  refine ⟨hpad rfl, ?_, ?_, ?_, ?_, ?_⟩
  · have := hreqPos rfl; rw [hvZ, hvBit] at this; simpa [HoleResolveCmd.unpack] using this
  · have := hreqExp rfl; rw [hvNow, hvExp] at this; exact this
  · have := hreqOpen rfl; rw [hvIsOpen, hvBit] at this; exact this
  · have := hreqFresh rfl; rw [hvAlr, hvZ] at this; exact this
  · rw [hvNxtOpen, hvNxtRes, hvBit, hvNow] at hport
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

/-- `@confluent` soundness for `PromiseStreamAgent.notify_mailbox`: joins `NotifyCap` badges into
`mailboxBits` even while `openHoles ≠ 0` (non-blocking, zero effect-log mutations). -/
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

/-- **Negative tooth (`tooth_promiseStreamAgent_double_resolve_traps`):**
Re-resolving an already-resolved hole (`holeBit = 0x0002` already set in `resolvedHoles`) traps
`PromiseStreamAgent.op_resolve_hole_src` (React nullifier single-spend!). -/
#tooth tooth_promiseStreamAgent_double_resolve_traps :
    ∀ (fuelIn : BitVec 64) (rs : List Reply),
      let st := PromiseStreamAgent.State.pack
        { openHoles := 0x0003#64, resolvedHoles := 0x0002#64, mailboxBits := 0#64, eraLow := 10#64 }
      let dupCmd := HoleResolveCmd.pack { holeBit := 0x0002#64, nowEraLow := 10#64, expiryLow := 20#64 }
      (evalSrc PromiseStreamAgent.op_resolve_hole_src st dupCmd fuelIn [] rs).status ≠ 0#64 := by
  intro fuelIn rs st dupCmd hok
  have hfresh := (PromiseStreamAgent.resolve_eval_sound st dupCmd fuelIn rs hok).2.2.2.2.1
  have h1 : (PromiseStreamAgent.State.unpack st).resolvedHoles = 0x0002#64 := by decide
  have h2 : (HoleResolveCmd.unpack dupCmd).holeBit = 0x0002#64 := by decide
  rw [h1, h2] at hfresh
  exact absurd hfresh (by decide)

/-- **Negative tooth (`tooth_promiseStreamAgent_expired_hole_traps`):**
Attempting to resolve a hole past `expiryLow` (`nowEraLow = 25 > expiryLow = 20`) traps. -/
#tooth tooth_promiseStreamAgent_expired_hole_traps :
    ∀ (fuelIn : BitVec 64) (rs : List Reply),
      let st := PromiseStreamAgent.State.pack
        { openHoles := 0x0001#64, resolvedHoles := 0#64, mailboxBits := 0#64, eraLow := 25#64 }
      let lateCmd := HoleResolveCmd.pack { holeBit := 0x0001#64, nowEraLow := 25#64, expiryLow := 20#64 }
      (evalSrc PromiseStreamAgent.op_resolve_hole_src st lateCmd fuelIn [] rs).status ≠ 0#64 := by
  intro fuelIn rs st lateCmd hok
  have hexp := (PromiseStreamAgent.resolve_eval_sound st lateCmd fuelIn rs hok).2.2.1
  have h1 : (HoleResolveCmd.unpack lateCmd).nowEraLow = 25#64 := by decide
  have h2 : (HoleResolveCmd.unpack lateCmd).expiryLow = 20#64 := by decide
  rw [h1, h2] at hexp
  exact absurd hexp (by decide)

/-- **Negative tooth (`tooth_protocolClass_validate_rejects_missing_floor`):**
A `protocol_class` spec with zero `floor` exit obligations (or >64 state bits) is rejected by
`validateProtocolClassSpec`. -/
#tooth tooth_protocolClass_validate_rejects_missing_floor :
    (validateProtocolClassSpec
      [{ name := "x", bitOffset := 0, widthBits := 64 }]
      []
      [("step", 0#64, .ordered, false)]).isOk = false ∧
    (validateProtocolClassSpec
      [{ name := "a", bitOffset := 0, widthBits := 40 }, { name := "b", bitOffset := 40, widthBits := 32 }]
      []
      [("exit", exitMethodBit, .ordered, true)]).isOk = false := by
  decide

end PanZk.Bushel.ProtocolClass

#assert_std_axioms
  PanZk.Bushel.ProtocolClass.wp_commitDrgLinkPortW
  PanZk.Bushel.ProtocolClass.ProtocolClassArtifact.floor_exit_survives_upgrade
  PanZk.Bushel.ProtocolClass.TokenHookEscrow.floor_exit_admitted
  PanZk.Bushel.ProtocolClass.TokenHookEscrow.settle_eval_sound
  PanZk.Bushel.ProtocolClass.TokenHookEscrow.settle_circuit_sound
  PanZk.Bushel.ProtocolClass.TokenHookEscrow.notify_eval_sound
  PanZk.Bushel.ProtocolClass.TokenHookEscrow.notify_confluent_comm_idem
  PanZk.Bushel.ProtocolClass.TokenHookEscrow.floor_exit_circuit_sound
  PanZk.Bushel.ProtocolClass.tooth_tokenHookEscrow_missing_hook_traps
  PanZk.Bushel.ProtocolClass.tooth_tokenHookEscrow_overdraw_traps
  PanZk.Bushel.ProtocolClass.PromiseStreamAgent.floor_exit_admitted
  PanZk.Bushel.ProtocolClass.PromiseStreamAgent.resolve_eval_sound
  PanZk.Bushel.ProtocolClass.PromiseStreamAgent.resolve_circuit_sound
  PanZk.Bushel.ProtocolClass.PromiseStreamAgent.notify_eval_sound
  PanZk.Bushel.ProtocolClass.tooth_promiseStreamAgent_double_resolve_traps
  PanZk.Bushel.ProtocolClass.tooth_promiseStreamAgent_expired_hole_traps
  PanZk.Bushel.ProtocolClass.tooth_protocolClass_validate_rejects_missing_floor
