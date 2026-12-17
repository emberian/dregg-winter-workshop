import PanZk.Zkvm.GuestRoutes
import PanZk.Zkvm.FpBankPower
import PanZk.Zkvm.SemVmQueryPhase
import PanZk.Zkvm.FpPcsLink
import PanZk.Zkvm.FixedPointSemVmVerifier
import PanZk.Zkvm.FpRaggedSourceRow
import PanZk.Zkvm.SemVmBookDigest

/-! A bound one-claim uniform BinPcs verifier, including the folded bank
word query. The caller supplies a canonical plan and independently binds
the returned digest to the bank derived by the upstream hidden verifier.
This program only checks the opening against that statement. -/

namespace PanZk.Zkvm.FpPcs

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmTranscript PanZk.Zkvm.SemVmQueryPhase
open Dsig.ConcreteSecurity.BinPcsPlan (Row)

set_option autoImplicit false

/-- Split r′ into a few short chunks. Region bankEq verifies every table
entry from the transcript once. The final short table repeats its entries
to keep the layout rectangular. -/
def chunks (fd : FdShape) : Nat := (fd.wv + 7) / 8
def chunkBits (fd : FdShape) : Nat := (fd.wv + chunks fd - 1) / chunks fd
def chunkSize (fd : FdShape) : Nat := 2 ^ chunkBits fd

def bankEq (rid : Nat) (fd : FdShape) : SemSrc :=
    SP.regionC rid "uniform_bank_eq" 1 1 do
  let one ← SP.const 1#64
  let i ← SP.arg0
  let count ← SP.arg1
  let p ← SP.carryIn 0
  for k in List.range (chunks fd) do
    let offset := k * chunkBits fd
    let mut eq ← SP.extConst 1
    for j in List.range (min (chunkBits fd) (fd.wv - offset)) do
      let r ← streamExt one (fd.rp (offset + j))
      eq ← SP.extMul eq (← SP.extLin 1 [(r,0), (← bitE i j,0)])
    let cell ← idx3 (← addC p (6 + 3 * k * chunkSize fd)) i
    SP.trapIf (← valBad one cell eq)
  let i1 ← SP.addK i 1#64
  SP.callNext (← SP.ltu i1 count) (← SP.const (BitVec.ofNat 64 rid)) i1 count [p]

/-- Merge weights whose remaining table keys coincide. With a pad aligned
to two columns, limbs 1 and 3 share a column pair with their left or
right neighbour according to the starting parity. With four-column
alignment the same rule then applies to the three surviving pairs.
Even a row rollover preserves these alignments. In characteristic two,
`x + b*x` is the part of x assigned to the left neighbour. -/
private def mergeBankWeights (f0 pad covered : Nat) (terms : List (Nat × Nat)) :
    SP (List (Nat × Nat)) := do
  let mut out := terms
  if pad ≥ 1 && covered ≥ f0 + 1 then
    if let [(i,a), (_,b), (j,c), (_,d), (k,e)] := out then
      let right ← bitE i f0
      let br ← SP.extMul b right
      let dr ← SP.extMul d right
      out := [(i, ← SP.extLin 0 [(a,0),(b,0),(br,0)]),
              (j, ← SP.extLin 0 [(br,0),(c,0),(d,0),(dr,0)]),
              (k, ← SP.extAdd dr e)]
  if pad ≥ 2 && covered ≥ f0 + 2 then
    if let [(i,a), (_,b), (k,c)] := out then
      let br ← SP.extMul b (← bitE i (f0 + 1))
      out := [(i, ← SP.extLin 0 [(a,0),(b,0),(br,0)]), (k, ← SP.extAdd br c)]
  return out

/-- Each data row starts with a reserved pad. ReservedLayout consumes
the remaining words in row order until the logical bank is exhausted.
The committed code index places the row in the low f0 bits. -/
def bankSlot (rid f0 pad : Nat) (fd : FdShape) : SemSrc :=
    SP.regionC rid "uniform_bank_slot" 1 11 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let i ← SP.arg0
  let count ← SP.arg1
  let p ← SP.carryIn 0
  let digest ← (List.range 4).mapM fun j => SP.carryIn (1+j)
  let acc ← SP.extFromWords (← (List.range 5).mapM fun j => SP.carryIn (5+j))
  let mut index ← SP.carryIn 10
  let base ← addC p (6 + 3 * chunks fd * chunkSize fd)
  let words ← arenaWordsDyn one (← SP.add (← SP.shl base 1) (← mul5SP i)) 5
  let coeff ← SP.extFromWords words
  let chunkMask ← SP.const (BitVec.ofNat 64 (chunkSize fd - 1))
  -- The bit above the code index signals rollover. Skip the reserved
  -- columns and increment the low row number with one modular addition.
  let adjust := BitVec.ofNat 64 (2 ^ (pad + f0) + 1) - BitVec.ofNat 64 (2 ^ fd.wv)
  let y : Dsig.BinField.BinExt320 := Dsig.BinField.BinExt320.ofWords 0 1 0 0 0
  let first ← addC p 6
  let mut terms := []
  for limb in List.range 5 do
    let part ← readVal one (← idx3 first (← SP.and chunkMask index))
    terms := terms ++ [(index, ← SP.extScale (y ^ limb) part)]
    let next ← addC index (2 ^ f0)
    index ← SP.mux (← SP.shr next fd.wv.toUInt8) (← SP.addK next adjust) next
  for k in (List.range (chunks fd)).drop 1 do
    terms ← mergeBankWeights f0 pad (k * chunkBits fd) terms
    let table ← addC p (6 + 3 * k * chunkSize fd)
    terms ← terms.mapM fun (index, weight) => do
      let key ← SP.and chunkMask (← SP.shr index (k * chunkBits fd).toUInt8)
      let part ← readVal one (← idx3 table key)
      return (index, ← SP.extMul weight part)
  let weight ← SP.extLin 0 (terms.map fun (_, w) => (w, 0))
  let next ← SP.extAdd acc (← SP.extMul coeff weight)
  let hashed := (← spongeState (digest ++ words) stmtDomain).take 4
  let i1 ← SP.addK i 1#64
  let more ← SP.ltu i1 count
  let last ← SP.isZero more
  SP.trapIf (← SP.and last (← valBad last (← addC p 3) next))
  let out ← SP.callNext more (← SP.const (BitVec.ofNat 64 rid)) i1 count
    ([p] ++ hashed ++ (← SP.extToWords next) ++ [index])
  SP.mux more out (← SP.hashAlloc last (hashed.getD 0 z) (hashed.getD 1 z)
    (hashed.getD 2 z) (hashed.getD 3 z))

/-- The native verifier adds η times the word value at the start and
η times its multilinear weight at the end of the one-claim sumcheck. -/
def bankFin (rid : Nat) (fd : FdShape) (la : AdvLay) : SemSrc :=
    SP.regionC rid "binpcs_sumcheck_end" 1 0 do
  let one ← SP.const 1#64
  let pFC ← SP.arg0
  let sc ← addC pFC la.sig
  let sig ← readVal one sc
  let bank ← addC pFC (la.fe + 3)
  let eta ← streamExt one fd.eta
  let mut c ← SP.extAdd sig (← SP.extMul eta (← readVal one bank))
  for i in List.range fd.wv do
    let c0 ← streamExt one (fd.sc.getD i 0)
    let c2 ← streamExt one (fd.sc.getD i 0 + 5)
    let a ← streamExt one (fd.rp i)
    let c2a ← SP.extMul c2 a
    let s ← SP.extLin 0 [(c, 0), (c2, 0), (c2a, 0)]
    let sa ← SP.extMul s a
    if i < fd.tf then
      let b ← streamExt one (fd.bs.getD i 0)
      let e0 ← streamExt one (fd.terms.getD i 0)
      let e1 ← streamExt one (fd.terms.getD i 0 + 5)
      let e1a ← SP.extMul e1 a
      let e ← SP.extAdd e0 e1a
      let be ← SP.extMul b e
      c ← SP.extLin 0 [(c0, 0), (sa, 0), (be, 0)]
    else
      c ← SP.extAdd c0 sa
  let fc ← addC pFC la.fe
  let fe ← readVal one fc
  let ws ← (List.range fd.K).mapM fun i => do
    let wc ← addC pFC (la.w + 3 * i)
    readVal one wc
  let wsum ← SP.extLin 0 (ws.map fun x => (x, 0))
  let vmle ← readVal one (← addC bank 3)
  let rhs ← SP.extMul fe (← SP.extAdd wsum (← SP.extMul eta vmle))
  let diff ← SP.extAdd c rhs
  let badS ← extNonZero diff
  SP.trapIf badS
  return one

/-- The native Qrom148 schedule reuses a Qrom128 row's folds, but
sets target tag 3 and recomputes the number of queries. -/
def qrom148Words (r : Row) : List (BitVec 64) :=
  let words := (descriptorWordsEnc r .merged).set 4 3
  let digest := Dsig.Emit.turboShake256List (words.flatMap Dsig.Spine.BinPcsVerify.le64) paramsDomain 32
  (Dsig.Spine.BinPcsVerify.chunks 8 digest).map fun c =>
    BitVec.ofNat 64 (Dsig.Spine.BinPcsVerify.leNat c)

def openingBook (r : Row) (p : TxPlan) (pad : Nat) : SemBook :=
  let old := vpBook "uniform_child_opening" r p
  let sts := qpStages r p
  let n := sts.length
  let fs := fcShape r p
  let fd := fdShape r p
  let la : AdvLay := ⟨2 ^ (fs.fv + fs.lir), fd.K⟩
  let bankId := 3 + 2*n + 8
  let f0 := r.folds.headD 0
  let capacity := (2 ^ f0 - 16) * (2 ^ (fd.wv - f0) - 2 ^ pad) / 5
  let entry := txEntrySrc p.lanes.length p.arena p.nq .merged (some (spCell p.arena n))
    fun sp kk ret => do
      let one ← SP.const 1#64
      let z ← SP.const 0#64
      let dc ← qpEntryMerged (qrom148Words r) p.arena sts fs fd r.powBits {} 0 sp kk ret
      let stmt ← readCells one dc 2
      let (_, pFC) ← SP.consRead one (← SP.const (BitVec.ofNat 64 (qpHdr p.arena + 4*n)))
      let bank ← addC pFC (la.fe + 3)
      let header ← readCells one bank 3
      let count := header.getD 5 z
      SP.trapIf (← SP.or (← SP.isZero count) (← SP.ltu (← SP.const (BitVec.ofNat 64 capacity)) count))
      let tag ← SP.const FixedPointSemVmVerifier.fpBankTag
      let initial := (← spongeState ([tag] ++ stmt ++ header) stmtDomain).take 4
      let _ ← SP.callC one (← SP.const (BitVec.ofNat 64 bankId)) z
        (← SP.const (BitVec.ofNat 64 (chunkSize fd))) [bank]
      let start ← SP.const (BitVec.ofNat 64 (2 ^ (pad + f0)))
      SP.callC one (← SP.const (BitVec.ofNat 64 (bankId + 1))) z count
        ([bank] ++ initial ++ List.replicate 5 z ++ [start])
  { old with srcs := entry :: (old.srcs.tail.dropLast ++
    [bankFin (bankId - 1) fd la, bankEq bankId fd, bankSlot (bankId+1) f0 pad fd]) }

/-- Compile one native descriptor. The caller checks the descriptor
digest against the native parameters, including tag and query count. -/
def emit (dest : String) (r : Row) (pad : Nat) (linked : Bool := false) (plansOnly : Bool := false) : IO Unit := do
  let p := txPlan r (.bound .merged) 1
  let sts := qpStages r p
  let name := s!"{dest}/q{r.bitVars}"
  IO.FS.createDirAll dest
  IO.FS.writeBinFile (name ++ ".txplan") (encodeTxPlan p)
  IO.FS.writeBinFile (name ++ ".qpplan") (encodeQpPlan p.arena r.powBits .merged true sts)
  if plansOnly then return
  let book := openingBook r p pad
  let program := if linked then FpPcsLink.linked book (stmtCell p.arena sts.length) else book
  IO.FS.writeBinFile (name ++ ".sembook") (encodeSemBook program)
  IO.println s!"Emitted {name} for {r.queries} queries"

/-- The last 2n mask slots belong exclusively to ClaimBatch. Walk
backwards in the same packed coefficients that the opening hashes.
The last c0 is the common batch scale. The preceding coprocessors still
owe its exact power of λ. No division by ρ or λ is needed. -/
def batchTail (rid : Nat) : SemSrc := SP.regionC rid "fp_batch_tail" 1 6 do
  let one ← SP.const 1#64
  let ptr ← SP.arg0
  let left ← SP.arg1
  let rhoCell ← SP.carryIn 0
  let scale ← SP.extFromWords (← (List.range 5).mapM fun j => SP.carryIn (1+j))
  let rho ← readVal one rhoCell
  let (c0,c2,prev) ← FpBank.batchPadCoefficients scale rho
  let actual ← arenaWordsDyn one ptr 10
  SP.trapIf (← neqWords actual ((← SP.extToWords c0) ++ (← SP.extToWords c2)))
  let more ← SP.ltu one left
  SP.callNext more (← SP.const (BitVec.ofNat 64 rid)) (← SP.subK ptr 10#64)
    (← SP.sub left one) ([← SP.subK rhoCell 3#64] ++ (← SP.extToWords prev))

structure Route where
  parent : Bool
  occurrence : Option Nat
  width : Nat
  start : Nat
  stmt : Nat
  pad : Nat
  fcCell : Nat
  bankOffset : Nat
  coeffOffset : Nat

/-- Multiple public application shapes may share a PCS schedule. Selection
uses the authenticated mask and claim counts. Ambiguous keys are refused. -/
structure Grammar where
  bits : Nat
  queries : Nat
  runs : List FpBank.Run
  deriving Inhabited

def Grammar.masks (g : Grammar) := (g.runs.map FpBank.Run.slots).sum + 2 * g.bits
def Grammar.claims (g : Grammar) := (g.runs.map FpBank.Run.claims).sum

/-- Read the selected program's own pFC and bank header, using exactly
the relocation applied by FpPcsLink. No extra address advice. -/
def checkTail (grammars : List Grammar) (route : Route) (mode : FixedPointSemVmVerifier.LeafMode) (tailId en : Nat)
    (v : FixedPointSemVmVerifier.OpeningView) : SP Unit := do
  let (_, fc) ← SP.consRead en (← addC v.base route.fcCell)
  let bank ← addC (← SP.add v.base fc) route.bankOffset
  let (_, count) ← SP.consRead en (← addC bank 2)
  SP.trapIf (← SP.and en (← orAll [
    ← neqWords [count, v.padBits] [v.masks, ← SP.const (BitVec.ofNat 64 route.pad)],
    ← SP.neZero (← SP.shr count 32), ← SP.ltu count (← SP.shl v.bits 1)]))
  let coeff ← addC bank route.coeffOffset
  let endWord ← SP.add (← SP.shl coeff 1) (← mul5SP count)
  let last ← SP.subK endWord 10#64
  let scale ← arenaWordsDyn en last 5
  let lambdaCell ← idx3 v.rhoCell v.bits
  let lambda ← readVal en lambdaCell
  -- The HOL pair's second position takes a parent route for its own region range; it is a leaf.
  if route.parent && mode != .holPair then
    FpBank.checkParent en v.childCops v.cumCops v.pCops
      v.aUnifOff v.start v.nClaims v.bits count coeff lambda scale
  else
    -- A leaf route selects its grammar by the authenticated mask and claim counts.
    let candidates := grammars.filter (·.bits == route.width)
    unless candidates.isEmpty do
      let mut hits := (← SP.const 0#64)
      for g in candidates do
        let selected ← SP.and en (← SP.and (← SP.eq count (← SP.const (BitVec.ofNat 64 g.masks)))
          (← SP.eq v.nClaims (← SP.const (BitVec.ofNat 64 g.claims))))
        let check := if mode == .parallel then FpBank.checkRegisteredWithTwist else FpBank.checkRegistered
        check g.runs selected v.childCops v.cumCops v.pCops
          v.aUnifOff v.start v.nClaims v.bits count coeff lambda scale
        hits ← SP.add hits selected
      SP.trapIf (← SP.neZero (← SP.xor hits en))
  -- The regions batch has earlier queries, so the batch exponent is positive.
  SP.trapIf (← SP.and en (← SP.xor (← extNonZero lambda)
    (← extNonZero (← SP.extFromWords scale))))
  let _ ← SP.callC en (← SP.const (BitVec.ofNat 64 tailId)) last v.bits
    ([← SP.subK lambdaCell 3#64] ++ scale)
  pure ()

/-- Each child role has its own relocated regions, since the Shift(0)
transcript must start at the first physical lane. With predecessor rows
registered, every sequential child must select exactly one checked route.
The leaf-only control keeps the native predecessor check. -/
def inlineBook (leaf : Row) (parents : List Row) (leafMode : FixedPointSemVmVerifier.LeafMode := .transition)
    (positional : Bool := false) (grammars : List Grammar := []) (extraLeaves : List Row := [])
    (sourceSpecs : List FpRaggedSourceRow.RegionSpec := []) : SemBook := Id.run do
  let parent := FixedPointSemVmVerifier.fixedPointSemVmVerifierBook
  let mut regions := parent.srcs
  let mut plans : List Route := []
  let mut position := 0
  for (isParent, r) in ((leaf :: extraLeaves).map (false, ·) ++ parents.map (true, ·)) do
    let p := txPlan r (.bound .merged) 1
    let start := regions.length
    let pad := Nat.log2 (r.queries + 1) + 1
    -- Each role and width occupies a disjoint region range, entered once.
    let raw := openingBook r p pad
    let child := if positional then GuestRoutes.specialize raw else raw
    let fs := fcShape r p
    let fd := fdShape r p
    let la : AdvLay := ⟨2 ^ (fs.fv + fs.lir), fd.K⟩
    plans := ⟨isParent, (if leafMode == .parallel && !isParent then some position else none),
      r.bitVars, start, stmtCell p.arena r.folds.length, pad,
      qpHdr p.arena + 4 * r.folds.length, la.fe + 3, 6 + 3 * chunks fd * chunkSize fd⟩ :: plans
    regions := regions ++ FpPcsLink.relocate start child
    position := position + 1
  let routes := plans
  let sharedTail := leafMode == .parallel &&
    match routes.find? (fun r => !r.parent) with
    | none => false
    | some shared => (routes.filter (fun r => !r.parent)).all (fun r =>
        r.width == shared.width && r.pad == shared.pad &&
        r.fcCell == shared.fcCell && r.bankOffset == shared.bankOffset &&
        r.coeffOffset == shared.coeffOffset)
  let tailId := regions.length
  let check : FixedPointSemVmVerifier.OpeningCheck := fun v ordinary acc => do
    let base := v.base
    let z ← SP.const 0#64
    let two ← SP.const 2#64
    let leafRole ← if leafMode == .parallel then SP.isZero (← SP.shr v.secondRoute 1) else SP.isZero v.secondRoute
    let parentRole ← if leafMode == .parallel then SP.bit0 (← SP.shr v.secondRoute 1) else SP.bit0 v.secondRoute
    let chain ← SP.bit0 v.mode
    if leafMode == .parallel then
      SP.trapIf chain
    let enabled ← if leafMode == .parallel then
        SP.and (← SP.isZero chain) leafRole
      else if parents.isEmpty && leafMode != .journal then SP.and chain leafRole else pure chain
    -- Validate the relocation before following pFC from its header.
    SP.trapIf (← orAll [← SP.bit0 base, ← SP.neZero (← SP.shr base 32),
      ← SP.and (← SP.isZero enabled) (← SP.neZero base),
      ← SP.and enabled (← SP.ltu base two)])
    let (d0,d1,d2,d3) ← SP.hashRead enabled (← SP.sub base two)
    let mut matched := z
    for route in routes do
      let role := if route.parent then parentRole else leafRole
      let sameWidth ← SP.eq v.bits (← SP.const (BitVec.ofNat 64 route.width))
      let samePosition ← match route.occurrence with
        | none => SP.const (BitVec.allOnes 64)
        | some i => SP.eq v.secondRoute (← SP.const (BitVec.ofNat 64 i))
      let active ← SP.and enabled (← SP.and role (← SP.and sameWidth samePosition))
      if !sharedTail then
        checkTail grammars route leafMode tailId active v
      let _ ← FpPcsLink.checkBound route.start route.stmt active base ordinary (d0,d1,d2,d3)
      matched ← SP.add matched active
    SP.trapIf (← SP.neZero (← SP.xor enabled matched))
    -- Both parallel q22 occurrences have the same bank layout. Check the
    -- selected child's bank once after the exact-one occurrence match.
    if sharedTail then
      if let some route := routes.find? (fun r => !r.parent) then
        checkTail grammars route leafMode tailId enabled v
    let extended ← FixedPointSemVmVerifier.ts12Al (acc.getD 0 z) (acc.getD 1 z)
      (acc.getD 2 z) (acc.getD 3 z) d0 d1 d2 d3
    (List.range 4).mapM fun j => SP.mux enabled (extended.getD j z) (acc.getD j z)
  let sourceId := tailId + 1
  let outerRounds := ((grammars.head?.bind (·.runs[0]?)).bind fun r =>
    FpRaggedSourceRow.outerRoundsOf sourceSpecs r.sends).getD 0
  let sourceRows := if sourceSpecs.isEmpty then [] else
    [FpRaggedSourceRow.sourceRow sourceId
      (grammars.map fun g => ⟨g.masks, g.claims⟩) sourceSpecs outerRounds]
  return { parent with
    name := match leafMode with
      | .upgrade _ => "fixed_point_with_upgrade_opening"
      | .holPair => "fixed_point_with_hol_pair"
      | .journal => "fixed_point_statement_journal"
      | .parallel => "fixed_point_with_parallel_opening"
      | .transition => if parents.isEmpty then "fixed_point_with_leaf_opening" else "fixed_point_with_both_openings"
    srcs := (regions ++ [batchTail tailId] ++ sourceRows).set 3
      (FixedPointSemVmVerifier.fpChildPlanRowWith (some check) leafMode
        (if sourceSpecs.isEmpty then none else some sourceId)) }

/-- Receiver-owned source table written from the registered leaf program.
Each row contains program ordinal, row/segment widths and both six-word
WordSystem oracle IDs. -/
def sourceSpecs (s : String) : Option (List FpRaggedSourceRow.RegionSpec) := do
  let rows ← (s.trimAscii.toString.splitOn "\n").mapM fun row =>
    (row.trimAscii.toString.splitOn " ").mapM String.toNat?
  let [n] :: rest := rows | none
  unless rest.length == n do none
  rest.mapM fun row => do
    let [ordinal, rv, sv, w0, w1, w2, w3, w4, w5,
      c0, c1, c2, c3, c4, c5] := row | none
    some ⟨ordinal, rv, sv, [w0,w1,w2,w3,w4,w5], [c0,c1,c2,c3,c4,c5]⟩

def parseRow (bits queries : String) : IO Row := do
  let some n := bits.toNat? | throw (IO.userError "invalid bit_vars")
  let some q := queries.toNat? | throw (IO.userError "invalid queries")
  unless 20 ≤ n && n ≤ 40 && 0 < q && q ≤ 1024 do
    throw (IO.userError "expected 20..40 bits and 1..1024 queries")
  let some r := shippedRow n .qrom128 | throw (IO.userError "missing base row")
  return {r with queries := q}

def grammar (s : String) : Option Grammar := do
  let rows ← (s.trimAscii.toString.splitOn "\n").mapM fun row =>
    (row.trimAscii.toString.splitOn " ").mapM String.toNat?
  let [bits, queries] :: xs := rows | none
  let runs ← xs.mapM fun row => do
    let [tag, sends, products, claims, checks, header] := row | none
    guard (tag < FixedPointSemVmVerifier.CoprocessorFamily.count &&
      tag != FixedPointSemVmVerifier.CoprocessorFamily.twist.tag && header > 0 && row.all (· < 2^32))
    return (⟨tag,sends,products,claims,checks,header⟩ : FpBank.Run)
  let some first := runs.head? | none
  guard (first.family == FixedPointSemVmVerifier.CoprocessorFamily.raggedSimdWordAnd.tag && runs.length ≥ 2)
  let g : Grammar := ⟨bits,queries,runs⟩
  guard (g.claims > 0 && g.claims < 2^32 && g.masks < 2^32)
  return g

/-- Read the comma-separated grammars a leaf route registers (`-` for none). Each must match
the route's opening row, and no two may share the mask and claim counts that select them. -/
def readGrammars (paths : String) (row : Row) : IO (List Grammar) := do
  if paths == "-" then return []
  let mut gs : List Grammar := []
  for path in paths.splitOn "," do
    let some g := grammar (← IO.FS.readFile path) | throw (IO.userError s!"invalid grammar {path}")
    unless g.bits == row.bitVars && g.queries == row.queries do
      throw (IO.userError s!"grammar {path} does not match the {row.bitVars}-bit schedule")
    if gs.any (fun p => p.masks == g.masks && p.claims == g.claims) then
      throw (IO.userError "ambiguous grammars")
    gs := gs ++ [g]
  return gs

/-- Write a fixed-point book as `fp_with_leaf.sembook` in `dest`, and print its region count and
the digest a receiver pins (`SemVmBookDigest.bookDigest`; `digests.txt`,
`FixedPointRegistration::from_parallel_book`). -/
def writeBook (dest : String) (book : SemBook) : IO Unit := do
  IO.FS.writeBinFile s!"{dest}/fp_with_leaf.sembook" (encodeSemBook book)
  IO.println s!"Emitted {book.name} with {book.srcs.length} regions"
  IO.println s!"semvm_book_digest48={String.join ((SemVmBookDigest.bookDigest book).map SemVmBookDigest.hexByte)}"

def emitJournal (dest : String) (paths schedules : List String) (positional : Bool) : IO Unit := do
  let mut gs : List Grammar := []
  let mut leaves : List Row := []
  let mut parents : List Row := []
  for path in paths do
    let some g := grammar (← IO.FS.readFile path) | throw (IO.userError s!"invalid grammar {path}")
    if gs.any (fun p => p.bits == g.bits && p.masks == g.masks && p.claims == g.claims) then
      throw (IO.userError "ambiguous statement grammar")
    gs := gs ++ [g]
    let r ← parseRow (toString g.bits) (toString g.queries)
    if leaves.any (fun l => l.bitVars == r.bitVars && l.queries != r.queries) then
      throw (IO.userError "different schedules at one width")
    unless leaves.any (fun l => l.bitVars == r.bitVars) do
      leaves := leaves ++ [r]
  for pair in schedules do
    let [bits,q] := pair.splitOn "/" | throw (IO.userError "expected parent bits/queries")
    let r ← parseRow bits q
    if parents.any (fun l => l.bitVars == r.bitVars) ||
        leaves.any (fun l => l.bitVars == r.bitVars && l.queries != r.queries) then
      throw (IO.userError "inconsistent parent schedule")
    parents := parents ++ [r]
  let leaf :: extra := leaves | throw (IO.userError "need a verifier-owned application grammar")
  for r in leaves ++ parents do
    emit dest r (Nat.log2 (r.queries + 1) + 1) false true
  let b := inlineBook leaf parents .journal positional gs extra
  writeBook dest b
  IO.println s!"({gs.length} grammars)"

end PanZk.Zkvm.FpPcs

/-- Emit a book for a native Qrom148 slab at the supplied query count, from the built
`panzk-fp-pcs-emit`. The sequential counter leaf's book:
`--positional --inline DIR 20 190 counter.txt [parentBits/queries ...]`; the HOL pair's and the
reflected upgrade's: `--hol-pair DIR grammar.txt`, `--upgrade DIR grammar.txt`. Each leaf grammar
is the one the verifier's recorder writes for the leaf's proofs (`SemVmProgram::registered_grammar`:
`sem_vm::ordinals::tests::counter_registered_grammar`,
`fixed_point_recursion::hol_pair::grammar`, `fixed_point_recursion::upgrade::produce`).
The Rust harness checks the plan against the concrete opening.
The caller remains responsible for the cryptographic schedule. -/
def main (args : List String) : IO Unit := do
  let positional := args.head? == some "--positional"
  let args := if positional then args.tail else args
  unless !positional || ["--inline", "--hol-pair", "--upgrade", "--journal", "--parallel"].contains (args.headD "") do
    throw (IO.userError "--positional requires a registered opening book")
  if args.head? == some "--journal" then
    let _ :: dest :: paths :: schedules := args | throw (IO.userError "expected --journal dir grammar[,grammar...] [parentBits/queries...]")
    return ← PanZk.Zkvm.FpPcs.emitJournal dest (paths.splitOn ",") schedules positional
  if args.head? == some "--parallel" then
    let [_, dest, bits, queries, grammarPaths, sourcePath] := args
      | throw (IO.userError "expected --parallel directory bits queries grammar[,grammar...] source.txt")
    let row ← PanZk.Zkvm.FpPcs.parseRow bits queries
    let registered ← PanZk.Zkvm.FpPcs.readGrammars grammarPaths row
    PanZk.Zkvm.FpPcs.emit dest row (Nat.log2 (row.queries + 1) + 1) false true
    let some specs := PanZk.Zkvm.FpPcs.sourceSpecs (← IO.FS.readFile sourcePath)
      | throw (IO.userError s!"invalid receiver source table {sourcePath}")
    -- Every registered grammar opens with the regions batch over the table's rows (the entry's,
    -- then each region's), with one count of shared outer rounds.
    let outer := (registered.head?.bind (·.runs[0]?)).bind fun r =>
      PanZk.Zkvm.FpRaggedSourceRow.outerRoundsOf specs r.sends
    unless !specs.isEmpty && outer.isSome &&
        specs.all (fun s => s.wiringId.length == 6 && s.constantsId.length == 6 &&
          (s.wiringId ++ s.constantsId).all (· < 2^64)) &&
        registered.all (fun g =>
          match g.runs[0]? with
          | some r => r.family == 1 && r.products == specs.length &&
              PanZk.Zkvm.FpRaggedSourceRow.outerRoundsOf specs r.sends == outer
          | none => false) do
      throw (IO.userError "q22 source table does not match registered ragged grammar")
    let book := PanZk.Zkvm.FpPcs.inlineBook row [] .parallel positional registered [row] specs
    PanZk.Zkvm.FpPcs.writeBook dest book
    return
  let pair := args.head? == some "--hol-pair"
  if pair || args.head? == some "--upgrade" then
    let [_, dest, grammarPath] := args
      | throw (IO.userError "expected --hol-pair or --upgrade, directory and the leaf grammar")
    let row ← if pair then PanZk.Zkvm.FpPcs.parseRow "27" "187"
      else PanZk.Zkvm.FpPcs.parseRow "31" "186"
    let gs ← PanZk.Zkvm.FpPcs.readGrammars grammarPath row
    PanZk.Zkvm.FpPcs.emit dest row 8 false true
    -- Both HOL proofs use the same parameters, grammar included, and different
    -- Shift(0) origins. UpgradeCode::FLOOR_CODE.pack_cmd(true) is checked in Rust.
    let book := if pair then PanZk.Zkvm.FpPcs.inlineBook row [row] .holPair positional gs
      else PanZk.Zkvm.FpPcs.inlineBook row [] (.upgrade 67174913) positional gs
    PanZk.Zkvm.FpPcs.writeBook dest book
    return
  let linked := args.head? == some "--linked"
  let integrated := args.head? == some "--inline"
  let dest :: bits :: queries :: extra := if linked || integrated then args.tail else args
    | throw (IO.userError "expected [--linked|--inline] directory bits queries [grammar[,grammar...]|- parentBits/queries ...]")
  let row ← PanZk.Zkvm.FpPcs.parseRow bits queries
  -- `--inline` names the leaf's grammars (`-` for none) before the predecessor rows.
  let (gs, extra) ← if integrated then
      match extra with
      | paths :: rest => pure (← PanZk.Zkvm.FpPcs.readGrammars paths row, rest)
      | [] => throw (IO.userError "--inline needs the leaf grammars or -")
    else pure ([], extra)
  unless integrated || extra.isEmpty do
    throw (IO.userError "predecessor rows require --inline")
  let mut parents : List Dsig.ConcreteSecurity.BinPcsPlan.Row := []
  for pair in extra do
    let [b,q] := pair.splitOn "/" | throw (IO.userError "expected parentBits/queries")
    let r ← PanZk.Zkvm.FpPcs.parseRow b q
    if r.bitVars == row.bitVars || parents.any (fun prev => prev.bitVars == r.bitVars) then
      throw (IO.userError "duplicate opening width")
    parents := parents ++ [r]
  for r in row :: parents do
    PanZk.Zkvm.FpPcs.emit dest r (Nat.log2 (r.queries + 1) + 1) linked (integrated && !extra.isEmpty)
  if integrated then
    let book := PanZk.Zkvm.FpPcs.inlineBook row parents .transition positional gs
    PanZk.Zkvm.FpPcs.writeBook dest book
