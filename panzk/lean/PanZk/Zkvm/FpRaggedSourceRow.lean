import PanZk.Zkvm.FixedPointSemVmVerifier

/-! Receiver-selected q22 ragged source checks. Registered region constants
come from the leaf book, not from the prover's appended arena descriptor. -/

namespace PanZk.Zkvm.FpRaggedSourceRow

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmQueryPhase
open PanZk.Zkvm.FixedPointSemVmVerifier
open Dsig.BinField
set_option autoImplicit false

structure RegionSpec where
  programRegion : Nat
  rowVars : Nat
  segmentVars : Nat
  wiringId : List Nat
  constantsId : List Nat
  deriving Inhabited

/-- A registered run grammar as the source row selects it: its mask and claim counts, and the
shared outer rounds of its regions batch (`outerRoundsOf` of its first run's sends). -/
structure Grammar where
  masks : Nat
  claims : Nat
  outerRounds : Nat
  deriving Inhabited

/-- The rounds of the one inner sum-check of a regions batch over `specs`: the
segment variables of the region with the most. -/
def innerRounds (specs : List RegionSpec) : Nat := (specs.map (·.segmentVars)).foldl max 0

/-- The sends of a regions batch that do not depend on its outer rounds: a
region's three finals and its masked segment value, and two a round of the one
inner sum-check. -/
def fixedSends (specs : List RegionSpec) : Nat := 4 * specs.length + 2 * innerRounds specs

/-- The sends of a regions batch over `specs` with `outer` shared rounds
(`RaggedSimdWordAndCo::hidden_shape`): three an outer round, and `fixedSends`. -/
def batchSends (specs : List RegionSpec) (outer : Nat) : Nat := 3 * outer + fixedSends specs

/-- The shared outer rounds of the regions batch a registered grammar's first
run describes, when its sends are `batchSends specs w` for one `w`. -/
def outerRoundsOf (specs : List RegionSpec) (sends : Nat) : Option Nat :=
  let rest := fixedSends specs
  if rest ≤ sends ∧ (sends - rest) % 3 = 0 then some ((sends - rest) / 3) else none

/-- `outerRoundsOf` inverts `batchSends`: a run's sends name its outer rounds. -/
theorem outerRoundsOf_eq_some (specs : List RegionSpec) (sends w : Nat) :
    outerRoundsOf specs sends = some w ↔ sends = batchSends specs w := by
  unfold outerRoundsOf batchSends
  dsimp only
  split
  · rw [Option.some.injEq]; omega
  · constructor
    · intro h; cases h
    · intro h; omega

example : batchSends [⟨3, 4, 11, [], []⟩, ⟨0, 8, 15, [], []⟩] 15 = 45 + 8 + 30 := rfl
example : outerRoundsOf [⟨3, 4, 11, [], []⟩] (batchSends [⟨3, 4, 11, [], []⟩] 10) = some 10 := rfl

private def word (n : Nat) : SP Nat := SP.const (BitVec.ofNat 64 n)

private def drawWords (pSqueezed sq : Nat) : SP (List Nat) := do
  let base ← SP.shl pSqueezed 1
  let offset ← SP.add (← SP.shl sq 2) (← SP.shl sq 1)
  arenaWordsDyn (← word 1) (← SP.add base offset) 6

/-- A draw's locator holds the absolute arena word at which its absorbed
interval ends. Return that end as an offset into the absorbed stream, which
is the coordinate every coprocessor descriptor uses. -/
private def endAt (pAbsorbed pSqueezed sq : Nat) : SP Nat := do
  let draw ← drawWords pSqueezed sq
  SP.sub (← SP.and (draw.getD 5 (← word 0)) (← word 0xffffffff)) pAbsorbed

/-- Address one absorbed `(point,value)` source in a registered matrix
group. The value is deliberately not read here. -/
private def sourcePoint (en pGroups nGroups pAbsorbed groupIdx sourceIdx : Nat)
    (matrixId kindWords : List Nat) (pointLen : Nat) (expectedClaims : Nat) : SP Nat := do
  let one ← word 1; let z ← word 0
  SP.trapIf (← SP.and en (← SP.isZero (← SP.ltu groupIdx nGroups)))
  let groupCell ← SP.add pGroups (← SP.shl groupIdx 1)
  let gw ← readCells en groupCell 2
  let aHead := gw.getD 0 z
  let hdr ← arenaWordsDyn en (← SP.add pAbsorbed aHead) 11
  let kind := hdr.getD 6 z
  let short ← SP.or (← SP.eq kind (← word 2)) (← SP.eq kind (← word 3))
  let long ← SP.or (← SP.eq kind one) (← SP.eq kind (← word 4))
  let kindLen ← SP.mux short one (← SP.mux long (← word 3) (← word 2))
  let nVars ← SP.mux short (hdr.getD 7 z)
    (← SP.mux long (hdr.getD 9 z) (hdr.getD 8 z))
  let kClaims ← SP.mux short (hdr.getD 8 z)
    (← SP.mux long (hdr.getD 10 z) (hdr.getD 9 z))
  let matrixW ← matrixId.mapM word
  let kindW ← kindWords.mapM word
  SP.trapIf (← SP.and en (← orAll [
    ← neqWords (hdr.take 6) matrixW,
    ← neqWords ((hdr.drop 6).take kindWords.length) kindW,
    ← neqWords [nVars, kClaims] [← word pointLen, expectedClaims],
    ← SP.isZero (← SP.ltu sourceIdx kClaims),
    ← SP.neZero (← SP.shr aHead 32)]))
  let stride ← mul5NoMulSP (← SP.addK nVars 1#64)
  let (offset, high) ← SP.mul sourceIdx stride
  SP.trapIf (← SP.and en (← SP.neZero high))
  SP.add (← SP.add pAbsorbed aHead) (← SP.add (← SP.addK kindLen 8#64) offset)

private def countId (specs : List RegionSpec) (mid : List Nat) : Nat :=
  (specs.map fun s =>
    (if s.wiringId == mid then 1 else 0) +
    (if s.constantsId == mid then 1 else 0)).sum

private def expectedSource (idx selectors firstSelectors : Nat)
    (all prior : Nat) : SP Nat := do
  let (own, ownHi) ← SP.mul selectors (← word prior)
  let (before, beforeHi) ← SP.mul firstSelectors (← word all)
  SP.trapIf (← orAll [← SP.neZero ownHi, ← SP.neZero beforeHi])
  SP.add own (← SP.mux (← SP.isZero idx) (← word 0) before)

/-- One leaf-specific row. Its first check binds the newly appended section
and the regions batch's run pointer (the child's first run: the entry's rows,
then each region's, one row of `specs` each); later checks walk every
registered source and every squeeze locator. The child's grammar, selected by
its mask and claim counts, fixes the batch's shared outer rounds; every count
and offset is a function of `specs` and those rounds. -/
def sourceRow (id : Nat) (grammars : List Grammar) (specs : List RegionSpec) : SemSrc :=
    SP.regionC id "fp_ragged_leaf_source" 1 8 do
  let k := specs.length
  let inner := innerRounds specs
  let recordW := 16 + 8 * k
  let maxOuter := (grammars.map (·.outerRounds)).foldl max 0
  let one ← word 1; let z ← word 0
  let idx ← SP.arg0
  let pGroups ← SP.carryIn 0; let nGroups ← SP.carryIn 1
  let pAbsorbed ← SP.carryIn 2; let pSqueezed ← SP.carryIn 3
  let pCops ← SP.carryIn 4; let cumCops ← SP.carryIn 5
  let numMasks ← SP.carryIn 6; let nClaims ← SP.carryIn 7
  -- Exactly one registered grammar matches the child's mask and claim counts (comparisons
  -- yield all-ones masks, so the hits sum to the all-ones word); its outer rounds are `outer`.
  let mut hits := z
  let mut outer := z
  for grammar in grammars do
    let en ← SP.and (← SP.eq numMasks (← word grammar.masks))
      (← SP.eq nClaims (← word grammar.claims))
    hits ← SP.add hits en
    outer ← SP.or outer (← SP.and en (← word grammar.outerRounds))
  SP.trapIf (← SP.neZero (← SP.xor hits (← SP.const (BitVec.allOnes 64))))
  -- `2 + 15 outer + 15 k`, `gammaOff + 10 inner + 10 k`, `batchSends specs outer`.
  let gammaOff ← SP.addK (← SP.sub (← SP.shl outer 4) outer) (BitVec.ofNat 64 (2 + 15 * k))
  let crossOff ← SP.addK gammaOff (BitVec.ofNat 64 (10 * inner + 10 * k))
  let sends ← SP.addK (← SP.add (← SP.shl outer 1) outer) (BitVec.ofNat 64 (batchSends specs 0))
  let (nChildren, _) ← SP.consRead one (← word 4)
  let (nRecursive, _) ← SP.consRead one (← word 6)
  let pLeaf ← SP.add (← SP.shl pGroups 1) (← SP.shl nGroups 2)
  let sectionWords ← arenaWordsDyn one pLeaf 2
  let first ← SP.addK pLeaf 2#64
  let firstHdr ← arenaWordsDyn one first 16
  let second ← SP.add first (firstHdr.getD 15 z)
  let secondHdr ← arenaWordsDyn one second 16
  let ptr ← SP.mux (← SP.isZero idx) first second
  let hdr ← arenaWordsDyn one ptr 16
  let regions := hdr.getD 4 z
  let outerW := hdr.getD 5 z
  let finalRounds := hdr.getD 6 z
  let innerCount := hdr.getD 7 z
  let productCount := hdr.getD 8 z
  let crossCount := hdr.getD 9 z
  let outerSq := hdr.getD 10 z
  let gammaSq := hdr.getD 11 z
  let innerSq := hdr.getD 12 z
  let selectors := hdr.getD 13 z
  let sourceCount := hdr.getD 14 z
  let recordWords := hdr.getD 15 z
  let (sources, sourceHi) ← SP.mul selectors regions
  SP.trapIf (← orAll [
    ← SP.isZero (← SP.ltu idx (← word 2)),
    ← neqWords [nChildren, nRecursive] [← word 2, z],
    ← neqWords [firstHdr.getD 0 z, firstHdr.getD 15 z,
      secondHdr.getD 0 z, secondHdr.getD 15 z, sectionWords.getD 1 z]
      [z, ← word recordW, one, ← word recordW, ← word (2 * recordW)],
    ← SP.neZero (← SP.shr pAbsorbed 32),
    ← SP.neZero (← SP.shr pGroups 32),
    ← SP.neZero (← SP.shr pSqueezed 32),
    ← neqWords [sectionWords.getD 0 z, hdr.getD 0 z, regions, finalRounds,
      outerW, innerCount, productCount, crossCount]
        [← word 2, idx, ← word k, ← word k, outer, ← word inner,
         ← word k, ← word k],
    ← neqWords [recordWords] [← SP.addK (← SP.shl regions 3) 16#64],
    ← SP.isZero regions, ← SP.isZero outerSq, ← SP.neZero sourceHi,
    ← neqWords [gammaSq, innerSq, hdr.getD 3 z]
        [← SP.add outerSq outerW, ← SP.addK gammaSq 1#64,
         ← SP.add innerSq innerCount],
    ← neqWords [sectionWords.getD 1 z]
        [← SP.add (firstHdr.getD 15 z) recordWords],
    ← neqWords [sourceCount] [← SP.shl sources 1]])
  let copCell ← SP.add pCops (← mul5NoMulSP cumCops)
  let cop ← readCells one copCell 5
  SP.trapIf (← neqWords [cop.getD 2 z, cop.getD 3 z, cop.getD 4 z,
      cop.getD 5 z, cop.getD 6 z, cop.getD 7 z,
      productCount, crossCount]
    [one, sends, ← word k,
      hdr.getD 1 z, hdr.getD 2 z, hdr.getD 3 z, regions, regions])
  let gammaEnd ← SP.add (hdr.getD 1 z) gammaOff
  SP.trapIf (← neqWords [hdr.getD 2 z] [← SP.add (hdr.getD 1 z) crossOff])
  let startEnd ← endAt pAbsorbed pSqueezed (← SP.subK outerSq 1#64)
  SP.trapIf (← neqWords [startEnd] [← SP.addK (hdr.getD 1 z) 2#64])
  for i in List.range maxOuter do
    let en ← SP.ltu (← word i) outer
    let got ← endAt pAbsorbed pSqueezed (← SP.addK outerSq (BitVec.ofNat 64 i))
    SP.trapIf (← SP.and en (← neqWords [got] [← SP.addK (hdr.getD 1 z)
      (BitVec.ofNat 64 (2 + 15*(i+1)))]))
  let gammaGot ← endAt pAbsorbed pSqueezed gammaSq
  SP.trapIf (← neqWords [gammaGot] [gammaEnd])
  -- One inner sum-check of all regions: each round's draw follows its two values.
  for i in List.range inner do
    let got ← endAt pAbsorbed pSqueezed (← SP.addK innerSq (BitVec.ofNat 64 i))
    SP.trapIf (← neqWords [got] [← SP.addK gammaEnd
      (BitVec.ofNat 64 (10*(i+1)))])
  let sealGot ← endAt pAbsorbed pSqueezed (hdr.getD 3 z)
  SP.trapIf (← neqWords [sealGot] [← SP.addK (hdr.getD 2 z) (BitVec.ofNat 64 (5 * k))])
  let gammaW := (← drawWords pSqueezed gammaSq).take 5
  let pole ← SP.isZero (← neqWords gammaW [one, z, z, z, z])
  SP.trapIf (← neqWords [selectors] [← SP.mux pole (← word 3) one])
  let mids := (specs.flatMap fun s => [s.wiringId, s.constantsId]).eraseDups
  SP.trapIf (← neqWords [regions, nGroups]
    [← word specs.length, ← word mids.length])
  let firstSelectors := firstHdr.getD 13 z
  let totalSelectors ← SP.add firstSelectors (secondHdr.getD 13 z)
  for (spec, i) in specs.zipIdx do
    let rowPtr ← SP.addK ptr (BitVec.ofNat 64 (16+8*i))
    let rw ← arenaWordsDyn one rowPtr 8
    let wGroup := rw.getD 4 z; let cGroup := rw.getD 5 z
    let wSource := rw.getD 6 z; let cSource := rw.getD 7 z
    SP.trapIf (← neqWords (rw.take 4)
      [← word spec.programRegion, ← word spec.rowVars,
       ← word spec.segmentVars, z])
    let wBase ← expectedSource idx selectors firstSelectors
      (countId specs spec.wiringId) (countId (specs.take i) spec.wiringId)
    let cBase ← expectedSource idx selectors firstSelectors
      (countId specs spec.constantsId) (countId (specs.take i) spec.constantsId)
    let (wTotal, wTotalHi) ← SP.mul totalSelectors (← word (countId specs spec.wiringId))
    let (cTotal, cTotalHi) ← SP.mul totalSelectors (← word (countId specs spec.constantsId))
    SP.trapIf (← orAll [← SP.neZero wTotalHi, ← SP.neZero cTotalHi])
    SP.trapIf (← neqWords [wSource, cSource] [wBase, cBase])
    for j in List.range 3 do
      let en ← SP.ltu (← word j) selectors
      let wPtr ← sourcePoint en pGroups nGroups pAbsorbed wGroup
        (← SP.addK wSource (BitVec.ofNat 64 j)) spec.wiringId
        [4, spec.rowVars, spec.segmentVars - 6]
        (spec.segmentVars + 6 + spec.rowVars + 2) wTotal
      let cPtr ← sourcePoint en pGroups nGroups pAbsorbed cGroup
        (← SP.addK cSource (BitVec.ofNat 64 j)) spec.constantsId
        [5, spec.rowVars]
        (6 + spec.rowVars + 2) cTotal
      -- Every region's inner point is a prefix of the one inner point.
      for k in List.range spec.segmentVars do
        let draw ← drawWords pSqueezed
          (← SP.addK innerSq (BitVec.ofNat 64 k))
        let got ← arenaWordsDyn en
          (← SP.addK wPtr (BitVec.ofNat 64 (5*k))) 5
        SP.trapIf (← SP.and en (← neqWords got (draw.take 5)))
      for k in List.range (6+spec.rowVars) do
        let draw ← drawWords pSqueezed
          (← SP.addK outerSq (BitVec.ofNat 64 k))
        let wGot ← arenaWordsDyn en
          (← SP.addK wPtr (BitVec.ofNat 64 (5*(spec.segmentVars+k)))) 5
        let cGot ← arenaWordsDyn en
          (← SP.addK cPtr (BitVec.ofNat 64 (5*k))) 5
        SP.trapIf (← SP.and en (← orAll [← neqWords wGot (draw.take 5),
          ← neqWords cGot (draw.take 5)]))
      let wSel ← arenaWordsDyn en
        (← SP.addK wPtr (BitVec.ofNat 64 (5*(spec.segmentVars+6+spec.rowVars)))) 10
      let cSel ← arenaWordsDyn en
        (← SP.addK cPtr (BitVec.ofNat 64 (5*(6+spec.rowVars)))) 10
      SP.trapIf (← SP.and en (← neqWords wSel cSel))
      let xW := wSel.take 5; let yW := wSel.drop 5
      let e ← SP.extFromWords gammaW
      let x ← SP.extFromWords xW
      let d ← SP.extAdd (← SP.extConst 1) e
      let onePlusX ← SP.extAdd (← SP.extConst 1) x
      let dx ← SP.extMul d x
      let d1x ← SP.extMul d onePlusX
      let xx ← SP.extMul x x
      let badNonPole ← orAll [← neqWords (← SP.extToWords dx) gammaW,
        ← neqWords (← SP.extToWords d1x) [one,z,z,z,z],
        ← neqWords (← SP.extToWords xx) yW]
      let poleX := if j == 1 then one else z
      let poleY := if j == 2 then one else z
      let badPole ← neqWords wSel [poleX,z,z,z,z,poleY,z,z,z,z]
      SP.trapIf (← SP.and en (← SP.mux pole badPole badNonPole))
  pure z

end PanZk.Zkvm.FpRaggedSourceRow
