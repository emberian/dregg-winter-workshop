-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PolytopeMarginKernel
import PanZk.Zkvm.ScoringDealer
import PanZk.Zkvm.DarkLadderVenue

import PanZk.Zkvm.MosaicVkRegistry
import PanZk.Zkvm.DirectoryEdit
import PanZk.Zkvm.SolanaSquaredBook.ClosedProgram
import PanZk.Zkvm.SolanaSquaredBook.ClosedSound
import PanZk.Zkvm.ProofFission.Program

namespace PanZk.Zkvm.SolanaSquared.Book.Mosaic

open Dsig.Compiler SlabCircuit
open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState

-- A sponsor can provision a particular replacement and payout transaction.
-- Its committed weights fix the saving. The reward is capped at the pot.
section
open SlabDsl

def bountyRows : SlabM Unit := do
  let old ← allocPubWord
  let next ← allocPubWord
  let saved ← allocPubWord
  let reward ← allocPubWord
  let pot ← allocPubWord
  let left ← allocPubWord
  let prize ← allocPubWord
  assertLtW next old
  assertAddNoOverflowW next saved old
  assertAddNoOverflowW left prize pot
  let value ← allocPrivWord
  let hi ← allocPrivWord
  emitMulRow ⟨saved.lin, reward.lin, value.lin, hi.lin⟩
  assertEqConstW hi 0#64
  assertLeW prize value
  let remains ← isNonZeroMaskW left
  assertGatedEqW remains prize value

def bounty : SlabCircuit := SlabM.build bountyRows
end

/-- The order of the four venues in the separate venue book. -/
def venues : List SlabCircuit :=
  [ScoringDealer.marketScoringDealerCircuit.base, DarkLadderVenue.darkLadderCircuit.base,
   PolytopeVault.bandCircuit, bounty]

def circuits : List SlabCircuit := venues ++ [PanZk.Zkvm.ObliviousDirectoryAccount.Seal.circuit, PanZk.Zkvm.ObliviousDirectoryAccount.Edit.circuit]

/-- Use the exact input maps and schedules that the six SLRN files carry. -/
def admitted (i : Nat) (base : SlabCircuit) : Bool :=
  let c : SlabCall.Circuit := ⟨base, []⟩
  let inputs := if i == 0 then ScoringDealer.scoringDealerInputs
    else if i == 1 then DarkLadderVenue.darkLadderInputs
    else if i == 4 then List.range PanZk.Zkvm.ObliviousDirectoryAccount.Seal.inputs
    else if i == 5 then List.range PanZk.Zkvm.ObliviousDirectoryAccount.Edit.inputs
    else List.range 7
  let ds := if i == 0 then ScoringDealer.scoringDealerDefs
    else if i == 1 then DarkLadderVenue.darkLadderDefs else c.schedule inputs
  c.base.allShoutReads.isEmpty &&
    MosaicVk.admitsMosaicRegistration c (fun _ => none) inputs ds
      (MosaicVk.deriveCircuitMosaicDesc c) (MosaicVk.deriveCircuitGbfRoot c)

private abbrev Wire := W .u64

/-- The same shifts as the SLBC decoder, including masked rotates. -/
def linear (w : Nat → Wire) (l : SlabLin) : SemM Wire := do
  let mut a ← constW l.constWord
  for (i, op) in l.terms do
    let v ← if op == .id then pure (w i) else
      emitW .u64 (.shift (w i).id (WordCompile.slabShiftToWord op))
    a ← xorW a v
  pure a

/-- Recheck the witness in the execution. No verifier answer is read from the tape. -/
def rows (c : SlabCircuit) (w : Nat → Wire) : SemM Unit := do
  for r in c.allAndRows do
    requireEqW (← andW (← linear w r.a) (← linear w r.b)) (← linear w r.c)
  for r in c.mulRows do
    let (lo, hi) ← ProofFission.Book.mulW (← linear w r.lhs) (← linear w r.rhs)
    requireEqW lo (← linear w r.lo)
    requireEqW hi (← linear w r.hi)

def constantKey (c : SlabCircuit) : SemM DW := do
  let bytes := MosaicVk.circuitMosaicVk ⟨c, []⟩
  let atByte := fun i => constW (MosaicVkRegistry.packWord64LE ((bytes.drop i).take 8))
  return ⟨← atByte 0, ← atByte 8, ← atByte 16, ← atByte 24⟩

/-- Return the digest checked by the lane, the witness size and its digest projections. -/
def checkLeg (i : Nat) (c : SlabCircuit) (p : Wire) (inst : DW) (zero : Wire) (rotated : Bool) : SemM (DW × Nat × (Nat → DW)) := do
  let one ← constW 1#64
  let limit ← constW 0x4000000000000000#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  let fixed ← cellsM p 20
  let x := fun j => fixed.getD j zero
  let d := fun j => (⟨x j, x (j+1), x (j+2), x (j+3)⟩ : DW)
  let tx := d 0
  let com := d 8
  let cash := x 12
  let asset := x 13
  let amount := x 14
  let before := d 16
  let vk := d 20
  if i == 4 || i == 5 then
    -- Pin the ordered pair in the verifier, never from the private tape.
    let tag ← constW PanZk.Zkvm.ObliviousDirectoryAccount.Edit.tagWord
    let sealKey ← constantKey PanZk.Zkvm.ObliviousDirectoryAccount.Seal.circuit
    let editKey ← constantKey PanZk.Zkvm.ObliviousDirectoryAccount.Edit.circuit
    sameD vk (← PanZk.Zkvm.ObliviousDirectoryAccount.Edit.programKey hashD ⟨tag, zero, zero, zero⟩ sealKey editKey)
  else
    sameD vk (← constantKey c)
  let n := (c.numWords + 3) / 4 * 2
  let values := (← cellsM (← addKW p 20#64) n).toArray
  let w := fun j => values[j]?.getD zero
  let dg := fun j => (⟨w j, w (j+1), w (j+2), w (j+3)⟩ : DW)
  rows c w
  if i == 0 then
    -- One traded claim (column zero), two unchanged inventories.
    let terms ← chainM z [dg 8, dg 31, dg 35, ⟨w 39, asset, zero, zero⟩]
    sameD before (← hashD terms (dg 0))
    sameD com (← hashD terms (dg 4))
    requireLtW zero asset
    for j in [15, 20, 17, 22] do requireLtW (w j) limit
    requireEqW cash (← subW (w 20) (w 15))
    requireEqW amount (← subW (w 22) (w 17))
    requireEqW (w 18) (w 23)
    requireEqW (w 19) (w 24)
  else if i == 1 then
    -- One token per lot. The book commitment and clamp are immutable.
    let terms ← hashD (dg 0) ⟨asset, w 8, w 9, zero⟩
    requireLtW zero asset
    requireLeW (x 28) (← constW 4#64)
    requireLtW (x 29) limit
    requireLtW (w 6) limit
    let mut prior := zero
    for j in [0:4] do
      let take ← ltW (← constW (BitVec.ofNat 64 j)) (x 28)
      let next ← addW prior (← muxW take (w (10+j)) zero)
      requireLeW prior next
      prior := next
    requireEqW prior (x 29)
    sameD before (← hashD terms ⟨x 28, x 29, zero, zero⟩)
    sameD com (← hashD terms ⟨w 4, w 6, zero, zero⟩)
    requireEqW cash (← subW (w 6) (x 29))
    requireEqW amount (← subW (x 28) (w 4))
  else
    requireEqW amount zero
    requireEqW asset zero
    if i == 4 then
      -- DirectorySeal checks both three-block hashes and the drained queue.
      requireEqW cash zero
      requireEqW (x 25) (w 1)
      sameD before (dg 1006)
      sameD com (dg 1331)
    else if i == 5 then
      requireEqW cash zero
      requireEqW (x 25) (w 2)
      sameD before (dg PanZk.Zkvm.ObliviousDirectoryAccount.Edit.prior)
      sameD com (dg PanZk.Zkvm.ObliviousDirectoryAccount.Edit.next)
      let tag ← constW PanZk.Zkvm.ObliviousDirectoryAccount.Edit.tagWord
      let salt ← hashD (dg 16) ⟨tag, x 24, w 0, x 25⟩
      sameD tx (← hashD (← hashD z (← hashD salt z)) (d 4))
    else if i == 2 then
      -- Initial posting against a previously registered four-band sale.
      requireEqW (x 24) zero
      requireLtW (w 0) limit
      requireEqW cash (w 0)
      sameD before (dg 307)
      sameD com (← hashD before ⟨w 0, one, zero, zero⟩)
    else
      -- The approved old and new kernels, their weights, the pot and the
      -- exact transaction that pays the finder are fixed before the move.
      -- The transaction names the account. Its owner can provision the
      -- commitment at an existing address and rotate into the venue key.
      if rotated then
        let mask ← constW (BitVec.ofNat 64 (2 ^ keyDepth - 1))
        requireEqW (← andW (x 24) mask) zero
      else
        requireEqW (x 24) zero
      requireLtW (w 4) limit
      requireEqW cash (← subW zero (w 6))
      sameD tx (d 36)
      sameD before (← chainM z [d 28, d 32, tx, ⟨w 0, w 1, w 3, w 4⟩])
      sameD com (← hashD (d 32) ⟨w 1, w 5, zero, zero⟩)
  let y ← chainM z [tx, d 4, com, ⟨cash, asset, amount, zero⟩, before, vk, inst, ⟨one, x 24, x 25, zero⟩]
  return (y, n, dg)

private def lane (i : Nat) (c : SlabCircuit) : SemM Wire := do
  let p ← arg0W
  let inst := dwAt 13
  let zero ← constW 0#64
  let (y, n, dg) ← checkLeg i c p inst zero false
  let acc ← hashD (dwAt 2) y
  let q ← addKW p (BitVec.ofNat 64 (20 + n))
  let tail ← nextM q acc (dwAt 6) (⟨10⟩, ⟨11⟩, ⟨12⟩) inst
  if i == 5 then
    -- The receiver opens exactly this row of reads against the directory,
    -- authenticates its certificate, and recomputes the exact leg.
    let z : DW := ⟨zero, zero, zero, zero⟩
    let reads ← chainM z [dg 0, dg 4, dg 8, dg 12, dg 16]
    let pending ← hashD (← readD tail) (← hashD y reads)
    apartM pending z
    return (← allocD pending).fromHashPtr
  else
    pure tail

-- The ordinary lanes tail-call the next claim. Only edits contribute
-- to the returned hash. A seal or a venue-only batch still leaves zero.
private def finishMosaic : SemM Wire := do
  let zero ← endProg
  return (← allocD ⟨zero, zero, zero, zero⟩).fromHashPtr

-- Same ABI as closeProg, but preserve the digest returned by the lanes.
private def closeMosaic : SemM (W .u64) := do
  let pre : DW := dwAt 2
  let inst : DW := dwAt 6
  let zero ← constW 0#64
  let k ← constW (BitVec.ofNat 64 rEntry)
  let r ← callW k zero zero (pre.wires ++ inst.wires)
  let (root, l) ← consReadW r.toConsPtr
  let (acts, l₁) ← consReadW l.toConsPtr
  let (a, l₂) ← consReadW l₁.toConsPtr
  let (b, l₃) ← consReadW l₂.toConsPtr
  let (c, l₄) ← consReadW l₃.toConsPtr
  let (d, l₅) ← consReadW l₄.toConsPtr
  let nine ← constW 9#64
  let (tape, names) ← consReadW nine.toConsPtr
  let here ← hereM names inst zero
  let pending ← nextM tape ⟨zero, zero, zero, zero⟩ ⟨a, b, c, d⟩ here inst
  let rest ← readD pending
  let s4 ← consAllocW rest.d l₅
  let s3 ← consAllocW rest.c s4.fromConsPtr
  let s2 ← consAllocW rest.b s3.fromConsPtr
  let s1 ← consAllocW rest.a s2.fromConsPtr
  let s0 ← consAllocW acts s1.fromConsPtr
  let ret ← consAllocW root s0.fromConsPtr
  pure ret.fromConsPtr

def stateBook : ByteArray :=
  let extra := circuits.zipIdx.map fun (c,i) =>
    SemM.regionC (rProg + programs.length + i) s!"ssq_mosaic_{i}" 1 15 (lane i c)
  let entry := SemM.regionC 0 "ssq_close_mosaic" 1 8 closeMosaic
  let finish := SemM.regionC rEnd "ssq_finish_mosaic" 1 15 finishMosaic
  let srcs := entry :: (stepSrcs ++ [openSrc, finish, sentSrc, paidSrc, consentSrc, floorSrc,
    legClaimSrc, agreedSrc, memberSrc] ++ progSrcs ++ extra)
  encodeStateBook { closedStepBook with name := "solana_squared_mosaic_step_v2", srcs } stepAbi

/-! A proof-settled node has no Solana program configuration to open. It gets the instance
directly from the vault. Walk the step's claims once in order, hashing all into the first
accumulator and only the claims left to the vault into the second. The directory's two
relations are deliberately absent. -/

/-- The regions of this book after the step's entry (`rEntry`): the next ends the walk, then one keeps a claim, one takes one, and the venues are from `rEntry + 4` on. -/
def visit (p : Wire) (all target left inst : DW) : SemM Wire := do
  let tag ← consReadW p.toConsPtr
  requireLtW (← constW (BitVec.ofNat 64 rEntry)) tag.1
  let q ← addKW p 2#64
  callW tag.1 q q (all.wires ++ target.wires ++ left.wires ++ inst.wires)

def finish : SemM Wire := do
  sameD (dwAt 2) (dwAt 6)
  return (← allocD (dwAt 10)).fromHashPtr

def keep : SemM Wire := do
  let p ← arg0W
  let y ← readD p
  let a ← hashD (dwAt 2) y
  let b ← hashD (dwAt 10) y
  visit (← addKW p 2#64) a (dwAt 6) b (dwAt 14)

def discharge : SemM Wire := do
  let p ← arg0W
  let y ← readD p
  let data ← consReadW (← addKW p 2#64).toConsPtr
  requireLtW (← constW (BitVec.ofNat 64 (rEntry + 3))) data.1
  let q ← addKW p 4#64
  let _ ← callW data.1 q q ((dwAt 14).wires ++ y.wires)
  let a ← hashD (dwAt 2) y
  visit (← addW q data.2) a (dwAt 6) (dwAt 10) (dwAt 14)

def venueCheck (i : Nat) (c : SlabCircuit) : SemM Wire := do
  let (digest, _, _) ← checkLeg i c (← arg0W) (dwAt 2) (← constW 0#64) true
  sameD digest (dwAt 6)
  constW 0#64

def venueSrc (i : Nat) (c : SlabCircuit) : SemSrc :=
  SemM.regionC (rEntry + 4 + i) s!"ssq_venue_{i}" 1 8 (venueCheck i c)

def venueSrcs := venues.zipIdx.map fun x => venueSrc x.2 x.1

def closeVenues : SemM Wire := do
  let pre := dwAt 2
  let inst := dwAt 6
  let zero ← constW 0#64
  let k ← constW (BitVec.ofNat 64 rEntry)
  let r ← callW k zero zero (pre.wires ++ inst.wires)
  let (root, l) ← consReadW r.toConsPtr
  let (acts, l₁) ← consReadW l.toConsPtr
  let (a, l₂) ← consReadW l₁.toConsPtr
  let (b, l₃) ← consReadW l₂.toConsPtr
  let (c, l₄) ← consReadW l₃.toConsPtr
  let (d, l₅) ← consReadW l₄.toConsPtr
  let nine ← constW 9#64
  let (tape, _) ← consReadW nine.toConsPtr
  let z : DW := ⟨zero, zero, zero, zero⟩
  let pending ← visit tape z ⟨a, b, c, d⟩ z inst
  let rest ← readD pending
  let s4 ← consAllocW rest.d l₅
  let s3 ← consAllocW rest.c s4.fromConsPtr
  let s2 ← consAllocW rest.b s3.fromConsPtr
  let s1 ← consAllocW rest.a s2.fromConsPtr
  let s0 ← consAllocW acts s1.fromConsPtr
  let ret ← consAllocW root s0.fromConsPtr
  pure ret.fromConsPtr

def nodeEntry := SemM.regionC 0 "ssq_close_venues" 1 8 closeVenues
def nodeFinish := SemM.regionC (rEntry + 1) "ssq_venues_done" 1 16 finish
def nodeKeep := SemM.regionC (rEntry + 2) "ssq_venues_keep" 1 16 keep
def nodeTake := SemM.regionC (rEntry + 3) "ssq_venues_take" 1 16 discharge

def nodeBook : SemBook := { solanaSquaredStepBook with
  name := "solana_squared_venues"
  srcs := nodeEntry :: (stepSrcs ++ [openSrc, nodeFinish, nodeKeep, nodeTake] ++ venueSrcs) }

def nodeStateBook := encodeStateBook nodeBook stepAbi

end PanZk.Zkvm.SolanaSquared.Book.Mosaic
