-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.RvCfgWrap

/-!
# A single bound key for an ordered list of programs

Arena words 0..3 are [50, count, 0, 0]. Eight slots follow, each containing
four descriptor words, four argument words and [entry, 0, 0, 0]. Unused
slots must be zero. The child starts at cell 50. Its verified name, entry
and instance must occur together in the live prefix, which has no repeats.

The count is part of the domain block. Every slot, including the canonical
padding, contributes three compressions in order. Shield can use entry 0 and
the raw key while spends and collections use entry 9 and the pool terms.
-/

namespace PanZk.Zkvm.SolanaSquared.BoundSet

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemDsl PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.SolanaSquared.RvCfgWrap (copyOutsM)
open PanZk.Zkvm.TransparentMachine (machineBook)

set_option autoImplicit false

def capacity : Nat := 8
def tag : Word := 0x5353514253455431#64 -- SSQBSET1
def base : Word := BitVec.ofNat 64 (2 + 6 * capacity)

structure Slot where
  shape : Dg
  args : Dg
  region : Word
  deriving DecidableEq, Repr

def padding : Slot := ⟨Dg.zero, Dg.zero, 0#64⟩

def Slot.blocks (x : Slot) : List Dg := [x.shape, x.args, ⟨x.region, 0#64, 0#64, 0#64⟩]

def padded (xs : List Slot) := xs ++ List.replicate (capacity - xs.length) padding

def terms (H : Comp) (xs : List Slot) : Dg :=
  chainFrom H ⟨tag, BitVec.ofNat 64 xs.length, 0#64, 0#64⟩ ((padded xs).flatMap Slot.blocks)

/-- The producer rejects invalid lengths and duplicates, even those unrelated to a call. -/
def register (H : Comp) (xs : List Slot) : Option Dg :=
  if 0 < xs.length ∧ xs.length ≤ capacity ∧ xs.Nodup then some (terms H xs) else none

structure Row where
  shape : DW
  args : DW
  region : W .u64

def Row.blocks (z : W .u64) (x : Row) : List DW := [x.shape, x.args, ⟨x.region, z, z, z⟩]

def blank (z : W .u64) : Row := ⟨⟨z,z,z,z⟩, ⟨z,z,z,z⟩, z⟩

def equalM (x y : Row) : SemM (W .mask) := do
  let a ← eqDM x.shape y.shape
  let b ← eqDM x.args y.args
  let c ← eqW x.region y.region
  let ab ← andW a b
  andW ab c

def rowsM (z : W .u64) (i : Nat) : Nat → SemM (List Row)
  | 0 => pure []
  | k + 1 => do
    let shape ← readD (← constW (BitVec.ofNat 64 (2 + 6*i)))
    let args ← readD (← constW (BitVec.ofNat 64 (4 + 6*i)))
    let e ← readD (← constW (BitVec.ofNat 64 (6 + 6*i)))
    requireEqW e.b z
    requireEqW e.c z
    requireEqW e.d z
    let rest ← rowsM z (i+1) k
    pure (⟨shape, args, e.a⟩ :: rest)

def freshM (live : W .mask) (x : Row) : List Row → SemM Unit
  | [] => pure ()
  | y :: ys => do
    let same ← equalM x y
    trapWhenW (← andW live same)
    freshM live x ys

/-- Check every live slot against its predecessors. An inactive slot never
participates in selection, even for a child whose entire tuple is zero. -/
def scanM (count : W .u64) (wanted pad : Row) (i : Nat) (prev : List Row) : List Row → SemM (W .mask)
  | [] => falseW
  | x :: xs => do
    let live ← ltW (← constW (BitVec.ofNat 64 i)) count
    let empty ← equalM x pad
    requireW (← orW live empty)
    freshM live x prev
    let hit ← equalM wanted x
    let here ← andW live hit
    let rest ← scanM count wanted pad (i+1) (x :: prev) xs
    orW here rest

def bindM (z count : W .u64) (wanted : Row) : SemM Unit := do
  requireLtW z count
  requireLtW count (← constW (BitVec.ofNat 64 (capacity+1)))
  let rows ← rowsM z 0 capacity
  requireW (← scanM count wanted (blank z) 0 [] rows)
  let t ← constW tag
  let key ← chainM ⟨t, count, z, z⟩ (rows.flatMap (Row.blocks z))
  sameD key (dwAt 6)

def entry : SemM (W .u64) := do
  let zero ← constW 0#64
  let fuel ← constW 0x100000000#64
  let hdr ← readD zero
  requireEqW hdr.a (← constW base)
  requireEqW hdr.c zero
  requireEqW hdr.d zero
  let guest ← childM hdr.a
  let shape ← fourM (fun i => wordM guest (0 + i)) 0
  let args ← fourM (fun i => wordM guest (nameWords + i)) instAt
  let region ← wordM guest (nameWords + 0)
  bindM zero hdr.b ⟨shape, args, region⟩
  requireEqW (← wordM guest (nameWords + 1)) zero
  requireEqW (← wordM guest (nameWords + 2)) zero
  requireEqW (← wordM guest (nameWords + 3)) fuel
  requireEqW (← wordM guest (nameWords + 10)) zero
  let pre ← fourM (fun i => wordM guest (nameWords + i)) preAt
  sameD pre (dwAt 2)
  let post ← fourM (fun i => wordM guest (nameWords + i)) settledAt
  let root ← allocD post
  let outs ← copyOutsM guest zero 0 17
  let ret ← consAllocW root.fromHashPtr outs
  pure ret.fromConsPtr

def book : SemBook :=
  { name := "ssq_bound_set_v1"
    hashKind := .turboShake12
    rootMode := .arenaHashPtr
    srcs := machineBook.srcs ++ [SemM.regionC RvCfgWrap.entryId "bound_set" 1 8 entry] }

def bytes : ByteArray := encodeStateBook book ⟨4, 17⟩

-- Pin the complete SVS1 encoding, including both state entries.
open PanZk.Zkvm.SemVmBookDigest in
#guard String.join ((Dsig.Emit.turboShake256List bytes.data.toList bookDomain digestBytes).map hexByte) ==
  "4b5bc80605151cf186985df5516493750064ec8d5ea0381ed4c736d4745d048d5751e4b7a4aa25a9041571fac6dedef8"

def emit (dest : String) : IO Unit := do
  unless checkBookCosts book && checkUniqueRegionIds book && (chainedRegions book).isEmpty &&
      book.regions.all (fun r => decide (SemVmLinks.RegionWF book r)) do
    throw (IO.userError "invalid bound-set book")
  IO.FS.writeBinFile dest bytes

end PanZk.Zkvm.SolanaSquared.BoundSet
