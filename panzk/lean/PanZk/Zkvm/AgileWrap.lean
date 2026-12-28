-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.RvCfgWrap

/-!
# One registration for both Agile proof rooms

The heap starts with [6, 0, 0, 0], the step descriptor name and the upgrade
descriptor name, then the child block at cell 6. Both names enter the terms in
that order, even for a call using just one of them. The verified name selects
exactly one room. Both run region 19 of the same book. The choice of room
does not expose the private move tag.
-/

namespace PanZk.Zkvm.SolanaSquared.AgileWrap

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemDsl PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.SolanaSquared.RvCfgWrap (copyOutsM)
open PanZk.Zkvm.TransparentMachine (machineBook)

set_option autoImplicit false

def tag : Word := 0x53535141474c5731#64
def inner : Word := 19#64

def terms (H : Comp) (step upgrade args : Dg) : Dg :=
  H (H ⟨tag, 0#64, 0#64, 0#64⟩ (H step upgrade)) args

/-- XOR of full-name comparisons also rejects duplicate registrations. -/
def bindM (zero : W .u64) (shape args : DW) : SemM Unit := do
  let step ← readD (← constW 2#64)
  let upgrade ← readD (← constW 4#64)
  let a ← eqDM shape step
  let b ← eqDM shape upgrade
  requireW (← xorW a b)
  let pair ← hashD step upgrade
  let t ← constW tag
  let key ← hashD ⟨t, zero, zero, zero⟩ pair
  let bound ← hashD key args
  sameD bound (dwAt 6)

/-- The child verifier leaves its name followed by the 36 statement words.
Keep the return pointer and remaining fuel local to the child. -/
def entry : SemM (W .u64) := do
  let zero ← constW 0#64
  let fuel ← constW 0x100000000#64
  let (base, _) ← consReadW zero.toConsPtr
  requireEqW base (← constW 6#64)
  let guest ← childM base
  let shape ← fourM (fun i => wordM guest (0 + i)) 0
  let args ← fourM (fun i => wordM guest (nameWords + i)) instAt
  bindM zero shape args
  let region ← constW inner
  requireEqW (← wordM guest (nameWords + 0)) region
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
  { name := "ssq_agile_wrap_v1"
    hashKind := .turboShake12
    rootMode := .arenaHashPtr
    srcs := machineBook.srcs ++ [SemM.regionC RvCfgWrap.entryId "agile_wrap" 1 8 entry] }

def bytes : ByteArray := encodeStateBook book ⟨4, 17⟩

-- Full SVS1 digest read back by SemVmProgram::from_lean_state_book_bytes.
open PanZk.Zkvm.SemVmBookDigest in
#guard String.join ((Dsig.Emit.turboShake256List bytes.data.toList bookDomain digestBytes).map hexByte) ==
  "36c4359c1d047fbc21f4169208833570f2833883cb1b12b1b3179c06d16d00d64645f7590b4a46a1f545fbf5047f28ec"

def emit (dest : String) : IO Unit := do
  unless book.regions.all fun r => decide (SemVmLinks.RegionWF book r) do
    throw (IO.userError "agile_wrap has incompatible port widths")
  IO.FS.writeBinFile dest bytes

end PanZk.Zkvm.SolanaSquared.AgileWrap
