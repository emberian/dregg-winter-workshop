-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredDirectoryFrame
import PanZk.Zkvm.SolanaSquaredBook.Closed
import PanZk.Zkvm.SolanaSquaredBook.Mosaic
import PanZk.Zkvm.SolanaSquaredFold
import PanZk.Authmesh.UniformBlindVcSlabEmit

/-! State programs for the shared directory account. Seal checks the drained
opening. Edit checks every policy/shape/frame Mosaic row, hashes both 397-byte
state preimages with the native `TurboShake12` coprocessor, AND requires a
transparent child for the authenticated reads and writes. The two credential
programs take a child of the hiding proof receiver, with `credential_scoped`
climbing the 256-level spent-tag tree through a single looped step region
(`limbStepSrc`, region 10) so both `directory_edit` and `credential_scoped`
descriptors fit comfortably inside `root_room()` and `ProgramCall::MAX_BYTES`.
No private presentation witness enters these programs. Each child descriptor is
a separate receiver pin in the configuration. Only register a program when that
receiver exists. -/
namespace PanZk.Zkvm.SolanaSquared.DirectoryFrame

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.ObliviousDirectoryAccount

set_option autoImplicit false

abbrev Wire := W .u64

/-- A real verifier invocation. Compare the name returned by the verifier,
never a descriptor name carried alongside a proof. -/
def requireChildM (base : Wire) (shape config pre post : DW) : SemM Unit := do
  let o ← childM base
  sameD shape (← fourM (fun i => wordM o (0 + i)) 0)
  sameD config (← fourM (fun i => wordM o (nameWords + i)) instAt)
  sameD pre (← fourM (fun i => wordM o (nameWords + i)) preAt)
  sameD post (← fourM (fun i => wordM o (nameWords + i)) settledAt)

/-- Seventeen outputs of the bound account lane, with both gains zero. -/
def resultM (post tx key inst : DW) (nonce slot zero : Wire) : SemM Wire := do
  let root ← allocD post
  let mut tail := zero
  for x in ([zero,zero,zero] ++ tx.wires ++ [nonce,slot] ++ key.wires ++ inst.wires).reverse do
    tail := (← consAllocW x tail).fromConsPtr
  return (← consAllocW root.fromHashPtr tail).fromConsPtr

inductive Kind where
  | seal | edit | scoped | trade
deriving BEq

def Kind.name : Kind → String
  | .seal => "directory_seal"
  | .edit => "directory_edit"
  | .scoped => "credential_scoped"
  | .trade => "credential_trade"

def Kind.code : Kind → Word
  | .seal => 0 | .edit => 1 | .scoped => 2 | .trade => 3

/-- Climb both trees on the same siblings, consuming one low bit
per level. Splitting the path by limb avoids a four-word shift. -/
def limbM (prior next : DW) (cursor : Wire) : List DW → SemM (DW × DW)
  | [] => pure (prior, next)
  | s :: rest => do
    let side ← bit0W cursor
    let a ← hashD (← muxD side s prior) (← muxD side prior s)
    let b ← hashD (← muxD side s next) (← muxD side next s)
    limbM a b (← shrW cursor 1) rest

def siblings (sibling : Nat → DW) (start : Nat) : List DW :=
  (List.range 64).map (fun j => sibling (start + j))

/-- Consume an empty leaf at the full 256-bit index H(scope, tag).
The same sibling on both paths prevents changing any other leaf. -/
def insertM (scope tag root z : DW) (sibling : Nat → DW) : SemM DW := do
  requireW (← ~w (← eqD scope z))
  requireW (← ~w (← eqD tag z))
  let index ← hashD scope tag
  requireW (← ~w (← eqD index z))
  let a ← limbM z index index.a (siblings sibling 0)
  let b ← limbM a.1 a.2 index.b (siblings sibling 64)
  let c ← limbM b.1 b.2 index.c (siblings sibling 128)
  let d ← limbM c.1 c.2 index.d (siblings sibling 192)
  sameD d.1 root
  return d.2

/-- Region ID of the single-level dual Merkle step used by `credential_scoped`. -/
def cLimbStep : Nat := 10

/-- One level of the dual 256-level spent-tag climb (`arg0 = sibCell`, `arg1 = rem > 0`,
`carry = [prior.a..d, next.a..d, cursor]`). Tail-calls itself for `rem - 1` steps and
allocates `cons (allocD prior') (allocD next')` once at the final step (`rem = 1`). -/
def limbStepProg : SemM Wire := do
  let sibCell ← arg0W
  let rem ← arg1W
  let prior : DW := ⟨← carryInW 0, ← carryInW 1, ← carryInW 2, ← carryInW 3⟩
  let next : DW := ⟨← carryInW 4, ← carryInW 5, ← carryInW 6, ← carryInW 7⟩
  let cursor ← carryInW 8
  let zero ← constW 0#64
  let one ← constW 1#64
  let two ← constW 2#64
  let sib ← cellsM sibCell 2
  let s : DW := ⟨sib.getD 0 zero, sib.getD 1 zero, sib.getD 2 zero, sib.getD 3 zero⟩
  let side ← bit0W cursor
  let a ← hashD (← muxD side s prior) (← muxD side prior s)
  let b ← hashD (← muxD side s next) (← muxD side next s)
  let rem' ← subW rem one
  let more ← neZeroW rem'
  let cursor' ← shrW cursor 1
  let sibCell' ← addW sibCell two
  ifW more
    (do
      let callee ← constW (BitVec.ofNat 64 cLimbStep)
      callW callee sibCell' rem' (a.wires ++ b.wires ++ [cursor']))
    (do
      let aPtr ← allocD a
      let bPtr ← allocD b
      return (← consAllocW aPtr.fromHashPtr bPtr.fromHashPtr).fromConsPtr)

def limbStepSrc : SemSrc := SemM.regionC cLimbStep "dir_limb_step" 1 9 limbStepProg

/-- Invoke `limbStepSrc` for one 64-bit limb (`64` levels starting at heap cell `sibCell`). -/
def limbCallM (prior next : DW) (sibCell cursor : Wire) : SemM (DW × DW) := do
  let callee ← constW (BitVec.ofNat 64 cLimbStep)
  let sixtyFour ← constW 64#64
  let pair ← callW callee sibCell sixtyFour (prior.wires ++ next.wires ++ [cursor])
  let (aPtr, bPtr) ← consReadW pair.toConsPtr
  let a ← readD aPtr
  let b ← readD bPtr
  return (a, b)

/-- Consume an empty leaf at the full 256-bit index `H(scope, tag)` via four 64-level
calls to the looped region `limbStepSrc`, reading siblings from `sibBase` (`54`). -/
def insertLoopM (scope tag root z : DW) : SemM DW := do
  requireW (← ~w (← eqD scope z))
  requireW (← ~w (← eqD tag z))
  let index ← hashD scope tag
  requireW (← ~w (← eqD index z))
  let a ← limbCallM z index (← constW 54#64) index.a
  let b ← limbCallM a.1 a.2 (← constW 182#64) index.b
  let c ← limbCallM b.1 b.2 (← constW 310#64) index.c
  let d ← limbCallM c.1 c.2 (← constW 438#64) index.d
  sameD d.1 root
  return d.2

/-- XOR the 17-word rate block `blk` into the first 17 words of the 25-word sponge state `st`. -/
def xorRate17M : List Wire → List Wire → SemM (List Wire)
  | [], st => pure st
  | _, [] => pure []
  | b :: bs, s :: ss => do
    let x ← xorW b s
    let rest ← xorRate17M bs ss
    pure (x :: rest)

/-- Three-block `TurboShake12` commitment of the 50-word `DRGDIR/STATE/v3` preimage
at `w[base .. base+50)` with `clock` spliced into bytes `381..389`, matching `Edit.digest`. -/
def editDigestM (w : Nat → Wire) (base : Nat) (clock zero : Wire) : SemM DW := do
  let w47 ← xorW (w (base + 47)) (← shlW clock 40)
  let w48 ← xorW (w (base + 48)) (← shrW clock 24)
  let w49 ← xorW (w (base + 49)) (← constW 0x00001f0000000000#64)
  let w50 ← constW 0x8000000000000000#64
  let r0 := (List.range 17).map (fun i => w (base + i))
  let r1 := (List.range 17).map (fun i => w (base + 17 + i))
  let r2 := (List.range 13).map (fun i => w (base + 34 + i)) ++ [w47, w48, w49, w50]
  let s1 ← Book.permW (r0 ++ List.replicate 8 zero)
  let s2 ← Book.permW (← xorRate17M r1 s1)
  let s3 ← Book.permW (← xorRate17M r2 s2)
  return ⟨s3.getD 0 zero, s3.getD 1 zero, s3.getD 2 zero, s3.getD 3 zero⟩

/-- Common heap prefix of 52 words. Blocks 0..2 are the claim and verifier
pointer, 3..6 open the terms, 7..9 the three state components. 10..11 are
metadata before and after an edit, or standing and action history of a door.
Block 12 is the ledger instance. -/
def entryM (k : Kind) : SemM Wire := do
  let zero ← constW 0#64
  let z : DW := ⟨zero,zero,zero,zero⟩
  let header := (← cellsM zero 26).toArray
  let x := fun i => header[i]?.getD zero
  let block := fun i => (⟨x (4*i), x (4*i+1), x (4*i+2), x (4*i+3)⟩ : DW)
  let tx := block 0
  let key := block 1
  let nonce := x 8
  let slot := x 9
  let config ← chainM z [block 3, block 4, block 5, block 6]
  sameD config (dwAt 6)
  let pre ← commitM (block 7) (block 8) (block 9) config
  sameD pre (dwAt 2)
  let data ← constW 26#64
  let mut directory := block 7
  let mut doors := block 9
  let mut fact := z
  if k == .seal then
    let c := Seal.circuit
    let values := (← cellsM data ((c.numWords+1)/2)).toArray
    let w := fun i => values[i]?.getD zero
    let dg := fun i => (⟨w i, w (i+1), w (i+2), w (i+3)⟩ : DW)
    Mosaic.rows c w
    requireEqW slot (w 1)
    let a := dg 1006
    let b := dg 1331
    sameD directory (← hashD a (block 10))
    directory ← hashD b (block 10)
  else if k == .edit then
    let c := Edit.policyCircuit
    let values := (← cellsM data ((c.numWords+1)/2)).toArray
    let w := fun i => values[i]?.getD zero
    let dg := fun i => (⟨w i, w (i+1), w (i+2), w (i+3)⟩ : DW)
    Mosaic.rows c w
    requireEqW slot (w 2)
    let a ← editDigestM w 20 (w 1) zero
    let b ← editDigestM w 70 (w 2) zero
    sameD directory (← hashD a (block 10))
    directory ← hashD b (block 11)
    -- Bind all twenty observations, including the disposition of a
    -- forced item and the digest of the statement and certificate.
    fact ← chainM z [← Mosaic.constantKey Edit.circuit, a, b, block 10, block 11,
      dg 0, dg 4, dg 8, dg 12, dg 16]
  else
    let values := (← cellsM data 28).toArray
    let w := fun i => values[i]?.getD zero
    let dg := fun i => (⟨w i, w (i+1), w (i+2), w (i+3)⟩ : DW)
    -- UniformBlindVcStatement.pub_io, padded to 48, subject, old tag root.
    requireEqW (w 47) zero
    requireLeW slot (w 41)
    let scope := dg 19
    let tag := dg 23
    let old := dg 52
    let mut fresh := old
    if k == .scoped then
      fresh ← insertLoopM scope tag old z
    else
      sameD scope z
      sameD tag z
      requireW (← ~w (← eqD (dg 43) z))
    let vk ← Mosaic.constantKey (PanZk.Authmesh.UniformBlindVc.uniformBlindVcCircuit 5 5 2)
    fact ← chainM z (vk :: block 10 :: (List.range 13).map (fun j => dg (4*j)))
    sameD doors (← hashD (block 10) (← hashD (block 11) old))
    let history ← hashD (block 11) fact
    doors ← hashD (block 10) (← hashD history fresh)
  let post ← commitM directory (block 8) doors config
  if k != .seal then
    let code ← constW k.code
    let bound ← chainM pre [block 12, tx, key, ⟨nonce,slot,code,zero⟩]
    let shape := if k == .edit then block 4 else block 5
    requireW (← ~w (← eqD shape z))
    requireLtW zero (x 10)
    requireChildM (x 10) shape config bound (← hashD post fact)
  resultM post tx key (block 12) nonce slot zero

def entryId (k : Kind) : Nat := if k == .seal then 0 else 9

def book (k : Kind) : SemBook :=
  let verifier := if k == .seal then [] else TransparentMachine.machineBook.srcs
  let extra := if k == .scoped then [limbStepSrc] else []
  { name := "ssq_" ++ k.name, hashKind := .turboShake12, rootMode := .arenaHashPtr,
    srcs := verifier ++ [SemM.regionC (entryId k) k.name 1 8 (entryM k)] ++ extra }

def emit (dir : String) : IO Unit := do
  for k in [Kind.seal, .edit, .scoped, .trade] do
    let b := book k
    -- The verifier has field operations, outside the word-only
    -- checkBookAnchors scan. There is no row-zero chain in these books.
    unless checkBookCosts b && checkUniqueRegionIds b && (chainedRegions b).isEmpty &&
        b.srcs.any (fun src => src.regionId == entryId k) &&
        b.regions.all (fun r => decide (SemVmLinks.RegionWF b r)) do
      throw (IO.userError s!"invalid {k.name} state book")
    IO.FS.writeBinFile s!"{dir}/{k.name}.semstate" (encodeStateBook b ⟨4,17⟩)

#assert_std_axioms requireChildM insertM limbStepProg limbStepSrc limbCallM insertLoopM
  xorRate17M editDigestM resultM entryM book
end PanZk.Zkvm.SolanaSquared.DirectoryFrame
