-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredDirectoryFrame
import PanZk.Zkvm.SolanaSquaredBook.Mosaic
import PanZk.Zkvm.SolanaSquaredFold
import PanZk.Authmesh.UniformBlindVcSlabEmit

/-! State programs for the shared directory account. Seal checks the drained
opening. Edit checks every Mosaic row AND requires a transparent child for
the authenticated reads and writes. The two credential programs take a
child of the hiding proof receiver. No private presentation witness enters
these programs. Each child descriptor is a separate receiver pin in the
configuration. Only register a program when that receiver exists. -/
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
  if k == .edit || k == .seal then
    let c := if k == .edit then Edit.circuit else Seal.circuit
    let values := (← cellsM data ((c.numWords+1)/2)).toArray
    let w := fun i => values[i]?.getD zero
    let dg := fun i => (⟨w i, w (i+1), w (i+2), w (i+3)⟩ : DW)
    Mosaic.rows c w
    requireEqW slot (w (if k == .edit then 2 else 1))
    let a := dg (if k == .edit then Edit.prior else 1006)
    let b := dg (if k == .edit then Edit.next else 1331)
    sameD directory (← hashD a (block 10))
    directory ← hashD b (if k == .edit then block 11 else block 10)
    if k == .edit then
      -- Bind all twenty observations, including the disposition of a
      -- forced item and the digest of the statement and certificate.
      fact ← chainM z [← Mosaic.constantKey c, a, b, block 10, block 11,
        dg 0, dg 4, dg 8, dg 12, dg 16]
  else
    let values := (← cellsM data (if k == .scoped then 28 + 512 else 28)).toArray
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
      fresh ← insertM scope tag old z (fun i => dg (56 + 4*i))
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
  { name := "ssq_" ++ k.name, hashKind := .turboShake12, rootMode := .arenaHashPtr,
    srcs := verifier ++ [SemM.regionC (entryId k) k.name 1 8 (entryM k)] }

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

#assert_std_axioms requireChildM insertM resultM entryM book
end PanZk.Zkvm.SolanaSquared.DirectoryFrame
