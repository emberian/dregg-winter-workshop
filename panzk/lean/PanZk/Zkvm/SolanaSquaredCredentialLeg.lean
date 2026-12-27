-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredFold
import PanZk.Zkvm.SolanaSquaredFoldSound

/-!
# `UniformBlindVC` Hiding-Child Lane-18 `SemBook` (`StateAbi ⟨4, 17⟩`, `boundKey` head 23)

Consumes the registered `credential/verifier.desc` (`TransparentHiding` child of
`UniformBlindVcCircuit`, 47 public words + 62-byte context `b"panzk-zkvm/uniform-blind-vc/v1" || binding`)
directly via `TransparentMachine` (regions `0..8`), pins `credDesc`, `issuerPkDigest`, and `schemaId`
in `terms` (`dwAt 6`), enforces `slot ≤ eff_expiry`, consumes `(scope, scope_tag)` in a 256-bit
nullifier-tag SMT (`DirectoryFrame.insertM`), chains the verified statement into `history`, and
returns all 17 bound outputs for `ClosingBook` lane 18 (`boundKey` head `23`).
-/

namespace PanZk.Zkvm.SolanaSquared.CredentialLeg

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.TransparentMachine (machineBook ids has_of IsMachine Child describes nameOf readBy IsProof)
open PanZk.Zkvm.TransparentRun (Streams)
open PanZk.Zkvm.TransparentDuplex (realSponge)

set_option autoImplicit false

abbrev Wire := W .u64

def tagCredLeg : Word := 0x53535156434c4547#64  -- "SSQVCLEG"
def entryId : Nat := 9

/-- `"panzk-zkvm/uniform-blind-vc/v1"` (30 bytes) packed little-endian into 4 words (bytes 30..31 = 0). -/
def ctxTagWords : List Word :=
  let bytes := "panzk-zkvm/uniform-blind-vc/v1".toUTF8.data
  (List.range 4).map fun i =>
    let n := (List.range 8).foldl (fun acc j => acc + (bytes[8 * i + j]?.getD 0).toNat * 256 ^ j) 0
    BitVec.ofNat 64 n

/-- Pack `ctxTag (30 bytes) || binding (32 bytes)` into the exact 8 little-endian words returned by
`credential/verifier.desc` (`TransparentHiding` context padding enforces top 2 bytes of word 7 = 0). -/
def packContextM (binding : DW) : SemM (List Wire) := do
  let t0 ← constW (ctxTagWords.getD 0 0#64)
  let t1 ← constW (ctxTagWords.getD 1 0#64)
  let t2 ← constW (ctxTagWords.getD 2 0#64)
  let t3 ← constW (ctxTagWords.getD 3 0#64)
  let w3 ← xorW t3 (← shlW binding.a 48)
  let w4 ← xorW (← shrW binding.a 16) (← shlW binding.b 48)
  let w5 ← xorW (← shrW binding.b 16) (← shlW binding.c 48)
  let w6 ← xorW (← shrW binding.c 16) (← shlW binding.d 48)
  let w7 ← shrW binding.d 16
  return [t0, t1, t2, w3, w4, w5, w6, w7]

/-- Climb both 256-bit SMT trees on the same siblings, consuming one low bit per level. -/
private def limbM (prior next : DW) (cursor : Wire) : List DW → SemM (DW × DW)
  | [] => pure (prior, next)
  | s :: rest => do
    let side ← bit0W cursor
    let a ← hashD (← muxD side s prior) (← muxD side prior s)
    let b ← hashD (← muxD side s next) (← muxD side next s)
    limbM a b (← shrW cursor 1) rest

private def siblings (sibling : Nat → DW) (start : Nat) : List DW :=
  (List.range 64).map (fun j => sibling (start + j))

/-- Consume an empty leaf at the full 256-bit index `hashD scope tag`. -/
private def insertM (scope tag root z : DW) (sibling : Nat → DW) : SemM DW := do
  requireW (← ~w (← eqDM scope z))
  requireW (← ~w (← eqDM tag z))
  let index ← hashD scope tag
  requireW (← ~w (← eqDM index z))
  let a ← limbM z index index.a (siblings sibling 0)
  let b ← limbM a.1 a.2 index.b (siblings sibling 64)
  let c ← limbM b.1 b.2 index.c (siblings sibling 128)
  let d ← limbM c.1 c.2 index.d (siblings sibling 192)
  sameD d.1 root
  return d.2

/-- Seventeen outputs of the bound account lane (`StateAbi ⟨4, 17⟩`), with both gains zero. -/
private def resultM (post tx key inst : DW) (nonce slot zero : Wire) : SemM Wire := do
  let root ← allocD post
  let mut tail := zero
  for x in ([zero, zero, zero] ++ tx.wires ++ [nonce, slot] ++ key.wires ++ inst.wires).reverse do
    tail := (← consAllocW x tail).fromConsPtr
  return (← consAllocW root.fromHashPtr tail).fromConsPtr

/-- Heap layout (all `readD` offsets even):
- cells `0..1`: `tx`, `2..3`: `account`, `4..5`: `inst`
- cell `6`: `(nonce, slot)`, cell `7`: `(childBase, schemaId)`
- cells `8..9`: `credDesc` (4-word `credential/verifier.desc` digest)
- cells `10..11`: `issuerPkDigest` (pinned issuer key digest)
- cells `12..13`: `history`, `14..15`: `tags`
- cells `16..527`: `tagPath[256]` (256 DWs = 512 cells for `insertM`) -/
def entryProg : SemM Wire := do
  let zero ← constW 0#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  let tx ← readD (← constW 0#64)
  let account ← readD (← constW 2#64)
  let inst ← readD (← constW 4#64)
  let (nonce, slot) ← consReadW (← constW 6#64).toConsPtr
  let (childBase, schemaId) ← consReadW (← constW 7#64).toConsPtr
  let credDesc ← readD (← constW 8#64)
  let issuerPk ← readD (← constW 10#64)
  let history ← readD (← constW 12#64)
  let tags ← readD (← constW 14#64)
  -- 1. Pin terms (`dwAt 6`) and pre-state (`dwAt 2`)
  requireW (← ~w (← eqDM credDesc z))
  let terms ← chainM z [⟨← constW tagCredLeg, schemaId, zero, zero⟩, credDesc, issuerPk]
  sameD terms (dwAt 6)
  sameD (← hashD history tags) (dwAt 2)
  -- 2. Verify `credential/verifier.desc` child via `TransparentMachine` region `0`
  requireLtW zero childBase
  let out ← childM childBase
  sameD credDesc (← fourM (fun i => wordM out (0 + i)) 0)
  -- Check pinned `issuer_pk_digest` (pub[4..8]), `schema_id` (pub[8]), and `slot ≤ eff_expiry` (pub[41])
  sameD issuerPk (← fourM (fun i => wordM out (nameWords + i)) 4)
  requireEqW schemaId (← wordM out (nameWords + 8))
  let effExpiry ← wordM out (nameWords + 41)
  requireLeW slot effExpiry
  -- 3. Bind the 62-byte presentation context (`"panzk-zkvm/uniform-blind-vc/v1" || binding`)
  let binding ← chainM z [inst, tx, account, ⟨nonce, slot, zero, zero⟩]
  let ctxWords ← packContextM binding
  for i in [0:8] do
    requireEqW (ctxWords.getD i zero) (← wordM out (nameWords + 47 + i))
  -- 4. Consume `(scope, scope_tag)` (pub[19..23], pub[23..27]) in the 256-bit tag SMT
  let scope ← fourM (fun i => wordM out (nameWords + i)) 19
  let scopeTag ← fourM (fun i => wordM out (nameWords + i)) 23
  let mut pathArr : Array DW := #[]
  for i in [0:256] do
    pathArr := pathArr.push (← readD (← constW (BitVec.ofNat 64 (16 + 2 * i))))
  let tags' ← insertM scope scopeTag tags z (fun i => pathArr[i]?.getD z)
  -- 5. Chain all 47 public statement words into `history'` and commit `post = hashD history' tags'`
  let mut stWords : Array Wire := #[]
  for i in [0:47] do
    stWords := stWords.push (← wordM out (nameWords + i))
  let w := fun i => stWords[i]?.getD zero
  let blocks := (List.range 12).map fun j => (⟨w (4 * j), w (4 * j + 1), w (4 * j + 2), w (4 * j + 3)⟩ : DW)
  let fact ← chainM z blocks
  let history' ← hashD history fact
  let post ← hashD history' tags'
  resultM post tx account inst nonce slot zero

def book : SemBook where
  name := "uniform_vc_leg"
  hashKind := .turboShake12
  rootMode := .arenaHashPtr
  srcs := machineBook.srcs ++ [SemM.regionC entryId "uniform_vc_entry" 1 8 entryProg]

def abi : StateAbi := ⟨4, 17⟩

theorem book_ids : book.srcs.map (·.regionId) = List.range 10 := by
  show (machineBook.srcs ++ _).map (·.regionId) = _
  rw [List.map_append, ids]
  obtain ⟨e, _, _, _⟩ := semRegionC_no_slots entryId "uniform_vc_entry" 1 8 entryProg
  simp only [List.map_cons, List.map_nil, e]
  rfl

theorem installed : IsMachine book := by
  have h := has_of book 10 (by decide) book_ids
  exact ⟨h 0 _ rfl, h 1 _ rfl, h 2 _ rfl, h 3 _ rfl, h 4 _ rfl, h 5 _ rfl, h 6 _ rfl, h 7 _ rfl, h 8 _ rfl⟩

def emit (dest : String) : IO Unit := do
  unless checkBookCosts book && checkUniqueRegionIds book && (chainedRegions book).isEmpty &&
      book.srcs.any (fun src => src.regionId == entryId) &&
      book.regions.all (fun r => decide (SemVmLinks.RegionWF book r)) do
    throw (IO.userError "invalid uniform_vc_leg state book")
  IO.FS.writeBinFile dest (encodeStateBook book abi)

#assert_std_axioms packContextM entryProg book book_ids installed

end PanZk.Zkvm.SolanaSquared.CredentialLeg
