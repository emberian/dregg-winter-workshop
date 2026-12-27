-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredDirectoryLeg
import PanZk.Zkvm.SolanaSquaredFoldSound

/-! Three programs under one bound key. The only writer of issuer standing
is a transaction with the issuer's ledger account as the second leg. The
holder program verifies a hiding child against that standing and the
venue's policy, consumes a tag, and updates the tally or the claims log.
A pass changes nothing: somebody whom the policy lets in approves one
transaction, whatever else is in it. The two others open their transaction to
a fixed list of accounts, so a program that finds the door among the accounts of
its own transaction has a pass (`accompanied_only_by_pass`).
All return zero gains and the entire lane-18 place. -/
namespace PanZk.Zkvm.SolanaSquared.CredentialLeg

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.TransparentMachine (machineBook ids has_of IsMachine Child describes nameOf readBy IsProof)
open PanZk.Zkvm.TransparentRun (Streams)
open PanZk.Zkvm.TransparentDuplex (realSponge)

set_option autoImplicit false

abbrev Wire := W .u64
def tagCredDoor  : Word := 0x53535143444f5231#64  -- "SSQCDOR1"
def tagCredWord  : Word := 0x5353514357524431#64  -- "SSQCWRD1"
def tagCredVote  : Word := 0x53535143564f5431#64  -- "SSQCVOT1"
def tagCredClaim : Word := 0x53535143434c4d31#64  -- "SSQCCLM1"
def tagCredPass  : Word := 0x5353514350415331#64  -- "SSQCPAS1"
def tagCredTally : Word := 0x53535143544c5931#64  -- "SSQCTLY1"
def tagCredState : Word := 0x5353514353544131#64  -- "SSQCSTA1"

def wordEntryId : Nat := 0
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

/-- Offsets below count *words*, twice the cell offsets in credential_door.rs.
Both shapes start with tx, key, inst, nonce and slot. Words 24..59 open
the six disclosed values, descriptor, issuer key, issuer account, poll
scope, two capability roots and registry. The live root and day scope
follow. The issuer and action tails differ. -/
abbrev Header := Nat → Wire

def block (x : Header) (i : Nat) : DW := ⟨x i, x (i+1), x (i+2), x (i+3)⟩

def headerM (k : Nat) : SemM Header := do
  let zero ← constW 0#64
  let a := (← cellsM zero k).toArray
  return fun i => a[i]?.getD zero

def differentM (a b : DW) : SemM Unit := do
  requireW (← ~w (← eqD a b))
  pure ()

def termsM (x : Header) (schema mask lo hi count poll : Wire) : SemM Unit := do
  let zero ← constW 0#64
  let z : DW := ⟨zero,zero,zero,zero⟩
  differentM (block x 32) z
  differentM (block x 36) z
  differentM (block x 40) z
  differentM (block x 44) z
  requireLeW (← constW 2#64) count
  requireLeW count (← constW 16#64)
  requireLeW lo hi
  let t ← chainM z [⟨← constW tagCredDoor, schema, mask, lo⟩, ⟨hi,count,poll,zero⟩,
    block x 24, ⟨x 28,x 29,zero,zero⟩, block x 32, block x 36, block x 40,
    block x 44, block x 48, block x 52, block x 56]
  sameD t (dwAt 6)
  pure ()

def stateM (era count : Wire) (root scope tally claims tags : DW) : SemM DW := do
  let zero ← constW 0#64
  chainM ⟨zero,zero,zero,zero⟩ [⟨← constW tagCredState,era,count,zero⟩,
    root,scope,tally,claims,tags]

/-- Only standing may change. Same-era enrollments and revocations cannot
reset the faucet window. Writes precede legs in tx_of, so putting the
issuer *after* the door forces it to be a leg. Its ledger key must be a
signature key at registration. The step verifies that signature and the
issuer nonce. Commit both old and new issuer openings, leaving the door
nonce and the counters out of the salt so intervening votes cannot
invalidate a pending revocation. The book preserves all four other fields. -/
def wordProg : SemM Wire := do
  let x ← headerM 46
  let zero ← constW 0#64
  let z : DW := ⟨zero,zero,zero,zero⟩
  termsM x (x 18) (x 19) (x 20) (x 21) (x 17) (x 22)
  let pre ← stateM (x 14) (x 16) (block x 60) (block x 64) (block x 68) (block x 72) (block x 76)
  sameD pre (dwAt 2)
  requireLeW (x 14) (x 15)
  differentM (block x 80) z
  differentM (block x 84) z
  differentM (block x 84) (block x 44)
  let same ← eqW (x 14) (x 15)
  sameD (block x 84) (← muxD same (block x 64) (block x 84))
  let post ← stateM (x 15) (x 16) (block x 80) (block x 84) (block x 68) (block x 72) (block x 76)
  let salt ← chainM z [⟨← constW tagCredWord,x 14,x 15,zero⟩,block x 4,
    block x 60,block x 64,block x 80,block x 84]
  sameD salt (block x 88)
  let salted ← hashD salt z
  let tx ← chainM z [salted, block x 4, block x 40]
  sameD tx (block x 0)
  DirectoryFrame.resultM post tx (block x 4) (block x 8) (x 12) (x 13) zero

/-- Contiguous equality against the *returned* child stream. -/
def expectM (p : Wire) (i : Nat) : List Wire → SemM Unit
  | [] => pure ()
  | a :: rest => do
    requireEqW (← wordM p (nameWords + i)) a
    expectM p (i+1) rest

/-- Counters 0..15 count votes. Counter 16 counts claims. -/
def bumpM (which : Wire) (i : Nat) (cur : Wire) : SemM Wire := do
  let hit ← eqW which (← constW (BitVec.ofNat 64 i))
  let next ← muxW hit (← addKW cur 1#64) cur
  requireLeW cur next
  return next

def bumpFourM (which : Wire) (i : Nat) (d : DW) : SemM DW := do
  return ⟨← bumpM which i d.a, ← bumpM which (i+1) d.b,
    ← bumpM which (i+2) d.c, ← bumpM which (i+3) d.d⟩

def tallyM (a b c d : DW) : SemM DW := do
  let zero ← constW 0#64
  chainM ⟨zero,zero,zero,zero⟩ [⟨← constW tagCredTally,zero,zero,zero⟩,a,b,c,d]

def countM (x : Header) (which : Wire) : SemM DW := do
  let a ← bumpFourM which 0 (block x 76)
  let b ← bumpFourM which 4 (block x 80)
  let c ← bumpFourM which 8 (block x 84)
  let d ← bumpFourM which 12 (block x 88)
  tallyM a b c d

/-- Bind the choice/recipient before the tally/claims update. The wallet
can prove before the batch has a slot. The scope and tag guard replay. -/
def bindingM (x : Header) (vote : W .mask) : SemM DW := do
  let zero ← constW 0#64
  let z : DW := ⟨zero,zero,zero,zero⟩
  let v ← chainM z [⟨← constW tagCredVote,x 19,x 92,zero⟩,block x 44]
  let c ← chainM z [⟨← constW tagCredClaim,x 16,zero,zero⟩,block x 96,block x 64]
  let action ← muxD vote v c
  chainM z [block x 8,block x 4,action]

/-- Return the only tag the caller can consume. In particular the prefix
checks root, issuer, schema, epoch, mask, *all* six attributes and both
range endpoints. Row 8 commits 4, [0,0,1,0,0,0], 18 and 150.
The door capability is public and its registry is empty. Authorization
is knowledge of the enrolled blind. This rule grants no delegated rights
from leaf_holder [35..39] and does not authenticate a holder signature. -/
def verifyM (x : Header) (scope cap binding : DW) : SemM DW := do
  requireLtW (← constW 0#64) (x 14)
  let out ← childM (x 14)
  sameD (block x 32) (← fourM (fun i => wordM out (0 + i)) 0)
  sameD (block x 60) (← fourM (fun i => wordM out (nameWords + i)) 0)
  sameD (block x 36) (← fourM (fun i => wordM out (nameWords + i)) 4)
  expectM out 8 [x 20,x 16,x 21,x 24,x 25,x 26,x 27,x 28,x 29,x 22,x 23]
  sameD scope (← fourM (fun i => wordM out (nameWords + i)) 19)
  sameD cap (← fourM (fun i => wordM out (nameWords + i)) 27)
  sameD (block x 56) (← fourM (fun i => wordM out (nameWords + i)) 31)
  requireLeW (x 13) (← wordM out (nameWords + 41))
  expectM out 47 (← packContextM binding)
  fourM (fun i => wordM out (nameWords + i)) 23

def claimM (x : Header) (vote : W .mask) (tag : DW) : SemM DW := do
  let zero ← constW 0#64
  let entry ← chainM ⟨zero,zero,zero,zero⟩
    [⟨← constW tagCredClaim,x 16,zero,zero⟩,block x 96,tag]
  let updated ← hashD (block x 68) entry
  muxD vote (block x 68) updated

/-- The transaction is of this account and of no other: no exits, no writes, one leg. -/
def aloneM (x : Header) (salt : Nat) : SemM Unit := do
  let zero ← constW 0#64
  let z : DW := ⟨zero,zero,zero,zero⟩
  let salted ← hashD (block x salt) z
  let tx ← chainM z [salted, block x 4]
  sameD tx (block x 0)

def entryProg : SemM Wire := do
  let x ← headerM 564
  let zero ← constW 0#64
  let z : DW := ⟨zero,zero,zero,zero⟩
  termsM x (x 20) (x 21) (x 22) (x 23) (x 18) (x 19)
  let tally ← tallyM (block x 76) (block x 80) (block x 84) (block x 88)
  let pre ← stateM (x 16) (x 17) (block x 60) (block x 64) tally (block x 68) (block x 72)
  sameD pre (dwAt 2)
  differentM (block x 60) z
  -- kind 1 selects the poll and 2 the faucet. For a claim choice is zero.
  let one ← constW 1#64
  let vote ← eqW (x 15) one
  requireEqW (x 15) (← muxW vote one (← constW 2#64))
  requireLtW (x 92) (x 18)
  let which ← muxW vote (x 92) (← constW 16#64)
  let scope ← muxD vote (block x 44) (block x 64)
  let cap ← muxD vote (block x 48) (block x 52)
  differentM (← muxD vote scope (block x 96)) z
  let binding ← bindingM x vote
  let tag ← verifyM x scope cap binding
  let tags ← DirectoryFrame.insertM scope tag (block x 72) z (fun i => block x (100 + 4*i))
  let next ← countM x which
  let claims ← claimM x vote tag
  let count ← bumpM which 16 (x 17)
  let post ← stateM (x 16) count (block x 60) (block x 64) next claims tags
  aloneM x 1124
  DirectoryFrame.resultM post (block x 0) (block x 4) (block x 8) (x 12) (x 13) zero

/-- What the holder of a pass approves: the transaction, until a slot. The digest of a transaction does not
have its legs' nonces, so the slot is what ends a pass. -/
def approvalM (x : Header) : SemM DW := do
  let zero ← constW 0#64
  let z : DW := ⟨zero,zero,zero,zero⟩
  let one ← chainM z [⟨← constW tagCredPass,x 92,zero,zero⟩,block x 0]
  chainM z [block x 8,block x 4,one]

/-- The header is the action's up to word 76, where the tally's digest stands. The presentation is under the
poll's public capability and has no scope, so it has no tag that two passes of one person could be matched by. -/
def passProg : SemM Wire := do
  let x ← headerM 48
  let zero ← constW 0#64
  let z : DW := ⟨zero,zero,zero,zero⟩
  termsM x (x 20) (x 21) (x 22) (x 23) (x 18) (x 19)
  let pre ← stateM (x 16) (x 17) (block x 60) (block x 64) (block x 76) (block x 68) (block x 72)
  sameD pre (dwAt 2)
  differentM (block x 60) z
  requireLeW (x 13) (x 92)
  let binding ← approvalM x
  let _ ← verifyM x z (block x 48) binding
  DirectoryFrame.resultM pre (block x 0) (block x 4) (block x 8) (x 12) (x 13) zero

def wordBook : SemBook where
  name := "credential_word"
  hashKind := .turboShake12
  rootMode := .arenaHashPtr
  srcs := [SemM.regionC wordEntryId "credential_word_entry" 1 8 wordProg]

def book : SemBook where
  name := "uniform_vc_leg"
  hashKind := .turboShake12
  rootMode := .arenaHashPtr
  srcs := machineBook.srcs ++ [SemM.regionC entryId "uniform_vc_entry" 1 8 entryProg]

def passBook : SemBook where
  name := "credential_pass"
  hashKind := .turboShake12
  rootMode := .arenaHashPtr
  srcs := machineBook.srcs ++ [SemM.regionC entryId "credential_pass_entry" 1 8 passProg]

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

theorem pass_ids : passBook.srcs.map (·.regionId) = List.range 10 := by
  show (machineBook.srcs ++ _).map (·.regionId) = _
  rw [List.map_append, ids]
  obtain ⟨e, _, _, _⟩ := semRegionC_no_slots entryId "credential_pass_entry" 1 8 passProg
  simp only [List.map_cons, List.map_nil, e]
  rfl

theorem pass_installed : IsMachine passBook := by
  have h := has_of passBook 10 (by decide) pass_ids
  exact ⟨h 0 _ rfl, h 1 _ rfl, h 2 _ rfl, h 3 _ rfl, h 4 _ rfl, h 5 _ rfl, h 6 _ rfl, h 7 _ rfl, h 8 _ rfl⟩

private def writeBook (b : SemBook) (entry : Nat) (dest : String) : IO Unit := do
  unless checkBookCosts b && checkUniqueRegionIds b && (chainedRegions b).isEmpty &&
      b.srcs.any (fun src => src.regionId == entry) &&
      b.regions.all (fun r => decide (SemVmLinks.RegionWF b r)) do
    throw (IO.userError s!"invalid {b.name} state book")
  IO.FS.writeBinFile dest (encodeStateBook b abi)

def emit (dest : String) := writeBook book entryId dest
def emitWord (dest : String) := writeBook wordBook wordEntryId dest
def emitPass (dest : String) := writeBook passBook entryId dest

#assert_std_axioms packContextM entryProg wordProg wordBook book book_ids installed
  passProg passBook pass_ids pass_installed

end PanZk.Zkvm.SolanaSquared.CredentialLeg
