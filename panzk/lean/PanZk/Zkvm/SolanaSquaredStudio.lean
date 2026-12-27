-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.MlDsaBook.Program

/-!
# A Studio transition against one guest statement

The collection has two depth-20 trees of 400-bit digests. A mint splits
a live interval, inserts the other half into the next empty slot and
appends the record. A handover replaces one existing record. The same
siblings open both sides of each write, including the intermediate root.

The public argument of the standalone book is a *request*, the digest
of the exact statement the hiding guest verifier must accept. It is
different for every piece. It must be reconstructed by that verifier.
Do not use these standalone books as unconditional directory keys.
-/

namespace PanZk.Zkvm.SolanaSquared.Studio

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemDsl PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.MlDsaBook (permW xorL sameL)

set_option autoImplicit false

private abbrev Wire := W .u64
private abbrev Words := List Wire
private abbrev Part := Nat × Words

private def k (n : Nat) := constW (BitVec.ofNat 64 n)

def literal (s : String) : SemM Part := do
  let bytes := s.toUTF8.data
  let mut ws := #[]
  for i in [0:(bytes.size + 7) / 8] do
    let mut n := 0
    for j in [0:8] do
      n := n + (bytes[8*i+j]?.getD 0).toNat * 256^j
    ws := ws.push (← k n)
  return (bytes.size, ws.toList)

/-- Each part is packed separately, with unused high bits zero. Repack
without inserting any padding between parts. -/
private def pack (parts : List Part) : SemM Part := do
  let z ← k 0
  -- A part can start in the last partial word of its predecessor.
  -- Reserve the carry by absolute position, including one word for padding.
  let size := parts.foldl (fun n p => n + p.1) 0
  let mut words := Array.replicate ((size+7)/8 + 1) z
  let mut len := 0
  for (n, xs) in parts do
    let mut atByte := len
    for x in xs do
      let i := atByte / 8
      let shift := (atByte % 8) * 8
      let lo ← if shift == 0 then pure x else shlW x (UInt8.ofNat shift)
      let hi ← if shift == 0 then pure z else shrW x (UInt8.ofNat (64 - shift))
      words := (words.set! i (← xorW (words[i]?.getD z) lo)).set! (i+1) hi
      atByte := atByte + 8
    len := len + n
  return (len, words.toList.take ((len+7)/8))

/-- Return the full sponge for multi-block squeezing and reuse the original
zero wire so the Studio programs keep exactly their original operations. -/
def spongeState (domain : Nat) (parts : List Part) : SemM (Words × Wire) := do
  let (len, packed) ← pack (parts ++ [(1, [← k domain])])
  let words := packed.toArray
  let z ← k 0
  let mut st := List.replicate 25 z
  for i in [0:(len + 135) / 136] do
    let mut block := #[]
    for j in [0:17] do
      let x := words[17*i+j]?.getD z
      let w ← if j == 16 && (i+1)*136 ≥ len then xorW x (← constW 0x8000000000000000#64) else pure x
      block := block.push w
    st ← permW (← xorL block.toList st)
  return (st, z)

def sponge (domain : Nat) (parts : List Part) : SemM Words := do
  let (st,z) ← spongeState domain parts
  return st.take 6 ++ [← andW (st.getD 6 z) (← k 65535)]

def framed (label : String) (parts : List Part) : SemM Words := do
  let mut msg := #[]
  for p in (← literal label) :: parts do
    msg := (msg.push (8, [← k p.1])).push p
  sponge 31 msg.toList

private def dg (x : Words) : Part := (50, x)
private def num (x : Wire) : Part := (8, [x])

private def short (xs : Words) : SemM DW := do
  let z ← k 0
  return ⟨xs.getD 0 z, xs.getD 1 z, xs.getD 2 z, xs.getD 3 z⟩

def less (a b : Words) : SemM Unit := do
  let mut lt ← neZeroW (← k 0)
  for x in a, y in b do
    lt ← orW (← ltW x y) (← andW lt (← eqW x y))
  requireW lt

def pair (dom : Nat) (a b : Words) := sponge dom [dg a, dg b]

/- The path schedule, independently of the digest representation. The
unrolled transition advances the old and new leaf together. A recursive
region advances one leaf by two siblings per activation. -/
namespace Paired
variable {α : Type} (up : Nat → α → α → α)

def both (i : Nat) (a b : α) : List α → α × α
  | [] => (a,b)
  | s :: ss => both (i / 2) (up i a s) (up i b s) ss

/-- The final activation checks all seven words of its root. There is
no accepting early exit or leftover sibling. -/
def accepts : Nat → Nat → α → List α → α → Prop
  | 0, _, x, [], r => x = r
  | n+1, i, x, s :: t :: ss, r =>
      accepts n (i / 2 / 2) (up (i / 2) (up i x s) t) ss r
  | _, _, _, _, _ => False

theorem same_write (n i : Nat) (a b : α) (ss : List α) (pre post : α) :
    (accepts up n i a ss pre ∧ accepts up n i b ss post) ↔
      ss.length = 2*n ∧ both up i a b ss = (pre,post) := by
  induction n generalizing i a b ss with
  | zero => cases ss <;> simp [accepts, both]
  | succ n ih =>
    cases ss with
    | nil => simp [accepts, Nat.mul_succ]
    | cons s ss =>
      cases ss with
      | nil => simp [accepts, Nat.mul_succ]
      | cons t ss =>
        simp only [accepts, both, ih, List.length_cons, Nat.mul_succ]
        simp

#assert_std_axioms same_write
end Paired

/-- Two consecutive 50-byte siblings occupy fourteen words. The tape
stores each path at an odd word. Advancing seven cells leaves that
offset unchanged. The same region checks all six climbs. -/
def climbM : SemM Wire := do
  let p ← arg0W
  let left ← arg1W
  let mut cur ← (List.range 7).mapM fun j => carryInW j
  let mut i ← carryInW 7
  let root ← (List.range 7).mapM fun j => carryInW (8+j)
  let ws ← MlDsaBook.cellsW p 0 8
  let zero ← k 0
  for offset in [1,8] do
    let sib := (ws.drop offset).take 7
    requireEqW (← shrW (sib.getD 6 zero) 16) zero
    let right ← bit0W i
    let a ← (sib.zip cur).mapM fun (s,t) => muxW right s t
    let b ← (sib.zip cur).mapM fun (s,t) => muxW right t s
    cur ← pair 27 a b
    i ← shrW i 1
  let one ← k 1
  let last ← eqW left one
  -- sameL compares a common prefix. Never emit a comparison that
  -- accepts a truncated digest, even after a change to the hash code.
  if cur.length != 7 || root.length != 7 then
    requireEqW zero one
  whenW last (sameL cur root)
  let _ ← withGuard (← ~w last) (do
    callNextW (← k 10) (← addKW p 7#64) (← left -w one) (cur ++ [i] ++ root))
  return one

/-- The two calls for a single update. -/
def pairedCallsM (cell : Word) (index : Wire) (old new root next : Words) : SemM Words := do
  let p ← constW cell
  let ten ← constW 10#64
  let _ ← callW ten p ten (old ++ [index] ++ root)
  let _ ← callW ten p ten (new ++ [index] ++ next)
  return next

/-- Both traversals use exactly the same address and index. The caller
passes the checked new root to the next write or to the post-state. -/
private def replaceM (root : Words) (index : Wire) (path : Nat) (old new next : Words) : SemM Words := do
  requireW (← ltW index (← k (2^20)))
  if path % 2 != 1 then requireEqW (← k 0) (← k 1)
  pairedCallsM (BitVec.ofNat 64 (path / 2)) index old new root next

private def replace (root : Words) (index : Wire) (path old new : Words) : SemM Words := do
  requireW (← ltW index (← k (2^20)))
  let mut a := old
  let mut b := new
  let mut i := index
  for level in [0:20] do
    let sibling := (path.drop (7*level)).take 7
    let right ← bit0W i
    let up := fun (x : Words) => do
      let l ← (sibling.zip x).mapM fun (s, t) => muxW right s t
      let r ← (sibling.zip x).mapM fun (s, t) => muxW right t s
      pair 27 l r
    a ← up a
    b ← up b
    i ← shrW i 1
  sameL a root
  return b

private def state (processes pieces : Words) (n : Wire) : SemM DW := do
  short (← framed "solana-squared.collection/v1" [dg processes, dg pieces, num n])

private def leaf (fields : List Words) (kind shown : Wire) (holder : Words) (moves : Wire) : SemM Words := do
  let tail ← pack [(1, [kind]), (1, [shown]), dg holder, num moves]
  framed "solana-squared.collection.piece/v1" (fields.map dg ++ [tail])

/-- Input layout shared with collection/studio.rs. Digest reads enforce
the high padding constraint before any concatenation or comparison. -/
def readWords (start n : Nat) : SemM Words := do
  let mut xs := #[]
  for i in [start / 2:(start+n+1) / 2] do
    let (a,b) ← consReadW (← k i).toConsPtr
    xs := (xs.push a).push b
  return (xs.toList.drop (start%2)).take n

private def word (i : Nat) : SemM Wire := do
  let (a,b) ← consReadW (← k (i / 2)).toConsPtr
  return if i % 2 == 0 then a else b

private def digests (offset n : Nat) : SemM Words := do
  let xs ← readWords offset (7*n)
  let z ← k 0
  for i in [0:n] do
    requireEqW (← shrW (xs.getD (i*7+6) z) 16) z
  return xs

def digest (offset : Nat) := digests offset 1

/-- The public statement of a pinned guest. No seed, spending key or
private execution trace is read by this book. -/
structure Request where
  program : Wire
  collection : Words
  account : Words
  publicIO : List Words
  binding : Words

def Request.commit (r : Request) : SemM DW := do
  short (← framed "solana-squared.studio.request/v1"
    [num r.program, dg r.collection, dg r.account, ← pack (r.publicIO.map dg), dg r.binding])

def Request.checkAccount (r : Request) (inst : DW) : SemM Unit := do
  sameL r.account (← framed "solana-squared.studio/v1" [(32, inst.wires)])

/-- Check the pre-state and compute the post-state and the corresponding
guest statement. The frame opens both states with identical other roots. -/
def transitionM (mint : Bool) (start : Nat := 0) (sharedPaths : Bool := false) : SemM (DW × Request) := do
  let word := fun i => word (start+i)
  let readWords := fun i => readWords (start+i)
  let digest := fun i => digest (start+i)
  let digests := fun i => digests (start+i)
  let z ← k 0
  let zero := List.replicate 7 z
  let directory ← short (← readWords 0 4)
  let doors ← short (← readWords 4 4)
  let config ← short (← readWords 8 4)
  let frame := fun s => chainM ⟨z,z,z,z⟩ [directory, s, doors, config]
  let collection ← digest 12
  let account ← digest 19
  let processes ← digest 26
  let pieces ← digest 33
  let count ← word 40
  requireW (← ltW count (← k (2^20)))
  sameD (dwAt 2) (← frame (← state processes pieces count))
  let kind ← word 41
  let shown ← word 42
  requireW (← ltW kind (← k 3))
  requireW (← ltW shown (← k 2))
  let fields ← [43,50,57,64].mapM digest
  let holder ← digest 71
  let envelope ← framed "solana-squared.collection.envelope/v1" [(1584, ← readWords 78 198), (72, ← readWords 276 9)]
  let path ← if mint && sharedPaths then pure [] else digests 285 20
  if mint then
    let process ← digest 425
    let slot ← word 432
    let lo ← digest 433
    let hi ← digest 440
    let head ← if sharedPaths then pure [] else digests 447 20
    let tail ← if sharedPaths then pure [] else digests 587 20
    let canvas ← readWords 727 336
    let visible ← neZeroW shown
    let tag ← muxW visible (← k 0x53564e432f545241) (← k 0x485049432f545241)
    let picture ← sponge 74 [num tag, (2688, canvas)]
    let art := fields.getD 0 []
    let cipher := fields.getD 2 []
    sameL picture (← (art.zip cipher).mapM fun (a,c) => muxW visible a c)
    less lo process
    less process hi
    let free ← addKW count 1#64
    requireW (← ltW slot free)
    let update := fun (root : Words) (i : Wire) (offset : Nat) (path old new : Words) (result : Nat) => do
      if sharedPaths then
        replaceM root i (start + offset) old new (← digest result)
      else
        replace root i path old new
    let mid ← update processes slot 447 head (← pair 26 lo hi) (← pair 26 lo process) 1064
    let inserted ← update mid free 587 tail (← pair 26 zero zero) (← pair 26 process hi) 1071
    let record ← leaf fields kind shown holder z
    let appended ← update pieces count 285 path zero record 1078
    let binding ← framed "solana-squared.collection.mint/v1" [dg collection, dg account, dg record, dg envelope]
    let io := art :: process :: fields.drop 1
    return (← frame (← state inserted appended free), ⟨kind, collection, account, io, binding⟩)
  else
    let number ← word 425
    let before ← digest 426
    let moves ← word 433
    requireW (← ltW number count)
    requireW (← ltW moves (← k (2^64-1)))
    let old ← leaf fields kind shown before moves
    let new ← leaf fields kind shown holder (← addKW moves 1#64)
    let changed ← replace pieces number path old new
    -- The Studio's free handover uses the zero payment digest in art-wasm.
    -- The shared ledger transaction is bound separately by boundEntry.
    let binding ← framed "solana-squared.collection.move/v1"
      [dg collection, dg account, dg zero, num number, dg old, dg new, dg envelope]
    return (← frame (← state processes changed count), ⟨← k 3, collection, account, [before], binding⟩)

private def entry (mint : Bool) : SemM Wire := do
  let (after, request) ← transitionM mint
  sameD (dwAt 6) (← request.commit)
  let z ← k 0
  let mut p := z
  for _ in [0:3] do
    p := (← consAllocW z p).fromConsPtr
  return (← consAllocW (← allocD after).fromHashPtr p).fromConsPtr

def book (mint : Bool) : SemBook :=
  { name := if mint then "studio_mint" else "studio_move"
    hashKind := .turboShake12
    rootMode := .arenaHashPtr
    srcs := [SemM.regionC 0 "studio" 1 8 (entry mint)] }

def abi : StateAbi := ⟨4, 3⟩

end PanZk.Zkvm.SolanaSquared.Studio
