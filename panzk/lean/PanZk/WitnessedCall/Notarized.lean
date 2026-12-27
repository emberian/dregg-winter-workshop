-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.WitnessedCall.Quorum
import PanZk.WitnessedCall.CallBook
import PanZk.Zkvm.FpPcsLink

/-!
# One book for a quorum and a private JSON call

The ordinary WitnessedCall book uses a chain of TurboSHAKE digests. The seats
sign two Keccak Merkle trees. Recompute those trees over the *same* cells,
including each record's length, tag and position and the session id, and check
the two secret commitments. Only the client needs the records and keys.
-/

namespace PanZk.WitnessedCall.Notarized

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemDsl PanZk.Zkvm.SemVmState
open PanZk.Zkvm.MlDsaBook
open PanZk.Zkvm.SolanaSquared.Book (Word DW readD allocD sameD hashD)

set_option autoImplicit false

private abbrev U := W .u64

private def literal (k : Nat) := constW (BitVec.ofNat 64 k)

/-- Fields of at most 64 bits, low byte first. Inputs are already width-bounded. -/
private def pack (pieces : List (Nat × U)) : SemM (List U) := do
  let mut words := []
  let mut bits := 0
  let mut current ← literal 0
  for (width, v) in pieces do
    let high ← if bits == 0 then pure v else shlW v (UInt8.ofNat bits)
    let w ← current ^w high
    if bits + width < 64 then
      current := w
      bits := bits + width
    else
      words := w :: words
      current ← if bits + width == 64 then literal 0 else shrW v (UInt8.ofNat (64 - bits))
      bits := bits + width - 64
  pure (if bits == 0 then words.reverse else (current :: words).reverse)

/-- Every leaf, branch and direction preimage fits in one Keccak-256 rate block.
Chunk leaves supply the delimiter themselves since their length varies. -/
private def digest (label : String) (fields : List (Nat × U)) (delimit := true) : SemM DW := do
  let mut parts := []
  for b in label.toUTF8.data do
    let w ← literal b.toNat
    parts := (8, w) :: parts
  let zero ← literal 0
  let one ← literal 1
  let stop ← literal (2^63)
  let body ← pack (parts.reverse ++ fields ++ (if delimit then [(8, one)] else []))
  let result ← keccakW (body ++ List.replicate (16 - body.length) zero ++ [stop] ++ List.replicate 8 zero)
  pure ⟨result.getD 0 zero, result.getD 1 zero, result.getD 2 zero, result.getD 3 zero⟩

private def full (ws : List U) := ws.map fun x => (64, x)

private def answer (h : DW) (next : U) : SemM U := do
  let root ← allocD h
  let r ← consAllocW root.fromHashPtr next
  pure r.fromConsPtr

private def treeId : Word := 76#64
private def recordId : Word := 77#64
private def leafId : Word := 78#64

/-- Return (root pointer, next record pointer). A tree consists of records
when level is zero, and of a header followed by chunks otherwise. Record
and chunk numbers below are zero-based on the wire. -/
private def tree : SemM U := do
  let p ← arg0W
  let n ← arg1W
  let level ← carryInW 0
  let i ← carryInW 1
  let location ← carryInW 2
  let bound ← carryInW 3
  let one ← literal 1
  let leaf ← n === one
  let branch ← ~w leaf
  let recId ← constW recordId
  let dataId ← constW leafId
  let data ← neZeroW level
  let atData ← leaf &&w data
  let isRecord ← ~w data
  let atRecord ← leaf &&w isRecord
  let dataLeaf ← withGuard atData (callW dataId p i [location, bound])
  let recLeaf ← withGuard atRecord (callW recId p i [location, bound])
  let r ← muxW data dataLeaf recLeaf
  -- Largest power of two strictly below n (RFC 6962).
  let mut cut := one
  for j in [1:16] do
    let k ← literal (2^j)
    let below ← k <w n
    cut ← muxW below k cut
  let next ← i +w cut
  let rest ← n -w cut
  let k ← constW treeId
  let both ← withGuard branch (do
    let l ← callW k p cut [level, i, location, bound]
    let a ← consReadW l.toConsPtr
    let x ← readD a.1
    let q ← callW k a.2 rest [level, next, location, bound]
    let b ← consReadW q.toConsPtr
    let y ← readD b.1
    let h ← digest "pqtlsn/node" (full (x.wires ++ y.wires))
    answer h b.2)
  muxW leaf r both

/-- One record. Ensure close_notify never hides a signed suffix. -/
private def record : SemM U := do
  let p ← arg0W
  let i ← arg1W
  let adv ← carryInW 0
  let count ← carryInW 1
  let header ← consReadW p.toConsPtr
  let one ← literal 1
  let zero ← literal 0
  let maxLen ← literal 16624
  requireLeW one header.2
  requireLeW header.2 maxLen
  let j ← i +w one
  let more ← j <w count
  let i2 ← shlW i 1
  let i4 ← shlW i 2
  let index ← i2 +w i4
  let info ← adv +w index
  let kind ← consReadW info.toConsPtr
  let close ← literal 21
  let closed ← kind.2 === close
  let past ← more &&w closed
  trapWhenW past
  let rounded ← addKW header.2 63#64
  let chunks ← shrW rounded 6
  let leaves ← chunks +w one
  let k ← constW treeId
  let root ← callW k p leaves [one, zero, i, header.2]
  let result ← consReadW root.toConsPtr
  let cells ← shlW chunks 2
  let endPtr ← p +w cells
  let next ← addKW endPtr 2#64
  let ret ← consAllocW result.1 next
  pure ret.fromConsPtr

/-- Add 01 immediately after the last byte of the chunk. There are 8 words
of ciphertext, plus a ninth for the delimiter when all 64 bytes are used. -/
private def chunkWords (p bytes : U) : SemM (List U) := do
  let zero ← literal 0
  let one ← literal 1
  let count ← shrW bytes 3
  let tail ← lowW 3 bytes
  let shift ← shlW tail 3
  let pad ← powW shift 0 6 one
  let data ← cellsW p 0 4
  let mut words := []
  for j in [0:9] do
    let i ← literal j
    let last ← i === count
    let after ← count <w i
    let x := data.getD j zero
    withGuard last (requireLtW x pad)
    withGuard after (requireEqW x zero)
    let extra ← muxW last pad zero
    let w ← x ^w extra
    words := w :: words
  pure words.reverse

private def leaf : SemM U := do
  let p ← arg0W
  let i ← arg1W
  let r ← carryInW 0
  let len ← carryInW 1
  let one ← literal 1
  let chunk ← neZeroW i
  let header ← ~w chunk
  let hd ← withGuard header (do
    let h ← consReadW p.toConsPtr
    requireZeroFieldW 40 24 h.1
    let rounded ← addKW len 63#64
    let count ← shrW rounded 6
    let cells ← shlW count 2
    let endPtr ← p +w cells
    let tagPtr ← endPtr +w one
    let tag ← consReadW tagPtr.toConsPtr
    let d ← digest "pqtlsn/rhdr" [(32,r), (40,h.1), (64,tag.1), (64,tag.2)]
    answer d p)
  let ct ← withGuard chunk (do
    let j ← i -w one
    let offset ← shlW j 6
    let left ← len -w offset
    let fullSize ← literal 64
    let tail ← left <w fullSize
    let bytes ← muxW tail left fullSize
    let delta ← shlW j 2
    let q ← p +w delta
    let start ← q +w one
    let words ← chunkWords start bytes
    let d ← digest "pqtlsn/chunk" ([(32,r), (32,j)] ++ full words) false
    answer d p)
  muxW header hd ct

/-- Extract a 32-byte field at a fixed offset of the signed statement,
after the FIPS 204 context prefix of 21 bytes. -/
private def field (m : List U) (offset : Nat) : SemM (List U) := do
  let first := (21 + offset) / 8
  let bits := 8 * ((21 + offset) % 8)
  let w := (m.drop first).take 5
  let x ← if bits == 0 then pure w else shiftL bits w
  pure (x.take 4)

private def direction (req : Bool) (d count : U) (m : List U) : SemM Unit := do
  let zero ← literal 0
  let one ← literal 1
  let maxCount ← literal 65535
  requireLeW one count
  requireLeW count maxCount
  let secret ← cellsW d 0 2
  let commit ← digest (if req then "pqtlsn/cats" else "pqtlsn/sats") (full secret)
  let signed ← field m (if req then 222 else 190)
  sameL commit.wires signed
  let location ← cellsW d 7 2
  let k ← constW treeId
  let ptr ← callW k (location.getD 0 zero) count [zero, zero, location.getD 3 zero, count]
  let pair ← consReadW ptr.toConsPtr
  let endCell ← consReadW pair.2.toConsPtr
  requireEqW endCell.1 zero
  let root ← readD pair.1
  let sid ← field m 18
  let final ← digest (if req then "pqtlsn/req/v1" else "pqtlsn/resp/v1") (full sid ++ [(32,count)] ++ full root.wires)
  let expected ← field m (if req then 158 else 355)
  sameL final.wires expected

/-- The two books read one write-once arena. The signature arena follows
the call, aligned to an even cell. Cells 8195.1 and base-1 give the link
and record counts. -/
def entry : SemM U := do
  let n ← arg0W
  let t ← arg1W
  let zero ← literal 0
  let one ← literal 1
  let two ← literal 2
  let call ← literal 8192
  let info ← cellsW call 0 4
  let form := info.getD 6 zero
  requireLeW one form
  requireLeW form two
  let base := info.getD 7 zero
  let odd ← bit0W base
  trapWhenW odd
  requireZeroFieldW 32 32 base
  let counts ← base -w one
  let lens ← consReadW counts.toConsPtr
  let quorum ← literal 57
  let localPtr ← callW quorum n t [base]
  let ptr ← localPtr +w base
  let endorsed ← readD ptr
  let m ← cellsW base 128 26
  direction true (info.getD 1 zero) lens.1 m
  direction false (info.getD 0 zero) lens.2 m
  let second ← literal 4096
  let _ ← callRow0W RecordBook.callTextIds.table zero zero [zero]
  let _ ← callRow0W RecordBook.callStreamIds.table2 zero zero [second]
  let k ← literal RecordBook.ridBody
  let opened ← callW k call zero
  let root ← readD opened
  let out ← hashD endorsed root
  let ret ← allocD out
  pure ret.fromHashPtr

/-- Relocation emits (constant callee + constant offset). Fold those additions
so the row-0 reachability checker sees the same fixed targets. -/
private def staticCalls (src : SemSrc) : SemSrc := Id.run do
  let mut constants : Std.HashMap Nat Word := {}
  let mut i := 2 + src.ncarry
  let mut ops := []
  for op in src.ops do
    let folded := match op with
      | .add x y =>
        match constants[x]?, constants[y]? with
        | some a, some b => SOp.const (a + b)
        | _, _ => op
      | _ => op
    if let .const v := folded then
      constants := constants.insert i v
    ops := folded :: ops
    i := i + op.outs
  return { src with ops := ops.reverse }

def book : SemBook where
  name := "notarized_call"
  hashKind := .turboShake12
  rootMode := .arenaHashPtr
  srcs := RecordBook.callBook.srcs ++ (PanZk.Zkvm.FpPcsLink.relocate 57 Quorum.book).map staticCalls ++
    [SemM.regionC 75 "notarized_call" 1 0 entry, SemM.regionC 76 "pqtlsn_tree" 1 4 tree,
     SemM.regionC 77 "pqtlsn_record" 1 2 record, SemM.regionC 78 "pqtlsn_leaf" 1 2 leaf]

def emit (dir : String) : IO Unit := do
  unless PanZk.Zkvm.SemBookWP.checkBookAnchors book 75 && PanZk.Zkvm.SemBookWP.row0Once book 75 do
    let names := (book.srcs.filter fun x => (PanZk.Zkvm.SemBookWP.callScan x).dynamic).map SemSrc.name
    throw (IO.userError s!"notarized_call: table anchor check failed (dynamic regions: {names})")
  IO.FS.writeBinFile s!"{dir}/notarized_call.sembook" (encodeSemBook book)

end PanZk.WitnessedCall.Notarized
