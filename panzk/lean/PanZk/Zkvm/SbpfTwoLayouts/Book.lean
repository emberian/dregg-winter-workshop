-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfSparse
import PanZk.Zkvm.FpPcsLink
import PanZk.Zkvm.SolanaSquaredBook.Closed
import PanZk.Zkvm.MlDsaBook.Program
import PanZk.Zkvm.SolanaSquaredFold

/-! The sBPF evidence book of the counter's message and of SPL's TransferChecked, as it ran until the general book
(`SolanaSquaredSbpfEvidenceBook`) took its place. Nobody emits it. Its soundness, from here to `Svm.bpfExecute`
(`SolanaLift.SolanaSquaredSbpfEvidence`), is proved; the general book's is not yet. The machine's regions 0 to 23, the table of
opcodes and most helpers are the same in both.

A state child for posted, single-instruction invocations. The first
24 regions run the sparse machine. Each invocation gets its own even
cell base. No sparse region reads a table by physical row number
(`sparseCallBook_noLook`), so the producers can start at later rows.
The static opcode table (`opTable`, read by physical row `0..255`) is
checked once per stretch in `opTabBoth` (region 29) for both v0 (SPL)
and v3 (counter) and shared by all `1..64` runs. -/
namespace PanZk.Zkvm.SolanaSquared.SbpfTwoLayouts

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.MlDsaBook (xorL sameL keccakW)
set_option autoImplicit false

/-- The standalone entry has no carry and leaves both arguments unused.
Use `arg0` for `rOpen` (23) and `arg1` for `rDecode` (9), and remove the
per-run `rOpTab` call (checked once for both v0 and v3 by `opTabBoth` in
`entry`). Keep all original wire indices unchanged. -/
def repeatedEntry (entry : SemSrc) : SemSrc := Id.run do
  let mut ops := #[]
  for op in entry.ops do
    let mut out := op
    match op with
    | .callRow0 en target a b cs =>
      if target == SbpfChiplets.rOpTab then
        out := .const 0#64
      else if target == SbpfSparse.rOpen then
        out := .call en 0 a b cs false
      else if target == SbpfChiplets.rDecode then
        out := .call en 1 a b cs false
    | _ => pure ()
    ops := ops.push out
  return { entry with ops := ops.toList }

def repeatedSparse : SemBook :=
  let e := repeatedEntry SbpfSparse.sparseEntrySrc
  { SbpfSparse.sparseCallBook with srcs := e :: SbpfSparse.sparseCallBook.srcs.drop 1 }

abbrev Wire := W .u64
abbrev Words := List Wire
abbrev Part := Nat × Words

def k (n : Nat) := constW (BitVec.ofNat 64 n)

/-- Pure word encoding of a UTF-8 string, 8 little-endian bytes per word. -/
def literalWords (s : String) : Nat × List (BitVec 64) :=
  let bytes := s.toUTF8.data
  let count := (bytes.size + 7) / 8
  let ws := (List.range count).map fun i =>
    BitVec.ofNat 64 <| (List.range 8).foldl
      (fun acc j => acc + (bytes[8 * i + j]?.getD 0).toNat * 256 ^ j) 0
  (bytes.size, ws)

def constList : List (BitVec 64) → SemM Words
  | [] => pure []
  | c :: cs => do pure ((← constW c) :: (← constList cs))

def literal (s : String) : SemM Part := do
  let (n, ws) := literalWords s
  pure (n, ← constList ws)

def setXorW (i : Nat) (x : Wire) : Words → SemM Words
  | [] => pure []
  | w :: ws =>
    match i with
    | 0 => do pure ((← xorW w x) :: ws)
    | i + 1 => do pure (w :: (← setXorW i x ws))

def setW (i : Nat) (x : Wire) : Words → Words
  | [] => []
  | w :: ws =>
    match i with
    | 0 => x :: ws
    | i + 1 => w :: setW i x ws

def packWords (z : Wire) : Nat → Words → Words → SemM Words
  | _, [], acc => pure acc
  | atByte, x :: xs, acc => do
    let i := atByte / 8
    let shift := (atByte % 8) * 8
    let lo ← if shift == 0 then pure x else shlW x (UInt8.ofNat shift)
    let hi ← if shift == 0 then pure z else shrW x (UInt8.ofNat (64 - shift))
    let acc1 ← setXorW i lo acc
    let acc2 := setW (i + 1) hi acc1
    packWords z (atByte + 8) xs acc2

def packParts (z : Wire) : Nat → List Part → Words → SemM Part
  | len, [], acc => pure (len, acc.take ((len + 7) / 8))
  | len, (n, xs) :: ps, acc => do
    let acc' ← packWords z len xs acc
    packParts z (len + n) ps acc'

/-- Each part is packed separately, with unused high bits zero. Repack
without inserting any padding between parts. -/
def pack (parts : List Part) : SemM Part := do
  let z ← k 0
  let size := parts.foldl (fun n p => n + p.1) 0
  packParts z 0 parts (List.replicate ((size + 7) / 8 + 1) z)

def mkBlock (z : Wire) (words : Words) (off : Nat) (last : Bool) : Nat → Nat → SemM Words
  | _, 0 => pure []
  | j, n + 1 => do
    let x := words.getD (off + j) z
    let w ← if j == 16 && last then xorW x (← constW 0x8000000000000000#64) else pure x
    pure (w :: (← mkBlock z words off last (j + 1) n))

def absorbBlocks (domain len : Nat) (z : Wire) (words : Words) : Nat → Nat → Words → SemM Words
  | _, 0, st => pure st
  | i, n + 1, st => do
    let block ← mkBlock z words (17 * i) ((i + 1) * 136 ≥ len) 0 17
    let mixed ← xorL block st
    let st' ← if domain == 1 then keccakW mixed else permW mixed
    absorbBlocks domain len z words (i + 1) n st'

def sponge (domain : Nat) (parts : List Part) : SemM Words := do
  let (len, packed) ← pack (parts ++ [(1, [← k domain])])
  let z ← k 0
  let st ← absorbBlocks domain len z packed 0 ((len + 135) / 136) (List.replicate 25 z)
  return st.take 6 ++ [← andW (st.getD 6 z) (← k 65535)]

def frameParts : List Part → SemM (List Part)
  | [] => pure []
  | p :: ps => do
    let lenW ← k p.1
    pure ((8, [lenW]) :: p :: (← frameParts ps))

def framed (label : String) (parts : List Part) : SemM Words := do
  let msg ← frameParts ((← literal label) :: parts)
  sponge 31 msg

def idx (xs : Words) (i : Nat) : Wire := xs.getD i ⟨0⟩

def atCell (p : Wire) (i : Nat) := addKW p (BitVec.ofNat 64 i)

def zeroD (z : Wire) : DW := ⟨z,z,z,z⟩

def dictionary (dict i : Wire) : SemM (Wire × Wire × Wire) := do
  let atRow ← dict +w (← shlW i 1)
  let (tagged, old) ← consReadW atRow.toConsPtr
  let (last, _) ← consReadW (← atCell atRow 1).toConsPtr
  let (_, new) ← consReadW (← dict +w (← shlW last 1)).toConsPtr
  return (← andW tagged (← constW (~~~7#64)), old, new)

/-- Check both the v0 (SPL) and v3 (counter) opcode tables once per stretch.
`opTable` is read by physical row (`0..255`), so sharing one pass across all
`1..64` runs avoids overflowing row 255 and removes 256 lanes per extra run. -/
def opTabBoth : SemM Wire := do
  let i ← arg0W
  let tabV0 ← arg1W
  let tabV3 ← carryInW 0
  let row ← treadW i SbpfChiplets.opTable (.shift 0) 4
  let z ← k 0
  let (h0, _) ← consReadW (← tabV0 +w i).toConsPtr
  let (h3, _) ← consReadW (← tabV3 +w i).toConsPtr
  requireEqW h0 (row.getD 0 z)
  requireEqW h3 (row.getD 3 z)
  let more ← i <w (← k 255)
  sem_if more then
    callNextW (← k 29) (← atCell i 1) tabV0 [tabV3]
  else
    pure z

def inputIndexGo (pos : Wire) : Nat → List Nat → Wire → W .mask → SemM (Wire × W .mask)
  | _, [], off, pad => return (← pos -w off, pad)
  | j, whereAt :: rest, off, pad => do
    let lo ← k (whereAt + 1280 * j)
    let hi ← k (whereAt + 1280 * (j + 1))
    let after ← hi <=w pos
    let pad' ← pad ||w (← (← lo <=w pos) &&w (← pos <w hi))
    let off' ← muxW after (← k (1280 * (j + 1))) off
    inputIndexGo pos (j + 1) rest off' pad'

/-- Each account has a 10240-byte expansion gap before rent_epoch.
Compress it out of the advice and require every read there to start at
zero. The index in this loop is always in *uncompressed* word units. -/
def inputIndex (pos : Wire) (gaps : List Nat) : SemM (Wire × W .mask) := do
  let z ← k 0
  inputIndexGo pos 0 gaps z (← neZeroW z)

/-- Check the account projection at every dictionary address. The sparse
entry enforces the strictly increasing addresses and last-use pointers.
No dense sweep over untouched stack, heap or expansion words is needed. -/
def touches : SemM Wire := do
  let i ← arg0W
  let n ← arg1W
  let dict ← carryInW 0
  let dense ← carryInW 1
  let ver ← carryInW 2
  let (addr, old, new) ← dictionary dict i
  let z ← k 0
  let isInput ← (← shrW addr 32) === (← k 4)
  let pos ← shrW (← andW addr (← k 0xffffffff)) 3
  let (a, pa) ← inputIndex pos [17,29]
  let (b, pb) ← inputIndex pos [33,56,89,101]
  let spl ← isZeroW ver
  let padded ← muxW spl pb pa
  let ba ← muxW spl b a
  let limit ← muxW spl (← k 109) (← k 36)
  let inBound ← (ba <w limit)
  let active ← (← isInput &&w (← notW padded)) &&w inBound
  let j ← muxW active ba z
  let (before, after) ← consReadW (← dense +w j).toConsPtr
  requireEqW old (← muxW active before z)
  requireEqW new (← muxW active after new)
  let dig ← hashD (dwAt 5) ⟨addr,old,new,i⟩
  let next ← atCell i 1
  sem_if (← next <w n) then
    callNextW (← k 26) next n ([dict,dense,ver] ++ dig.wires)
  else
    return (← allocD dig).fromHashPtr

/-- The changed data words must actually occur in the sorted dictionary.
A comparison over just the present words would also admit a fictitious
change to an absent word. -/
def written (dict n i : Wire) (word : Nat) : SemM Unit := do
  requireLtW i n
  let (addr, _, _) ← dictionary dict i
  requireEqW addr (← k (0x400000000 + 8*word))

def dataHash (owner : DW) (data : Part) : SemM DW := do
  return headD (← framed "solana-squared.account/v1" [(32, owner.wires), (1,[← k 0]), data])

def payerPair (payer : DW) (lam : Wire) (zero : DW) : SemM DW := do
  let one ← k 1
  let empty ← dataHash zero (0, [])
  let before ← lam +w (← constW feeW)
  requireLtW lam before
  requireLtW before (← k (2^62))
  chainM zero [← walletM zero empty payer one before, ← walletM zero empty payer one lam]

def accountsGo (dense : Wire) (muts : List Nat) : Nat → Nat → SemM (Words × Words)
  | _, 0 => pure ([], [])
  | i, n + 1 => do
    let (a, b) ← consReadW (← atCell dense i).toConsPtr
    unless muts.contains i do requireEqW a b
    let (as, bs) ← accountsGo dense muts (i + 1) n
    pure (a :: as, b :: bs)

/-- The legacy serialization, except for the all-zero expansion space.
The account headers are scratch after entry. Deserialization keeps only
owner, lamports, length and data, all checked here. -/
def accounts (dense : Wire) (spl : Bool) : SemM (Words × Words) :=
  accountsGo dense (if spl then [1,20,34,57,76,90] else [1,16,18]) 0 (if spl then 109 else 36)

def checkAccount (a : Words) (start len flags : Nat) (owner : DW) : SemM Unit := do
  requireEqW (idx a start) (← k flags)
  sameD (headD (a.drop (start+5))) owner
  requireLtW (idx a (start+9)) (← k (2^62))
  requireEqW (idx a (start+10)) (← k len)
  requireEqW (idx a (start+11+(len+7)/8)) (← constW 0xffffffffffffffff#64)

def tokenPair (zero mint program : DW) (a b : Words) (asset : Wire) (start : Nat) : SemM DW := do
  checkAccount a start 165 0x100ff program
  let key := headD (a.drop (start+1))
  let lam := idx a (start+9)
  let data := (a.drop (start+11)).take 21
  sameD (headD data) mint
  requireLtW (idx data 20) (← k (2^40))
  -- State = initialized, is_native = None.
  requireEqW (← shrW (idx data 13) 32) (← k 1)
  requireEqW (← andW (idx data 14) (← k 255)) zero.a
  let digest ← dataHash program (165, data.set 8 zero.a)
  let tok := fun xs => do
    let amount := idx xs (start+19)
    requireLtW amount (← k (2^62))
    tokensM zero key digest (← k 2) lam asset amount
  chainM zero [← tok a, ← tok b]

def mintPair (zero mint program : DW) (a : Words) (asset : Wire) : SemM DW := do
  checkAccount a 34 82 0xff program
  let data := (a.drop 45).take 11
  let l ← andW (idx data 4) (← k 0xffffffff)
  let h ← andW (idx data 5) (← k 0xffffffff00000000)
  let supply ← orW (← shrW (idx data 4) 32) (← shlW (idx data 5) 32)
  requireLtW supply (← k (2^62))
  requireLtW (idx data 10) (← k 65536)
  let digest ← dataHash program (82, (data.set 4 l).set 5 h)
  let leaf ← chainM zero [mint,digest,⟨← k 3,idx a 43,asset,supply⟩,zero,zero,zero]
  chainM zero [leaf, leaf]

def tokenId : SemM DW := do
  return ⟨← k 0x93a165d7e1f6dd06, ← k 0xac79ebce46e1cbd9,
    ← k 0x91375b5fed85b41c, ← k 0xa900ff7e85f58c3a⟩

/-- One canonical bare legacy message, with the only signer at index zero.
SSQPLD01 is the V3 inbox domain. Its hash uses 24 rounds. -/
def posted (spl : Bool) (keys : List DW) (program life : DW)
    (ix : Part) (pairs : List DW) (slot : Wire) : SemM Wire := do
  let z ← k 0
  let zero := zeroD z
  let head ← k (if spl then 0x05020001 else 0x03010001)
  let advice : Part ← if spl then pure (8,[← k 0x0a00020301040401]) else pure (6,[← k 0x010001020201])
  let ks := (keys ++ [program, life]).map fun d => (32,d.wires)
  let payload ← sponge 1 ([(← literal "SSQPLD01"), (4,[head])] ++ ks ++ [advice,ix])
  let tx ← chainM zero ((← hashD (headD payload) zero) :: keys)
  let write : DW := ⟨← k 6,z,z,z⟩
  let fee ← constW feeW
  let claim ← chainM zero ([tx, ⟨← k 10,z,z,z⟩] ++ pairs.flatMap (fun d => [write,d]) ++
    [⟨← k 9,fee,slot,z⟩])
  return (← allocD claim).fromHashPtr

def guestPair (program key payer zero : DW) (lam mark old new : Wire) : SemM DW := do
  let leaf := fun v => do
    let digest ← framed "solana-squared.guest/v1" [(8,[mark]),(32,program.wires),(40,payer.wires ++ [v])]
    walletM zero (headD digest) key (← k 1) lam
  chainM zero [← leaf old, ← leaf new]

def apartList (key : DW) : List DW → SemM Unit
  | [] => pure ()
  | other :: rest => do apartM key other; apartList key rest

def apartKeys (fixed : List DW) : List DW → List DW → SemM Unit
  | [], _ => pure ()
  | key :: rest, prev => do
    apartList key (fixed ++ prev)
    apartKeys fixed rest (prev ++ [key])

/-- The program id, account flags and instruction bytes are shared by the
transaction and serialized input. No second copy of the message is trusted. -/
def project (spl : Bool) : SemM Wire := do
  let p ← arg0W
  let dict ← arg1W
  let n ← carryInW 0
  let advice ← cellsM p 5
  let nonce := idx advice 3
  let slot := idx advice 2
  let amount := idx advice 6
  let decimals := idx advice 7
  let prefixWords ← cellsM (← k 4) 2
  let life : DW := ⟨idx prefixWords 1, idx prefixWords 2, idx prefixWords 3, nonce⟩
  let (a,b) ← accounts (← atCell p 5) spl
  let program := headD (← cellsM (← k (if spl then 20 else 11)) 2)
  let payerAt := if spl then 90 else 18
  let payer := headD (a.drop (payerAt+1))
  let src := headD (a.drop 2)
  let z ← k 0
  let zero := zeroD z
  let keys := if spl then [payer,src,headD (a.drop 58),headD (a.drop 35)] else [payer,src]
  let counter := headD (← cellsM (← k 11) 2)
  let token ← tokenId
  let bridge := headD (← literal "SolanaSquared bridge program v1.").2
  apartKeys [zero,counter,token,bridge] keys []
  checkAccount a payerAt 0 0x101ff zero
  let feePair ← payerPair payer (idx a (payerAt+9)) zero
  requireEqW (idx a 0) (← k (if spl then 4 else 2))
  let ix ← if spl then do
      requireLtW decimals (← k 256)
      pack [(1,[← k 12]), (8,[amount]), (1,[decimals])]
    else do
      requireLtW z amount
      requireLtW amount (← k 256)
      pure (1,[amount])
  let tailWords ← pack [(8,[← k ix.1]), ix, (32,program.wires)]
  sameL (a.drop (payerAt+12)) tailWords.2
  if spl then
    written dict n (idx advice 8) 20
    written dict n (idx advice 9) (76+2*1280)
    let mint := headD (a.drop 35)
    let entry ← chainM zero [mint, ⟨← k 2,z,z,z⟩]
    requireLtW z entry.a
    trapWhenW (← (← shrW entry.a 48) === (← k 0x351d))
    sameD (headD (a.drop 16)) payer
    let s ← tokenPair zero mint program a b entry.a 1
    let d ← tokenPair zero mint program a b entry.a 57
    let m ← mintPair zero mint program a entry.a
    posted true keys program life ix [feePair,s,d,m] slot
  else
    written dict n (idx advice 8) 16
    checkAccount a 1 40 0x100ff program
    sameD (headD (a.drop 12)) payer
    let pair ← guestPair program src payer zero (idx a 10) (idx advice 5) (idx a 16) (idx b 16)
    posted false keys program life ix [feePair,pair] slot

def smear : List UInt8 → Wire → SemM Wire
  | [], v => pure v
  | s :: ss, v => do smear ss (← v ||w (← shrW v s))

/-- For n bytes (slots for code), the number of leaves is the least
power of two covering all pages, with one leaf even for an empty image. -/
def leaves (n : Wire) (shift : UInt8) : SemM Wire := do
  let z ← k 0
  let v0 ← shrW (← muxW (← isZeroW n) z (← n -w (← k 1))) shift
  atCell (← smear [1,2,4,8,16,32] v0) 1

def programRoot (base : Wire) (hdr : Words) (spl : W .mask) (gaps stk text : Wire) : SemM DW := do
  let ver := idx hdr 1
  let entryPc := idx hdr 2
  let slots := idx hdr 3
  let roLen := idx hdr 6
  let ri ← muxW spl (← k 22) (← k 13)
  let image ← cellsM ri 7
  sameL (image.take 4) [ver,slots,entryPc,roLen]
  let roots ← cellsM (← base +w (idx hdr 4)) 4
  sameL ((image.drop 4).take 8) roots
  requireEqW (idx image 12) stk
  requireEqW (idx image 13) text
  let codeTag ← shlW (← leaves slots 3) 1
  let ro ← leaves roLen 6
  let roTag ← ro +w (← shlW ro 1)
  sameL ((hdr.drop 52).take 2) [codeTag,roTag]
  let top ← hashD (headD roots) (headD (roots.drop 4))
  let rtag2 ← (← shlW roTag 1) +w gaps
  let seed ← hashD ⟨codeTag,ver,slots,entryPc⟩ ⟨roLen,idx hdr 36,idx hdr 37,rtag2⟩
  hashD seed top

/-- Reconstruct the successful execution root. The empty invocation tape
still has one terminator cell. There is no recursive callee in this book. -/
def executionRoot (program words : DW) (stk len cu n z : Wire) : SemM DW := do
  let zero := zeroD z
  let one ← k 1
  let h0 ← hashD ⟨← constW SbpfZkExec.domSbpfRegs,← k 0x400000000,z,z⟩ zero
  let h1 ← hashD h0 ⟨z,z,← k 0x200001000,z⟩
  let regs ← hashD h1 ⟨stk,← k 32768,len,one⟩
  let dom ← constW SbpfChiplets.domSbpfCalls
  let tape ← hashD (← hashD ⟨dom,z,z,z⟩ zero) ⟨one,dom,z,z⟩
  let both ← hashD (← hashD program regs) (← hashD words tape)
  hashD (← hashD both ⟨← constW SbpfSparse.domSparse,z,cu,n⟩) zero

def runOne : SemM Wire := do
  let p ← arg0W
  let remaining ← arg1W
  let tabV0 ← carryInW 4
  let tabV3 ← carryInW 5
  let (base,next) ← consReadW p.toConsPtr
  let (cu,_) ← consReadW (← atCell p 2).toConsPtr
  requireLtW cu (← k 200001)
  let z ← k 0
  let one ← k 1
  let zero := zeroD z
  requireEqW (← andW base one) z
  requireLtW base (← k (2^31))
  let hdr ← cellsM base 31
  let ver := idx hdr 1
  let spl ← isZeroW ver
  requireEqW ver (← muxW spl z (← k 3))
  let wantTab ← muxW spl tabV0 tabV3
  requireEqW (← base +w (idx hdr 25)) wantTab
  let n := idx hdr 18
  requireLtW z n
  let dict ← base +w (idx hdr 19)
  let len ← muxW spl (← k (8*(103+4*1280)+42)) (← k (8*(31+2*1280)+33))
  let text := idx hdr 36
  let roBase ← muxW spl (← k 0x100000000) z
  let gaps ← muxW spl one z
  let stk := idx hdr 39
  requireLtW z stk
  requireLtW stk (← k 262145)
  requireEqW (← andW stk (← k 4095)) z
  sameL ((hdr.drop 37).take 6) [roBase,gaps,stk,← k 32768,len,one]
  requireEqW (idx hdr 24) (← k 200000)
  requireEqW (idx hdr 45) one
  sameL (hdr.drop 58) zero.wires
  sameL ((hdr.drop 8).take 10) ([← k 0x400000000] ++ List.replicate 8 z ++ [← k 0x200001000])
  let program ← programRoot base hdr spl gaps stk text
  let ret ← callW z (← k SbpfSparse.rOpen) (← k SbpfChiplets.rDecode) [base]
  let sparse ← readD (← base +w ret)
  let rows ← callW (← k 26) z n ([dict,← atCell p 5,ver] ++ zero.wires)
  sameD sparse (← executionRoot program (← readD rows) stk len cu n z)
  let shape ← muxW spl (← k 28) (← k 27)
  let claim ← readD (← callW shape p dict [n])
  let after ← hashD (dwAt 2) claim
  let left ← remaining -w one
  sem_if (← neZeroW left) then
    callNextW (← k 25) next left (after.wires ++ [tabV0, tabV3])
  else do
    requireEqW next z
    return (← allocD after).fromHashPtr

def programName (image : Words) : SemM Words :=
  framed "solana-squared.program/v2"
    (((List.range 4).map fun i => (32,(image.drop (4*i)).take 4)) ++ [(8,[idx image 16]), (8,[idx image 17])])

/-- A two-entry manifest for both instruction layouts. The key is common
across vaults and programs. The instance binds the two program images. -/
def entry : SemM Wire := do
  let z ← k 0
  let (count,first) ← consReadW z.toConsPtr
  requireLtW z count
  requireLtW count (← k 65)
  let op ← k 1
  let _ ← hereM op (dwAt 6) z
  let opening ← cellsM op 7
  let counter ← cellsM (← k 11) 9
  let spl ← cellsM (← k 20) 9
  let (profile,features) ← consReadW (← k 29).toConsPtr
  requireLtW profile (← k 4)
  requireEqW features z
  let (tabV0,tabV3) ← consReadW (← k 30).toConsPtr
  requireLtW tabV0 (← k (2^31 - 256))
  requireLtW tabV3 (← k (2^31 - 256))
  let _ ← callW (← k 29) z tabV0 [tabV3]
  requireEqW (idx counter 4) (← k 3)
  requireEqW (idx spl 4) z
  let token ← tokenId
  sameD (headD spl) token
  apartM (headD counter) token
  apartM (headD counter) (zeroD z)
  apartM (headD counter) (headD (← literal "SolanaSquared bridge program v1.").2)
  let programs ← pack [(50,← programName counter), (50,← programName spl)]
  let rent : Part := (17, [← k 0xa0f, ← k 0x3ff0000000000000, ← k 50])
  let chainName ← framed "solana-squared.chain/v1"
    [(50,opening.take 7), (0,[]), (0,[]), programs, (32,token.wires), (1,[profile]), rent]
  sameL chainName (opening.drop 7)
  let post ← callW (← k 25) first count ((dwAt 2).wires ++ [tabV0, tabV3])
  let out ← consAllocW count z
  return (← consAllocW post out.fromConsPtr).fromConsPtr

def entrySrc : SemSrc := SemM.regionC 24 "evidence" 1 8 entry
def runOneSrc : SemSrc := SemM.regionC 25 "run" 1 6 runOne
def touchesSrc : SemSrc := SemM.regionC 26 "touches" 1 7 touches
def counterSrc : SemSrc := SemM.regionC 27 "counter" 1 1 (project false)
def transferCheckedSrc : SemSrc := SemM.regionC 28 "transfer_checked" 1 1 (project true)
def opTabBothSrc : SemSrc := SemM.regionC 29 "op_table_pair" 1 1 opTabBoth

def sbpfEvidenceBook : SemBook :=
  { name := "solana_squared_sbpf_evidence"
    hashKind := .turboShake12
    rootMode := .arenaHashPtr
    srcs := FpPcsLink.relocate 0 repeatedSparse ++
      [entrySrc, runOneSrc, touchesSrc, counterSrc, transferCheckedSrc, opTabBothSrc] }

end PanZk.Zkvm.SolanaSquared.SbpfTwoLayouts
