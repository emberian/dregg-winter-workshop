-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredMosaicLeg
import PanZk.Zkvm.MlDsaBook.Program
import PanZk.Zkvm.ScoringDealer

/-!
Five lane 18 entries for a 44-word finality account. The Ethereum
checkpoint, single requested Base height, centre and deadline come from
the opening. The contract implementations, pool and feed are pinned.
Header and trie lengths, branch masks, key positions and all roots are
verified from the tape. Embedded trie children are unsupported.
These books have executable differential checks. A refinement theorem
remains open.
-/
namespace PanZk.Zkvm.CanonicalBaseLeg

open SemVmRegionsEmit SemVmState SemDsl SolanaSquared.Book
open SolanaSquared.MosaicLeg (Wire readWordsGo packOuts commit)
open MlDsaBook (allW sameL xorL keccakW)

set_option autoImplicit false

def lit (n : Nat) : SemM Wire := constW (w64 n)

def checkPre (xs : List Wire) (z : Wire) : SemM Unit := do
  sameD (dwAt 2) (← commit (xs.take 44) z)

def finish (xs post : List Wire) (z : Wire) : SemM Wire := do
  packOuts (← commit post z) ([z,z,z] ++ (xs.drop 44).take 14) z

def byteAt (w : Nat → Wire) (i : Nat) : SemM Wire := do
  let x ← shrW (w (i / 8)) (UInt8.ofNat (8 * (i % 8)))
  andW x (← lit 255)

/-- Quantize the canonical density at its 65 ticks. The dealer basis is
translation invariant and all knots are multiples of 25 dollars. Compute
each row at book emission and select it from the authenticated price. -/
def row (i : Nat) : List Nat :=
  let knots := [0,0,0,0,20,28,32,32,32,36,44,64,64,64,64]
  let b := ScoringDealer.bsplineBasisQ62 knots 3 (Int.ofNat i)
  let through := fun j => (b.take j).sum * 2^27 / 2^62
  (List.range 11).map fun j => through (j+1) - through j

def partition (centre value : Wire) : SemM (List Wire) := do
  let lo ← subW centre (← lit 800000000)
  let mut paid ← (row 0).mapM lit
  for i in List.range 64 do
    let threshold ← addW lo (← lit ((i+1)*25000000))
    let above ← threshold <=w value
    let next := row (i+1)
    let prev := row i
    paid ← ((List.range 11).zip paid).mapM fun (j, old) => do
      if prev[j]? == next[j]? then pure old
      else muxW above (← lit (next[j]?.getD 0)) old
  return paid

def outcome : SemM Wire := do
  let z ← lit 0
  let a ← readWordsGo #[] (List.range 30)
  let xs := a.toList
  let w := fun i => a[i]?.getD z
  checkPre xs z
  requireEqW (w 59) z
  requireLeW (← lit 800000000) (w 5)
  requireLeW (w 5) (← lit (2^63 - 1 - 800000000))
  let flags := w 8
  let slot := w 49
  let expired ← w 7 <=w slot
  let observed ← orW (← flags === (← lit 11)) (← flags === (← lit 15))
  requireW (← orW expired observed)
  requireLeW (w 6) slot
  requireLtW flags (← lit 16)
  let mut nonce := z
  for i in List.range 4 do
    nonce ← addW nonce (← andW (← shrW flags (UInt8.ofNat i)) (← lit 1))
  requireEqW (w 48) nonce
  let action ← muxW expired (← lit 32) (← lit 16)
  requireEqW (w 58) action
  let paid ← partition (w 5) (w 32)
  let share := fun (i : Nat) => i * 2^27 / 11
  let vector ← ((List.range 11).zip paid).mapM fun (j, amount) => do
    muxW expired (← lit (share (j+1) - share j)) amount
  let doneFlags ← orW flags action
  finish xs (xs.take 8 ++ [doneFlags] ++ (xs.drop 9).take 24 ++ vector) z

/-- One shared permutation region. Return a linked list, so that callers need
no assumption about where the arena puts consecutive allocations. -/
def perm : SemM Wire := do
  let result ← keccakW (MlDsaBook.carried 0 25)
  SolanaSquared.MosaicLeg.packOutsGo (← lit 0) result.reverse

def unpack (p : Wire) : Nat → SemM (List Wire)
  | 0 => pure []
  | n+1 => do
    let (x, next) ← consReadW p.toConsPtr
    return x :: (← unpack next n)

def digest (raw : List Wire) (len : Nat) : SemM (List Wire) := do
  let z ← lit 0
  let blocks := len / 136 + 1
  let mut st := List.replicate 25 z
  for i in List.range blocks do
    let mut chunk := []
    for j in List.range 17 do
      let pos := i * 17 + j
      let mut value := raw[pos]?.getD z
      if pos == len / 8 then
        let mask := 2 ^ (8 * (len % 8))
        requireLtW value (← lit mask)
        value ← orW value (← lit mask)
      if pos + 1 == blocks * 17 then value ← orW value (← lit (2^63))
      chunk := value :: chunk
    let input ← xorL chunk.reverse st
    let p ← callW (← lit 1) z z input
    st ← unpack p 25
  return st.take 4

def getByte (xs : List Wire) (i : Nat) : SemM Wire := do
  let z ← lit 0
  byteAt (fun j => xs[j]?.getD z) i

def bytesBE (value size : Nat) : SemM (List Wire) :=
  (List.range ((size+7)/8)).mapM fun i =>
    lit ((List.range 8).foldl (fun w j =>
      let k := i*8+j
      if k < size then w + (value / 256^(size-1-k) % 256) * 256^j else w) 0)

def keyOf (value size : Nat) : SemM (List Wire) := do digest (← bytesBE value size) size

/-- Word and byte offsets into the input arena. A variable byte shift
uses three constant shifts, selected by the three low offset bits. -/
def plus (x : Wire) (n : Nat) := addKW x (w64 n)

def load (i : Wire) : SemM Wire := do
  let (lo,hi) ← consReadW (← shrW i 1).toConsPtr
  muxW (← bit0W i) hi lo

def bytesDown (lo hi i : Wire) : SemM Wire := do
  let mut a := lo
  let mut b := hi
  for k in List.range 3 do
    let cut ← bit0W (← shrW i k.toUInt8)
    let bits := 8 * 2^k
    a ← muxW cut (← orW (← shrW a bits.toUInt8) (← shlW b (64-bits).toUInt8)) a
    b ← muxW cut (← shrW b bits.toUInt8) b
  return a

def word (p : Wire) (off := 0) : SemM Wire := do
  let addr ← plus p off
  let i ← shrW addr 3
  bytesDown (← load i) (← load (← plus i 1)) addr

def octet (p : Wire) (off := 0) : SemM Wire := do
  let addr ← plus p off
  andW (← bytesDown (← load (← shrW addr 3)) (← lit 0) addr) (← lit 255)

def tag (p : Wire) (off n : Nat) : SemM Unit := do
  requireEqW (← octet p off) (← lit n)

def rootAt (p : Wire) (off := 0) : SemM (List Wire) :=
  (List.range 4).mapM fun i => word p (off+8*i)

def be (p : Wire) (off count : Nat) : SemM Wire := do
  let mut x ← lit 0
  for j in List.range count do
    x ← orW (← shlW x 8) (← octet p (off+j))
  return x

def pack (xs : List Wire) : SemM Wire := do
  SolanaSquared.MosaicLeg.packOutsGo (← lit 0) xs.reverse

/-- Keccak on a variable number of bytes. The last invocation absorbs
the padding even when the byte count was exactly a multiple of 136.
At most 17 extra words are read. The tape has a guard of 18 words. -/
def sponge : SemM Wire := do
  let p ← arg0W
  let n ← arg1W
  let z ← lit 0
  let one ← lit 1
  let mut pad := one
  for k in List.range 3 do
    pad ← muxW (← bit0W (← shrW n k.toUInt8)) (← shlW pad (8*2^k : Nat).toUInt8) pad
  let mask ← subW pad one
  let stop ← shrW n 3
  let more ← (← lit 136) <=w n
  let raw ← MlDsaBook.fromW (← bit0W p) (← MlDsaBook.cellsW (← shrW p 1) 0 9) 17
  let input ← raw.zipIdx.mapM fun (x,k) => do
    let i ← lit k
    let last ← i === stop
    let tail ← orW pad (← andW mask x)
    let v ← muxW last tail (← muxW (← i <w stop) x z)
    if k == 16 then muxW more v (← orW v (← lit (2^63))) else pure v
  let args ← xorL input (MlDsaBook.carried 0 25)
  let state ← unpack (← callW (← lit 1) z z args) 25
  let ret ← pack (state.take 4)
  MlDsaBook.loopW 2#64 more (← plus p 17) (← subKW n 136#64) state ret

/-- A length-prefixed, little-endian packed byte string. Return the next
word position, the byte address of the body, and its byte length. -/
def blob (p : Wire) (root : List Wire) (limit : Nat) : SemM (Wire × Wire × Wire) := do
  let n ← load p
  let start ← plus p 1
  let z ← lit 0
  requireLtW z n
  requireLeW n (← lit limit)
  let digestPtr ← callW (← lit 2) start n (List.replicate 25 z)
  sameL root (← unpack digestPtr 4)
  return (← addW start (← shrW (← plus n 7) 3), ← shlW start 3, n)

/-- Canonical RLP item of at most 65535 bytes, no long form for a
short value and no redundant length or single-byte prefix. -/
def item (p : Wire) (list := false) : SemM (Wire × Wire × Wire) := do
  let z ← lit 0
  let b ← octet p
  let base := if list then 192 else 128
  requireLeW b (← lit (base+57))
  if list then requireLeW (← lit 192) b
  let single ← b <w (← lit 128)
  let long ← (← lit (base+55)) <w b
  let two ← b === (← lit (base+57))
  let byte ← octet p 1
  let len ← muxW two (← be p 1 2) byte
  requireW (← orW (← notW long) (← (← lit 55) <w len))
  requireW (← orW (← notW two) (← z <w byte))
  if !list then requireW (← orW (← notW (← b === (← lit 129))) (← (← lit 128) <=w byte))
  let off ← muxW single z (← muxW two (← lit 3) (← muxW long (← lit 2) (← lit 1)))
  let n ← muxW single (← lit 1) (← muxW long len (← subW b (← lit base)))
  let data ← addW p off
  return (← addW data n, data, n)

def listBody (p n : Wire) : SemM Wire := do
  let (endPos,data,_) ← item p true
  requireEqW endPos (← addW p n)
  return data

def numeric (data len : Wire) : SemM Wire := do
  let z ← lit 0
  requireLeW len (← lit 8)
  requireW (← orW (← len === z) (← z <w (← octet data)))
  let mut x := z
  for i in List.range 8 do
    let next ← orW (← shlW x 8) (← octet data i)
    x ← muxW (← (← lit i) <w len) next x
  return x

/-- The supported fork has 12 to 32 header items. Check every tag and
bound, including the optional suffix, but interpret only the fields
used by state::header. -/
def headerFields : SemM Wire := do
  let p ← arg0W
  let endPos ← arg1W
  let i ← carryInW 0
  let (next,data,n) ← item p
  requireLeW next endPos
  let mut number ← carryInW 1
  let mut root ← carryInW 2
  let num ← i === (← lit 8)
  let time ← i === (← lit 11)
  let value ← withGuard (← orW num time) (numeric data n)
  number ← muxW num value number
  let state ← i === (← lit 3)
  requireW (← orW (← notW (← orW (← i === (← lit 0)) state)) (← n === (← lit 32)))
  root ← muxW state data root
  let more ← next <w endPos
  requireW (← orW more (← (← lit 11) <=w i))
  requireLtW i (← lit 32)
  let stamp ← muxW time value (← carryInW 3)
  let ret ← pack [number,root,stamp]
  MlDsaBook.loopW 3#64 more next endPos [← plus i 1,number,root,stamp] ret

def blockHeader (p : Wire) (hash : List Wire) : SemM (Wire × Wire × List Wire × Wire) := do
  let (next,data,n) ← blob p hash 4096
  let first ← listBody data n
  let z ← lit 0
  let ret ← callW (← lit 3) first (← addW data n) [z,z,z,z]
  let (number,rest) ← consReadW ret.toConsPtr
  let (root,r) ← consReadW rest.toConsPtr
  let (stamp,_) ← consReadW r.toConsPtr
  return (next,number,← rootAt root,stamp)

/-- Select the requested big-endian nibble of the secure key. -/
def secureNibble (key : List Wire) (depth : Wire) : SemM Wire := do
  let index ← shrW depth 4
  let mut value ← lit 0
  for (x,i) in key.zipIdx do
    value ← muxW (← index === (← lit i)) x value
  let b ← bytesDown value (← lit 0) (← shrW depth 1)
  andW (← muxW (← bit0W depth) b (← shrW b 4)) (← lit 15)

/-- Each secure branch item is either empty or a 32-byte hash. Its
occupancy is inferred from its authenticated tag. No branch positions,
depth or masks are fixed by the verifier. -/
def branch : SemM Wire := do
  let mut p ← arg0W
  let endPos ← arg1W
  let index ← carryInW 0
  let missing ← carryInW 1
  let mut target ← lit 0
  for j in List.range 16 do
    let b ← octet p
    let present ← b === (← lit 160)
    requireW (← orW present (← b === (← lit 128)))
    let here ← index === (← lit j)
    let want ← missing === (← lit 0)
    requireW (← orW (← notW here) (← present === want))
    target ← muxW here (← plus p 1) target
    p ← addW p (← muxW present (← lit 33) (← lit 1))
  requireEqW (← plus p 1) endPos
  tag p 0 128
  return target

/-- Compare a compact segment nibble by nibble. The caller has
already checked the end bound and the odd/even marker. -/
def segment : SemM Wire := do
  let p ← arg0W
  let i ← arg1W
  let depth ← carryInW 0
  let left ← carryInW 1
  let bad ← carryInW 2
  let key := MlDsaBook.carried 3 4
  let b ← octet (← addW p (← shrW i 1))
  let digit ← muxW (← bit0W i) (← andW b (← lit 15)) (← shrW b 4)
  let mismatch ← orW bad (← xorW digit (← secureNibble key depth))
  let more ← (← lit 1) <w left
  MlDsaBook.loopW 5#64 more p (← plus i 1) ([← plus depth 1,← subKW left 1#64,mismatch] ++ key) mismatch

/-- Each branch advances one nibble. A compact path advances the number
of nibbles in its authenticated RLP item. Only a divergent compact path,
an empty branch child or an empty trie may supply a missing value.
All offsets start at word 59 and can advance by at most 65 bounded
blobs per path. A length never enters address arithmetic unchecked. -/
def walk : SemM Wire := do
  let p ← arg0W
  let left ← arg1W
  let depth ← carryInW 0
  let root := MlDsaBook.carried 1 4
  let key := MlDsaBook.carried 5 4
  let z ← lit 0
  let (next,raw,len) ← blob p root 532
  requireW (← orW (← depth === z) (← (← lit 32) <=w len))
  let body ← listBody raw len
  let endPos ← addW raw len
  let more ← (← lit 1) <w left
  let (second,compact,n) ← item body
  let (stop,value,size) ← item second
  let pair ← stop === endPos
  let fork ← notW pair
  let index ← secureNibble key depth
  requireW (← orW pair (← depth <w (← lit 64)))
  let absent ← muxW more z (← lit 1)
  let ptr ← withGuard fork (callW (← lit 4) body endPos [index,absent])
  let (pos,payload) ← withGuard pair do
    requireLtW z n
    let first ← octet compact
    let flag ← shrW first 4
    requireLeW flag (← lit 3)
    let odd ← bit0W flag
    requireW (← orW odd (← (← andW first (← lit 15)) === z))
    let offset ← muxW odd (← lit 1) (← lit 2)
    let digits ← subW (← shlW n 1) offset
    let finishAt ← addW depth digits
    requireLeW finishAt (← lit 64)
    let leaf ← (← lit 2) <=w flag
    let any ← z <w digits
    requireW (← orW leaf any)
    let different ← withGuard any (callW (← lit 5) compact offset ([depth,digits,z] ++ key))
    let equal ← orW (← notW any) (← different === z)
    requireW (← orW (← notW leaf) (← finishAt === (← lit 64)))
    requireW (← orW leaf (← size === (← lit 32)))
    requireLtW z size
    requireEqW more (← andW equal (← notW leaf))
    return (finishAt,← muxW (← andW equal leaf) value endPos)
  let child ← rootAt (← muxW more (← muxW pair value ptr) raw)
  let ret ← pack [next,← muxW pair payload endPos,endPos]
  let after ← muxW pair pos (← plus depth 1)
  MlDsaBook.loopW 6#64 more next (← subKW left 1#64) ([after] ++ child ++ key) ret

def path (p : Wire) (root key : List Wire) : SemM (Wire × Wire × Wire) := do
  let count ← load p
  let z ← lit 0
  requireLtW z count
  requireLeW count (← lit 65)
  let q ← callW (← lit 6) (← plus p 1) count ([z] ++ root ++ key)
  let (next,r) ← consReadW q.toConsPtr
  let (value,s) ← consReadW r.toConsPtr
  let (endPos,_) ← consReadW s.toConsPtr
  return (next,value,endPos)

def account (p : Wire) (root key : List Wire) : SemM (Wire × List Wire × List Wire) := do
  let (next,value,endPos) ← path p root key
  requireLtW value endPos
  let first ← listBody value (← subW endPos value)
  let (second,_,_) ← item first
  let (third,_,_) ← item second
  let (fourth,storageRoot,rn) ← item third
  let (stop,codeHash,cn) ← item fourth
  requireEqW stop endPos
  requireEqW rn (← lit 32)
  requireEqW cn (← lit 32)
  return (next, ← rootAt storageRoot, ← rootAt codeHash)

/-- A storage scalar is left-padded with zeroes to 32 bytes. Check
its canonical integer encoding before extracting any packed subfield. -/
structure Scalar where
  first : Wire
  start : Wire

def storage (p : Wire) (root key : List Wire) : SemM (Wire × Scalar) := do
  let z ← lit 0
  let emptyRoot ← bytesBE 0x56e81f171bcc55a6ff8345e692c0f86e5b48e01b996cadc001622fb5e363b421 32
  let mut empty ← trueW
  for (x,y) in root.zip emptyRoot do
    empty ← andW empty (← x === y)
  let skip ← withGuard empty do
    let count ← load p
    let one ← lit 1
    requireLeW count one
    let _ ← withGuard (← count === one) do
      requireEqW (← load (← plus p 1)) one
      requireEqW (← andW (← load (← plus p 2)) (← lit 255)) (← lit 128)
    muxW (← count === z) (← plus p 1) (← plus p 3)
  let (next,first,base) ← withGuard (← notW empty) do
    let (next,value,endPos) ← path p root key
    let present ← value <w endPos
    let data ← withGuard present do
      let (stop,data,len) ← item value
      requireEqW endPos stop
      requireLeW len (← lit 32)
      requireLtW z len
      requireLtW z (← octet data)
      return data
    return (next,← muxW present data endPos,← subKW endPos 32#64)
  return (← muxW empty skip next, ⟨← muxW empty (← lit 32) first, ← muxW empty z base⟩)

def packed (v : Scalar) (off n : Nat) : SemM Wire := do
  let z ← lit 0
  let mut acc := z
  for i in List.range n do
    let pos ← plus v.start (off+i)
    let b ← muxW (← pos <w v.first) z (← octet pos)
    acc ← orW (← shlW acc 8) b
  return acc

def packedRoot (v : Scalar) : SemM (List Wire) := do
  (List.range 4).mapM fun j => do
    let mut w ← lit 0
    for i in List.range 8 do
      w ← orW w (← shlW (← packed v (8*j+i) 1) (8*i : Nat).toUInt8)
    return w

def expectPacked (v : Scalar) (off n value : Nat) : SemM Unit := do
  for i in List.range n do
    requireEqW (← packed v (off+i) 1) (← lit (value / 256^(n-1-i) % 256))

def missingSlot (p : Wire) (root key : List Wire) : SemM Wire := do
  let (next,scalar) ← storage p root key
  requireEqW scalar.first (← plus scalar.start 32)
  return next

def header : SemM Wire := do
  let z ← lit 0
  let a ← readWordsGo #[] (List.range 30)
  let xs := a.toList
  let w := fun i => a[i]?.getD z
  checkPre xs z
  allW z ((xs.drop 8).take 36)
  requireEqW (w 48) z
  requireLtW (w 49) (w 7)
  requireEqW (w 58) (← lit 1)
  requireLtW z (w 4)
  requireLtW (w 4) (← lit (2^64-1))
  requireLtW (w 6) (w 7)
  requireLeW (← lit 800000000) (w 5)
  requireLeW (w 5) (← lit (2^63-1-800000000))
  let (next,height,root,_) ← blockHeader (← lit 59) (xs.take 4)
  let (centre, over) ← ProofFission.Book.mulW (← load next) (← lit 100000000)
  requireEqW over z
  requireEqW centre (w 5)
  finish xs (xs.take 8 ++ [← lit 1, height] ++ root ++ List.replicate 30 z) z

def slot0 : SemM Wire := do
  let z ← lit 0
  let a ← readWordsGo #[] (List.range 30)
  let xs := a.toList
  let w := fun i => a[i]?.getD z
  checkPre xs z
  let orbit ← w 8 === (← lit 7)
  requireW (← orW orbit (← w 8 === (← lit 3)))
  requireEqW (w 48) (← muxW orbit (← lit 3) (← lit 2))
  requireLtW (w 49) (w 7)
  requireEqW (w 4) (w 14)
  let settle ← w 58 === (← lit 24)
  requireW (← orW (← notW settle) (← w 6 <=w w 49))
  requireW (← orW settle (← w 58 === (← lit 8)))
  let key ← keyOf 0xd0b53d9277642d899df5c87a3966a349a798f224 20
  let (p,root,_) ← account (← lit 59) ((xs.drop 19).take 4) key
  let (_,v) ← storage p root (← keyOf 0 32)
  let hi ← packed v 12 4
  let x ← packed v 16 8
  let (low,top) ← ProofFission.Book.mulW x x
  let unit ← lit 1000000000000000000
  let (_,carry) ← ProofFission.Book.mulW low unit
  let (base,overflow) ← ProofFission.Book.mulW top unit
  let total ← addW base carry
  let big ← orW (← z <w (← orW hi overflow)) (← total <w base)
  let price ← muxW big (← lit (2^64-1)) total
  let flags ← addW (w 8) (w 58)
  let paid ← partition (w 5) price
  let vector ← (paid.zip ((xs.drop 33).take 11)).mapM fun (v,old) => muxW settle v old
  finish xs (xs.take 8 ++ [flags] ++ (xs.drop 9).take 23 ++ [price] ++ vector) z


def implementation : Nat :=
  0x360894a13ba1a3210667c828492db98dca3e2076cc3735a920a3ca505d382bbc
def secondary : Nat :=
  0x2b1dbce74324248c222f0ec2d5ed7bd323cfc425b336f0253c5ccfda7265546d


def expectBytes (p : Wire) (off n value : Nat) : SemM Unit := do
  for i in List.range n do
    tag p (off+i) (value / 256^(n-1-i) % 256)

def pinnedAddress (p : Wire) (root : List Wire) (slot expected : Nat) : SemM Wire := do
  let (next,v) ← storage p root (← keyOf slot 32)
  expectPacked v 0 32 expected
  return next

/-- Robinhood Chain on Nitro with BoLD. The value in slot 116 must
be the assertion preimage supplied here, including the machine status,
the inbox position and the send root. This does not price the Base leg. -/
def orbit : SemM Wire := do
  let z ← lit 0
  let a ← readWordsGo #[] (List.range 30)
  let xs := a.toList
  let w := fun i => a[i]?.getD z
  checkPre xs z
  let hasBase ← w 8 === (← lit 3)
  requireW (← orW hasBase (← w 8 === (← lit 1)))
  requireEqW (w 48) (← muxW hasBase (← lit 2) (← lit 1))
  requireLtW (w 49) (w 7)
  requireEqW (w 58) (← lit 4)
  let target ← keyOf 0x23a19d23e89166adedbdcb432518ab01e4272d94 20
  let (p,root,_) ← account (← lit 59) ((xs.drop 10).take 4) target
  let p ← pinnedAddress p root implementation 0xab7a44ce7e66963d2116dce74ab63eef88266c82
  let p ← pinnedAddress p root secondary 0xedc23dfc7d1e57ec07ea5ff7419634dbae08ed2c
  let (p,v) ← storage p root (← keyOf 116 32)
  let q ← shlW p 3
  let hash ← rootAt q 32
  let inbox ← be q 96 8
  let position ← be q 104 8
  let status ← lit (2^56)
  let global ← digest (hash ++ (← rootAt q 64) ++ [z,z,z,inbox,z,z,z,position,z,z,z,status] ++ (← rootAt q 112)) 192
  let assertion ← digest ((← rootAt q) ++ global ++ (← rootAt q 144)) 96
  sameL assertion (← packedRoot v)
  let (_,number,state,_) ← blockHeader (← plus p 22) hash
  let flags ← addW (w 8) (← lit 4)
  finish xs (xs.take 8 ++ [flags] ++ (xs.drop 9).take 14 ++ [number] ++ hash ++ state ++ (xs.drop 32).take 12) z


/-- Solidity mapping slot, then Ethereum secure-trie key. -/
def mapping (id : List Wire) (slot : Nat) : SemM (List Wire) := do
  let storageKey ← digest (id ++ (← bytesBE slot 32)) 64
  digest storageKey 32

def systemAddress : Nat := 0x73a79fab69143498ed3712e519a88a918e1f4072
def superchainAddress : Nat := 0xb535ff7f118260a952ce65e7ff41b1743de8ee6c
def portal : Nat := 0x49048044d57e1c92a77f79988d21fa8faf74e97e


/-- Pause timestamp zero is absent. A nonzero timestamp must fit in
uint64, precede the checkpoint time and have aged a full 7,884,000 seconds. -/
def unpaused (p : Wire) (sc key : List Wire) (stamp : Wire) : SemM Wire := do
  let (next,v) ← storage p sc key
  requireLeW (← plus v.start 24) v.first
  let since ← packed v 24 8
  let expired ← andW (← since <=w stamp) (← (← lit 7884000) <=w (← subW stamp since))
  requireW (← orW (← since === (← lit 0)) expired)
  return next

def checkConfig (p : Wire) (state : List Wire) (stamp : Wire) : SemM Wire := do
  let (p,sys,_) ← account p state (← keyOf systemAddress 20)
  let p ← pinnedAddress p sys implementation 0x56ca4f4f5ba9b42d360b48429e8c4a60c5a0795d
  let (p,v) ← storage p sys (← keyOf 108 32)
  expectPacked v 12 20 superchainAddress
  let p ← pinnedAddress p sys
    0x4b6c74f9e688cb39801f2112c14a8c57232a3fc5202e1444126d4bce86eb19ac portal
  let feature ← bytesBE 0x4554485f4c4f434b424f58000000000000000000000000000000000000000000 32
  let p ← missingSlot p sys (← mapping feature 109)
  let (p,sc,_) ← account p state (← keyOf superchainAddress 20)
  let p ← pinnedAddress p sc implementation 0xc4ceeb264fa35a022e470acc3c6a522308f3ec02
  let p ← unpaused p sc (← mapping (← bytesBE 0 32) 1) stamp
  unpaused p sc (← mapping (← bytesBE portal 32) 1) stamp

def checkGame (p : Wire) (state registry game id : List Wire) (stamp : Wire) : SemM Wire := do
  let p ← missingSlot p registry (← mapping id 5)
  let (p,retired) ← storage p registry (← keyOf 6 32)
  let timestamp ← packed retired 20 8
  let (p,system) ← storage p registry (← keyOf 0 32)
  expectPacked system 10 20 systemAddress
  let (p,created) ← storage p game (← keyOf 0 32)
  requireLtW timestamp (← packed created 24 8)
  checkConfig p state stamp

/-- The registry names the game. Both the code hash and the storage
root are obtained from that game's account in the same parent state. -/
def baseAnchor : SemM Wire := do
  let z ← lit 0
  let a ← readWordsGo #[] (List.range 30)
  let xs := a.toList
  let w := fun i => a[i]?.getD z
  checkPre xs z
  let hasOrbit ← w 8 === (← lit 5)
  requireW (← orW hasOrbit (← w 8 === (← lit 1)))
  requireEqW (w 48) (← muxW hasOrbit (← lit 2) (← lit 1))
  requireLtW (w 49) (w 7)
  requireEqW (w 58) (← lit 2)
  let state := (xs.drop 10).take 4
  let registryKey ← keyOf 0x909f6cf47ed12f010a796527f562bfc26c7f4e72 20
  let (p,reg,_) ← account (← lit 59) state registryKey
  let p ← pinnedAddress p reg implementation 0x4483f964f6711cb55f633820ed174e780369b99d
  let (p,v) ← storage p reg (← keyOf 2 32)
  requireLeW (← plus v.start 12) v.first
  requireLtW v.first (← plus v.start 32)
  let id ← packedRoot v
  let zAt := fun i => id[i]?.getD z
  let first ← orW (← shrW (zAt 1) 32) (← shlW (zAt 2) 32)
  let middle ← orW (← shrW (zAt 2) 32) (← shlW (zAt 3) 32)
  let gameKey ← digest [first,middle,← shrW (zAt 3) 32] 20
  let (p,number,parent,stamp) ← blockHeader p (xs.take 4)
  sameL state parent
  requireEqW number (w 9)
  let (p,game,codeHash) ← account p state gameKey
  let (p,code,n) ← blob p codeHash 4096
  requireLeW (← lit 150) n
  expectBytes code 0 65 0x36602c57343d527f9e4ac34f21c619cefc926c8bd93b54bf5a39c7ab2127a895af1cc0691d7e3dff593da1005b363d3d373d3d3d3d61030a806062363936013d73
  expectBytes code 65 20 0x25bc6cc6b8731d038d87c5ca1cb707f16f927f46
  expectBytes code 85 13 0x5af43d3d93803e606057fd5bf3
  let q ← shlW p 3
  let l2 ← rootAt q
  let hash ← rootAt q 64
  sameL (← rootAt code 118) (← digest ([z,z,z,z] ++ l2 ++ (← rootAt q 32) ++ hash) 128)
  let (p,number,base,_) ← blockHeader (← plus p 12) hash
  requireEqW (w 4) number
  sameL base l2
  let _ ← checkGame p state reg game id stamp
  let flags ← addW (w 8) (← lit 2)
  finish xs (xs.take 8 ++ [flags] ++ (xs.drop 9).take 5 ++ [number] ++ hash ++ base ++ (xs.drop 23).take 21) z


def book (name : String) (entry : SemM Wire) : SemBook where
  name := name
  hashKind := .turboShake12
  rootMode := .arenaHashPtr
  srcs := [SemM.regionCF 0 name 1 8 entry] ++
    (if name == "ssq_base_outcome" then [] else
      [SemM.regionCF 1 "permutation" 1 25 perm,
       SemM.regionCF 2 "absorb" 1 25 sponge,
       SemM.regionCF 3 "fields" 1 4 headerFields]) ++
    (if ["ssq_slot0", "ssq_orbit", "ssq_base_anchor"].contains name then
      [SemM.regionCF 4 "branch" 1 2 branch,
       SemM.regionCF 5 "segment" 1 7 segment,
       SemM.regionCF 6 "walk" 1 9 walk] else [])

def emit (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  for (name, entry) in [("ssq_eth_header", header), ("ssq_base_outcome", outcome), ("ssq_slot0", slot0), ("ssq_orbit", orbit), ("ssq_base_anchor", baseAnchor)] do
    IO.FS.writeBinFile (dir / (name ++ ".semstate")) (encodeStateBook (book name entry) ⟨4, 17⟩)

end PanZk.Zkvm.CanonicalBaseLeg
