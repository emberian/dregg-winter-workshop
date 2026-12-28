-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfSparse
import PanZk.Zkvm.SolanaSquaredSbpfStuck
import PanZk.Zkvm.FpPcsLink
import PanZk.Zkvm.SolanaSquaredBook.Closed
import PanZk.Zkvm.MlDsaBook.Program
import PanZk.Zkvm.SolanaSquaredFold
import PanZk.Zkvm.ProofFission.Limbs

/-! A state child for posted messages of one instruction of any program that the chain names or that somebody deployed on its ledger, or of the System program's instruction that gives the payer's own address
to such a program (`assign`).

The first 24 regions run the sparse machine, each run with its own even cell base: no sparse region reads a
table by physical row number (`sparseCallBook_noLook`), so the producers can start at later rows.

`names` and `directory` read the programs of the chain out of its name, in the order of their addresses, so that
an address is one of them or lies between two. A program that somebody deployed on the ledger later is not in that name: `deployed` finds its
record in the state that the batch begins with, whose root is among the outputs, and `program` takes an address for one only where the directory has none. The rest says what the run was of. `text` hashes the message's bytes, `run` parses them, `position` lays the
instruction's accounts out as Solana serializes them, `touches` compares every word that the machine touched
with that layout, and `account` applies the rules for who may change what and makes the two leaves of each
account. An account has one list of cells `(before, after)`: flags, address (4), owner (4), lamports,
length, data. `touches` counts the cells the machine changed, and `account` and `data` count those whose
two columns differ. The touched addresses rise, so the first are among the second, and equal counts
leave no change that the machine did not make. -/
namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.MlDsaBook (xorL keccakW)
open PanZk.Zkvm.ProofFission.Book (mulL addL)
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

/-- Check the opcode tables of versions 0 and 3 once per stretch.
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

/-- Two lists of words are the same. Lists of two lengths are not, so no word of a layout is left out by a slip. -/
def sameL : Words → Words → SemM Unit
  | [], [] => pure ()
  | x :: xs, y :: ys => do requireEqW x y; sameL xs ys
  | _, _ => do requireW ⟨(← k 0).id⟩

/-! ## Bytes -/

/-- `x` without its `n mod 8` low bytes. -/
def byteShr (x n : Wire) : SemM Wire := do
  let a ← muxW (← bit0W n) (← shrW x 8) x
  let b ← muxW (← bit0W (← shrW n 1)) (← shrW a 16) a
  muxW (← bit0W (← shrW n 2)) (← shrW b 32) b

/-- `x` moved up by `n mod 8` bytes. -/
def byteShl (x n : Wire) : SemM Wire := do
  let a ← muxW (← bit0W n) (← shlW x 8) x
  let b ← muxW (← bit0W (← shrW n 1)) (← shlW a 16) a
  muxW (← bit0W (← shrW n 2)) (← shlW b 32) b

/-- Word `i` of the cells from `p`, two a cell. -/
def wordAt (p i : Wire) : SemM Wire := do
  let (x, y) ← consReadW (← p +w (← shrW i 1)).toConsPtr
  muxW (← bit0W i) y x

/-- Byte `i` of the cells from `p`. -/
def byteAt (p i : Wire) : SemM Wire := do
  andW (← byteShr (← wordAt p (← shrW i 3)) i) (← k 255)

/-- The eight bytes from byte `i` on. -/
def eightAt (p i : Wire) : SemM Wire := do
  let w ← shrW i 3
  let lo ← byteShr (← wordAt p w) i
  let hi ← byteShl (← shlW (← wordAt p (← atCell w 1)) 8) (← notW i)
  lo ^w hi

/-- The 32 bytes from byte `12 + 32 a` of the message on: its address `a`, or after the last its lifetime. -/
def keyAt (msg a : Wire) : SemM DW := do
  let l ← cellsM (← msg +w (← shlW a 1)) 3
  let part : Nat → SemM Wire := fun i => do (← shrW (idx l i) 32) ^w (← shlW (idx l (i+1)) 32)
  return ⟨← part 1, ← part 2, ← part 3, ← part 4⟩

def sameDW (x y : DW) : SemM (W .mask) := do
  isZeroW (← (← (← xorW x.a y.a) ||w (← xorW x.b y.b)) ||w (← (← xorW x.c y.c) ||w (← xorW x.d y.d)))

/-- `x < y`, the first word being the highest. -/
def ltD (x y : DW) : SemM (W .mask) := do
  let c ← (← x.c <w y.c) ||w (← (← x.c === y.c) &&w (← x.d <w y.d))
  let b ← (← x.b <w y.b) ||w (← (← x.b === y.b) &&w c)
  (← x.a <w y.a) ||w (← (← x.a === y.a) &&w b)

/-- `p` implies `q`. -/
def impliesM (p q : W .mask) : SemM Unit := do
  trapWhenW (← p &&w (← notW q))

/-- Word `q` of a block that has `left - more` further bytes of the text, and then the byte `pad` of the padding: `one` is `256 ^ (length mod 8)`. -/
def padded (more : Nat) (left one pad w : Wire) (q : Nat) : SemM Wire := do
  let full ← (← k (more+8*q+8)) <=w left
  let some_ ← (← k (more+8*q)) <=w left
  let cut ← (← andW w (← one -w (← k 1))) ^w pad
  muxW full w (← andW cut ⟨some_.id⟩)

/-- The byte `31` where `one` has its `1`. -/
def padOf (one : Wire) : SemM Wire := do (← shlW one 5) -w one

/-- The digest of a text of any length, a block a lane: `arg0` is its first cell, `arg1` the bytes there are. Carried: the state; whether the block
begins at the second word of its cell; `one` of `padded`; and whether it is Keccak-256, as the inbox has it, or the twelve rounds of the ledger's names.
Where the first eight words are, as two records. -/
def text : SemM Wire := do
  let p ← arg0W
  let left ← arg1W
  let half ← carryInW 25 .mask
  let one ← carryInW 26
  let inbox ← carryInW 27 .mask
  let z ← k 0
  let pad ← muxW inbox one (← padOf one)
  let ws ← MlDsaBook.fromW half (← cellsM p 9) 17
  let ws ← (List.range 17).mapM fun q => padded 0 left one pad (idx ws q) q
  let last ← left <w (← k 136)
  let top ← xorW (idx ws 16) (← muxW last (← constW 0x8000000000000000#64) z)
  let x ← xorL (ws.set 16 top) (MlDsaBook.carried 0 25)
  let y ← MlDsaBook.blockW MlDsaBook.firstHalf x
  let st ← permW (← (List.range 25).mapM fun i => muxW inbox (idx y i) (idx x i))
  let p' ← (← atCell p 8) +w (← muxW half (← k 1) z)
  let half' ← notW half
  sem_if (← notW last) then
    callNextW (← k 30) p' (← left -w (← k 136)) (st ++ [(⟨half'.id⟩ : Wire), one, ⟨inbox.id⟩])
  else
    return (← consAllocW (← allocD (headD st)).fromHashPtr (← allocD (headD (st.drop 4))).fromHashPtr).fromConsPtr

/-- The digest of the `n` bytes from the cell `p` on. -/
def digestOf (inbox : W .mask) (p n : Wire) : SemM (DW × DW) := do
  let z ← k 0
  let one ← byteShl (← k 1) n
  let (a, b) ← consReadW (← callW (← k 30) p n (List.replicate 26 z ++ [one, ⟨inbox.id⟩])).toConsPtr
  return (← readD a, ← readD b)

/-! ## The digest of an account's data -/

/-- The words of the data in this block, from the cells at `c`: `left` is eight more than the bytes of the column's data from here on, `old`
the same of the first column. The words as the sponge takes them, before they are moved to their place, how many cells differ, and
nothing where the first column has a byte past its length. -/
def column (n : Nat) (after : W .mask) (c left old one pad cnt : Wire) (fix : Nat → Wire → SemM Wire) : SemM (Words × Wire) := do
  let past ← notW (← one -w (← k 1))
  let mut out := []
  let mut cnt := cnt
  for q in List.range n do
    let (b, a) ← consReadW (← atCell c q).toConsPtr
    let any ← (← k (8*q+9)) <=w left
    let had ← (← k (8*q+9)) <=w old
    let whole ← (← k (8*q+16)) <=w left
    let differs ← (← neZeroW (← xorW a b)) &&w any
    cnt := ← cnt -w ⟨differs.id⟩
    trapWhenW (← (← (← any &&w (← notW had)) &&w after) &&w (← neZeroW b))
    trapWhenW (← (← (← any &&w (← notW whole)) &&w (← notW after)) &&w (← neZeroW (← andW b past)))
    let w ← fix q (← muxW after a b)
    out := out ++ [← padded 8 left one pad w q]
  return (out, cnt)

/-- The words moved up by two bytes, or by seven for an account that came down. -/
def moved (seven : W .mask) (spill : Wire) : Words → SemM (Words × Wire)
  | [] => return ([], spill)
  | x :: xs => do
    let up ← muxW seven (← shlW x 56) (← shlW x 16)
    let over ← muxW seven (← shrW x 8) (← shrW x 48)
    let (l, s) ← moved seven over xs
    return ((← up ^w spill) :: l, s)

/-- A block of the digest after the first. Carried: the state, what the last word left over, `one`, the count, `old`; and bits:
the second column; moved by seven; the amount of a token account is in this block, which the digest leaves out. -/
def dataBlock : SemM Wire := do
  let c ← arg0W
  let left ← arg1W
  let one ← carryInW 26
  let bits ← carryInW 29
  let z ← k 0
  let after ← bit0W bits
  let seven ← bit0W (← shrW bits 1)
  let token ← bit0W (← shrW bits 2)
  let old ← carryInW 28
  let (ws, cnt) ← column 17 after c left old one (← padOf one) (← carryInW 27) fun q w =>
    if q == 2 then muxW token z w else pure w
  let (ws, spill) ← moved seven (← carryInW 25) ws
  let last ← left <w (← muxW seven (← k 137) (← k 142))
  let top ← xorW (idx ws 16) (← muxW last (← constW 0x8000000000000000#64) z)
  let st ← permW (← xorL (ws.set 16 top) (MlDsaBook.carried 0 25))
  let old' ← muxW (← (← k 136) <=w old) (← old -w (← k 136)) z
  sem_if (← notW last) then
    callNextW (← k 28) (← atCell c 17) (← left -w (← k 136)) (st ++ [spill, one, cnt, old', ← andW bits (← k 3)])
  else
    return (← consAllocW (← allocD (headD st)).fromHashPtr cnt).fromConsPtr

/-- The first block. `arg0` is where the account's cells are. Bits of `arg1`: the second column; it came down, and the carried word is its number; a token
account; a mint; the account is gone, and has no owner and no data. The digest, and how many cells of data differ. -/
def dataHead : SemM Wire := do
  let at_ ← arg0W
  let bits ← arg1W
  let mark ← carryInW 0
  let z ← k 0
  let after ← bit0W bits
  let came ← bit0W (← shrW bits 1)
  let token ← bit0W (← shrW bits 2)
  let mint ← bit0W (← shrW bits 3)
  let there ← notW (← bit0W (← shrW bits 4))
  let col : Nat → SemM Wire := fun i => do
    let (b, a) ← consReadW (← atCell at_ i).toConsPtr
    andW (← muxW after a b) ⟨there.id⟩
  let owner ← [5,6,7,8].mapM col
  let len ← col 10
  let (oldLen, _) ← consReadW (← atCell at_ 10).toConsPtr
  let plain ← pack [(8,[← k 25]), ← literal "solana-squared.account/v1", (8,[← k 32]), (32,owner), (8,[← k 1]), (1,[z]), (8,[len])]
  let guest ← pack [(8,[← k 23]), ← literal "solana-squared.guest/v1", (8,[← k 8]), (8,[mark]), (8,[← k 32]), (32,owner), (8,[len])]
  let head ← (List.range 12).mapM fun i => muxW came (idx guest.2 i) (idx plain.2 i)
  let one ← byteShl (← k 1) len
  let left ← atCell len 8
  let old ← atCell oldLen 8
  let (ws, cnt) ← column 6 after (← atCell at_ 11) left old one (← padOf one) z fun q w =>
    if q == 4 then do muxW mint (← andW w (← k 0xffffffff)) w
    else if q == 5 then do muxW mint (← andW w (← k 0xffffffff00000000)) w
    else pure w
  let (ws, spill) ← moved came (idx head 11) ws
  let last ← left <w (← muxW came (← k 49) (← k 54))
  let top ← xorW (idx ws 5) (← muxW last (← constW 0x8000000000000000#64) z)
  let st ← permW (head.take 11 ++ (ws.set 5 top) ++ List.replicate 8 z)
  let old' ← muxW (← (← k 48) <=w old) (← old -w (← k 48)) z
  let bits' ← (← andW bits (← k 3)) ^w (← andW ⟨token.id⟩ (← k 4))
  sem_if (← notW last) then
    callW (← k 28) (← atCell at_ 17) (← left -w (← k 48)) (st ++ [spill, one, cnt, old', bits'])
  else
    return (← consAllocW (← allocD (headD st)).fromHashPtr cnt).fromConsPtr

/-! ## The programs of the chain -/

/-- Where program `j` of the chain is described: nine cells, its address, the parts of its name, the length of its stack, the address of its text. -/
def imageAt (images j : Wire) : SemM Wire := do (← images +w (← shlW j 3)) +w j

/-- The name of a program: its address, `(version, slots, entry, length of the read-only data)`, the two roots, the length of its
stack and the address of its text. -/
def programName (image : Words) : SemM Words :=
  framed "solana-squared.program/v2"
    (((List.range 4).map fun i => (32,(image.drop (4*i)).take 4)) ++ [(8,[idx image 16]), (8,[idx image 17])])

/-- Where the names begin among the bytes of the chain's name. -/
def namesAt : Nat := 113

/-- The name of program `arg0` is at its place in the text of the chain's name, which is at `arg1`. -/
def names : SemM Wire := do
  let j ← arg0W
  let at_ ← arg1W
  let (n, images) ← consReadW (← k 12).toConsPtr
  let name ← programName (← cellsM (← imageAt images j) 9)
  let from_ ← atCell (← (← shlW j 5) +w (← (← shlW j 4) +w (← shlW j 1))) namesAt
  for i in List.range 7 do
    let w ← eightAt at_ (← atCell from_ (8*i))
    requireEqW (idx name i) (← if i == 6 then andW w (← k 0xffff) else pure w)
  let j' ← atCell j 1
  sem_if (← j' <w n) then
    callNextW (← k 36) j' at_
  else
    k 0

/-- Entry `r` of the directory: an address, where its program is described, and which program it is. -/
def entryAt (r : Wire) : SemM Wire := do
  let (entries, _) ← consReadW (← k 13).toConsPtr
  (← entries +w (← shlW r 1)) +w r

/-- Entry `arg0` of the directory, from the first on. The addresses rise from the carried one; so the `n` entries are all the programs. -/
def directory : SemM Wire := do
  let r ← arg0W
  let prev := dwAt 2
  let (n, images) ← consReadW (← k 12).toConsPtr
  let e ← cellsM (← entryAt r) 3
  let key := headD e
  let j := idx e 5
  requireLtW j n
  requireEqW (idx e 4) (← imageAt images j)
  sameD key (headD (← cellsM (idx e 4) 2))
  requireW (← ltD prev key)
  sem_if (← r <w n) then
    callNextW (← k 37) (← atCell r 1) (← k 0) key.wires
  else
    k 0

/-! ### The programs that were deployed on the ledger

The ledger has one account for each (`DeployedPrograms`), under one key that nobody signs for. Its commitment is the program's name with zeros in the place of the address. -/

/-- The key of those accounts: the first words of the digest `solana-squared.vk.deployed-program/v1`. -/
def deployedKey : Dg := ⟨0xb555e4a31dedf872#64, 0x16a8446eec38aed5#64, 0xa4a2eb72cf70ecec#64, 0x67fdab12b00eb52c#64⟩

def constD (x : Dg) : SemM DW := do
  return ⟨← constW x.a, ← constW x.b, ← constW x.c, ← constW x.d⟩

/-- `n` levels of a tree from the leaf up, whose siblings are at `p`: what is left of the leaf's place, and the digest. -/
def levelsM : Nat → Wire → Wire → DW → SemM (Wire × DW)
  | 0, _, at_, v => pure (at_, v)
  | n + 1, p, at_, v => do
    let s ← readD p
    let odd ← bit0W at_
    let l ← muxD odd s v
    let r ← muxD odd v s
    let v' ← hashD l r
    levelsM n (← atCell p 2) (← shrW at_ 1) v'

/-- Four levels a lane: `arg0` is where the siblings are, `arg1` how many lanes there are from here on. Carried: the place of the leaf, as much as is left of it, the digest so far, and a zero, since the
machine's regions call one named by a word of theirs with five. -/
def climb : SemM Wire := do
  let p ← arg0W
  let n ← arg1W
  let at_ ← carryInW 0
  let z ← k 0
  let (at', v) ← levelsM 4 p at_ (dwAt 3)
  let n' ← n -w (← k 1)
  sem_if (← neZeroW n') then do
    callNextW (← k 43) (← atCell p 8) n' ([at'] ++ v.wires ++ [z])
  else do
    requireEqW at' z
    return (← allocD v).fromHashPtr

/-- A tree over an address, a lane: `arg0` is where its siblings are, `arg1` which digit of the place it is by. Carried: the place, and the digest at the leaf. The trees of the later digits come first, and
each is the leaf of the one before (`Places.FoundIn`). The digest of the whole map. -/
def under : SemM Wire := do
  let p ← arg0W
  let q ← arg1W
  let at_ := dwAt 2
  let u := dwAt 6
  let z ← k 0
  requireLtW q (← k 8)
  let T ← readD (← callW (← k 43) p (← k 8) ([← digitM at_ q] ++ u.wires ++ [z]))
  sem_if (← neZeroW q) then do
    callNextW (← k 42) (← atCell p 64) (← q -w (← k 1)) (at_.wires ++ (← hashD (zeroD z) T).wires)
  else
    return (← allocD T).fromHashPtr

/-- Where what shows deployed program `i` is, four cells: `(where it is described, siblings)`, `(count, how many trees)`, and what the account holds. -/
def laterAt (i : Wire) : SemM (Wire × Wire) := do
  let (m, table) ← consReadW (← k 15).toConsPtr
  requireLtW i m
  let (image, _) ← consReadW (← table +w (← shlW i 2)).toConsPtr
  return (← table +w (← shlW i 2), image)

/-- Deployed program `arg0`, from the first on: the accounts, whose root is carried, have its record at its address. What the account holds and its count are free. -/
def deployed : SemM Wire := do
  let i ← arg0W
  let accounts := dwAt 2
  let z ← k 0
  let zero := zeroD z
  let (m, _) ← consReadW (← k 15).toConsPtr
  let (e, image) ← laterAt i
  let l ← cellsM e 4
  let image ← cellsM image 9
  let name ← programName (zero.wires ++ image.drop 4)
  let place ← hashD zero (headD image)
  let x ← chainM place [← constD deployedKey, ⟨← k 5, idx l 2, z, z⟩, zero, headD name, headD (l.drop 4)]
  let root ← readD (← callW (← k 42) (idx l 1) (← idx l 3 -w (← k 1)) (place.wires ++ x.wires))
  sameD root accounts
  let i' ← atCell i 1
  sem_if (← i' <w m) then do
    callNextW (← k 41) i' z accounts.wires
  else
    pure z

/-- The root of the ledger that the batch begins with, at cell 16, and what it is of: the root of its accounts at cell 25. Every deployed program that is spoken of is in them. -/
def begins : SemM DW := do
  let z ← k 0
  let l ← cellsM (← k 16) 11
  let root := headD l
  let accounts := headD (l.drop 18)
  let low ← chainM (zeroD z) [accounts, headD (l.drop 4), ⟨idx l 12, idx l 13, z, z⟩]
  sameD root (← chainM (zeroD z) [low, headD (l.drop 8), ⟨idx l 14, idx l 15, idx l 16, z⟩])
  let (m, _) ← consReadW (← k 15).toConsPtr
  let _ ← withGuard (← neZeroW m) (do callW (← k 41) z z accounts.wires)
  return root

/-- Where the program at the carried address is described, or zero. `arg0` is its entry in the directory, or the one before its place; there `arg1` may say which deployed program it is, from one on. -/
def program : SemM Wire := do
  let r ← arg0W
  let d ← arg1W
  let key := dwAt 2
  let (n, _) ← consReadW (← k 12).toConsPtr
  requireLeW r n
  let e ← cellsM (← entryAt r) 5
  let here := headD e
  let is ← sameDW here key
  let between ← (← ltD here key) &&w (← ltD key (headD (e.drop 6)))
  requireW (← is ||w between)
  let later ← neZeroW d
  impliesM later between
  let other ← withGuard later (do
    let (_, image) ← laterAt (← d -w (← k 1))
    sameD key (headD (← cellsM image 2))
    return image)
  muxW later other (← muxW is (idx e 4) (← k 0))

/-! ## Points of the curve -/

/-- `x` more words of the product by `b`, over what is left of the sum so far, one word longer than `b`. -/
def timesL (z one : Wire) (b : Words) : Words → Words → SemM Words
  | [], sum => pure sum
  | x :: xs, sum => do
    let row ← mulL z one x b z
    let (l, _) ← addL z one sum row z
    return l.headD z :: (← timesL z one b xs (l.drop 1 ++ [z]))

/-- The number moved up by `n` bits, a word longer; `spill` is what the word before left over. -/
def movedUp (n : Nat) (spill : Wire) : Words → SemM Words
  | [] => pure [spill]
  | x :: xs => do
    let w ← (← shlW x (UInt8.ofNat n)) ^w spill
    return w :: (← movedUp n (← shrW x (UInt8.ofNat (64 - n))) xs)

/-- `a b + e = q p + r`, `p` being `2 ^ 255 - 19`: so `r` is `a b + e` modulo `p`. All are of four words, `r` below `2 ^ 255`. Carried: `a` and `b`. `arg0` is
where `q` and `r` are, `arg1` is `e`. -/
def reduces : SemM Wire := do
  let at_ ← arg0W
  let e ← arg1W
  let a := (dwAt 2).wires
  let b := (dwAt 6).wires
  let z ← k 0
  let one ← k 1
  let l ← cellsM at_ 4
  let q := l.take 4
  let r := l.drop 4
  let product ← timesL z one b a (List.replicate 5 z)
  -- Nineteen times `q`, by sixteen, two and one: a product of words costs whoever checks the proof more than a sum does.
  let (sixteen, _) ← addL z one (← movedUp 4 z q) (← movedUp 1 z q) z
  let (more, _) ← addL z one sixteen (q ++ [z]) e
  let (left, _) ← addL z one product (more ++ List.replicate 4 z) z
  requireEqW (← shrW (idx r 3) 63) z
  let up ← [0,1,2,3].mapM fun i => do shlW (idx q i) 63
  let down ← [0,1,2,3].mapM fun i => do shrW (idx q i) 1
  sameL left [idx r 0, idx r 1, idx r 2, ← idx r 3 ^w idx up 0, ← idx down 0 ^w idx up 1, ← idx down 1 ^w idx up 2,
    ← idx down 2 ^w idx up 3, idx down 3, z]
  pure z

/-- The carried address is a point of the curve of Ed25519, as a wallet's is and no derived one: `(y² - 1)(d y² + 1)` has the root at `arg0`
(`Ed25519Square.isPoint_of_root`). After the root, the quotients and remainders of the four products, of which the last two have one remainder. -/
def curve : SemM Wire := do
  let p ← arg0W
  let key := dwAt 2
  let z ← k 0
  let one ← k 1
  let l ← cellsM p 18
  let at_ := fun i => (l.drop (4*i)).take 4
  let y := [key.a, key.b, key.c, ← andW key.d (← constW 0x7fffffffffffffff#64)]
  let d ← constList [0x75eb4dca135978a3#64, 0x00700a4d4141d8ab#64, 0x8cc740797779e898#64, 0x52036cee2b6ffe73#64]
  let minus ← constList [0xffffffffffffffec#64, 0xffffffffffffffff#64, 0xffffffffffffffff#64, 0x7fffffffffffffff#64]
  let _ ← callW (← k 40) (← atCell p 2) z (y ++ y)
  let _ ← callW (← k 40) (← atCell p 6) one (d ++ at_ 2)
  let (less, _) ← addL z one (at_ 2) minus z
  let _ ← callW (← k 40) (← atCell p 10) z (less ++ at_ 4)
  let _ ← callW (← k 40) (← atCell p 14) z (at_ 0 ++ at_ 0)
  sameL (at_ 6) (at_ 8)
  pure z

def tokenId : SemM DW := do
  return ⟨← k 0x93a165d7e1f6dd06, ← k 0xac79ebce46e1cbd9,
    ← k 0x91375b5fed85b41c, ← k 0xa900ff7e85f58c3a⟩

def token2022Id : SemM DW := do
  return ⟨← k 0xde8f75eee1f6dd06, ← k 0xdacd6ce4bc5d4218, ← k 0x270db9834dfc1ab6, ← k 0xfc8ba1d828f9bdfe⟩

def bridgeId : SemM DW := do
  return headD (← literal "SolanaSquared bridge program v1.").2

/-! ## The accounts -/

/-- What the ledger's leaf has beside lamports: its kind, asset and amount. -/
structure Holds where
  token : W .mask
  mint : W .mask
  asset : Wire
  amount : Wire

/-- Read one column of a token account or a mint. An account of the token program has the length of one of the two, and a token account that is
not begun or holds lamports is an account like another. -/
def holds (zero key : DW) (ours : W .mask) (len : Wire) (d : Nat → Wire) : SemM Holds := do
  let mint ← (← len === (← k 82)) &&w ours
  let account ← (← len === (← k 165)) &&w ours
  impliesM ours (← mint ||w account)
  let begun ← neZeroW (← andW (← shrW (d 6) 32) (← k 255))
  let native ← (← shrW (d 6) 40) ||w (← andW (d 7) (← k 255))
  let token ← (← account &&w begun) &&w (← isZeroW native)
  let either ← token ||w mint
  let of ← muxD mint key ⟨d 0, d 1, d 2, d 3⟩
  let entry ← chainM zero [of, ⟨← k 2, zero.a, zero.a, zero.a⟩]
  trapWhenW (← either &&w (← (← isZeroW entry.a) ||w (← (← shrW entry.a 48) === (← k 0x351d))))
  let supply ← (← shrW (d 4) 32) ^w (← shlW (d 5) 32)
  let amount ← andW (← muxW mint supply (d 8)) ⟨either.id⟩
  requireLtW amount (← k (2^62))
  return { token, mint, asset := ← andW entry.a ⟨either.id⟩, amount }

def leafOf (zero key digest : DW) (h : Holds) (lamports : Wire) : SemM DW := do
  let tag ← muxW h.mint (← k 3) (← muxW h.token (← k 2) (← k 1))
  chainM zero [key, digest, ⟨tag, lamports, h.asset, h.amount⟩, zero, zero, zero]

/-- Lamports that a byte takes, by the rent in the chain's name: `len` times `0xa0f`. -/
def timesRent (len : Wire) : SemM Wire := do
  let fifteen ← (← shlW len 4) -w len
  (← fifteen +w (← shlW len 9)) +w (← shlW len 11)

/-- One address of the message, `arg0`; `arg1` is where the run's advice is. Carried: the chain of the transaction's digest, the chain of the claim's; what the lamports before are more than
those after; the cells that differ; where the invoked program's address is; and whether that program was deployed on the ledger, or zero.

The first address pays and signs, and nobody else does. A program that the chain names, the System program and the bridge are no accounts of
the ledger: a run sees them with one lamport and no data. -/
def account : SemM Wire := do
  let i ← arg0W
  let p ← arg1W
  let tx := dwAt 2
  let claim := dwAt 6
  let more_ ← carryInW 8
  let cnt ← carryInW 9
  let invoked ← readD (← carryInW 10)
  let here ← neZeroW (← carryInW 11)
  let z ← k 0
  let one ← k 1
  let zero := zeroD z
  let (msg, _) ← consReadW (← atCell p 2).toConsPtr
  let (keys, _) ← consReadW (← atCell p 3).toConsPtr
  let (_, head) ← consReadW msg.toConsPtr
  let ro ← andW (← shrW head 16) (← k 255)
  let n ← andW (← shrW head 24) (← k 255)
  let key ← keyAt msg i
  let rec_ ← keys +w (← shlW i 2)
  let (cells, _) ← consReadW rec_.toConsPtr
  let (mark, cameW) ← consReadW (← atCell rec_ 1).toConsPtr
  let (node, root) ← consReadW (← atCell rec_ 2).toConsPtr
  let (later, _) ← consReadW (← atCell rec_ 3).toConsPtr
  let came ← bit0W cameW
  let mut b : Words := []
  let mut a : Words := []
  let mut differ := cnt
  for j in List.range 11 do
    let (x, y) ← consReadW (← atCell cells j).toConsPtr
    b := b ++ [x]
    a := a ++ [y]
    differ := ← differ -w ⟨(← neZeroW (← xorW x y)).id⟩
  sameD (headD (b.drop 1)) key
  -- What it is, and what the message lets happen to it.
  let bridge ← bridgeId
  let name ← callW (← k 34) node later key.wires
  let isProgram ← (← neZeroW name) ||w (← (← sameDW key zero) ||w (← sameDW key bridge))
  let payer ← isZeroW i
  let writable ← payer ||w (← (← i +w ro) <w n)
  let bit : W .mask → UInt8 → SemM Wire := fun m s => do shlW (← andW ⟨m.id⟩ one) s
  let flags ← (← (← k 0xff) ^w (← bit payer 8)) ^w (← (← bit writable 16) ^w (← bit isProgram 24))
  requireEqW (idx b 0) flags
  let owner := headD (b.drop 5)
  let owner' := headD (a.drop 5)
  let lam := idx b 9
  let lam' := idx a 9
  let len := idx b 10
  let len' := idx a 10
  requireLtW lam (← k (2^57))
  requireLtW lam' (← k (2^57))
  requireLtW len (← k (2^23))
  requireLeW len' (← atCell len 10240)
  let sameOwner ← sameDW owner owner'
  let own ← (← sameDW owner invoked) &&w writable
  let none_ ← (← sameDW owner zero) &&w (← isZeroW len)
  let none' ← (← sameDW owner' zero) &&w (← isZeroW len')
  let ordinary ← notW isProgram
  impliesM payer ordinary
  let two ← k 0x0202020202020202
  impliesM isProgram (← (← (← sameDW owner ⟨two,two,two,two⟩) &&w (← lam === one)) &&w (← isZeroW len))
  impliesM isProgram (← sameOwner &&w (← lam === lam'))
  impliesM payer none_
  -- An address with nothing that did not come down may be a program's account that lives above, unless it is a wallet's.
  -- A program that was deployed here has none above.
  let bare ← (← (← ordinary &&w none_) &&w (← notW came)) &&w (← notW here)
  let _ ← withGuard bare (do callW (← k 39) root z key.wires)
  impliesM (← notW writable) (← lam === lam')
  impliesM (← notW own) (← sameOwner &&w (← lam <=w lam'))
  requireW (← sameOwner ||w none')
  -- An account without lamports is gone, but one of the token program, of the bridge, or away below.
  let token ← tokenId
  let below := headD (← literal "SolanaSquared account gone below").2
  let isToken ← sameDW owner token
  let isToken' ← isToken ||w (← sameDW owner (← token2022Id))
  trapWhenW (← (← came &&w isToken') &&w (← notW sameOwner))
  let stays ← (← isToken' &&w sameOwner) ||w (← (← sameDW owner' bridge) ||w (← sameDW owner' below))
  let gone ← (← (← isZeroW lam') &&w (← notW stays)) &&w ordinary
  impliesM gone (← len' <=w len)
  -- An account that came down keeps the rent of its bytes, or what it had for as many. So does one of a program that was deployed here.
  let rent ← timesRent (← atCell len' 128)
  let keeps ← (← rent <=w lam') ||w (← (← len === len') &&w (← lam <=w lam'))
  impliesM (← came ||w (← own &&w here)) (← (← none' ||w gone) ||w keeps)
  -- The amounts of tokens, which the leaves have and the digests leave out.
  let ours ← (← isToken &&w (← notW came)) &&w ordinary
  trapWhenW (← (← sameDW owner (← token2022Id)) &&w (← notW came))
  let data ← withGuard ours ([0,1,2,3,4,5,13,14,8].mapM fun j => do consReadW (← atCell cells (11+j)).toConsPtr)
  let there ← notW gone
  let ours' ← (← ours &&w sameOwner) &&w there
  let h ← holds zero key ours len fun j => (data.getD j (z,z)).1
  let h' ← holds zero key ours' len' fun j => (data.getD j (z,z)).2
  -- The digests. The second is the first's where nothing differs.
  let kind : Bool → Holds → W .mask → SemM Wire := fun after h gone => do
    let x ← (← k after.toNat) ^w (← bit came 1)
    let y ← (← bit h.token 2) ^w (← bit h.mint 3)
    (← x ^w y) ^w (← bit gone 4)
  let (d, c) ← consReadW (← callW (← k 27) cells (← kind false h ⟨z.id⟩) [mark]).toConsPtr
  let digest ← readD d
  let still ← (← (← len === len') &&w sameOwner) &&w (← isZeroW c)
  let changed ← (← notW still) ||w gone
  let (digest', c') ← withGuard changed (do
    let (d', c') ← consReadW (← callW (← k 27) cells (← kind true h' gone) [mark]).toConsPtr
    return (← readD d', c'))
  let digest' ← muxD changed digest' digest
  -- Bytes behind the end of the data may change in any account: nobody reads them back.
  impliesM (← notW own) (← (← (← len === len') &&w sameOwner) &&w (← sameDW digest digest'))
  -- The normalized digest omits a token balance or mint supply. Only its writable owner may change it.
  impliesM (← notW own) (← h.amount === h'.amount)
  let counted ← differ +w (← muxW (← len <w len') c' c)
  let before ← lam +w (← muxW payer (← constW feeW) z)
  let pair ← chainM zero [← leafOf zero key digest h before, ← leafOf zero key digest' h' lam']
  let six ← k 6
  let tx' ← muxD isProgram tx (← hashD tx key)
  let claim' ← muxD isProgram claim (← chainM claim [⟨six,z,z,z⟩, pair])
  let more' ← (← more_ +w lam) -w lam'
  let i' ← atCell i 1
  sem_if (← i' <w n) then
    callNextW (← k 31) i' p (tx'.wires ++ claim'.wires ++ [more', counted, ← carryInW 10, ← carryInW 11])
  else do
    let c1 ← consAllocW (← allocD tx').fromHashPtr (← allocD claim').fromHashPtr
    return (← consAllocW c1.fromConsPtr (← consAllocW more' counted).fromConsPtr).fromConsPtr

/-- The addresses of the message in another order, in which they rise: so no two are the same. -/
def distinct : SemM Wire := do
  let j ← arg0W
  let order ← arg1W
  let msg ← carryInW 0
  let n ← carryInW 1
  let prev := dwAt 4
  let (i, _) ← consReadW (← order +w j).toConsPtr
  requireLtW i n
  let key ← keyAt msg i
  impliesM (← neZeroW j) (← ltD prev key)
  let j' ← atCell j 1
  sem_if (← j' <w n) then
    callNextW (← k 33) j' order ([msg, n] ++ key.wires)
  else
    k 0

/-! ## The input of the run -/

/-- Where the index of the instruction's first account is among the bytes, `n` being the addresses. -/
def indicesAt (n : Wire) : SemM Wire := do atCell (← shlW n 5) 47

/-- Account `arg0` of the instruction. A segment of the input is two cells: its first word and the one after its last; and how many cells it has, and where
they are, or none, and the word it is. Carried: the first word, and where the segment is. An account of which the instruction has already spoken is one word, its first place.
The word after the last account. -/
def position : SemM Wire := do
  let i ← arg0W
  let p ← arg1W
  let start ← carryInW 0
  let seg ← carryInW 1
  let (msg, _) ← consReadW (← atCell p 2).toConsPtr
  let (keys, _) ← consReadW (← atCell p 3).toConsPtr
  let (_, head) ← consReadW msg.toConsPtr
  let n ← andW (← shrW head 24) (← k 255)
  let at_ ← indicesAt n
  let nacc ← byteAt msg (← atCell at_ (2^64-1))
  let a ← byteAt msg (← at_ +w i)
  requireLtW a n
  let (cells, first) ← consReadW (← keys +w (← shlW a 2)).toConsPtr
  requireLeW first i
  requireEqW (← byteAt msg (← at_ +w first)) a
  let again ← first <w i
  let (len, len') ← consReadW (← atCell cells 10).toConsPtr
  requireLtW len (← k (2^23))
  let words := fun x => do shrW (← atCell x 7) 3
  let z ← k 0
  let most ← words (← muxW (← len <w len') len' len)
  let last ← muxW again (← atCell start 1) (← (← start +w (← words len)) +w (← k (11+1280+1)))
  sameL (← cellsM seg 2) [start, last, ← muxW again z (← atCell most 11), ← muxW again first cells]
  let i' ← atCell i 1
  sem_if (← i' <w nacc) then
    callNextW (← k 32) i' p [last, ← atCell seg 2]
  else
    pure last

/-- Word `arg0` after the length of the instruction's data: the data, and then the address of the program. `arg1` is where the message is. Carried: the words, where the data is, its length,
the address. -/
def tail : SemM Wire := do
  let j ← arg0W
  let msg ← arg1W
  let out ← carryInW 0
  let at_ ← carryInW 1
  let len ← carryInW 2
  let key := dwAt 5
  let z ← k 0
  let from_ ← shlW j 3
  let left ← len -w from_
  let has ← from_ <w len
  let whole ← (← atCell from_ 8) <=w len
  let mask ← (← byteShl (← k 1) len) -w (← k 1)
  let x ← eightAt msg (← at_ +w from_)
  let data ← andW (← muxW whole x (← andW x mask)) ⟨has.id⟩
  let nth ← j -w (← shrW len 3)
  let mut now := z
  let mut before := z
  for (w, i) in key.wires.zipIdx do
    now := ← now ^w (← andW w ⟨(← nth === (← k i)).id⟩)
    before := ← before ^w (← andW w ⟨(← nth === (← k (i+1))).id⟩)
  let up ← byteShl now len
  let over ← byteShr (← shrW before 8) (← notW len)
  let (word, _) ← consReadW (← out +w j).toConsPtr
  requireEqW word (← data ^w (← up ^w over))
  let _ := left
  let j' ← atCell j 1
  sem_if (← (← shlW j' 3) <w (← atCell len 32)) then
    callNextW (← k 35) j' msg ([out, at_, len] ++ key.wires)
  else
    pure z

/-- The records of the run's calls from the cell `arg0` to the last cell of the tape, `arg1`, which is zero. Each asks for the rent in the chain's name, by `sol_get_rent_sysvar` or, all
its seventeen bytes, by `sol_get_sysvar`. The machine's own part is that memory holds what the record says. -/
def asks : SemM Wire := do
  let p ← arg0W
  let stop ← arg1W
  let z ← k 0
  let done ← p === stop
  let more ← notW done
  let c ← cellsM p 11
  let get ← (idx c 0) === (← k 0x13c1b505)
  let typed ← (idx c 0) === (← k 0xbf7188f6)
  impliesM done (← isZeroW (← idx c 0 ||w idx c 1))
  impliesM more (← get ||w typed)
  let rate ← k 0xa0f
  let threshold ← k 0x3ff0000000000000
  let burn ← k 50
  let _ ← withGuard typed (do
    requireEqW (idx c 2) (← k 124)
    requireEqW (← andW (idx c 3) (← k 7)) z
    -- The typed record ends at cell 8. The remaining three cells may begin the next call.
    sameL ((c.drop 8).take 8) [idx c 3, ← constW 0x8000000000000018#64, rate, threshold, burn, z, z, z]
    pure z)
  let _ ← withGuard get (do
    requireEqW (idx c 2) (← k 110)
    requireEqW (idx c 5) z
    requireEqW (idx c 6) (← k 17)
    sameL (c.drop 8) [idx c 3, ← constW 0x4000000000000020#64,
      ← k 0x515c2c1917d5a706, ← k 0x7ff14a3d4cc98c21, ← k 0x44fda19b08eeda58, ← k 0x8ad9dbe3,
      idx c 4, ← constW 0x8000000000000011#64, rate, threshold, burn, z, z, z]
    pure z)
  sem_if more then
    callNextW (← k 38) (← p +w (← muxW get (← k 11) (← k 8))) stop
  else
    pure z

/-- Row `arg0` of the `arg1` words that the machine touched, whose addresses rise, or the next segment. Carried: the rows, the segment, their digest, how many
cells changed. A word of the input is its cell, before and after; or zero in the room behind an account's data; or all ones, the last of an account. Any other memory begins with zeros. -/
def touches : SemM Wire := do
  let i ← arg0W
  let n ← arg1W
  let dict ← carryInW 0
  let seg ← carryInW 1
  let dig := dwAt 4
  let cnt ← carryInW 6
  let z ← k 0
  let (addr, old, new) ← dictionary dict i
  let isInput ← (← shrW addr 32) === (← k 4)
  let pos ← shrW (← andW addr (← k 0xffffffff)) 3
  let s ← cellsM seg 2
  let start := idx s 0
  let last := idx s 1
  let skip ← isInput &&w (← last <=w pos)
  let here ← isInput &&w (← pos <w last)
  let off ← pos -w start
  let size ← andW (idx s 2) (← k 0xffffffff)
  let isTail ← bit0W (← shrW (idx s 2) 32)
  let single ← isZeroW size
  let inCell ← (← off <w size) &&w here
  let (b, a) ← withGuard inCell (consReadW (← idx s 3 +w off).toConsPtr)
  let ends ← (← atCell pos 1) === last
  let room ← muxW ends (← constW 0xffffffffffffffff#64) z
  let want ← muxW inCell b (← andW (← muxW single (idx s 3) room) ⟨here.id⟩)
  impliesM (← notW skip) (← old === want)
  let counts ← inCell &&w (← notW isTail)
  impliesM counts (← new === a)
  let cnt' ← cnt -w ⟨(← counts &&w (← neZeroW (← xorW old new))).id⟩
  let dig' ← muxD skip dig (← hashD dig ⟨addr,old,new,i⟩)
  let i' ← muxW skip i (← atCell i 1)
  let seg' ← muxW skip (← atCell seg 2) seg
  sem_if (← i' <w n) then
    callNextW (← k 26) i' n ([dict, seg'] ++ dig'.wires ++ [cnt'])
  else
    return (← consAllocW (← allocD dig').fromHashPtr cnt').fromConsPtr

def smear : List UInt8 → Wire → SemM Wire
  | [], v => pure v
  | s :: ss, v => do smear ss (← v ||w (← shrW v s))

/-- For n bytes (slots for code), the number of leaves is the least
power of two covering all pages, with one leaf even for an empty image. -/
def leaves (n : Wire) (shift : UInt8) : SemM Wire := do
  let z ← k 0
  let v0 ← shrW (← muxW (← isZeroW n) z (← n -w (← k 1))) shift
  atCell (← smear [1,2,4,8,16,32] v0) 1

/-- The digest of the program that the sparse machine ran, whose parts are the image's. -/
def programRoot (base : Wire) (hdr image : Words) (roBase gaps : Wire) : SemM DW := do
  let ver := idx hdr 1
  let entryPc := idx hdr 2
  let slots := idx hdr 3
  let roLen := idx hdr 6
  sameL ((image.drop 4).take 4) [ver,slots,entryPc,roLen]
  let roots ← cellsM (← base +w (idx hdr 4)) 4
  sameL ((image.drop 8).take 8) roots
  requireEqW (idx image 16) (idx hdr 39)
  requireEqW (idx image 17) (idx hdr 36)
  let codeTag ← shlW (← leaves slots 3) 1
  let ro ← leaves roLen 6
  let roTag ← ro +w (← shlW ro 1)
  sameL ((hdr.drop 52).take 2) [codeTag,roTag]
  let top ← hashD (headD roots) (headD (roots.drop 4))
  let rtag2 ← (← shlW roTag 1) +w gaps
  let seed ← hashD ⟨codeTag,ver,slots,entryPc⟩ ⟨roLen,idx hdr 36,roBase,rtag2⟩
  hashD seed top

/-- The root of a completed run, including its exact exit code, from the digests of its program, the words it touched and its calls. -/
def executionRootWithExit (program words calls : DW) (stk len cu n exit z : Wire) : SemM DW := do
  let zero := zeroD z
  let one ← k 1
  let h0 ← hashD ⟨← constW SbpfZkExec.domSbpfRegs,← k 0x400000000,z,z⟩ zero
  let h1 ← hashD h0 ⟨z,z,← k 0x200001000,z⟩
  let regs ← hashD h1 ⟨stk,← k 32768,len,one⟩
  let both ← hashD (← hashD program regs) (← hashD words calls)
  hashD (← hashD both ⟨← constW SbpfSparse.domSparse,exit,cu,n⟩) zero

/-- Specialization to a successful execution. -/
def executionRoot (program words calls : DW) (stk len cu n z : Wire) : SemM DW :=
  executionRootWithExit program words calls stk len cu n z z

/-- The lane of the next message: a run's or an assignment's, as the word `region` says. -/
def messageM (region p left : Wire) (after : DW) : SemM Wire := do
  requireW (← (← region === (← k 25)) ||w (← region === (← k 44)))
  callW region p left after.wires

/-- The ordinary execution claim. The transaction is the one reconstructed by account. -/
def successfulClaim (tx : DW) (result claim slot : Wire) : SemM DW := do
  sameD (← readD result) tx
  hashD (← readD claim) ⟨← k 9, ← constW feeW, slot, ← k 0⟩

/-- One posted message of one instruction. The cells of its advice, at `arg0`: `(the sparse run's cells, the next message)`,
`(slot, units)`, `(message, its bytes)`, `(accounts, segments)`, `(the last words of the input, the order of the addresses)`,
`(the program's entry in the directory, which deployed one it is)`, the digest of the transaction or the four opening words of `stuckClaim`, and
`(the region of the next message, exit code)`. Only a singleton may fail. -/
def runOne : SemM Wire := do
  let p ← arg0W
  let remaining ← arg1W
  let advice ← cellsM p 9
  let base := idx advice 0
  let next := idx advice 1
  let slot := idx advice 2
  let cu := idx advice 3
  let msg := idx advice 4
  let bytes := idx advice 5
  let segs := idx advice 7
  let lastWords := idx advice 8
  let tx := headD (advice.drop 12)
  let region := idx advice 16
  let exit := idx advice 17
  requireLtW cu (← k 200001)
  let z ← k 0
  let one ← k 1
  let zero := zeroD z
  -- The message: one signer, who pays; `n` addresses, `ro` of them read-only at the end; the chain and a number; one instruction.
  requireLtW bytes (← k (2^16))
  let (domain, head) ← consReadW msg.toConsPtr
  requireEqW domain (idx (← literal "SSQPLD01").2 0)
  requireEqW (← andW head (← k 0xffff)) one
  let ro ← andW (← shrW head 16) (← k 255)
  let n ← andW (← shrW head 24) (← k 255)
  requireLtW one n
  requireLtW n (← k 128)
  requireLtW ro n
  let life ← keyAt msg n
  let chainName ← cellsM (← k 4) 2
  sameL [life.a, life.b, life.c] (chainName.drop 1)
  let at_ ← indicesAt n
  let ix ← shrW (← wordAt msg (← atCell (← shlW n 2) 5)) 32
  requireEqW (← andW ix (← k 255)) one
  let programAt ← andW (← shrW ix 8) (← k 255)
  let nacc ← andW (← shrW ix 16) (← k 255)
  requireLtW programAt n
  requireLtW nacc (← k 128)
  let lenAt ← at_ +w nacc
  let len0 ← byteAt msg lenAt
  let len1 ← byteAt msg (← atCell lenAt 1)
  let long ← (← k 128) <=w len0
  impliesM long (← (← neZeroW len1) &&w (← len1 <w (← k 128)))
  let len ← muxW long (← (← andW len0 (← k 127)) ^w (← shlW len1 7)) len0
  let dataAt ← muxW long (← atCell lenAt 2) (← atCell lenAt 1)
  requireEqW (← dataAt +w len) (← atCell bytes 8)
  -- The program that it names, by the chain.
  let key ← keyAt msg programAt
  apartM key zero
  apartM key (← bridgeId)
  let where_ ← callW (← k 34) (idx advice 10) (idx advice 11) key.wires
  requireW (← neZeroW where_)
  let image ← cellsM where_ 9
  -- Its input.
  sameL (← cellsM segs 2) [z, one, z, nacc]
  let some_ ← neZeroW nacc
  let end_ ← withGuard some_ (do callW (← k 32) z p [one, ← atCell segs 2])
  let end_ ← muxW some_ end_ one
  let lastSeg ← atCell (← segs +w (← shlW nacc 1)) 2
  let lastSize ← atCell (← shrW (← atCell len 39) 3) 1
  sameL (← cellsM lastSeg 2) [end_, ← k (2^29), ← lastSize ^w (← k (2^32)), lastWords]
  let (lenWord, _) ← consReadW lastWords.toConsPtr
  requireEqW lenWord len
  let _ ← callW (← k 35) z msg ([← atCell lastWords 1, dataAt, len] ++ key.wires)
  let inputLen ← (← shlW end_ 3) +w (← atCell len 40)
  -- The run of the sparse machine.
  requireEqW (← andW base one) z
  requireLtW base (← k (2^31))
  let hdr ← cellsM base 31
  let ver := idx hdr 1
  -- Versions 1 and 2 begin with another frame pointer, of which nothing here is proved.
  let v0 ← isZeroW ver
  requireEqW ver (← muxW v0 z (← k 3))
  let tabs ← cellsM (← k 14) 1
  requireEqW (← base +w (idx hdr 25)) (← muxW v0 (idx tabs 0) (idx tabs 1))
  let words := idx hdr 18
  let dict ← base +w (idx hdr 19)
  let roBase ← muxW v0 (← k 0x100000000) z
  let gaps ← muxW v0 one z
  let stk := idx hdr 39
  requireLtW z stk
  requireLtW stk (← k 262145)
  requireEqW (← andW stk (← k 4095)) z
  sameL ((hdr.drop 37).take 6) [roBase,gaps,stk,← k 32768,inputLen,one]
  requireEqW (idx hdr 24) (← k 200000)
  sameL (hdr.drop 58) zero.wires
  sameL ((hdr.drop 8).take 10) ([← k 0x400000000] ++ List.replicate 8 z ++ [← k 0x200001000])
  let ran ← programRoot base hdr image roBase gaps
  let ret ← callW z (← k SbpfSparse.rOpen) (← k SbpfChiplets.rDecode) [base]
  let sparse ← readD (← base +w ret)
  -- A run may touch no memory at all.
  let touched ← neZeroW words
  let (rows, changes) ← withGuard touched (do
    let (rows, changes) ← consReadW (← callW (← k 26) z words ([dict, segs] ++ zero.wires ++ [z])).toConsPtr
    return (← readD rows, changes))
  let changes ← muxW touched changes z
  -- What it asked, and what it was told.
  let tape ← base +w (idx hdr 44)
  let cells := idx hdr 45
  requireLtW z cells
  let _ ← callW (← k 38) tape (← tape +w (← cells -w one))
  let dom ← constW SbpfChiplets.domSbpfCalls
  let asked ← callW (← k SbpfChiplets.rCodeHash) z cells [idx hdr 44, dom, z, z, z, base]
  let asked ← readD (← base +w asked)
  let calls ← hashD asked ⟨cells, dom, z, z⟩
  sameD sparse (← executionRootWithExit ran (← muxD touched rows zero) calls stk inputLen cu words exit z)
  -- What it did to the accounts.
  let _ ← callW (← k 33) z (idx advice 9) ([msg, n] ++ zero.wires)
  let (salt, _) ← digestOf (← isZeroW z) msg (← atCell bytes 8)
  let tx0 ← chainM zero [← hashD salt zero]
  let claim0 ← chainM zero [tx, ⟨← k 10,z,z,z⟩]
  let (did, sums) ← consReadW (← callW (← k 31) z p
    (tx0.wires ++ claim0.wires ++ [z, z, (← allocD key).fromHashPtr, idx advice 11])).toConsPtr
  let (tx', claim') ← consReadW did.toConsPtr
  let (lost, differ) ← consReadW sums.toConsPtr
  requireEqW lost z
  requireEqW differ changes
  let failed ← neZeroW exit
  let ok ← withGuard (← notW failed) (successfulClaim tx tx' claim' slot)
  let refused ← withGuard failed (do
    -- A present wallet and one program of the chain. The instruction
    -- takes the wallet alone. No CPI, sysvar record or changed account cell.
    let (count, _) ← consReadW z.toConsPtr
    sameL [count, n, ro, programAt, nacc, ← byteAt msg at_, idx advice 11, cells, changes]
      [one, ← k 2, one, one, one, z, z, one, z]
    stuckClaim (← keyAt msg z) salt tx slot (idx advice 6) exit)
  let claim ← muxD failed refused ok
  let after ← hashD (dwAt 2) claim
  let left ← remaining -w one
  sem_if (← neZeroW left) then do
    messageM region next left after
  else do
    requireEqW next z
    return (← allocD after).fromHashPtr

/-- One posted message by which its payer gives its own address to a program that was deployed on the ledger: `Assign`, the System program's instruction 1, and nothing else. From then on the program has the
account, and makes it longer in a run of its own. The address holds the rent of an account without data when the message ends, as Solana asks of it. The cells of the advice, at `arg0`: `(lamports after the fee,
the next message)`, `(slot, the program's place in the directory)`, `(message, which deployed program it is)`, `(the region of the next message, _)`, and the digest of the transaction.

The message is of 141 bytes: one signer, two addresses of which the System program's is read-only, the chain and a number, one instruction of 36 bytes. A program in the chain's name gets no account so: it
is above too, and may have made its account there (`cpi::Came`). -/
def assign : SemM Wire := do
  let p ← arg0W
  let remaining ← arg1W
  let advice ← cellsM p 6
  let lam := idx advice 0
  let next := idx advice 1
  let slot := idx advice 2
  let msg := idx advice 4
  let which := idx advice 5
  let region := idx advice 6
  let tx := headD (advice.drop 8)
  let z ← k 0
  let zero := zeroD z
  let w ← cellsM msg 10
  let high : Nat → SemM Wire := fun i => do (← shrW (idx w i) 32) ^w (← shlW (idx w (i+1)) 32)
  requireEqW (idx w 0) (idx (← literal "SSQPLD01").2 0)
  requireEqW (← andW (idx w 1) (← k 0xffffffff)) (← k 0x02010001)
  let payer : DW := ⟨← high 1, ← high 2, ← high 3, ← high 4⟩
  sameL [← high 5, ← high 6, ← high 7, ← high 8] zero.wires
  let chainName ← cellsM (← k 4) 2
  sameL [← high 9, ← high 10, ← high 11] (chainName.drop 1)
  requireEqW (← shrW (idx w 13) 32) (← k 0x00010101)
  requireEqW (← andW (idx w 14) (← k 0xffffffffff)) (← k 0x124)
  let part : Nat → SemM Wire := fun i => do (← shrW (idx w i) 40) ^w (← shlW (idx w (i+1)) 24)
  let to : DW := ⟨← part 14, ← part 15, ← part 16, ← part 17⟩
  requireW (← neZeroW which)
  let _ ← callW (← k 34) (idx advice 3) which to.wires
  requireLtW lam (← k (2^57))
  requireLeW (← k (128 * 0xa0f)) lam
  let (salt, _) ← digestOf (← isZeroW z) msg (← k 149)
  sameD (← hashD (← chainM zero [← hashD salt zero]) payer) tx
  let given ← framed "solana-squared.account/v1" [(32,to.wires), (1,[z]), (0,[])]
  let none_ : Holds := { token := ⟨z.id⟩, mint := ⟨z.id⟩, asset := z, amount := z }
  let pair ← chainM zero [← leafOf zero payer (← constD emptyData) none_ (← lam +w (← constW feeW)), ← leafOf zero payer (headD given) none_ lam]
  let claim ← chainM zero [tx, ⟨← k 10,z,z,z⟩, ⟨← k 6,z,z,z⟩, pair, ⟨← k 9, ← constW feeW, slot, z⟩]
  let after ← hashD (dwAt 2) claim
  let left ← remaining -w (← k 1)
  sem_if (← neZeroW left) then do
    messageM region next left after
  else do
    requireEqW next z
    return (← allocD after).fromHashPtr

/-- The instance's opening, the programs of the chain and the opcode tables of versions 0 and 3. The key is common to all vaults
and programs. Cell 11 on: `(profile, features)`, `(how many programs, where they are described)`, `(the directory, the text of the chain's name)`,
the two tables, `(how many programs were deployed later, what shows them)`, from cell 16 to 26 the state that the batch begins with (`begins`), and `(the region of the first message, _)`. Advice begins after them.
The outputs are how many runs there are and the root of that state. -/
def entry : SemM Wire := do
  let z ← k 0
  let (count,first) ← consReadW z.toConsPtr
  requireLtW z count
  requireLtW count (← k 65)
  let op ← k 1
  let _ ← hereM op (dwAt 6) z
  let opening ← cellsM op 7
  let l ← cellsM (← k 11) 4
  let profile := idx l 0
  let n := idx l 2
  let name := idx l 5
  requireLtW profile (← k 4)
  requireEqW (idx l 1) z
  requireLtW n (← k 256)
  -- The chain's name: its parts at their places in the text, and the digest of the text.
  let size ← (← shlW n 5) +w (← (← shlW n 4) +w (← shlW n 1))
  let start ← pack [(8,[← k 23]), ← literal "solana-squared.chain/v1", (8,[← k 50]), (50,opening.take 7), (8,[z]), (8,[z]), (8,[size])]
  let had ← cellsM name 8
  sameL (had.take 14) (start.2.take 14)
  requireEqW (← andW (idx had 14) (← k 255)) (idx start.2 14)
  -- A ledger may have begun without programs. Its first deployment still opens under the ledger root.
  let hasNames ← neZeroW n
  let _ ← withGuard hasNames (do callW (← k 36) z name)
  let token ← tokenId
  let stop ← pack [(8,[← k 32]), (32,token.wires), (8,[← k 1]), (1,[profile]), (8,[← k 17]),
    (17,[← k 0xa0f, ← k 0x3ff0000000000000, ← k 50])]
  let stopAt ← atCell size namesAt
  for i in List.range 10 do
    let w ← eightAt name (← atCell stopAt (8*i))
    requireEqW (idx stop.2 i) (← if i == 9 then andW w (← k 0xffff) else pure w)
  let (d, d') ← digestOf ⟨z.id⟩ name (← atCell stopAt 74)
  sameL (d.wires ++ [d'.a, d'.b, ← andW d'.c (← k 0xffff)]) (opening.drop 7)
  -- The directory, between the least address and the greatest.
  sameL ((← cellsM (← entryAt z) 3).take 5) (List.replicate 5 z)
  let ones ← constW 0xffffffffffffffff#64
  sameL (← cellsM (← entryAt (← atCell n 1)) 2) (List.replicate 4 ones)
  let _ ← withGuard hasNames (do callW (← k 37) (← k 1) z (List.replicate 4 z))
  let tabs := l.drop 6
  let _ ← callW (← k 29) z (idx tabs 0) [idx tabs 1]
  let root ← begins
  let kind ← cellsM (← k 27) 1
  requireW (← (← idx kind 0 === (← k 25)) ||w (← idx kind 0 === (← k 44)))
  let post ← callW (idx kind 0) first count (dwAt 2).wires
  let o4 ← consAllocW root.d z
  let o3 ← consAllocW root.c o4.fromConsPtr
  let o2 ← consAllocW root.b o3.fromConsPtr
  let o1 ← consAllocW root.a o2.fromConsPtr
  let out ← consAllocW count o1.fromConsPtr
  return (← consAllocW post out.fromConsPtr).fromConsPtr

def entrySrc : SemSrc := SemM.regionC 24 "evidence" 1 8 entry
def runOneSrc : SemSrc := SemM.regionC 25 "run" 1 4 runOne
def touchesSrc : SemSrc := SemM.regionC 26 "touches" 1 7 touches
def dataHeadSrc : SemSrc := SemM.regionC 27 "data_head" 1 1 dataHead
def dataBlockSrc : SemSrc := SemM.regionC 28 "data_block" 1 30 dataBlock
def opTabBothSrc : SemSrc := SemM.regionC 29 "op_table_pair" 1 1 opTabBoth
def textSrc : SemSrc := SemM.regionC 30 "text" 1 28 text
def accountSrc : SemSrc := SemM.regionC 31 "account" 1 12 account
def positionSrc : SemSrc := SemM.regionC 32 "position" 1 2 position
def distinctSrc : SemSrc := SemM.regionC 33 "distinct" 1 6 distinct
def programSrc : SemSrc := SemM.regionC 34 "program" 1 4 program
def tailSrc : SemSrc := SemM.regionC 35 "tail" 1 7 tail
def namesSrc : SemSrc := SemM.regionC 36 "names" 1 0 names
def asksSrc : SemSrc := SemM.regionC 38 "asks" 1 0 asks
def curveSrc : SemSrc := SemM.regionC 39 "curve" 1 4 curve
def reducesSrc : SemSrc := SemM.regionC 40 "reduces" 1 8 reduces
def directorySrc : SemSrc := SemM.regionC 37 "directory" 1 4 directory
def deployedSrc : SemSrc := SemM.regionC 41 "deployed" 1 4 deployed
def underSrc : SemSrc := SemM.regionC 42 "under" 1 8 under
def climbSrc : SemSrc := SemM.regionC 43 "climb" 1 6 climb
def assignSrc : SemSrc := SemM.regionC 44 "assign" 1 4 assign

def sbpfEvidenceBook : SemBook :=
  { name := "solana_squared_sbpf_evidence"
    hashKind := .turboShake12
    rootMode := .arenaHashPtr
    srcs := FpPcsLink.relocate 0 repeatedSparse ++
      [entrySrc, runOneSrc, touchesSrc, dataHeadSrc, dataBlockSrc, opTabBothSrc, textSrc, accountSrc, positionSrc,
       distinctSrc, programSrc, tailSrc, namesSrc, directorySrc, asksSrc, curveSrc, reducesSrc, deployedSrc, underSrc, climbSrc, assignSrc] }

def emit (dir : String) : IO Unit := do
  IO.FS.createDirAll dir
  Fold.writeBook dir sbpfEvidenceBook.name sbpfEvidenceBook ⟨4,5⟩

def main (args : List String) : IO Unit := do
  let dir := args.headD "../crates/panzk-zkvm/artifacts/sem_vm"
  emit dir

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
