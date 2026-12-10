import Std.Data.HashMap
import Dsig.Emit.Aes128GcmDescriptor

/-!
# Falsifiers of the AES-128-GCM descriptor

An executable witness generator for `aes128GcmDescriptor m` and executable checks (`kat_*`,
run compiled by `lake exe dsig-kats`, not by the kernel or at elaboration) on GCM test case 2 (`m = 2`):

* the honest witness satisfies the descriptor and its tag is the specification's tag;
* each tampered witness deviates at one place and recomputes everything after it, so it breaks
  one gate or pull and nothing else. It is rejected by the descriptor, accepted by the descriptor
  with that gate or pull removed, and its public tag differs from the honest tag. Multiplicities
  are recounted from the tampered rows.
-/

namespace Dsig.Emit.Aes128Gcm.Falsifiers

open Dsig.Ir Dsig.Piop Dsig.Emit.RealCrypto Dsig.Emit.Aes128Gcm

set_option autoImplicit false

/-- Deviations from the honest computation: the round key of a row; the key schedule's S-box
output `(row, j, y)`, with the round key following from it; an S-box output byte of a row and
block; the state leaving a row (row `0`: the initial state); the state a row reads; a delta
added to the `d` bytes of a row and block, with the row's output following from it; on a GHASH
row the `Z` produced, the `Z` read and the `V` produced; at the start of block `i` the `Y_i` and
the `H` read; on the tag row the `Y_m` and the `E_K(J0)` read; the public tag; and single cells
`(table, column, row, value)` overwritten at the end. -/
structure Tamper where
  key : Nat → List Nat → List Nat := fun _ k => k
  ksbox : Nat → Nat → Nat → Nat := fun _ _ y => y
  sbox : Nat → String → Nat → Nat → Nat := fun _ _ _ y => y
  state : Nat → String → List Nat → List Nat := fun _ _ s => s
  stateIn : Nat → String → List Nat → List Nat := fun _ _ s => s
  dDelta : Nat → String → List Nat := fun _ _ => zeroBlock
  z : Nat → List Bool → List Bool := fun _ z => z
  zIn : Nat → List Bool → List Bool := fun _ z => z
  vOut : Nat → List Bool → List Bool := fun _ v => v
  yIn : Nat → List Nat → List Nat := fun _ y => y
  hIn : Nat → List Bool → List Bool := fun _ h => h
  finY : List Nat → List Nat := id
  finJ : List Nat → List Nat := id
  tag : List Nat → List Nat := id
  cells : List (String × String × Nat × Nat) := []

abbrev Cols := Std.HashMap (String × String) (Array Nat)

def sbArr : Array Nat := sboxTable.toArray

def sboxF (x : Nat) : Nat := sbArr[x]?.getD 0

/-- Bit `n` of a block, bit `8 i + t` being bit `t` of byte `i`. -/
def leBit (b : List Nat) (n : Nat) : Nat := ((b.getD (n / 8) 0) >>> (n % 8)) % 2

def setCol (c : Cols) (t col : String) (rows : Nat) (r v : Nat) : Cols :=
  let a := (c.get? (t, col)).getD (Array.replicate rows 0)
  c.insert (t, col) (a.set! r v)

def setBits (c : Cols) (t f : String) (rows r : Nat) (n : Nat) (bit : Nat → Nat) : Cols :=
  (List.range n).foldl (fun c j => setCol c t (bitCol f j) rows r (bit j)) c

def setBytes (c : Cols) (t f : String) (rows r : Nat) (b : List Nat) : Cols :=
  (List.range b.length).foldl (fun c i => setCol c t (bitCol f i) rows r (b.getD i 0)) c

def rotl (v : List Bool) (j : Nat) : List Bool := (List.range 128).map fun k => v.getD ((k + j) % 128) false

/-- The rows of `aes` for block `p` (`"h"` or `"j"`) with input `inp`; returns the columns and the
final state. -/
def aesBlock (tp : Tamper) (c : Cols) (p : String) (inp : List Nat) (keys : Nat → List Nat) :
    Cols × List Nat := Id.run do
  let mut c := c
  let mut s := tp.state 0 p (xorBlock inp (keys 0))
  c := setBits c aesT (p ++ "o") 16 0 128 (leBit s)
  for r in [1:11] do
    let sIn := tp.stateIn r p s
    let t := mkBlock fun i => tp.sbox r p i (sboxF (sIn.getD i 0))
    c := setBytes c aesT (p ++ "s") 16 r sIn
    c := setBits c aesT (p ++ "t") 16 r 128 (leBit t)
    let a := fun i q tt => leBit t (8 * srIdx (colPos i q) + tt)
    let dd := tp.dDelta r p
    c := setBits c aesT (p ++ "d") 16 r 128 fun n =>
      (a (n / 8) 0 (n % 8) + a (n / 8) 1 (n % 8) + leBit dd n) % 2
    let sr := shiftRows t
    let mixed := xorBlock (mixColumns sr) (mkBlock fun i => xtime (dd.getD i 0))
    s := tp.state r p (xorBlock (if r == 10 then sr else mixed) (keys r))
    c := setBits c aesT (p ++ "o") 16 r 128 (leBit s)
  return (c, s)

/-- The full assignment of `aes128GcmDescriptor m` for key `key`, IV `iv` and GHASH input `xs`,
without multiplicities, and the public tag. -/
def columns (m : Nat) (key iv xs : List Nat) (tp : Tamper) : Cols × List Nat := Id.run do
  let ghRows := 1 <<< ghLog m
  let mut c : Cols := {}
  -- key schedule
  let mut keys : Array (List Nat) := #[key]
  let gOf := fun (r : Nat) (kp : List Nat) =>
    (List.range 4).map fun j => tp.ksbox r j (sboxF (kp.getD (12 + (j + 1) % 4) 0))
  for r in [1:11] do
    let kp := keys[r - 1]!
    let honestG := (List.range 4).map fun j => sboxF (kp.getD (12 + (j + 1) % 4) 0)
    let gd := xorBlock (mkBlock fun i => (gOf r kp).getD (i % 4) 0) (mkBlock fun i => honestG.getD (i % 4) 0)
    keys := keys.push (tp.key r (xorBlock (nextKey kp (rcon (r - 1))) gd))
  let kf := fun r => keys[r]?.getD []
  for r in [0:11] do
    c := setBits c aesT "k" 16 r 128 (leBit (kf r))
  for r in [1:11] do
    let kp := kf (r - 1)
    c := setBits c aesT "kp" 16 r 128 (leBit kp)
    c := setBits c aesT "g" 16 r 32 (leBit (gOf r kp))
  let (c1, h) := aesBlock tp c "h" zeroBlock kf
  let (c2, ej) := aesBlock tp c1 "j" (j0 iv) kf
  c := c2
  -- GHASH
  let y := blockBits h
  let mut yi := zeroBlock
  for i in [0:m] do
    let yt := tp.yIn i yi
    let x := blockBits (xorBlock yt (blockAt xs i))
    let yb := blockBits yt
    let mut z : List Bool := List.replicate 128 false
    let mut v := tp.hIn i y
    for j in [0:128] do
      let r := 128 * i + j
      z := tp.zIn r z
      let zn := tp.z r (gfAdd (x.getD j false) z v)
      let vn := tp.vOut r (gfShift v)
      let wv := rotl yb j
      c := setBits c ghT "zp" ghRows r 128 fun k => (z.getD k false).toNat
      c := setBits c ghT "v" ghRows r 128 fun k => (v.getD k false).toNat
      c := setBits c ghT "w" ghRows r 128 fun k => (wv.getD k false).toNat
      c := setBytes c ghT "z" ghRows r (bitsBlock zn)
      c := setBytes c ghT "vn" ghRows r (bitsBlock vn)
      c := setCol c ghT "xb" ghRows r ((blockBits (blockAt xs i)).getD j false).toNat
      z := zn
      v := vn
    yi := bitsBlock z
  -- tag row
  let (yf, ejf) := (tp.finY yi, tp.finJ ej)
  let tag := tp.tag (xorBlock yf ejf)
  c := setBits c aesT "ht" 16 11 128 (leBit yf)
  c := setBits c aesT "jt" 16 11 128 (leBit ejf)
  let a := fun (f : String) i q tt => (((c.get? (aesT, bitCol f (8 * srIdx (colPos i q) + tt))).getD #[])[11]?).getD 0
  c := setBits c aesT "hd" 16 11 128 fun n => (a "ht" (n / 8) 0 (n % 8) + a "ht" (n / 8) 1 (n % 8)) % 2
  c := setBits c aesT "jd" 16 11 128 fun n => (a "jt" (n / 8) 0 (n % 8) + a "jt" (n / 8) 1 (n % 8)) % 2
  c := setBytes c aesT "tag" 16 11 tag
  c := setBits c aesT "iv" 16 0 96 (leBit iv)
  for (t, col, r, v) in tp.cells do
    c := setCol c t col (if t == ghT then ghRows else if t == sbT then 256 else 16) r v
  return (c, tag)

def asAssign (c : Cols) : TableAssignment :=
  fun t col r => Fp61.ofNat (((c.get? (t, col)).bind (·[r]?)).getD 0)

/-- Fill every multiplicity column of `d` by counting the active source tuples of its pull. -/
def fillMults (d : CanonicalDescriptor) (c : Cols) : Cols := Id.run do
  let mut c := c
  for p in d.logupPulls do
    match d.tables.find? (·.name == p.source), d.tables.find? (·.name == p.target) with
    | some src, some tgt =>
      let a := asAssign c
      let mut counts : Std.HashMap (List Nat) Nat := {}
      for r in List.range (1 <<< src.logRows) do
        let env := evalEmitColAt (d := d) a a src r
        if (evalEmitExpr env p.selector).val == 1 then
          let tup := (evalEmitTuple env p.sourceTuple).map (·.val)
          counts := counts.insert tup (counts.getD tup 0 + 1)
      let mut col := Array.replicate (1 <<< tgt.logRows) 0
      for j in List.range (1 <<< tgt.logRows) do
        let env := evalEmitColAt (d := d) a a tgt j
        let tup := (evalEmitTuple env p.targetTuple).map (·.val)
        let n := counts.getD tup 0
        col := col.set! j n
        counts := counts.insert tup 0
      c := c.insert (tgt.name, p.multiplicity) col
    | _, _ => pure ()
  return c

def assignment (m : Nat) (key iv xs : List Nat) (tp : Tamper) : TableAssignment × List Nat :=
  let (c, tag) := columns m key iv xs tp
  (asAssign (fillMults (aes128GcmDescriptor m) c), tag)

def accepts (d : CanonicalDescriptor) (a : TableAssignment) : Bool := checkSatBool d a a

/-! ## GCM test case 2 -/

def tcKey : List Nat := hx "00000000000000000000000000000000"
def tcIv : List Nat := hx "000000000000000000000000"
def tcCt : List Nat := hx "0388dace60b6a392f328c2b971b2fe78"
def tcX : List Nat := ghashInput [] tcCt

def withoutGate (name : String) : CanonicalDescriptor :=
  { aes128GcmDescriptor 2 with polyGates := (aes128GcmDescriptor 2).polyGates.filter (·.name != name) }

def withoutPull (name : String) : CanonicalDescriptor :=
  { aes128GcmDescriptor 2 with logupPulls := (aes128GcmDescriptor 2).logupPulls.filter (·.name != name) }

/-- The specification's tag of test case 2. -/
def tcTag : List Nat := aes128GcmTag tcKey tcIv [] tcCt

/-- The honest witness satisfies the descriptor and carries the specification's tag, which is the
published tag of test case 2. -/
def honestOk : Bool :=
  let (a, tag) := assignment 2 tcKey tcIv tcX {}
  accepts (aes128GcmDescriptor 2) a && tag == tcTag && tcTag == hx "ab6e47d42cec13bdf53a67b21257bddf"

def kat_Aes128GcmFalsifiers_1 : Unit → Bool := fun _ => decide (honestOk)

/-- A tampered witness is rejected, accepted once `weak` drops the constraint it breaks, and
carries a tag other than the honest one when `forged`, the honest tag otherwise. -/
def falsifierOk (tp : Tamper) (weak : CanonicalDescriptor) (forged : Bool) : Bool :=
  let (a, tag) := assignment 2 tcKey tcIv tcX tp
  !accepts (aes128GcmDescriptor 2) a && accepts weak a && (if forged then tag != tcTag else tag == tcTag)

def flip0 (b : List Nat) (i : Nat) : List Nat := b.set i (b.getD i 0 ^^^ 1)

/- Round key 5 has bit 0 of byte 3 flipped, carried through the word chaining of the same key
(bytes 7, 11, 15); later round keys and both encryptions follow it. Only the key-schedule gate
`key24` (row 5) fails. -/
def kat_Aes128GcmFalsifiers_2 : Unit → Bool := fun _ => decide (falsifierOk { key := fun r k => if r == 5 then flip0 (flip0 (flip0 (flip0 k 3) 7) 11) 15 else k }
  (withoutGate "key24") true)

/- Round 3 of `E_K(0^128)` uses a wrong S-box output for byte 7; the round continues from it.
Only the S-box pull `sb_h7` fails. -/
def kat_Aes128GcmFalsifiers_3 : Unit → Bool := fun _ => decide (falsifierOk { sbox := fun r p i y => if r == 3 && p == "h" && i == 7 then y ^^^ 1 else y }
  (withoutPull "sb_h7") true)

/- Round 4 of `E_K(J0)` leaves a state with bit 0 flipped; later rounds continue from it. Only
the MixColumns gate `j_mc0` (row 4) fails. -/
def kat_Aes128GcmFalsifiers_4 : Unit → Bool := fun _ => decide (falsifierOk { state := fun r p s => if r == 4 && p == "j" then flip0 s 0 else s }
  (withoutGate "j_mc0") true)

/- GHASH row 77 produces `Z` with bit 5 flipped; later steps continue from it. Only the gate
`gh_z0` (row 77) fails. -/
def kat_Aes128GcmFalsifiers_5 : Unit → Bool := fun _ => decide (falsifierOk { z := fun r z => if r == 77 then z.set 5 (!z.getD 5 false) else z }
  (withoutGate "gh_z0") true)

/- Round 6 of `E_K(0^128)` reads a state other than the one round 5 left; the round continues
from it. Only the pull `aes_chain` fails. -/
def kat_Aes128GcmFalsifiers_6 : Unit → Bool := fun _ => decide (falsifierOk { stateIn := fun r p s => if r == 6 && p == "h" then flip0 s 2 else s }
  (withoutPull "aes_chain") true)

/- The public tag has bit 0 of byte 0 flipped. Only the tag gate `tag0` fails. -/
def kat_Aes128GcmFalsifiers_7 : Unit → Bool := fun _ => decide (falsifierOk { tag := fun t => flip0 t 0 } (withoutGate "tag0") true)

/- The column `kp0` holds `2` on the padding row `13`, where no other constraint reads it. Only
its booleanity gate `ab_kp0` fails; the tag is the honest one. -/
def kat_Aes128GcmFalsifiers_8 : Unit → Bool := fun _ => decide (falsifierOk { cells := [(aesT, bitCol "kp" 0, 13, 2)] } (withoutGate "ab_kp0") false)

/-- The checks above, run compiled by `lake exe dsig-kats` (`KatMain.lean`), not at elaboration. -/
def kats_Aes128GcmFalsifiers : List (String × (Unit → Bool)) := [
  ("kat_Aes128GcmFalsifiers_1", kat_Aes128GcmFalsifiers_1),
  ("kat_Aes128GcmFalsifiers_2", kat_Aes128GcmFalsifiers_2),
  ("kat_Aes128GcmFalsifiers_3", kat_Aes128GcmFalsifiers_3),
  ("kat_Aes128GcmFalsifiers_4", kat_Aes128GcmFalsifiers_4),
  ("kat_Aes128GcmFalsifiers_5", kat_Aes128GcmFalsifiers_5),
  ("kat_Aes128GcmFalsifiers_6", kat_Aes128GcmFalsifiers_6),
  ("kat_Aes128GcmFalsifiers_7", kat_Aes128GcmFalsifiers_7),
  ("kat_Aes128GcmFalsifiers_8", kat_Aes128GcmFalsifiers_8)
]

end Dsig.Emit.Aes128Gcm.Falsifiers
