import Dsig.Emit.Aes128GcmFalsifiers
import Dsig.Emit.Aes128GcmPtGctr

/-!
# Falsifiers of the AES-128-GCM descriptor with the plaintext

A witness generator for the tables `rk`, `csb` and `ctr` of `aes128GcmPtDescriptor m n`, on top of
the generator of `Dsig.Emit.Aes128GcmFalsifiers`, and executable checks (`kat_*`, run by `lake exe dsig-kats`) on a 13-byte message
(`m = 2`, `n = 1`, so the last three bytes of the block are absent) under a key with sixteen
distinct nonzero bytes, disclosing plaintext bytes `1 .. 3`:

* the honest witness satisfies the descriptor, and the extractors of
  `aes128GcmPtDescriptor_sound_key` return the key, the plaintext `gctr key iv ct` and the
  disclosed bytes;
* each tampered witness deviates at one place and recomputes everything after it: it is rejected,
  accepted by the descriptor without the one gate or pull it breaks, and on it the extracted
  plaintext is not GCTR of the ciphertext under the extracted key, a disclosed byte is not the
  extracted plaintext's byte, or a disclosed position is not a position of the ciphertext.
-/

namespace Dsig.Emit.Aes128Gcm.PtFalsifiers

open Dsig.Ir Dsig.Piop Dsig.Emit.RealCrypto Dsig.Emit.Aes128Gcm Dsig.Emit.Aes128Gcm.Falsifiers

set_option autoImplicit false

/-- Deviations in `ctr`: the counter encrypted for block `c`; the round key of a row; an S-box
output `(block, round, byte)`; the state leaving a row; the state a row reads; a delta added to the
`ed` bytes of a row, with the row's output following from it; the plaintext block; and single
cells overwritten at the end. -/
structure PtTamper where
  counter : Nat → Nat := fun c => c + 2
  key : Nat → Nat → List Nat → List Nat := fun _ _ k => k
  sbox : Nat → Nat → Nat → Nat → Nat := fun _ _ _ y => y
  state : Nat → Nat → List Nat → List Nat := fun _ _ s => s
  stateIn : Nat → Nat → List Nat → List Nat := fun _ _ s => s
  dDelta : Nat → Nat → List Nat := fun _ _ => zeroBlock
  pt : Nat → List Nat → List Nat := fun _ p => p
  cells : List (String × String × Nat × Nat) := []

/-- The assignment of `aes128GcmPtDescriptor m n` without multiplicities, and the public tag. -/
def ptColumns (m n : Nat) (key iv xs ct : List Nat) (disc : List (Option Nat)) (pp : PtTamper) :
    Cols × List Nat := Id.run do
  let (c0, tag) := columns m key iv xs {}
  let mut c := c0
  let T := 1 <<< cLog n
  for r in [0:11] do
    c := setBytes c rkT "rk" 16 r (roundKey key r)
  for blk in [0:n] do
    let base := 16 * blk
    let keyAt := fun r => pp.key blk r (roundKey key r)
    let mut s := pp.state blk 0 (xorBlock (ctrBlock iv (pp.counter blk)) (keyAt 0))
    c := setBits c ctrT "iv" T base 96 (leBit iv)
    c := setBits c ctrT "k" T base 128 (leBit (keyAt 0))
    c := setBits c ctrT "eo" T base 128 (leBit s)
    for r in [1:11] do
      let R := base + r
      let sIn := pp.stateIn blk r s
      let t := mkBlock fun i => pp.sbox blk r i (sboxF (sIn.getD i 0))
      c := setBytes c ctrT "es" T R sIn
      c := setBits c ctrT "et" T R 128 (leBit t)
      let a := fun i q tt => leBit t (8 * srIdx (colPos i q) + tt)
      let dd := pp.dDelta blk r
      c := setBits c ctrT "ed" T R 128 fun k => (a (k / 8) 0 (k % 8) + a (k / 8) 1 (k % 8) + leBit dd k) % 2
      let sr := shiftRows t
      let mixed := xorBlock (mixColumns sr) (mkBlock fun i => xtime (dd.getD i 0))
      s := pp.state blk r (xorBlock (if r == 10 then sr else mixed) (keyAt r))
      c := setBits c ctrT "k" T R 128 (leBit (keyAt r))
      c := setBits c ctrT "eo" T R 128 (leBit s)
    let R := base + 10
    let p := pp.pt blk (mkBlock fun i =>
      if base + i < ct.length then ct.getD (base + i) 0 ^^^ s.getD i 0 else 0)
    c := setBits c ctrT "pt" T R 128 (leBit p)
    for i in [0:16] do
      let o := disc.getD (base + i) none
      c := setCol c ctrT (bitCol "cx" i) T R (ct.getD (base + i) 0)
      c := setCol c ctrT (bitCol "cm" i) T R (if base + i < ct.length then 1 else 0)
      c := setCol c ctrT (bitCol "dm" i) T R (if o.isSome then 1 else 0)
      c := setCol c ctrT (bitCol "dp" i) T R (o.getD 0)
  for (t, col, r, v) in pp.cells do
    c := setCol c t col (if t == ctrT then T else 16) r v
  return (c, tag)

def ptAssignment (m n : Nat) (key iv xs ct : List Nat) (disc : List (Option Nat)) (pp : PtTamper) :
    TableAssignment × List Nat :=
  let (c, tag) := ptColumns m n key iv xs ct disc pp
  (asAssign (fillMults (aes128GcmPtDescriptor m n) c), tag)

/-! ## A 13-byte message -/

def pKey : List Nat := (List.range 16).map fun i => (37 * i + 11) % 256
def pIv : List Nat := (List.range 12).map fun i => (91 * i + 5) % 256
def pPt : List Nat := (List.range 13).map fun i => (29 * i + 200) % 256
def pCt : List Nat := gctr pKey pIv pPt
def pX : List Nat := ghashInput [] pCt
/-- Plaintext bytes `1 .. 3` are disclosed. -/
def pDisc : List (Option Nat) := [none] ++ (List.range 3).map (fun i => some (pPt.getD (i + 1) 0))

def kat_Aes128GcmPtFalsifiers_1 : Unit → Bool := fun _ => decide (pX.length == 16 * 2)

def ptDesc : CanonicalDescriptor := aes128GcmPtDescriptor 2 1

def ptWithoutGate (name : String) : CanonicalDescriptor :=
  { ptDesc with polyGates := ptDesc.polyGates.filter (·.name != name) }

def ptWithoutPull (name : String) : CanonicalDescriptor :=
  { ptDesc with logupPulls := ptDesc.logupPulls.filter (·.name != name) }

def honest := ptAssignment 2 1 pKey pIv pX pCt pDisc {}

/-- The honest witness is accepted; its extracted key is the key, its extracted plaintext is the
message and GCTR of the ciphertext, its tag is the specification's, and the disclosed bytes are
the message's. -/
def honestOk : Bool :=
  let a := honest.1
  let pt := ptOf 2 1 a a pCt.length
  accepts ptDesc a && honest.2 == aes128GcmTag pKey pIv [] pCt && keyOf 2 a a == pKey &&
    pt == pPt && pt == gctr pKey pIv pCt &&
    (List.range 16).all fun b => match pDisc.getD b none with
      | some v => pt.getD b 0 == v
      | none => true

def kat_Aes128GcmPtFalsifiers_2 : Unit → Bool := fun _ => decide (honestOk)

/-- A tampered witness is rejected, accepted once `weak` drops the constraint it breaks, and `bad`
holds of it. -/
def falsifierOk (disc : List (Option Nat)) (pp : PtTamper) (weak : CanonicalDescriptor)
    (bad : TableAssignment → Bool) : Bool :=
  let a := (ptAssignment 2 1 pKey pIv pX pCt disc pp).1
  !accepts ptDesc a && accepts weak a && bad a

/-- The extracted plaintext is not GCTR of the ciphertext under the extracted key. -/
def ptWrong (a : TableAssignment) : Bool := ptOf 2 1 a a pCt.length != gctr (keyOf 2 a a) pIv pCt

/- The block encrypts counter `3` instead of `2`, and its plaintext is the ciphertext XOR that
keystream; nothing is disclosed. Only `c_in120` (bit 0 of byte 15, where `2` and `3` differ)
fails. -/
def kat_Aes128GcmPtFalsifiers_3 : Unit → Bool := fun _ => decide (falsifierOk [] { counter := fun c => c + 3 } (ptWithoutGate "c_in120") ptWrong)

/- Plaintext byte 4 has bit 0 flipped: the plaintext block does not match the keystream. Only
`c_ct4` fails. -/
def kat_Aes128GcmPtFalsifiers_4 : Unit → Bool := fun _ => decide (falsifierOk pDisc { pt := fun _ p => flip0 p 4 } (ptWithoutGate "c_ct4") ptWrong)

/- The public disclosed byte 2 has bit 0 flipped. Only `c_dp2` fails; the extracted plaintext is
still GCTR of the ciphertext, and the disclosed byte is not its byte 2. -/
def kat_Aes128GcmPtFalsifiers_5 : Unit → Bool := fun _ => decide (falsifierOk pDisc { cells := [(ctrT, bitCol "dp" 2, 10, pPt.getD 2 0 ^^^ 1)] } (ptWithoutGate "c_dp2")
  fun a => !ptWrong a && (ptOf 2 1 a a pCt.length).getD 2 0 != (a ctrT (bitCol "dp" 2) 10).val)

/- The disclosure names byte 14 of the 13-byte message, with the plaintext bits the witness chose
there (`0`), so `c_dp14` holds. Only `c_dx14` fails; on the weakened descriptor a position outside
the ciphertext is disclosed. -/
def kat_Aes128GcmPtFalsifiers_6 : Unit → Bool := fun _ => decide (falsifierOk ((List.range 15).map fun b => if b == 14 then some 0 else none) {} (ptWithoutGate "c_dx14")
  fun a => (a ctrT (bitCol "dm" 14) 10).val == 1 && pCt.length ≤ 14)

/-- The checks above, run compiled by `lake exe dsig-kats` (`KatMain.lean`), not at elaboration. -/
def kats_Aes128GcmPtFalsifiers : List (String × (Unit → Bool)) := [
  ("kat_Aes128GcmPtFalsifiers_1", kat_Aes128GcmPtFalsifiers_1),
  ("kat_Aes128GcmPtFalsifiers_2", kat_Aes128GcmPtFalsifiers_2),
  ("kat_Aes128GcmPtFalsifiers_3", kat_Aes128GcmPtFalsifiers_3),
  ("kat_Aes128GcmPtFalsifiers_4", kat_Aes128GcmPtFalsifiers_4),
  ("kat_Aes128GcmPtFalsifiers_5", kat_Aes128GcmPtFalsifiers_5),
  ("kat_Aes128GcmPtFalsifiers_6", kat_Aes128GcmPtFalsifiers_6)
]

end Dsig.Emit.Aes128Gcm.PtFalsifiers
