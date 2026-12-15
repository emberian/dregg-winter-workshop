import Dsig.Emit.TurboShake

/-! Pure meanings of the three native accelerators. The native build supplies
the word loads/stores and the fixed-input permutation via the C ABI. -/
namespace PanZk.Native

structure D4 where
  a : UInt64
  b : UInt64
  c : UInt64
  d : UInt64
  deriving DecidableEq, Repr

def hashSpec (a b c d e f g h : UInt64) : D4 :=
  let st := Dsig.Emit.keccakP12 {
    a00 := a, a01 := b, a02 := c, a03 := d,
    a04 := e, a05 := f, a06 := g, a07 := h, a08 := 31, a16 := 0x8000000000000000 }
  ⟨st.a00, st.a01, st.a02, st.a03⟩

@[extern "panzk_ts12"]
def ts12 (a b c d e f g h : UInt64) : D4 := hashSpec a b c d e f g h

@[extern "panzk_read_word"]
def readWord (buf : @& ByteArray) (i : @& Nat) : UInt64 :=
  if (i + 1) * 8 ≤ buf.size then
    (List.range 8).foldl (fun x j =>
      x ||| (buf[8*i+j]!.toUInt64 <<< (8*j).toUInt64)) 0
  else 0

@[extern "panzk_write_word"]
def writeWord (buf : ByteArray) (i : @& Nat) (v : UInt64) : ByteArray :=
  if (i + 1) * 8 ≤ buf.size then
    (List.range 8).foldl (fun b j =>
      b.set! (8*i+j) (v >>> (8*j).toUInt64).toUInt8) buf
  else buf

@[inline] def readD (buf : @& ByteArray) (i : Nat) : D4 :=
  ⟨readWord buf i, readWord buf (i+1), readWord buf (i+2), readWord buf (i+3)⟩

@[inline] def writeD (buf : ByteArray) (i : Nat) (v : D4) : ByteArray :=
  let buf := writeWord buf i v.a
  let buf := writeWord buf (i+1) v.b
  let buf := writeWord buf (i+2) v.c
  writeWord buf (i+3) v.d

/-- Both certificate tables have four metadata words and a four-word
semantic digest. Only their interpretation of the metadata differs. -/
@[inline] def writeRow (out : ByteArray) (i : Nat) (header digest : D4) : ByteArray :=
  writeD (writeD out (8*i) header) (8*i+4) digest

/-- An executable control using Lean's own round implementation. -/
@[export panzk_hash_control]
def hashControl (input : ByteArray) (out : ByteArray) : ByteArray :=
  let x := readD input 0
  let y := readD input 4
  writeD out 0 (hashSpec x.a x.b x.c x.d y.a y.b y.c y.d)

end PanZk.Native
