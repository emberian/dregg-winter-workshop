import PanZk.Native.Words

namespace PanZk.Native

private def exprNodeDomain : UInt64 := 0x5A4C4558504E4431
private def exprCertDomain : UInt64 := 0x5A4C455850435431

@[inline] private def pairExprHashes (x y : D4) : D4 :=
  ts12 x.a x.b x.c x.d y.a y.b y.c y.d

@[inline] private def exprNodeHash (m : UInt64) (h : D4) : D4 :=
  ts12 exprNodeDomain (m &&& 0xFFFFFFFF) h.a h.b h.c h.d 0 0

-- Keep both bounds in their packed positions. Only the body is under a binder.
@[inline] private def mergeBounds (a b : UInt64) (binds : Bool) : UInt64 :=
  let rb := b &&& 0xFFFF0000
  let rb := if binds && rb != 0 then rb - 0x10000 else rb
  let rng := max (a &&& 0xFFFF0000) rb
  let fvb := max (a &&& 0xFFFFFFFF00000000) (b &&& 0xFFFFFFFF00000000)
  fvb ||| rng ||| ((a ||| b) &&& 0x300)

private def writeExpr (out : ByteArray) (i : Nat)
    (isNode m d1 kids aux : UInt64) (h : D4) : ByteArray :=
  let bd := ts12 d1 kids aux h.a h.b h.c h.d 0
  let leaf := ts12 exprCertDomain i.toUInt64 m bd.a bd.b bd.c bd.d 0
  let p := 13 * i
  let out := writeWord out p isNode
  let out := writeWord out (p + 1) m
  let out := writeWord out (p + 2) d1
  let out := writeWord out (p + 3) kids
  let out := writeWord out (p + 4) aux
  let out := writeD out (p + 5) h
  writeD out (p + 9) leaf

-- Each input row holds the expression tag followed by up to five arguments.
-- Read child summaries directly from the completed prefix of the owned output.
private def encodeExpr (lvls input : @& ByteArray) (out : ByteArray)
    (nLevels i : Nat) : ByteArray := Id.run do
  let p := 6 * i
  let tag := readWord input p
  let x := readWord input (p + 1)
  if tag == 0 || tag == 1 || tag == 8 then
    -- Bvar, Fvar and LitNat each carry a single full-width word.
    let m := if tag == 0 then ((x + 1) &&& 0xFFFF) <<< 16
             else if tag == 1 then (0x101 : UInt64) ||| ((x + 1) <<< 32)
             else tag
    let h := ts12 exprNodeDomain (m &&& 0xFFFFFFFF) x 0 0 0 0 0
    return writeExpr out i 0 m x 0 0 h
  if tag == 10 then
    -- OpaqueSubterm supplies its packed summary and original expression hash.
    let m := (x &&& 0xFFFFFFFFFFFF0700) ||| 10
    return writeExpr out i 0 m 0 0 0 (readD input (p + 2))
  let y := readWord input (p + 2)
  let z := readWord input (p + 3)
  if tag == 2 || tag == 3 then
    -- Sort(level) or Const(id, level list, constructor normal form).
    let u := if tag == 2 then x else y
    if u > 0xFFFFFFFF || u.toNat >= nLevels then return ByteArray.empty
    let l := 12 * u.toNat
    let lh := readD lvls (l + 4)
    let m := tag ||| (if readWord lvls (l + 3) != 0 then 0x200 else 0)
    if tag == 2 then
      return writeExpr out i 0 m 0 0 (u <<< 32) (exprNodeHash m lh)
    if z > 1 then return ByteArray.empty
    let m := m ||| (z <<< 10)
    let h := ts12 exprNodeDomain m x (readWord lvls (l + 2)) lh.a lh.b lh.c lh.d
    return writeExpr out i 0 m x 0 (u <<< 32) h
  if tag == 9 then
    -- Proj(structure id, field index, child) hashes the full field index.
    if z > 0xFFFFFFFF || z.toNat >= i then return ByteArray.empty
    let c := 13 * z.toNat
    let m := (readWord out (c + 1) &&& 0xFFFFFFFFFFFF0300) ||| 9
    let ch := readD out (c + 5)
    let h := ts12 exprNodeDomain (m &&& 0xFFFFFFFF) x y ch.a ch.b ch.c ch.d
    return writeExpr out i 1 m x z (y <<< 32) h
  if tag < 4 || tag > 7 then return ByteArray.empty
  if x > 0xFFFFFFFF || y > 0xFFFFFFFF || x.toNat >= i || y.toNat >= i then
    return ByteArray.empty
  let a := 13 * x.toNat
  let b := 13 * y.toNat
  let ma := readWord out (a + 1)
  let mb := readWord out (b + 1)
  let kids := x ||| (y <<< 32)
  let ab := pairExprHashes (readD out (a + 5)) (readD out (b + 5))
  if tag == 7 then
    -- LetE(type, value, body).
    if z > 0xFFFFFFFF || z.toNat >= i then return ByteArray.empty
    let c := 13 * z.toNat
    let m := tag ||| mergeBounds (mergeBounds ma mb false) (readWord out (c + 1)) true
    let abc := pairExprHashes ab (readD out (c + 5))
    return writeExpr out i 1 m 0 kids z (exprNodeHash m abc)
  -- App, Lam and ForallE. Only App propagates constructor normal form.
  let nf := if tag == 4 then ma &&& mb &&& 0x400 else 0
  let m := tag ||| nf ||| mergeBounds ma mb (tag != 4)
  return writeExpr out i 1 m 0 kids 0 (exprNodeHash m ab)

/-- Certify topologically ordered expressions into a preallocated 13-word row
per input. Invalid dimensions, tags or handles yield an empty buffer. -/
@[export panzk_cert_exprs]
def certExprs (lvls input : ByteArray) (out : ByteArray) : ByteArray := Id.run do
  let n := input.size / 48
  if lvls.size % 96 != 0 || input.size % 48 != 0 || out.size != n * 104 then
    return ByteArray.empty
  let nLevels := lvls.size / 96
  let mut out := out
  for i in [:n] do
    out := encodeExpr lvls input out nLevels i
    if out.size == 0 then return out
  return out

end PanZk.Native
