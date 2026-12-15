import PanZk.Native.Words

namespace PanZk.Native

private def domLvlNode : UInt64 := 0x5A4C4C564C4E4431
private def domLvlCert : UInt64 := 0x5A4C4C564C435431

@[inline] private def levelBase (i : Nat) : Nat := 12 * i

/-- Every accepted child summary, including all four digest words, is in
the completed prefix of the output buffer. -/
private theorem childSummaryBefore (child i : Nat) (h : child < i) :
    levelBase child + 7 < levelBase i := by
  unfold levelBase
  omega

@[inline] private def writeLevel (out : ByteArray) (i : Nat)
    (tag kids value hasParam : UInt64) (hash : D4) : ByteArray :=
  let mword := tag ||| (hasParam <<< 8) ||| (value <<< 16)
  let leaf := ts12 domLvlCert i.toUInt64 mword kids hash.a hash.b hash.c hash.d
  let base := levelBase i
  let out := writeWord out base mword
  let out := writeWord out (base + 1) kids
  let out := writeWord out (base + 2) value
  let out := writeWord out (base + 3) hasParam
  let out := writeD out (base + 4) hash
  writeD out (base + 8) leaf

/-- Certify a topologically ordered level DAG. Each input row contains a tag
and two packed u32 handles (a parameter uses the low half as its ID).
The owned output doubles as the child table. Invalid sizes, tags or references
return an empty buffer. -/
@[export panzk_cert_levels]
def certLevels (input : ByteArray) (out : ByteArray) : ByteArray := Id.run do
  let count := input.size / 16
  if input.size % 16 != 0 || out.size != count * 96 then return ByteArray.empty
  let mut buf := out
  for i in [:count] do
    let tag := readWord input (2 * i)
    let kids := readWord input (2 * i + 1)
    let lo := kids &&& 0xFFFFFFFF
    if tag == 0 || tag == 5 then -- zero, list nil
      let hash := ts12 domLvlNode tag 0 0 0 0 0 0
      buf := writeLevel buf i tag 0 0 0 hash
    else if tag == 4 then -- parameter
      let hash := ts12 domLvlNode tag lo 0 0 0 0 0
      buf := writeLevel buf i tag lo lo 1 hash
    else if tag == 1 then -- successor
      if lo.toNat >= i then return ByteArray.empty
      let a := levelBase lo.toNat
      let value := readWord buf (a + 2) + 1
      let hp := readWord buf (a + 3)
      let h := readD buf (a + 4)
      let hash := ts12 domLvlNode tag h.a h.b h.c h.d 0 0
      buf := writeLevel buf i tag lo value hp hash
    else if tag == 2 || tag == 3 || tag == 6 then -- max, imax, list cons
      let hi := kids >>> 32
      if lo.toNat >= i || hi.toNat >= i then return ByteArray.empty
      let a := levelBase lo.toNat
      let b := levelBase hi.toNat
      let vb := readWord buf (b + 2)
      let hpB := readWord buf (b + 3)
      let hp := readWord buf (a + 3) ||| hpB
      let value :=
        if tag == 6 then vb + 1
        else if tag == 3 && hpB == 0 && vb == 0 then 0
        else max (readWord buf (a + 2)) vb
      let x := readD buf (a + 4)
      let y := readD buf (b + 4)
      let p := ts12 x.a x.b x.c x.d y.a y.b y.c y.d
      let hash := ts12 domLvlNode tag p.a p.b p.c p.d 0 0
      buf := writeLevel buf i tag kids value hp hash
    else
      return ByteArray.empty
  return buf

end PanZk.Native
