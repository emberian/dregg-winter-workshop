import PanZk.Native.Words

namespace PanZk.Native

@[inline] private def holPair (x y : D4) : D4 :=
  ts12 x.a x.b x.c x.d y.a y.b y.c y.d

@[inline] private def holFrame (tag scalar : UInt64) (sw : D4) : D4 :=
  ts12 0x5A484F4C53454D31 tag scalar sw.a sw.b sw.c sw.d 0

/-- Hash one node against the first `i` digests in `out`. Only handles selected
by the tag must point backwards. In particular, a scalar may exceed `i`. -/
@[inline] def holNodeHash (out : @& ByteArray) (i : Nat) (tag a b c : UInt64) : Option D4 :=
  match tag with
  | 2 | 4 | 5 | 6 =>
    if b.toNat < i then
      some (holFrame tag a (readD out (4 * b.toNat)))
    else none
  | 3 =>
    if b.toNat < i ∧ c.toNat < i then
      some (holFrame tag a (holPair (readD out (4 * b.toNat)) (readD out (4 * c.toNat))))
    else none
  | 7 | 8 =>
    if a.toNat < i ∧ b.toNat < i ∧ c.toNat < i then
      let ab := holPair (readD out (4 * a.toNat)) (readD out (4 * b.toNat))
      some (holFrame tag 0 (holPair ab (readD out (4 * c.toNat))))
    else none
  | 10 =>
    if a.toNat < i ∧ b.toNat < i then
      some (holFrame tag 0 (holPair (readD out (4 * a.toNat)) (readD out (4 * b.toNat))))
    else none
  | _ => some (holFrame tag (if tag ≤ 6 then a else 0) ⟨0, 0, 0, 0⟩)

/-- An application can be hashed exactly when all three digests are in the
already written prefix. The physical capacity of the buffer is irrelevant. -/
theorem holNodeHash_app_isSome (out : ByteArray) (i : Nat) (a b c : UInt64) :
    (holNodeHash out i 7 a b c).isSome = true ↔
      a.toNat < i ∧ b.toNat < i ∧ c.toNat < i := by
  by_cases h : a.toNat < i ∧ b.toNat < i ∧ c.toNat < i
  all_goals simp [holNodeHash, h]

/-- Packed zkHOL arena to semantic digests, in topological order. Each row
uses two input words and four output words. Borrow the completed prefix
for lookups, then consume the same buffer for the next write. -/
@[export panzk_hol_hashes]
def holHashes (input : ByteArray) (out : ByteArray) : ByteArray := Id.run do
  if input.size % 16 != 0 || out.size != 2 * input.size then return ByteArray.empty
  let mut hashes := out
  for i in [:input.size / 16] do
    let lo := readWord input (2 * i)
    let hi := readWord input (2 * i + 1)
    -- Node::pack reserves bits 24..31. The range in bits 8..23 is nonsemantic.
    if (lo &&& 0xff000000) != 0 then return ByteArray.empty
    let some digest := holNodeHash hashes i (lo &&& 0xff) (lo >>> 32)
      (hi &&& 0xffffffff) (hi >>> 32) | return ByteArray.empty
    hashes := writeD hashes (4 * i) digest
  return hashes

end PanZk.Native
