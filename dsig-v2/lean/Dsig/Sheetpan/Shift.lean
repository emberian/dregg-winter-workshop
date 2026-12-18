/-!
# `Dsig.Sheetpan.Shift`: the packed word shifts of `dsig_slab::word_ops`

A word term (`Dsig.Sheetpan.WTerm`, `StructWordTerm`) reads a word under the
shift whose `ShiftOp::pack` is `op`. Bit `dst` of the shifted word is bit
`srcBit op dst` of the word read, or zero where that is `none`. A verifier
that pairs destination and source bits (`shift_bilinear`, the transparent
word gates) reads the shift only through `srcBit`.
-/

namespace Dsig.Sheetpan

/-- `ShiftOp::unpack` then `ShiftOp::src_bit`: the source bit of destination
bit `dst < 64`, `none` where the shift supplies zero; `none` for every `dst`
when `op` is not a canonical packed shift. -/
def srcBit (op dst : Nat) : Option Nat :=
  let tag := op % 256
  let s := (op / 256) % 256
  let hi := op / 65536
  match tag with
  | 0 => if op == 0 then some dst else none
  | 1 => if hi == 0 && dst ≥ s then some (dst - s) else none
  | 2 => if hi == 0 && dst + s < 64 then some (dst + s) else none
  | 3 => if hi == 0 then some (min (dst + min s 63) 63) else none
  | 4 => if hi == 0 then some (dst / 32 * 32 + (dst % 32 + s % 32) % 32) else none
  | 5 => if hi == 0 then some ((dst + s % 64) % 64) else none
  | 6 => if hi == 0 && dst % 32 ≥ s then some (dst / 32 * 32 + dst % 32 - s) else none
  | 7 => if hi == 0 && dst % 32 + s < 32 then some (dst / 32 * 32 + dst % 32 + s) else none
  | 8 =>
    if hi ≥ 8 || (dst ≥ 32) != hi.testBit 1 then none
    else
      let lane := dst % 32
      if hi.testBit 2 && lane == 0 then none
      else
        let lane := if hi.testBit 2 then lane - 1 else lane
        some ((lane + s % 32) % 32 + if hi.testBit 0 then 32 else 0)
  | 16 => if hi == 0 && dst % 16 ≥ s then some (dst - s) else none
  | _ => none

/-- `ShiftOp::unpack` accepts `op`. -/
def opOk (op : Nat) : Bool :=
  let tag := op % 256
  let hi := op / 65536
  op < 2 ^ 32 && (if tag == 0 then op == 0 else if tag ≤ 7 || tag == 16 then hi == 0 else tag == 8 && hi < 8)

end Dsig.Sheetpan
