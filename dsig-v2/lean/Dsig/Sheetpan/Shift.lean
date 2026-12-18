/-!
# `Dsig.Sheetpan.Shift`: the packed word shifts of `dsig_slab::word_ops`

A word term (`Dsig.Sheetpan.WTerm`, `StructWordTerm`) reads a word under the
shift whose `ShiftOp::pack` is `op`. Bit `dst` of the shifted word is bit
`srcBit op dst` of the word read, or zero where that is `none`. A verifier
that pairs destination and source bits (`shift_bilinear`, the transparent
word gates) reads the shift only through `srcBit`.
-/

namespace Dsig.Sheetpan

/-- The source bit of destination bit `dst` under the `Rsm` packed as `op` whose run has block
length `period`: `none` off the run, else the rotated, arithmetically shifted source bit. -/
def rsmSrc (op dst period : Nat) : Option Nat :=
  if (dst + 64 - op / 1048576 % 64) % period ≤ op / 67108864 % 64 then
    some ((min (dst + op / 16384 % 64) 63 + op / 256 % 64) % 64)
  else none

theorem rsmSrc_lt {op dst period s : Nat} (h : rsmSrc op dst period = some s) : s < 64 := by
  unfold rsmSrc at h
  split at h
  · cases h; exact Nat.mod_lt _ (by decide)
  · cases h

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
  | t =>
    -- `Rsm`: tag `0x80 | k`, `rot` at bit 8, `ash` at 14, `start` at 20, `lenm1` at 26
    -- (`SlabShiftOp.pack`): the run's bit, then the rotated, arithmetically shifted source bit.
    if 128 ≤ t ∧ t ≤ 134 ∧ op < 4294967296 then rsmSrc op dst (2 ^ (t - 128)) else none

/-- A tag `128 + k`, `k ≤ 6`, reads the packed `Rsm`. -/
theorem srcBit_rsmTag {op dst : Nat} (h : 128 ≤ op % 256 ∧ op % 256 ≤ 134) :
    srcBit op dst =
      if op < 4294967296 then rsmSrc op dst (2 ^ (op % 256 - 128)) else none := by
  unfold srcBit
  generalize ht : op % 256 = t at *
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 9 := ⟨t - 9, by omega⟩
  simp only
  by_cases hop : op < 4294967296
  · rw [if_pos ⟨h.1, h.2, hop⟩, if_pos hop]
  · rw [if_neg (fun h' => hop h'.2.2), if_neg hop]

/-- `ShiftOp::unpack` accepts `op`. -/
def opOk (op : Nat) : Bool :=
  let tag := op % 256
  let hi := op / 65536
  op < 2 ^ 32 && (if tag == 0 then op == 0 else if tag ≤ 7 then hi == 0 else if tag == 8 then hi < 8
    else 128 ≤ tag && tag ≤ 134)

end Dsig.Sheetpan
