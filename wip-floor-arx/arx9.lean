
section model18
open Dsig.Compiler.Arx
variable (m : Model) (hb : m.bytes.length < 2 ^ 64 - 1)
include hb

omit hb in
theorem arxp_magic : "ARXP".toUTF8.toList = u32Bytes 1347965505 := by decide +kernel

omit hb in
theorem encode_bytes {w : Nat} (p : Prog w) : (encode p).data.toList
    = u32Bytes 1347965505 ++ (u32Bytes 1 ++ (u32Bytes w ++ (u32Bytes p.inputs ++ (u32Bytes p.ops.length
      ++ (u32Bytes p.outputs.length ++ (p.ops.flatMap encodeOp ++ p.outputs.flatMap u32Bytes)))))) := by
  simp only [encode, arxp_magic, u32le_eq, List.append_assoc]
  have : p.outputs.flatMap u32le = p.outputs.flatMap u32Bytes := by
    congr 1; funext x; exact u32le_eq x
  rw [this]

/-- A program's header in place, and where its ops and outputs stand. -/
theorem at_prog {w : Nat} (p : Prog w) (hw : w < 2 ^ 32) (hi : p.inputs < 2 ^ 32) (ho : p.ops.length < 2 ^ 32)
    (hr : p.outputs.length < 2 ^ 32) (q : UInt64) (l : List UInt8) (h : At m q ((encode p).data.toList ++ l)) :
    u32At (M m) (q + 8) = UInt64.ofNat w ∧ u32At (M m) (q + 12) = UInt64.ofNat p.inputs
      ∧ u32At (M m) (q + 16) = UInt64.ofNat p.ops.length ∧ u32At (M m) (q + 20) = UInt64.ofNat p.outputs.length
      ∧ At m (q + 24) (p.ops.flatMap encodeOp ++ (p.outputs.flatMap u32Bytes ++ l)) := by
  rw [encode_bytes] at h
  simp only [List.append_assoc] at h
  have hl := at_len m h
  simp only [List.length_append, len_u32] at hl
  refine ⟨at_f32k m hb (pre := u32Bytes 1347965505 ++ u32Bytes 1) (v := w) 8 rfl hw (by simpa only [List.append_assoc] using h),
    at_f32k m hb (pre := u32Bytes 1347965505 ++ u32Bytes 1 ++ u32Bytes w) (v := p.inputs) 12 rfl hi
      (by simpa only [List.append_assoc] using h),
    at_f32k m hb (pre := u32Bytes 1347965505 ++ u32Bytes 1 ++ u32Bytes w ++ u32Bytes p.inputs) (v := p.ops.length) 16 rfl ho
      (by simpa only [List.append_assoc] using h),
    at_f32k m hb (pre := u32Bytes 1347965505 ++ u32Bytes 1 ++ u32Bytes w ++ u32Bytes p.inputs ++ u32Bytes p.ops.length)
      (v := p.outputs.length) 20 rfl hr (by simpa only [List.append_assoc] using h), ?_⟩
  exact (at_split m (l1 := u32Bytes 1347965505 ++ u32Bytes 1 ++ u32Bytes w ++ u32Bytes p.inputs ++ u32Bytes p.ops.length
    ++ u32Bytes p.outputs.length) (by simpa only [List.append_assoc] using h)).2 (q + 24)
    (by rw [UInt64.toNat_add]; simp; omega)

end model18
