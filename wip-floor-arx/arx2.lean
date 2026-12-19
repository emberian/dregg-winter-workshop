
/-! ## Calls: add-rotate-xor programs, the bytes -/

section arxBytes
open Dsig.Compiler.Arx

theorem u32le_eq (n : Nat) : u32le n = u32Bytes n := by
  simp [u32le, u32Bytes, List.range_succ]

theorem u64le_split (n : Nat) : u64le n = u32Bytes (n % 4294967296) ++ u32Bytes (n / 4294967296) := by
  simp only [u64le, u32Bytes, List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
    List.nil_append, List.cons_append, Nat.reduceMul, Nat.reducePow, Nat.div_one, List.cons.injEq, and_true]
  refine ⟨congrArg _ (by omega), congrArg _ (by omega), congrArg _ (by omega), congrArg _ (by omega),
    trivial, congrArg _ (by omega), congrArg _ (by omega), congrArg _ (by omega)⟩

end arxBytes

section model11
open Dsig.Compiler.Arx
variable (m : Model) (hb : m.bytes.length < 2 ^ 64 - 1)
include hb

theorem at_u64le {p : UInt64} {n : Nat} {l : List UInt8} (hn : n < 2 ^ 64) (h : At m p (u64le n ++ l)) :
    u64At (M m) p = UInt64.ofNat n := by
  rw [u64le_split, List.append_assoc] at h
  have hl := at_len m h
  simp only [List.length_append, len_u32] at hl
  unfold u64At
  rw [at_u32 m hb (by omega) h, at_u32 m hb (by omega) ((at_split m h).2 (p + 4) (by rw [UInt64.toNat_add]; simp; omega))]
  apply UInt64.toNat_inj.1
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat', show (4294967296 : UInt64).toNat = 4294967296 from rfl,
    Nat.reducePow]
  omega

end model11
