
/-! ## Calls: add-rotate-xor programs, the ops -/

section model12
open Dsig.Compiler.Arx
variable (m : Model) (hb : m.bytes.length < 2 ^ 64 - 1)
include hb

theorem at_f32 {o : UInt64} {pre post : List UInt8} {v : Nat} (hv : v < 2 ^ 32) (h : At m o (pre ++ (u32Bytes v ++ post))) :
    u32At (M m) (o + UInt64.ofNat pre.length) = UInt64.ofNat v := by
  have hl := at_len m h
  simp only [List.length_append, len_u32] at hl
  exact at_u32 m hb hv ((at_split m h).2 _ (by rw [UInt64.toNat_add]; simp; omega))

theorem at_f64 {o : UInt64} {pre post : List UInt8} {n : Nat} (hn : n < 2 ^ 64) (h : At m o (pre ++ (u64le n ++ post))) :
    u64At (M m) (o + UInt64.ofNat pre.length) = UInt64.ofNat n := by
  have hl := at_len m h
  simp only [List.length_append, u64le, List.length_map, List.length_range] at hl
  exact at_u64le m hb hn ((at_split m h).2 _ (by rw [UInt64.toNat_add]; simp; omega))

theorem at_b8 {o : UInt64} {pre post : List UInt8} {b : UInt8} (h : At m o (pre ++ (b :: post))) :
    byte (M m) (o + UInt64.ofNat pre.length) = b.toUInt64 := by
  have hl := at_len m h
  simp only [List.length_append, List.length_cons] at hl
  exact at_byte m ((at_split m h).2 _ (by rw [UInt64.toNat_add]; simp; omega))

theorem at_f32k {o : UInt64} {pre post : List UInt8} {v : Nat} (k : UInt64) (hk : k.toNat = pre.length) (hv : v < 2 ^ 32)
    (h : At m o (pre ++ (u32Bytes v ++ post))) : u32At (M m) (o + k) = UInt64.ofNat v := by
  have := at_f32 m hb hv h; rwa [show UInt64.ofNat pre.length = k by rw [← hk]; simp] at this

theorem at_f64k {o : UInt64} {pre post : List UInt8} {n : Nat} (k : UInt64) (hk : k.toNat = pre.length) (hn : n < 2 ^ 64)
    (h : At m o (pre ++ (u64le n ++ post))) : u64At (M m) (o + k) = UInt64.ofNat n := by
  have := at_f64 m hb hn h; rwa [show UInt64.ofNat pre.length = k by rw [← hk]; simp] at this

/-- What the registers of an instance read: `regW` of index `i < n` holds register `i` of `vs`. -/
def RegsOk {w : Nat} (pk q f r ad : UInt64) (vs : List (BitVec w)) (n : Nat) : Prop :=
  ∀ i, i < n → Rep (regW (M m) pk q f r ad (UInt64.ofNat i)) (vs.getD i 0)

omit hb in
theorem byte_ofNat_lt (k : Nat) (hk : k < 256) : (UInt8.ofNat k).toUInt64 = UInt64.ofNat k := by
  apply UInt64.toNat_inj.1; simp; omega

theorem at_sh {w : Nat} (hw : w = 32 ∨ w = 64) (sh : Sh) (hs : sh.below w = true) {q : UInt64} {l : List UInt8}
    (h : At m q ([sh.code.1, UInt8.ofNat sh.code.2] ++ l)) {x : UInt64} {v : BitVec w} (hx : Rep x v) :
    Rep (shW (M m) (UInt64.ofNat w) q x) (sh.eval v) := by
  have h0 := at_b8 m hb (pre := []) h
  have h1 := at_b8 m hb (pre := [sh.code.1]) (by simpa using h)
  simp only [List.length_nil, List.length_singleton, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero,
    show UInt64.ofNat 1 = 1 from rfl] at h0 h1
  have hw64 : w ≤ 64 := by rcases hw with rfl | rfl <;> omega
  unfold shW
  cases sh with
  | id => simp only [Sh.code] at h0; rw [h0]; simpa [Sh.eval] using hx
  | rotr k =>
    simp only [Sh.below, decide_eq_true_eq] at hs
    simp only [Sh.code] at h0 h1
    rw [h0, h1, byte_ofNat_lt k (by omega)]
    simp only [show ((1 : UInt8).toUInt64 == 1) = true from rfl, ite_true, Sh.eval]
    exact rep_rotr w hw hx k hs
  | shr k =>
    simp only [Sh.below, decide_eq_true_eq] at hs
    simp only [Sh.code] at h0 h1
    rw [h0, h1, byte_ofNat_lt k (by omega)]
    simp only [show ((2 : UInt8).toUInt64 == 1) = false from rfl, show ((2 : UInt8).toUInt64 == 2) = true from rfl,
      Bool.false_eq_true, ite_false, ite_true, Sh.eval]
    exact rep_shr w hw hx k hs
  | shl k =>
    simp only [Sh.below, decide_eq_true_eq] at hs
    simp only [Sh.code] at h0 h1
    rw [h0, h1, byte_ofNat_lt k (by omega)]
    simp only [show ((3 : UInt8).toUInt64 == 1) = false from rfl, show ((3 : UInt8).toUInt64 == 2) = false from rfl,
      show ((3 : UInt8).toUInt64 == 3) = true from rfl, Bool.false_eq_true, ite_false, ite_true, Sh.eval]
    exact rep_shl w hw hx k hs

end model12
