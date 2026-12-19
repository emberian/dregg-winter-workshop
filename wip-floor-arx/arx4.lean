
section model13
open Dsig.Compiler.Arx
variable (m : Model) (hb : m.bytes.length < 2 ^ 64 - 1)
include hb

omit hb in
theorem linArx_zero (C : Type) [Src C] (pk q f r ad w t acc : UInt64) : linArx C pk q f r ad w t acc 0 = acc := by
  rw [linArx]; simp

/-- The terms of a `lin` op in place. -/
theorem at_linArx {w : Nat} (hw : w = 32 ∨ w = 64) (pk q f r ad : UInt64) (vs : List (BitVec w)) (n : Nat)
    (hr : RegsOk m pk q f r ad vs n) :
    ∀ (ts : List (Nat × Sh)), (∀ t ∈ ts, t.1 < n ∧ t.1 < 2 ^ 32 ∧ t.2.below w = true) → ts.length < 2 ^ 32 →
    ∀ (t : UInt64) (l : List UInt8) (acc : UInt64) (c : BitVec w),
      At m t ((ts.flatMap fun t => u32le t.1 ++ [t.2.code.1, UInt8.ofNat t.2.code.2]) ++ l) → Rep acc c →
      Rep (linArx (M m) pk q f r ad (UInt64.ofNat w) t acc (UInt64.ofNat ts.length))
        (ts.foldl (fun a t => a ^^^ t.2.eval (vs.getD t.1 0)) c) := by
  intro ts
  induction ts with
  | nil =>
    intro _ _ t l acc c _ hc
    rw [List.length_nil, show UInt64.ofNat 0 = 0 from rfl, linArx_zero]; exact hc
  | cons e ts ih =>
    intro hts hn t l acc c h hc
    obtain ⟨he1, he2, he3⟩ := hts e (by simp)
    simp only [List.flatMap_cons, List.append_assoc] at h
    rw [u32le_eq e.1] at h
    have hl := at_len m h
    simp only [List.length_append, len_u32, List.length_cons, List.length_nil] at hl
    have hi := at_f32 m hb (pre := []) he2 (by simpa using h)
    simp only [List.length_nil, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at hi
    have hsh := at_split m (l1 := u32Bytes e.1) h
    have h4 := hsh.2 (t + 4) (by rw [UInt64.toNat_add]; simp; omega)
    have hs := at_sh m hb hw e.2 he3 (l := (ts.flatMap fun t => u32le t.1 ++ [t.2.code.1, UInt8.ofNat t.2.code.2]) ++ l)
      (by simpa [List.append_assoc] using h4) (hr e.1 he1)
    have h6 := (at_split m (l1 := [e.2.code.1, UInt8.ofNat e.2.code.2]) (by simpa [List.append_assoc] using h4)).2
      (t + 6) (by rw [UInt64.toNat_add, UInt64.toNat_add]; simp; omega)
    have hn' : ts.length + 1 < 2 ^ 64 := by simp at hn; omega
    rw [List.length_cons, linArx, dite_f (ofNat_succ_ne _ hn'), ofNat_succ_sub _ hn', hi]
    rw [show (t + 4 : UInt64) = t + 4 from rfl] at hs
    exact ih (fun t' ht' => hts t' (by simp [ht'])) (by simp at hn; omega) _ l _ _ h6
      (rep_xor hc hs)

end model13
