
section model14
open Dsig.Compiler.Arx
variable (m : Model) (hb : m.bytes.length < 2 ^ 64 - 1)
include hb

omit hb in
theorem lin_terms_len {w : Nat} (ts : List (Nat × Sh)) :
    (ts.flatMap fun t => u32le t.1 ++ [t.2.code.1, UInt8.ofNat t.2.code.2]).length = 6 * ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih => rw [List.flatMap_cons, List.length_append, ih]; simp [u32le]; omega

/-- What the format carries of an op: a `lin` op's term count fits a `u32`. -/
def OpFits {w : Nat} : Op w → Prop
  | .lin _ ts => ts.length < 2 ^ 32
  | _ => True

/-- **An op in place is `evalOp` of the registers**, and `opLenA` its byte count. -/
theorem at_opVal {w : Nat} (hw : w = 32 ∨ w = 64) (pk q f r ad : UInt64) (vs : List (BitVec w)) (n : Nat)
    (hn : n < 2 ^ 32) (hr : RegsOk m pk q f r ad vs n) (hq : u32At (M m) (q + 8) = UInt64.ofNat w)
    (op : Op w) (hop : op.WF n) (hfit : OpFits op) (o : UInt64) (l : List UInt8) (h : At m o (encodeOp op ++ l)) :
    Rep (opVal (M m) pk q f r ad o) (evalOp vs op) ∧ (opLenA (M m) o).toNat = (encodeOp op).length := by
  have hw64 : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by rcases hw with rfl | rfl <;> omega)
  have hl := at_len m h
  unfold opVal opLenA
  dsimp only
  rw [hq]
  cases op with
  | add i j =>
    simp only [Op.WF] at hop
    simp only [encodeOp, u32le_eq, List.append_assoc] at h hl
    rw [at_byte m h, at_f32k m hb (pre := [0]) (v := i) 1 rfl (by omega) h,
      at_f32k m hb (pre := [0] ++ u32Bytes i) (v := j) 5 rfl (by omega) (by simp only [List.append_assoc]; exact h)]
    simp (config := { decide := true }) only [ite_true, ite_false, Bool.or_false, Bool.false_or, Bool.or_true, Bool.true_or]
    exact ⟨rep_add w hw (hr i hop.1) (hr j hop.2), by simp [encodeOp, u32le_eq]⟩
  | addc i c =>
    simp only [Op.WF] at hop
    simp only [encodeOp, u32le_eq, List.append_assoc] at h hl
    rw [at_byte m h, at_f32k m hb (pre := [1]) (v := i) 1 rfl (by omega) h,
      at_f64k m hb (pre := [1] ++ u32Bytes i) (n := c.toNat) 5 rfl (by have := c.isLt; omega)
        (by simp only [List.append_assoc]; exact h)]
    simp (config := { decide := true }) only [ite_true, ite_false, Bool.or_false, Bool.false_or, Bool.or_true, Bool.true_or]
    exact ⟨rep_add w hw (hr i hop) (rep_ofNat w hw c), by simp [encodeOp, u32le_eq, u64le]⟩
  | lin c ts =>
    simp only [Op.WF] at hop
    simp only [OpFits] at hfit
    have hE : (encodeOp (Op.lin c ts)).length = 13 + 6 * ts.length := by
      simp only [encodeOp, List.length_append, List.length_singleton]
      rw [lin_terms_len]; simp [u32le, u64le]; omega
    simp only [encodeOp, List.append_assoc] at h
    rw [u32le_eq ts.length] at h
    have hl8 : (u64le c.toNat).length = 8 := by simp [u64le]
    have hlen := at_len m h
    simp only [List.length_append, hl8, len_u32, lin_terms_len, List.length_singleton] at hlen
    rw [at_byte m h, at_f64k m hb (pre := [2]) (n := c.toNat) 1 rfl (by have := c.isLt; omega) h,
      at_f32k m hb (pre := [2] ++ u64le c.toNat) (v := ts.length) 9 (by simp [hl8]) hfit
        (by simp only [List.append_assoc]; exact h)]
    simp (config := { decide := true }) only [ite_true, ite_false, Bool.or_false, Bool.false_or, Bool.or_true, Bool.true_or]
    have h13 : At m (o + 13) ((ts.flatMap fun t => u32le t.1 ++ [t.2.code.1, UInt8.ofNat t.2.code.2]) ++ l) :=
      (at_split m (l1 := [2] ++ (u64le c.toNat ++ u32Bytes ts.length))
        (l2 := (ts.flatMap fun t => u32le t.1 ++ [t.2.code.1, UInt8.ofNat t.2.code.2]) ++ l)
        (by simpa only [List.append_assoc] using h)).2 (o + 13)
        (by rw [UInt64.toNat_add]; simp only [List.length_append, hl8, len_u32, List.length_singleton]; simp; omega)
    refine ⟨at_linArx m hb hw pk q f r ad vs n hr ts (fun t ht => ⟨(hop t ht).1, by have := (hop t ht).1; omega,
      (hop t ht).2⟩) hfit (o + 13) l _ c h13 (rep_ofNat w hw c), ?_⟩
    rw [hE, UInt64.toNat_add, UInt64.toNat_mul]; simp; omega
  | andx i j k =>
    simp only [Op.WF] at hop
    simp only [encodeOp, u32le_eq, List.append_assoc] at h hl
    rw [at_byte m h, at_f32k m hb (pre := [3]) (v := i) 1 rfl (by omega) h,
      at_f32k m hb (pre := [3] ++ u32Bytes i) (v := j) 5 rfl (by omega) (by simp only [List.append_assoc]; exact h),
      at_f32k m hb (pre := [3] ++ u32Bytes i ++ u32Bytes j) (v := k) 9 rfl (by omega) (by simp only [List.append_assoc]; exact h)]
    simp (config := { decide := true }) only [ite_true, ite_false, Bool.or_false, Bool.false_or, Bool.or_true, Bool.true_or]
    exact ⟨rep_xor (rep_and (hr i hop.1) (hr j hop.2.1)) (hr k hop.2.2), by simp [encodeOp, u32le_eq]⟩
  | mul i j =>
    simp only [Op.WF] at hop
    simp only [encodeOp, u32le_eq, List.append_assoc] at h hl
    rw [at_byte m h, at_f32k m hb (pre := [4]) (v := i) 1 rfl (by omega) h,
      at_f32k m hb (pre := [4] ++ u32Bytes i) (v := j) 5 rfl (by omega) (by simp only [List.append_assoc]; exact h)]
    simp (config := { decide := true }) only [ite_true, ite_false, Bool.or_false, Bool.false_or, Bool.or_true, Bool.true_or]
    exact ⟨rep_mul w hw (hr i hop.1) (hr j hop.2), by simp [encodeOp, u32le_eq]⟩
  | mulhi i j =>
    simp only [Op.WF] at hop
    simp only [encodeOp, u32le_eq, List.append_assoc] at h hl
    rw [at_byte m h, at_f32k m hb (pre := [5]) (v := i) 1 rfl (by omega) h,
      at_f32k m hb (pre := [5] ++ u32Bytes i) (v := j) 5 rfl (by omega) (by simp only [List.append_assoc]; exact h)]
    simp (config := { decide := true }) only [ite_true, ite_false, Bool.or_false, Bool.false_or, Bool.or_true, Bool.true_or]
    exact ⟨rep_mulhi w hw (hr i hop.1) (hr j hop.2), by simp [encodeOp, u32le_eq]⟩
  | copy i =>
    simp only [Op.WF] at hop
    simp only [encodeOp, u32le_eq, List.append_assoc] at h hl
    rw [at_byte m h, at_f32k m hb (pre := [6]) (v := i) 1 rfl (by omega) h]
    simp (config := { decide := true }) only [ite_true, ite_false, Bool.or_false, Bool.false_or, Bool.or_true, Bool.true_or]
    exact ⟨hr i hop, by simp [encodeOp, u32le_eq]⟩
  | sub i j =>
    simp only [Op.WF] at hop
    simp only [encodeOp, u32le_eq, List.append_assoc] at h hl
    rw [at_byte m h, at_f32k m hb (pre := [7]) (v := i) 1 rfl (by omega) h,
      at_f32k m hb (pre := [7] ++ u32Bytes i) (v := j) 5 rfl (by omega) (by simp only [List.append_assoc]; exact h)]
    simp (config := { decide := true }) only [ite_true, ite_false, Bool.or_false, Bool.false_or, Bool.or_true, Bool.true_or]
    exact ⟨rep_sub w hw (hr i hop.1) (hr j hop.2), by simp [encodeOp, u32le_eq]⟩
  | ltu i j =>
    simp only [Op.WF] at hop
    simp only [encodeOp, u32le_eq, List.append_assoc] at h hl
    rw [at_byte m h, at_f32k m hb (pre := [8]) (v := i) 1 rfl (by omega) h,
      at_f32k m hb (pre := [8] ++ u32Bytes i) (v := j) 5 rfl (by omega) (by simp only [List.append_assoc]; exact h)]
    simp (config := { decide := true }) only [ite_true, ite_false, Bool.or_false, Bool.false_or, Bool.or_true, Bool.true_or]
    exact ⟨rep_ltu w (hr i hop.1) (hr j hop.2) hw, by simp [encodeOp, u32le_eq]⟩
  | andc i c =>
    simp only [Op.WF] at hop
    simp only [encodeOp, u32le_eq, List.append_assoc] at h hl
    rw [at_byte m h, at_f32k m hb (pre := [9]) (v := i) 1 rfl (by omega) h,
      at_f64k m hb (pre := [9] ++ u32Bytes i) (n := c.toNat) 5 rfl (by have := c.isLt; omega)
        (by simp only [List.append_assoc]; exact h)]
    simp (config := { decide := true }) only [ite_true, ite_false, Bool.or_false, Bool.false_or, Bool.or_true, Bool.true_or]
    exact ⟨rep_and (hr i hop) (rep_ofNat w hw c), by simp [encodeOp, u32le_eq, u64le]⟩
  | sar i k =>
    simp only [Op.WF] at hop
    simp only [encodeOp, u32le_eq, List.append_assoc] at h hl
    have hk64 : k < 2 ^ 32 := by rcases hw with rfl | rfl <;> omega
    rw [at_byte m h, at_f32k m hb (pre := [10]) (v := i) 1 rfl (by omega) h,
      at_f32k m hb (pre := [10] ++ u32Bytes i) (v := k) 5 rfl hk64 (by simp only [List.append_assoc]; exact h)]
    simp (config := { decide := true }) only [ite_true, ite_false, Bool.or_false, Bool.false_or, Bool.or_true, Bool.true_or]
    exact ⟨rep_sar w hw (hr i hop.1) k hop.2, by simp [encodeOp, u32le_eq]⟩

end model14
