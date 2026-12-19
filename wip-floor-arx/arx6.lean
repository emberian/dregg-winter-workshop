
section model15
open Dsig.Compiler.Arx
variable (m : Model) (hb : m.bytes.length < 2 ^ 64 - 1)
include hb

omit hb in
theorem getD_append_len' {w : Nat} (vs : List (BitVec w)) (x : BitVec w) (i : Nat) (hi : i = vs.length) :
    (vs ++ [x]).getD i 0 = x := by
  subst hi; simp [List.getD_eq_getElem?_getD]

omit hb in
theorem arxOps_zero (C : Type) [Src C] (pk q f r ad o j : UInt64) : arxOps C pk q f r ad o j 0 = o := by
  rw [arxOps]; simp

/-- What an instance's input registers read: register `i < ni` holds input `i`. -/
def InOk {w : Nat} (pk q f r ad : UInt64) (inp : List (BitVec w)) (ni : Nat) : Prop :=
  ∀ i, i < ni → Rep (regW (M m) pk q f r ad (UInt64.ofNat i)) (inp.getD i 0)

omit hb in
theorem regW_adv (pk q f r ad : UInt64) (ni i : Nat) (hq : u32At (M m) (q + 12) = UInt64.ofNat ni) (hni : ni ≤ i)
    (hi : i < 2 ^ 32) : regW (M m) pk q f r ad (UInt64.ofNat i) = Src.wit (M m) (ad + UInt64.ofNat (i - ni)) := by
  unfold regW
  dsimp only
  rw [hq, if_neg (by rw [UInt64.lt_iff_toNat_lt]; simp; omega)]
  congr 2
  apply UInt64.toNat_inj.1; rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]; simp; omega

open Classical in
/-- **The ops of an instance in place**: every advice word is checked against its op on the
registers before it, so the check passes exactly when the advice words are the registers
`evalOps` writes. -/
theorem at_arxOps {w : Nat} (hw : w = 32 ∨ w = 64) (pk q f r ad : UInt64) (ni : Nat) (hni : ni < 2 ^ 32)
    (hq8 : u32At (M m) (q + 8) = UInt64.ofNat w) (hq12 : u32At (M m) (q + 12) = UInt64.ofNat ni)
    (inp : List (BitVec w)) (hil : inp.length = ni) (hin : InOk m pk q f r ad inp ni) :
    ∀ (ops : List (Op w)) (j : Nat) (vs : List (BitVec w)) (o : UInt64) (l : List UInt8),
      vs.length = ni + j → ni + j + ops.length < 2 ^ 32 → (∀ i, i < ni → vs.getD i 0 = inp.getD i 0) →
      (∀ k, k < j → Rep (Src.wit (M m) (ad + UInt64.ofNat k)) (vs.getD (ni + k) 0)) →
      OpsWF (ni + j) ops → (∀ op ∈ ops, OpFits op) → At m o (ops.flatMap encodeOp ++ l) →
      arxOps (M m) pk q f r ad o (UInt64.ofNat j) (UInt64.ofNat ops.length)
        = if ∀ k, k < ops.length → Rep (Src.wit (M m) (ad + UInt64.ofNat (j + k))) ((evalOps vs ops).getD (ni + j + k) 0)
          then UInt64.ofNat (o.toNat + (ops.flatMap encodeOp).length) else bad := by
  intro ops
  induction ops with
  | nil =>
    intro j vs o l _ _ _ _ _ _ h
    have hl := at_len m h
    rw [List.length_nil, show UInt64.ofNat 0 = 0 from rfl, arxOps_zero]
    simp only [List.flatMap_nil, List.length_nil, Nat.add_zero]
    rw [if_pos (fun k hk => absurd hk (Nat.not_lt_zero _))]; simp
  | cons op ops ih =>
    intro j vs o l hvl hbig hpre hadv hwf hfit h
    obtain ⟨hwf1, hwf2⟩ := hwf
    simp only [List.flatMap_cons, List.append_assoc] at h
    have hl := at_len m h
    simp only [List.length_append] at hl
    have hregs : RegsOk m pk q f r ad vs (ni + j) := by
      intro i hi
      by_cases hii : i < ni
      · rw [hpre i hii]; exact hin i hii
      · rw [regW_adv m pk q f r ad ni i hq12 (by omega) (by simp at hbig; omega)]
        have := hadv (i - ni) (by omega)
        rwa [show ni + (i - ni) = i by omega] at this
    obtain ⟨hv, hlen⟩ := at_opVal m hb hw pk q f r ad vs (ni + j) (by simp at hbig; omega) hregs hq8 op hwf1
      (hfit op (by simp)) o _ h
    have hn' : ops.length + 1 < 2 ^ 64 := by simp at hbig; omega
    rw [List.length_cons, arxOps, dite_f (ofNat_succ_ne _ hn'), ofNat_succ_sub _ hn']
    have hq : (o + opLenA (M m) o).toNat = o.toNat + (encodeOp op).length := by
      rw [UInt64.toNat_add, hlen, Nat.mod_eq_of_lt (by omega)]
    have hrest := (at_split m h).2 _ hq
    have hj1 : UInt64.ofNat j + 1 = UInt64.ofNat (j + 1) := by apply UInt64.toNat_inj.1; simp at hbig ⊢ <;> omega
    have heq : (Src.wit (M m) (ad + UInt64.ofNat j) == opVal (M m) pk q f r ad o) = true
        ↔ Rep (Src.wit (M m) (ad + UInt64.ofNat j)) (evalOp vs op) := by
      rw [beq_iff_eq]; unfold Rep at hv ⊢; constructor
      · intro e; rw [e, hv]
      · intro e; exact UInt64.toNat_inj.1 (e.trans hv.symm)
    have hev : (evalOps vs (op :: ops)) = evalOps (vs ++ [evalOp vs op]) ops := rfl
    have hlast : (evalOps (vs ++ [evalOp vs op]) ops).getD (ni + j) 0 = evalOp vs op := by
      obtain ⟨t, ht, -⟩ := evalOps_prefix ops (vs ++ [evalOp vs op])
      rw [ht, getD_append_lt (by simp; omega)]
      exact getD_append_len' vs (evalOp vs op) (ni + j) hvl.symm
    by_cases hk0 : Rep (Src.wit (M m) (ad + UInt64.ofNat j)) (evalOp vs op)
    · rw [if_pos (heq.2 hk0), hj1, ih (j + 1) (vs ++ [evalOp vs op]) _ l (by simp; omega) (by simp at hbig; omega)
        (fun i hi => by rw [getD_append_lt (by omega)]; exact hpre i hi)
        (fun k hk => by
          by_cases e : k = j
          · subst e; rw [getD_append_len' vs (evalOp vs op) (ni + k) (by omega)]; exact hk0
          · rw [getD_append_lt (by omega)]; exact hadv k (by omega))
        (by simpa [Nat.add_assoc] using hwf2) (fun op' h' => hfit op' (by simp [h'])) hrest, hev]
      have hiff : (∀ k, k < ops.length → Rep (Src.wit (M m) (ad + UInt64.ofNat (j + 1 + k)))
            ((evalOps (vs ++ [evalOp vs op]) ops).getD (ni + (j + 1) + k) 0))
          ↔ ∀ k, k < ops.length + 1 → Rep (Src.wit (M m) (ad + UInt64.ofNat (j + k)))
            ((evalOps (vs ++ [evalOp vs op]) ops).getD (ni + j + k) 0) := by
        constructor
        · intro hall k hk
          cases k with
          | zero => rw [Nat.add_zero, Nat.add_zero, hlast]; exact hk0
          | succ k =>
            have := hall k (by omega)
            rwa [show j + 1 + k = j + (k + 1) by omega, show ni + (j + 1) + k = ni + j + (k + 1) by omega] at this
        · intro hall k hk
          have := hall (k + 1) (by omega)
          rwa [show j + (k + 1) = j + 1 + k by omega, show ni + j + (k + 1) = ni + (j + 1) + k by omega] at this
      by_cases ha : ∀ k, k < ops.length → Rep (Src.wit (M m) (ad + UInt64.ofNat (j + 1 + k)))
            ((evalOps (vs ++ [evalOp vs op]) ops).getD (ni + (j + 1) + k) 0)
      · rw [if_pos ha, if_pos (hiff.1 ha), hq]; congr 1; simp; omega
      · rw [if_neg ha, if_neg (fun h' => ha (hiff.2 h'))]
    · rw [if_neg (fun h' => hk0 (heq.1 h')), hev, if_neg]
      intro hall
      have := hall 0 (by simp)
      rw [Nat.add_zero, Nat.add_zero, hlast] at this
      exact hk0 this

end model15
