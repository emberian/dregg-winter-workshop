import Dsig.Sidecar.Ed25519Sig

/-!
# `Dsig.Sidecar.Ed25519Key` — two keys' share of the batch equation, one copy

`circuit` is one copy of the key proof of the Ed25519 batch: the pair copy of
`Dsig.Sidecar.Ed25519Sig` at `lam = 254`, whose rows are two distinct keys `A_0, A_1` (decoded from
`A_enc`, `A = [8] A'`, `X([8] A) ≠ 0`) and whose ladder scalars are `r_0, r_1 < 2^254`, so a copy
adds `[r_0] A_0 + [r_1] A_1` to the running point. Beside it, per key `j`, the copy holds the eight
limb sums `C_{j,ab}` (`a < 2` limbs of `z`, `b < 4` limbs of `k`, 64 bits each) that the tie
(`Dsig.Sidecar.KeyTie`) equates with `Σ_{i signed by j} z_{i,a} k_{i,b}`, and checks

  `Σ_ab 2^{64 (a + b)} C_{j,ab} = q ℓ + r_j`

in 64-bit columns with a committed quotient `q` and offset carries (`limb_sound`), so
`r_j ≡ Σ_i z_i k_i (mod ℓ)` whenever every `C_{j,ab} < 2^140`.

## Slots beyond the pair copy (key `j`)

The pair copy's `k` region (`513 + 256 j ..`) holds the bits of `q` (146) and of the first carry
(81). After the pair copy's slots, per key `j` at `kb j`: the eight `C_{j,ab}`, the bits of carries
`1 .. 4` (81 each), and the packed `q_t` (`t < 3`), carries (`m < 5`) and `r_m` (`m < 4`).
-/

namespace Dsig.Sidecar.Ed25519Key

open Dsig.Curves Dsig.Curves.Fp25519 Dsig.Curves.FieldProg Dsig.Curves.Verify
open Dsig.Sidecar.Ed25519 (slots)
open Dsig.Sidecar.Ed25519Sig (G zS)

set_option autoImplicit false

/-! ## Layout -/

def eb : Nat := Ed25519Sig.inSize 254
def kb (j : Nat) : Nat := eb + 344 * j
def cSlot (j a b : Nat) : Nat := kb j + 4 * a + b
def qBits (j : Nat) : List Nat := slots (513 + 256 * j) 146
def kap0Bits (j : Nat) : List Nat := slots (513 + 256 * j + 146) 81
/-- The bits of carry `m`, `m < 5`. -/
def kapB (j m : Nat) : List Nat := if m = 0 then kap0Bits j else slots (kb j + 8 + 81 * (m - 1)) 81
def qF (j t : Nat) : Nat := kb j + 332 + t
def kapF (j m : Nat) : Nat := kb j + 335 + m
def rF (j m : Nat) : Nat := kb j + 340 + m
def qPart (j t : Nat) : List Nat := ((qBits j).drop (64 * t)).take 64
def rPart (j m : Nat) : List Nat := ((zS 254 j).drop (64 * m)).take 64

/-- `ℓ` in 64-bit limbs. -/
def ellL : List Nat := [6346243789798364141, 1503914060200516822, 0, 1152921504606846976]

/-- The limb pairs `(a, b)` with `a + b = m`, `a < 2`, `b < 4`. -/
def cPairs : Nat → List (Nat × Nat)
  | 0 => [(0, 0)]
  | 1 => [(0, 1), (1, 0)]
  | 2 => [(0, 2), (1, 1)]
  | 3 => [(0, 3), (1, 2)]
  | 4 => [(1, 3)]
  | _ => []

/-- The pairs `(t, u)` with `t + u = m`, `t < 3`, `u < 4`. -/
def qPairs : Nat → List (Nat × Nat)
  | 0 => [(0, 0)]
  | 1 => [(0, 1), (1, 0)]
  | 2 => [(0, 2), (1, 1), (2, 0)]
  | 3 => [(0, 3), (1, 2), (2, 1)]
  | 4 => [(1, 3), (2, 2)]
  | 5 => [(2, 3)]
  | _ => []

/-- Column `m`'s positive terms: the `C_{ab}` with `a + b = m`, the carry in (offset by `2^80`) and
the constant `2^144 - 2^80`. -/
def pos (j m : Nat) : List (Nat × Nat) :=
  (cPairs m).map (fun x => (cSlot j x.1 x.2, 1)) ++
    [if m = 0 then (0, 2 ^ 80) else (kapF j (m - 1), 1)] ++ [(0, 2 ^ 144 - 2 ^ 80)]

/-- Column `m`'s negative terms: `q_t ℓ_u` with `t + u = m`, `r_m`, and `2^64` times the carry out. -/
def neg (j m : Nat) : List (Nat × Nat) :=
  (qPairs m).map (fun x => (qF j x.1, ellL.getD x.2 0)) ++
    (if m < 4 then [(rF j m, 1)] else []) ++ [if m < 5 then (kapF j m, 2 ^ 64) else (0, 2 ^ 64 * 2 ^ 80)]

def col (j m : Nat) : G :=
  .lin ((pos j m).map (fun x => (x.1, Fin.ofNat p x.2)) ++ (neg j m).map (fun x => (x.1, -Fin.ofNat p x.2)))

def keyGadgets (j : Nat) : List G :=
  ((List.range 4).flatMap fun m => (kapB j (m + 1)).map Gadget.bool) ++
    (List.range 3).map (fun t => pack (qPart j t) (qF j t)) ++
    (List.range 5).map (fun m => pack (kapB j m) (kapF j m)) ++
    (List.range 4).map (fun m => pack (rPart j m) (rF j m)) ++
    (List.range 6).map (col j)

/-- **One copy of the key proof**: both rows' `A_enc` linked, no public bits. -/
def circuit : QCircuit p := Ed25519Sig.pairCircuit 254 (1, 512) [] (keyGadgets 0 ++ keyGadgets 1) 688

/-! ## The limb check -/

section Limbs

variable {input : Nat → Fin p} {bit : Nat → Nat → Nat}

/-- `Σ c · input(s)` over natural coefficients, as a natural number. -/
def nsum (input : Nat → Fin p) : List (Nat × Nat) → Nat
  | [] => 0
  | x :: l => x.2 * (input x.1).val + nsum input l

theorem linSum_pos : ∀ l : List (Nat × Nat),
    linSum input (l.map fun x => (x.1, Fin.ofNat p x.2)) = Fin.ofNat p (nsum input l)
  | [] => by simp [linSum, nsum]
  | x :: l => by
    simp only [List.map_cons, linSum, nsum, linSum_pos l, ofNat_add', ofNat_mul', ofNat_val']

theorem linSum_neg : ∀ l : List (Nat × Nat),
    linSum input (l.map fun x => (x.1, -Fin.ofNat p x.2)) = -Fin.ofNat p (nsum input l)
  | [] => by simp only [List.map_nil, linSum, nsum]; grind
  | x :: l => by
    simp only [List.map_cons, linSum, nsum, linSum_neg l, ofNat_add', ofNat_mul', ofNat_val']
    grind

/-- A column that holds, with both sides below `p`, is an equation of naturals. -/
theorem col_nat {j m : Nat} (h : (col j m).Sem bit input) (hp : nsum input (pos j m) < p)
    (hn : nsum input (neg j m) < p) : nsum input (pos j m) = nsum input (neg j m) := by
  simp only [col, Gadget.Sem, linSum_append, linSum_pos, linSum_neg] at h
  exact ofNat_inj hp hn (by grind)

/-- The integer `Σ_ab 2^{64 (a + b)} C_ab` of key `j`'s limb sums. -/
def cVal (input : Nat → Fin p) (j : Nat) : Nat :=
  (input (cSlot j 0 0)).val + 2 ^ 64 * ((input (cSlot j 0 1)).val + (input (cSlot j 1 0)).val) +
    2 ^ 128 * ((input (cSlot j 0 2)).val + (input (cSlot j 1 1)).val) +
    2 ^ 192 * ((input (cSlot j 0 3)).val + (input (cSlot j 1 2)).val) + 2 ^ 256 * (input (cSlot j 1 3)).val

theorem packed {bits : List Nat} {v : Nat} (hb : Bits input bits) (hl : bits.length ≤ 128)
    (h : (pack (q := p) bits v).Sem bit input) : (input v).val = bitsVal input bits := by
  have e := pack_sound h
  have hlt : bitsVal input bits < p := Nat.lt_of_lt_of_le (bitsVal_lt hb)
    (Nat.le_trans (Nat.pow_le_pow_right (by decide) hl) (by decide))
  rw [e, Fin.val_ofNat, Nat.mod_eq_of_lt hlt]

theorem part_length (l : List Nat) (k : Nat) : ((l.drop k).take 64).length ≤ 64 := List.length_take_le _ _

/-- The six columns, as equations of naturals, telescope to `Σ_ab 2^{64 (a + b)} C_ab = q ℓ + r`.
(Stated apart from `limb_sound` so `omega` sees only these equations.) -/
theorem cols_key {j : Nat} (h1 : (input 0).val = 1)
    (e0 : nsum input (pos j 0) = nsum input (neg j 0)) (e1 : nsum input (pos j 1) = nsum input (neg j 1))
    (e2 : nsum input (pos j 2) = nsum input (neg j 2)) (e3 : nsum input (pos j 3) = nsum input (neg j 3))
    (e4 : nsum input (pos j 4) = nsum input (neg j 4)) (e5 : nsum input (pos j 5) = nsum input (neg j 5)) :
    cVal input j = ((input (qF j 0)).val + 2 ^ 64 * (input (qF j 1)).val + 2 ^ 128 * (input (qF j 2)).val) *
      ellNat + ((input (rF j 0)).val + 2 ^ 64 * ((input (rF j 1)).val +
        2 ^ 64 * ((input (rF j 2)).val + 2 ^ 64 * (input (rF j 3)).val))) := by
  simp (config := {decide := true}) only [pos, neg, cPairs, qPairs, nsum, ellL, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ, ite_true, ite_false, h1,
    Nat.sub_zero, Nat.add_sub_cancel] at e0 e1 e2 e3 e4 e5
  unfold cVal ellNat
  generalize (input (cSlot j 0 0)).val = c00 at *
  generalize (input (cSlot j 0 1)).val = c01 at *
  generalize (input (cSlot j 0 2)).val = c02 at *
  generalize (input (cSlot j 0 3)).val = c03 at *
  generalize (input (cSlot j 1 0)).val = c10 at *
  generalize (input (cSlot j 1 1)).val = c11 at *
  generalize (input (cSlot j 1 2)).val = c12 at *
  generalize (input (cSlot j 1 3)).val = c13 at *
  generalize (input (qF j 0)).val = q0 at *
  generalize (input (qF j 1)).val = q1 at *
  generalize (input (qF j 2)).val = q2 at *
  generalize (input (rF j 0)).val = r0 at *
  generalize (input (rF j 1)).val = r1 at *
  generalize (input (rF j 2)).val = r2 at *
  generalize (input (rF j 3)).val = r3 at *
  generalize (input (kapF j 0)).val = k0 at *
  generalize (input (kapF j 1)).val = k1 at *
  generalize (input (kapF j 2)).val = k2 at *
  generalize (input (kapF j 3)).val = k3 at *
  generalize (input (kapF j 4)).val = k4 at *
  clear h1
  omega

/-- **The limb check.** If key `j`'s columns and packings hold over bits, slot `0` is one, and
every `C_{j,ab} < 2^140`, then `Σ_ab 2^{64 (a + b)} C_{j,ab} ≡ r_j (mod ℓ)`, `r_j` the integer of the
ladder's scalar bits `zS 254 j`. -/
theorem limb_sound (j : Nat) (h0 : input 0 = 1) (hg : ∀ g ∈ keyGadgets j, g.Sem bit input)
    (hq : Bits input (qBits j)) (hk : ∀ m, m < 5 → Bits input (kapB j m)) (hr : Bits input (zS 254 j))
    (hC : ∀ a b, a < 2 → b < 4 → (input (cSlot j a b)).val < 2 ^ 140) :
    cVal input j % ellNat = bitsVal input (zS 254 j) % ellNat := by
  have h1 : (input 0).val = 1 := by rw [h0]; decide
  -- the packed values
  have pq : ∀ t, t < 3 → (input (qF j t)).val = bitsVal input (qPart j t) := fun t ht =>
    packed (hq.mono fun x hx => List.mem_of_mem_drop (List.mem_of_mem_take hx))
      (Nat.le_trans (part_length _ _) (by decide))
      (hg _ (by unfold keyGadgets; simp only [List.mem_append, List.mem_map, List.mem_range]
                exact Or.inl (Or.inl (Or.inl (Or.inr ⟨t, ht, rfl⟩)))))
  have pk : ∀ m, m < 5 → (input (kapF j m)).val = bitsVal input (kapB j m) := fun m hm =>
    packed (hk m hm) (by unfold kapB; split <;> simp [kap0Bits, slots])
      (hg _ (by unfold keyGadgets; simp only [List.mem_append, List.mem_map, List.mem_range]
                exact Or.inl (Or.inl (Or.inr ⟨m, hm, rfl⟩))))
  have pr : ∀ m, m < 4 → (input (rF j m)).val = bitsVal input (rPart j m) := fun m hm =>
    packed (hr.mono fun x hx => List.mem_of_mem_drop (List.mem_of_mem_take hx))
      (Nat.le_trans (part_length _ _) (by decide))
      (hg _ (by unfold keyGadgets; simp only [List.mem_append, List.mem_map, List.mem_range]
                exact Or.inl (Or.inr ⟨m, hm, rfl⟩)))
  -- their bounds
  have bq : ∀ t, t < 3 → (input (qF j t)).val < 2 ^ 64 := fun t ht => by
    rw [pq t ht]; exact Nat.lt_of_lt_of_le (bitsVal_lt (hq.mono fun x hx => List.mem_of_mem_drop
      (List.mem_of_mem_take hx))) (Nat.pow_le_pow_right (by decide) (part_length _ _))
  have bk : ∀ m, m < 5 → (input (kapF j m)).val < 2 ^ 81 := fun m hm => by
    rw [pk m hm]; exact Nat.lt_of_lt_of_le (bitsVal_lt (hk m hm)) (Nat.pow_le_pow_right (by decide)
      (by unfold kapB; split <;> simp [kap0Bits, slots]))
  have br : ∀ m, m < 4 → (input (rF j m)).val < 2 ^ 64 := fun m hm => by
    rw [pr m hm]; exact Nat.lt_of_lt_of_le (bitsVal_lt (hr.mono fun x hx => List.mem_of_mem_drop
      (List.mem_of_mem_take hx))) (Nat.pow_le_pow_right (by decide) (part_length _ _))
  have hcol : ∀ m, m < 6 → (col j m).Sem bit input := fun m hm => hg _ (by
    unfold keyGadgets; simp only [List.mem_append, List.mem_map, List.mem_range]; exact Or.inr ⟨m, hm, rfl⟩)
  -- the six columns as equations of naturals
  have c00 := hC 0 0 (by decide) (by decide); have c01 := hC 0 1 (by decide) (by decide)
  have c02 := hC 0 2 (by decide) (by decide); have c03 := hC 0 3 (by decide) (by decide)
  have c10 := hC 1 0 (by decide) (by decide); have c11 := hC 1 1 (by decide) (by decide)
  have c12 := hC 1 2 (by decide) (by decide); have c13 := hC 1 3 (by decide) (by decide)
  have q0 := bq 0 (by decide); have q1 := bq 1 (by decide); have q2 := bq 2 (by decide)
  have k0 := bk 0 (by decide); have k1 := bk 1 (by decide); have k2 := bk 2 (by decide)
  have k3 := bk 3 (by decide); have k4 := bk 4 (by decide)
  have r0 := br 0 (by decide); have r1 := br 1 (by decide); have r2 := br 2 (by decide)
  have r3 := br 3 (by decide)
  have hpp : p = 57896044618658097711785492504343953926634992332820282019728792003956564819949 := by
    decide
  have e0 := col_nat (hcol 0 (by decide)) (by simp [pos, cPairs, nsum, ellL, h1]; omega) (by simp [neg, qPairs, nsum, ellL, h1]; omega)
  have e1 := col_nat (hcol 1 (by decide)) (by simp [pos, cPairs, nsum, ellL, h1]; omega) (by simp [neg, qPairs, nsum, ellL, h1]; omega)
  have e2 := col_nat (hcol 2 (by decide)) (by simp [pos, cPairs, nsum, ellL, h1]; omega) (by simp [neg, qPairs, nsum, ellL, h1]; omega)
  have e3 := col_nat (hcol 3 (by decide)) (by simp [pos, cPairs, nsum, ellL, h1]; omega) (by simp [neg, qPairs, nsum, ellL, h1]; omega)
  have e4 := col_nat (hcol 4 (by decide)) (by simp [pos, cPairs, nsum, ellL, h1]; omega) (by simp [neg, qPairs, nsum, ellL, h1]; omega)
  have e5 := col_nat (hcol 5 (by decide)) (by simp [pos, cPairs, nsum, ellL, h1]; omega) (by simp [neg, qPairs, nsum, ellL, h1]; omega)
  -- `r_j` in limbs
  have hrv : bitsVal input (zS 254 j) = (input (rF j 0)).val + 2 ^ 64 * ((input (rF j 1)).val +
      2 ^ 64 * ((input (rF j 2)).val + 2 ^ 64 * (input (rF j 3)).val)) := by
    have s1 := bitsVal_take_drop input (zS 254 j) 64
    have s2 := bitsVal_take_drop input ((zS 254 j).drop 64) 64
    have s3 := bitsVal_take_drop input ((zS 254 j).drop 128) 64
    have d2 : ((zS 254 j).drop 64).drop 64 = (zS 254 j).drop 128 := by simp [List.drop_drop]
    have d3 : ((zS 254 j).drop 128).drop 64 = (zS 254 j).drop 192 := by simp [List.drop_drop]
    have t3 : ((zS 254 j).drop 192).take 64 = (zS 254 j).drop 192 :=
      List.take_of_length_le (by simp [zS, slots])
    rw [d2] at s2; rw [d3] at s3
    rw [pr 0 (by decide), pr 1 (by decide), pr 2 (by decide), pr 3 (by decide)]
    simp only [rPart, show 64 * 0 = 0 from rfl, show 64 * 1 = 64 from rfl, show 64 * 2 = 128 from rfl,
      show 64 * 3 = 192 from rfl, List.drop_zero, t3]
    rw [s1, s2, s3]
  have key : cVal input j = ((input (qF j 0)).val + 2 ^ 64 * (input (qF j 1)).val +
      2 ^ 128 * (input (qF j 2)).val) * ellNat + bitsVal input (zS 254 j) := by
    rw [hrv]; exact cols_key h1 e0 e1 e2 e3 e4 e5
  rw [key, Nat.add_comm, Nat.add_mul_mod_self_right]

end Limbs

/-! ## One copy -/

section Copy

open Dsig.Curves.EdGroup
open Dsig.Sidecar.Ed25519 (mem_slots val_le_one)

variable {input : Nat → Fin p}

/-- **One copy of the key proof.** On every input on which `circuit` holds: both key rows satisfy
`RowOk` (`A_enc` decodes, `A = [8] A'`, `X([8] A) ≠ 0`), when `(x_in, y_in)` is on the curve the
copy adds `[r_0] A_0 + [r_1] A_1` to the running point, and for each key whose limb sums are below
`2^140`, `Σ_ab 2^{64 (a + b)} C_ab ≡ r (mod ℓ)`. `hG` is discharged by `DsigReal.EdGroup.groupLaw`;
the curve premise by the chain; the bound on `C` by the tie (`Ed25519Slot.slot_batch_sound`: each
`C_ab` is a sum of at most `2^12` products of two 64-bit limbs). -/
theorem key_sound (hG : GroupLaw) (h : circuit.Holds input) :
    Ed25519Sig.RowOk 254 input 0 ∧ Ed25519Sig.RowOk 254 input 1 ∧
      (onC (input (Ed25519Sig.xin 254), input (Ed25519Sig.yin 254)) →
      (input (Ed25519Sig.xout 254), input (Ed25519Sig.yout 254)) =
        add (input (Ed25519Sig.xin 254), input (Ed25519Sig.yin 254))
          (add (nsmul (bitsVal input (zS 254 0)) (input (Ed25519Sig.xR 254 0), input (Ed25519Sig.yR 254 0)))
            (nsmul (bitsVal input (zS 254 1)) (input (Ed25519Sig.xR 254 1), input (Ed25519Sig.yR 254 1))))) ∧
      ∀ j, j < 2 → (∀ a b, a < 2 → b < 4 → (input (cSlot j a b)).val < 2 ^ 140) →
        cVal input j % ellNat = bitsVal input (zS 254 j) % ellNat := by
  obtain ⟨R0, R1, hstep⟩ := Ed25519Sig.pair_sound (lam := 254) hG (by decide) (by decide) h
  refine ⟨R0, R1, hstep, fun j hj hC => ?_⟩
  have mem : ∀ g, g ∈ keyGadgets 0 ++ keyGadgets 1 → g.Sem (Ed25519Sig.bit 254) input := fun g hg =>
    compile_sound _ _ _ _ _ input h g (List.mem_append_right _ hg)
  have hg : ∀ g ∈ keyGadgets j, g.Sem (Ed25519Sig.bit 254) input := fun g hg' => mem g (by
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact List.mem_append_left _ hg'
    · exact List.mem_append_right _ hg')
  have Rj : Ed25519Sig.RowOk 254 input j := by
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact R0
    · exact R1
  have h0 : input 0 = 1 := h.1
  have hq : Bits input (qBits j) := Rj.kBits.mono fun x hx => by
    simp only [qBits, Ed25519.slots, List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact mem_slots (by omega) (by omega)
  have hk : ∀ m, m < 5 → Bits input (kapB j m) := by
    intro m hm
    by_cases m0 : m = 0
    · subst m0
      exact Rj.kBits.mono fun x hx => by
        simp only [kapB, ite_true, kap0Bits, Ed25519.slots, List.mem_map, List.mem_range] at hx
        obtain ⟨i, hi, rfl⟩ := hx
        exact mem_slots (by omega) (by omega)
    · intro x hx
      have hb := hg (.bool x) (by
        unfold keyGadgets
        simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
        exact Or.inl (Or.inl (Or.inl (Or.inl ⟨m - 1, by omega, x, by rw [show m - 1 + 1 = m by omega]; exact hx, rfl⟩))))
      exact val_le_one (Dsig.Sidecar.Prime.fin_idem Dsig.Sidecar.Prime.p25519_prime hb)
  exact limb_sound j h0 hg hq hk Rj.zBits hC

end Copy

#guard circuit.layers.map (fun l => l.wires.length) == [4255, 2453, 1688, 1555, 1491, 1435, 911, 1]
#guard Ed25519Sig.inSize 254 + 688 == 3142
#guard circuit.lgStride 0 == 12
#guard decide circuit.WF

end Dsig.Sidecar.Ed25519Key
