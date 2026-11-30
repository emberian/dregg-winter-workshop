import Dsig.Emit.P256.EcdsaMath

/-! # Folding product coefficients modulo a sparse prime

A product of two `L`-limb numbers has `2L - 1` coefficients. When `p` is sparse in base
`t = B` (P-256: `p = t^L - t^a + t^b + t^c - 1` for byte limbs), each `t^k` with `k ≥ L` is
congruent to a short signed combination of `t^0 .. t^(L-1)`. Folding the high coefficients
by that fixed matrix leaves `L` coefficients, so the quotient of the reduced product by `p` is
a few limbs instead of `L + 1`.

The matrix is split into its positive and negative parts, `pos` and `neg`, each stored by
columns (`PX.fold`): column `k` is the image of coefficient `k`. `FoldOk B m pos neg` is the
closed condition that `lval B pos[k] - lval B neg[k] ≡ B^k (mod m)` for every `k`; with it,
`fold_cg` turns the two folds of any coefficient list into a congruence with its value.
`solinasCols` builds `pos` and `neg` from the signed reduction of `t^k`; nothing about it is
trusted: a configuration states `foldOk … = true` and the kernel evaluates it.
-/

namespace Dsig.Emit.P256

set_option autoImplicit false

/-- Every column of `pos - neg` has value `B^k` modulo `m`, and there is one column per
coefficient on each side. -/
def foldOk (B m : Nat) (pos neg : List (List Nat)) : Bool :=
  pos.length == neg.length &&
    (List.range pos.length).all fun k =>
      lvalN B (pos.getD k []) % m == (lvalN B (neg.getD k []) + B ^ k) % m

theorem lval_natCol (B : Nat) (col : List Nat) : lval (B : Int) (col.map Int.ofNat) = (lvalN B col : Int) :=
  lval_cast B col

/-- Shifted form of `fold_cg`: columns `k` of `pos`, `neg` stand for `B^(t + k)`. -/
theorem fold_cg_shift (B m : Nat) : ∀ (pos neg : List (List Nat)) (xs : List Int) (t : Nat),
    pos.length = neg.length → xs.length ≤ pos.length →
    (∀ k < pos.length, Cg m ((lvalN B (pos.getD k []) : Int) - lvalN B (neg.getD k [])) ((B : Int) ^ (t + k))) →
    Cg m (lval B (foldL (natCols pos) xs) - lval B (foldL (natCols neg) xs)) ((B : Int) ^ t * lval B xs)
  | _, _, [], t, _, _, _ => by
    cases ‹List (List Nat)› <;> cases ‹List (List Nat)› <;> simp [foldL, natCols, lval, Cg.refl]
  | [], _, _ :: _, _, _, hx, _ => by simp at hx
  | _ :: _, [], _ :: _, _, hl, _, _ => by simp at hl
  | p :: ps, n :: ns, x :: xs, t, hl, hx, hk => by
    have ih := fold_cg_shift B m ps ns xs (t + 1) (by simpa using hl) (by simpa using hx) (by
      intro k hk'
      have := hk (k + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using this)
    have h0 := hk 0 (by simp)
    simp only [List.getD_cons_zero, Nat.add_zero] at h0
    simp only [natCols, List.map_cons, foldL, lval_ladd, lval_lscale] at ih ⊢
    rw [lval_natCol, lval_natCol]
    have e : x * (lvalN B p : Int) + lval B (foldL (List.map (fun x => List.map Int.ofNat x) ps) xs) -
        (x * (lvalN B n : Int) + lval B (foldL (List.map (fun x => List.map Int.ofNat x) ns) xs)) =
        x * ((lvalN B p : Int) - lvalN B n) +
          (lval B (foldL (List.map (fun x => List.map Int.ofNat x) ps) xs) -
            lval B (foldL (List.map (fun x => List.map Int.ofNat x) ns) xs)) := by
      rw [Int.mul_sub]; omega
    have e2 : (B : Int) ^ t * lval B (x :: xs) = x * (B : Int) ^ t + (B : Int) ^ (t + 1) * lval B xs := by
      simp only [lval, Int.pow_succ]
      rw [Int.mul_add]
      grind
    rw [e, e2]
    exact (Cg.mul_left x h0).add ih

/-- **The fold is congruent to the value.** For a coefficient list no longer than the matrix,
`lval (pos · xs) - lval (neg · xs) ≡ lval xs (mod m)`. -/
theorem fold_cg {B m : Nat} {pos neg : List (List Nat)} (h : foldOk B m pos neg = true) (xs : List Int)
    (hx : xs.length ≤ pos.length) :
    Cg m (lval B (foldL (natCols pos) xs) - lval B (foldL (natCols neg) xs)) (lval B xs) := by
  simp only [foldOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨hl, hk⟩ := h
  have := fold_cg_shift B m pos neg xs 0 hl hx (by
    intro k hk'
    have e := hk k hk'
    rw [Nat.zero_add]
    have e1 : Cg m (lvalN B (pos.getD k []) : Int) ((lvalN B (neg.getD k []) + B ^ k : Nat) : Int) := by
      apply cg_iff_emod.mpr
      have := congrArg (fun x : Nat => (x : Int)) e
      simpa only [Int.natCast_emod] using this
    have e2 := e1.sub (Cg.refl (lvalN B (neg.getD k []) : Int))
    have e3 : (((lvalN B (neg.getD k []) + B ^ k : Nat) : Int) - lvalN B (neg.getD k [])) = (B : Int) ^ k := by
      push_cast; omega
    rwa [e3] at e2)
  simpa using this

/-! ## The signed reduction of `t^k` for a sparse modulus -/

/-- `t · v` reduced by `t^L ≡ red`: shift up one place, then replace the coefficient of `t^L`
by that multiple of `red`. -/
def shiftRed (L : Nat) (red v : List Int) : List Int :=
  let sh := 0 :: v
  ladd (sh.take L) (lscale (sh.getD L 0) red)

/-- `t^(L + j)` reduced to degree `< L`. -/
def redPow (L : Nat) (red : List Int) : Nat → List Int
  | 0 => red
  | j + 1 => shiftRed L red (redPow L red j)

/-- The columns of the fold of `2L` coefficients (`PX.len` of a product of two `L`-limb numbers;
the top one is always zero): identity below `L`, the positive and negative parts of `redPow`
above. -/
def solinasCols (L : Nat) (red : List Int) : List (List Nat) × List (List Nat) :=
  let unit (k : Nat) : List Nat := (List.range L).map fun i => if i = k then 1 else 0
  let high := (List.range L).map (redPow L red)
  ((List.range L).map unit ++ high.map (·.map fun c => c.toNat),
   (List.range L).map (fun _ => []) ++ high.map (·.map fun c => (-c).toNat))

/-- `t^L ≡ red (mod p)` for P-256 in base `t = 2^W`, `W ∣ 32`:
`p = t^L - t^(224/W) + t^(192/W) + t^(96/W) - 1`, so `t^L ≡ 1 - t^(96/W) - t^(192/W) + t^(224/W)`. -/
def p256Red (W : Nat) : List Int :=
  let L := 256 / W
  (List.range L).map fun i =>
    (if i = 0 then 1 else 0) - (if i = 96 / W then 1 else 0) - (if i = 192 / W then 1 else 0) +
      (if i = 224 / W then 1 else 0)

end Dsig.Emit.P256
