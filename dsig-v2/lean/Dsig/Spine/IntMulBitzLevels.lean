import Dsig.Spine.IntMulBitz

/-!
# `Dsig.Spine.IntMulBitzLevels` — multi-level BitZ: committed partial sums checked by the parity CRT

The integer argument of the multiplier's BitZ front with its partial sums COMMITTED level by level
(Binary Jolt, section 6.4, Lemmas 6.5 and 6.6), in the exponent of a generator `g` of order
`2^bits - 1` of the challenge field. A level is a bit table `x y j` of `Y` rows and `C` columns
with public row weights `a y < q` and column weights `c j`; column `j`'s partial sum is
`A_j = sum_y a_y x_(y,j)` (`colSum`). The prover commits the `W`-bit expansion `B_j` of every
partial sum as the next level's bits `x'_(h,j)` (`colBits`), or sends the terminal sums `T_j`.

* `parity_exact` (Lemma 6.5): two numbers below `2^bits` with the same power of `g` and the same
  parity are equal, since `2` and `2^bits - 1` are coprime. A committed sum is any `W`-bit string,
  and `g^0 = g^(2^bits - 1)`; the parity removes that one ambiguity without a range check.
* `colSum_parity`: the parity of a partial sum is linear over `F_2` in the bits, with weights
  `a_y mod 2`: the receiver checks it as one more linear claim on the bit table.
* `level_step`: a level's two forests (left `prod_y sel(x_(y,j), g^(a_y))`, right
  `prod_h sel(x'_(h,j), g^(2^h))`) with equal roots and matching parities give `A_j = B_j` for
  every column, so `sum_j c_j A_j = sum_j c_j B_j` over the naturals.
* `resplit`: the committed bits of a level, read as the next level's table of `Y'` rows and `C'`
  columns (`W C = Y' C'`, bit `(h, j)` at index `h + W j`), carry the same weighted sum modulo `q`
  whenever the next level's weights factor the old ones, `a'_(i mod Y') c'_(i / Y') = 2^h c_j`
  (mod `q`): the tensor plan's split (Lemma 6.6's bookkeeping).
* `levels_sound`: chaining the levels, the sum at level 0 (the zero-check's integer query) is `u`
  modulo `q` when every level's forests agree, the terminal columns' roots are `g^(T_j)` with the
  terminal parities, and the receiver's terminal check `sum_j c_j T_j = u (mod q)` holds.
-/

namespace Dsig.Spine.IntMulBitzLevels

open Dsig.Piop Dsig.Piop.Twist Dsig.BinField CommRingOps LawfulCommRing
open Dsig.Spine.IntMulExponent
open Dsig.Spine.IntMulBitz (selSum leafProd_npow wsum wsum_congr)
open Dsig.Compiler.SlabSum (order order_pos)

set_option autoImplicit false

/-! ## The parity CRT -/

theorem order_odd {bits : Nat} (hb : 0 < bits) : order bits % 2 = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, bits = k + 1 := ⟨bits - 1, by omega⟩
  unfold order
  have h := Nat.two_pow_pos k
  rw [Nat.pow_succ]
  omega

theorem coprime_order_two {bits : Nat} (hb : 0 < bits) : Nat.Coprime (order bits) 2 := by
  unfold Nat.Coprime
  rw [Nat.gcd_comm, Nat.gcd_rec, order_odd hb]
  rfl

section Domain

variable {R : Type} [LawfulIntegralDomain R]

/-- **Parity CRT** (Binary Jolt Lemma 6.5). For `g` of order `2^bits - 1`, numbers `A, B < 2^bits`
with `g^A = g^B` and the same parity are equal. Hypotheses: `h` by the generator's order
certificate; `hA`, `hB` by the widths (a committed sum has `W <= bits` bits, a partial sum is below
`Y q <= 2^bits`); `he` by the forests' roots; `hp` by the parity claim. -/
theorem parity_exact {g : R} {bits : Nat} (hb : 0 < bits) (h : HasOrder g (order bits)) {A B : Nat}
    (hA : A < 2 ^ bits) (hB : B < 2 ^ bits) (he : npow g A = npow g B) (hp : A % 2 = B % 2) : A = B := by
  have hM := order_pos hb
  have h2 : 2 ^ bits ≤ order bits * 2 := by unfold order at hM ⊢; omega
  exact Dsig.Compiler.SlabSum.eq_of_mod_eq_of_coprime (coprime_order_two hb) (by omega) (by omega)
    ((exponent_eq_iff_mod h hM A B).1 he) hp

end Domain

/-! ## A level -/

/-- Column `j`'s partial sum `A_j = sum_(y < Y) a_y x_(y,j)`. -/
def colSum (a : Nat → Nat) (x : Nat → Nat → Bool) (Y j : Nat) : Nat := selSum (fun y => x y j) a Y

/-- The committed expansion `B_j = sum_(h < W) 2^h x'_(h,j)`. -/
def colBits (x' : Nat → Nat → Bool) (W j : Nat) : Nat := bitsVal (fun h => x' h j) W

theorem selSum_le (bit : Nat → Bool) (e : Nat → Nat) {q : Nat} (he : ∀ y, e y < q) :
    ∀ n, selSum bit e n + n ≤ n * q
  | 0 => by simp [selSum]
  | n + 1 => by
    have ih := selSum_le bit e he n
    have := he n
    show selSum bit e n + (if bit n then e n else 0) + (n + 1) ≤ (n + 1) * q
    rw [Nat.succ_mul]
    split <;> omega

/-- A partial sum over `Y` rows of weights below `q` is below `Y q`. -/
theorem colSum_lt {a : Nat → Nat} {q Y : Nat} (ha : ∀ y, a y < q) (x : Nat → Nat → Bool) (j : Nat)
    (hY : 0 < Y) : colSum a x Y j < Y * q := by
  have := selSum_le (fun y => x y j) a ha Y
  unfold colSum
  omega

/-- **The parity of a partial sum is `F_2`-linear in the bits**, with weights `a_y mod 2`. -/
theorem colSum_parity (a : Nat → Nat) (x : Nat → Nat → Bool) (j : Nat) :
    ∀ Y, colSum a x Y j % 2 = colSum (fun y => a y % 2) x Y j % 2
  | 0 => rfl
  | Y + 1 => by
    show (selSum (fun y => x y j) a Y + (if x Y j then a Y else 0)) % 2
      = (selSum (fun y => x y j) (fun y => a y % 2) Y + (if x Y j then a Y % 2 else 0)) % 2
    have ih := colSum_parity a x j Y
    unfold colSum at ih
    split <;> omega

theorem bitsVal_mod_two (bit : Nat → Bool) : ∀ {W : Nat}, 0 < W → bitsVal bit W % 2 = if bit 0 then 1 else 0
  | 1, _ => by simp only [bitsVal]; split <;> rfl
  | W + 2, _ => by
    have ih := bitsVal_mod_two bit (W := W + 1) (by omega)
    show (bitsVal bit (W + 1) + (if bit (W + 1) then 2 ^ (W + 1) else 0)) % 2 = _
    have h2 : 2 ^ (W + 1) % 2 = 0 := by rw [Nat.pow_succ]; exact Nat.mul_mod_left _ _
    split <;> omega

section Domain

variable {R : Type} [LawfulIntegralDomain R]

/-- **One level.** If for every column the left forest's root (`sel(x_(y,j), g^(a_y))` over the
rows) equals the right forest's (`sel(x'_(h,j), g^(2^h))` over the committed bits) and the parity
claim `sum_y (a_y mod 2) x_(y,j) = x'_(0,j)` holds in `F_2`, then every partial sum is its committed
expansion and the weighted sums agree. Hypotheses: `h` by the generator's order certificate;
`ha`, `hcap`, `hW` by the public plan (`a_y` canonical below `q`, `Y q <= 2^bits`, `1 <= W <= bits`);
`hroot` by the product circuit's claims on the two forests; `hpar` by the parity claim. -/
theorem level_step {g : R} {bits q Y W C : Nat} (hb : 0 < bits) (h : HasOrder g (order bits))
    (a c : Nat → Nat) (x x' : Nat → Nat → Bool) (ha : ∀ y, a y < q) (hY : 0 < Y)
    (hcap : Y * q ≤ 2 ^ bits) (hW0 : 0 < W) (hW : W ≤ bits)
    (hroot : ∀ j, j < C → leafProd (fun y => x y j) (fun y => npow g (a y)) Y
      = leafProd (fun h => x' h j) (fun h => npow g (2 ^ h)) W)
    (hpar : ∀ j, j < C → colSum (fun y => a y % 2) x Y j % 2 = if x' 0 j then 1 else 0) :
    wsum c (colSum a x Y) C = wsum c (colBits x' W) C := by
  apply wsum_congr
  intro j hj
  have he := hroot j hj
  rw [leafProd_npow, leafProd_pow] at he
  refine parity_exact hb h (Nat.lt_of_lt_of_le (colSum_lt ha x j hY) hcap)
    (Nat.lt_of_lt_of_le (bitsVal_lt _ W) (Nat.pow_le_pow_right (by decide) hW)) he ?_
  rw [colSum_parity, hpar j hj, colBits, bitsVal_mod_two _ hW0]

/-- **The terminal level.** Column roots `g^(T_j)` with `T_j < 2^bits` and the terminal parities
give `A_j = T_j`. Hypotheses as in `level_step`, `hT` by the receiver's range check on the sent
sums. -/
theorem terminal_step {g : R} {bits q Y C : Nat} (hb : 0 < bits) (h : HasOrder g (order bits))
    (a c T : Nat → Nat) (x : Nat → Nat → Bool) (ha : ∀ y, a y < q) (hY : 0 < Y)
    (hcap : Y * q ≤ 2 ^ bits) (hT : ∀ j, j < C → T j < 2 ^ bits)
    (hroot : ∀ j, j < C → leafProd (fun y => x y j) (fun y => npow g (a y)) Y = npow g (T j))
    (hpar : ∀ j, j < C → colSum (fun y => a y % 2) x Y j % 2 = T j % 2) :
    wsum c (colSum a x Y) C = wsum c T C := by
  apply wsum_congr
  intro j hj
  have he := hroot j hj
  rw [leafProd_npow] at he
  refine parity_exact hb h (Nat.lt_of_lt_of_le (colSum_lt ha x j hY) hcap) (hT j hj) he ?_
  rw [colSum_parity, hpar j hj]

end Domain

/-! ## The split of the committed bits into the next level -/

/-- `sum_(i < n) f i`. -/
def natSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => natSum f n + f n

theorem natSum_add (f : Nat → Nat) (m : Nat) : ∀ n, natSum f (m + n) = natSum f m + natSum (fun i => f (m + i)) n
  | 0 => rfl
  | n + 1 => by
    show natSum f (m + n) + f (m + n) = natSum f m + (natSum (fun i => f (m + i)) n + f (m + n))
    rw [natSum_add f m n, Nat.add_assoc]

/-- A grid sum, row-major: `sum_(j < C) sum_(h < W) f (h + W j) = sum_(i < W C) f i`. -/
theorem natSum_grid (f : Nat → Nat) (W : Nat) : ∀ C,
    natSum (fun j => natSum (fun h => f (h + W * j)) W) C = natSum f (W * C)
  | 0 => by simp [natSum]
  | C + 1 => by
    show natSum _ C + natSum (fun h => f (h + W * C)) W = natSum f (W * (C + 1))
    rw [natSum_grid f W C, Nat.mul_succ, natSum_add]
    congr 1
    show natSum (fun h => f (h + W * C)) W = natSum (fun i => f (W * C + i)) W
    congr 1
    funext i
    rw [Nat.add_comm]

theorem wsum_eq_natSum (c t : Nat → Nat) : ∀ C, wsum c t C = natSum (fun j => c j * t j) C
  | 0 => rfl
  | C + 1 => by rw [wsum, wsum_eq_natSum c t C]; rfl

theorem selSum_eq_natSum (bit : Nat → Bool) (e : Nat → Nat) : ∀ n,
    selSum bit e n = natSum (fun i => if bit i then e i else 0) n
  | 0 => rfl
  | n + 1 => by rw [selSum, selSum_eq_natSum bit e n]; rfl

theorem bitsVal_eq_natSum (bit : Nat → Bool) : ∀ n,
    bitsVal bit n = natSum (fun i => if bit i then 2 ^ i else 0) n
  | 0 => rfl
  | n + 1 => by rw [bitsVal, bitsVal_eq_natSum bit n]; rfl

theorem natSum_mul_left (c : Nat) (f : Nat → Nat) : ∀ n, c * natSum f n = natSum (fun i => c * f i) n
  | 0 => rfl
  | n + 1 => by rw [natSum, Nat.mul_add, natSum_mul_left c f n]; rfl

theorem natSum_congr {f g : Nat → Nat} : ∀ {n : Nat}, (∀ i, i < n → f i = g i) → natSum f n = natSum g n
  | 0, _ => rfl
  | n + 1, h => by
    show natSum f n + f n = natSum g n + g n
    rw [natSum_congr (fun i hi => h i (by omega)), h n (by omega)]

theorem natSum_mod_congr {f g : Nat → Nat} {q : Nat} : ∀ {n : Nat}, (∀ i, i < n → f i % q = g i % q) →
    natSum f n % q = natSum g n % q
  | 0, _ => rfl
  | n + 1, h => by
    show (natSum f n + f n) % q = (natSum g n + g n) % q
    rw [Nat.add_mod, natSum_mod_congr (fun i hi => h i (by omega)), h n (by omega), ← Nat.add_mod]

/-- **The split.** The committed bits `x'_(h,j)` of a level (`W` bits a column, `C` columns), read as
the next level's table `x''` of `Y'` rows and `C'` columns with `W C = Y' C'` (bit `(h, j)` at index
`i = h + W j`, row `i mod Y'`, column `i / Y'`), carry the level's weighted committed sum to the next
level's weighted partial sums modulo `q`, when the next level's weights factor the old ones:
`a'_(i mod Y') c'_(i / Y') = 2^h c_j (mod q)`. Hypotheses: `hx` and `hw` by the public plan (the
reindexing and the tensor factors of the weights, `(1, 2) ⊗ ... ⊗ (1, 2^(2^6)) ⊗ c`); `hsz` by the
plan's sizes. -/
theorem resplit (c a' c' : Nat → Nat) (x' x'' : Nat → Nat → Bool) {q W C Y' C' : Nat}
    (hsz : W * C = Y' * C')
    (hx : ∀ h j, h < W → j < C → x'' ((h + W * j) % Y') ((h + W * j) / Y') = x' h j)
    (hw : ∀ h j, h < W → j < C → a' ((h + W * j) % Y') * c' ((h + W * j) / Y') % q = 2 ^ h * c j % q) :
    wsum c (colBits x' W) C % q = wsum c' (colSum a' x'' Y') C' % q := by
  -- Both sides are sums over the grid index `i < W C` of `[bit i] * weight i`.
  let f : Nat → Nat := fun i => if x'' (i % Y') (i / Y') then a' (i % Y') * c' (i / Y') else 0
  have hleft : wsum c (colBits x' W) C % q = natSum f (W * C) % q := by
    rw [wsum_eq_natSum, ← natSum_grid f W C]
    apply natSum_mod_congr
    intro j hj
    rw [colBits, bitsVal_eq_natSum, natSum_mul_left]
    apply natSum_mod_congr
    intro h hh
    show c j * (if x' h j then 2 ^ h else 0) % q
      = (if x'' ((h + W * j) % Y') ((h + W * j) / Y') then a' ((h + W * j) % Y') * c' ((h + W * j) / Y') else 0) % q
    rw [hx h j hh hj]
    split
    · rw [hw h j hh hj, Nat.mul_comm]
    · rfl
  have hright : wsum c' (colSum a' x'' Y') C' = natSum f (Y' * C') := by
    rw [wsum_eq_natSum, ← natSum_grid f Y' C']
    apply natSum_congr
    intro j _
    rw [colSum, selSum_eq_natSum, natSum_mul_left]
    apply natSum_congr
    intro y hy
    have hm : (y + Y' * j) % Y' = y := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
    have hd : (y + Y' * j) / Y' = j := by
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hy, Nat.zero_add]
    show c' j * (if x'' y j then a' y else 0)
      = if x'' ((y + Y' * j) % Y') ((y + Y' * j) / Y') then a' ((y + Y' * j) % Y') * c' ((y + Y' * j) / Y') else 0
    rw [hm, hd]
    split
    · rw [Nat.mul_comm]
    · rfl
  rw [hleft, hright, hsz]

/-! ## The levels -/

/-- A level of the plan: `Y` rows and `C` columns of bits `x y j`, row weights `a`, column weights `c`. -/
structure Level where
  Y : Nat
  C : Nat
  a : Nat → Nat
  c : Nat → Nat
  x : Nat → Nat → Bool

/-- The level's weighted sum `sum_j c_j A_j = sum_(y,j) a_y c_j x_(y,j)`: at level 0 the integer
query of the zero-check's claims (`IntMulBitzBridge.ofNat_partial_query`). -/
def Level.sum (L : Level) : Nat := wsum L.c (colSum L.a L.x L.Y) L.C

section Domain

variable {R : Type} [LawfulIntegralDomain R]

/-- **A link between two levels**: `level_step` then `resplit`. Level `L`'s forests against its
committed `W`-bit expansions `x'`, which are level `L'`'s bits with factored weights, carry `L`'s sum
to `L'`'s modulo `q`. Hypotheses as in `level_step` and `resplit`. -/
theorem link_step {g : R} {bits q W : Nat} (hb : 0 < bits) (h : HasOrder g (order bits)) (L L' : Level)
    (x' : Nat → Nat → Bool) (ha : ∀ y, L.a y < q) (hY : 0 < L.Y) (hcap : L.Y * q ≤ 2 ^ bits)
    (hW0 : 0 < W) (hW : W ≤ bits)
    (hroot : ∀ j, j < L.C → leafProd (fun y => L.x y j) (fun y => npow g (L.a y)) L.Y
      = leafProd (fun h => x' h j) (fun h => npow g (2 ^ h)) W)
    (hpar : ∀ j, j < L.C → colSum (fun y => L.a y % 2) L.x L.Y j % 2 = if x' 0 j then 1 else 0)
    (hsz : W * L.C = L'.Y * L'.C)
    (hx : ∀ h j, h < W → j < L.C → L'.x ((h + W * j) % L'.Y) ((h + W * j) / L'.Y) = x' h j)
    (hw : ∀ h j, h < W → j < L.C →
      L'.a ((h + W * j) % L'.Y) * L'.c ((h + W * j) / L'.Y) % q = 2 ^ h * L.c j % q) :
    L.sum % q = L'.sum % q := by
  unfold Level.sum
  rw [level_step hb h L.a L.c L.x x' ha hY hcap hW0 hW hroot hpar]
  exact resplit L.c L'.a L'.c x' L'.x hsz hx hw

end Domain

/-- Consecutive levels' sums are congruent modulo `q`. -/
def Linked (q : Nat) : Level → List Level → Prop
  | _, [] => True
  | L, L' :: ls => L.sum % q = L'.sum % q ∧ Linked q L' ls

/-- The terminal level of `L :: ls`. -/
def lastOf : Level → List Level → Level
  | L, [] => L
  | _, L' :: ls => lastOf L' ls

/-- **The chain**: transitivity of the levels' congruences (the content is `link_step` and
`terminal_step`). If every level's sum is congruent to the next one's modulo `q` and the terminal
level's is congruent to `u`, so is the first level's. Hypotheses: `hlink` by `link_step` per level,
`hlast` by `terminal_step` and the receiver's terminal check `sum_j c_j T_j = u (mod q)`. -/
theorem levels_sound {q u : Nat} : ∀ (L : Level) (ls : List Level),
    Linked q L ls → (lastOf L ls).sum % q = u % q → L.sum % q = u % q
  | _, [], _, hlast => hlast
  | _, L' :: ls, ⟨h0, hl⟩, hlast => h0.trans (levels_sound L' ls hl hlast)

end Dsig.Spine.IntMulBitzLevels

#assert_std_axioms Dsig.Spine.IntMulBitzLevels.parity_exact Dsig.Spine.IntMulBitzLevels.colSum_parity
  Dsig.Spine.IntMulBitzLevels.level_step Dsig.Spine.IntMulBitzLevels.terminal_step
  Dsig.Spine.IntMulBitzLevels.resplit Dsig.Spine.IntMulBitzLevels.link_step
  Dsig.Spine.IntMulBitzLevels.levels_sound
