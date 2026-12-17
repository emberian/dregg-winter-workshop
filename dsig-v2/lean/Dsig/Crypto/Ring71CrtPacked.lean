import Dsig.Crypto.Ring71CrtCore

/-!
# `Dsig.Crypto.Ring71CrtPacked` — the CRT check of `Ring71Crt` on packed integers

`sum_s x_s^d • col_s = X^d` in `Fp61[X] / Phi_71`, for every `d < n`, checked by the kernel's
integer arithmetic instead of by list arithmetic over `Fp61`:

* a column of 70 coefficients below `p61` is one integer, `packL col = sum_j col_j B^j` with
  `B = 2^130`;
* `sum_s x_s^d • col_s` is then the integer `dotN (x_s^d mod p61) (packL col_s)`, 144 products and
  sums, whose base-`B` digits are the coefficient sums: each is below `144 p61^2 < B`, so nothing
  carries (`sumCols_lt`, `digitsMod_packL`);
* `X^d` in `K m71` has the coefficients `monoRed d` (a unit vector, or all `-1` when
  `d ≡ 70 mod 71`), checked on the 71 residues (`mulX_monoRed`).

`chkAll_sound`: when `chkAll pts cols n` holds for data of the shape `crt71Shape`, the columns
reproduce `X^d` for every `d < n`. It is general in the data; `Ring71Crt` evaluates `chkAll` once
on the 144 slots for all 140 degrees.
-/

namespace Dsig.BinField

set_option autoImplicit false

open Dsig.Piop CommRingOps LawfulCommRing

/-! ## `Fp61.ofNat` on sums, products and lists -/

theorem Fp61.ofNat_mod (a : Nat) : Fp61.ofNat (a % p61) = Fp61.ofNat a :=
  Fp61.ext (Nat.mod_mod _ _)

theorem Fp61.ofNat_add (a b : Nat) : add (Fp61.ofNat a) (Fp61.ofNat b) = Fp61.ofNat (a + b) :=
  Fp61.ext (by
    show (a % p61 + b % p61) % p61 = (a + b) % p61
    exact (Nat.add_mod a b p61).symm)

theorem Fp61.ofNat_mul (a b : Nat) : mul (Fp61.ofNat a) (Fp61.ofNat b) = Fp61.ofNat (a * b) :=
  Fp61.ext (by
    show (a % p61 * (b % p61)) % p61 = (a * b) % p61
    exact (Nat.mul_mod a b p61).symm)

theorem padd_map_ofNat : ∀ (u v : List Nat), u.length = v.length →
    padd (u.map Fp61.ofNat) (v.map Fp61.ofNat) = (List.zipWith (· + ·) u v).map Fp61.ofNat
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: u, b :: v, h => by
    simp only [List.map_cons, List.zipWith_cons_cons, padd]
    rw [Fp61.ofNat_add, padd_map_ofNat u v (by simpa using h)]

theorem psmul_map_ofNat (c : Nat) : ∀ v : List Nat,
    psmul (Fp61.ofNat c) (v.map Fp61.ofNat) = (v.map (c * ·)).map Fp61.ofNat
  | [] => rfl
  | a :: v => by
    simp only [List.map_cons, psmul]
    rw [Fp61.ofNat_mul, psmul_map_ofNat c v]

/-- `mk71` of exactly 70 coefficients. -/
theorem mk71_val {l : List Nat} (h : l.length = 70) : (mk71 l).1 = l.map Fp61.ofNat := by
  show ((l.map Fp61.ofNat) ++ List.replicate 70 zero).take 70 = l.map Fp61.ofNat
  exact List.take_left' (by rw [List.length_map, h])

namespace CrtPack

/-- The base of a packed coefficient, above `144 p61^2`. -/
def B : Nat := 2 ^ 130

/-- `sum_j l_j B^j`. -/
def packL : List Nat → Nat
  | [] => 0
  | c :: cs => c + B * packL cs

/-- `sum_s p_s k_s`. -/
def dotN : List Nat → List Nat → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | p :: ps, k :: ks => p * k + dotN ps ks

/-- The first `n` base-`B` digits of `x`, each reduced modulo `p61`. -/
def digitsMod : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, x => (x % B % p61) :: digitsMod n (x / B)

/-- The coefficients of `X^d` in `Fp61[X] / Phi_71`: `X^71 = 1` and
`X^70 = -(1 + X + ... + X^69)`. -/
def monoRed (d : Nat) : List Nat :=
  if d % 71 = 70 then List.replicate 70 (p61 - 1)
  else (List.range 70).map fun j => if j = d % 71 then 1 else 0

/-- Degree `d`: the digits of `sum_s (x_s^d mod p61) pk_s` are the coefficients of `X^d`. -/
def chk (pts pk : List Nat) (d : Nat) : Bool :=
  digitsMod 70 (dotN (pts.map fun x => (x % p61) ^ d % p61) pk) == monoRed d

/-- Every degree below `n`, on the packed columns. -/
def chkAll (pts : List Nat) (cols : List (List Nat)) (n : Nat) : Bool :=
  (List.range n).all (chk pts (cols.map packL))

/-! ## The coefficient sums over `Nat` -/

/-- `sum_s p_s col_s`, coefficient by coefficient, not reduced. -/
def sumCols : List Nat → List (List Nat) → List Nat
  | [], _ => List.replicate 70 0
  | _ :: _, [] => List.replicate 70 0
  | p :: ps, c :: cols => List.zipWith (· + ·) (c.map (p * ·)) (sumCols ps cols)

theorem sumCols_length : ∀ (ps : List Nat) (cols : List (List Nat)),
    (∀ c ∈ cols, c.length = 70) → (sumCols ps cols).length = 70
  | [], _, _ => by simp [sumCols]
  | _ :: _, [], _ => by simp [sumCols]
  | p :: ps, c :: cols, h => by
    rw [sumCols, List.length_zipWith, List.length_map, h c List.mem_cons_self,
      sumCols_length ps cols fun c' hc' => h c' (List.mem_cons_of_mem _ hc')]
    rfl

theorem zipWith_add_le : ∀ (u v : List Nat) (M N : Nat), (∀ x ∈ u, x ≤ M) → (∀ x ∈ v, x ≤ N) →
    ∀ x ∈ List.zipWith (· + ·) u v, x ≤ M + N
  | [], _, _, _, _, _, x, hx => by simp at hx
  | _ :: _, [], _, _, _, _, x, hx => by simp at hx
  | a :: u, b :: v, M, N, hu, hv, x, hx => by
    rw [List.zipWith_cons_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Nat.add_le_add (hu a List.mem_cons_self) (hv b List.mem_cons_self)
    · exact zipWith_add_le u v M N (fun y hy => hu y (List.mem_cons_of_mem _ hy))
        (fun y hy => hv y (List.mem_cons_of_mem _ hy)) x hx

/-- Each coefficient sum of `k` slots is at most `k p61^2`. -/
theorem sumCols_le : ∀ (ps : List Nat) (cols : List (List Nat)), (∀ p ∈ ps, p < p61) →
    (∀ c ∈ cols, ∀ x ∈ c, x < p61) → ∀ x ∈ sumCols ps cols, x ≤ ps.length * (p61 * p61)
  | [], _, _, _, x, hx => by
    simp only [sumCols, List.mem_replicate] at hx
    rw [hx.2]; exact Nat.zero_le _
  | _ :: _, [], _, _, x, hx => by
    simp only [sumCols, List.mem_replicate] at hx
    rw [hx.2]; exact Nat.zero_le _
  | p :: ps, c :: cols, hp, hc, x, hx => by
    rw [sumCols] at hx
    have h1 : ∀ y ∈ c.map (p * ·), y ≤ p61 * p61 := fun y hy => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      exact Nat.mul_le_mul (Nat.le_of_lt (hp p List.mem_cons_self))
        (Nat.le_of_lt (hc c List.mem_cons_self z hz))
    have h2 := sumCols_le ps cols (fun q hq => hp q (List.mem_cons_of_mem _ hq))
      (fun c' hc' => hc c' (List.mem_cons_of_mem _ hc'))
    have := zipWith_add_le _ _ _ _ h1 h2 x hx
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact this

theorem B_pos : 0 < B := Nat.two_pow_pos 130

/-- No carry: at most 144 slots keep every coefficient sum below `B`. -/
theorem sumCols_lt (ps : List Nat) (cols : List (List Nat)) (hp : ∀ p ∈ ps, p < p61)
    (hc : ∀ c ∈ cols, ∀ x ∈ c, x < p61) (hlen : ps.length ≤ 144) :
    ∀ x ∈ sumCols ps cols, x < B := fun x hx =>
  Nat.lt_of_le_of_lt (Nat.le_trans (sumCols_le ps cols hp hc x hx) (Nat.mul_le_mul_right _ hlen))
    (by decide)

/-! ## Packing is linear, and its digits are the coefficients -/

theorem packL_zipWith_add : ∀ (u v : List Nat), u.length = v.length →
    packL (List.zipWith (· + ·) u v) = packL u + packL v
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: u, b :: v, h => by
    rw [List.zipWith_cons_cons, packL, packL, packL, packL_zipWith_add u v (by simpa using h),
      Nat.mul_add, Nat.add_add_add_comm]

theorem packL_map_mul (c : Nat) : ∀ v : List Nat, packL (v.map (c * ·)) = c * packL v
  | [] => rfl
  | a :: v => by
    rw [List.map_cons, packL, packL, packL_map_mul c v, Nat.mul_add, Nat.mul_left_comm]

theorem packL_replicate_zero : ∀ n, packL (List.replicate n 0) = 0
  | 0 => rfl
  | n + 1 => by rw [List.replicate_succ, packL, packL_replicate_zero n, Nat.mul_zero]

theorem packL_sumCols : ∀ (ps : List Nat) (cols : List (List Nat)),
    (∀ c ∈ cols, c.length = 70) → packL (sumCols ps cols) = dotN ps (cols.map packL)
  | [], _, _ => by rw [sumCols, packL_replicate_zero]; rfl
  | _ :: _, [], _ => by rw [sumCols, packL_replicate_zero]; rfl
  | p :: ps, c :: cols, h => by
    have hc := h c List.mem_cons_self
    have hrest : ∀ c' ∈ cols, c'.length = 70 := fun c' hc' => h c' (List.mem_cons_of_mem _ hc')
    rw [sumCols, packL_zipWith_add _ _ (by rw [List.length_map, hc, sumCols_length ps cols hrest]),
      packL_map_mul, packL_sumCols ps cols hrest, List.map_cons, dotN]

theorem digitsMod_packL : ∀ s : List Nat, (∀ c ∈ s, c < B) →
    digitsMod s.length (packL s) = s.map (· % p61)
  | [], _ => rfl
  | c :: s, h => by
    have hc := h c List.mem_cons_self
    rw [List.length_cons, packL, digitsMod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc,
      Nat.add_mul_div_left _ _ B_pos, Nat.div_eq_of_lt hc, Nat.zero_add,
      digitsMod_packL s fun c' hc' => h c' (List.mem_cons_of_mem _ hc'), List.map_cons]

/-! ## The circuit's value is the list of coefficient sums -/

theorem lin_crt71Of_val (f : Fp61 → Fp61) (g : Nat → Nat) (hf : ∀ x, f (Fp61.ofNat x) = Fp61.ofNat (g x)) :
    ∀ (pts : List Nat) (cols : List (List Nat)), (∀ c ∈ cols, c.length = 70) →
      (lin m71 (crt71Of pts cols) f).1 = (sumCols (pts.map g) cols).map Fp61.ofNat
  | [], _, _ => by
    show List.replicate m71.low.length zero = _
    rw [m71_length, List.map_nil, sumCols, List.map_replicate]
    rfl
  | _ :: _, [], _ => by
    show List.replicate m71.low.length zero = _
    rw [m71_length, List.map_cons, sumCols, List.map_replicate]
    rfl
  | x :: pts, c :: cols, h => by
    have hc := h c List.mem_cons_self
    have hrest : ∀ c' ∈ cols, c'.length = 70 := fun c' hc' => h c' (List.mem_cons_of_mem _ hc')
    show padd (psmul (f (Fp61.ofNat x)) (mk71 c).1) (lin m71 (crt71Of pts cols) f).1 = _
    rw [hf, mk71_val hc, psmul_map_ofNat, lin_crt71Of_val f g hf pts cols hrest,
      padd_map_ofNat _ _ (by rw [List.length_map, hc, sumCols_length _ cols hrest]),
      List.map_cons, sumCols]

/-! ## The monomials -/

theorem monoRed_length (d : Nat) : (monoRed d).length = 70 := by
  unfold monoRed
  split <;> simp

theorem monoRed_congr {a b : Nat} (h : a % 71 = b % 71) : monoRed a = monoRed b := by
  unfold monoRed
  rw [h]

/-- Multiplying the `r`-th monomial by `X`, on the 71 residues. -/
theorem mulX_monoRed : ∀ r, r < 71 → K.mulX m71 (mk71 (monoRed r)) = mk71 (monoRed (r + 1)) := by
  decide +kernel

theorem one_eq_monoRed : (one : K m71) = mk71 (monoRed 0) := by decide +kernel

/-- `X^d` has the coefficients `monoRed d`. -/
theorem iterMulX_eq : ∀ d, iterMulX m71 d = mk71 (monoRed d)
  | 0 => one_eq_monoRed
  | d + 1 => by
    rw [iterMulX, iterMulX_eq d, monoRed_congr (a := d) (b := d % 71) (Nat.mod_mod _ _).symm,
      mulX_monoRed _ (Nat.mod_lt _ (by decide)),
      monoRed_congr (a := d % 71 + 1) (b := d + 1) (by omega)]

/-! ## Soundness -/

/-- **The packed check is the CRT identity.** For points and columns of the shape `crt71Shape`,
if `chkAll pts cols n` holds then `sum_s x_s^d • col_s = X^d` in `Fp61[X] / Phi_71` for every
`d < n`. -/
theorem chkAll_sound (pts : List Nat) (cols : List (List Nat)) (hshape : crt71Shape pts cols = true)
    (n : Nat) (h : chkAll pts cols n = true) :
    ∀ d, d < n → lin m71 (crt71Of pts cols) (fun x => npow x d) = npow (K.X m71) d := by
  intro d hd
  simp only [crt71Shape, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hshape
  obtain ⟨⟨⟨hpl, _⟩, _⟩, hcols⟩ := hshape
  have hlen : ∀ c ∈ cols, c.length = 70 := fun c hc => (hcols c hc).1
  have hlt : ∀ c ∈ cols, ∀ x ∈ c, x < p61 := fun c hc => (hcols c hc).2
  simp only [chkAll, List.all_eq_true, List.mem_range, chk, beq_iff_eq] at h
  have hchk := h d hd
  let g : Nat → Nat := fun x => (x % p61) ^ d % p61
  have hf : ∀ x, (fun y : Fp61 => npow y d) (Fp61.ofNat x) = Fp61.ofNat (g x) := fun x => by
    show npow (Fp61.ofNat x) d = Fp61.ofNat ((x % p61) ^ d % p61)
    rw [npow_eq_ofNat_pow, Fp61.ofNat_mod]
    rfl
  have hps : ∀ p ∈ pts.map g, p < p61 := fun p hp => by
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
    exact Nat.mod_lt _ (by decide)
  have hsl := sumCols_length (pts.map g) cols hlen
  have hdig : digitsMod 70 (dotN (pts.map g) (cols.map packL)) =
      (sumCols (pts.map g) cols).map (· % p61) := by
    rw [← packL_sumCols _ _ hlen, ← hsl]
    exact digitsMod_packL _ (sumCols_lt _ _ hps hlt (by rw [List.length_map, hpl]; exact Nat.le_refl _))
  rw [npow_X_eq_iterMulX, iterMulX_eq]
  apply K.ext
  rw [lin_crt71Of_val _ g hf pts cols hlen, mk71_val (monoRed_length d), ← hchk, hdig, List.map_map]
  apply List.map_congr_left
  intro x _
  exact (Fp61.ofNat_mod x).symm

end CrtPack

end Dsig.BinField
