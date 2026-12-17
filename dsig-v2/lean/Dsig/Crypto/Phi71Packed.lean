import Dsig.Crypto.Phi71Chal
import Dsig.BinField.BilinearEval

/-!
# `Dsig.Crypto.Phi71Packed` — sums and products of `Fp61[X] / Phi_71` on packed integers

The kernel evaluates list arithmetic over `Fp61` slowly (a structure and two type classes around
every operation) and integer arithmetic fast. This module turns the two checks the `Phi_71` ring
needs into integer arithmetic, with general proofs that the integer check implies the statement
in `K m71`.

* A list of 70 coefficients below `p61` is one integer, `packL l = sum_j l_j B^j`, `B = 2^130`.
  A sum `sum_s p_s • col_s` over at most 144 slots is the integer `dotN p (packL col_s)`, and its
  base-`B` digits are the coefficient sums, each below `144 p61^2 < B` (`sumCols_lt`,
  `digitsMod_packL`, `sumCols_map_ofNat`). `lin_crt71Of_val` reads `lin m71 (crt71Of pts cols) f`
  as that list of sums.
* `X^d` in `K m71` has the coefficients `monoRed d`: a unit vector, or all `-1` when
  `d ≡ 70 mod 71` (`iterMulX_eq`, from the 71 residues `mulX_monoRed`).
* A product by a monomial is such a sum: `a X^d = sum_j a_j • X^(d + j)` (`mul_mk71_iterMulX`, by
  Horner's rule), with the packed monomials in closed form (`packMono`). `cert_ok_of_chk`: the
  packed check `certChk l e` implies
  `mk71 l * (X^e - X) = 1`, the form of the 35 irreducibility certificates of `Phi71Field`.

`Dsig.Crypto.Ring71CrtPacked` uses the first two for the CRT identity.
-/

namespace Dsig.BinField

set_option autoImplicit false

open Dsig.Piop CommRingOps LawfulCommRing

theorem m71_length : m71.low.length = 70 := rfl

/-- The slots `(x_s, col_s)` of a sum over `K m71`, from numbers. -/
def crt71Of (pts : List Nat) (cols : List (List Nat)) : List (Fp61 × K m71) :=
  (pts.zip cols).map fun e => (Fp61.ofNat e.1, mk71 e.2)

/-! ## `Fp61.ofNat` on sums, products and lists -/

theorem ofNat_mod61 (a : Nat) : Fp61.ofNat (a % p61) = Fp61.ofNat a :=
  Fp61.ext (Nat.mod_mod _ _)

theorem ofNat_mul61 (a b : Nat) : mul (Fp61.ofNat a) (Fp61.ofNat b) = Fp61.ofNat (a * b) :=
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
    rw [← Fp61.ofNat_add_ring, padd_map_ofNat u v (by simpa using h)]

theorem psmul_map_ofNat (c : Nat) : ∀ v : List Nat,
    psmul (Fp61.ofNat c) (v.map Fp61.ofNat) = (v.map (c * ·)).map Fp61.ofNat
  | [] => rfl
  | a :: v => by
    simp only [List.map_cons, psmul]
    rw [ofNat_mul61, psmul_map_ofNat c v]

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

theorem digitsMod_length : ∀ (n x : Nat), (digitsMod n x).length = n
  | 0, _ => rfl
  | n + 1, x => by rw [digitsMod, List.length_cons, digitsMod_length n]

/-- The coefficient sums of at most 144 slots, read off the packed sum. -/
theorem sumCols_map_ofNat (ps : List Nat) (cols : List (List Nat)) (hlen : ∀ c ∈ cols, c.length = 70)
    (hp : ∀ p ∈ ps, p < p61) (hc : ∀ c ∈ cols, ∀ x ∈ c, x < p61) (hn : ps.length ≤ 144) :
    (sumCols ps cols).map Fp61.ofNat = (digitsMod 70 (dotN ps (cols.map packL))).map Fp61.ofNat := by
  have hsl := sumCols_length ps cols hlen
  have hdig : digitsMod 70 (dotN ps (cols.map packL)) = (sumCols ps cols).map (· % p61) := by
    rw [← packL_sumCols _ _ hlen, ← hsl]
    exact digitsMod_packL _ (sumCols_lt _ _ hp hc hn)
  rw [hdig, List.map_map]
  apply List.map_congr_left
  intro x _
  exact (ofNat_mod61 x).symm

/-! ## Products by monomials, and the certificates `a (X^e - X) = 1` -/

theorem monoRed_lt (d : Nat) : ∀ x ∈ monoRed d, x < p61 := by
  unfold monoRed
  split
  · intro x hx
    rw [(List.mem_replicate.mp hx).2]
    decide
  · intro x hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    split <;> decide

theorem mulX_monoRed' (d : Nat) : K.mulX m71 (mk71 (monoRed d)) = mk71 (monoRed (d + 1)) := by
  rw [monoRed_congr (a := d) (b := d % 71) (Nat.mod_mod _ _).symm,
    mulX_monoRed _ (Nat.mod_lt _ (by decide)),
    monoRed_congr (a := d % 71 + 1) (b := d + 1) (by omega)]

/-- The coefficients of `X^d, X^(d+1), ..., X^(d+n-1)`. -/
def monosFrom : Nat → Nat → List (List Nat)
  | _, 0 => []
  | d, n + 1 => monoRed d :: monosFrom (d + 1) n

theorem monosFrom_length : ∀ (n d : Nat), ∀ c ∈ monosFrom d n, c.length = 70
  | 0, _, c, hc => by simp [monosFrom] at hc
  | n + 1, d, c, hc => by
    rw [monosFrom, List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact monoRed_length d
    · exact monosFrom_length n (d + 1) c hc

theorem monosFrom_lt : ∀ (n d : Nat), ∀ c ∈ monosFrom d n, ∀ x ∈ c, x < p61
  | 0, _, c, hc => by simp [monosFrom] at hc
  | n + 1, d, c, hc => by
    rw [monosFrom, List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact monoRed_lt d
    · exact monosFrom_lt n (d + 1) c hc

/-- `packL (monoRed d)` in closed form: `B^(d mod 71)`, or `(p61 - 1) (1 + B + ... + B^69)`. -/
def packMono (d : Nat) : Nat :=
  if d % 71 = 70 then (p61 - 1) * ((B ^ 70 - 1) / (B - 1)) else B ^ (d % 71)

theorem packL_monoRed_res : ∀ r, r < 71 → packL (monoRed r) = packMono r := by decide +kernel

theorem packMono_congr {a b : Nat} (h : a % 71 = b % 71) : packMono a = packMono b := by
  unfold packMono
  rw [h]

theorem packL_monoRed (d : Nat) : packL (monoRed d) = packMono d := by
  rw [monoRed_congr (a := d) (b := d % 71) (Nat.mod_mod _ _).symm,
    packL_monoRed_res _ (Nat.mod_lt _ (by decide)),
    packMono_congr (a := d % 71) (b := d) (Nat.mod_mod _ _)]

/-- The packed monomials `X^d, ..., X^(d+n-1)`. -/
def packMonosFrom : Nat → Nat → List Nat
  | _, 0 => []
  | d, n + 1 => packMono d :: packMonosFrom (d + 1) n

theorem map_packL_monosFrom : ∀ (n d : Nat), (monosFrom d n).map packL = packMonosFrom d n
  | 0, _ => rfl
  | n + 1, d => by
    rw [monosFrom, List.map_cons, packL_monoRed, map_packL_monosFrom n (d + 1), packMonosFrom]

theorem mulX_add (u v : K m71) : K.mulX m71 (add u v) = add (K.mulX m71 u) (K.mulX m71 v) := by
  rw [← K.X_mul, ← K.X_mul, ← K.X_mul, left_distrib]

theorem mulX_smul (c : Fp61) (u : K m71) :
    K.mulX m71 (K.smul m71 c u) = K.smul m71 c (K.mulX m71 u) := by
  rw [← K.X_mul, ← K.X_mul, ← K.C_mul, ← K.C_mul]
  exact mul_left_comm' _ _ _

theorem mulX_zero : K.mulX m71 (zero : K m71) = zero := by
  rw [← K.X_mul, mul_zero]

/-- Multiplying a sum over monomials by `X` shifts every monomial. -/
theorem mulX_lin_monos (f : Fp61 → Fp61) : ∀ (l : List Nat) (d : Nat),
    K.mulX m71 (lin m71 (crt71Of l (monosFrom d l.length)) f) =
      lin m71 (crt71Of l (monosFrom (d + 1) l.length)) f
  | [], _ => mulX_zero
  | c :: l, d => by
    show K.mulX m71 (add (K.smul m71 (f (Fp61.ofNat c)) (mk71 (monoRed d)))
        (lin m71 (crt71Of l (monosFrom (d + 1) l.length)) f)) =
      add (K.smul m71 (f (Fp61.ofNat c)) (mk71 (monoRed (d + 1))))
        (lin m71 (crt71Of l (monosFrom (d + 1 + 1) l.length)) f)
    rw [mulX_add, mulX_smul, mulX_monoRed', mulX_lin_monos f l (d + 1)]

/-- Horner's rule against `X^d` is the sum `sum_j l_j • X^(d + j)`. -/
theorem horner_iterMulX_lin : ∀ (l : List Nat) (d : Nat),
    (l.map Fp61.ofNat).foldr
        (fun c acc => add (K.mulX m71 acc) (K.smul m71 c (iterMulX m71 d))) zero =
      lin m71 (crt71Of l (monosFrom d l.length)) (fun x => x)
  | [], _ => rfl
  | c :: l, d => by
    show add (K.mulX m71 ((l.map Fp61.ofNat).foldr _ zero))
        (K.smul m71 (Fp61.ofNat c) (iterMulX m71 d)) =
      add (K.smul m71 (Fp61.ofNat c) (mk71 (monoRed d)))
        (lin m71 (crt71Of l (monosFrom (d + 1) l.length)) (fun x => x))
    rw [horner_iterMulX_lin l d, mulX_lin_monos, iterMulX_eq, add_comm]

/-- **A product by a monomial is a sum over monomials**: `a X^d = sum_j a_j • X^(d + j)`. -/
theorem mul_mk71_iterMulX {l : List Nat} (hl : l.length = 70) (d : Nat) :
    mul (mk71 l) (iterMulX m71 d) = lin m71 (crt71Of l (monosFrom d 70)) (fun x => x) := by
  have h := K.mul_horner m71 (iterMulX m71 d) (mk71 l).1
  rw [red_mk_val, mk71_val hl, horner_iterMulX_lin, hl] at h
  exact h

/-- The coefficients of `sum_j l_j • X^(d + j)`, from the packed sum. -/
theorem lin_monos_val (l : List Nat) (hl : l.length = 70) (hlt : ∀ x ∈ l, x < p61) (d : Nat) :
    (lin m71 (crt71Of l (monosFrom d 70)) (fun x => x)).1 =
      (digitsMod 70 (dotN l ((monosFrom d 70).map packL))).map Fp61.ofNat := by
  rw [lin_crt71Of_val (fun x => x) (fun x => x) (fun _ => rfl) l _ (monosFrom_length 70 d),
    List.map_id']
  exact sumCols_map_ofNat l _ (monosFrom_length 70 d) hlt (monosFrom_lt 70 d) (by rw [hl]; decide)

theorem zipWith_addmod_map_ofNat : ∀ (u v : List Nat),
    (List.zipWith (fun x y => (x + y) % p61) u v).map Fp61.ofNat =
      (List.zipWith (· + ·) u v).map Fp61.ofNat
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: u, b :: v => by
    simp only [List.zipWith_cons_cons, List.map_cons]
    rw [ofNat_mod61, zipWith_addmod_map_ofNat u v]

/-- The packed form of `a X^e = 1 + a X` for the 70 coefficients `l` of `a`. -/
def certChk (l : List Nat) (e : Nat) : Bool :=
  (l.length == 70 && l.all (· < p61)) &&
    (digitsMod 70 (dotN l (packMonosFrom e 70)) ==
      List.zipWith (fun x y => (x + y) % p61) (monoRed 0)
        (digitsMod 70 (dotN l (packMonosFrom 1 70))))

theorem mul_sub_eq_one {a u v : K m71} (h : mul a u = add one (mul a v)) :
    mul a (sub u v) = one := by
  rw [mul_sub, h, sub_eq_add_neg, add_assoc, add_right_neg, add_zero]

/-- **The packed certificate check is the inverse**: `mk71 l * (X^e - X) = 1`. -/
theorem cert_ok_of_chk (l : List Nat) (e : Nat) (h : certChk l e = true) :
    mul (mk71 l) (sub (iterMulX m71 e) (K.X m71)) = one := by
  simp only [certChk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hl, hlt⟩, hchk⟩ := h
  have hX : K.X m71 = iterMulX m71 1 := by
    rw [← npow_X_eq_iterMulX]
    exact (mul_one _).symm
  rw [hX]
  apply mul_sub_eq_one
  apply K.ext
  rw [mul_mk71_iterMulX hl, mul_mk71_iterMulX hl]
  show _ = padd (one : K m71).1 (lin m71 (crt71Of l (monosFrom 1 70)) (fun x => x)).1
  rw [lin_monos_val l hl hlt, lin_monos_val l hl hlt, map_packL_monosFrom, map_packL_monosFrom,
    hchk, one_eq_monoRed,
    mk71_val (monoRed_length 0),
    padd_map_ofNat _ _ (by rw [monoRed_length, digitsMod_length])]
  exact zipWith_addmod_map_ofNat _ _

end CrtPack

end Dsig.BinField
