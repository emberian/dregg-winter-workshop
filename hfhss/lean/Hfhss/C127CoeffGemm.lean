import Hfhss.RnsBconvBytes

/-!
# C127 plaintext-weight matrix product as a GEMM over ciphertext coefficients

`crates/dark-pouw/src/c127_coeff_gemm.rs` (`C127CtCt::matmul_plain`) and the GPU kernel
`shaders/fhe/gemm_pt.comp` compute, for a public integer matrix `W` and `K` ciphertexts `(b_k, a_k)`,
the pair `(sum_k W_kj b_k, sum_k W_kj a_k)` residue by residue modulo each RNS prime. This file proves
that the result decrypts to the matrix product, and the arithmetic facts the kernel rests on.

Scope. `Coords` is an abstract additive, integer-homogeneous coordinate map; no instance is built here for
`Z[X, W] / (X^n + 1, O_W)` and its basis `omega_w X^x`, so the link from the theorem's coordinates to the
Rust's (`inv_r`, then the normal-basis coefficients that `TMod` decodes) is by that basis, not by a proof. The
CRT across the two plaintext primes is not covered. Section 5 states arithmetic facts (identities and numeric
bounds); it does not model the kernel's fold schedule, its 128-bit carry, the column-sum pass, or its
indexing and packing. Those, and the Rust indexing, are checked word for word by the device gate.

1. `gemm_relation`: in any commutative ring, if `b_k + a_k s = m_k + t e_k + Q u_k`, then the weighted sums
   satisfy the same relation with `sum W m`, `sum W e` and `sum W u`. This covers
   `R = Z[X, W] / (X^n + 1, O_W)`, the ring of `c127_ctct_lora.rs`.
2. `gemm_decrypts`: with integer coordinates on `R` (the code's basis `omega_w X^x`, through any additive,
   integer-homogeneous coordinate map `Coords`), the code's decryption (centered lift modulo `Q`, then modulo
   `t`) of an output computed modulo `Q` is `sum_k W_kj m_k (mod t)` in every coordinate, provided
   `(sum_k |W_kj|) B < Q / 2` for a coordinate bound `B` on every input's `m_k + t e_k`. The bound has no ring
   expansion factor: an integer scalar acts on each coordinate alone. `matmul_plain` refuses calls whose
   `max_j ||W_j||_1 B` reaches `Q / 2`.
3. `slots_of_gemm`: any slot decoding that is an integer-linear functional of the coordinates taken modulo `t`
   (`TMod::decode` is one per slot: the slot matrix row) maps the output to `sum_k W_kj` times the inputs'
   slots modulo `t`. With the channel layout (`encode_channels`: channel `k` is ciphertext `k`, token
   `l n + x` is slot `l`, coefficient `x`) that is `(X W)[tok][j] mod t`: `channel_layout_matmul`.
4. RNS: `crt_two` lifts congruences modulo the two data primes to `Q = q_0 q_1`
   (`q0_q1_bezout` checks the Bezout identity of the deployed primes), and
   `montgomery_words_commute` shows the GEMM may run on Montgomery words.
5. The kernel: `offset_weights` (weights shifted to `w + 128`, corrected by `128 sum c`),
   `offset_byte_diagonals` (seven byte diagonals of a word against one weight byte),
   `diagonal_fits_u32_until_fold` with `fold_bound_is_tight` (66,051 steps of products of two bytes fit a
   u32, 66,052 do not; the kernel folds every 65,536), `fold_fits_one_reduction` (the folded value meets the Montgomery input bound)
   and `montgomery_restore` (one more multiplication by `2^128 mod p` undoes the reduction's `2^-64`).
-/

namespace Hfhss.C127CoeffGemm

/-! ## 1. The relation over the ring -/

/-- One input ciphertext with its weight in output column `j`: `b + a s = m + t e + Q u`. -/
structure Col (R : Type) where
  w : Int
  b : R
  a : R
  m : R
  e : R
  u : R

variable {R : Type} [Lean.Grind.CommRing R]
attribute [local instance] Lean.Grind.Ring.intCast

/-- `sum_k (w_k : R) f(col_k)`. -/
def wsum (f : Col R → R) : List (Col R) → R
  | [] => 0
  | c :: l => (c.w : R) * f c + wsum f l

theorem gemm_relation (s t Q : R) :
    ∀ l : List (Col R), (∀ c ∈ l, c.b + c.a * s = c.m + t * c.e + Q * c.u) →
      wsum Col.b l + wsum Col.a l * s = wsum Col.m l + t * wsum Col.e l + Q * wsum Col.u l
  | [], _ => by simp only [wsum]; grind
  | c :: l, h => by
    have hc := h c (by simp)
    have ih := gemm_relation s t Q l (fun d hd => h d (by simp [hd]))
    simp only [wsum]
    grind

/-! ## 2. Coordinates, the bound and decryption -/

/-- Integer coordinates of `R`: additive and integer-homogeneous, as the coefficient vector in a `Z`-basis is. -/
structure Coords (R : Type) [Lean.Grind.CommRing R] (N : Nat) where
  coord : R → Fin N → Int
  add : ∀ x y i, coord (x + y) i = coord x i + coord y i
  zmul : ∀ (z : Int) x i, coord ((z : R) * x) i = z * coord x i

def isum (f : Col R → Int) : List (Col R) → Int
  | [] => 0
  | c :: l => c.w * f c + isum f l

def l1 : List (Col R) → Nat
  | [] => 0
  | c :: l => c.w.natAbs + l1 l

theorem coord_zero {N : Nat} (C : Coords R N) (i : Fin N) : C.coord 0 i = 0 := by
  have h := C.zmul 0 0 i
  have : ((0 : Int) : R) * 0 = 0 := by grind
  rw [this] at h
  simpa using h

theorem coord_wsum {N : Nat} (C : Coords R N) (f : Col R → R) (i : Fin N) :
    ∀ l : List (Col R), C.coord (wsum f l) i = isum (fun c => C.coord (f c) i) l
  | [] => by simp [wsum, isum, coord_zero]
  | c :: l => by simp only [wsum, isum]; rw [C.add, C.zmul, coord_wsum C f i l]

omit [Lean.Grind.CommRing R] in
theorem isum_bound (g : Col R → Int) (B : Nat) :
    ∀ l : List (Col R), (∀ c ∈ l, (g c).natAbs ≤ B) → (isum g l).natAbs ≤ l1 l * B
  | [], _ => by simp [isum, l1]
  | c :: l, h => by
    have hc := h c (by simp)
    have ih := isum_bound g B l (fun d hd => h d (by simp [hd]))
    simp only [isum, l1]
    have h1 : (c.w * g c + isum g l).natAbs ≤ (c.w * g c).natAbs + (isum g l).natAbs := Int.natAbs_add_le _ _
    have h2 : (c.w * g c).natAbs = c.w.natAbs * (g c).natAbs := Int.natAbs_mul _ _
    have h3 : c.w.natAbs * (g c).natAbs ≤ c.w.natAbs * B := Nat.mul_le_mul_left _ hc
    rw [Nat.add_mul]
    omega

/-- The centered lift modulo `Q` of `crt_center_mod_t`: the representative in `(-Q/2, Q/2]`. -/
def centered (Q x : Int) : Int := if 2 * (x % Q) ≤ Q then x % Q else x % Q - Q

theorem centered_of_small (Q x y c : Int) (hQ : 0 < Q) (h : x = y + Q * c) (hy : 2 * (y.natAbs : Int) < Q) :
    centered Q x = y := by
  have hx : x % Q = y % Q := by rw [h]; exact Int.add_mul_emod_self_left y Q c
  unfold centered
  rw [hx]
  rcases Int.lt_or_le y 0 with hneg | hpos
  · have hmod : y % Q = y + Q := by
      have h1 : (y + Q) % Q = y % Q := by simp
      have h2 : (y + Q) % Q = y + Q := Int.emod_eq_of_lt (by omega) (by omega)
      omega
    rw [hmod]
    have : ¬ (2 * (y + Q) ≤ Q) := by omega
    simp [this]
  · have hy' : y < Q := by omega
    rw [Int.emod_eq_of_lt hpos hy']
    have : 2 * y ≤ Q := by omega
    simp [this]

/-- The decryption theorem. The inputs satisfy `b_k + a_k s = m_k + t e_k + Q u_k` with every coordinate of
    `m_k + t e_k` at most `B`; the outputs are the weighted sums up to multiples of `Q` (they are computed
    modulo `Q`); `(sum_k |W_kj|) B < Q / 2`. Then the code's decryption of every coordinate is
    `sum_k W_kj m_k (mod t)`. -/
theorem gemm_decrypts {N : Nat} (C : Coords R N) (s : R) (t Q : Int) (hQ : 0 < Q) (B : Nat)
    (l : List (Col R)) (hrel : ∀ c ∈ l, c.b + c.a * s = c.m + (t : R) * c.e + (Q : R) * c.u)
    (hB : ∀ c ∈ l, ∀ i, (C.coord (c.m + (t : R) * c.e) i).natAbs ≤ B)
    (hfit : 2 * ((l1 l * B : Nat) : Int) < Q)
    (b' a' β α : R) (hb : b' = wsum Col.b l + (Q : R) * β) (ha : a' = wsum Col.a l + (Q : R) * α) (i : Fin N) :
    centered Q (C.coord (b' + a' * s) i) % t = isum (fun c => C.coord c.m i) l % t := by
  have hr := gemm_relation s (t : R) (Q : R) l hrel
  let v : Col R → R := fun c => c.m + (t : R) * c.e
  have hv : ∀ l' : List (Col R), wsum Col.m l' + (t : R) * wsum Col.e l' = wsum v l' := by
    intro l'
    induction l' with
    | nil => simp [wsum]; grind
    | cons c l' ih => simp only [wsum, v]; grind
  have hdec : b' + a' * s = wsum v l + (Q : R) * (wsum Col.u l + β + α * s) := by
    rw [hb, ha, ← hv]; grind
  have hcoord : C.coord (b' + a' * s) i
      = isum (fun c => C.coord (v c) i) l + Q * C.coord (wsum Col.u l + β + α * s) i := by
    rw [hdec, C.add, C.zmul, coord_wsum]
  have hsmall := isum_bound (fun c => C.coord (v c) i) B l (fun c hc => hB c hc i)
  have hcen : centered Q (C.coord (b' + a' * s) i) = isum (fun c => C.coord (v c) i) l :=
    centered_of_small Q _ _ _ hQ hcoord (by
      have : ((isum (fun c => C.coord (v c) i) l).natAbs : Int) ≤ ((l1 l * B : Nat) : Int) := by exact_mod_cast hsmall
      omega)
  rw [hcen]
  have hsplit : ∀ l' : List (Col R), isum (fun c => C.coord (v c) i) l'
      = isum (fun c => C.coord c.m i) l' + t * isum (fun c => C.coord c.e i) l' := by
    intro l'
    induction l' with
    | nil => simp [isum]
    | cons c l' ih =>
      simp only [isum, v, C.add, C.zmul] at ih ⊢
      rw [ih]
      grind
  rw [hsplit, Int.add_mul_emod_self_left]

/-! ## 3. Slots and the channel layout -/

/-- One output slot of the decoding: an integer-linear functional of the coordinate vector. `TMod::decode`
    computes `sum_w M[l][w] v[w] mod t` for slot `l`; the reduction modulo `t` is applied by the caller. -/
structure SlotFun (N : Nat) where
  f : (Fin N → Int) → Int
  add : ∀ u v, f (fun i => u i + v i) = f u + f v
  zmul : ∀ (z : Int) v, f (fun i => z * v i) = z * f v

/-- Reducing the coordinates modulo `t` first does not change a slot modulo `t`. -/
theorem slot_of_mod {N : Nat} (D : SlotFun N) (t : Int) (v : Fin N → Int) :
    D.f (fun i => v i % t) % t = D.f v % t := by
  have hsplit : (fun i => v i % t) = fun i => v i + (-t) * (v i / t) := by
    funext i; have := Int.emod_add_mul_ediv (v i) t; grind
  rw [hsplit, D.add, D.zmul]
  have : D.f v + -t * D.f (fun i => v i / t) = D.f v + t * (-(D.f fun i => v i / t)) := by grind
  rw [this, Int.add_mul_emod_self_left]

omit [Lean.Grind.CommRing R] in
theorem slot_isum {N : Nat} (D : SlotFun N) (g : Col R → Fin N → Int) :
    ∀ l : List (Col R), D.f (fun i => isum (fun c => g c i) l) = isum (fun c => D.f (g c)) l
  | [] => by
    have h := D.zmul 0 (fun _ => 0)
    simp at h
    simp [isum, h]
  | c :: l => by
    simp only [isum]
    rw [D.add, D.zmul, slot_isum D g l]

/-- Every slot of the decrypted output is `sum_k W_kj` times that slot of the inputs' messages, modulo `t`. -/
theorem slots_of_gemm {N : Nat} (C : Coords R N) (D : SlotFun N) (s : R) (t Q : Int) (hQ : 0 < Q) (B : Nat)
    (l : List (Col R)) (hrel : ∀ c ∈ l, c.b + c.a * s = c.m + (t : R) * c.e + (Q : R) * c.u)
    (hB : ∀ c ∈ l, ∀ i, (C.coord (c.m + (t : R) * c.e) i).natAbs ≤ B)
    (hfit : 2 * ((l1 l * B : Nat) : Int) < Q)
    (b' a' β α : R) (hb : b' = wsum Col.b l + (Q : R) * β) (ha : a' = wsum Col.a l + (Q : R) * α) :
    D.f (fun i => centered Q (C.coord (b' + a' * s) i) % t) % t
      = isum (fun c => D.f (fun i => C.coord c.m i)) l % t := by
  have hdec : (fun i => centered Q (C.coord (b' + a' * s) i) % t)
      = fun i => isum (fun c => C.coord c.m i) l % t := by
    funext i; exact gemm_decrypts C s t Q hQ B l hrel hB hfit b' a' β α hb ha i
  rw [hdec, slot_of_mod D t (fun i => isum (fun c => C.coord c.m i) l), slot_isum D (fun c i => C.coord c.m i) l]

omit [Lean.Grind.CommRing R] in
theorem isum_congr_mod (t : Int) (f g : Col R → Int) :
    ∀ l : List (Col R), (∀ c ∈ l, f c % t = g c % t) → isum f l % t = isum g l % t
  | [], _ => rfl
  | c :: l, h => by
    have hc := h c (by simp)
    have ih := isum_congr_mod t f g l (fun d hd => h d (by simp [hd]))
    simp only [isum]
    rw [Int.add_emod, Int.mul_emod, hc, ← Int.mul_emod, ih, ← Int.add_emod]

/-- The channel layout: if slot `tok` of input `k`'s message decodes to `X[tok][k]` modulo `t` (what
    `encode_channels` and `TMod::encode` give), the output's slot `tok` is `sum_k W_kj X[tok][k]` modulo `t`,
    the matrix product, for each output column `j` (the list holds column `j`'s weights). -/
theorem channel_layout_matmul {N : Nat} (C : Coords R N) (D : SlotFun N) (s : R) (t Q : Int) (hQ : 0 < Q)
    (B : Nat) (l : List (Col R)) (xcol : Col R → Int)
    (hrel : ∀ c ∈ l, c.b + c.a * s = c.m + (t : R) * c.e + (Q : R) * c.u)
    (hB : ∀ c ∈ l, ∀ i, (C.coord (c.m + (t : R) * c.e) i).natAbs ≤ B)
    (hfit : 2 * ((l1 l * B : Nat) : Int) < Q)
    (henc : ∀ c ∈ l, D.f (fun i => C.coord c.m i) % t = xcol c % t)
    (b' a' β α : R) (hb : b' = wsum Col.b l + (Q : R) * β) (ha : a' = wsum Col.a l + (Q : R) * α) :
    D.f (fun i => centered Q (C.coord (b' + a' * s) i) % t) % t = isum xcol l % t := by
  rw [slots_of_gemm C D s t Q hQ B l hrel hB hfit b' a' β α hb ha]
  exact isum_congr_mod t _ _ l henc

/-! ## 4. RNS and Montgomery words -/

theorem crt_two (q0 q1 x u v : Int) (hb : u * q0 + v * q1 = 1) (h0 : q0 ∣ x) (h1 : q1 ∣ x) : q0 * q1 ∣ x := by
  obtain ⟨a, ha⟩ := h0
  obtain ⟨b, hb'⟩ := h1
  refine ⟨u * b + v * a, ?_⟩
  have : x = x * (u * q0 + v * q1) := by rw [hb]; grind
  grind

def q0 : Int := 18014398506876929
def q1 : Int := 18014398492311553

theorem q0_q1_bezout : (-2573486735697631) * q0 + 2573486737778400 * q1 = 1 := by decide

/-- The two residue GEMMs determine the result modulo `Q = q_0 q_1`. -/
theorem residues_determine_mod_Q (x y : Int) (h0 : q0 ∣ x - y) (h1 : q1 ∣ x - y) : q0 * q1 ∣ x - y :=
  crt_two q0 q1 (x - y) _ _ q0_q1_bezout h0 h1

def lsum (ws cs : List Int) : Int := (ws.zip cs).foldr (fun p acc => p.1 * p.2 + acc) 0

/-- Weights times Montgomery words `M c_k` are `M` times the weighted sum. -/
theorem montgomery_words_commute (M : Int) : ∀ ws cs : List Int, lsum ws (cs.map (M * ·)) = M * lsum ws cs
  | [], _ => by simp [lsum]
  | _ :: _, [] => by simp [lsum]
  | w :: ws, c :: cs => by
    have ih := montgomery_words_commute M ws cs
    simp only [lsum, List.map, List.zip_cons_cons, List.foldr] at ih ⊢
    rw [ih]; grind

/-! ## 5. The kernel's arithmetic (`gemm_pt.comp`) -/

/-- Offset weights: `sum w c = sum (w + 128) c - 128 sum c`. -/
theorem offset_weights : ∀ ws cs : List Int,
    lsum ws cs = lsum (ws.map (· + 128)) cs - 128 * lsum (ws.map (fun _ => 1)) cs
  | [], _ => by simp [lsum]
  | _ :: _, [] => by simp [lsum]
  | w :: ws, c :: cs => by
    have ih := offset_weights ws cs
    simp only [lsum, List.map, List.zip_cons_cons, List.foldr] at ih ⊢
    grind

open Hfhss.RnsBconvBytes in
/-- A word below `2^56` times one weight byte is the sum of its seven byte products at their weights: the 7
    diagonals the kernel accumulates (one weight byte, so no cross diagonals as in `gemm_i8`). -/
theorem offset_byte_diagonals (c w : Nat) (hc : c < 2 ^ 56) :
    w * c = w * byte c 0 + 256 * (w * byte c 1) + 256 ^ 2 * (w * byte c 2) + 256 ^ 3 * (w * byte c 3)
      + 256 ^ 4 * (w * byte c 4) + 256 ^ 5 * (w * byte c 5) + 256 ^ 6 * (w * byte c 6) := by
  conv => lhs; rw [seven_bytes_recompose c hc]
  simp only [Nat.mul_add, Nat.mul_left_comm w]

/-- A diagonal over `steps` contraction steps, each a product of two bytes, stays below `2^32` for
    `steps <= 66,051`, so the saturating `v_dot4_u32_u8` accumulate never saturates between folds; the kernel
    folds every 65,536 steps. -/
theorem diagonal_fits_u32_until_fold (steps : Nat) (h : steps ≤ 66051) : steps * (255 * 255) < 2 ^ 32 := by
  have : steps * (255 * 255) ≤ 66051 * (255 * 255) := Nat.mul_le_mul_right _ h
  exact Nat.lt_of_le_of_lt this (by decide)

/-- 66,052 steps can saturate: a kernel without folds saturates past this. -/
theorem fold_bound_is_tight : ¬ (66052 * (255 * 255) < 2 ^ 32) := by omega

/-- The folded value `sum_u 256^u D_u` with every `D_u < 2^32` is below `2^64 p` for any prime `p > 2^20`, the
    input bound of one Montgomery reduction (`redc` needs `hi < p`). -/
theorem fold_fits_one_reduction (d0 d1 d2 d3 d4 d5 d6 p : Nat)
    (h0 : d0 < 2 ^ 32) (h1 : d1 < 2 ^ 32) (h2 : d2 < 2 ^ 32) (h3 : d3 < 2 ^ 32) (h4 : d4 < 2 ^ 32)
    (h5 : d5 < 2 ^ 32) (h6 : d6 < 2 ^ 32) (hp : 2 ^ 20 < p) :
    d0 + 256 * d1 + 256 ^ 2 * d2 + 256 ^ 3 * d3 + 256 ^ 4 * d4 + 256 ^ 5 * d5 + 256 ^ 6 * d6 < 2 ^ 64 * p := by
  have hlt : d0 + 256 * d1 + 256 ^ 2 * d2 + 256 ^ 3 * d3 + 256 ^ 4 * d4 + 256 ^ 5 * d5 + 256 ^ 6 * d6 < 2 ^ 84 := by
    simp only [Nat.reducePow] at *
    omega
  have : 2 ^ 84 ≤ 2 ^ 64 * p := by
    have : (2 : Nat) ^ 84 = 2 ^ 64 * 2 ^ 20 := by simp only [Nat.reducePow, Nat.reduceMul]
    rw [this]; exact Nat.mul_le_mul_left _ (Nat.le_of_lt hp)
  omega

/-- Montgomery restore: with `R Ri = 1 + p k`, the reduction's `X Ri` multiplied by `R^2` and reduced again
    (`montmul(res, 2^128 mod p)`) is `X` modulo `p`. -/
theorem montgomery_restore (X R Ri p k : Int) (h : R * Ri = 1 + p * k) :
    p ∣ X * Ri * (R * R) * Ri - X := by
  refine ⟨X * k * (2 + p * k), ?_⟩
  have : X * Ri * (R * R) * Ri = X * (R * Ri) * (R * Ri) := by grind
  rw [this, h]; grind

end Hfhss.C127CoeffGemm
