import Dsig.Ir.IntReflect

/-! # Limb polynomials over `ℤ` and carry chains

Integers are little-endian lists of limbs in base `B`: `lval B [a₀, a₁, …] = a₀ + B·a₁ + …`.
Limbs are not required to be reduced, so `ladd`, `lscale`, `lmul` (pointwise sum, scalar
multiple, convolution) are exact on values with no carrying. `chunks g` regroups limbs `g` at a
time (base `B^g`). `Bd c` bounds every limb by `c`, and the bound of a combination is computed
from the bounds of its parts.
-/

namespace Dsig.Emit.P256

set_option autoImplicit false

/-! ## Values -/

def lval (B : Int) : List Int → Int
  | [] => 0
  | a :: as => a + B * lval B as

def ladd : List Int → List Int → List Int
  | [], bs => bs
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a + b) :: ladd as bs

def lscale (s : Int) (xs : List Int) : List Int := xs.map (s * ·)

def lmul : List Int → List Int → List Int
  | [], _ => []
  | a :: as, bs => ladd (lscale a bs) (0 :: lmul as bs)

theorem lval_ladd (B : Int) : ∀ as bs, lval B (ladd as bs) = lval B as + lval B bs
  | [], bs => by simp [ladd, lval]
  | a :: as, [] => by simp [ladd, lval]
  | a :: as, b :: bs => by
    simp only [ladd, lval, lval_ladd B as bs]; grind

theorem lval_lscale (B s : Int) : ∀ xs, lval B (lscale s xs) = s * lval B xs
  | [] => by simp [lscale, lval]
  | x :: xs => by
    have ih := lval_lscale B s xs
    simp only [lscale, List.map_cons, lval] at ih ⊢
    rw [ih]; grind

theorem lval_lmul (B : Int) : ∀ as bs, lval B (lmul as bs) = lval B as * lval B bs
  | [], bs => by simp [lmul, lval]
  | a :: as, bs => by
    simp only [lmul, lval_ladd, lval_lscale, lval, lval_lmul B as bs]; grind

theorem lval_append (B : Int) : ∀ as bs, lval B (as ++ bs) = lval B as + B ^ as.length * lval B bs
  | [], bs => by simp [lval]
  | a :: as, bs => by
    simp only [List.cons_append, lval, lval_append B as bs, List.length_cons, Int.pow_succ]; grind

theorem lval_replicate_zero (B : Int) : ∀ n, lval B (List.replicate n 0) = 0
  | 0 => rfl
  | n + 1 => by simp [List.replicate_succ, lval, lval_replicate_zero B n]

/-- Pad with zero limbs up to length `n`. -/
def lpad {α : Type} (z : α) (n : Nat) (xs : List α) : List α := xs ++ List.replicate (n - xs.length) z

theorem lval_lpad (B : Int) (n : Nat) (xs : List Int) : lval B (lpad 0 n xs) = lval B xs := by
  simp [lpad, lval_append, lval_replicate_zero]

theorem length_lpad {α : Type} (z : α) (n : Nat) (xs : List α) : (lpad z n xs).length = max n xs.length := by
  simp [lpad]; omega

theorem lval_take_drop (B : Int) : ∀ (g : Nat) (xs : List Int),
    lval B xs = lval B (xs.take g) + B ^ g * lval B (xs.drop g)
  | 0, xs => by simp [lval]
  | g + 1, [] => by simp [lval]
  | g + 1, a :: as => by
    simp only [List.take_succ_cons, List.drop_succ_cons, lval]
    rw [lval_take_drop B g as, Int.pow_succ]; grind

/-! ## Uniform coefficient bounds -/

/-- Every limb is in `[0, c]`. -/
def Bd (c : Int) (xs : List Int) : Prop := ∀ x ∈ xs, 0 ≤ x ∧ x ≤ c

theorem Bd.tail {c a : Int} {as : List Int} (h : Bd c (a :: as)) : Bd c as :=
  fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem Bd.mono {c c' : Int} {xs : List Int} (h : Bd c xs) (hc : c ≤ c') : Bd c' xs :=
  fun y hy => ⟨(h y hy).1, Int.le_trans (h y hy).2 hc⟩

/-- `1 + B + … + B^(n-1)`. -/
def rep (B : Int) : Nat → Int
  | 0 => 0
  | n + 1 => 1 + B * rep B n

theorem rep_nonneg {B : Int} (hB : 0 ≤ B) : ∀ n, 0 ≤ rep B n
  | 0 => Int.le_refl _
  | n + 1 => by
    have := Int.mul_nonneg hB (rep_nonneg hB n)
    simp only [rep]; omega

theorem rep_mono {B : Int} (hB : 0 ≤ B) : ∀ {m n : Nat}, m ≤ n → rep B m ≤ rep B n
  | 0, _, _ => rep_nonneg hB _
  | m + 1, 0, h => absurd h (by omega)
  | m + 1, n + 1, h => by
    have := Int.mul_le_mul_of_nonneg_left (rep_mono hB (show m ≤ n by omega)) hB
    simp only [rep]; omega

theorem lval_bd {B c : Int} (hB : 0 ≤ B) : ∀ xs : List Int, Bd c xs →
    0 ≤ lval B xs ∧ lval B xs ≤ c * rep B xs.length
  | [], _ => by simp [lval, rep]
  | x :: xs, h => by
    have hx := h x List.mem_cons_self
    have ih := lval_bd hB xs h.tail
    have h1 := Int.mul_nonneg hB ih.1
    have h2 := Int.mul_le_mul_of_nonneg_left ih.2 hB
    simp only [lval, List.length_cons, rep]
    have e : c * (1 + B * rep B xs.length) = c + B * (c * rep B xs.length) := by grind
    rw [e]; omega

theorem lval_lt_pow {B : Int} (hB : 0 ≤ B) : ∀ xs : List Int, (∀ x ∈ xs, 0 ≤ x ∧ x < B) →
    0 ≤ lval B xs ∧ lval B xs < B ^ xs.length
  | [], _ => by simp [lval]
  | x :: xs, h => by
    have hx := h x List.mem_cons_self
    have ih := lval_lt_pow hB xs fun y hy => h y (List.mem_cons_of_mem _ hy)
    have h1 := Int.mul_nonneg hB ih.1
    have h2 : B * (lval B xs + 1) ≤ B * B ^ xs.length := Int.mul_le_mul_of_nonneg_left (by omega) hB
    simp only [lval, List.length_cons, Int.pow_succ]
    have e : B * (lval B xs + 1) = B * lval B xs + B := by grind
    rw [Int.mul_comm (B ^ xs.length) B]
    omega

theorem ladd_bd {ca cb : Int} (h0a : 0 ≤ ca) (h0b : 0 ≤ cb) :
    ∀ {as bs : List Int}, Bd ca as → Bd cb bs → Bd (ca + cb) (ladd as bs)
  | [], bs, _, hb => fun x hx => by have := hb x hx; omega
  | a :: as, [], ha, _ => fun x hx => by have := ha x hx; omega
  | a :: as, b :: bs, ha, hb => by
    intro x hx
    simp only [ladd, List.mem_cons] at hx
    rcases hx with rfl | hx
    · have := ha _ List.mem_cons_self
      have := hb _ List.mem_cons_self
      omega
    · exact ladd_bd h0a h0b ha.tail hb.tail x hx

theorem lscale_bd {s s' c : Int} (hs0 : 0 ≤ s) (hs : s ≤ s') {xs : List Int} (h : Bd c xs) :
    Bd (s' * c) (lscale s xs) := by
  intro x hx
  simp only [lscale, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hy' := h y hy
  exact ⟨Int.mul_nonneg hs0 hy'.1, Int.mul_le_mul hs hy'.2 hy'.1 (by omega)⟩

theorem lmul_bd {ca cb : Int} (h0a : 0 ≤ ca) (h0b : 0 ≤ cb) :
    ∀ {as bs : List Int}, Bd ca as → Bd cb bs → Bd (as.length * (ca * cb)) (lmul as bs)
  | [], _, _, _ => by simp [lmul, Bd]
  | a :: as, bs, ha, hb => by
    have hab : 0 ≤ ca * cb := Int.mul_nonneg h0a h0b
    have ha0 := ha _ List.mem_cons_self
    have h1 := lscale_bd ha0.1 ha0.2 hb
    have ih := lmul_bd h0a h0b ha.tail hb
    have hl : (0 : Int) ≤ (as.length : Int) * (ca * cb) := Int.mul_nonneg (Int.natCast_nonneg _) hab
    have h2 : Bd (as.length * (ca * cb)) (0 :: lmul as bs) := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨Int.le_refl _, hl⟩
      · exact ih y hy
    have h3 := ladd_bd hab hl h1 h2
    have e : ((a :: as).length : Int) * (ca * cb) = ca * cb + as.length * (ca * cb) := by
      simp only [List.length_cons, Int.natCast_add, Int.natCast_one]; grind
    rw [e]; exact h3

theorem length_ladd : ∀ as bs : List Int, (ladd as bs).length = max as.length bs.length
  | [], bs => by simp [ladd]
  | a :: as, [] => by simp [ladd]
  | a :: as, b :: bs => by simp [ladd, length_ladd as bs]

theorem length_lmul_le : ∀ as bs : List Int, (lmul as bs).length ≤ as.length + bs.length
  | [], _ => by simp [lmul]
  | a :: as, bs => by
    have := length_lmul_le as bs
    simp only [lmul, length_ladd, lscale, List.length_map, List.length_cons]
    omega

/-! ## Regrouping -/

/-- Consecutive blocks of `g` elements (the last may be shorter); `f` is fuel, `xs.length ≤ f`. -/
def chunks {α : Type} (g : Nat) : Nat → List α → List (List α)
  | 0, _ => []
  | f + 1, xs => if xs.isEmpty then [] else xs.take g :: chunks g f (xs.drop g)

theorem chunks_map {α β : Type} (h : α → β) (g : Nat) : ∀ (f : Nat) (xs : List α),
    chunks g f (xs.map h) = (chunks g f xs).map (List.map h)
  | 0, _ => rfl
  | f + 1, xs => by
    simp only [chunks, List.isEmpty_map]
    split
    · rfl
    · rw [List.map_cons, List.map_take, ← List.map_drop, chunks_map h g f]

theorem chunks_length_congr {α β : Type} (g : Nat) : ∀ (f : Nat) (xs : List α) (ys : List β),
    xs.length = ys.length → (chunks g f xs).length = (chunks g f ys).length
  | 0, _, _, _ => rfl
  | f + 1, xs, ys, h => by
    have he : xs.isEmpty = ys.isEmpty := by
      cases xs <;> cases ys <;> simp_all
    simp only [chunks, he]
    split
    · rfl
    · simp [chunks_length_congr g f (xs.drop g) (ys.drop g) (by simp [h])]

theorem mem_chunks {α : Type} (g : Nat) : ∀ (f : Nat) (xs : List α), ∀ ch ∈ chunks g f xs,
    ch.length ≤ g ∧ ∀ x ∈ ch, x ∈ xs
  | 0, _, ch, h => by simp [chunks] at h
  | f + 1, xs, ch, h => by
    simp only [chunks] at h
    split at h
    · simp at h
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨List.length_take_le _ _, fun x hx => List.mem_of_mem_take hx⟩
      · obtain ⟨h1, h2⟩ := mem_chunks g f _ ch h
        exact ⟨h1, fun x hx => List.mem_of_mem_drop (h2 x hx)⟩

theorem lval_chunks (B : Int) (g : Nat) (hg : 0 < g) : ∀ (f : Nat) (xs : List Int), xs.length ≤ f →
    lval (B ^ g) ((chunks g f xs).map (lval B)) = lval B xs
  | 0, xs, h => by
    have : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst this; rfl
  | f + 1, xs, h => by
    simp only [chunks]
    split
    · rename_i he
      have : xs = [] := List.isEmpty_iff.mp he
      subst this; rfl
    · rename_i he
      have hne : xs ≠ [] := fun e => he (List.isEmpty_iff.mpr e)
      have hpos : 0 < xs.length := List.length_pos_iff.mpr hne
      simp only [List.map_cons, lval]
      rw [lval_chunks B g hg f (xs.drop g) (by simp; omega), ← lval_take_drop]

/-- Every regrouped limb of a `c`-bounded list is in `[0, c · rep B g]`. -/
theorem chunks_bd {B c : Int} (hB : 0 ≤ B) (hc : 0 ≤ c) (g f : Nat) {xs : List Int} (h : Bd c xs) :
    Bd (c * rep B g) ((chunks g f xs).map (lval B)) := by
  intro v hv
  obtain ⟨ch, hch, rfl⟩ := List.mem_map.mp hv
  obtain ⟨hlen, hsub⟩ := mem_chunks g f xs ch hch
  have hb := lval_bd hB ch fun x hx => h x (hsub x hx)
  exact ⟨hb.1, Int.le_trans hb.2 (Int.mul_le_mul_of_nonneg_left (rep_mono hB hlen) hc)⟩

end Dsig.Emit.P256
