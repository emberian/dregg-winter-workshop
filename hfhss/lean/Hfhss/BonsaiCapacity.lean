import Std

/-!
# Fixed public linear channels have limited capacity

One input coordinate of a ternary projection touches `z` distinct output
positions originally holding zero trits with nonzero integer group scales.
Only these positions are varied. The other trits, scales and channel
coefficients are fixed. This is the decoded matrix of the two public parity channels.

For any choice of `t` channels, if `2^z > p^t`, two distinct subsets of the
zero positions have identical channel sums. Their difference is a legal
ternary replacement invisible to all these channels on every activation.
The argument establishes existence. It gives no efficient search method,
no claim about other checks (including the model digest or a changed
column norm), and no claim that two models produce different tokens.
-/
namespace Hfhss.BonsaiCapacity

private theorem pigeon {m n : Nat} (lt : n < m) (f : Fin m → Fin n) :
    ∃ a b, a ≠ b ∧ f a = f b := by
  apply Classical.byContradiction
  intro hn
  have distinct : ((List.finRange m).map f).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun {a b} ne eq => hn ⟨a,b,ne,eq⟩) (List.nodup_finRange m)
  have le := distinct.length_le_of_subset (l₂ := List.finRange n)
    (fun {x} _ => List.mem_finRange x)
  simp only [List.length_map, List.length_finRange] at le
  omega

/-- Little-endian radix expansion and its inverse, for both subset
selection bits and channel outputs. -/
private def pack {b : Nat} : (n : Nat) → (Fin n → Fin b) → Nat
  | 0, _ => 0
  | n+1, f => (f 0).val + b * pack n (fun i => f i.succ)

private def unpack {b : Nat} (hb : 0 < b) : (n : Nat) → Nat → (Fin n → Fin b)
  | 0, _ => Fin.elim0
  | n+1, a => Fin.cases ⟨a%b, Nat.mod_lt a hb⟩ (unpack hb n (a/b))

private theorem pack_lt {b : Nat} (n : Nat) (f : Fin n → Fin b) :
    pack n f < b^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    have h := Nat.mul_le_mul_left b (ih (fun i => f i.succ))
    rw [Nat.mul_succ] at h
    rw [pack, Nat.pow_succ, Nat.mul_comm (b^n)]
    have := (f 0).isLt
    omega

private theorem pack_unpack {b : Nat} (hb : 0 < b) (n a : Nat) (lt : a < b^n) :
    pack n (unpack hb n a) = a := by
  induction n generalizing a with
  | zero => simp [pack]; simp at lt; omega
  | succ n ih =>
    rw [Nat.pow_succ] at lt
    simp only [pack, unpack, Fin.cases_zero, Fin.cases_succ]
    rw [ih (a/b) ((Nat.div_lt_iff_lt_mul hb).mpr lt)]
    exact Nat.mod_add_div a b

private theorem unpack_pack {b : Nat} (hb : 0 < b) (n : Nat) (f : Fin n → Fin b) :
    unpack hb n (pack n f) = f := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    funext i
    cases i using Fin.cases with
    | zero =>
      simp only [pack, unpack, Fin.cases_zero, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (f 0).isLt]
    | succ i =>
      simp only [pack, unpack, Fin.cases_succ, Nat.add_mul_div_left _ _ hb,
        Nat.div_eq_of_lt (f 0).isLt, Nat.zero_add, ih]

/-- Any summary consisting of t field elements, with the same function
applied to every subset. Linearity enters only after this lemma. -/
theorem subset_collision {z t p : Nat} (hp : 0 < p) (lt : p^t < 2^z)
    (summary : (Fin z → Fin 2) → Fin t → Fin p) :
    ∃ u v, u ≠ v ∧ summary u = summary v := by
  let bits := fun a : Fin (2^z) => unpack (b := 2) (by decide) z a.val
  let code := fun a : Fin (2^z) =>
    (⟨pack t (summary (bits a)), pack_lt _ _⟩ : Fin (p^t))
  obtain ⟨a,b,ne,eq⟩ := pigeon lt code
  refine ⟨bits a, bits b, ?_, ?_⟩
  · intro same
    have h := congrArg (pack z) same
    unfold bits at h
    rw [pack_unpack _ _ _ a.isLt, pack_unpack _ _ _ b.isLt] at h
    exact ne (Fin.ext h)
  · have h := congrArg (unpack hp t) (congrArg Fin.val eq)
    simpa only [code, unpack_pack] using h

variable {z t p : Nat}

/-- `b` contains the fixed coefficients of one channel, restricted to the
chosen z positions. The physical indices need not be consecutive. -/
def score (b scale d : Fin z → Int) : Int :=
  ((List.finRange z).map (fun i => b i * (scale i * d i))).sum

private theorem score_sub (b scale u v : Fin z → Int) :
    score b scale (fun i => u i - v i) = score b scale u - score b scale v := by
  unfold score
  induction List.finRange z with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    simp only [Int.mul_sub]
    omega

private def residue (hp : 0 < p) (x : Int) : Fin p :=
  ⟨(x % (p : Int)).toNat, by
    have := Int.emod_lt_of_pos x (show 0 < (p : Int) by omega)
    omega⟩

private theorem residue_eq (hp : 0 < p) (x y : Int) (h : residue hp x = residue hp y) :
    (p : Int) ∣ x - y := by
  apply Int.dvd_of_emod_eq_zero
  rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero]
  have heq := congrArg Fin.val h
  simp only [residue] at heq
  have hn : (p : Int) ≠ 0 := by omega
  have := Int.emod_nonneg x hn
  have := Int.emod_nonneg y hn
  omega

/-- All other contributions to the original channel value are collected
in `base`. The modified axis contributes an extra `x * score`, where x
can differ on every activation yet all t public checks remain unchanged. -/
def Invisible (p : Nat) (b : Fin t → Fin z → Int) (scale d : Fin z → Int) : Prop :=
  ∀ (c : Fin t) (x base : Int),
    (base + x * score (b c) scale d) % (p : Int) = base % (p : Int)

def Substitution (p : Nat) (scale d : Fin z → Int) : Prop :=
  (∀ i, d i = -1 ∨ d i = 0 ∨ d i = 1) ∧
  ∃ i, ¬(p : Int) ∣ scale i * d i

private def liftBit (u : Fin z → Fin 2) (i : Fin z) : Int := (u i).val

theorem fixed_channels (hp : 0 < p) (lt : p^t < 2^z) (b : Fin t → Fin z → Int)
    (scale : Fin z → Int) (nonzero : ∀ i, ¬(p : Int) ∣ scale i) :
    ∃ d, Substitution p scale d ∧ Invisible p b scale d := by
  let summary := fun (u : Fin z → Fin 2) (c : Fin t) =>
    residue hp (score (b c) scale (liftBit u))
  obtain ⟨u,v,diff,same⟩ := subset_collision hp lt summary
  let d := fun i => liftBit u i - liftBit v i
  have small : ∀ i, d i = -1 ∨ d i = 0 ∨ d i = 1 := by
    intro i
    unfold d liftBit
    omega
  refine ⟨d, ⟨small, ?_⟩, ?_⟩
  · apply Classical.byContradiction
    intro hn
    apply diff
    funext i
    have hz : d i = 0 := by
      rcases small i with neg | zero | pos
      · exact False.elim (hn ⟨i, by simpa [neg, Int.mul_neg, Int.dvd_neg] using nonzero i⟩)
      · exact zero
      · exact False.elim (hn ⟨i, by simpa [pos] using nonzero i⟩)
    apply Fin.ext
    unfold d liftBit at hz
    omega
  · intro c x base
    have heq := congrFun same c
    unfold summary at heq
    have h : (p : Int) ∣ score (b c) scale d := by
      rw [show score (b c) scale d = _ from score_sub (b c) scale (liftBit u) (liftBit v)]
      exact residue_eq hp _ _ heq
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, show base + x * score (b c) scale d - base =
      x * score (b c) scale d by omega]
    exact Int.emod_eq_zero_of_dvd (Int.dvd_mul_of_dvd_right h)

def M31 : Nat := 2147483647

/-- The rougher bound `p ≤ 2^31` suffices. It avoids exponentiating a
31-bit base by the model width inside the kernel. -/
theorem m31_width (few : 31*t < z) : M31^t < 2^z := by
  have le := Nat.pow_le_pow_left (show M31 ≤ 2^31 by decide) t
  rw [← Nat.pow_mul] at le
  exact Nat.lt_of_le_of_lt le (Nat.pow_lt_pow_right (by decide) few)

theorem minimum_channels (b : Fin t → Fin z → Int)
    (scale : Fin z → Int) (hs : ∀ i, 0 < scale i ∧ scale i ≤ 127)
    (detects : ∀ d, Substitution M31 scale d → ¬Invisible M31 b scale d) :
    z ≤ 31*t := by
  apply Nat.le_of_not_gt
  intro few
  have nz : ∀ i, ¬(M31 : Int) ∣ scale i := by
    intro i hi
    rw [Int.ofNat_dvd_left] at hi
    have h := hs i
    have := Nat.le_of_dvd (show 0 < (scale i).natAbs by omega) hi
    unfold M31 at this
    omega
  obtain ⟨d,valid,non⟩ := fixed_channels (by decide) (m31_width few) b scale nz
  exact detects d valid non

/-- Model-specific counts are inputs from the GGUF scan. The lower bounds
are necessary, never a claim that attaining them is sufficient. -/
theorem matrix255 (b : Fin t → Fin 1649 → Int)
    (scale : Fin 1649 → Int) (hs : ∀ i, 0 < scale i ∧ scale i ≤ 127)
    (detects : ∀ d, Substitution M31 scale d → ¬Invisible M31 b scale d) :
    54 ≤ t := by
  have := minimum_channels b scale hs detects
  omega

theorem matrix254 (b : Fin t → Fin 11581 → Int)
    (scale : Fin 11581 → Int) (hs : ∀ i, 0 < scale i ∧ scale i ≤ 127)
    (detects : ∀ d, Substitution M31 scale d → ¬Invisible M31 b scale d) :
    374 ≤ t := by
  have := minimum_channels b scale hs detects
  omega

/-- The width obstruction can actually be attained for one coordinate.
The identity channel sees any changed scaled trit when x = 1. -/
example (scale d : Fin 1 → Int) (legal : Substitution M31 scale d) :
    ¬ Invisible M31 (t := 1) (fun _ _ => 1) scale d := by
  intro passes
  obtain ⟨i, nonzero⟩ := legal.2
  have eq : i = (0 : Fin 1) := Fin.ext (by omega)
  rw [eq] at nonzero
  have h := passes 0 1 0
  apply nonzero
  apply Int.dvd_of_emod_eq_zero
  simpa [score, show List.finRange 1 = [0] by decide] using h

/-- A nonempty small instance with both constant and first-moment
channels illustrates the sum cancellation independently of counting. -/
example : Substitution M31 (z := 4) (fun _ => 1)
    (fun i => if i.val = 0 ∨ i.val = 3 then 1 else -1) ∧
    Invisible M31 (z := 4) (t := 2) (fun c i => if c.val = 0 then 1 else (i.val : Int))
      (fun _ => 1) (fun i => if i.val = 0 ∨ i.val = 3 then 1 else -1) := by
  constructor
  · exact ⟨by decide, 0, by decide⟩
  · intro c x base
    have h : ∀ a : Fin 2, score (z := 4) (fun i => if a.val = 0 then 1 else (i.val : Int))
        (fun _ => 1) (fun i => if i.val = 0 ∨ i.val = 3 then 1 else -1) = 0 := by decide
    rw [h c, Int.mul_zero, Int.add_zero]

/-- Full intersection of the forward views XW and backward views WB.
Coordinates of an edit are restricted to z distinct legal zero sites,
indexed by row and col. Each element of XΔ and ΔB is a linear form over
those sites. The caller checks the integer lift and disjoint site layout.
The existence quantifier is *inside* X and B, so no claim about a
substitution fixed before unknown probes follows. -/
theorem joint_views {k n r : Nat}
    (row : Fin z → Fin k) (col : Fin z → Fin n)
    (scale : Fin z → Int) (hs : ∀ i, 0 < scale i ∧ scale i ≤ 127)
    (X : Fin r → Fin k → Int) (B : Fin n → Fin t → Int)
    (few : 31 * (r*n + k*t) < z) :
    ∃ d, Substitution M31 scale d ∧
      (∀ a j, score (fun l => if col l = j then X a (row l) else 0) scale d % M31 = 0) ∧
      (∀ i c, score (fun l => if row l = i then B (col l) c else 0) scale d % M31 = 0) := by
  let fwd (u : Fin (r*n)) (l : Fin z) : Int :=
    if h : u.val / n < r ∧ u.val % n < n then
      if (col l).val = u.val % n then X ⟨u.val / n,h.1⟩ (row l) else 0
    else 0
  let back (u : Fin (k*t)) (l : Fin z) : Int :=
    if h : u.val / t < k ∧ u.val % t < t then
      if (row l).val = u.val / t then B (col l) ⟨u.val % t,h.2⟩ else 0
    else 0
  let b : Fin (r*n + k*t) → Fin z → Int :=
    Fin.addCases (motive := fun _ => Fin z → Int) fwd back
  have nz : ∀ i, ¬(M31 : Int) ∣ scale i := by
    intro i hi
    rw [Int.ofNat_dvd_left] at hi
    have h := hs i
    have := Nat.le_of_dvd (show 0 < (scale i).natAbs by omega) hi
    unfold M31 at this
    omega
  obtain ⟨d,valid,hide⟩ := fixed_channels (by decide) (m31_width few) b scale nz
  have zero (q : Fin (r*n+k*t)) : score (b q) scale d % M31 = 0 := by
    simpa using hide q 1 0
  have index {m n : Nat} (a : Fin m) (j : Fin n) :
      ∃ u : Fin (m*n), u.val / n = a.val ∧ u.val % n = j.val := by
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
    have lt := Nat.mul_le_mul_right n a.isLt
    rw [Nat.succ_mul] at lt
    refine ⟨⟨j.val + n * a.val, by rw [Nat.mul_comm n]; omega⟩, ?_, ?_⟩
    · simp [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt j.isLt]
    · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
  refine ⟨d,valid,?_,?_⟩
  · intro a j
    obtain ⟨u,hu,hv⟩ := index a j
    simpa [b,Fin.addCases_left,fwd,hu,hv,a.isLt,j.isLt,Fin.ext_iff] using
      zero (Fin.castAdd (k*t) u)
  · intro i c
    obtain ⟨u,hu,hv⟩ := index i c
    simpa [b,Fin.addCases_right,back,hu,hv,i.isLt,c.isLt,Fin.ext_iff] using
      zero (Fin.natAdd (r*n) u)

theorem widest_row (b : Fin t → Fin 12032 → Int)
    (scale : Fin 12032 → Int) (hs : ∀ i, 0 < scale i ∧ scale i ≤ 127)
    (detects : ∀ d, Substitution M31 scale d → ¬Invisible M31 b scale d) :
    389 ≤ t := by
  have := minimum_channels b scale hs detects
  omega

#print axioms joint_views
#print axioms widest_row

#print axioms subset_collision
#print axioms fixed_channels
#print axioms minimum_channels
#print axioms matrix255
#print axioms matrix254
end Hfhss.BonsaiCapacity
