import Hfhss.DarkPouw

/-! Exact head selection from an authenticated signed high part.
    The adversary chooses a candidate, coarse row and possibly wrong decision
    before the private probes. The check binds integer arithmetic. The final
    per-column score conversion is assumed order preserving on this domain. -/

namespace Hfhss.BonsaiReadout
open Hfhss.DarkPouw

abbrev P : Nat := 2147483647

private def trial (start : Nat) : Nat → Bool
  | 0 => P % start != 0
  | n+1 => trial start n && trial (start+2^n) n

private theorem trial_spec (n start : Nat) (pass : trial start n = true)
    (d : Nat) (lo : start ≤ d) (hi : d < start + 2^n) : P % d ≠ 0 := by
  induction n generalizing start with
  | zero =>
    have he : d = start := by simp at hi; omega
    subst d
    simpa [trial] using pass
  | succ n ih =>
    simp only [trial, Bool.and_eq_true] at pass
    rw [Nat.pow_succ] at hi
    by_cases h : d < start + 2 ^ n
    · exact ih start pass.1 lo h
    · exact ih _ pass.2 (by omega) (by omega)

set_option maxHeartbeats 4000000 in
private theorem small : trial 2 16 = true := by decide +kernel

theorem prime : IsPrime P := by
  refine ⟨by decide, ?_⟩
  intro d h hd hzero
  by_cases hsmall : d < 2 + 2^16
  · exact trial_spec 16 2 small d h hsmall hzero
  obtain ⟨e, he⟩ := Nat.dvd_of_mod_eq_zero hzero
  have he2 : 2 ≤ e := by
    by_cases hz : e = 0
    · simp [hz, P] at he
    by_cases ho : e = 1
    · rw [ho, Nat.mul_one] at he; omega
    omega
  have he3 : e < 2 + 2^16 := by
    apply Classical.byContradiction
    intro hf
    have hx := Nat.mul_le_mul (Nat.le_of_not_gt hsmall) (Nat.le_of_not_gt hf)
    rw [← he] at hx
    exact (by decide : ¬ (2+2^16)*(2+2^16) ≤ P) hx
  exact trial_spec 16 2 small e he2 he3 (Nat.mod_eq_zero_of_dvd ⟨d,by rw [he, Nat.mul_comm]⟩)

abbrev F := Fin P

def residue (x : Int) : F :=
  ⟨(x % P).toNat, by
    have := Int.emod_lt_of_pos x (by decide : (0:Int) < P)
    have hp : 0 < P := by decide
    omega⟩

theorem val_residue (x : Int) : ((residue x).val : Int) = x % P :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (P : Int) ≠ 0))

theorem radd (x y : Int) : residue (x+y) = residue x + residue y := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [val_residue, Fin.val_add, Int.natCast_emod, Int.natCast_add, val_residue, val_residue]
  exact Int.add_emod _ _ _

theorem rmul (x y : Int) : residue (x*y) = residue x * residue y := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [val_residue, Fin.val_mul, Int.natCast_emod, Int.natCast_mul, val_residue, val_residue]
  exact Int.mul_emod _ _ _

theorem rsum (k : Nat) (f : Fin k → Int) :
    residue (ringSum k f) = ringSum k (fun i => residue (f i)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ringSum_succ, ringSum_succ, radd, ih]

def bounded (a : Int) := -83230720 ≤ a ∧ a ≤ 83230720

theorem unique {x y : Int} (hx : bounded x) (hy : bounded y)
    (e : residue x = residue y) : x = y := by
  have q := val_residue x
  rw [e, val_residue] at q
  unfold bounded at *
  simp only [P] at q
  omega

theorem component (x w : Int) :
    x*w ≤ 4 * (x/4*w) + 3 * max w 0 := by
  have hd : x = 4 * (x/4) + x%4 := by omega
  have hr : (x%4) * w ≤ 3 * max w 0 := by
    by_cases hw : 0 ≤ w
    · rw [show max w 0 = w by omega]
      exact Int.mul_le_mul_of_nonneg_right (by omega) hw
    · rw [show max w 0 = 0 by omega]
      have h := Int.mul_le_mul_of_nonpos_right (show 0 ≤ x%4 by omega) (show w ≤ 0 by omega)
      omega
  calc
    x*w = (4*(x/4)+x%4)*w := congrArg (· * w) hd
    _ ≤ _ := by rw [Int.add_mul,Int.mul_assoc]; omega

def dot {k : Nat} (x w : Fin k → Int) : Int := ringSum k (fun i => x i * w i)

def positive {k : Nat} (w : Fin k → Int) : Int := ringSum k (fun i => max (w i) 0)

def high {k : Nat} (x : Fin k → Int) := fun i => x i / 4

theorem estimate {k : Nat} (x w : Fin k → Int) :
    dot x w ≤ 4 * dot (high x) w + 3 * positive w := by
  induction k with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    have h := ih (fun i => x ⟨i.val+1, Nat.succ_lt_succ i.isLt⟩) (fun i => w ⟨i.val+1, Nat.succ_lt_succ i.isLt⟩)
    have g := component (x ⟨0,Nat.zero_lt_succ k⟩) (w ⟨0,Nat.zero_lt_succ k⟩)
    simp only [dot, high, positive, ringSum_succ] at *
    omega


theorem coarse_mag {k : Nat} (x w : Fin k → Int)
    (hx : ∀ i, -511 ≤ x i ∧ x i ≤ 511) (hw : ∀ i, -127 ≤ w i ∧ w i ≤ 127) :
    -16256 * (k : Int) ≤ dot (high x) w ∧ dot (high x) w ≤ 16256 * (k : Int) := by
  induction k with
  | zero => exact ⟨Int.le_refl 0,Int.le_refl 0⟩
  | succ k ih =>
    let i : Fin (k+1) := ⟨0,Nat.zero_lt_succ k⟩
    let f : Fin k → Fin (k+1) := fun j => ⟨j.val+1,Nat.succ_lt_succ j.isLt⟩
    have h := ih (fun j => x (f j)) (fun j => w (f j)) (fun j => hx (f j)) (fun j => hw (f j))
    have lb : -128 ≤ x i / 4 := by have := hx i; omega
    have ub : x i / 4 ≤ 128 := by have := hx i; omega
    have hb : -16256 ≤ x i / 4 * w i ∧ x i / 4 * w i ≤ 16256 := by
      have := hw i
      by_cases hw' : 0 ≤ w i
      · have h1 := Int.mul_le_mul_of_nonneg_right lb hw'
        have h2 := Int.mul_le_mul_of_nonneg_right ub hw'
        omega
      · have h1 := Int.mul_le_mul_of_nonpos_right lb (by omega : w i ≤ 0)
        have h2 := Int.mul_le_mul_of_nonpos_right ub (by omega : w i ≤ 0)
        omega
    simp only [dot, high, ringSum_succ, i, f] at h hb ⊢
    omega

def Ahead {n : Nat} (j c : Fin n) (u v : Int) := v < u ∨ (v = u ∧ j.val < c.val)

def Greedy {n : Nat} (s : Fin n → Int) (c : Fin n) := ∀ j, ¬ Ahead j c (s j) (s c)

-- A checker receives c. It recomputes s(c) and all challengers whose
-- certified upper score can beat c, including ties with earlier IDs.
def Refined {n : Nat} (s u : Fin n → Int) (c : Fin n) :=
  ∀ j, Ahead j c (u j) (s c) → ¬ Ahead j c (s j) (s c)

theorem sound {n : Nat} (s u : Fin n → Int) (c : Fin n) (hu : ∀ j, s j ≤ u j) :
    Refined s u c ↔ Greedy s c := by
  constructor
  · intro h j bad
    apply h j _ bad
    have := hu j
    unfold Ahead at *
    omega
  · exact fun h j _ => h j


variable {m n k : Nat}

-- k is the inner dimension, n the vocabulary, m a whole batch of draws.
def A (x : Fin m → Fin k → Int) : Hfhss.DarkPouw.Mat F m k :=
  fun i j => residue (high (x i) j)

def B (w : Fin n → Fin k → Int) : Hfhss.DarkPouw.Mat F k n :=
  fun i j => residue (w j i)

def C (z : Fin m → Fin n → Int) : Hfhss.DarkPouw.Mat F m n :=
  fun i j => residue (z i j)

theorem image (x : Fin m → Fin k → Int) (w : Fin n → Fin k → Int) (i : Fin m) (j : Fin n) :
    (A x * B w) i j = residue (dot (high (x i)) (w j)) := by
  change ringSum k (fun l => residue (high (x i) l) * residue (w j l)) = _
  rw [dot, rsum]
  exact ringSum_congr (fun l => (rmul _ _).symm)

-- Encoding a finite score by its order rank makes ties literal equality.
-- This is a boundary hypothesis on each implementation of dequantization.
def scores (x : Fin m → Fin k → Int) (w : Fin n → Fin k → Int)
    (cast : Fin m → Fin n → Int → Int) (i : Fin m) (j : Fin n) :=
  cast i j (dot (x i) (w j))

def bounds (w : Fin n → Fin k → Int) (cast : Fin m → Fin n → Int → Int)
    (z : Fin m → Fin n → Int) (i : Fin m) (j : Fin n) :=
  cast i j (4*z i j + 3*positive (w j))

def Auth (x : Fin m → Fin k → Int) (w : Fin n → Fin k → Int) (z : Fin m → Fin n → Int) :=
  freivaldsAccept (A x) (B w) (C z)

/-- One simultaneous claim for any positive-size Bonsai batch. If the
    range and contender checks pass but even one selected token is wrong,
    at most 1/P^5 of the ordered five-probe tuples authenticate this
    response. There is no factor for head width, draws or contender count.
    Restricting k avoids aliasing. x,w,cast and z are fixed before probes. -/
theorem collision_bound
    (x : Fin m → Fin k → Int) (w : Fin n → Fin k → Int)
    (cast : Fin m → Fin n → Int → Int) (z : Fin m → Fin n → Int)
    (c : Fin m → Fin n)
    (hk : k ≤ 5120)
    (hx : ∀ i a, -511 ≤ x i a ∧ x i a ≤ 511)
    (hw : ∀ j a, -127 ≤ w j a ∧ w j a ≤ 127)
    (range : ∀ i j, bounded (z i j))
    (consistent : (∀ i j, z i j = dot (high (x i)) (w j)) → ∀ i, Greedy (scores x w cast i) (c i))
    (wrong : ∃ i, ¬Greedy (scores x w cast i) (c i)) :
    tupleCount P n 5 (allProbes (Auth x w z) 5) * P^5 ≤ P^(n*5) := by
  obtain ⟨i,hi⟩ := wrong
  have ne : ∃ a j, (C z) a j ≠ (A x * B w) a j := by
    apply Classical.byContradiction
    intro no
    apply hi
    apply consistent _ i
    intro a j
    have e : C z a j = (A x * B w) a j :=
      Classical.byContradiction (fun h => no ⟨a,j,h⟩)
    rw [image] at e
    have lim : bounded (dot (high (x a)) (w j)) := by
      have := coarse_mag (x a) (w j) (hx a) (hw j)
      unfold bounded
      omega
    exact unique (range a j) lim e
  exact tupleCount_allProbes_le P n _ (freivalds_count_mul_le prime (A x) (B w) (C z) ne) 5


def negative (w : Fin k → Int) := ringSum k (fun i => min (w i) 0)

theorem underestimate (x w : Fin k → Int) :
    4 * dot (high x) w + 3 * negative w ≤ dot x w := by
  induction k with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    let f : Fin k → Fin (k+1) := fun j => ⟨j.val+1,Nat.succ_lt_succ j.isLt⟩
    let i : Fin (k+1) := ⟨0,Nat.zero_lt_succ k⟩
    have h := ih (fun j => x (f j)) (fun j => w (f j))
    have s := component (x i) (-(w i))
    rw [Int.mul_neg, Int.mul_neg, show max (-w i) 0 = -min (w i) 0 by omega] at s
    simp only [dot, high, negative, i, f, ringSum_succ] at h s ⊢
    omega

def lower (w : Fin n → Fin k → Int) (cast : Fin m → Fin n → Int → Int)
    (z : Fin m → Fin n → Int) (i : Fin m) (j : Fin n) :=
  cast i j (4*z i j + 3*negative (w j))

-- j survives if no lower bound already defeats its upper bound.
def Survives (lo hi : Fin n → Int) (j : Fin n) :=
  ∀ a, ¬ Ahead a j (lo a) (hi j)

-- In the singleton case this requires no exact score. Comparisons are
-- required only when two *different* candidates survive.
def Among (s lo hi : Fin n → Int) (c : Fin n) :=
  Survives lo hi c ∧ ∀ j, j ≠ c → Survives lo hi j → ¬ Ahead j c (s j) (s c)

theorem survives_winner (s lo hi : Fin n → Int) (c : Fin n)
    (inside : ∀ j, lo j ≤ s j ∧ s j ≤ hi j) (best : Greedy s c) :
    Survives lo hi c := by
  intro j bad
  apply best j
  have := inside j
  have hc := inside c
  unfold Ahead at *
  omega

theorem best_exists (s : Fin n → Int) (seed : Fin n) : ∃ a, Greedy s a := by
  have grow : ∀ b : Nat, ∃ c : Fin n, ∀ j : Fin n, j.val < b → ¬Ahead j c (s j) (s c) := by
    intro b
    induction b with
    | zero => exact ⟨seed, fun j impossible => by omega⟩
    | succ b hyp =>
      obtain ⟨prev,h⟩ := hyp
      by_cases hb : b < n
      · let j : Fin n := ⟨b,hb⟩
        by_cases better : Ahead j prev (s j) (s prev)
        · refine ⟨j, ?_⟩
          intro u hu
          by_cases eq : u.val=b
          · have : u=j := Fin.ext eq
            subst u
            unfold Ahead
            omega
          have hu' := h u (by omega)
          unfold Ahead at *
          omega
        · refine ⟨prev, ?_⟩
          intro u hu
          by_cases eq : u.val=b
          · have : u=j := Fin.ext eq
            exact this.symm ▸ better
          exact h u (by omega)
      · exact ⟨prev,fun j _ => h j (by omega)⟩
  obtain ⟨a,ha⟩ := grow n
  exact ⟨a,fun j => ha j j.isLt⟩

theorem survivor_sound (s lo hi : Fin n → Int) (c : Fin n)
    (inside : ∀ j, lo j ≤ s j ∧ s j ≤ hi j)
    (checked : Among s lo hi c) :
    Greedy s c := by
  obtain ⟨a, ha⟩ := best_exists s c
  by_cases same : a = c
  · exact same ▸ ha
  have hs := survives_winner s lo hi a inside ha
  have ac := checked.2 a same hs
  have ca := ha c
  have neq : a.val ≠ c.val := fun h => same (Fin.ext h)
  unfold Ahead at *
  omega

theorem malicious_bound
    (x : Fin m → Fin k → Int) (w : Fin n → Fin k → Int)
    (cast : Fin m → Fin n → Int → Int) (z : Fin m → Fin n → Int)
    (c : Fin m → Fin n)
    (hk : k ≤ 5120)
    (hx : ∀ i a, -511 ≤ x i a ∧ x i a ≤ 511)
    (hw : ∀ j a, -127 ≤ w j a ∧ w j a ≤ 127)
    (mono : ∀ i j a b, a ≤ b → cast i j a ≤ cast i j b)
    (range : ∀ i j, bounded (z i j))
    (checked : ∀ i, Refined (scores x w cast i) (bounds w cast z i) (c i) ∨
      Among (scores x w cast i) (lower w cast z i) (bounds w cast z i) (c i))
    (wrong : ∃ i, ¬Greedy (scores x w cast i) (c i)) :
    tupleCount P n 5 (allProbes (Auth x w z) 5) * P^5 ≤ P^(n*5) := by
  apply collision_bound x w cast z c hk hx hw range _ wrong
  intro equal i
  have within : ∀ j, lower w cast z i j ≤ scores x w cast i j ∧
      scores x w cast i j ≤ bounds w cast z i j := by
    intro j
    unfold lower bounds scores
    rw [equal]
    exact ⟨mono i j _ _ (underestimate _ _),mono i j _ _ (estimate _ _)⟩
  rcases checked i with done | done
  · exact (sound _ _ _ (fun j => (within j).2)).mp done
  · exact survivor_sound _ _ _ _ within done

theorem bits : 2^154 < P^5 := by decide +kernel
#print axioms prime
#print axioms malicious_bound
#print axioms bits

/-! Completeness in the independent-score interval model. An opening
    reveals the exact score of a row. A verifier may use the endpoints of
    all unopened rows. For a known answer, at most two masks can be minimal
    by inclusion. The hint selecting the branch does not have to be trusted. -/

def InBox (lo hi s : Fin n → Int) := ∀ j, lo j ≤ s j ∧ s j ≤ hi j

def Forces (lo hi : Fin n → Int) (c : Fin n) :=
  ∀ other, InBox lo hi other → Greedy other c

theorem box_iff (lo hi s : Fin n → Int) (c : Fin n) (inRange : InBox lo hi s) :
    Forces lo hi c ↔ ∀ j, j ≠ c → ¬ Ahead j c (hi j) (lo c) := by
  constructor
  · intro cert j ne
    let v := fun i => if i = c then lo c else hi i
    have hv : InBox lo hi v := by
      intro i
      by_cases eq : i = c
      · subst i
        have := inRange c
        simp only [v, ite_true]
        omega
      · have := inRange i
        simp only [v, ite_eq_right eq]
        omega
    have q := cert v hv j
    simpa only [v,ite_eq_right ne,ite_true] using q
  · intro cert v hv j
    by_cases e : j = c
    · subst j; unfold Ahead; omega
    have := cert j e
    have hj := hv j
    have hc := hv c
    unfold Ahead at *
    omega

noncomputable def reveal (m : Fin n → Prop) (s u : Fin n → Int) (j : Fin n) :=
  @ite Int (m j) (Classical.propDecidable (m j)) (s j) (u j)

def Hint (s lo hi : Fin n → Int) (c : Fin n) (take : Bool) (j : Fin n) : Prop :=
  if j = c then take = true else Ahead j c (hi j) (if take then s c else lo c)

def Cert (s lo hi : Fin n → Int) (c : Fin n) (m : Fin n → Prop) :=
  Forces (reveal m s lo) (reveal m s hi) c

theorem reveal_box (s lo hi : Fin n → Int) (inside : InBox lo hi s) (m : Fin n → Prop) :
    InBox (reveal m s lo) (reveal m s hi) s := by
  intro i
  unfold reveal
  have := inside i
  split <;> omega

theorem hint_iff (s lo hi : Fin n → Int) (c : Fin n) (inside : InBox lo hi s)
    (m : Fin n → Prop) (t : Bool) (mode : m c ↔ t = true) :
    Cert s lo hi c m ↔
      (∀ j, Hint s lo hi c t j → m j) ∧
      ∀ j, j ≠ c → ¬ Ahead j c (s j) (if t then s c else lo c) := by
  classical
  rw [Cert, box_iff _ _ s c (reveal_box _ _ _ inside m)]
  have value : reveal m s lo c = if t then s c else lo c := by
    unfold reveal
    simp [mode]
  simp only [value]
  constructor
  · intro cert
    constructor
    · intro j h
      by_cases eq : j=c
      · subst j; apply mode.mpr; simpa [Hint] using h
      · apply Classical.byContradiction
        intro hn
        have q := cert j eq
        simp only [reveal,ite_eq_right hn] at q
        exact q (by simpa [Hint,eq] using h)
    · intro j ne
      have q := cert j ne
      have := inside j
      unfold reveal Ahead at q
      unfold Ahead
      by_cases hm : m j <;> simp [hm] at q <;> omega
  · rintro ⟨req,ok⟩ j ne
    unfold reveal
    split
    · exact ok j ne
    · intro head
      exact (by assumption : ¬ m j) (req j (by simpa [Hint,ne] using head))

theorem two_masks (s lo hi : Fin n → Int) (c : Fin n) (inside : InBox lo hi s)
    (m : Fin n → Prop) (cert : Cert s lo hi c m) :
    ∃ t, Cert s lo hi c (Hint s lo hi c t) ∧ ∀ j, Hint s lo hi c t j → m j := by
  classical
  let t := decide (m c)
  have ht : m c ↔ t = true := by simp [t]
  have h := (hint_iff s lo hi c inside m t ht).mp cert
  exact ⟨t, (hint_iff s lo hi c inside _ t (by simp [Hint])).mpr
    ⟨fun _ h => h,h.2⟩,h.1⟩

theorem complete (s lo hi : Fin n → Int) (c : Fin n) (inside : InBox lo hi s) :
    Greedy s c ↔ Cert s lo hi c (Hint s lo hi c true) := by
  constructor
  · intro best
    exact (hint_iff s lo hi c inside _ true (by simp [Hint])).mpr
      ⟨fun _ h => h, fun j _ => best j⟩
  · intro cert
    exact cert s (reveal_box s lo hi inside _)

#print axioms box_iff
#print axioms two_masks
#print axioms complete

end Hfhss.BonsaiReadout

namespace Hfhss.BonsaiReadout
open Hfhss.DarkPouw
variable {m n k : Nat}

private theorem all_yes (r : Nat) (f : Fin r → Bool) (ok : ∀ j, f j = true) :
    allFin r f = true := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simpa only [allFin, ok, Bool.true_and] using ih
      (fun j => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
      (fun j => ok _)

def actual (x : Fin m → Fin k → Int) (w : Fin n → Fin k → Int) :=
  fun i j => dot (high (x i)) (w j)

theorem inside_head (x : Fin m → Fin k → Int) (w : Fin n → Fin k → Int)
    (cast : Fin m → Fin n → Int → Int)
    (mono : ∀ i j a b, a ≤ b → cast i j a ≤ cast i j b) (i : Fin m) :
    InBox (lower w cast (actual x w) i) (bounds w cast (actual x w) i)
      (scores x w cast i) := by
  intro j
  exact ⟨mono i j _ _ (underestimate _ _), mono i j _ _ (estimate _ _)⟩

theorem honest (x : Fin m → Fin k → Int) (w : Fin n → Fin k → Int)
    (cast : Fin m → Fin n → Int → Int) (c : Fin m → Fin n)
    (hk : k ≤ 5120)
    (hx : ∀ i a, -511 ≤ x i a ∧ x i a ≤ 511)
    (hw : ∀ j a, -127 ≤ w j a ∧ w j a ≤ 127)
    (mono : ∀ i j a b, a ≤ b → cast i j a ≤ cast i j b)
    (best : ∀ i, Greedy (scores x w cast i) (c i)) :
    (∀ i j, bounded (actual x w i j)) ∧
    (∀ v, Auth x w (actual x w) v = true) ∧
    ∀ i, let s := scores x w cast i
         let lo := lower w cast (actual x w) i
         let hi := bounds w cast (actual x w) i
         Cert s lo hi (c i) (Hint s lo hi (c i) true) := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    have := coarse_mag (x i) (w j) (hx i) (hw j)
    unfold bounded actual
    omega
  · intro v
    apply all_yes
    intro i
    apply decide_eq_true
    have eq : C (actual x w) = A x * B w := mat_ext fun i j => (image x w i j).symm
    rw [eq, matVec_assoc]
  · intro i
    exact (complete _ _ _ _ (inside_head x w cast mono i)).mp (best i)

-- Allows arbitrary untrusted opening sets, including the two hinted masks.
-- Certification means exact checks against every unopened upper bound.
theorem malicious_cert (x : Fin m → Fin k → Int) (w : Fin n → Fin k → Int)
    (cast : Fin m → Fin n → Int → Int) (z : Fin m → Fin n → Int)
    (c : Fin m → Fin n) (opens : Fin m → Fin n → Prop)
    (hk : k ≤ 5120)
    (hx : ∀ i a, -511 ≤ x i a ∧ x i a ≤ 511)
    (hw : ∀ j a, -127 ≤ w j a ∧ w j a ≤ 127)
    (mono : ∀ i j a b, a ≤ b → cast i j a ≤ cast i j b)
    (range : ∀ i j, bounded (z i j))
    (checked : ∀ i, Cert (scores x w cast i) (lower w cast z i) (bounds w cast z i)
                      (c i) (opens i))
    (wrong : ∃ i, ¬Greedy (scores x w cast i) (c i)) :
    tupleCount P n 5 (allProbes (Auth x w z) 5) * P^5 ≤ P^(n*5) := by
  apply collision_bound x w cast z c hk hx hw range _ wrong
  intro he
  have hz : z = actual x w := funext (fun i => funext (he i))
  subst z
  intro i
  exact checked i _ (reveal_box _ _ _ (inside_head x w cast mono i) _)

#print axioms honest
#print axioms malicious_cert
end Hfhss.BonsaiReadout
