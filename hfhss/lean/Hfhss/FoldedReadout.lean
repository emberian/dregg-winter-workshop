import Hfhss.BonsaiReadout
import Hfhss.TrajectoryProbe
import Dsig.Tactics.StdAxioms

/-!
# A bit witness for first-max signed floor-256 readout

The model is a fixed table of integer rows. Each public input gives one
signed i32 dot per row. Compare the signed floors and prefer the first
row on a tie. The prover sends a commitment to a shifted quotient and
upper gaps in little-endian bits. The winner's narrow gap simultaneously
certifies the lower endpoint of its cell.

The arithmetic starts with extracted **bits** and the same pinned weights
in enrollment and the opening. The statistical bound counts independent
uniform field challenges drawn AFTER fixing the whole block, including
labels, public inputs and bits. It does not establish commitment binding,
bit extraction, Fiat–Shamir security, hiding or implementation refinement.
-/

namespace Hfhss.FoldedReadout
open Hfhss.BonsaiReadout (Greedy Ahead dot)
open Hfhss.DarkPouw (ringSum ringSum_succ)

variable {n d m p : Nat}

abbrev Word (k : Nat) := Fin k → Fin 2

def value : (k : Nat) → Word k → Nat
  | 0, _ => 0
  | k+1, w => (w 0).val + 2 * value k (fun i => w i.succ)

def encode : (k : Nat) → Nat → Word k
  | 0, _ => Fin.elim0
  | k+1, z => Fin.cases ⟨z%2, Nat.mod_lt _ (by decide)⟩ (encode k (z/2))

theorem value_lt (k : Nat) (w : Word k) : value k w < 2^k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    have := ih (fun i => w i.succ)
    have hb := (w 0).isLt
    rw [value, Nat.pow_succ]
    omega

theorem value_encode (k z : Nat) (h : z < 2^k) : value k (encode k z) = z := by
  induction k generalizing z with
  | zero => rw [value]; simp at h; omega
  | succ k ih =>
    rw [Nat.pow_succ] at h
    simp only [value, encode, Fin.cases_zero, Fin.cases_succ]
    rw [ih (z/2) (by omega)]
    exact Nat.mod_add_div z 2

def num {k : Nat} (w : Word k) : Int := value k w

private theorem num_encode (k : Nat) (z : Int) (h : 0 ≤ z ∧ z < (2:Nat)^k) :
    num (encode k z.toNat) = z := by
  rw [num, value_encode _ _ (by omega), Int.toNat_of_nonneg h.1]

def Signed (s : Fin n → Int) := ∀ j, -2147483648 ≤ s j ∧ s j < 2147483648

def first (s : Fin n → Int) (c : Fin n) := Greedy (fun j => s j / 256) c

def width (c j : Fin n) := if j = c then 8 else 32
def edge (c j : Fin n) : Int := if j.val < c.val then -1 else 255

structure Witness (c : Fin n) where
  q : Word 24
  gap : (j : Fin n) → Word (width c j)

variable {s : Fin n → Int} {c : Fin n}

/-- One uncombined affine form for each row in the order of registration. -/
def score (b : Witness c) (j : Fin n) : Int :=
  256 * num b.q + edge c j - 2147483648 - num (b.gap j)

def quotient (s : Fin n → Int) (c : Fin n) : Int := (s c + 2147483648) / 256

def slack (s : Fin n → Int) (c j : Fin n) : Int :=
  256 * quotient s c + edge c j - 2147483648 - s j

/-- The offset is a multiple of 256, including for negative inputs. -/
theorem shifted (s : Fin n → Int) (c : Fin n) :
    quotient s c = s c / 256 + 8388608 := by unfold quotient; omega

theorem gap_bound (b : Witness c) (j : Fin n) :
    0 ≤ num (b.gap j) ∧ num (b.gap j) < (if j = c then 256 else 4294967296) := by
  have h := value_lt _ (b.gap j)
  have size : (2:Nat)^(width c j) = (if j = c then 256 else 4294967296) := by
    unfold width; split <;> decide
  rw [size] at h
  unfold num
  split at * <;> omega

theorem quotient_bound (b : Witness c) : 0 ≤ num b.q ∧ num b.q < 16777216 := by
  have h : value 24 b.q < 16777216 := value_lt 24 b.q
  unfold num
  omega

/-- The 8-bit gap pins q exactly. A 32-bit upper gap here would permit
moving the winning cell above the actual score. -/
theorem pinned (b : Witness c) (eq : score b c = s c) :
    num b.q = quotient s c := by
  have h := gap_bound b c
  simp only [score, edge, Nat.lt_irrefl, ↓reduceIte] at eq
  simp only [↓reduceIte] at h
  unfold quotient
  omega

theorem score_sound (b : Witness c) (eq : ∀ j, score b j = s j) : first s c := by
  have hq := (pinned b (eq c)).trans (shifted s c)
  intro j
  have h := (gap_bound b j).1
  have link := eq j
  unfold score edge at link
  simp only [Ahead]
  split at link <;> omega

theorem slack_range (fit : Signed s) (best : first s c) (j : Fin n) :
    0 ≤ slack s c j ∧ slack s c j < (2:Nat)^(width c j) := by
  have hj := fit j
  have hc := fit c
  have win := best j
  simp only [Ahead] at win
  unfold slack width edge quotient
  by_cases same : j = c
  · subst j
    simp only [Nat.lt_irrefl, ↓reduceIte]
    omega
  · rw [ite_eq_right same]
    split <;> omega

def build (s : Fin n → Int) (c : Fin n) : Witness c :=
  ⟨encode 24 (quotient s c).toNat, fun j => encode (width c j) (slack s c j).toNat⟩

theorem score_build (fit : Signed s) (best : first s c) (j : Fin n) :
    score (build s c) j = s j := by
  have hq : 0 ≤ quotient s c ∧ quotient s c < (2:Nat)^24 := by
    have := fit c
    unfold quotient
    omega
  unfold score build
  dsimp only
  rw [num_encode _ _ hq, num_encode _ _ (slack_range fit best j)]
  unfold slack
  omega

theorem witness_iff (fit : Signed s) :
    (∃ b : Witness c, ∀ j, score b j = s j) ↔ first s c :=
  ⟨fun ⟨b,e⟩ => score_sound b e, fun best => ⟨build s c, score_build fit best⟩⟩

/-! ## Integer lift from the enrolled model -/

/-- The registration argument encodes trits as differences of bits.
Both 00 and 11 encode zero. The scale link checks both slacks of 1..255. -/
def trit (a b : Fin 2) : Int := (a.val : Int) - b.val

theorem trit_iff (z : Int) :
    (∃ a b, trit a b = z) ↔ (z = -1 ∨ z = 0 ∨ z = 1) := by
  constructor
  · rintro ⟨a,b,rfl⟩
    unfold trit
    omega
  · rintro (rfl|rfl|rfl)
    · exact ⟨0,1,rfl⟩
    · exact ⟨0,0,rfl⟩
    · exact ⟨1,0,rfl⟩

abbrev Rows (n d : Nat) := Fin n → Fin d → Int

def Bounded (w : Rows n d) := ∀ i k, -255 ≤ w i k ∧ w i k ≤ 255
def Inputs (xs : Rows m d) := ∀ i k, -511 ≤ xs i k ∧ xs i k ≤ 511

theorem enrollment (a b : Fin n → Fin d → Fin 2) (scale : Fin n → Int)
    (range : ∀ j, 1 ≤ scale j ∧ scale j ≤ 255) :
    Bounded (fun j k => scale j * trit (a j k) (b j k)) := by
  intro j k
  have h := range j
  dsimp only
  rcases (trit_iff _).mp ⟨a j k,b j k,rfl⟩ with e|e|e <;>
    rw [e] <;> simp <;> omega

private theorem term (x w : Int) (hx : -511 ≤ x ∧ x ≤ 511)
    (hw : -255 ≤ w ∧ w ≤ 255) : -130305 ≤ x*w ∧ x*w ≤ 130305 := by
  by_cases sign : 0 ≤ w
  · have := Int.mul_le_mul_of_nonneg_right hx.1 sign
    have := Int.mul_le_mul_of_nonneg_right hx.2 sign
    omega
  · have := Int.mul_le_mul_of_nonpos_right hx.1 (by omega : w ≤ 0)
    have := Int.mul_le_mul_of_nonpos_right hx.2 (by omega : w ≤ 0)
    omega

theorem dot_bound (x w : Fin d → Int)
    (hx : ∀ k, -511 ≤ x k ∧ x k ≤ 511) (hw : ∀ k, -255 ≤ w k ∧ w k ≤ 255) :
    -130305 * (d:Int) ≤ dot x w ∧ dot x w ≤ 130305 * (d:Int) := by
  induction d with
  | zero => exact ⟨Int.le_refl 0, Int.le_refl 0⟩
  | succ d ih =>
    have prev := ih (fun i => x i.succ) (fun i => w i.succ)
      (fun i => hx i.succ) (fun i => hw i.succ)
    have head := term _ _ (hx 0) (hw 0)
    have step : dot x w = x 0 * w 0 +
        dot (fun i : Fin d => x i.succ) (fun i => w i.succ) := rfl
    rw [step]
    omega

theorem admitted {x : Fin d → Int} {w : Rows n d}
    (small : d * 511 * 255 < 2147483648) (hx : ∀ k, -511 ≤ x k ∧ x k ≤ 511)
    (hw : Bounded w) : Signed (fun j => dot x (w j)) := by
  intro j
  have := dot_bound x (w j) hx (hw j)
  dsimp only
  omega

/-- The encoded score can itself be below i32. Both the true and
reconstructed scores fit in the same translated interval of length 2^33. -/
theorem score_range (b : Witness c) (j : Fin n) :
    -6442450944 ≤ score b j ∧ score b j < 2147483648 := by
  have hq := quotient_bound b
  have hg := gap_bound b j
  unfold score edge
  split at hg <;> split <;> omega

theorem exact_residue (hp : 8589934592 ≤ p) (fit : Signed s) (b : Witness c) (j : Fin n)
    (h : score b j % (p:Int) = s j % (p:Int)) : score b j = s j := by
  have a := score_range b j
  have r := fit j
  have eq : (score b j + 6442450944) % (p:Int) = (s j + 6442450944) % (p:Int) := by
    rw [Int.add_emod, Int.add_emod (s j), h]
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at eq
  omega

theorem modular_iff (hp : 8589934592 ≤ p) (fit : Signed s) :
    (∃ b : Witness c, ∀ j, score b j % (p:Int) = s j % (p:Int)) ↔ first s c := by
  constructor
  · rintro ⟨b,h⟩
    exact score_sound b (fun j => exact_residue hp fit b j (h j))
  · exact fun best => ⟨build s c, fun j => by rw [score_build fit best]⟩

/-- Little-endian radix weights in the commitment's affine form. -/
theorem radix (k : Nat) (w : Word k) :
    num w = ringSum k (fun i => (2:Int)^i.val * ((w i).val : Int)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have step : num w = (w 0).val + 2 * num (fun i : Fin k => w i.succ) := by
      simp [num, value]
    rw [step, ih, ringSum_succ, DarkPouw.mul_ringSum]
    congr 1
    · simp
    · apply DarkPouw.ringSum_congr
      intro i
      change 2 * (2 ^ i.val * ((w i.succ).val : Int)) =
        2 ^ (i.val + 1) * ((w i.succ).val : Int)
      rw [Int.pow_succ, Int.mul_comm (2 ^ i.val) 2, Int.mul_assoc]

/-! ## Block equations and a single rank-one mixture -/

abbrev Labels (m n : Nat) := Fin m → Fin n
abbrev Block (cs : Labels m n) := (i : Fin m) → Witness (cs i)

def Correct (xs : Rows m d) (w : Rows n d) (cs : Labels m n) :=
  ∀ i, first (fun j => dot (xs i) (w j)) (cs i)

section Field
variable (p : Nat) [NeZero p]

def reduce (z : Int) : Fin p :=
  ⟨(z % (p:Int)).toNat, by
    have hp := Nat.pos_of_ne_zero (NeZero.ne p)
    have := Int.emod_lt_of_pos z (by omega : (0:Int) < p)
    omega⟩

theorem reduce_val (z : Int) : ((reduce p z).val : Int) = z % (p:Int) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by have := NeZero.ne p; omega))

theorem reduce_eq (x y : Int) :
    reduce p x = reduce p y ↔ x % (p:Int) = y % (p:Int) := by
  rw [← reduce_val, ← reduce_val]
  exact ⟨fun e => by rw [e], fun e => Fin.ext (Int.ofNat_inj.mp e)⟩

theorem reduce_add (x y : Int) : reduce p (x+y) = reduce p x + reduce p y := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [reduce_val, Fin.val_add, Int.natCast_emod, Int.natCast_add, reduce_val, reduce_val]
  exact Int.add_emod _ _ _

theorem reduce_mul (x y : Int) : reduce p (x*y) = reduce p x * reduce p y := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [reduce_val, Fin.val_mul, Int.natCast_emod, Int.natCast_mul, reduce_val, reduce_val]
  exact Int.mul_emod _ _ _

def X (xs : Rows m d) : DarkPouw.Mat (Fin p) m d := fun i k => reduce p (xs i k)
def W (w : Rows n d) : DarkPouw.Mat (Fin p) d n := fun k j => reduce p (w j k)
def Y {cs : Labels m n} (b : Block cs) : DarkPouw.Mat (Fin p) m n :=
  fun i j => reduce p (score (b i) j)

theorem reduce_sum (k : Nat) (f : Fin k → Int) :
      ringSum k (fun a => reduce p (f a)) = reduce p (ringSum k f) := by
  induction k with
  | zero =>
    change (0 : Fin p) = reduce p 0
    apply Fin.ext
    simp [reduce]
  | succ k ih => rw [ringSum_succ, ringSum_succ, reduce_add, ih]

theorem product_entry (xs : Rows m d) (w : Rows n d) (i : Fin m) (j : Fin n) :
    (X p xs * W p w) i j = reduce p (dot (xs i) (w j)) := by
  change ringSum d (fun k => reduce p (xs i k) * reduce p (w j k)) = _
  simp only [← reduce_mul]
  exact reduce_sum p d _

variable {xs : Rows m d} {w : Rows n d} {cs : Labels m n}

theorem block_iff (large : 8589934592 ≤ p)
    (small : d * 511 * 255 < 2147483648) (hx : Inputs xs) (hw : Bounded w) :
    (∃ b : Block cs, Y p b = X p xs * W p w) ↔ Correct xs w cs := by
  constructor
  · rintro ⟨b,h⟩ i
    apply (modular_iff large (admitted small (hx i) hw)).mp
    refine ⟨b i, fun j => (reduce_eq p _ _).mp ?_⟩
    change Y p b i j = reduce p (dot (xs i) (w j))
    rw [h, product_entry]
  · intro best
    refine ⟨fun i => build (fun j => dot (xs i) (w j)) (cs i), ?_⟩
    apply DarkPouw.mat_ext
    intro i j
    rw [product_entry]
    exact congrArg (reduce p) (score_build (admitted small (hx i) hw) (best i) j)

/-- The mixed scalar compares ⟨Σᵢ uᵢ Xᵢ, Σⱼ αⱼ Wⱼ⟩ against
Σᵢⱼ uᵢ αⱼ Yᵢⱼ. For a fixed wrong block the fraction of ordered pairs
passing this equation is at most (2p-1)/p². Bitness and consistency of the
two openings with their extracted values are separate obligations. -/
theorem mixed_sound (prime : DarkPouw.IsPrime p) (large : 8589934592 ≤ p)
    (small : d * 511 * 255 < 2147483648) (hx : Inputs xs) (hw : Bounded w)
    (b : Block cs) (wrong : ¬Correct xs w cs) :
    TrajectoryProbe.pairCount (TrajectoryProbe.check (X p xs) (W p w) (Y p b)) * p^2 ≤
      (2*p-1) * p^(n+m) := by
  rw [TrajectoryProbe.check_eq_probe]
  apply TrajectoryProbe.pair_bound prime
  apply Classical.byContradiction
  intro none
  apply wrong
  apply (block_iff p large small hx hw).mp
  refine ⟨b, DarkPouw.mat_ext (fun i j => DarkPouw.eq_of_sub_eq_zero' ?_)⟩
  exact Classical.byContradiction (fun ne => none ⟨i,j,ne⟩)

end Field

/-! ## Coefficients used by folded_readout::affine -/

def weighted {k : Nat} (a : Int) (w : Word k) : Int :=
  ringSum k (fun i => (a * 2^i.val) * ((w i).val : Int))

theorem weighted_eq {k : Nat} (a : Int) (w : Word k) : weighted a w = a * num w := by
  rw [radix, DarkPouw.mul_ringSum]
  exact DarkPouw.ringSum_congr (fun _ => Int.mul_assoc _ _ _)

/-- Each draw has one shared q coefficient and one gap coefficient per
row. Padding beyond these words has zero coefficient. -/
def affine {cs : Labels m n} (b : Block cs) (α : Fin n → Int) (u : Fin m → Int) : Int :=
  ringSum m (fun i =>
    weighted (u i * ringSum n α * 256) (b i).q +
    ringSum n (fun j =>
      u i * α j * (edge (cs i) j - 2147483648) +
      weighted (-(u i * α j)) ((b i).gap j)))

theorem affine_eq {cs : Labels m n} (b : Block cs) (α : Fin n → Int) (u : Fin m → Int) :
    affine b α u = ringSum m (fun i => ringSum n (fun j => u i * α j * score (b i) j)) := by
  apply DarkPouw.ringSum_congr
  intro i
  simp only [weighted_eq]
  rw [DarkPouw.mul_ringSum, DarkPouw.ringSum_mul, DarkPouw.ringSum_mul,
    ← DarkPouw.ringSum_add]
  apply DarkPouw.ringSum_congr
  intro j
  unfold score
  grind

section Fold
variable (p : Nat) [NeZero p] {xs : Rows m d} {w : Rows n d} {cs : Labels m n}

private theorem reduce_rep (r : Fin p) : reduce p (r.val : Int) = r := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [reduce_val, Int.emod_eq_of_lt (by omega) (by omega)]

theorem affine_field (b : Block cs) (α : Fin n → Fin p) (u : Fin m → Fin p) :
    reduce p (affine b (fun j => (α j).val) (fun i => (u i).val)) =
      TrajectoryProbe.dot (TrajectoryProbe.foldRows u (Y p b)) α := by
  rw [affine_eq, DarkPouw.ringSum_comm, ← reduce_sum]
  apply DarkPouw.ringSum_congr
  intro j
  unfold TrajectoryProbe.foldRows
  rw [← reduce_sum, DarkPouw.ringSum_mul]
  apply DarkPouw.ringSum_congr
  intro i
  rw [reduce_mul, reduce_mul, reduce_rep, reduce_rep]
  change u i * α j * Y p b i j = u i * Y p b i j * α j
  rw [Lean.Grind.Semiring.mul_assoc, Lean.Grind.CommSemiring.mul_comm (α j),
    Lean.Grind.Semiring.mul_assoc]

/-- The scalar relation consumes the enrolled operator in the field.
An integer lift is needed for its meaning, not for its evaluation. -/
def readout (xs : Rows m d) (effective : DarkPouw.Mat (Fin p) d n) (b : Block cs)
    (α : Fin n → Fin p) (u : Fin m → Fin p) : Bool :=
  decide (reduce p (affine b (fun j => (α j).val) (fun i => (u i).val)) =
    TrajectoryProbe.dot (TrajectoryProbe.foldRows u (X p xs)) (DarkPouw.matVec effective α))

def folded (xs : Rows m d) (w : Rows n d) (b : Block cs) :=
  readout p xs (W p w) b

theorem folded_eq (b : Block cs) :
    folded p xs w b = TrajectoryProbe.check (X p xs) (W p w) (Y p b) := by
  funext α u
  simp only [folded, readout, affine_field, TrajectoryProbe.check]

theorem folded_complete (best : Correct xs w cs)
    (large : 8589934592 ≤ p) (small : d * 511 * 255 < 2147483648)
    (hx : Inputs xs) (hw : Bounded w) :
    ∃ b : Block cs, ∀ α u, folded p xs w b α u = true := by
  obtain ⟨b, same⟩ := (block_iff p large small hx hw).mpr best
  refine ⟨b, fun α u => ?_⟩
  rw [folded_eq, same, TrajectoryProbe.check_eq_probe, TrajectoryProbe.probe_iff]
  simp only [DarkPouw.matVec_sub, DarkPouw.sub_self', Lean.Grind.Semiring.mul_zero,
    DarkPouw.ringSum_zero]

/-- A separate, earlier pair of random row and column challenges checks
the enrolled trits. Given the scale linkage in the field, either the
effective table has a bounded lift from these bits, or the trit check
passes on at most (2p-1)/p² of those pairs. The commitments and bits must
already be fixed for this count. Scales and the link are separate checks. -/
theorem registration (prime : DarkPouw.IsPrime p)
    (raw : DarkPouw.Mat (Fin p) n d) (effective : DarkPouw.Mat (Fin p) d n)
    (a b : Fin n → Fin d → Fin 2) (scale : Fin n → Int)
    (range : ∀ j, 1 ≤ scale j ∧ scale j ≤ 255)
    (linked : ∀ j k, effective k j = reduce p (scale j) * raw j k) :
    let r : Rows n d := fun j k => trit (a j k) (b j k)
    let w : Rows n d := fun j k => scale j * r j k
    (Bounded w ∧ W p w = effective) ∨
      TrajectoryProbe.pairCount (TrajectoryProbe.probe (raw - X p r)) * p^2 ≤
        (2*p-1) * p^(d+n) := by
  intro r w
  by_cases bad : ∃ j k, (raw - X p r) j k ≠ 0
  · exact Or.inr (TrajectoryProbe.pair_bound prime _ bad)
  left
  refine ⟨enrollment a b scale range, DarkPouw.mat_ext (fun k j => ?_)⟩
  have eq : raw j k = X p r j k :=
    DarkPouw.eq_of_sub_eq_zero' (Classical.byContradiction fun ne => bad ⟨j,k,ne⟩)
  rw [linked, eq]
  exact reduce_mul p (scale j) (r j k)

end Fold

/-! ## Causal generation -/

/-- Public position i only consumes earlier labels. The prompt and model
registration are fixed outside this function. -/
def Causal (input : Labels m n → Rows m d) :=
  ∀ a b i, (∀ j, j < i → a j = b j) → input a i = input b i

theorem first_unique {a b : Fin n} (ha : first s a) (hb : first s b) : a = b := by
  have h := ha b
  have g := hb a
  simp only [Ahead] at h g
  apply Fin.ext
  omega

variable {input : Labels m n → Rows m d} {w : Rows n d} {cs ref : Labels m n}

theorem chain_unique (causal : Causal input)
    (a : Correct (input cs) w cs) (b : Correct (input ref) w ref) : cs = ref := by
  funext i
  have each : ∀ t : Nat, ∀ j : Fin m, j.val = t → cs j = ref j := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro j eq
      have prev : ∀ l, l < j → cs l = ref l := fun l lt =>
        ih l.val (eq ▸ Fin.lt_def.mp lt) l rfl
      have win := a j
      rw [causal cs ref j prev] at win
      exact first_unique win (b j)
  exact each i.val i rfl

/-- Compare with a sequentially generated reference. The checker rebuilds
inputs from the claimed prefix, which may differ from the true prefix.
A larger vocabulary or longer block does not add a union-bound factor. -/
theorem chain_sound (p : Nat) [NeZero p] (prime : DarkPouw.IsPrime p)
    (large : 8589934592 ≤ p) (small : d * 511 * 255 < 2147483648)
    (hx : Inputs (input cs)) (hw : Bounded w) (causal : Causal input)
    (honest : Correct (input ref) w ref) (b : Block cs) (wrong : cs ≠ ref) :
    TrajectoryProbe.pairCount (folded p (input cs) w b) * p^2 ≤
      (2*p-1) * p^(n+m) := by
  rw [folded_eq]
  exact mixed_sound p prime large small hx hw b
    (fun actual => wrong (chain_unique causal actual honest))

/-! ## A signed tie and the necessity of the narrow winner gap -/

def exampleScores (j : Fin 3) : Int :=
  if j.val = 0 then -257 else if j.val = 1 then -256 else -1

/-- Scores -256 and -1 tie at floor -1. Row 1 wins. If the verifier
allowed a 32-bit gap for the winner as well, q = 2^23+1 would certify
row 2 using gaps 512, 511, 512. -/
theorem negative_tie :
    (∃ b : Witness (1 : Fin 3), ∀ j, score b j = exampleScores j) ∧
    (¬∃ b : Witness (2 : Fin 3), ∀ j, score b j = exampleScores j) ∧
    (∃ q : Word 24, ∃ g : Fin 3 → Word 32, num (g 2) = 512 ∧
      ∀ j, 256 * num q + edge 2 j - 2147483648 - num (g j) = exampleScores j) := by
  have fit : Signed exampleScores := by
    intro j
    unfold exampleScores
    repeat' first | omega | split
  have win : first exampleScores 1 := by
    intro j
    change ¬Ahead j (1 : Fin 3) (exampleScores j / 256) (-1)
    simp only [Ahead, exampleScores]
    repeat' first | omega | split
  refine ⟨(witness_iff fit).mpr win, fun h => ?_, ?_⟩
  · have eq := first_unique win (score_sound h.choose h.choose_spec)
    exact absurd eq (by decide)
  · let g := fun j : Fin 3 => if j.val = 1 then 511 else (512 : Int)
    have size (j) : 0 ≤ g j ∧ g j < (2:Nat)^32 := by
      unfold g; split <;> decide
    refine ⟨encode 24 8388609, fun j => encode 32 (g j).toNat, ?_, ?_⟩
    · rw [num_encode _ _ (size 2)]; rfl
    · intro j
      have q : num (encode 24 8388609) = 8388609 :=
        num_encode 24 8388609 (by decide)
      rw [q, num_encode _ _ (size j)]
      unfold exampleScores g edge
      repeat' first | omega | split

#assert_std_axioms witness_iff pinned modular_iff trit_iff enrollment admitted
  block_iff mixed_sound affine_field folded_complete registration chain_unique
  chain_sound negative_tie

/-! ## Direct enrollment of the effective operator

This route certifies only the integer coefficients used at inference.
It does not require or establish a row scale or a ternary factorization.
The enrolled field table is in the same orientation as W throughout.
The row commitments and extracted words must be fixed before drawing the
registration pair. A later readout must open that very same table. -/

namespace Direct

structure Cell where
  pos : Word 8
  neg : Word 8

def decode (a : Cell) : Int := num a.pos - num a.neg

def ofInt (z : Int) : Cell := ⟨encode 8 z.toNat, encode 8 (-z).toNat⟩

theorem decode_bound (a : Cell) : -255 ≤ decode a ∧ decode a ≤ 255 := by
  have hp : value 8 a.pos < 256 := value_lt _ _
  have hn : value 8 a.neg < 256 := value_lt _ _
  unfold decode num
  omega

theorem decode_ofInt (z : Int) (h : -255 ≤ z ∧ z ≤ 255) : decode (ofInt z) = z := by
  have hp : z.toNat < 2^8 := by omega
  have hn : (-z).toNat < 2^8 := by omega
  simp only [decode, ofInt, num, value_encode _ _ hp, value_encode _ _ hn]
  omega

/-- Every integer in the supported interval has a canonical witness.
Different legal byte pairs can encode the same integer. -/
theorem cell_iff (z : Int) : (∃ a, decode a = z) ↔ -255 ≤ z ∧ z ≤ 255 :=
  ⟨fun ⟨a,e⟩ => e ▸ decode_bound a, fun h => ⟨ofInt z,decode_ofInt z h⟩⟩

abbrev Cells (n d : Nat) := Fin n → Fin d → Cell

def rows (a : Cells n d) : Rows n d := fun j k => decode (a j k)

theorem bounded (a : Cells n d) : Bounded (rows a) := fun j k => decode_bound (a j k)

theorem realize (hw : Bounded w) :
    rows (fun j k => ofInt (w j k)) = w :=
  funext fun j => funext fun k => decode_ofInt _ (hw j k)

theorem admitted_dot (a : Cells n d) {xs : Rows m d}
    (small : d * 511 * 255 < 2147483648) (hx : Inputs xs) (i : Fin m) :
    Signed (fun j => dot (xs i) (rows a j)) :=
  admitted small (hx i) (bounded a)

/-- Two distinct nonzero magnitudes in one row pass the direct range
rule while no common integer scale times a trit can give both. -/
theorem separate_factorization :
    (∃ a b, decode a = 1 ∧ decode b = 2) ∧
    ¬∃ (scale : Int) (a b x y : Fin 2),
      scale * trit a b = 1 ∧ scale * trit x y = 2 := by
  refine ⟨⟨ofInt 1,ofInt 2,decode_ofInt _ (by decide),decode_ofInt _ (by decide)⟩,?_⟩
  rintro ⟨scale,a,b,x,y,h,g⟩
  rcases (trit_iff _).mp ⟨a,b,rfl⟩ with e|e|e <;>
    rcases (trit_iff _).mp ⟨x,y,rfl⟩ with f|f|f <;>
    rw [e] at h <;> rw [f] at g <;> simp at h g <;> omega

/-- Row-major coefficients. For each column the positive byte comes
first, then the negative byte, both low bit first. Constant term zero.
Power-of-two padding has weight zero. -/
def affine (a : Cells n d) (α : Fin n → Int) (β : Fin d → Int) : Int :=
  ringSum n fun j => ringSum d fun k =>
    weighted (α j * β k) (a j k).pos + weighted (-(α j * β k)) (a j k).neg

theorem affine_eq (a : Cells n d) (α : Fin n → Int) (β : Fin d → Int) :
    affine a α β = ringSum n (fun j => ringSum d (fun k => β k * (rows a j k * α j))) := by
  apply DarkPouw.ringSum_congr
  intro j
  apply DarkPouw.ringSum_congr
  intro k
  simp only [weighted_eq, rows, decode]
  grind

section Field
variable (p : Nat) [NeZero p] (effective : DarkPouw.Mat (Fin p) d n)

def Eligible : Prop := ∃ w : Rows n d, Bounded w ∧ W p w = effective

theorem eligible_iff :
    Eligible p effective ↔ ∃ a : Cells n d, W p (rows a) = effective := by
  constructor
  · rintro ⟨w,h,e⟩
    exact ⟨fun j k => ofInt (w j k), by rw [realize h, e]⟩
  · rintro ⟨a,e⟩
    exact ⟨rows a,bounded a,e⟩

/-- The 511 possible signed values have distinct field representations.
Uniqueness concerns the effective operator, not its 16-bit witness. -/
theorem unique_lift (large : 511 ≤ p) {v w : Rows n d}
    (hv : Bounded v) (hw : Bounded w) (same : W p v = W p w) : v = w := by
  funext j k
  have eq := (reduce_eq p (v j k) (w j k)).mp (congrFun (congrFun same k) j)
  have h1 := hv j k
  have h2 := hw j k
  have shift : (v j k + 255) % (p:Int) = (w j k + 255) % (p:Int) := by
    rw [Int.add_emod, Int.add_emod (w j k), eq]
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at shift
  omega

theorem affine_field (a : Cells n d) (α : Fin n → Fin p) (β : Fin d → Fin p) :
    reduce p (affine a (fun j => (α j).val) (fun k => (β k).val)) =
      TrajectoryProbe.dot β (DarkPouw.matVec (W p (rows a)) α) := by
  rw [affine_eq, DarkPouw.ringSum_comm, ← reduce_sum]
  apply DarkPouw.ringSum_congr
  intro k
  unfold DarkPouw.matVec
  rw [← reduce_sum, DarkPouw.mul_ringSum]
  apply DarkPouw.ringSum_congr
  intro j
  rw [reduce_mul, reduce_mul, reduce_rep, reduce_rep]
  rfl

def check (a : Cells n d) (α : Fin n → Fin p) (β : Fin d → Fin p) : Bool :=
  decide (reduce p (affine a (fun j => (α j).val) (fun k => (β k).val)) =
    TrajectoryProbe.dot β (DarkPouw.matVec effective α))

theorem check_eq (a : Cells n d) :
    check p effective a = TrajectoryProbe.probe (W p (rows a) - effective) := by
  funext α β
  apply Bool.eq_iff_iff.mpr
  rw [check, affine_field, decide_eq_true_iff, TrajectoryProbe.probe_iff]
  simp only [TrajectoryProbe.dot, DarkPouw.matVec_sub, DarkPouw.mul_sub', DarkPouw.ringSum_sub]
  exact ⟨fun h => by rw [h,DarkPouw.sub_self'],DarkPouw.eq_of_sub_eq_zero'⟩

theorem complete (h : Eligible p effective) :
    ∃ a : Cells n d, ∀ α β, check p effective a α β = true := by
  obtain ⟨a,e⟩ := (eligible_iff p effective).mp h
  exact ⟨a,fun α β => by rw [check, affine_field, e]; simp⟩

private theorem mismatch (prime : DarkPouw.IsPrime p) (table : DarkPouw.Mat (Fin p) d n) :
    table = effective ∨ TrajectoryProbe.pairCount (TrajectoryProbe.probe (table - effective)) *
      p^2 ≤ (2*p-1) * p^(n+d) := by
  by_cases eq : table = effective
  · exact Or.inl eq
  right
  apply TrajectoryProbe.pair_bound prime
  apply Classical.byContradiction
  intro none
  apply eq
  apply DarkPouw.mat_ext
  intro k j
  apply DarkPouw.eq_of_sub_eq_zero'
  exact Classical.byContradiction (fun ne => none ⟨k,j,ne⟩)

theorem registration (prime : DarkPouw.IsPrime p) (a : Cells n d) :
    W p (rows a) = effective ∨
      TrajectoryProbe.pairCount (check p effective a) * p^2 ≤ (2*p-1) * p^(n+d) := by
  rw [check_eq]
  exact mismatch p effective prime (W p (rows a))

variable {xs : Rows m d}

/-- Correct answers under a bounded integer lift of this operator.
By unique_lift all admissible encodings of a fixed operator agree. -/
def Authorized (xs : Rows m d) (cs : Labels m n) :=
  ∃ w : Rows n d, Bounded w ∧ W p w = effective ∧ Correct xs w cs

theorem authorized_iff (large : 8589934592 ≤ p)
    (small : d * 511 * 255 < 2147483648) (hx : Inputs xs) :
    Authorized p effective xs cs ↔
      ∃ (a : Cells n d) (b : Block cs),
        W p (rows a) = effective ∧ Y p b = X p xs * effective := by
  constructor
  · rintro ⟨v,hv,rfl,best⟩
    obtain ⟨b,eq⟩ := (block_iff p large small hx hv).mpr best
    exact ⟨fun j k => ofInt (v j k),b,by rw [realize hv],eq⟩
  · rintro ⟨a,b,eq,h⟩
    refine ⟨rows a,bounded a,eq,(block_iff p large small hx (bounded a)).mp ?_⟩
    exact ⟨b,by rw [eq,h]⟩

/-- Two-stage soundness. The registration alternative is determined by
the original enrollment alone. Otherwise any later wrong readout has
the second bound, including after the earlier challenges are known.
This does not multiply the probabilities, nor require independent
registration attempts per job. Each stage fixes its own bits before
drawing its own pair. -/
theorem two_stage (prime : DarkPouw.IsPrime p) (large : 8589934592 ≤ p)
    (small : d * 511 * 255 < 2147483648) (a : Cells n d) :
    TrajectoryProbe.pairCount (check p effective a) * p^2 ≤ (2*p-1) * p^(n+d) ∨
    (W p (rows a) = effective ∧
      ∀ {m : Nat} (xs : Rows m d) (cs : Labels m n) (b : Block cs),
        Inputs xs → ¬Authorized p effective xs cs →
          TrajectoryProbe.pairCount (readout p xs effective b) * p^2 ≤
            (2*p-1) * p^(n+m)) := by
  rcases registration p effective prime a with eq | bad
  · right
    refine ⟨eq,?_⟩
    intro m xs cs b hx wrong
    have incorrect : ¬Correct xs (rows a) cs :=
      fun best => wrong ⟨rows a,bounded a,eq,best⟩
    rw [← eq]
    change TrajectoryProbe.pairCount (folded p xs (rows a) b) * p^2 ≤ _
    rw [folded_eq]
    exact mixed_sound p prime large small hx (bounded a) b incorrect
  · exact Or.inl bad

end Field
end Direct

#assert_std_axioms Direct.cell_iff Direct.admitted_dot Direct.separate_factorization
  Direct.eligible_iff Direct.unique_lift Direct.affine_field Direct.complete Direct.registration
  Direct.authorized_iff Direct.two_stage

end Hfhss.FoldedReadout
