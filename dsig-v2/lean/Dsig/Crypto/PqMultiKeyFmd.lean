-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Prelude.ProbabilisticRelationalHoare
import Dsig.Tooth

/-!
# Split-key fuzzy detection for named payments

One expanded master key supplies a short secret and error for each mirror. A sender
uses only the public vectors and fresh coins. The shared header uses the transpose
of the key-generation matrix. In the ring implementation this matrix is symmetric,
with entry ±a[(i+j) mod n] from the seeded polynomial a. We use integer lifts of
the products, taking the residue at the test. All preceding linear operations
commute with reduction modulo q.

Completeness is deterministic. The exact rates count **independent uniform**
foreign residuals. The privacy experiment replaces the other public vectors by
uniformly masked vectors, keeps the entire public key and flag visible, and gives
the observer its real key. Instantiating those idealizations with a KDF, ring LWE
and the hash of a fresh header requires computational assumptions. Neither game
certifies concrete parameters, indistinguishability of all accepted residuals,
nor delivery by a mirror which drops hits.
-/

namespace Dsig.Crypto.PqMultiKeyFmd

open Dsig.Prelude.CountingGame Dsig.Prelude.ProbabilisticRelationalHoare
set_option autoImplicit false

abbrev Seed := Fin 32 → UInt8
abbrev Vec (n : Nat) := Fin n → Int
abbrev Matrix (n : Nat) := Fin n → Vec n

variable {n M : Nat}

def dot (x y : Vec n) := qsumInt n fun i => x i * y i

def mul (A : Matrix n) (x e : Vec n) : Vec n := fun i => dot (A i) x + e i

structure DetectionKey (n : Nat) where
  secret : Vec n
  gamma : Nat

structure Master (n M : Nat) where
  rho : Seed
  dk : Fin M → DetectionKey n
  error : Fin M → Vec n

/-- The server index separates KDF calls. Only the projection dk m goes to m. -/
def derive (root : Seed) (matrixSeed : Seed → Seed)
    (expand : Seed → Fin M → Vec n × Vec n) (gamma : Fin M → Nat) : Master n M :=
  ⟨matrixSeed root, fun m => ⟨(expand root m).1, gamma m⟩, fun m => (expand root m).2⟩

structure FmdPublicKey (n M : Nat) where
  rho : Seed
  gamma : Fin M → Nat
  t : Fin M → Vec n

structure Coins (n M : Nat) where
  r : Vec n
  f : Vec n
  dither : Fin M → Int

structure Tag (n M : Nat) where
  u : Vec n
  v : Fin M → Int

variable (matrix : Seed → Matrix n) (pad : Fin M → Vec n → Int)

def publicKey (k : Master n M) : FmdPublicKey n M :=
  ⟨k.rho, fun m => (k.dk m).gamma, fun m => mul (matrix k.rho) (k.dk m).secret (k.error m)⟩

def flag (pk : FmdPublicKey n M) (c : Coins n M) : Tag n M :=
  let u := mul (fun i j => matrix pk.rho j i) c.r c.f
  ⟨u, fun m => dot c.r (pk.t m) + pad m u + c.dither m⟩

def width (q gamma : Nat) := q / 2 ^ gamma

def accepts (q gamma : Nat) (residual : Int) : Bool :=
  decide (residual % (q : Int) < (width q gamma : Int))

def test (q : Nat) (m : Fin M) (dk : DetectionKey n) (t : Tag n M) : Bool :=
  accepts q dk.gamma (t.v m - pad m t.u - dot dk.secret t.u)

def noise (k : Master n M) (c : Coins n M) (m : Fin M) :=
  dot c.r (k.error m) - dot (k.dk m).secret c.f

private theorem sumSwap (f : Fin n → Fin n → Int) :
    qsumInt n (fun i => qsumInt n (f i)) = qsumInt n (fun j => qsumInt n (fun i => f i j)) := by
  suffices ∀ (a : Nat) (g : Fin a → Fin n → Int),
      qsumInt a (fun i => qsumInt n (g i)) = qsumInt n (fun j => qsumInt a (fun i => g i j)) from
    this n f
  intro a g
  induction a with
  | zero => simp [qsumInt]
  | succ a ih =>
    simp only [qsumInt]
    rw [ih (fun i => g i.castSucc), ← qsumInt_add]

private theorem expandDot (A : Matrix n) (r s e : Vec n) :
    dot r (mul A s e) =
      qsumInt n (fun i => qsumInt n (fun j => r i * (A i j * s j))) + dot r e := by
  simp only [dot, mul, Int.mul_add, qsumInt_add, qsumInt_mul_left]

theorem test_flag (q : Nat) (k : Master n M) (c : Coins n M) (m : Fin M) :
    test pad q m (k.dk m) (flag matrix pad (publicKey matrix k) c) =
      accepts q (k.dk m).gamma (c.dither m + noise k c m) := by
  simp only [test, flag, publicKey, noise, expandDot]
  rw [sumSwap (fun i j => c.r i * (matrix k.rho i j * (k.dk m).secret j))]
  have h (i j : Fin n) : c.r i * (matrix k.rho i j * (k.dk m).secret j) =
      (k.dk m).secret j * (matrix k.rho i j * c.r i) := by
    simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  simp only [h]
  congr 1
  omega

/-- A guard of b on each edge tolerates every error of magnitude at most b,
including negative wrap in the transmitted share and in the mask. -/
theorem guarded_complete (q : Nat) (k : Master n M) (c : Coins n M) (b : Fin M → Nat)
    (hNoise : ∀ m, (noise k c m).natAbs ≤ b m)
    (hDither : ∀ m, (b m : Int) ≤ c.dither m ∧
      c.dither m + b m < (width q (k.dk m).gamma : Int)) :
    ∀ m, test pad q m (k.dk m) (flag matrix pad (publicKey matrix k) c) = true := by
  intro m
  rw [test_flag, accepts, decide_eq_true_eq]
  have he := hNoise m
  have hd := hDither m
  have hw : width q (k.dk m).gamma ≤ q := Nat.div_le_self _ _
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

/-- Per-coordinate infinity norm bound with a quarter-bucket guard. -/
theorem multikey_fmd_zero_false_negative (q : Nat) (k : Master n M) (c : Coins n M)
    (hNoise : ∀ m, (noise k c m).natAbs < q / 2 ^ ((k.dk m).gamma + 2))
    (hDither : ∀ m, let b := q / 2 ^ ((k.dk m).gamma + 2)
                    (b : Int) ≤ c.dither m ∧ c.dither m + b < (width q (k.dk m).gamma : Int)) :
    ∀ m, test pad q m (k.dk m) (flag matrix pad (publicKey matrix k) c) = true :=
  guarded_complete matrix pad q k c _ (fun m => Nat.le_of_lt (hNoise m)) hDither

def Short (x : Vec n) := ∀ i, (x i).natAbs ≤ 2

private theorem shortDot {x y : Vec n} (hx : Short x) (hy : Short y) :
    (dot x y).natAbs ≤ n * 4 := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ a ih =>
    have hi := ih (x := fun i => x i.castSucc) (y := fun i => y i.castSucc)
      (fun i => hx i.castSucc) (fun i => hy i.castSucc)
    have hl := Nat.mul_le_mul (hx (Fin.last a)) (hy (Fin.last a))
    simp only [dot, qsumInt, Nat.succ_mul] at hi ⊢
    refine Nat.le_trans (Int.natAbs_add_le _ _) ?_
    rw [Int.natAbs_mul]
    omega

/-- Rust uses the tighter worst-case CBD₂ guard, allowing almost a whole
bucket of dither. All four small vectors have coefficients in [-2,2]. -/
theorem cbd2_complete (k : Master n M) (c : Coins n M)
    (hs : ∀ m, Short (k.dk m).secret) (he : ∀ m, Short (k.error m))
    (hr : Short c.r) (hf : Short c.f)
    (hd : ∀ m, ((n * 8 : Nat) : Int) ≤ c.dither m ∧
       c.dither m + ((n * 8 : Nat) : Int) < (width (2^32) (k.dk m).gamma : Int)) :
    ∀ m, test pad (2^32) m (k.dk m) (flag matrix pad (publicKey matrix k) c) = true := by
  apply guarded_complete matrix pad _ k c (fun _ => n * 8) _ hd
  intro m
  have h₁ := shortDot hr (he m)
  have h₂ := shortDot (hs m) hf
  unfold noise
  omega

#assert_std_axioms sumSwap expandDot test_flag guarded_complete
  multikey_fmd_zero_false_negative shortDot cbd2_complete

/-! ## Exact finite games for false positives

Order the mirrors being intersected in a list, each with its own width.
The nested sums draw a fresh full-width residual for each mirror. Repeating
the same mirror's reply does not provide another such draw. -/

private theorem prefixCount (q w c : Nat) (hw : w ≤ q) :
    qsum q (fun x => if x.val < w then c else 0) = w * c := by
  induction q with
  | zero => simp [Nat.eq_zero_of_le_zero hw]
  | succ q ih =>
    by_cases h : w ≤ q
    · simp only [qsum_succ, Fin.val_castSucc, Fin.val_last, Nat.not_lt.mpr h, ↓reduceIte,
        Nat.add_zero, ih h]
    · have heq : w = q + 1 := by omega
      subst w
      simpa only [show (fun x : Fin (q+1) => if x.val < q+1 then c else 0) = (fun _ => c)
        from funext fun x => by simp [x.isLt]] using (qsum_const (q+1) c)

theorem single_mirror_count (q g c : Nat) :
    qsum q (fun x => if accepts q g x.val then c else 0) = width q g * c := by
  rw [← prefixCount q (width q g) c (Nat.div_le_self _ _)]
  apply qsum_congr
  intro x
  have hx := x.isLt
  simp [accepts, Int.emod_eq_of_lt (show 0 ≤ (x.val : Int) by omega)
    (show (x.val : Int) < q by omega)]

def intersectionCount (q : Nat) : List Nat → Nat
  | [] => 1
  | g :: gs => qsum q fun x => if accepts q g x.val then intersectionCount q gs else 0

/-- The fraction is exact, with positive denominator q^M. The one-element
list gives the single-server rate. No rounding of probabilities is involved. -/
theorem residual_count (k : Nat) (gs : List Nat)
    (h : ∀ g ∈ gs, g ≤ k) :
    0 < (2^k : Nat)^gs.length ∧
    intersectionCount (2^k) gs * 2^gs.sum = (2^k)^gs.length := by
  refine ⟨Nat.pow_pos (Nat.pow_pos (by decide)), ?_⟩
  induction gs with
  | nil => simp [intersectionCount]
  | cons g gs ih =>
    have hg := h g (by simp)
    have ht := ih (fun i hi => h i (by simp [hi]))
    have hw : width (2^k) g * 2^g = 2^k := by
      unfold width
      exact Nat.div_mul_cancel (Nat.pow_dvd_pow 2 hg)
    rw [intersectionCount, single_mirror_count, List.sum_cons, Nat.pow_add, List.length_cons,
        Nat.pow_succ, ← ht]
    calc
      _ = (intersectionCount (2^k) gs * 2^gs.sum) * (width (2^k) g * 2^g) := by ac_rfl
      _ = _ := by rw [hw]

/-- Over 4096 unrelated records a sole twelve-bit mirror expects one
candidate. Any one three-bit mirror in the four-way split expects 512. -/
#tooth tooth_single_server_low_fp_shrinks_anonymity_set :
    let cover := fun g => 4096 * intersectionCount (2^32) [g] / 2^32
    cover 12 = 1 ∧ cover 3 = 512 ∧ ¬ cover 3 ≤ cover 12 ∧
    intersectionCount (2^32) [3,3,3,3] * 4096 = (2^32)^4 := by
  simp only [intersectionCount, single_mirror_count, width]
  decide

#assert_std_axioms prefixCount single_mirror_count residual_count
  tooth_single_server_low_fp_shrinks_anonymity_set

/-- Subtracting a uniform mask permutes the residue space, whatever the
syndrome and secret dot product. -/
private def reflect (q : Nat) (z : Int) (x : Fin q) : Fin q :=
  ⟨((z - x.val) % (q : Int)).toNat, by
    have hq : (0 : Int) < q := by have := x.isLt; omega
    have := Int.emod_lt_of_pos (z - x.val) hq
    omega⟩

private theorem reflect_val (q : Nat) (z : Int) (x : Fin q) :
    ((reflect q z x).val : Int) = (z - x.val) % (q : Int) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by have := x.isLt; omega))

private theorem reflect_injective (q : Nat) (z : Int) : Function.Injective (reflect q z) := by
  have invol (x : Fin q) : reflect q z (reflect q z x) = x := by
    have h := reflect_val q z (reflect q z x)
    rw [reflect_val q z x, Int.sub_emod z _ (q : Int), Int.emod_emod, ← Int.sub_emod,
        show z - (z - x.val) = (x.val : Int) by omega, Int.emod_eq_of_lt (by omega) (by omega)] at h
    exact Fin.ext (Int.ofNat_inj.mp h)
  intro x y h
  rw [← invol x, h, invol y]

/-- Exactly count the actual test against an arbitrary fixed foreign flag.
The random input is just this server's pad at that fresh header. -/
theorem test_mass (q c : Nat) (t : Tag n M) (m : Fin M) (dk : DetectionKey n) :
    qsum q (fun x => if test (fun _ _ => x.val) q m dk t then c else 0) =
      width q dk.gamma * c := by
  let z := t.v m - dot dk.secret t.u
  rw [← single_mirror_count q dk.gamma c,
      ← qsum_perm q (fun x => if accepts q dk.gamma x.val then c else 0) (reflect q z) (reflect_injective q z)]
  apply qsum_congr
  intro x
  have h : t.v m - x.val - dot dk.secret t.u = z - x.val := by unfold z; omega
  simp only [test, accepts, reflect_val, Int.emod_emod, h]

def jointTrials (q : Nat) (dk : Fin M → DetectionKey n) (t : Tag n M) : List (Fin M) → Nat
  | [] => 1
  | m :: ms => qsum q fun x =>
      if test (fun _ _ => x.val) q m (dk m) t then jointTrials q dk t ms else 0

theorem jointTrials_count (q : Nat) (dk : Fin M → DetectionKey n) (t : Tag n M)
    (ms : List (Fin M)) :
    jointTrials q dk t ms = intersectionCount q (ms.map fun m => (dk m).gamma) := by
  induction ms with
  | nil => rfl
  | cons m ms ih => rw [jointTrials, test_mass, List.map_cons, intersectionCount, single_mirror_count, ih]

/-- Each mirror is sampled once. For every fixed foreign tag, under independent
uniform per-index pads, the joint hit probability is exactly 1/2^(sum gamma). -/
theorem multikey_fmd_intersection_exact_composite_rate (k : Nat)
    (dk : Fin M → DetectionKey n) (t : Tag n M) (h : ∀ m, (dk m).gamma ≤ k) :
    let gammas := (List.finRange M).map fun m => (dk m).gamma
    0 < (2^k : Nat)^M ∧
    jointTrials (2^k) dk t (List.finRange M) * 2^gammas.sum = (2^k)^M := by
  intro gammas
  rw [jointTrials_count]
  have valid : ∀ g ∈ gammas, g ≤ k := by
    intro g hg
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
    exact h i
  have len : gammas.length = M := by simp [gammas]
  have hc := residual_count k gammas valid
  rw [len] at hc
  exact hc

#assert_std_axioms reflect_val reflect_injective test_mass jointTrials_count
  multikey_fmd_intersection_exact_composite_rate

/-! ## One mirror, including the public transcript

An ideal pad of 32 bits per coefficient for each **other** public share
models its replacement by uniform words. XOR by the packed original shares
is a permutation of the joint random tape. The observer keeps its exact
unmasked share, its detection key, the whole directory key, the full flag
and the result. Sender coins are arbitrary and coupled identically. -/

abbrev Tape (n M : Nat) := BitVec (32*n*M)

def packShares (pk : FmdPublicKey n M) : Tape n M :=
  BitVec.ofNat _ (qsum M fun m => qsum n fun i =>
    (pk.t m i % 2^32).toNat * 2^(32*(n*m.val+i.val)))

def readShare (t : Tape n M) (m : Fin M) (i : Fin n) : Int :=
  ((t.toNat / 2^(32*(n*m.val+i.val))) % 2^32 : Nat)

def maskedKey (m : Fin M) (pk : FmdPublicKey n M) (t : Tape n M) : FmdPublicKey n M :=
  ⟨pk.rho, pk.gamma, fun j => if j = m then pk.t j else readShare (t ^^^ packShares pk) j⟩

def mirrorView (m : Fin M) (k : Master n M) (c : Coins n M) :
    Dist (2^(32*n*M)) (DetectionKey n × FmdPublicKey n M × Tag n M × Bool) :=
  fun w =>
    let pk := maskedKey m (publicKey matrix k) (BitVec.ofFin w)
    let t := flag matrix pad pk c
    (k.dk m, pk, t, test pad (2^32) m (k.dk m) t)

/-- Changing any of the other detection keys (and their errors) has zero
distinguishing advantage in the masked-public-share experiment. The public
seed, rate schedule and the observed mirror's key material stay fixed. -/
theorem single_mirror_view_independent_of_other_detection_keys_pRHL
    (m : Fin M) (a b : Master n M) (c : Coins n M)
    (hr : a.rho = b.rho) (hg : ∀ i, (a.dk i).gamma = (b.dk i).gamma)
    (hk : a.dk m = b.dk m) (he : a.error m = b.error m) :
    NonemptyPrhlTriple (2^(32*n*M)) (mirrorView matrix pad m a c)
      (mirrorView matrix pad m b c) Eq 0 := by
  let left := packShares (publicKey matrix a)
  let right := packShares (publicKey matrix b)
  let shift := fun w : Fin (2^(32*n*M)) => (BitVec.ofFin w ^^^ left ^^^ right).toFin
  have cancel (w : Fin (2^(32*n*M))) :
      BitVec.ofFin (shift w) ^^^ right = BitVec.ofFin w ^^^ left := by
    change (BitVec.ofFin w ^^^ left ^^^ right) ^^^ right = _
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  have inj : Function.Injective shift := by
    intro x y h
    have hx := cancel x
    rw [h, cancel y] at hx
    have hxy := congrArg (fun z => z ^^^ left) hx
    simpa [BitVec.xor_assoc] using congrArg BitVec.toFin hxy.symm
  refine ⟨Nat.pow_pos (by decide), prhl_bijection_zero_loss _ _ _ _ shift inj ?_⟩
  intro w
  have eq : maskedKey m (publicKey matrix a) (BitVec.ofFin w) =
      maskedKey m (publicKey matrix b) (BitVec.ofFin (shift w)) := by
    unfold maskedKey
    rw [cancel w]
    have heq : (publicKey matrix a).t m = (publicKey matrix b).t m := by
      simp only [publicKey, hr, hk, he]
    have geq : (publicKey matrix a).gamma = (publicKey matrix b).gamma := funext hg
    have req : (publicKey matrix a).rho = (publicKey matrix b).rho := hr
    rw [geq, req]
    congr 1
    funext j
    by_cases h : j = m
    · subst j
      simp [heq]
    · simp [h, left]
  simp only [mirrorView, eq, hk]

#assert_std_axioms single_mirror_view_independent_of_other_detection_keys_pRHL

end Dsig.Crypto.PqMultiKeyFmd
