-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Prelude.ProbabilisticRelationalHoare
import Dsig.Tooth

/-!
# Split-key fuzzy detection for named payments

One wallet root supplies a short secret and an error for each mirror. A sender
uses only the public vectors and coins expanded from a seed. The shared header uses
the transpose of the key-generation matrix. In the ring implementation this matrix
is symmetric, with entry ±a[(i+j) mod n] from the seeded polynomial a.

The first three sections use integer lifts of the products and an arbitrary pad
function. Completeness is deterministic there, and the rates count the pad values
under which a fixed tag is accepted.

`Suite` is the scheme on the wire as `pq_multikey_fmd.rs` computes it. Each hash
the Rust evaluates is a field with the same inputs, words are reduced modulo 2^32,
and `wire_test` carries the first sections over. Over that scheme:

* `wire_complete`: every mirror accepts a flag for its own key. The hypothesis
  `Suite.Cbd2` is the range of `short` and of `dither`.
* `foreign_flag_exact_composite_rate`: a flag made for another directory key passes
  all M mirrors of this key in exactly q^M / 2^(Σγ) of the q^M ways to draw the
  mask oracle's answers at this key's M points.
* `coalition_key_isolation`: the view of the mirrors in J, with the public key and a
  flag, changes by at most the sum of four losses when the key of a mirror outside
  J is replaced by a fresh one. The losses are `ExpandPseudorandom`, the PRF
  assumption on the key derivation at two tests (`PrfExpand` and `PrfExpandOthers`
  are those two instances), and `DecisionRingLwe` (twice).
* `detection_ambiguity_cpa`: the advantage in the experiment (t,d)-DA-CPA of
  ePrint 2025/2072, section 3.1, played over `Suite.send` and `Suite.test`. The
  hypothesis `FlagHidden` is stated once per recipient.
* `own_residual_near_bucket`: one mirror's residual on a true flag is within the
  two guard strips of uniform on its bucket, when the dither is uniform on its
  range independently of the noise (`DitherUniform`).

Each hypothesis is a bound for the given tapes and distinguisher. None is derived
here from a lattice problem and no parameter set is estimated. No statement covers
a mirror that drops hits, a sender who can query a mirror's test, or a recipient
who reacts to a flag before `SenderChecked`.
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

/-- What one mirror holds: its subkey seed, the short vector expanded from it, and its rate. -/
structure DetectionKey (n : Nat) where
  seed : Seed
  secret : Vec n
  gamma : Nat

structure Master (n M : Nat) where
  rho : Seed
  dk : Fin M → DetectionKey n
  error : Fin M → Vec n

/-- Key derivation of `MultiKeyFmdSecret`. The count, the rates and the server index enter the
matrix seed and both subkeys of every server. `subkey` returns the seed of the secret and the seed
of the error. Only the projection dk m goes to mirror m. -/
def derive (root : Seed) (matrixSeed : Seed → Nat → (Fin M → Nat) → Seed)
    (subkey : Seed → Nat → (Fin M → Nat) → Fin M → Seed × Seed)
    (secretOf errorOf : Seed → Vec n) (gamma : Fin M → Nat) : Master n M :=
  ⟨matrixSeed root M gamma,
    fun m => ⟨(subkey root M gamma m).1, secretOf (subkey root M gamma m).1, gamma m⟩,
    fun m => errorOf (subkey root M gamma m).2⟩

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

/-- The public products cancel: what mirror m subtracts from its share leaves its dither and its noise. -/
theorem residual_flag (k : Master n M) (c : Coins n M) (m : Fin M) :
    (flag matrix pad (publicKey matrix k) c).v m - pad m (flag matrix pad (publicKey matrix k) c).u -
        dot (k.dk m).secret (flag matrix pad (publicKey matrix k) c).u =
      c.dither m + noise k c m := by
  simp only [flag, publicKey, noise, expandDot]
  rw [sumSwap (fun i j => c.r i * (matrix k.rho i j * (k.dk m).secret j))]
  have h (i j : Fin n) : c.r i * (matrix k.rho i j * (k.dk m).secret j) =
      (k.dk m).secret j * (matrix k.rho i j * c.r i) := by
    simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  simp only [h]
  omega

theorem test_flag (q : Nat) (k : Master n M) (c : Coins n M) (m : Fin M) :
    test pad q m (k.dk m) (flag matrix pad (publicKey matrix k) c) =
      accepts q (k.dk m).gamma (c.dither m + noise k c m) := by
  unfold test
  rw [residual_flag]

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

#assert_std_axioms sumSwap expandDot residual_flag test_flag guarded_complete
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

#assert_std_axioms prefixCount single_mirror_count residual_count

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

/-- One mirror that holds the whole twelve-bit rate against four mirrors that hold three bits each.
For any keys at those rates and any fixed tags, the test of the sole mirror passes 2^32 of 4096 · 2^32
(record, pad) draws: one expected candidate among 4096 unrelated records, which is all the recipient
itself learns. The test of each mirror of the split passes 512 · 2^32, and the four tests together
(2^32)^4 of 4096 · (2^32)^4. -/
#tooth tooth_single_server_low_fp_shrinks_anonymity_set :
    ∀ (n : Nat) (sole : Fin 1 → DetectionKey n) (split : Fin 4 → DetectionKey n)
      (t₁ : Tag n 1) (t₄ : Tag n 4) (m : Fin 4),
      (sole 0).gamma = 12 → (∀ j, (split j).gamma = 3) →
      4096 * jointTrials (2^32) sole t₁ [0] = 1 * 2^32 ∧
      4096 * jointTrials (2^32) split t₄ [m] = 512 * 2^32 ∧
      jointTrials (2^32) split t₄ [0, 1, 2, 3] * 4096 = (2^32)^4 := by
  intro n sole split t₁ t₄ m hs hk
  simp only [jointTrials_count, List.map_cons, List.map_nil, hs, hk, intersectionCount,
    single_mirror_count, width]
  decide

#assert_std_axioms reflect_val reflect_injective test_mass jointTrials_count
  multikey_fmd_intersection_exact_composite_rate tooth_single_server_low_fp_shrinks_anonymity_set

/-! ## The scheme on the wire

`Suite` names every hash of `pq_multikey_fmd.rs` with the inputs the Rust absorbs:

| field | Rust |
|---|---|
| `matrixSeed root M γ` | `hash("rho", root, count, gammas)` |
| `subkey root M γ m` | `hash("secret", root, count, gammas, m)`, `hash("error", root, count, gammas, m)` |
| `secretOf`, `errorOf`, `rOf`, `fOf` | `short("s", ·)`, `short("e", ·)`, `short("r", ·)`, `short("f", ·)` |
| `matrix rho` | `Matrix::new(rho)` |
| `digest pk` | `hash("directory", pk.to_bytes())` |
| `coinSeed seed digest payment` | `hash("coins", seed, pk.digest, payment)` |
| `dither coins m γ_m` | `dither(coins, m, gammas[m])` |
| `mask digest M γ m u payment` | `pad(mask_key(pk.digest, count, gammas, m), header_hash(u), payment)` |

Words on the wire are residues modulo 2^32. -/

structure Suite (n M : Nat) where
  matrixSeed : Seed → Nat → (Fin M → Nat) → Seed
  subkey : Seed → Nat → (Fin M → Nat) → Fin M → Seed × Seed
  secretOf : Seed → Vec n
  errorOf : Seed → Vec n
  matrix : Seed → Matrix n
  digest : FmdPublicKey n M → Seed
  coinSeed : Seed → Seed → Seed → Seed
  rOf : Seed → Vec n
  fOf : Seed → Vec n
  dither : Seed → Fin M → Nat → Int
  mask : Seed → Nat → (Fin M → Nat) → Fin M → Vec n → Seed → Int

def word (x : Int) := x % (2^32 : Int)

def wireKey (pk : FmdPublicKey n M) : FmdPublicKey n M :=
  { pk with t := fun m i => word (pk.t m i) }

def wireTag (t : Tag n M) : Tag n M :=
  ⟨fun i => word (t.u i), fun m => word (t.v m)⟩

variable (suite : Suite n M)

def Suite.keys (root : Seed) (g : Fin M → Nat) : Master n M :=
  derive root suite.matrixSeed suite.subkey suite.secretOf suite.errorOf g

/-- The sender's coins for one flag: `r`, `f` and one dither per mirror at that mirror's rate. -/
def Suite.coins (pk : FmdPublicKey n M) (payment seed : Seed) : Coins n M :=
  ⟨suite.rOf (suite.coinSeed seed (suite.digest pk) payment),
    suite.fOf (suite.coinSeed seed (suite.digest pk) payment),
    fun m => suite.dither (suite.coinSeed seed (suite.digest pk) payment) m (pk.gamma m)⟩

def Suite.pads (pk : FmdPublicKey n M) (payment : Seed) (m : Fin M) (u : Vec n) : Int :=
  suite.mask (suite.digest pk) M pk.gamma m (fun i => word (u i)) payment

/-- `FmdTag::flag_with_seed`. -/
def Suite.send (pk : FmdPublicKey n M) (payment seed : Seed) : Tag n M :=
  wireTag (flag suite.matrix (suite.pads pk payment) pk (suite.coins pk payment seed))

/-- The residual of `ServerDetectionKey::test_for`: the mirror's share, less the pad of its own
directory key, schedule and index at this header and payment, less its secret's product with the
header. -/
def Suite.residual (pk : FmdPublicKey n M) (payment : Seed) (m : Fin M) (dk : DetectionKey n)
    (t : Tag n M) : Int :=
  word (t.v m - suite.pads pk payment m t.u - dot dk.secret t.u)

/-- `ServerDetectionKey::test_for`: the top γ bits of the residual are zero. -/
def Suite.test (pk : FmdPublicKey n M) (payment : Seed) (m : Fin M) (dk : DetectionKey n)
    (t : Tag n M) : Bool :=
  accepts (2^32) dk.gamma (suite.residual pk payment m dk t)

private theorem two32 : ((2^32 : Nat) : Int) = (2^32 : Int) := by decide

private theorem word_word (x : Int) : word (word x) = word x := Int.emod_emod _ _

private theorem word_add2 {a a' p d : Int} (h : word a = word a') :
    word (a + p + d) = word (a' + p + d) := by
  unfold word at *
  omega

private theorem word_sub3 {a a' p d d' : Int} (ha : word a = word a') (hd : word d = word d') :
    word (word a - p - d) = word (a' - p - d') := by
  unfold word at *
  omega

private theorem word_step {A A' x y y' : Int} (hA : word A = word A') (hy : word y = word y') :
    word (A + x * y) = word (A' + x * y') := by
  unfold word at *
  rw [Int.add_emod A (x * y), Int.mul_emod x y, hA, hy, ← Int.mul_emod x y',
    ← Int.add_emod A' (x * y')]

private theorem word_dot_congr (x y y' : Vec n) (h : ∀ i, word (y i) = word (y' i)) :
    word (dot x y) = word (dot x y') := by
  induction n with
  | zero => rfl
  | succ a ih =>
    exact word_step (x := x (Fin.last a))
      (ih (fun i => x i.castSucc) (fun i => y i.castSucc) (fun i => y' i.castSucc)
        (fun i => h i.castSucc))
      (h (Fin.last a))

private theorem accepts_word (gamma : Nat) (x : Int) :
    accepts (2^32) gamma (word x) = accepts (2^32) gamma x := by
  unfold accepts word
  rw [two32, Int.emod_emod]

/-- On the wire, mirror m's residual for a flag made for its own key is its dither plus its noise,
reduced. Reduction of the public rows, of the header and of the shares changes nothing. -/
theorem wire_residual (k : Master n M) (payment seed : Seed) (m : Fin M) :
    suite.residual (wireKey (publicKey suite.matrix k)) payment m (k.dk m)
        (suite.send (wireKey (publicKey suite.matrix k)) payment seed) =
      word ((suite.coins (wireKey (publicKey suite.matrix k)) payment seed).dither m +
        noise k (suite.coins (wireKey (publicKey suite.matrix k)) payment seed) m) := by
  let pk := wireKey (publicKey suite.matrix k)
  let c := suite.coins pk payment seed
  let P := suite.pads pk payment
  let T := flag suite.matrix P (publicKey suite.matrix k) c
  have lift : T.v m - P m T.u - dot (k.dk m).secret T.u = c.dither m + noise k c m :=
    residual_flag suite.matrix P k c m
  have hv : word (dot c.r (fun i => word ((publicKey suite.matrix k).t m i)) + P m T.u + c.dither m) =
      word (dot c.r ((publicKey suite.matrix k).t m) + P m T.u + c.dither m) :=
    word_add2 (word_dot_congr _ _ _ (fun i => word_word _))
  have hd : word (dot (k.dk m).secret (fun i => word (T.u i))) = word (dot (k.dk m).secret T.u) :=
    word_dot_congr _ _ _ (fun i => word_word _)
  have hp : P m (fun i => word (T.u i)) = P m T.u := by
    show suite.mask (suite.digest pk) M pk.gamma m (fun i => word (word (T.u i))) payment =
      suite.mask (suite.digest pk) M pk.gamma m (fun i => word (T.u i)) payment
    simp only [word_word]
  show word (word (dot c.r (fun i => word ((publicKey suite.matrix k).t m i)) + P m T.u + c.dither m) -
      P m (fun i => word (T.u i)) - dot (k.dk m).secret (fun i => word (T.u i))) =
    word (c.dither m + noise k c m)
  rw [hp, ← lift]
  exact word_sub3 hv hd

/-- The wire test on the wire flag is the integer test on the integer flag. -/
theorem wire_test (k : Master n M) (payment seed : Seed) (m : Fin M) :
    suite.test (wireKey (publicKey suite.matrix k)) payment m (k.dk m)
        (suite.send (wireKey (publicKey suite.matrix k)) payment seed) =
      test (suite.pads (wireKey (publicKey suite.matrix k)) payment) (2^32) m (k.dk m)
        (flag suite.matrix (suite.pads (wireKey (publicKey suite.matrix k)) payment)
          (publicKey suite.matrix k) (suite.coins (wireKey (publicKey suite.matrix k)) payment seed)) := by
  unfold Suite.test test
  rw [wire_residual, accepts_word, residual_flag]

/-- What `short` and `dither` return for every input: CBD₂ coefficients, and at a supported rate a
dither inside the bucket with both guard strips of 8n removed. -/
structure Suite.Cbd2 : Prop where
  secretShort : ∀ s, Short (suite.secretOf s)
  errorShort : ∀ s, Short (suite.errorOf s)
  rShort : ∀ s, Short (suite.rOf s)
  fShort : ∀ s, Short (suite.fOf s)
  ditherGuarded : ∀ c m gamma, gamma ≤ 8 →
    ((n * 8 : Nat) : Int) ≤ suite.dither c m gamma ∧
      suite.dither c m gamma + ((n * 8 : Nat) : Int) < (width (2^32) gamma : Int)

/-- Zero false negatives on the wire: for every root, schedule of supported rates, payment and sender
seed, every mirror accepts the flag made for its key. -/
theorem wire_complete (ok : suite.Cbd2) (root payment seed : Seed) (g : Fin M → Nat)
    (hg : ∀ m, g m ≤ 8) (m : Fin M) :
    suite.test (wireKey (publicKey suite.matrix (suite.keys root g))) payment m
      ((suite.keys root g).dk m)
      (suite.send (wireKey (publicKey suite.matrix (suite.keys root g))) payment seed) = true := by
  rw [wire_test]
  exact cbd2_complete suite.matrix _ (suite.keys root g) _ (fun _ => ok.secretShort _)
    (fun _ => ok.errorShort _) (ok.rShort _) (ok.fShort _)
    (fun j => ok.ditherGuarded _ j (g j) (hg j)) m

/-- `FmdTag::verify_sender`: equality with the flag recomputed from the seed, on the whole wire image.
The recipient runs it with the seed it recovers from the authenticated note. -/
def SenderChecked (pk : FmdPublicKey n M) (payment seed : Seed) (posted : Tag n M) : Prop :=
  posted = suite.send pk payment seed

/-- A posted flag that passes the recipient's check is one that each of its mirrors accepted. -/
theorem sender_checked_accepted (ok : suite.Cbd2) (root payment seed : Seed) (g : Fin M → Nat)
    (hg : ∀ m, g m ≤ 8) (posted : Tag n M)
    (checked : SenderChecked suite (wireKey (publicKey suite.matrix (suite.keys root g)))
      payment seed posted) (m : Fin M) :
    suite.test (wireKey (publicKey suite.matrix (suite.keys root g))) payment m
      ((suite.keys root g).dk m) posted = true := by
  rw [show posted = _ from checked]
  exact wire_complete suite ok root payment seed g hg m

#assert_std_axioms two32 word_word word_add2 word_sub3 word_step word_dot_congr accepts_word
  wire_residual wire_test wire_complete sender_checked_accepted

/-! ## Flags for another key, with the mask as an oracle

A mirror's pad is the mask at its own directory digest and index. A sender who flags another key
evaluates the mask at that key's digest only. `Suite.program` fixes the answer at one digest and
index and leaves every other point as it was; summing over the answer is the uniform draw of the
oracle at that point. A sender who holds this key can evaluate its points: that is how a flag for
this key is made, and no statement here limits such a sender. -/

open Classical in
/-- The suite whose mask answers `x` at directory digest `dg` and mirror `m`, at every header and
payment. -/
noncomputable def Suite.program (dg : Seed) (m : Fin M) (x : Int) : Suite n M :=
  { suite with
    mask := fun d c g j u p => if d = dg ∧ j = m then x else suite.mask d c g j u p }

theorem program_send {dg : Seed} {m : Fin M} {x : Int} {other : FmdPublicKey n M}
    (h : suite.digest other ≠ dg) (payment seed : Seed) :
    (suite.program dg m x).send other payment seed = suite.send other payment seed := by
  have hp : (suite.program dg m x).pads other payment = suite.pads other payment := by
    funext j u
    simp only [Suite.pads, Suite.program, h, false_and, ↓reduceIte]
  show wireTag (flag suite.matrix ((suite.program dg m x).pads other payment) other
    (suite.coins other payment seed)) = _
  rw [hp]
  rfl

theorem program_residual (pk : FmdPublicKey n M) (payment : Seed) (m : Fin M) (x : Int)
    (dk : DetectionKey n) (t : Tag n M) :
    (suite.program (suite.digest pk) m x).residual pk payment m dk t =
      word (t.v m - x - dot dk.secret t.u) := by
  simp only [Suite.residual, Suite.pads, Suite.program, eq_self, and_self, ↓reduceIte]

/-- The mirrors in the list test one flag made for `other`. For each mirror in turn the oracle's
answer at that mirror's point is drawn, the flag is made and the test is run under the oracle so
far. The value is the number of draws on which every mirror accepts. -/
noncomputable def programmedHits (pk other : FmdPublicKey n M) (payment seed : Seed)
    (dk : Fin M → DetectionKey n) : Suite n M → List (Fin M) → Nat
  | _, [] => 1
  | s, m :: ms => qsum (2^32) fun x =>
      if (s.program (s.digest pk) m x.val).test pk payment m (dk m)
          ((s.program (s.digest pk) m x.val).send other payment seed)
      then programmedHits pk other payment seed dk (s.program (s.digest pk) m x.val) ms else 0

theorem programmedHits_count (pk other : FmdPublicKey n M) (payment seed : Seed)
    (dk : Fin M → DetectionKey n) (ms : List (Fin M)) :
    ∀ s : Suite n M, s.digest other ≠ s.digest pk →
      programmedHits pk other payment seed dk s ms =
        jointTrials (2^32) dk (s.send other payment seed) ms := by
  induction ms with
  | nil => intro s _; rfl
  | cons m ms ih =>
    intro s hne
    show (qsum (2^32) fun x =>
        if (s.program (s.digest pk) m x.val).test pk payment m (dk m)
            ((s.program (s.digest pk) m x.val).send other payment seed)
        then programmedHits pk other payment seed dk (s.program (s.digest pk) m x.val) ms else 0) =
      qsum (2^32) fun x =>
        if test (fun _ _ => (x.val : Int)) (2^32) m (dk m) (s.send other payment seed)
        then jointTrials (2^32) dk (s.send other payment seed) ms else 0
    apply qsum_congr
    intro x
    rw [ih (s.program (s.digest pk) m x.val) hne, program_send s hne]
    unfold Suite.test test
    rw [program_residual, accepts_word]

/-- False positives over the functions the mirrors run. A flag made for any directory key whose
digest differs from this key's, at any payment and sender seed, passes all M mirrors of this key
on exactly (2^32)^M / 2^(Σγ) of the (2^32)^M draws of the oracle at this key's M points. -/
theorem foreign_flag_exact_composite_rate (pk other : FmdPublicKey n M)
    (distinct : suite.digest other ≠ suite.digest pk) (payment seed : Seed)
    (dk : Fin M → DetectionKey n) (h : ∀ m, (dk m).gamma ≤ 32) :
    programmedHits pk other payment seed dk suite (List.finRange M) *
        2 ^ ((List.finRange M).map fun m => (dk m).gamma).sum = (2^32)^M := by
  rw [programmedHits_count pk other payment seed dk (List.finRange M) suite distinct]
  exact (multikey_fmd_intersection_exact_composite_rate 32 dk _ h).2

#assert_std_axioms program_send program_residual programmedHits_count
  foreign_flag_exact_composite_rate

/-! ## Isolation of one mirror's key from a coalition of the others

All losses below count accepting tapes. Divide by T for probabilities. The samplers, the
distinguishing algorithm and the bounds are parameters. The hypotheses concern this ring and KDF,
including the auxiliary information given to the algorithm. No concrete parameter estimate follows
from them. -/

/-- The observer sees the real public key, the posted flag and precisely the requested detection
keys, each with its subkey seed. The sender seed stays inside the experiment. -/
structure View (n M : Nat) where
  keys : Fin M → Option (DetectionKey n)
  pk : FmdPublicKey n M
  payment : Seed
  posted : Tag n M

def observe (J : Fin M → Bool) (k : Master n M) (pk : FmdPublicKey n M)
    (payment seed : Seed) : View n M :=
  ⟨fun j => if J j then some (k.dk j) else none, pk, payment, suite.send pk payment seed⟩

structure Draw (n M : Nat) where
  root : Seed
  payment : Seed
  sender : Seed
  independent : Master n M
  freshSeed : Seed
  freshSecret : Vec n
  freshError : Vec n
  uniformShare : Vec n
  foreign : Master n M

def replaceKey (k : Master n M) (m : Fin M) (d : Draw n M) : Master n M :=
  { k with
    dk := fun j => if j = m then ⟨d.freshSeed, d.freshSecret, (k.dk j).gamma⟩ else k.dk j
    error := fun j => if j = m then d.freshError else k.error j }

/-- The public key with the row of mirror m replaced. -/
def withRow (pk : FmdPublicKey n M) (m : Fin M) (row : Vec n) : FmdPublicKey n M :=
  { pk with t := fun j => if j = m then row else pk.t j }

/-- Once the row of mirror m is replaced, the public key no longer depends on that mirror's key. -/
theorem withRow_replaceKey (k : Master n M) (m : Fin M) (d : Draw n M) (row : Vec n) :
    withRow (publicKey matrix (replaceKey k m d)) m row = withRow (publicKey matrix k) m row := by
  have hg : (fun j => ((replaceKey k m d).dk j).gamma) = fun j => (k.dk j).gamma := by
    funext j
    by_cases h : j = m
    · simp only [replaceKey, h, eq_self, ↓reduceIte]
    · simp only [replaceKey, h, ↓reduceIte]
  have ht : (fun j => if j = m then row else
        mul (matrix k.rho) ((replaceKey k m d).dk j).secret ((replaceKey k m d).error j)) =
      fun j => if j = m then row else mul (matrix k.rho) (k.dk j).secret (k.error j) := by
    funext j
    by_cases h : j = m
    · simp only [h, eq_self, ↓reduceIte]
    · simp only [replaceKey, h, ↓reduceIte]
  show FmdPublicKey.mk k.rho (fun j => ((replaceKey k m d).dk j).gamma)
      (fun j => if j = m then row else
        mul (matrix k.rho) ((replaceKey k m d).dk j).secret ((replaceKey k m d).error j)) =
    FmdPublicKey.mk k.rho (fun j => (k.dk j).gamma)
      (fun j => if j = m then row else mul (matrix k.rho) (k.dk j).secret (k.error j))
  rw [hg, ht]

theorem observe_keys (J : Fin M → Bool) (k k' : Master n M) (pk : FmdPublicKey n M)
    (payment seed : Seed) (same : ∀ j, J j = true → k.dk j = k'.dk j) :
    observe suite J k pk payment seed = observe suite J k' pk payment seed := by
  have keys : (fun j => if J j then some (k.dk j) else none) =
      fun j => if J j then some (k'.dk j) else none := by
    funext j
    by_cases h : J j = true
    · simp only [h, ↓reduceIte, same j h]
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
  show View.mk (fun j => if J j then some (k.dk j) else none) pk payment
      (suite.send pk payment seed) =
    View.mk (fun j => if J j then some (k'.dk j) else none) pk payment (suite.send pk payment seed)
  rw [keys]

variable {T : Nat} (tapes : Dist T (Draw n M)) (g : Fin M → Nat)
  (J : Fin M → Bool) (m : Fin M) (D : View n M → Bool)

def transcript (master : Draw n M → Master n M) : Dist T (View n M) := fun i =>
  observe suite J (master (tapes i)) (wireKey (publicKey suite.matrix (master (tapes i))))
    (tapes i).payment (tapes i).sender

def derived (d : Draw n M) := suite.keys d.root g

/-- The PRF experiment substitutes jointly sampled independent seeds, CBD keys, errors and matrix
seed, for this entire schedule including the count. -/
def PrfExpand (loss : Nat) : Prop :=
  natAbsDiff ((transcript suite tapes J (derived suite g)).mass D)
    ((transcript suite tapes J Draw.independent).mass D) ≤ loss

/-- The same substitution with the key and error of mirror m already replaced by the fresh draw. -/
def PrfExpandOthers (loss : Nat) : Prop :=
  natAbsDiff ((transcript suite tapes J (fun d => replaceKey (derived suite g d) m d)).mass D)
    ((transcript suite tapes J (fun d => replaceKey d.independent m d)).mass D) ≤ loss

/-! Both substitutions are one experiment on the root's expansion, asked at two tests. -/

/-- What a test of the root's expansion sees besides the master: the payment, the sender seed and
the fresh key and error that replace one mirror's. Neither the root nor the independent master. -/
structure Side (n : Nat) where
  payment : Seed
  sender : Seed
  freshSeed : Seed
  freshSecret : Vec n
  freshError : Vec n

def Draw.side (d : Draw n M) : Side n :=
  ⟨d.payment, d.sender, d.freshSeed, d.freshSecret, d.freshError⟩

/-- A master on each tape, with the tape's other coins. -/
def expansion (master : Draw n M → Master n M) : Dist T (Master n M × Side n) := fun i =>
  (master (tapes i), (tapes i).side)

/-- Pseudorandomness of the key derivation from the root, for one test that also sees the coins of
`Side`: on the given tapes, the test passes as often on the derived master as on the independent
one, up to the loss. The PRF assumption on `Suite.keys`, at that test; nothing here derives it. -/
def ExpandPseudorandom (E : Master n M × Side n → Bool) (loss : Nat) : Prop :=
  natAbsDiff ((expansion tapes (derived suite g)).mass E)
    ((expansion tapes Draw.independent).mass E) ≤ loss

/-- Build the public key and the flag from a master and ask `D` of the coalition's view. -/
def viewTest (x : Master n M × Side n) : Bool :=
  D (observe suite J x.1 (wireKey (publicKey suite.matrix x.1)) x.2.payment x.2.sender)

/-- `replaceKey` over the coins it reads. -/
def withFresh (k : Master n M) (s : Side n) : Master n M :=
  { k with
    dk := fun j => if j = m then ⟨s.freshSeed, s.freshSecret, (k.dk j).gamma⟩ else k.dk j
    error := fun j => if j = m then s.freshError else k.error j }

theorem replaceKey_eq_withFresh (k : Master n M) (d : Draw n M) :
    replaceKey k m d = withFresh m k d.side := rfl

/-- Replace mirror m's key and error by the fresh ones, then build the view. -/
def replacedTest (x : Master n M × Side n) : Bool :=
  viewTest suite J D (withFresh m x.1 x.2, x.2)

/-- `PrfExpand` is the expansion experiment at `viewTest`. -/
theorem prfExpand_of_expand {loss : Nat}
    (h : ExpandPseudorandom suite tapes g (viewTest suite J D) loss) :
    PrfExpand suite tapes g J D loss := h

/-- `PrfExpandOthers` is the same experiment at `replacedTest`: replacing mirror m's key is part of
the test, so it asks nothing of the derivation that `PrfExpand` does not. -/
theorem prfExpandOthers_of_expand {loss : Nat}
    (h : ExpandPseudorandom suite tapes g (replacedTest suite J m D) loss) :
    PrfExpandOthers suite tapes g J m D loss := h

/-- The decision Ring-LWE challenge for the row of mirror m under the given keys: that row of the
public key is replaced by uniform words, and the directory digest, coins, pads and flag are
recomputed from the challenge key. -/
def uniformRow (master : Draw n M → Master n M) : Dist T (View n M) := fun i =>
  observe suite J (master (tapes i))
    (wireKey (withRow (publicKey suite.matrix (master (tapes i))) m (tapes i).uniformShare))
    (tapes i).payment (tapes i).sender

def DecisionRingLwe (master : Draw n M → Master n M) (loss : Nat) : Prop :=
  J m = false → natAbsDiff ((transcript suite tapes J master).mass D)
    ((uniformRow suite tapes J m master).mass D) ≤ loss

/-- With the row of mirror m uniform and its key outside the coalition, the experiment does not
depend on that mirror's key or error: the challenge for the replaced key is the challenge for the
original. -/
theorem uniformRow_replaceKey (hidden : J m = false) (master : Draw n M → Master n M) :
    uniformRow suite tapes J m (fun d => replaceKey (master d) m d) =
      uniformRow suite tapes J m master := by
  funext i
  show observe suite J (replaceKey (master (tapes i)) m (tapes i))
      (wireKey (withRow (publicKey suite.matrix (replaceKey (master (tapes i)) m (tapes i))) m
        (tapes i).uniformShare)) (tapes i).payment (tapes i).sender =
    observe suite J (master (tapes i))
      (wireKey (withRow (publicKey suite.matrix (master (tapes i))) m (tapes i).uniformShare))
      (tapes i).payment (tapes i).sender
  rw [withRow_replaceKey]
  apply observe_keys
  intro j hj
  have h : ¬ j = m := by
    intro e
    rw [e, hidden] at hj
    exact absurd hj (by decide)
  simp only [replaceKey, h, ↓reduceIte]

/-- Isolate a key from an arbitrary coalition omitting that mirror. Both endpoints use the public
key and the flag that the scheme computes, for the derived keys and for the derived keys with
mirror m's key replaced by a fresh one. The two Ring-LWE hypotheses are each the challenge for its
own keys; `uniformRow_replaceKey` identifies the two challenges. The derivation is assumed
pseudorandom once, at the two tests `viewTest` and `replacedTest`. -/
theorem coalition_key_isolation (hidden : J m = false) {p a b p' : Nat}
    (expand : ExpandPseudorandom suite tapes g (viewTest suite J D) p)
    (left : DecisionRingLwe suite tapes J m D Draw.independent a)
    (right : DecisionRingLwe suite tapes J m D (fun d => replaceKey d.independent m d) b)
    (expandRest : ExpandPseudorandom suite tapes g (replacedTest suite J m D) p') :
    natAbsDiff ((transcript suite tapes J (derived suite g)).mass D)
      ((transcript suite tapes J (fun d => replaceKey (derived suite g d) m d)).mass D) ≤
        p + a + b + p' := by
  have prf := prfExpand_of_expand suite tapes g J D expand
  have prfRest := prfExpandOthers_of_expand suite tapes g J m D expandRest
  have l := left hidden
  have r := right hidden
  rw [uniformRow_replaceKey suite tapes J m hidden Draw.independent] at r
  unfold PrfExpand at prf
  unfold PrfExpandOthers at prfRest
  unfold natAbsDiff at *
  omega

#assert_std_axioms withRow_replaceKey observe_keys replaceKey_eq_withFresh prfExpand_of_expand
  prfExpandOthers_of_expand uniformRow_replaceKey coalition_key_isolation

/-! ## One mirror's residual -/

/-- The target mirror's residual for a payment to its own directory key. -/
def ownResidual : Dist T Int := fun i =>
  suite.residual (wireKey (publicKey suite.matrix (derived suite g (tapes i)))) (tapes i).payment m
    ((derived suite g (tapes i)).dk m)
    (suite.send (wireKey (publicKey suite.matrix (derived suite g (tapes i)))) (tapes i).payment
      (tapes i).sender)

/-- A foreign sender flags another independently drawn public key. The mirror subtracts its own
pad and product, as in its test. -/
def foreignResidual : Dist T Int := fun i =>
  suite.residual (wireKey (publicKey suite.matrix (derived suite g (tapes i)))) (tapes i).payment m
    ((derived suite g (tapes i)).dk m)
    (suite.send (wireKey (publicKey suite.matrix (tapes i).foreign)) (tapes i).payment
      (tapes i).sender)

/-- The number of x in [start, start + len) on which the event holds. -/
def slice (event : Int → Bool) (start len : Nat) :=
  qsum len fun i => if event ((start + i.val : Nat) : Int) then 1 else 0

private theorem slice_add (event : Int → Bool) (start a b : Nat) :
    slice event start (a + b) = slice event start a + slice event (start + a) b := by
  induction b with
  | zero => simp [slice]
  | succ b ih =>
    unfold slice at *
    rw [Nat.add_succ, qsum_succ, qsum_succ b]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.add_assoc] at *
    rw [ih, Nat.add_assoc]

private theorem slice_le (event : Int → Bool) (start len : Nat) :
    slice event start len ≤ len := by
  simpa only [slice, Nat.mul_one] using (qsum_le_mul (n := len) (c := 1)
    (f := fun i => if event ((start + i.val : Nat) : Int) then 1 else 0) (fun _ => by split <;> decide))

private theorem bucket_count (event : Int → Bool) (q gamma : Nat) :
    countFin q (fun i => (i.val : Int)) (fun x => accepts q gamma x && event x) =
      slice event 0 (width q gamma) := by
  have below (w k : Nat) (h : w ≤ k) :
      (qsum k fun i => if decide (i.val < w) && event i.val then 1 else 0) = slice event 0 w := by
    induction k with
    | zero => rw [show w = 0 by omega]; rfl
    | succ k ih =>
      by_cases e : w ≤ k
      · rw [qsum_succ]
        simp only [Fin.val_castSucc, Fin.val_last, Nat.not_lt.mpr e, decide_false, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact ih e
      · have eq : w = k + 1 := by omega
        subst w
        apply qsum_congr
        intro i
        simp [i.isLt]
  rw [← below (width q gamma) q (Nat.div_le_self _ _)]
  apply qsum_congr
  intro i
  have := i.isLt
  simp [accepts, Int.emod_eq_of_lt (show 0 ≤ (i.val : Int) by omega)
    (show (i.val : Int) < q by omega)]

/-- A count that is, tape by tape, the event's count on an interval of length w - b starting within
the first b places of [0, w), is within T·b of T times the event's count on [0, w), after scaling
by w. -/
private theorem near_bucket (event : Int → Bool) {T w b a : Nat} (fits : b < w) (ha : a ≤ T)
    (shift : Fin T → Nat) (bound : ∀ i, shift i ≤ b)
    (eq : (w - b) * a = qsum T fun i => slice event (shift i) (w - b)) :
    natAbsDiff (w * a) (T * slice event 0 w) ≤ T * b := by
  have incl (i : Fin T) :
      slice event (shift i) (w - b) ≤ slice event 0 w ∧
      slice event 0 w ≤ slice event (shift i) (w - b) + b := by
    have hi : shift i ≤ b := bound i
    have e : slice event 0 w = slice event 0 (shift i) +
        slice event (shift i) (w - b) + slice event (shift i + (w - b)) (b - shift i) := by
      conv => lhs; rw [show w = shift i + (w - b) + (b - shift i) by omega, slice_add, slice_add]
      simp only [Nat.zero_add]
    have := slice_le event 0 (shift i)
    have := slice_le event (shift i + (w - b)) (b - shift i)
    omega
  have lo := qsum_le_qsum (fun i => (incl i).1)
  have hi := qsum_le_qsum (fun i => (incl i).2)
  rw [qsum_const, ← eq] at lo
  rw [qsum_const, qsum_add, qsum_const, ← eq] at hi
  have add : w * a = (w - b) * a + b * a := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt fits)]
  have cap : b * a ≤ T * b := by rw [Nat.mul_comm T]; exact Nat.mul_le_mul_left _ ha
  rw [add]
  have boundDiff (x y z t : Nat) (hx : x ≤ y) (hy : y ≤ x + t) (hz : z ≤ t) :
      natAbsDiff (x + z) y ≤ t := by unfold natAbsDiff; omega
  exact boundDiff _ _ _ _ lo hi cap

/-- The sender's coins on a tape, for a flag to the tape's own key. -/
def honestCoins (i : Fin T) : Coins n M :=
  suite.coins (wireKey (publicKey suite.matrix (derived suite g (tapes i)))) (tapes i).payment
    (tapes i).sender

/-- Mirror m's noise on a tape: ⟨r, e_m⟩ - ⟨s_m, f⟩. -/
def honestNoise (i : Fin T) : Int :=
  noise (derived suite g (tapes i)) (honestCoins suite tapes g i) m

/-- Where the guarded range, moved by mirror m's noise on a tape, starts inside the bucket. -/
def guardStart (i : Fin T) : Nat :=
  (((8 * n : Nat) : Int) + honestNoise suite tapes g m i).toNat

/-- The dither of mirror m is uniform on its guarded range, independently of the noise. Over the
tapes, the sum of dither and noise meets the event as often as the sum of the noise and an offset
drawn afresh, uniformly from the width - 16n values of the guarded range. This is a property of the
sender's sampler on these tapes, apart from any ring assumption. -/
def DitherUniform (event : Int → Bool) : Prop :=
  (width (2^32) (g m) - 2 * (8 * n)) *
      countFin T (fun i => (honestCoins suite tapes g i).dither m + honestNoise suite tapes g m i)
        event =
    qsum T fun i => qsum (width (2^32) (g m) - 2 * (8 * n)) fun o =>
      if event (((8 * n + o.val : Nat) : Int) + honestNoise suite tapes g m i) then 1 else 0

/-- A true flag's residual at mirror m is within the two guard strips of uniform on the bucket: for
any event on the residual, after scaling by the bucket width, the count over the tapes differs from
T times the event's count on [0, width) by at most T·16n. -/
theorem own_residual_near_bucket (ok : suite.Cbd2) (hg : g m ≤ 8) (event : Int → Bool)
    (uniform : DitherUniform suite tapes g m event) :
    natAbsDiff (width (2^32) (g m) * (ownResidual suite tapes g m).mass event)
      (T * slice event 0 (width (2^32) (g m))) ≤ T * (2 * (8 * n)) := by
  have facts : ∀ i : Fin T,
      (honestNoise suite tapes g m i).natAbs ≤ n * 8 ∧
      ((n * 8 : Nat) : Int) ≤ (honestCoins suite tapes g i).dither m ∧
      (honestCoins suite tapes g i).dither m + ((n * 8 : Nat) : Int) <
        (width (2^32) (g m) : Int) := by
    intro i
    have h₁ : (dot (honestCoins suite tapes g i).r ((derived suite g (tapes i)).error m)).natAbs ≤
        n * 4 := shortDot (ok.rShort _) (ok.errorShort _)
    have h₂ : (dot ((derived suite g (tapes i)).dk m).secret
        (honestCoins suite tapes g i).f).natAbs ≤ n * 4 := shortDot (ok.secretShort _) (ok.fShort _)
    refine ⟨?_, ok.ditherGuarded _ m (g m) hg⟩
    unfold honestNoise noise
    omega
  have hw : width (2^32) (g m) ≤ 2^32 := Nat.div_le_self _ _
  have value : ∀ i : Fin T, ownResidual suite tapes g m i =
      (honestCoins suite tapes g i).dither m + honestNoise suite tapes g m i := by
    intro i
    obtain ⟨hn, hlo, hhi⟩ := facts i
    have e : ownResidual suite tapes g m i =
        word ((honestCoins suite tapes g i).dither m + honestNoise suite tapes g m i) :=
      wire_residual suite (derived suite g (tapes i)) (tapes i).payment (tapes i).sender m
    rw [e]
    unfold word
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have massEq : (ownResidual suite tapes g m).mass event =
      countFin T (fun i => (honestCoins suite tapes g i).dither m + honestNoise suite tapes g m i)
        event := by
    show qsum T (fun i => if event (ownResidual suite tapes g m i) then 1 else 0) =
      qsum T (fun i => if event ((honestCoins suite tapes g i).dither m +
        honestNoise suite tapes g m i) then 1 else 0)
    exact qsum_congr (fun i => by rw [value i])
  have hshift : ∀ i : Fin T, guardStart suite tapes g m i ≤ 2 * (8 * n) ∧
      ((guardStart suite tapes g m i : Nat) : Int) =
        ((8 * n : Nat) : Int) + honestNoise suite tapes g m i := by
    intro i
    obtain ⟨hn, _, _⟩ := facts i
    have nonneg : 0 ≤ ((8 * n : Nat) : Int) + honestNoise suite tapes g m i := by omega
    have e : ((guardStart suite tapes g m i : Nat) : Int) =
        ((8 * n : Nat) : Int) + honestNoise suite tapes g m i := Int.toNat_of_nonneg nonneg
    exact ⟨by omega, e⟩
  have hslice : ∀ i : Fin T,
      (qsum (width (2^32) (g m) - 2 * (8 * n)) fun o =>
        if event (((8 * n + o.val : Nat) : Int) + honestNoise suite tapes g m i) then 1 else 0) =
      slice event (guardStart suite tapes g m i) (width (2^32) (g m) - 2 * (8 * n)) := by
    intro i
    unfold slice
    apply qsum_congr
    intro o
    have e : ((8 * n + o.val : Nat) : Int) + honestNoise suite tapes g m i =
        ((guardStart suite tapes g m i + o.val : Nat) : Int) := by
      have := (hshift i).2
      omega
    rw [e]
  have eq : (width (2^32) (g m) - 2 * (8 * n)) * (ownResidual suite tapes g m).mass event =
      qsum T fun i => slice event (guardStart suite tapes g m i) (width (2^32) (g m) - 2 * (8 * n)) := by
    rw [massEq]
    exact Eq.trans uniform (qsum_congr hslice)
  have fits : 2 * (8 * n) < width (2^32) (g m) := by
    have := ok.ditherGuarded (fun _ => 0) m (g m) hg
    omega
  exact near_bucket event fits (Dist.mass_le _ _) (guardStart suite tapes g m)
    (fun i => (hshift i).1) eq

/-- The foreign residual meets the event as often as a uniform word does, up to the loss. Counts
are cross-multiplied by q. The hypothesis is about the sender's fresh randomness and the ring
products of a key the mirror does not hold; indistinguishability of the public rows alone does not
give it. -/
def RingLweResidual (event : Int → Bool) (loss : Nat) : Prop :=
  natAbsDiff (2^32 * (foreignResidual suite tapes g m).mass event)
    (T * countFin (2^32) (fun i => (i.val : Int)) event) ≤ loss

/-- Single-mirror residual ambiguity, for any test on a residual. The foreign side counts the joint
event of a hit and the test, scaled by q. On dividing by T times the bucket width, the guard loss
is 2·8n/width. This does not grant an adaptive test oracle or hide other metadata. -/
theorem residual_ambiguity (ok : suite.Cbd2) (hg : g m ≤ 8) (event : Int → Bool) {loss : Nat}
    (uniform : DitherUniform suite tapes g m event)
    (foreign : RingLweResidual suite tapes g m
      (fun x => accepts (2^32) (g m) x && event x) loss) :
    natAbsDiff (width (2^32) (g m) * (ownResidual suite tapes g m).mass event)
      (2^32 * (foreignResidual suite tapes g m).mass
        (fun x => accepts (2^32) (g m) x && event x)) ≤ T * (2 * (8 * n)) + loss := by
  have own := own_residual_near_bucket suite tapes g m ok hg event uniform
  unfold RingLweResidual at foreign
  rw [bucket_count] at foreign
  refine Nat.le_trans (natAbsDiff_triangle _ (T * slice event 0 (width (2^32) (g m))) _)
    (Nat.add_le_add own ?_)
  rw [natAbsDiff_comm]
  exact foreign

/-- With the oracle's answer at mirror m's point drawn uniformly, the residual of a flag made for
another directory key, on the draws where the mirror accepts it, is uniform on the bucket: the
event's count over the 2^32 draws is its count on [0, width). -/
theorem programmed_foreign_bucket (pk other : FmdPublicKey n M)
    (distinct : suite.digest other ≠ suite.digest pk) (payment seed : Seed) (m : Fin M)
    (dk : DetectionKey n) (event : Int → Bool) :
    (qsum (2^32) fun x =>
      if accepts (2^32) dk.gamma ((suite.program (suite.digest pk) m x.val).residual pk payment m dk
            ((suite.program (suite.digest pk) m x.val).send other payment seed)) &&
          event ((suite.program (suite.digest pk) m x.val).residual pk payment m dk
            ((suite.program (suite.digest pk) m x.val).send other payment seed))
      then 1 else 0) = slice event 0 (width (2^32) dk.gamma) := by
  rw [← bucket_count event (2^32) dk.gamma]
  show _ = qsum (2^32) (fun y =>
    if accepts (2^32) dk.gamma (y.val : Int) && event (y.val : Int) then 1 else 0)
  rw [← qsum_perm (2^32)
    (fun y => if accepts (2^32) dk.gamma (y.val : Int) && event (y.val : Int) then 1 else 0)
    (reflect (2^32) ((suite.send other payment seed).v m - dot dk.secret (suite.send other payment seed).u))
    (reflect_injective (2^32) _)]
  apply qsum_congr
  intro x
  have r : (suite.program (suite.digest pk) m x.val).residual pk payment m dk
      ((suite.program (suite.digest pk) m x.val).send other payment seed) =
      ((reflect (2^32) ((suite.send other payment seed).v m -
        dot dk.secret (suite.send other payment seed).u) x).val : Int) := by
    rw [program_send suite distinct, program_residual, reflect_val, two32]
    show ((suite.send other payment seed).v m - (x.val : Int) -
        dot dk.secret (suite.send other payment seed).u) % 2^32 =
      ((suite.send other payment seed).v m - dot dk.secret (suite.send other payment seed).u -
        (x.val : Int)) % 2^32
    congr 1
    omega
  rw [r]

#assert_std_axioms slice_add slice_le bucket_count near_bucket own_residual_near_bucket
  residual_ambiguity programmed_foreign_bucket

/-! ## Detection ambiguity against a coalition

The experiment (t,d)-DA-CPA of ePrint 2025/2072, section 3.1, for a fixed schedule and a fixed
coalition J: two recipients, the coalition's detection keys of both, both public keys, and a
challenge flag for one of them. The view is kept when, at each coalition index, the mirrors of the
two recipients return the same bit on the challenge. -/

/-- Two recipients on one schedule, one payment and sender seed, and a wire tag for the comparison
experiment. -/
structure Pair (n M : Nat) where
  root : Bool → Seed
  payment : Seed
  sender : Seed
  uniformTag : Tag n M

structure PairView (n M : Nat) where
  keys : Bool → Fin M → Option (DetectionKey n)
  pk : Bool → FmdPublicKey n M
  payment : Seed
  posted : Tag n M

def pairKeys (d : Pair n M) (b : Bool) : Master n M := suite.keys (d.root b) g

def pairPk (d : Pair n M) (b : Bool) : FmdPublicKey n M :=
  wireKey (publicKey suite.matrix (pairKeys suite g d b))

def pairView (d : Pair n M) (t : Tag n M) : PairView n M :=
  ⟨fun b j => if J j then some ((pairKeys suite g d b).dk j) else none, pairPk suite g d,
    d.payment, t⟩

def mirrorTest (d : Pair n M) (b : Bool) (j : Fin M) (t : Tag n M) : Bool :=
  suite.test (pairPk suite g d b) d.payment j ((pairKeys suite g d b).dk j) t

/-- Every coalition mirror of recipient b accepts. -/
def coalitionHit (d : Pair n M) (b : Bool) (t : Tag n M) : Bool :=
  decide (∀ j, J j = true → mirrorTest suite g d b j t = true)

/-- Line 10 of the experiment: at each coalition index the two recipients' mirrors return the same
bit. -/
def coalitionAgree (d : Pair n M) (t : Tag n M) : Bool :=
  decide (∀ j, J j = true → mirrorTest suite g d false j t = mirrorTest suite g d true j t)

/-- The challenge flag for recipient b. -/
def challenge (d : Pair n M) (b : Bool) : Tag n M :=
  suite.send (pairPk suite g d b) d.payment d.sender

/-- On a flag for recipient b, agreement of the two recipients' coalition mirrors is acceptance by
the coalition mirrors of the other recipient: those of b accept by `wire_complete`. -/
theorem agree_of_honest (ok : suite.Cbd2) (hg : ∀ j, g j ≤ 8) (d : Pair n M) (b : Bool) :
    coalitionAgree suite g J d (challenge suite g d b) =
      coalitionHit suite g J d (!b) (challenge suite g d b) := by
  have own : ∀ j, mirrorTest suite g d b j (challenge suite g d b) = true :=
    wire_complete suite ok (d.root b) d.payment d.sender g hg
  unfold coalitionAgree coalitionHit
  apply decide_eq_decide.mpr
  cases b
  · exact ⟨fun h j hj => (h j hj).symm.trans (own j), fun h j hj => (own j).trans (h j hj).symm⟩
  · exact ⟨fun h j hj => (h j hj).trans (own j), fun h j hj => (h j hj).trans (own j).symm⟩

variable (pairs : Dist T (Pair n M))

/-- The experiment with challenge bit b: whether the view is kept, and the view. -/
def daGame (b : Bool) : Dist T (Bool × PairView n M) := fun i =>
  (coalitionAgree suite g J (pairs i) (challenge suite g (pairs i) b),
    pairView suite g J (pairs i) (challenge suite g (pairs i) b))

/-- A flag for recipient b, kept when the coalition mirrors of the other recipient accept it. -/
def flagGame (b : Bool) : Dist T (Bool × PairView n M) := fun i =>
  (coalitionHit suite g J (pairs i) (!b) (challenge suite g (pairs i) b),
    pairView suite g J (pairs i) (challenge suite g (pairs i) b))

/-- The tape's wire tag in place of a flag, kept when the coalition mirrors of both recipients
accept it. -/
def uniformGame : Dist T (Bool × PairView n M) := fun i =>
  (coalitionHit suite g J (pairs i) false (pairs i).uniformTag &&
      coalitionHit suite g J (pairs i) true (pairs i).uniformTag,
    pairView suite g J (pairs i) (pairs i).uniformTag)

/-- The distinguisher's output, counted where the view was kept. -/
def kept (E : PairView n M → Bool) (out : Bool × PairView n M) : Bool := out.1 && E out.2

/-- 2^(Σ_{j ∈ J} γ_j), the reciprocal of the rate at which a uniform tag passes one recipient's
coalition mirrors. -/
def coalitionScale : Nat := 2 ^ (((List.finRange M).filter fun j => J j).map g).sum

/-- To the coalition, a flag for recipient b is a uniform wire tag conditioned on b's coalition
mirrors accepting it. The view holds both public keys and the coalition's keys of both recipients;
the event is any test of the view, together with acceptance by the other recipient's coalition
mirrors. The right side is the same event on the tape's uniform tag, intersected with acceptance by
b's coalition mirrors and scaled by the reciprocal of that acceptance rate. The loss covers the
pseudorandomness of the header and of the shares outside the coalition, and the two guard strips
of each coalition mirror. -/
def FlagHidden (E : PairView n M → Bool) (b : Bool) (loss : Nat) : Prop :=
  natAbsDiff ((flagGame suite g J pairs b).mass (kept E))
    (coalitionScale g J * (uniformGame suite g J pairs).mass (kept E)) ≤ loss

theorem daGame_eq_flagGame (ok : suite.Cbd2) (hg : ∀ j, g j ≤ 8) (b : Bool) :
    daGame suite g J pairs b = flagGame suite g J pairs b := by
  funext i
  show (coalitionAgree suite g J (pairs i) (challenge suite g (pairs i) b),
      pairView suite g J (pairs i) (challenge suite g (pairs i) b)) =
    (coalitionHit suite g J (pairs i) (!b) (challenge suite g (pairs i) b),
      pairView suite g J (pairs i) (challenge suite g (pairs i) b))
  rw [agree_of_honest suite g J ok hg (pairs i) b]

/-- Detection ambiguity for one distinguisher: the kept views on which it answers true are as many
for a challenge to either recipient, up to the two `FlagHidden` losses. The kept event of a
challenge is acceptance by the other recipient's coalition mirrors (`agree_of_honest`), and the
comparison experiment is the same for both recipients. -/
theorem detection_ambiguity (ok : suite.Cbd2) (hg : ∀ j, g j ≤ 8) (E : PairView n M → Bool)
    {l₀ l₁ : Nat} (h₀ : FlagHidden suite g J pairs E false l₀)
    (h₁ : FlagHidden suite g J pairs E true l₁) :
    natAbsDiff ((daGame suite g J pairs false).mass (kept E))
      ((daGame suite g J pairs true).mass (kept E)) ≤ l₀ + l₁ := by
  rw [daGame_eq_flagGame suite g J pairs ok hg, daGame_eq_flagGame suite g J pairs ok hg]
  unfold FlagHidden at h₀ h₁
  unfold natAbsDiff at *
  omega

/-- The experiment's advantage. The adversary's guess is `E` on a kept view and a fair coin
otherwise, so 4T times |Pr[guess = b] - 1/2| is the difference below: twice the kept views on which
it answers true, plus the kept views of the other challenge. -/
theorem detection_ambiguity_cpa (ok : suite.Cbd2) (hg : ∀ j, g j ≤ 8) (E : PairView n M → Bool)
    {l₀ l₁ a₀ a₁ : Nat} (h₀ : FlagHidden suite g J pairs E false l₀)
    (h₁ : FlagHidden suite g J pairs E true l₁)
    (t₀ : FlagHidden suite g J pairs (fun _ => true) false a₀)
    (t₁ : FlagHidden suite g J pairs (fun _ => true) true a₁) :
    natAbsDiff
      (2 * (daGame suite g J pairs true).mass (kept E) +
        (daGame suite g J pairs false).mass (kept fun _ => true))
      (2 * (daGame suite g J pairs false).mass (kept E) +
        (daGame suite g J pairs true).mass (kept fun _ => true)) ≤
      2 * (l₀ + l₁) + (a₀ + a₁) := by
  have hE := detection_ambiguity suite g J pairs ok hg E h₀ h₁
  have hT := detection_ambiguity suite g J pairs ok hg (fun _ => true) t₀ t₁
  unfold natAbsDiff at *
  omega

#assert_std_axioms agree_of_honest daGame_eq_flagGame detection_ambiguity detection_ambiguity_cpa

end Dsig.Crypto.PqMultiKeyFmd
