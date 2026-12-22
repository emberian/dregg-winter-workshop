import Dsig.Crypto.CyclotomicNormSlack

/-!
# Correctness of the account-key transfer in `dsig-lattice-pcs/src/conf_transfer.rs`

The deterministic statement starts at successful extraction of the unbatched
LNP-Lite equations, short randomness and binary segments for the registered keys.
The transcript, computational soundness of extraction, key binding and ledger
admission (including issuance and single use of each state) are outside this
statement. Integer lifts are reduced modulo P at the phase and trace boundaries.
-/

set_option autoImplicit false
namespace Dsig.Crypto.ConfTransferSound

open Phi71LnpLiteZk
open CyclotomicNormSlack (pDsig)

abbrev Poly := Nat → Int
abbrev Vec := Nat → Poly

def delta : Int := pDsig / 2^16
def radius : Int := 2^28
def base : Int := 2^32

inductive Tier where
  | standard128 | everyday80

def rank : Tier → Nat
  | .standard128 => 47
  | .everyday80 => 34

def W : Tier → Int
  | .standard128 => 14831
  | .everyday80 => 9837

def K : Tier → Int
  | .standard128 => 82
  | .everyday80 => 69

def fresh (t : Tier) := W t * (1 + 2 * K t)

def cap : Tier → Nat
  | .standard128 => 108
  | .everyday80 => 195

/-- `lnp_lite_proven_sq` uses the ceiling square root β of the honest
budget, modulus 14β and the next power of two. The three 64-bit words,
9 offset carry bits and one output carry fit in three full rings by weight. -/
theorem parameters (t : Tier) :
    let β : Int := if rank t = 47 then 151 else 132
    let next : Int := if rank t = 47 then 4096 else 2048
    let budget := (6 * (rank t : Int) + 2 + 29 + 8 + 3) * 70
    3 * 64 + 9 + 1 ≤ 3 * (70 : Nat) ∧
    (β - 1)^2 < budget ∧ budget ≤ β^2 ∧ next/2 < 14*β ∧ 14*β ≤ next ∧
    W t = (100 * (14*β + 7*β + next)) / 49 + 1 ∧
    (K t - 1)^2 < 2 * rank t * (70 : Int) ∧ 2 * rank t * (70 : Int) ≤ K t ^ 2 ∧
    0 < W t ∧ 0 < K t ∧ 0 < fresh t ∧ (cap t : Int) + 1 < 256 ∧
    ((cap t : Int) + 1) * fresh t < radius ∧ radius ≤ ((cap t : Int) + 2) * fresh t ∧
    radius < delta/2 ∧ delta/2 = 127 * 2^37 ∧ pDsig = 65536 * delta + 1 := by
  cases t <;> decide

/-! ## Integer interpretation of the coefficient traces -/

def Bit (x : Int) := x = 0 ∨ x = 1
def Binary (x : Poly) := ∀ i, i < 70 → Bit (x i)
def Counts (x : Poly) := ∀ i, i < 70 → 0 ≤ x i ∧ x i < 256

def unpack (n : Nat) (x : Poly) : Int := sumTo n fun i => 2^i * x i
def limb (x : Poly) (offset : Nat) := unpack 32 (fun i => x (offset+i))
def value (x : Poly) := limb x 0 + base * limb x 32

theorem value_eq (x : Poly) : value x = unpack 64 x := by
  have split (n : Nat) : unpack (32+n) x =
      unpack 32 x + base * unpack n (fun i => x (32+i)) := by
    induction n with
    | zero => simp [unpack, sumTo]
    | succ n ih =>
      unfold unpack at *
      rw [← Nat.add_assoc, sumTo_succ, ih, sumTo_succ n, Int.pow_add]
      unfold base
      rw [Int.mul_add, Int.mul_assoc, Int.add_assoc]
  simpa only [value, limb, Nat.zero_add] using (split 32).symm

private theorem word (x : Poly) (hx : Binary x) (j : Nat) (hj : j ≤ 32) :
    0 ≤ limb x j ∧ limb x j < base :=
  bits_recompose_range _ _ (fun i hi => hx (j+i) (by omega))

private theorem digits (n : Nat) (x : Poly) (hx : ∀ i, i < n → 0 ≤ x i ∧ x i < 256) :
    0 ≤ unpack n x ∧ unpack n x < 256 * 2^n := by
  induction n with
  | zero => simp [unpack, sumTo]
  | succ n ih =>
    specialize ih (fun i hi => hx i (by omega))
    obtain ⟨hl, hu⟩ := hx n (by omega)
    have hp := two_pow_pos n
    have h0 := Int.mul_nonneg (Int.le_of_lt hp) hl
    have h1 := Int.mul_le_mul_of_nonneg_left (show x n ≤ 255 by omega) (Int.le_of_lt hp)
    unfold unpack at *
    rw [sumTo_succ, Int.pow_succ]
    omega

private theorem liftTrace (x : Int) (h : pDsig ∣ x) (hl : -pDsig < x) (hu : x < pDsig) :
    x = 0 := by
  obtain ⟨d, rfl⟩ := h
  rw [mul_small_zero _ _ (by decide) hl hu, Int.mul_zero]

/-- Exactly the six trace equations, with C[0..9) offset by one and C[9]
the carry of the two output low words. B is a binary decomposition of their sum. -/
structure Traces (m v s c b : Poly) : Prop where
  padV : pDsig ∣ sumTo 6 (fun i => v (64+i))
  padS : pDsig ∣ sumTo 6 (fun i => s (64+i))
  lo : pDsig ∣ limb m 0 - limb v 0 - limb s 0 - base * (unpack 9 c - 1)
  hi : pDsig ∣ limb m 32 - limb v 32 - limb s 32 + (unpack 9 c - 1)
  lo64 : pDsig ∣ limb v 0 + limb s 0 - limb b 0 - base * c 9
  hi64 : pDsig ∣ limb v 32 + limb s 32 - limb b 32 + c 9

structure Rows (m v s c b : Poly) : Prop where
  counts : Counts m
  amount : Binary v
  change : Binary s
  carry : Binary c
  total : Binary b
  traces : Traces m v s c b

theorem padding_zero (v : Poly) (hv : Binary v) (h : pDsig ∣ sumTo 6 (fun i => v (64+i))) :
    ∀ i, 64 ≤ i → i < 70 → v i = 0 := by
  have h0 (i : Nat) (hi : i < 6) : 0 ≤ v (64+i) := by
    rcases hv (64+i) (by omega) with he | he <;> omega
  have lo := sumTo_le (n := 6) (f := fun _ => 0) h0
  have hi := sumTo_le (n := 6) (f := fun i => v (64+i)) (g := fun _ => 1)
    (fun i hi => by rcases hv (64+i) (by omega) with he | he <;> omega)
  rw [sumTo_const] at lo hi
  have hz := liftTrace _ h (by unfold pDsig; omega) (by unfold pDsig; omega)
  intro i hl hu
  have he := sumTo_eq_zero_of_nonneg h0 hz (i-64) (by omega)
  rwa [Nat.add_sub_of_le hl] at he

theorem conservation {m v s c b : Poly} (h : Rows m v s c b) :
    value m = value v + value s ∧ 0 ≤ value v ∧ value v ≤ value m ∧ value m < 2^64 := by
  have ml : 0 ≤ limb m 0 ∧ limb m 0 < 256 * base :=
    digits 32 _ (fun i hi => h.counts (0+i) (by omega))
  have mh : 0 ≤ limb m 32 ∧ limb m 32 < 256 * base :=
    digits 32 _ (fun i hi => h.counts (32+i) (by omega))
  have vl := word v h.amount 0 (by decide)
  have vh := word v h.amount 32 (by decide)
  have sl := word s h.change 0 (by decide)
  have sh := word s h.change 32 (by decide)
  have bl := word b h.total 0 (by decide)
  have bh := word b h.total 32 (by decide)
  have hc : 0 ≤ unpack 9 c ∧ unpack 9 c < 2^9 :=
    bits_recompose_range _ _ (fun i hi => h.carry i (by omega))
  have hc9 := h.carry 9 (by decide)
  unfold Bit at hc9
  unfold base at *
  have h1 := liftTrace _ h.traces.lo (by unfold pDsig base; omega) (by unfold pDsig base; omega)
  have h2 := liftTrace _ h.traces.hi (by unfold pDsig; omega) (by unfold pDsig; omega)
  have h3 := liftTrace _ h.traces.lo64 (by unfold pDsig base; omega) (by unfold pDsig base; omega)
  have h4 := liftTrace _ h.traces.hi64 (by unfold pDsig; omega) (by unfold pDsig; omega)
  unfold value base
  unfold base at h1 h3
  omega

/-- At exactly 2^64, count 2 in position 63 pays one unit and leaves
2^64−1. Both original half equations hold with C = 0. The binary sum
would need a 33rd high bit, so the added high trace rejects it. -/
#tooth tooth_output_width :
    let m : Poly := fun i => if i = 63 then 2 else 0
    let v : Poly := fun i => if i = 0 then 1 else 0
    let s : Poly := fun i => if i < 64 then 1 else 0
    value m = 2^64 ∧ value v = 1 ∧ value s = 2^64 - 1 ∧
    limb m 0 - limb v 0 - limb s 0 - base * (0 - 1) = 0 ∧
    limb m 32 - limb v 32 - limb s 32 + (0 - 1) = 0 ∧
    limb v 0 + limb s 0 - 0 - base * 1 = 0 ∧
    ¬ (pDsig ∣ limb v 32 + limb s 32 - 0 + 1) := by decide

/-! ## Exact decoding, including a negative error at count zero -/

def decode (phase : Int) : Int := ((phase % pDsig + delta/2) / delta) % 65536
def errorOf (phase : Int) : Int :=
  let r := (phase - delta * decode phase) % pDsig
  if r ≤ pDsig/2 then r else r - pDsig

theorem decode_exact (phase m e : Int) (hm : 0 ≤ m ∧ m < 256)
    (he : -radius ≤ e ∧ e < radius) (hp : phase % pDsig = (delta*m + e) % pDsig) :
    decode phase = m ∧ errorOf phase = e := by
  unfold radius at he
  have hd : decode phase = m := by
    unfold decode
    rw [hp]
    by_cases neg : delta*m + e < 0
    · have red : (delta*m + e) % pDsig = delta*m + e + pDsig := by
        have mod : (delta*m + e + pDsig) % pDsig = (delta*m + e) % pDsig := by
          rw [Int.add_emod, Int.emod_self, Int.add_zero, Int.emod_emod]
        exact mod.symm.trans (Int.emod_eq_of_lt (by unfold delta pDsig; omega) (by omega))
      rw [red]
      unfold delta pDsig at *
      omega
    · rw [Int.emod_eq_of_lt (a := delta*m + e) (b := pDsig) (by omega) (by unfold delta pDsig; omega)]
      unfold delta pDsig
      omega
  refine ⟨hd, ?_⟩
  unfold errorOf
  rw [hd, Int.sub_emod, hp, ← Int.sub_emod, show delta*m + e - delta*m = e by omega]
  unfold pDsig
  dsimp only
  split <;> omega

theorem unique_opening (phase m n e f : Int) (hm : 0 ≤ m ∧ m < 256) (hn : 0 ≤ n ∧ n < 256)
    (he : -radius ≤ e ∧ e < radius) (hf : -radius ≤ f ∧ f < radius)
    (hp : phase % pDsig = (delta*m + e) % pDsig) (hq : phase % pDsig = (delta*n + f) % pDsig) :
    m = n ∧ e = f := by
  have a := decode_exact phase m e hm he hp
  have b := decode_exact phase n f hn hf hq
  exact ⟨a.1.symm.trans b.1, a.2.symm.trans b.2⟩

/-! ## Worst-case phase noise over the power basis of Φ₇₁ -/

def energy (n : Nat) (x : Vec) := sumTo n (fun r => dot70 (x r) (x r))
def channel (n : Nat) (x y : Vec) (j : Nat) :=
  sumTo n fun r => cycFull (ext (x r)) (ext (y r)) j

def product (n : Nat) (x y : Vec) : Poly :=
  fun j => sumTo n fun r => mulPhi71 (x r) (y r) j

private theorem square (a : Int) : 0 ≤ a * a := by
  rw [← Int.natAbs_mul_self']
  exact Int.mul_nonneg (by omega) (by omega)

private theorem nn {n : Nat} {f : Poly} (h : ∀ i, i < n → 0 ≤ f i) : 0 ≤ sumTo n f := by
  have a := sumTo_le (f := fun _ => 0) h
  rw [sumTo_const, Int.mul_zero] at a
  exact a

/-- Sizes of the binary group in `LnpLiteShape::new_with_binary`.
The two carry arrays are packed together. The last 41 rings are the
transfer's 29 error planes, 8 count planes, V, S', C and B. -/
def internal (t : Tier) : Nat :=
  let rows := if rank t = 47 then 512 else 256
  let k := if rank t = 47 then 12 else 11
  (rows*k + 69)/70 + (2*rows + 69)/70

def packs (t : Tier) : Nat := (internal t + 41 + 69) / 70

def threshold (t : Tier) : Int :=
  let rows : Int := if rank t = 47 then 512 else 256
  let k : Int := if rank t = 47 then 12 else 11
  2 * 511 * (rows * (k+1) + 41*70)

/-- One packing ring's trace equation before reduction. Zero extension
of a partial final block leaves its sums and the packed E unchanged. -/
def traceBlock (b : Vec) : Int :=
  sumTo 70 (fun j => tr71 (mulPhi71 (b j) (scale 71 (conj71 (b j)))))
  + tr71 (mulPhi71 (packE 70 b) (conj71 (packE 70 b)))
  + tr71 (mulPhi71 (constR (sum70 (packE 70 b))) (negX (sum70 (packE 70 b))))
  - 71^2 * sumTo 70 (fun j => sum70 (b j))

def atRing (b : Nat → Vec) (j : Nat) := b (j/70) (j%70)

structure Projected (t : Tier) (b : Nat → Vec) : Prop where
  small : ∀ r, r < packs t → ∀ j, j < 70 → ∀ i, i < 70 →
    -threshold t ≤ b r j i ∧ b r j i ≤ threshold t
  trace : pDsig ∣ sumTo (packs t) (fun r => traceBlock (b r))

/-- Even rounding the last block up to 70 whole rings leaves room.
This argument uses the second projection, independently of the first
projection's eventual witness-norm conclusion. -/
theorem caller_binary {t : Tier} {b : Nat → Vec} (h : Projected t b) (l : Nat) (hl : l < 41) :
    Binary (atRing b (internal t + l)) := by
  let f := fun r j i => b r j i * (b r j i - 1)
  have hz := h.trace
  unfold traceBlock at hz
  rw [binary_chain_identity_multi _ (fun _ => 70) (fun _ _ => Nat.le_refl _) b] at hz
  have hd : pDsig ∣ sumTo (packs t) (fun r => sumTo 70 (fun j => sumTo 70 (f r j))) :=
    p61_dvd_cancel_71sq _ hz
  have nonneg (r j i : Nat) : 0 ≤ f r j i := binTerm_nonneg _
  have hi := sumTo_le (n := packs t) (fun r hr =>
    sumTo_le (n := 70) (fun j hj => sumTo_le (n := 70) (fun i hi =>
      binTerm_le _ _ (h.small r hr j hj i hi).1 (h.small r hr j hj i hi).2)))
  simp only [sumTo_const] at hi
  have room : (packs t : Int) * (70 * (70 * (threshold t * (threshold t + 1)))) < pDsig :=
    by cases t <;> decide
  have low (r : Nat) (_ : r < packs t) := nn (n := 70) (fun j _ =>
    nn (n := 70) (fun i _ => nonneg r j i))
  have he := eq_zero_of_dvd_small pDsig _ (by decide) (nn low) (Int.lt_of_le_of_lt hi room) hd
  let r := (internal t+l)/70
  let j := (internal t+l)%70
  have hr : r < packs t := by unfold r packs; omega
  have hj : j < 70 := Nat.mod_lt _ (by decide)
  have hr0 := sumTo_eq_zero_of_nonneg low he r hr
  have hj0 := sumTo_eq_zero_of_nonneg (fun j _ => nn (fun i _ => nonneg r j i)) hr0 j hj
  intro i hi
  have hi0 := sumTo_eq_zero_of_nonneg (fun i _ => nonneg r j i) hj0 i hi
  change b r j i = 0 ∨ b r j i = 1
  rcases Int.mul_eq_zero.mp hi0 with h | h <;> omega

private theorem cycLe {x y : Nat → Nat → Int} (j : Nat) (h : ∀ i k, x i k ≤ y i k) :
    cycW x j ≤ cycW y j := by
  apply sumTo_le
  intro i _
  apply sumTo_le
  intro k _
  split
  · exact h i k
  · exact Int.le_refl _

private theorem sqExt (x : Poly) : sumTo 71 (fun i => ext x i * ext x i) = dot70 x x := by
  rw [← sumTo_ext (fun i => x i * x i) |>.trans (show sumTo 70 (fun i => x i * x i) = dot70 x x by rfl)]
  apply sumTo_congr
  intro i _
  unfold ext
  split <;> simp

-- Weighted Cauchy bound via a square for each pair. The cyclic row and column
-- lemmas count each coefficient exactly once, including the zero at position 70.
private theorem weighted (w k sign : Int) (hs : sign = 1 ∨ sign = -1)
    (j : Nat) (hj : j < 71) (a b : Poly) :
    sign * (2*w*k) * cycFull (ext a) (ext b) j ≤
      w*w * dot70 a a + k*k * dot70 b b := by
  rw [← sqExt, ← sqExt, ← cycW_row _ j hj, ← cycW_col _ j hj,
    ← cycW_mul_left, ← cycW_mul_left, ← cycW_add]
  unfold cycFull
  rw [← cycW_mul_left]
  apply cycLe
  intro i l
  have h := square (w * ext a i - sign*k * ext b l)
  rcases hs with rfl | rfl <;> grind

private theorem weightedVec (w k sign : Int) (hs : sign = 1 ∨ sign = -1)
    (j : Nat) (hj : j < 71) (n : Nat) (a b : Vec) :
    sign * (2*w*k) * channel n a b j ≤ w*w * energy n a + k*k * energy n b := by
  unfold energy channel
  rw [← sumTo_mul_left, ← sumTo_mul_left, ← sumTo_mul_left, ← sumTo_add]
  exact sumTo_le fun r _ => weighted w k sign hs j hj (a r) (b r)

structure Key where
  s : Vec
  e : Vec

structure Coins where
  rho : Vec
  e1 : Vec
  e2 : Poly

def Honest (t : Tier) (sk : Key) : Prop :=
  ∀ r, r < rank t → ∀ i, i < 70 →
    (-1 ≤ sk.e r i ∧ sk.e r i ≤ 1) ∧ (-1 ≤ sk.s r i ∧ sk.s r i ≤ 1)

def Short (t : Tier) (r : Coins) : Prop :=
  energy (rank t) r.rho + energy (rank t) r.e1 + dot70 r.e2 r.e2 < W t * W t

theorem key_budget (t : Tier) (sk : Key) (h : Honest t sk) :
    energy (rank t) sk.e + energy (rank t) sk.s ≤ K t * K t := by
  have hh (x : Vec) (hx : ∀ r, r < rank t → ∀ i, i < 70 → -1 ≤ x r i ∧ x r i ≤ 1) :
      energy (rank t) x ≤ (rank t : Int) * 70 := by
    rw [← sumTo_const]
    apply sumTo_le
    intro r hr
    have ht := sumTo_le (n := 70) (f := fun i => x r i * x r i) (g := fun _ => 1)
      (fun i hi => by
        have := hx r hr i hi
        have d : x r i = -1 ∨ x r i = 0 ∨ x r i = 1 := by omega
        rcases d with d | d | d <;> rw [d] <;> decide)
    rw [sumTo_const] at ht
    exact ht
  have he := hh sk.e (fun r hr i hi => (h r hr i hi).1)
  have hs := hh sk.s (fun r hr i hi => (h r hr i hi).2)
  have hb : (rank t : Int) * 70 + rank t * (70 : Int) ≤ K t * K t := by cases t <;> decide
  omega

private theorem e2_bound (t : Tier) (r : Coins) (hr : Short t r) (i : Nat) (hi : i < 70) :
    -W t ≤ r.e2 i ∧ r.e2 i ≤ W t := by
  have hn (v : Vec) : 0 ≤ energy (rank t) v :=
    nn fun j _ => nn fun l _ => square (v j l)
  have h := sumTo_le (n := 70) (f := fun l => if l = i then r.e2 i * r.e2 i else 0)
    (g := fun l => r.e2 l * r.e2 l) (fun l _ => by
      split
      · next he => rw [he]; exact Int.le_refl _
      · exact square _)
  rw [sumTo_ite_eq, ite_eq_left hi] at h
  have := hn r.rho
  have := hn r.e1
  unfold Short dot70 at hr
  have hw : 0 < W t := by cases t <;> decide
  constructor
  · apply Int.le_of_not_gt
    intro a
    have q := Int.mul_self_lt_mul_self (Int.le_of_lt hw) (show W t < -r.e2 i by omega)
    rw [Int.neg_mul_neg] at q
    omega
  · apply Int.le_of_not_gt
    intro a
    have := Int.mul_self_lt_mul_self (Int.le_of_lt hw) a
    omega

private theorem channel_bound (t : Tier) (sk : Key) (r : Coins) (hk : Honest t sk)
    (hr : Short t r) (j : Nat) (hj : j < 71) :
    -(W t * K t) ≤ channel (rank t) sk.e r.rho j - channel (rank t) sk.s r.e1 j ∧
    channel (rank t) sk.e r.rho j - channel (rank t) sk.s r.e1 j ≤ W t * K t := by
  have key := key_budget t sk hk
  have nonneg : 0 ≤ dot70 r.e2 r.e2 := nn fun i _ => square _
  unfold Short at hr
  have p := weightedVec (W t) (K t) 1 (.inl rfl) j hj (rank t) sk.e r.rho
  have q := weightedVec (W t) (K t) (-1) (.inr rfl) j hj (rank t) sk.s r.e1
  have u := weightedVec (W t) (K t) (-1) (.inr rfl) j hj (rank t) sk.e r.rho
  have v := weightedVec (W t) (K t) 1 (.inl rfl) j hj (rank t) sk.s r.e1
  cases t <;> simp only [W, K] at * <;> omega

def noise (t : Tier) (sk : Key) (r : Coins) : Poly := fun i =>
  r.e2 i + product (rank t) sk.e r.rho i - product (rank t) sk.s r.e1 i

theorem fresh_bound (t : Tier) (sk : Key) (r : Coins) (hk : Honest t sk) (hr : Short t r)
    (i : Nat) (hi : i < 70) : -fresh t ≤ noise t sk r i ∧ noise t sk r i ≤ fresh t := by
  have he := e2_bound t r hr i hi
  have h1 := channel_bound t sk r hk hr i (by omega)
  have h2 := channel_bound t sk r hk hr 70 (by decide)
  have hp (x y : Vec) : product (rank t) x y i = channel (rank t) x y i - channel (rank t) x y 70 :=
    sumTo_sub _ _ _
  unfold noise fresh
  rw [hp, hp, Int.mul_add, Int.mul_one, ← Int.mul_assoc, Int.mul_comm (W t) 2, Int.mul_assoc]
  omega

/-! ## Cancellation for the actual matrix and its transpose

Choose integer representatives for A and for all short witnesses. Computing
the key and encryption in these lifts gives representatives of the corresponding
field elements. Only congruence of phases will be used by the decoder. -/

private theorem flip (x y : Poly) (i : Nat) : cycFull x y i = cycFull y x i := by
  unfold cycFull cycW
  rw [sumTo_swap]
  apply sumTo_congr
  intro j _
  apply sumTo_congr
  intro l _
  dsimp only
  rw [Nat.add_comm j l, Int.mul_comm]

private theorem cyc_slice (x y : Poly) (j : Nat) (hj : j < 71) :
    cycFull x y j = sumTo 71 (fun k => x ((j+71-k)%71) * y k) := by
  rw [flip, cycFull, cycW_slice _ j hj]
  exact sumTo_congr fun k _ => Int.mul_comm _ _

private theorem triple (x y z : Poly) (j : Nat) (hj : j < 71) :
    cycFull (cycFull x y) z j = cycFull (cycFull x z) y j := by
  have expand (a b : Poly) : cycFull (cycFull x a) b j =
      sumTo 71 (fun i => sumTo 71 (fun l => x (((j+71-i)%71+71-l)%71) * a l * b i)) := by
    rw [cyc_slice _ _ j hj]
    apply sumTo_congr
    intro i _
    rw [cyc_slice x a _ (Nat.mod_lt _ (by decide)), sumTo_mul_right]
  rw [expand, expand, sumTo_swap]
  apply sumTo_congr
  intro i hi
  apply sumTo_congr
  intro l hl
  have he : ((j+71-l)%71+71-i)%71 = ((j+71-i)%71+71-l)%71 := by omega
  rw [he, Int.mul_right_comm]

private theorem reduced (a b c : Poly) (i : Nat) (hi : i < 70) :
    mulPhi71 (mulPhi71 a b) c i =
      cycFull (cycFull (ext a) (ext b)) (ext c) i -
      cycFull (cycFull (ext a) (ext b)) (ext c) 70 := by
  let x := cycFull (ext a) (ext b)
  have h (j : Nat) (hj : j < 71) : cycFull (ext (mulPhi71 a b)) (ext c) j =
      cycFull x (ext c) j - x 70 * sumTo 71 (ext c) := by
    have hs := cycFull_shift x (ext c) (x 70) 0 j hj
    simp only [Int.sub_zero, Int.zero_mul, Int.mul_zero, Int.add_zero] at hs
    rw [← hs]
    apply cycW_congr
    intro k l hk _
    by_cases h : k < 70
    · rw [ext, ite_eq_left h]; rfl
    · rw [show k = 70 by omega, ext, ite_eq_right (by decide)]
      simp
  change cycFull _ _ _ - cycFull _ _ _ = _
  rw [h i (by omega), h 70 (by decide)]
  unfold x
  omega

private theorem exchange (a b c : Poly) (i : Nat) (hi : i < 70) :
    mulPhi71 (mulPhi71 a b) c i = mulPhi71 (mulPhi71 a c) b i := by
  rw [reduced _ _ _ i hi, reduced _ _ _ i hi, triple _ _ _ i (by omega),
    triple _ _ _ 70 (by decide)]

private theorem plus (a b c : Poly) (i : Nat) :
    mulPhi71 (fun k => a k + b k) c i = mulPhi71 a c i + mulPhi71 b c i := by
  have h (j : Nat) : cycFull (ext (fun k => a k + b k)) (ext c) j =
      cycFull (ext a) (ext c) j + cycFull (ext b) (ext c) j := by
    unfold cycFull
    rw [← cycW_add]
    apply cycW_congr
    intro k l _ _
    unfold ext
    split <;> simp [Int.add_mul]
  unfold mulPhi71
  rw [h, h]
  omega

private theorem distribute (n : Nat) (x : Vec) (b : Poly) (i : Nat) :
    mulPhi71 (fun j => sumTo n (fun k => x k j)) b i = sumTo n (fun k => mulPhi71 (x k) b i) := by
  induction n with
  | zero =>
    have z (j : Nat) : cycFull (ext (fun _ => 0)) (ext b) j = 0 := by
      unfold cycFull cycW
      simp [ext, sumTo_const]
    change mulPhi71 (fun _ => 0) b i = 0
    rw [mulPhi71, z, z]
    rfl
  | succ n ih =>
    simp only [sumTo_succ]
    rw [plus, ih]

private theorem product_add (n : Nat) (x y z : Vec) (i : Nat) :
    product n (fun j k => x j k + y j k) z i = product n x z i + product n y z i := by
  unfold product
  rw [← sumTo_add]
  exact sumTo_congr fun j _ => plus (x j) (y j) (z j) i

private theorem product_flip (n : Nat) (x y : Vec) (i : Nat) :
    product n x y i = product n y x i := by
  apply sumTo_congr
  intro j _
  rw [mulPhi71, mulPhi71, flip _ _ i, flip _ _ 70]

abbrev Matrix := Nat → Vec

theorem transpose (n : Nat) (a : Matrix) (s r : Vec) (i : Nat) (hi : i < 70) :
    product n (fun j => product n (a j) s) r i =
    product n (fun k => product n (fun j => a j k) r) s i := by
  unfold product
  simp only [distribute]
  rw [sumTo_swap]
  apply sumTo_congr
  intro k _
  exact sumTo_congr fun j _ => exchange (a j k) (s k) (r j) i hi

structure Ciphertext where
  u : Vec
  w : Poly

def publicKey (t : Tier) (a : Matrix) (sk : Key) : Vec :=
  fun j i => product (rank t) (a j) sk.s i + sk.e j i

def encrypt (t : Tier) (a : Matrix) (pk : Vec) (r : Coins) (m : Poly) : Ciphertext :=
  ⟨fun j i => product (rank t) (fun k => a k j) r.rho i + r.e1 j i,
   fun i => product (rank t) pk r.rho i + r.e2 i + delta * m i⟩

def phase (t : Tier) (sk : Key) (ct : Ciphertext) : Poly :=
  fun i => ct.w i - product (rank t) ct.u sk.s i

def credit (old v : Ciphertext) : Ciphertext :=
  ⟨fun j i => old.u j i + v.u j i, fun i => old.w i + v.w i⟩

theorem phase_encrypt (t : Tier) (a : Matrix) (sk : Key) (r : Coins) (m : Poly)
    (i : Nat) (hi : i < 70) :
    phase t sk (encrypt t a (publicKey t a sk) r m) i = delta * m i + noise t sk r i := by
  unfold publicKey
  simp only [phase, encrypt, noise, product_add]
  rw [transpose _ a sk.s r.rho i hi, product_flip _ r.e1 sk.s]
  omega

theorem phase_credit (t : Tier) (sk : Key) (old v : Ciphertext) (i : Nat) :
    phase t sk (credit old v) i = phase t sk old i + phase t sk v i := by
  simp only [phase, credit, product_add]
  omega

/-! ## Inductive record invariant and exact readback -/

def decoded (t : Tier) (sk : Key) (ct : Ciphertext) : Poly := fun i => decode (phase t sk ct i)
def balance (t : Tier) (sk : Key) (ct : Ciphertext) := value (decoded t sk ct)

def Opens (t : Tier) (sk : Key) (ct : Ciphertext) (m e : Poly) : Prop :=
  ∀ i, i < 70 → phase t sk ct i % pDsig = (delta * m i + e i) % pDsig

structure Valid (t : Tier) (sk : Key) (ct : Ciphertext) (n : Nat) (m e : Poly) : Prop where
  limit : n ≤ cap t
  count : ∀ i, i < 70 → 0 ≤ m i ∧ m i ≤ (n : Int) + 1
  bound : ∀ i, i < 70 → -(((n : Int) + 1) * fresh t) ≤ e i ∧ e i ≤ ((n : Int) + 1) * fresh t
  opens : Opens t sk ct m e

variable {t : Tier} {sk : Key} {ct : Ciphertext} {n : Nat} {m e : Poly}

theorem valid_margin (h : Valid t sk ct n m e) (i : Nat) (hi : i < 70) :
    0 ≤ m i ∧ m i < 256 ∧ -radius < e i ∧ e i < radius ∧
    -(delta/2) < e i ∧ e i < delta/2 := by
  have hn := h.limit
  have hm := h.count i hi
  have he := h.bound i hi
  cases t <;> simp only [cap, fresh, W, K, radius, delta, pDsig] at * <;> omega

private theorem read_opening (h : Opens t sk ct m e) (hc : Counts m)
    (he : ∀ i, i < 70 → -radius ≤ e i ∧ e i < radius) :
    balance t sk ct = value m := by
  unfold balance
  rw [value_eq, value_eq]
  apply sumTo_congr
  intro i hi
  have h70 : i < 70 := by omega
  exact congrArg (fun x => 2^i * x)
    (decode_exact _ _ _ (hc i h70) (he i h70) (h i h70)).1

theorem read_valid (h : Valid t sk ct n m e) : balance t sk ct = value m := by
  apply read_opening h.opens
  · intro i hi
    have := valid_margin h i hi
    omega
  · intro i hi
    have := valid_margin h i hi
    omega

theorem fresh_valid (a : Matrix) (hk : Honest t sk) (r : Coins) (hr : Short t r) (hm : Binary m) :
    Valid t sk (encrypt t a (publicKey t a sk) r m) 0 m (noise t sk r) := by
  refine ⟨Nat.zero_le _, ?_, ?_, ?_⟩
  · intro i hi
    rcases hm i hi with h | h <;> omega
  · intro i hi
    simpa using fresh_bound t sk r hk hr i hi
  · intro i hi
    rw [phase_encrypt _ _ _ _ _ i hi]

theorem add_valid (h : Valid t sk ct n m e) {v : Ciphertext} {x f : Poly}
    (hv : Valid t sk v 0 x f) (room : n < cap t) :
    Valid t sk (credit ct v) (n+1) (fun i => m i + x i) (fun i => e i + f i) := by
  refine ⟨room, ?_, ?_, ?_⟩
  · intro i hi
    have := h.count i hi
    have := hv.count i hi
    omega
  · intro i hi
    have h1 := h.bound i hi
    have h2 := hv.bound i hi
    rw [Int.natCast_add, Int.add_mul ((n : Int) + ↑(1 : Nat)) 1]
    simp only [Int.natCast_one, Int.natCast_zero, Int.zero_add, Int.one_mul] at *
    omega
  · intro i hi
    rw [phase_credit, Int.add_emod, h.opens i hi, hv.opens i hi, ← Int.add_emod,
      Int.mul_add, show delta*m i + e i + (delta*x i + f i) =
        delta*m i + delta*x i + (e i + f i) by omega]

theorem value_add (x y : Poly) : value (fun i => x i + y i) = value x + value y := by
  rw [value_eq, value_eq, value_eq]
  unfold unpack
  simp only [Int.mul_add, sumTo_add]

/-- The sender's 29 offset noise bits. -/
def offsetNoise (bits : Vec) : Poly := fun i => unpack 29 (bits i) - radius

theorem offset_range (bits : Vec) (h : ∀ i, i < 70 → ∀ j, j < 29 → Bit (bits i j)) :
    ∀ i, i < 70 → -radius ≤ offsetNoise bits i ∧ offsetNoise bits i < radius := by
  intro i hi
  have := bits_recompose_range 29 _ (h i hi)
  unfold offsetNoise unpack radius
  omega

/-- Extracted relation after key binding. The outputs are represented by the
two encryption expressions below. The original ciphertext is arbitrary. -/
structure Witness where
  counts : Poly
  errorBits : Vec
  amount : Poly
  change : Poly
  carry : Poly
  total : Poly
  pay : Coins
  reset : Coins

structure Extracted (t : Tier) (sender : Key) (old : Ciphertext) (w : Witness) : Prop where
  rows : Rows w.counts w.amount w.change w.carry w.total
  bits : ∀ i, i < 70 → ∀ j, j < 29 → Bit (w.errorBits i j)
  input : Opens t sender old w.counts (offsetNoise w.errorBits)
  pay : Short t w.pay
  reset : Short t w.reset

/-- Read the suffix of the projected rings in the prover's order.
A plane contains the same bit of all 70 coefficients. -/
def unpackWitness (t : Tier) (b : Nat → Vec) (pay reset : Coins) : Witness :=
  let slot := fun l => atRing b (internal t + l)
  ⟨fun i => unpack 8 (fun j => slot (29+j) i), fun i j => slot j i,
   slot 37, slot 38, slot 39, slot 40, pay, reset⟩

theorem from_projected {b : Nat → Vec} (h : Projected t b) (pay reset : Coins)
    (sp : Short t pay) (sr : Short t reset) (old : Ciphertext)
    (checks : let w := unpackWitness t b pay reset
              Traces w.counts w.amount w.change w.carry w.total)
    (opening : let w := unpackWitness t b pay reset
               Opens t sk old w.counts (offsetNoise w.errorBits)) :
    Extracted t sk old (unpackWitness t b pay reset) := by
  refine ⟨⟨?_, caller_binary h 37 (by decide), caller_binary h 38 (by decide),
    caller_binary h 39 (by decide), caller_binary h 40 (by decide), checks⟩, ?_, opening, sp, sr⟩
  · intro i hi
    exact bits_recompose_range 8 (fun j => atRing b (internal t + (29+j)) i)
      (fun j hj => caller_binary h (29+j) (by omega) i hi)
  · intro i hi j hj
    exact caller_binary h j (by omega) i hi

def payment (t : Tier) (a : Matrix) (receiver : Key) (w : Witness) :=
  encrypt t a (publicKey t a receiver) w.pay w.amount

def replacement (t : Tier) (a : Matrix) (sender : Key) (w : Witness) :=
  encrypt t a (publicKey t a sender) w.reset w.change

/-- Apply an accepted transfer. The equations concern decoded records and
the amount that the recipient reads. Both output records satisfy the very
same invariant required at the next step, including at the credit limit. -/
theorem transfer_sound (a : Matrix) {sender receiver : Key} {old dst : Ciphertext}
    (hs : Honest t sender) (hr : Honest t receiver) {w : Witness} (h : Extracted t sender old w)
    (receiverOK : Valid t receiver dst n m e) (room : n < cap t) :
    let pay := payment t a receiver w
    let new := replacement t a sender w
    let v := balance t receiver pay
    let input := balance t sender old
    input = v + balance t sender new ∧ 0 ≤ v ∧ v ≤ input ∧ input < 2^64 ∧
    balance t receiver (credit dst pay) = balance t receiver dst + v ∧
    Valid t sender new 0 w.change (noise t sender w.reset) ∧
    Valid t receiver (credit dst pay) (n+1) (fun i => m i + w.amount i)
      (fun i => e i + noise t receiver w.pay i) := by
  have inValue := read_opening h.input h.rows.counts (offset_range _ h.bits)
  have outOK := fresh_valid a hs _ h.reset h.rows.change
  have payOK := fresh_valid a hr _ h.pay h.rows.amount
  have nextOK := add_valid receiverOK payOK room
  dsimp only [payment, replacement]
  rw [inValue, read_valid payOK, read_valid outOK, read_valid nextOK, read_valid receiverOK, value_add]
  obtain ⟨a1, a2, a3, a4⟩ := conservation h.rows
  exact ⟨a1, a2, a3, a4, rfl, outOK, nextOK⟩

/-! ## Verification precedes decryption

An observable call flag distinguishes skipping the key operation from
computing a result and discarding it. The rejection theorem is independent
of the decryption function, including its return type. -/

def verify_before_decrypt {α : Type} (ok : Bool) (openAmount : Unit → α) : Bool × Option α :=
  if ok then (true, some (openAmount ())) else (false, none)

theorem rejected_no_key_use {α : Type} (f g : Unit → α) :
    verify_before_decrypt false f = (false, none) ∧
    verify_before_decrypt false f = verify_before_decrypt false g := ⟨rfl, rfl⟩

theorem verified_amount (a : Matrix) {sender receiver : Key} {old : Ciphertext} {w : Witness}
    (hr : Honest t receiver) (h : Extracted t sender old w) :
    verify_before_decrypt true (fun _ => balance t receiver (payment t a receiver w)) =
      (true, some (value w.amount)) := by
  have ok := fresh_valid a hr _ h.pay h.rows.amount
  simp only [verify_before_decrypt, payment, read_valid ok, ↓reduceIte]

/-- The three public widths are checked before invoking LNP-Lite. A successful
check must bind *these* two ciphertext lifts to the extracted witness. -/
structure Request where
  old : Ciphertext
  new : Ciphertext
  pay : Ciphertext
  oldRank : Nat
  newRank : Nat
  payRank : Nat

def Widths (t : Tier) (q : Request) : Prop :=
  q.oldRank = rank t ∧ q.newRank = rank t ∧ q.payRank = rank t

def verify (t : Tier) (q : Request) (proofOK : Bool) : Bool :=
  q.oldRank == rank t && q.newRank == rank t && q.payRank == rank t && proofOK

def Bound (t : Tier) (a : Matrix) (sender receiver : Key) (q : Request) (w : Witness) :=
  Extracted t sender q.old w ∧ q.new = replacement t a sender w ∧ q.pay = payment t a receiver w

/-- The computational premise on the verifier, restricted to registered keys. -/
def Extraction (t : Tier) (a : Matrix) (sender receiver : Key) (q : Request) (ok : Bool) :=
  verify t q ok = true → ∃ w, Bound t a sender receiver q w

theorem wrong_width (q : Request) (ok : Bool) (bad : ¬ Widths t q) :
    verify t q ok = false := by
  unfold Widths at bad
  simp only [verify, Bool.eq_false_iff]
  grind

/-- A malformed request has no key call, irrespective of what decryption
would return. The width-only case above needs no extraction premise. -/
theorem malformed_rejected {α : Type} {a : Matrix} {sender receiver : Key}
    {q : Request} {ok : Bool} (sound : Extraction t a sender receiver q ok)
    (bad : ¬ ∃ w, Bound t a sender receiver q w) (decrypt : Ciphertext → α) :
    verify_before_decrypt (verify t q ok) (fun _ => decrypt q.pay) = (false, none) := by
  cases hv : verify t q ok with
  | false => rfl
  | true => exact False.elim (bad (sound hv))

/-- The public verifier and state transition, conditional on extraction.
No assumed conservation, decryption success or bound on the old sender value. -/
theorem accepted_transfer {a : Matrix} {sender receiver : Key} {q : Request} {ok : Bool}
    (sound : Extraction t a sender receiver q ok) (accept : verify t q ok = true)
    (hs : Honest t sender) (hr : Honest t receiver)
    {dst : Ciphertext} (good : Valid t receiver dst n m e) (room : n < cap t) :
    let v := balance t receiver q.pay
    let input := balance t sender q.old
    input = v + balance t sender q.new ∧ 0 ≤ v ∧ v ≤ input ∧ input < 2^64 ∧
    balance t receiver (credit dst q.pay) = balance t receiver dst + v ∧
    (∃ x f, Valid t sender q.new 0 x f) ∧
    (∃ y g, Valid t receiver (credit dst q.pay) (n+1) y g) ∧
    verify_before_decrypt (verify t q ok) (fun _ => balance t receiver q.pay) = (true, some v) := by
  obtain ⟨w, hw, hn, hp⟩ := sound accept
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := transfer_sound a hs hr hw good room
  dsimp only
  rw [hn, hp, accept]
  exact ⟨a1, a2, a3, a4, a5, ⟨_, _, a6⟩, ⟨_, _, a7⟩, rfl⟩

/-! ## Concrete nonempty relation at both tiers -/

private def zero : Poly := fun _ => 0
private def emptyCoins : Coins := ⟨fun _ => zero, fun _ => zero, zero⟩
private def unitBit : Poly := fun i => if i = 0 then 1 else 0
private def unitSpend : Witness :=
  ⟨unitBit, fun _ i => if i = 28 then 1 else 0, unitBit, zero, unitBit, unitBit,
    emptyCoins, emptyCoins⟩

private theorem emptyShort (t : Tier) : Short t emptyCoins := by
  simp only [Short, energy, emptyCoins, dot70, zero, sumTo_const, Int.mul_zero,
    Int.add_zero]
  cases t <;> decide

private theorem noNoise (t : Tier) (sk : Key) (i : Nat) : noise t sk emptyCoins i = 0 := by
  have hz (x : Poly) (j : Nat) : cycFull (ext x) (ext zero) j = 0 := by
    simp [cycFull, cycW, ext, zero, sumTo_const]
  simp only [noise, product, emptyCoins, mulPhi71, hz, Int.sub_self, sumTo_const,
    Int.mul_zero, Int.add_zero, zero]

private theorem unitRows : Rows unitBit unitBit zero unitBit unitBit := by
  have b : Binary unitBit := by
    intro i _
    unfold unitBit Bit
    split <;> simp
  refine ⟨?_, b, (fun _ _ => .inl rfl), b, b, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i hi
    rcases b i hi with h | h <;> omega
  all_goals decide

/-- One unit moves from a one-unit account into an empty one at either
rank. The zero coins make this an existence proof, not a sampling rule. -/
theorem inhabited (t : Tier) (a : Matrix) (sender receiver : Key)
    (hs : Honest t sender) (hr : Honest t receiver) :
    ∃ q dst, Extraction t a sender receiver q true ∧ verify t q true = true ∧
      (∃ x f, Valid t receiver dst 0 x f) ∧ 0 < cap t ∧
      balance t sender q.old = 1 ∧ balance t sender q.new = 0 ∧
      balance t receiver q.pay = 1 ∧ balance t receiver (credit dst q.pay) = 1 := by
  let old := encrypt t a (publicKey t a sender) emptyCoins unitBit
  let dst := encrypt t a (publicKey t a receiver) emptyCoins zero
  let q : Request := ⟨old, replacement t a sender unitSpend, payment t a receiver unitSpend,
    rank t, rank t, rank t⟩
  have ok : Extracted t sender old unitSpend := by
    refine ⟨unitRows, ?_, ?_, emptyShort t, emptyShort t⟩
    · intro i _ j _
      simp only [unitSpend, Bit]
      split <;> simp
    · intro i hi
      unfold old
      rw [phase_encrypt _ _ _ _ _ i hi, noNoise]
      have he : offsetNoise unitSpend.errorBits i = 0 := by
        change unpack 29 (fun j => if j = 28 then 1 else 0) - radius = 0
        decide
      rw [he]
      rfl
  have room : 0 < cap t := by cases t <;> decide
  have hd := fresh_valid a hr emptyCoins (emptyShort t) unitRows.change
  have hp := fresh_valid a hr emptyCoins (emptyShort t) unitRows.amount
  have hn := fresh_valid a hs emptyCoins (emptyShort t) unitRows.change
  have ho := fresh_valid a hs emptyCoins (emptyShort t) unitRows.amount
  refine ⟨q, dst, fun _ => ⟨unitSpend, ok, rfl, rfl⟩, ?_, ⟨_, _, hd⟩, room, ?_, ?_, ?_, ?_⟩
  · simp [q, verify]
  · exact (read_valid ho).trans (by decide)
  · exact (read_valid hn).trans (by decide)
  · exact (read_valid hp).trans (by decide)
  · exact (read_valid (add_valid hd hp room)).trans (by decide)

theorem honest_keys_exist (t : Tier) : ∃ sk, Honest t sk := by
  exact ⟨⟨fun _ => zero, fun _ => zero⟩, fun _ _ _ _ => by simp [zero]⟩

#assert_std_axioms parameters value_eq padding_zero conservation tooth_output_width decode_exact
#assert_std_axioms unique_opening caller_binary key_budget fresh_bound transpose phase_encrypt phase_credit
#assert_std_axioms valid_margin read_valid fresh_valid add_valid value_add offset_range from_projected
#assert_std_axioms transfer_sound rejected_no_key_use verified_amount wrong_width malformed_rejected
#assert_std_axioms accepted_transfer inhabited honest_keys_exist

end Dsig.Crypto.ConfTransferSound
