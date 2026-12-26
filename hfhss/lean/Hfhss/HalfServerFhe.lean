-- SPDX-License-Identifier: AGPL-3.0-or-later
import Hfhss.Tactics
import Dsig.Tooth
import Dsig.Tactics.StdAxioms
import Hfhss.PartialUplift
import Hfhss.ZeroCustodianRlwe

/-!
# 1.5-server monomial-assisted lookups (`crates/dark-pouw/src/half_server_fhe.rs`)

1. **Extraction** (`invMono_mul_zero`, `monomial_lut_extract`, `monomial_lut_phase`, `monomial_lut_noise`): the
   constant coefficient of `X^{-u} * P_mu` in `Z[X]/(X^N + 1)` with `u = (x + mu) mod M`, `M <= N`, is `+f(x)`;
   with an encryption error `E` the phase is `Delta f(x) + (E * P_mu)_0`, and that error is at most `B ||P_mu||_1`.
2. **Blinding** (`blind_unique`, `blind_uniform`, `blind_view_indep`, `blindPoly_l1`): `mu -> (x + mu) mod M` is a
   bijection of `Z_M`, so every test of `u` has the same sum over `mu` for every `x`; `||P_mu||_1` does not
   depend on `mu`, so the tracked noise bound is public.
3. **Flooding** (`flood_advantage`): for uniform flood over `N = 2F + 1` points, any integer indicator
   distinguishes the flood from the flood shifted by `delta` with advantage at most `delta / N`.
4. **Decoding** (`wire_decode`, `gadget_covers`, `switch_in_budget`, `flood_budget`).
5. **Canaries** (`canary_accepts_iff`, `single_canary_accepting_positions`, `constant_cheat_extract`): a batch is
   accepted exactly when all replies are well-formed and every canary opens correctly; a uniformly placed canary accepts in
   `n - #corrupted` of its `n` positions; a constant `kappa * X^0` answer extracts a value independent of `x`.
6. **Retirement** (`retired_absorbs`, `failed_canary_retires`). The verdict both use is the batch verifier's:
   with one canary among well-formed replies `verifyBatch` is the equality test of the count
   (`verifyBatch_oneCanary`, `single_canary_batch_accepting_positions`), and a wrong canary reply erases the key
   (`wrong_canary_reply_retires`).
7. **Gated product** (`quarter_square`, `quarter_square_mod`).

Not formalized here: pseudorandomness of the ring public-key encryptions, the preimage resistance that stops a
real query being opened as a canary, and non-collusion of server and helper.
-/

namespace Hfhss.HalfServerFhe

open Hfhss
open Hfhss.StreamReinsPire

/-! ## 1. Negacyclic monomial extraction -/

/-- `X^{-u}` in `Z[X]/(X^N + 1)`: `1` for `u = 0`, `-X^{N-u}` otherwise. -/
def invMono {N : Nat} (u : Fin N) (i : Fin N) : Int :=
  if h : u.val = 0 then (if i.val = 0 then 1 else 0)
  else if i = ⟨N - u.val, by have := u.isLt; omega⟩ then -1 else 0

/-- The constant coefficient of `X^{-u} * p` is `p_u`. -/
theorem invMono_mul_zero {N : Nat} (u : Fin N) (p : Fin N → Int) :
    mulNegacyclic (invMono u) p ⟨0, by have := u.isLt; omega⟩ = p u := by
  have hN : 0 < N := by have := u.isLt; omega
  unfold mulNegacyclic
  by_cases hu : u.val = 0
  · rw [finSum_eq_single (⟨0, hN⟩ : Fin N)]
    · rw [finSum_eq_single u]
      · simp [invMono, hu]
      · intro l hl
        have h1 : ¬((0 : Nat) + l.val = 0) := fun h => hl (Fin.ext (show l.val = u.val by omega))
        have h2 : ¬((0 : Nat) + l.val = N + 0) := by have := l.isLt; omega
        simp only [eq_false h1, eq_false h2, ↓reduceIte]
    · intro k hk
      have h1 : k.val ≠ 0 := fun h => hk (Fin.ext h)
      apply finSum_eq_zero
      intro l
      simp [invMono, hu, h1]
  · have hk0 : N - u.val < N := by omega
    rw [finSum_eq_single (⟨N - u.val, hk0⟩ : Fin N)]
    · rw [finSum_eq_single u]
      · have h2 : N - u.val + u.val = N + 0 := by omega
        have h3 : N ≠ 0 := by omega
        simp [invMono, hu, h2, h3]
      · intro l hl
        have h1 : ¬(N - u.val + l.val = 0) := by omega
        have h2 : ¬(N - u.val + l.val = N + 0) := by
          intro h; apply hl; apply Fin.ext; omega
        simp only [eq_false h1, eq_false h2, ↓reduceIte]
    · intro k hk
      apply finSum_eq_zero
      intro l
      have : invMono u k = 0 := by simp [invMono, hu, hk]
      simp [this]

/-- `P_mu = sum_{w < M} f((w - mu) mod M) X^w`. -/
def blindPoly (N M : Nat) (f : Nat → Int) (mu : Nat) (w : Fin N) : Int :=
  if w.val < M then f ((w.val + M - mu) % M) else 0

theorem unblind (M x mu : Nat) (hx : x < M) (hmu : mu < M) : ((x + mu) % M + M - mu) % M = x := by
  by_cases h : x + mu < M
  · rw [Nat.mod_eq_of_lt h]
    have : x + mu + M - mu = x + M := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  · have h1 : (x + mu) % M = x + mu - M := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have : x + mu - M + M - mu = x := by omega
    rw [this, Nat.mod_eq_of_lt hx]

/-- **`monomial_lut_extract`**: `coeff_0(X^{-u} * P_mu) = f(x)` for `u = (x + mu) mod M`. -/
theorem monomial_lut_extract (N M x mu : Nat) (f : Nat → Int) (hMN : M ≤ N) (hx : x < M) (hmu : mu < M) :
    mulNegacyclic (invMono (N := N) ⟨(x + mu) % M, Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hMN⟩)
      (blindPoly N M f mu) ⟨0, by omega⟩ = f x := by
  rw [invMono_mul_zero]
  have h : (x + mu) % M < M := Nat.mod_lt _ (by omega)
  simp only [blindPoly, h, ↓reduceIte, unblind M x mu hx hmu]

theorem mulNegacyclic_smul_left {n : Nat} (c : Int) (a b : Fin n → Int) (u : Fin n) :
    mulNegacyclic (fun i => c * a i) b u = c * mulNegacyclic a b u := by
  unfold mulNegacyclic
  rw [← finSum_mul_left]
  apply finSum_congr
  intro k
  rw [← finSum_mul_left]
  apply finSum_congr
  intro l
  by_cases h1 : k.val + l.val = u.val
  · simp only [eq_true h1, ↓reduceIte, Int.mul_assoc]
  · by_cases h2 : k.val + l.val = n + u.val
    · simp only [eq_false h1, eq_true h2, ↓reduceIte, Int.mul_assoc, Int.mul_neg]
    · simp only [eq_false h1, eq_false h2, ↓reduceIte, Int.mul_zero]

/-- **`monomial_lut_phase`**: multiplying the helper's phase `Delta X^{-u} + E` by `P_mu` gives
`Delta f(x) + (E * P_mu)_0` in the constant coefficient. -/
theorem monomial_lut_phase (N M x mu : Nat) (f : Nat → Int) (Delta : Int) (E : Fin N → Int)
    (hMN : M ≤ N) (hx : x < M) (hmu : mu < M) :
    mulNegacyclic (fun i => Delta * invMono (N := N) ⟨(x + mu) % M, Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hMN⟩ i + E i)
      (blindPoly N M f mu) ⟨0, by omega⟩ = Delta * f x + mulNegacyclic E (blindPoly N M f mu) ⟨0, by omega⟩ := by
  rw [Hfhss.ZeroCustodian.mulNegacyclic_add_left, mulNegacyclic_smul_left,
    monomial_lut_extract N M x mu f hMN hx hmu]

/-- The extraction error is at most `B ||P_mu||_1`. -/
theorem monomial_lut_noise {N : Nat} (B L : Nat) (E P : Fin N → Int) (hE : ∀ i, (E i).natAbs ≤ B)
    (hP : Hfhss.PartialUplift.l1Norm P ≤ L) (c : Fin N) : (mulNegacyclic E P c).natAbs ≤ L * B := by
  have h := Hfhss.PartialUplift.mulNegacyclic_bound (2 * B) L E P (fun k => by have := hE k; omega) hP c
  have e : L * (2 * B) = 2 * (L * B) := by rw [Nat.mul_left_comm]
  omega

/-! ## 2. Blinding -/

/-- For every `x` and `u` exactly one mask sends `x` to `u`. -/
theorem blind_unique (M x u : Nat) (hx : x < M) (hu : u < M) :
    ∃ mu, mu < M ∧ (x + mu) % M = u ∧ ∀ mu', mu' < M → (x + mu') % M = u → mu' = mu := by
  have key : ∀ mu, mu < M → ((x + mu) % M = u ↔ mu = (u + M - x) % M) := by
    intro mu hmu
    have a : (x + mu) % M = if x + mu < M then x + mu else x + mu - M := by
      split
      · exact Nat.mod_eq_of_lt (by assumption)
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have b : (u + M - x) % M = if u < x then u + M - x else u - x := by
      split
      · exact Nat.mod_eq_of_lt (by omega)
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
    rw [a, b]
    split <;> split <;> omega
  have hlt : (u + M - x) % M < M := Nat.mod_lt _ (by omega)
  exact ⟨_, hlt, (key _ hlt).2 rfl, fun mu' h1 h2 => (key mu' h1).1 h2⟩

theorem rangeSum_head (f : Nat → Int) : ∀ n, rangeSum (n + 1) f = f 0 + rangeSum n (fun k => f (k + 1))
  | 0 => by simp [rangeSum]
  | n + 1 => by
    have ih := rangeSum_head f n
    simp only [rangeSum] at ih ⊢
    omega

/-- Rotating a sum over `Z_M` by one does not change it. -/
theorem rangeSum_rotate_one (M : Nat) (g : Nat → Int) :
    rangeSum M (fun k => g ((k + 1) % M)) = rangeSum M g := by
  cases M with
  | zero => rfl
  | succ m =>
    have h1 : rangeSum m (fun k => g ((k + 1) % (m + 1))) = rangeSum m (fun k => g (k + 1)) :=
      rangeSum_congr (fun k hk => by rw [Nat.mod_eq_of_lt (by omega)])
    have h2 := rangeSum_head g m
    simp only [rangeSum, Nat.mod_self] at h2 ⊢
    omega

/-- **`blind_uniform`**: the sum of any test over `u = (x + mu) mod M`, `mu` ranging over `Z_M`, is the sum of the
test over `Z_M`. -/
theorem blind_uniform (M x : Nat) (g : Nat → Int) :
    rangeSum M (fun mu => g ((x + mu) % M)) = rangeSum M g := by
  induction x generalizing g with
  | zero =>
    exact rangeSum_congr (fun k hk => by rw [Nat.zero_add, Nat.mod_eq_of_lt hk])
  | succ x ih =>
    have h : rangeSum M (fun mu => g ((x + 1 + mu) % M)) =
        rangeSum M (fun mu => (fun v => g ((v + 1) % M)) ((x + mu) % M)) := by
      apply rangeSum_congr
      intro k _
      show g ((x + 1 + k) % M) = g (((x + k) % M + 1) % M)
      rw [Nat.mod_add_mod]
      congr 2
      omega
    rw [h, ih (fun v => g ((v + 1) % M)), rangeSum_rotate_one]

/-- The helper's view of `u` has the same law for any two activations. -/
theorem blind_view_indep (M x x' : Nat) (g : Nat → Int) :
    rangeSum M (fun mu => g ((x + mu) % M)) = rangeSum M (fun mu => g ((x' + mu) % M)) := by
  rw [blind_uniform, blind_uniform]

/-- `||P_mu||_1` over its `M` support does not depend on `mu`. -/
theorem blindPoly_l1 (M mu : Nat) (f : Nat → Int) (hmu : mu ≤ M) :
    rangeSum M (fun w => ((f ((w + M - mu) % M)).natAbs : Int)) = rangeSum M (fun w => ((f w).natAbs : Int)) := by
  have h : rangeSum M (fun w => ((f ((w + M - mu) % M)).natAbs : Int)) =
      rangeSum M (fun w => (fun v => ((f v).natAbs : Int)) ((M - mu + w) % M)) := by
    apply rangeSum_congr
    intro k _
    show ((f ((k + M - mu) % M)).natAbs : Int) = ((f ((M - mu + k) % M)).natAbs : Int)
    have : k + M - mu = M - mu + k := by omega
    rw [this]
  rw [h]
  exact blind_uniform M (M - mu) (fun v => ((f v).natAbs : Int))

/-! ## 3. Flooding -/

theorem rangeSum_split (f : Nat → Int) (a : Nat) :
    ∀ b, rangeSum (a + b) f = rangeSum a f + rangeSum b (fun k => f (a + k))
  | 0 => by simp [rangeSum]
  | b + 1 => by
    have ih := rangeSum_split f a b
    show rangeSum (a + b) f + f (a + b) = rangeSum a f + (rangeSum b (fun k => f (a + k)) + f (a + b))
    omega

theorem rangeSum_unit_bounds (f : Nat → Int) (h : ∀ k, 0 ≤ f k ∧ f k ≤ 1) :
    ∀ n, 0 ≤ rangeSum n f ∧ rangeSum n f ≤ (n : Int)
  | 0 => by simp [rangeSum]
  | n + 1 => by
    have ih := rangeSum_unit_bounds f h n
    have := h n
    simp only [rangeSum]
    omega

/-- **`flood_advantage`**: over a uniform flood on `N` consecutive points, no integer indicator separates the
flood from its shift by `delta` by more than `delta` of the `N` outcomes. -/
theorem flood_advantage (N delta : Nat) (g : Nat → Int) (h : ∀ k, 0 ≤ g k ∧ g k ≤ 1) :
    (rangeSum N (fun k => g (delta + k)) - rangeSum N g).natAbs ≤ delta := by
  have a := rangeSum_split g delta N
  have b := rangeSum_split g N delta
  rw [Nat.add_comm delta N] at a
  have c := rangeSum_unit_bounds g h delta
  have d := rangeSum_unit_bounds (fun k => g (N + k)) (fun k => h _) delta
  omega

/-! ## 4. Decoding -/

/-- A wire phase within half a message step of `u W / M` decodes to `u`. -/
theorem wire_decode (W M phase u : Int) (hW : 0 < W) (lo : -W ≤ 2 * (phase * M - u * W))
    (hi : 2 * (phase * M - u * W) < W) : (2 * (phase * M) + W) / (2 * W) = u := by
  have h := decode_exact W hW u (2 * (phase * M - u * W)) (by omega) (by omega)
  have e : 2 * W * u + 2 * (phase * M - u * W) + W = 2 * (phase * M) + W := by grind
  rwa [e] at h

/-- `HALF_Z_BITS` and `HALF_ELL` of the crate, whose modulus is `qStream58`. -/
def zBits : Nat := 11
def ell : Nat := 6

/-- Center a residue as in `center_q`, before extracting any digits. -/
def centered (c : Nat) : Int :=
  if c > qStream58 / 2 then (c : Int) - qStream58 else c

/-- The low digits of `decompose` use Euclidean remainders. The last digit
is the remaining signed quotient, with no truncation. -/
def digits : Nat → Int → List Int
  | 0, v => [v]
  | n + 1, v =>
    let d := (v + 1024) % 2048 - 1024
    d :: digits n ((v - d) / 2048)

def expandDigits : List Int → Int
  | [] => 0
  | d :: ds => d + 2 ^ zBits * expandDigits ds

theorem digits_spec (n : Nat) (v : Int) :
    (digits n v).length = n + 1 ∧ expandDigits (digits n v) = v := by
  induction n generalizing v with
  | zero => simp [digits, expandDigits]
  | succ n ih =>
    let d := (v + 1024) % 2048 - 1024
    obtain ⟨hl, he⟩ := ih ((v - d) / 2048)
    change (d :: digits n ((v - d) / 2048)).length = _ ∧
      d + 2048 * expandDigits (digits n ((v - d) / 2048)) = v
    rw [List.length_cons, hl, he]
    unfold d
    exact ⟨rfl, by omega⟩

/-- A carry of magnitude at most `b * 2048` leaves a quotient of magnitude at
most `b`, including a tie at a negative half-step. -/
private theorem digits_bound (n : Nat) (v : Int) (h : v.natAbs ≤ 1024 * 2048 ^ n) :
    ∀ d ∈ digits n v, d.natAbs ≤ 1024 := by
  induction n generalizing v with
  | zero => simpa [digits] using h
  | succ n ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc] at h
    intro d hd
    rw [digits] at hd
    rcases List.mem_cons.mp hd with rfl | hm
    · omega
    · exact ih _ (by omega) d hm

/-- Every canonical residue has an exact six-digit signed expansion. The
bound applies to each digit, including the untruncated high quotient. -/
theorem gadget_covers :
    qStream58 < 2 ^ (zBits * ell) ∧ 2 ^ (zBits * (ell - 1)) < qStream58 ∧
    ∀ c < qStream58, let ds := digits (ell - 1) (centered c)
      ds.length = ell ∧ expandDigits ds = centered c ∧
      expandDigits ds % (qStream58 : Int) = c ∧
      ∀ d ∈ ds, d.natAbs ≤ 2 ^ (zBits - 1) := by
  refine ⟨by decide, by decide, ?_⟩
  intro c hc ds
  obtain ⟨hl, he⟩ := digits_spec (ell - 1) (centered c)
  refine ⟨hl, he, ?_, digits_bound _ _ ?_⟩
  · rw [he]
    unfold centered
    have hmod : (c : Int) % qStream58 = c := Int.emod_eq_of_lt (by omega) (by omega)
    split
    · rw [Int.sub_emod_right, hmod]
    · exact hmod
  · change (centered c).natAbs ≤ 36893488147419103232
    unfold centered
    unfold qStream58 at *
    split <;> omega

/-- The fifth digit would have to absorb too large a quotient. -/
#tooth five_digits_overflow :
    ∃ d ∈ digits (ell - 2) (centered (qStream58 / 2)), 2 ^ (zBits - 1) < d.natAbs := by
  refine ⟨(digits (ell - 2) (centered (qStream58 / 2)))[4], ?_, ?_⟩
  · exact List.getElem_mem _
  · decide +kernel

/-- The key switch's worst error, `n ell 2^(zBits - 1) eta`, and that of an encryption under a public key, `(2 n + 1) eta`, with `eta = 512`,
are together below the `2^43` that the budgets below leave for them. -/
theorem switch_in_budget : ∀ n ∈ [2048, 4096], n * ell * 2 ^ (zBits - 1) * 512 + (2 * n + 1) * 512 < 2 ^ 43 := by decide

/-- `M = 64`, wire `2^22`: a flood of radius `7 Delta / 16` plus `2^43` of other noise stays inside the decoding window after the
switch (`(F + delta) W / q + n/2 + 3 <= W / (2M)`), for `Everyday80`'s `n = 2048` and `Standard128`'s `n = 4096`. -/
theorem flood_budget :
    ∀ n ∈ [2048, 4096], ((qStream58 / 64 / 2 - qStream58 / 64 / 16) + 2 ^ 43) * 2 ^ 22 / qStream58 + n / 2 + 3 ≤ 2 ^ 22 / (2 * 64) := by
  decide

/-! ## 5. Canaries -/

/-- The equality test on already well-formed and opened slots, used for the placement count. -/
def accepts {α : Type} [DecidableEq α] (canary : List Nat) (expected got : Nat → α) : Bool :=
  canary.all (fun i => decide (got i = expected i))

/-- A helper reply has two polynomials. A missing reply or seed models an error. -/
structure Reply where
  c0 : List Nat
  c1 : List Nat
  deriving DecidableEq

inductive Slot where
  | real
  | canary (u : Nat) (opened : Option Nat)

/-- Check the received limbs before inspecting any canary opening. -/
def checkSlot (n : Nat) (encrypt : Nat → Nat → Reply) (slot : Slot) (answer : Option Reply) : Bool :=
  match answer with
  | none => false
  | some a =>
    if a.c0.length != n || a.c1.length != n || (a.c0 ++ a.c1).any (· ≥ qStream58) then false
    else match slot with
    | .real => true
    | .canary u seed => seed.any fun s => decide (encrypt u s = a)

/-- All answers are recorded before opening any canary. A batch with a missing
or extra answer fails even when the matching prefix would pass. -/
def verifyBatch (n : Nat) (encrypt : Nat → Nat → Reply) : List Slot → List (Option Reply) → Bool
  | [], [] => true
  | s :: ss, a :: as => checkSlot n encrypt s a && verifyBatch n encrypt ss as
  | _, _ => false

/-- The reply is present, both polynomials have canonical coefficients, and
each canary is exactly the encryption recomputed from its opened seed. -/
def Correct (n : Nat) (encrypt : Nat → Nat → Reply) (slot : Slot) (answer : Option Reply) : Prop :=
  ∃ a, answer = some a ∧ a.c0.length = n ∧ a.c1.length = n ∧
    (∀ v ∈ a.c0 ++ a.c1, v < qStream58) ∧
    ∀ u seed, slot = .canary u seed → ∃ s, seed = some s ∧ encrypt u s = a

theorem checkSlot_iff (n : Nat) (encrypt : Nat → Nat → Reply) (slot : Slot) (answer : Option Reply) :
    checkSlot n encrypt slot answer = true ↔ Correct n encrypt slot answer := by
  cases answer with
  | none => simp [checkSlot, Correct]
  | some a =>
    cases slot with
    | real => simp [checkSlot, Correct, or_imp, forall_and, and_assoc]
    | canary u seed => cases seed <;> simp [checkSlot, Correct, or_imp, forall_and, and_assoc]

/-- A successful batch pairs up all the submitted slots and replies, in order.
The pointwise specification covers failed openings, malformed real answers and
arity errors as well as incorrect encryptions. -/
theorem canary_accepts_iff (n : Nat) (encrypt : Nat → Nat → Reply)
    (slots : List Slot) (answers : List (Option Reply)) :
    verifyBatch n encrypt slots answers = true ↔ slots.length = answers.length ∧
      ∀ p ∈ slots.zip answers, Correct n encrypt p.1 p.2 := by
  induction slots generalizing answers with
  | nil => cases answers <;> simp [verifyBatch]
  | cons s ss ih =>
    cases answers with
    | nil => simp [verifyBatch]
    | cons a as => simp [verifyBatch, checkSlot_iff, ih, and_assoc, and_left_comm, and_comm]

#tooth canary_mutations :
    let enc := fun u s => Reply.mk [u] [s]
    let ss := [Slot.real, .canary 3 (some 1)]
    let verify := verifyBatch 1 enc
    verify ss [some (enc 2 0), some (enc 3 1)] = true ∧
    verify ss [some (enc 2 0), some (enc 3 2)] = false ∧
    verify ss [some (enc 2 0)] = false ∧
    verify ss [some (enc qStream58 0), some (enc 3 1)] = false ∧
    verify [.canary 3 none] [some (enc 3 1)] = false ∧
    verify [.real] [some ⟨[0], []⟩] = false ∧ verify [.real] [none] = false := by
  decide +kernel

/-- With one canary at a uniform position among `n` slots, the number of accepting positions is `n` minus the number
of corrupted slots. -/
theorem single_canary_accepting_positions {α : Type} [DecidableEq α] (n : Nat) (expected got : Nat → α) :
    rangeSum n (fun i => if accepts [i] expected got then 1 else 0) =
      (n : Int) - rangeSum n (fun i => if got i = expected i then 0 else 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : (if accepts [n] expected got then (1 : Int) else 0) = 1 - (if got n = expected n then 0 else 1) := by
      by_cases e : got n = expected n <;> simp [accepts, e]
    simp only [rangeSum]
    rw [ih, h]
    omega

/-- A helper answering `kappa * X^0` makes the extracted coefficient `kappa * P_mu[0]`, which is
`kappa f((M - mu) mod M)` whatever `x` was. -/
theorem constant_cheat_extract (N M mu : Nat) (f : Nat → Int) (kappa : Int) (hN : 0 < N) (hM : 0 < M) :
    mulNegacyclic (fun i => kappa * invMono (N := N) ⟨0, hN⟩ i) (blindPoly N M f mu) ⟨0, hN⟩
      = kappa * f ((M - mu) % M) := by
  rw [mulNegacyclic_smul_left, invMono_mul_zero]
  simp [blindPoly, hM]

/-- The `999 * X^0` cheat is visibly wrong already on the identity table over `Z_8`. -/
theorem constant_cheat_witness :
    mulNegacyclic (fun i => 999 * invMono (N := 8) ⟨0, by decide⟩ i)
      (blindPoly 8 8 (fun v => (v : Int)) 5) ⟨0, by decide⟩ = 2997 := by
  rw [constant_cheat_extract 8 8 5 (fun v => (v : Int)) 999 (by decide) (by decide)]
  decide

/-! ## 6. One-shot retirement -/

structure Request where
  key : Option Nat
  sent : Nat
  deriving DecidableEq

inductive Op where
  | lookup (queries : Nat) (canariesOk : Bool)
  | retire

/-- A lookup needs the key switching key; a failed canary or `retire` erases it. -/
def step (r : Request) : Op → Request
  | .retire => { r with key := none }
  | .lookup k ok =>
    match r.key with
    | none => r
    | some key => { key := if ok then some key else none, sent := r.sent + k }

def run (r : Request) (ops : List Op) : Request := ops.foldl step r

/-- Without its key a request never changes again: no query leaves and no key returns. -/
theorem retired_absorbs (r : Request) (h : r.key = none) (ops : List Op) : run r ops = r := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    have hs : step r op = r := by
      cases op with
      | retire => cases r; simp_all [step]
      | lookup k ok => simp [step, h]
    show run (step r op) ops = r
    rw [hs]; exact ih

theorem failed_canary_retires (r : Request) (k : Nat) (later : List Op) :
    (run (step r (.lookup k false)) later).key = none ∧
      (run (step r (.lookup k false)) later).sent = (step r (.lookup k false)).sent := by
  have h : (step r (.lookup k false)).key = none := by
    unfold step
    cases hk : r.key <;> simp [hk]
  rw [retired_absorbs _ h]
  exact ⟨h, rfl⟩

/-! ### The verdict of `verifyBatch` in the count and in the retirement -/

/-- `n` slots with one canary, at position `i`, built from `u` and opened with seed `s`. -/
def oneCanary (n i u s : Nat) : List Slot :=
  (List.range n).map fun j => if j = i then Slot.canary u (some s) else Slot.real

/-- Both polynomials of a reply have `n` coefficients, all canonical. -/
def Reply.WellFormed (n : Nat) (a : Reply) : Prop :=
  a.c0.length = n ∧ a.c1.length = n ∧ ∀ v ∈ a.c0 ++ a.c1, v < qStream58

private theorem verifyBatch_map (n : Nat) (encrypt : Nat → Nat → Reply) (slot : Nat → Slot)
    (reply : Nat → Reply) : ∀ js : List Nat,
      verifyBatch n encrypt (js.map slot) (js.map fun j => some (reply j)) =
        js.all fun j => checkSlot n encrypt (slot j) (some (reply j))
  | [] => rfl
  | j :: js => by
    show (checkSlot n encrypt (slot j) (some (reply j)) &&
      verifyBatch n encrypt (js.map slot) (js.map fun j => some (reply j))) = _
    rw [verifyBatch_map n encrypt slot reply js]
    rfl

/-- **One canary among well-formed replies: `verifyBatch` is `accepts`
(`verifyBatch_oneCanary`)**: with the canary at position `i` and every reply of the batch present
and well-formed, the batch verifier's verdict is the equality test of the reply at `i` against the
encryption recomputed from the canary's seed. -/
theorem verifyBatch_oneCanary (N : Nat) (encrypt : Nat → Nat → Reply) (n i u s : Nat) (hi : i < n)
    (reply : Nat → Reply) (hwf : ∀ j, j < n → (reply j).WellFormed N) :
    verifyBatch N encrypt (oneCanary n i u s) ((List.range n).map fun j => some (reply j)) =
      accepts [i] (fun _ => encrypt u s) reply := by
  unfold oneCanary
  rw [verifyBatch_map]
  have hreal : ∀ j, j < n → j ≠ i →
      checkSlot N encrypt (if j = i then Slot.canary u (some s) else Slot.real) (some (reply j)) =
        true := by
    intro j hj hne
    rw [ite_eq_right hne, checkSlot_iff]
    exact ⟨reply j, rfl, (hwf j hj).1, (hwf j hj).2.1, (hwf j hj).2.2, fun _ _ h => nomatch h⟩
  have hcan : checkSlot N encrypt (if i = i then Slot.canary u (some s) else Slot.real)
      (some (reply i)) = decide (reply i = encrypt u s) := by
    rw [ite_eq_left rfl, Bool.eq_iff_iff, checkSlot_iff, decide_eq_true_iff]
    constructor
    · rintro ⟨a, ha, -, -, -, hc⟩
      obtain ⟨s', hs', he⟩ := hc u (some s) rfl
      cases hs'
      cases ha
      exact he.symm
    · intro he
      exact ⟨reply i, rfl, (hwf i hi).1, (hwf i hi).2.1, (hwf i hi).2.2,
        fun u' seed h => by cases h; exact ⟨s, rfl, he.symm⟩⟩
  have hacc : accepts [i] (fun _ => encrypt u s) reply = decide (reply i = encrypt u s) := by
    simp [accepts]
  rw [hacc, ← hcan, Bool.eq_iff_iff, List.all_eq_true]
  constructor
  · exact fun h => h i (List.mem_range.mpr hi)
  · intro h j hj
    by_cases hji : j = i
    · rw [hji]
      exact h
    · exact hreal j (List.mem_range.mp hj) hji

/-- **The placement count, on the batch verifier (`single_canary_batch_accepting_positions`)**:
`reply i j` is what comes back at position `j` when the canary stands at `i`. Among the `n`
placements, the batch verifier accepts in `n` minus the number of placements whose canary was
answered wrongly. -/
theorem single_canary_batch_accepting_positions (N : Nat) (encrypt : Nat → Nat → Reply)
    (n u s : Nat) (reply : Nat → Nat → Reply)
    (hwf : ∀ i j, i < n → j < n → (reply i j).WellFormed N) :
    rangeSum n (fun i =>
      if verifyBatch N encrypt (oneCanary n i u s) ((List.range n).map fun j => some (reply i j))
      then 1 else 0) =
      (n : Int) - rangeSum n (fun i => if reply i i = encrypt u s then 0 else 1) := by
  rw [← single_canary_accepting_positions n (fun _ => encrypt u s) (fun i => reply i i)]
  apply rangeSum_congr
  intro i hi
  rw [verifyBatch_oneCanary N encrypt n i u s hi (reply i) (fun j hj => hwf i j hi hj)]
  simp [accepts]

/-- A lookup round as the request sees it: the batch's size and the verdict of `verifyBatch` on it. -/
def batchOp (n : Nat) (encrypt : Nat → Nat → Reply) (slots : List Slot)
    (answers : List (Option Reply)) : Op :=
  .lookup slots.length (verifyBatch n encrypt slots answers)

/-- **A wrong canary reply ends the request (`wrong_canary_reply_retires`)**: when the reply at the
canary's position is not the recomputed encryption, the round erases the key, and nothing that
follows restores it or sends another query. -/
theorem wrong_canary_reply_retires (N : Nat) (encrypt : Nat → Nat → Reply) (n i u s : Nat)
    (hi : i < n) (reply : Nat → Reply) (hwf : ∀ j, j < n → (reply j).WellFormed N)
    (hbad : reply i ≠ encrypt u s) (r : Request) (later : List Op) :
    let round := batchOp N encrypt (oneCanary n i u s) ((List.range n).map fun j => some (reply j))
    (run (step r round) later).key = none ∧ (run (step r round) later).sent = (step r round).sent := by
  intro round
  have hv : verifyBatch N encrypt (oneCanary n i u s) ((List.range n).map fun j => some (reply j)) =
      false := by
    rw [verifyBatch_oneCanary N encrypt n i u s hi reply hwf]
    simp [accepts, hbad]
  have hr : round = .lookup (oneCanary n i u s).length false := by
    show Op.lookup _ (verifyBatch N encrypt (oneCanary n i u s)
      ((List.range n).map fun j => some (reply j))) = _
    rw [hv]
  rw [hr]
  exact failed_canary_retires r _ later

/-- With the canary at position 1 of three, the same replies pass when the canary's is the
recomputation and retire the request when it is off by one coefficient. -/
#tooth canary_round_retires :
    let enc := fun u s => Reply.mk [u] [s]
    let slots := oneCanary 3 1 7 5
    let good := [some (enc 0 0), some (enc 7 5), some (enc 2 2)]
    let bad := [some (enc 0 0), some (enc 7 6), some (enc 2 2)]
    let r : Request := ⟨some 9, 0⟩
    (step r (batchOp 1 enc slots good)).key = some 9 ∧
    (step r (batchOp 1 enc slots bad)).key = none := by
  decide +kernel

/-! ## 7. Gated product through two lookups -/

theorem quarter_square (a b : Int) : (a + b) * (a + b) / 4 - (a - b) * (a - b) / 4 = a * b := by
  have h : (a + b) * (a + b) = (a - b) * (a - b) + 4 * (a * b) := by grind
  rw [h, Int.add_mul_ediv_left _ _ (by decide : (4 : Int) ≠ 0)]
  omega

/-- The same when both table outputs are only known modulo `M`. -/
theorem quarter_square_mod (M a b : Int) :
    ((a + b) * (a + b) / 4 % M - (a - b) * (a - b) / 4 % M) % M = a * b % M := by
  rw [← Int.sub_emod, quarter_square]

#audit_hfhss_theorem invMono_mul_zero
#audit_hfhss_theorem monomial_lut_extract
#audit_hfhss_theorem monomial_lut_phase
#audit_hfhss_theorem monomial_lut_noise
#audit_hfhss_theorem blind_unique
#audit_hfhss_theorem blind_uniform
#audit_hfhss_theorem blind_view_indep
#audit_hfhss_theorem blindPoly_l1
#audit_hfhss_theorem flood_advantage
#audit_hfhss_theorem wire_decode
#audit_hfhss_theorem gadget_covers
#audit_hfhss_theorem switch_in_budget
#audit_hfhss_theorem flood_budget
#audit_hfhss_theorem canary_accepts_iff
#audit_hfhss_theorem single_canary_accepting_positions
#audit_hfhss_theorem constant_cheat_extract
#audit_hfhss_theorem constant_cheat_witness
#audit_hfhss_theorem retired_absorbs
#audit_hfhss_theorem failed_canary_retires
#audit_hfhss_theorem quarter_square
#audit_hfhss_theorem quarter_square_mod

#assert_std_axioms digits_spec gadget_covers five_digits_overflow checkSlot_iff canary_accepts_iff canary_mutations
#assert_std_axioms verifyBatch_oneCanary single_canary_batch_accepting_positions
  wrong_canary_reply_retires canary_round_retires

end Hfhss.HalfServerFhe
