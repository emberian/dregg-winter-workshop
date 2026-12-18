/-!
# `Dsig.Sidecar.ParityLink` — the tensor MAC that links the sidecar's bits to a binary-field proof

An EVM block proof checks its secp256k1 signatures in the prime-field sidecar (over `F_P`,
`P = 2^256 - 2^32 - 977`) and reads the same bits (keys, digests, signatures) in a proof over a
binary field. Both commit a bit string over positions `p < 2^(7+k)`, the binary side `x'` and
the prime side `x`; position `p` is bit `ℓ = p % 128` of block `j = p / 128`. The link is a MAC
over a binary field `F` (`GF(2^128)` in `dsig-v2/crates/dsig-sidecar/src/parity_link.rs`) whose
challenge is a tensor:

1. Both sides commit their bits.
2. The verifier draws, per repetition `r < R`, `β_0, β_1, …, β_k ∈ F`. Block `j`'s multiplier is
   `a_j = β_0 · Π_{t<k} (bit t of j ? β_{t+1} : 1)` (`β_0 * tw βs j`), and
   `MAC_r = Σ_j a_j X_j = β_0 · tsum βs X` with `X_j = Σ_{ℓ<128} [x(128 j + ℓ)] z^ℓ` (`blocks`).
3. The prime side reveals the integers `S_{r,c} = Σ_p x_p · lift(p)[c]` for every repetition and
   bit `c < 128` (`primeSum`; `lift` is the integer matrix of multiplication by `a_j`, evaluated
   over `ℕ` without reduction). The verifier checks `S_{r,c} ≤ 2^7 · 129^k` (`bound`) and
   compares `S_{r,c} mod 2` with bit `c` of the binary side's `MAC_r`.
4. A challenge `γ` drawn after `S` folds the equations `primeSum_{r,c}(x) = S_{r,c}` into one
   linear claim on the prime side's committed vector, checked modulo `P`.

The link reveals `S`, and so the MAC, of the linked bits: it does not hide them, and is for data
that is public anyway (the batch's keys, digests and signatures). `mac`, `mac_count` and
`parity_mac` take masks `b`, `b'` for generality; the link uses `b = b' = 0`.

## What is proved

* `tsum_count` (multilinear Schwartz–Zippel over a list universe): a tensor sum
  `Σ_j c_j tw βs j` with some `c_j ≠ 0` vanishes on at most `k |F|^(k-1)` of the `|F|^k` points.
* `mac_count`, `mac_reps_count`: if the two sides' blocks differ somewhere, at most
  `(k+1) |F|^k` of the `|F|^(k+1)` challenges of one repetition make the MACs agree, whatever the
  masks; over `R` independent repetitions at most `((k+1) |F|^k)^R` of `|F|^((k+1) R)`.
* `lift_mod_two`, `parity_mac`: the parity of the prime side's integer is the MAC's bit.
* `lift_sum_le`, `bound_lt_two128`, `bound_lt_secpP`: `primeSum ≤ 2^7 · 129^k`, below `2^128`
  and secp256k1's `P` for `k ≤ 17`, so an equation modulo `P` between it and a revealed `S ≤ 2^7 · 129^k` is an equation over `ℕ`.
* `parity_of_eq`, `lin_count`: an equation modulo `P` between unwrapped sides is an equation
  over `ℕ`; a random linear combination of equations not all zero vanishes on at most
  `|K|^(M-1)` of `|K|^M` challenges.
* `lin_modP`: the `γ`-combined claim in a field of characteristic `P` gives every equation
  modulo `P`, or `γ` lies in a set of at most `|K|^(M-1)` of `|K|^M` challenges.
* `link_sound`: the whole link: equal bits, or the MAC challenge in `mac_reps_count`'s set, or
  `γ` in `lin_modP`'s set.
* `link_rep`, `link_bits`: the deterministic core, for any decomposition
  `primeSum_c = 2 q_c + μ_c` with `μ_c` the binary side's MAC bit: the two MACs are equal in `F`;
  over `R` repetitions, either the two bit strings are equal at every position or the challenge
  lies in a set of at most `((k+1) |F|^k)^R` challenges fixed by the commitments.
  `link_rep_revealed`, `link_bits_revealed`: the same from the revealed `S` (`q = S / 2`,
  `μ = S mod 2`) and the equations modulo `P`.

## Who discharges the hypotheses

`BitRep` is the bit decomposition of `F` (for `GF(2^128)`, bit `i` is the coefficient of `z^i`:
`ParityLinkSound.gf128BitRep`, over `Dsig.BinField.GF2_128`). In `link_bits_revealed`: `x p ≤ 1` and `x' p ≤ 1` are the two
circuits' bit checks (the sidecar's linked slots are bits, `Secp256k1.slotBit_le_one`);
`S ≤ bound k` and `S mod 2 = μ` are the verifier's checks of the revealed sums against the binary
side's MAC bits, which the binary proof computes from its own bits `x'`; the equations modulo
`P` are the prime proof's linear claim, which gives every `(r, c)` equation unless `γ` lies in the
set `lin_count` bounds (`γ` is drawn after `S`); `bound k < P` is `bound_lt_secpP`. The challenge
`A` is drawn after both commitments, so the set in `link_bits` is fixed before it.
`Secp256k1.linked_of_bits_eq` turns equal bits into `Linked`. `Dsig.Sidecar.ParityLinkSound`
derives the equations modulo `P` from the linear claim the sidecar verifier checks on `V_D` and
composes the link from the opening to `Linked` (`secp256k1_link_sound`).
-/

namespace Dsig.Sidecar.ParityLink

set_option autoImplicit false

/-! ## Sums -/

/-- `Σ_{i<n} f i`. -/
def fsum {α : Type} [Add α] [OfNat α 0] : Nat → (Nat → α) → α
  | 0, _ => 0
  | n + 1, f => fsum n f + f n

theorem fsum_congr {α : Type} [Add α] [OfNat α 0] (f g : Nat → α) :
    ∀ n, (∀ i, i < n → f i = g i) → fsum n f = fsum n g
  | 0, _ => rfl
  | n + 1, h => by
    simp only [fsum]
    rw [fsum_congr f g n (fun i hi => h i (by omega)), h n (by omega)]

/-! ### Over `ℕ` -/

theorem nsum_add_range (f : Nat → Nat) (a : Nat) :
    ∀ b, fsum (a + b) f = fsum a f + fsum b (fun l => f (a + l))
  | 0 => by simp [fsum]
  | b + 1 => by
    rw [show a + (b + 1) = (a + b) + 1 by omega]
    simp only [fsum]
    rw [nsum_add_range f a b]
    omega

/-- Blocks of `m`: index `m j + l`. -/
theorem nsum_mul_split (f : Nat → Nat) (m : Nat) :
    ∀ n, fsum (m * n) f = fsum n (fun j => fsum m (fun l => f (m * j + l)))
  | 0 => by simp [fsum]
  | n + 1 => by rw [Nat.mul_succ, nsum_add_range, nsum_mul_split f m n]; rfl

theorem nsum_le (f g : Nat → Nat) : ∀ n, (∀ i, i < n → f i ≤ g i) → fsum n f ≤ fsum n g
  | 0, _ => Nat.le_refl _
  | n + 1, h => Nat.add_le_add (nsum_le f g n fun i hi => h i (by omega)) (h n (by omega))

theorem nsum_const (C : Nat) : ∀ n, fsum n (fun _ => C) = n * C
  | 0 => by simp [fsum]
  | n + 1 => by simp only [fsum]; rw [nsum_const C n, Nat.succ_mul]

theorem nsum_mul_left (C : Nat) (f : Nat → Nat) : ∀ n, fsum n (fun i => C * f i) = C * fsum n f
  | 0 => by simp [fsum]
  | n + 1 => by simp only [fsum]; rw [nsum_mul_left C f n, Nat.mul_add]

theorem nsum_ite (g s : Nat) : ∀ n, fsum n (fun i => if i = s then g else 0) = if s < n then g else 0
  | 0 => by simp [fsum]
  | n + 1 => by
    simp only [fsum]
    rw [nsum_ite g s n]
    by_cases h1 : s < n
    · simp [h1, show n ≠ s by omega, show s < n + 1 by omega]
    · by_cases h2 : s = n
      · subst h2; simp
      · simp [h1, Ne.symm h2, show ¬ s < n + 1 by omega]

theorem nsum_double (f : Nat → Nat) (N : Nat) :
    fsum (2 * N) f = fsum N (fun j => f (2 * j) + f (2 * j + 1)) := by
  rw [nsum_mul_split]
  exact fsum_congr _ _ N fun j _ => by simp [fsum]

/-! ### Over a commutative ring -/

section ring

variable {F : Type} [Lean.Grind.CommRing F]

theorem fsum_add (f g : Nat → F) : ∀ n, fsum n (fun i => f i + g i) = fsum n f + fsum n g
  | 0 => by simp only [fsum]; grind
  | n + 1 => by simp only [fsum]; rw [fsum_add f g n]; grind

theorem fsum_mul_left (c : F) (f : Nat → F) : ∀ n, c * fsum n f = fsum n (fun i => c * f i)
  | 0 => by simp only [fsum]; grind
  | n + 1 => by simp only [fsum]; rw [← fsum_mul_left c f n]; grind

theorem fsum_mul_right (c : F) (f : Nat → F) (n : Nat) : fsum n f * c = fsum n (fun i => f i * c) := by
  rw [show fsum n f * c = c * fsum n f by grind, fsum_mul_left]
  exact fsum_congr _ _ n fun _ _ => by grind

theorem fsum_eq_zero (f : Nat → F) : ∀ n, (∀ i, i < n → f i = 0) → fsum n f = 0
  | 0, _ => rfl
  | n + 1, h => by simp only [fsum]; rw [fsum_eq_zero f n fun i hi => h i (by omega), h n (by omega)]; grind

theorem fsum_ite (g : Nat → F) (s : Nat) :
    ∀ n, fsum n (fun i => if i = s then g i else 0) = if s < n then g s else 0
  | 0 => by simp [fsum]
  | n + 1 => by
    simp only [fsum]
    rw [fsum_ite g s n]
    by_cases h1 : s < n
    · simp only [h1, ↓reduceIte, show n ≠ s by omega, show s < n + 1 by omega]; grind
    · by_cases h2 : s = n
      · subst h2; simp only [Nat.lt_irrefl, ↓reduceIte, Nat.lt_succ_self]; grind
      · simp only [h1, ↓reduceIte, Ne.symm h2, show ¬ s < n + 1 by omega]; grind

/-- Sums over `i < 2 N` by pairs. -/
theorem fsum_double (f : Nat → F) :
    ∀ N, fsum (2 * N) f = fsum N (fun j => f (2 * j) + f (2 * j + 1))
  | 0 => rfl
  | N + 1 => by
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega]
    simp only [fsum]
    rw [fsum_double f N]
    grind

/-- The first summand. -/
theorem fsum_succ' (f : Nat → F) : ∀ n, fsum (n + 1) f = f 0 + fsum n (fun i => f (i + 1))
  | 0 => by simp only [fsum]; grind
  | n + 1 => by
    rw [fsum, fsum_succ' f n]
    simp only [fsum]
    grind

end ring

/-! ## Counting over lists of field elements -/

/-- All length-`m` lists with entries in `univ`. -/
def prodN {α : Type} (univ : List α) : Nat → List (List α)
  | 0 => [[]]
  | m + 1 => univ.flatMap fun x => (prodN univ m).map (x :: ·)

theorem length_flatMap_const {α β : Type} (f : α → List β) (k : Nat) (hf : ∀ a, (f a).length = k) :
    ∀ l : List α, (l.flatMap f).length = l.length * k
  | [] => by simp
  | a :: l => by
    rw [List.flatMap_cons, List.length_append, hf a, length_flatMap_const f k hf l,
      List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem length_prodN {α : Type} (univ : List α) : ∀ m, (prodN univ m).length = univ.length ^ m
  | 0 => rfl
  | m + 1 => by
    rw [prodN, length_flatMap_const _ (prodN univ m).length (fun _ => List.length_map ..),
      length_prodN univ m, Nat.pow_succ, Nat.mul_comm]

theorem mem_prodN_length {α : Type} (univ : List α) :
    ∀ (m : Nat) (l : List α), l ∈ prodN univ m → l.length = m
  | 0, _, h => by simp [prodN] at h; subst h; rfl
  | m + 1, l, h => by
    simp only [prodN, List.mem_flatMap, List.mem_map] at h
    obtain ⟨x, _, t, ht, rfl⟩ := h
    simp [mem_prodN_length univ m t ht]

theorem mem_prodN_cons {α : Type} (univ : List α) (m : Nat) (l : List α) (h : l ∈ prodN univ (m + 1)) :
    ∃ a t, l = a :: t ∧ a ∈ univ ∧ t ∈ prodN univ m := by
  simp only [prodN, List.mem_flatMap, List.mem_map] at h
  obtain ⟨x, hx, t, ht, rfl⟩ := h
  exact ⟨x, t, rfl, hx, ht⟩

theorem mem_prodN_mem {α : Type} (univ : List α) :
    ∀ (m : Nat) (l : List α), l ∈ prodN univ m → ∀ a ∈ l, a ∈ univ
  | 0, _, h, a, ha => by simp [prodN] at h; subst h; simp at ha
  | m + 1, l, h, a, ha => by
    obtain ⟨b, t, rfl, hb, ht⟩ := mem_prodN_cons univ m l h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact hb
    · exact mem_prodN_mem univ m t ht a ha

theorem filter_flatMap_length {α β : Type} (f : α → List β) (P : β → Bool) :
    ∀ l : List α, ((l.flatMap f).filter P).length = (l.map fun a => ((f a).filter P).length).sum
  | [] => rfl
  | a :: l => by
    rw [List.flatMap_cons, List.filter_append, List.length_append, filter_flatMap_length f P l]
    rfl

theorem filter_map_length {α β : Type} (f : α → β) (P : β → Bool) :
    ∀ l : List α, ((l.map f).filter P).length = (l.filter fun a => P (f a)).length
  | [] => rfl
  | a :: l => by
    simp only [List.map_cons, List.filter_cons]
    cases P (f a) <;> simp [filter_map_length f P l]

/-- The count over `univ^(m+1)` as a sum over the first entry. -/
theorem prodN_succ_count {α : Type} (univ : List α) (m : Nat) (P : List α → Bool) :
    ((prodN univ (m + 1)).filter P).length =
      (univ.map fun a => ((prodN univ m).filter fun t => P (a :: t)).length).sum := by
  rw [prodN, filter_flatMap_length]
  congr 1
  exact List.map_congr_left fun a _ => filter_map_length (a :: ·) P (prodN univ m)

theorem sum_map_le_mul {α : Type} (f : α → Nat) (c : Nat) :
    ∀ l : List α, (∀ a ∈ l, f a ≤ c) → (l.map f).sum ≤ l.length * c
  | [], _ => by simp
  | a :: l, h => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have ha := h a List.mem_cons_self
    have hl := sum_map_le_mul f c l fun x hx => h x (List.mem_cons_of_mem _ hx)
    omega

/-- Entries bounded by `M` where `P` holds and by `1` elsewhere. -/
theorem sum_map_le_split {α : Type} (f : α → Nat) (P : α → Bool) (M : Nat) :
    ∀ l : List α, (∀ a ∈ l, f a ≤ if P a then M else 1) →
      (l.map f).sum ≤ l.length + M * (l.filter P).length
  | [], _ => by simp
  | a :: l, h => by
    have ha := h a List.mem_cons_self
    have hl := sum_map_le_split f P M l fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.filter_cons]
    cases hp : P a <;> simp only [hp, ↓reduceIte, Bool.false_eq_true, List.length_cons, Nat.mul_add,
      Nat.mul_one] at ha ⊢ <;> omega

/-- Double counting over `A × B`. -/
theorem sum_swap {α β : Type} (Q : α → β → Bool) :
    ∀ (A : List α) (B : List β),
      (A.map fun a => (B.filter fun b => Q a b).length).sum =
        (B.map fun b => (A.filter fun a => Q a b).length).sum
  | [], B => by
    induction B with
    | nil => rfl
    | cons b B ih =>
      simp only [List.map_nil, List.sum_nil, List.map_cons, List.filter_nil, List.length_nil,
        List.sum_cons, Nat.zero_add] at ih ⊢
      exact ih
  | a :: A, B => by
    simp only [List.map_cons, List.sum_cons, sum_swap Q A B]
    induction B with
    | nil => simp
    | cons b B ih =>
      rw [List.filter_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.filter_cons]
      cases Q a b <;> simp <;> omega

/-- A list without repeats has at most one element satisfying a predicate that two distinct
elements never both satisfy. -/
theorem filter_le_one {α : Type} (l : List α) (hnd : l.Nodup) (P : α → Bool)
    (h2 : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → P x = true → P y = true → False) :
    (l.filter P).length ≤ 1 := by
  generalize hl : l.filter P = m
  have hnd' : m.Nodup := hl ▸ hnd.filter _
  have hmem : ∀ x ∈ m, x ∈ l ∧ P x = true := by
    intro x hx; rw [← hl] at hx; exact List.mem_filter.mp hx
  match m, hnd', hmem with
  | [], _, _ => simp
  | [_], _, _ => simp
  | x :: y :: _, hnd', hmem =>
    exfalso
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd'
    have hx := hmem x (by simp)
    have hy := hmem y (by simp)
    exact h2 x hx.1 y hy.1 hnd'.1.1 hx.2 hy.2

theorem sum_map_ite {α : Type} (P : α → Bool) (N : Nat) :
    ∀ l : List α, (l.map fun a => if P a then N else 0).sum = (l.filter P).length * N
  | [] => by simp
  | a :: l => by
    simp only [List.map_cons, List.sum_cons, List.filter_cons, sum_map_ite P N l]
    cases P a <;> simp [Nat.succ_mul] <;> omega

/-- `P r` of entry `i` at index `r + i`, for every entry. -/
def allReps {β : Type} (P : Nat → β → Bool) : List β → Nat → Bool
  | [], _ => true
  | a :: as, r => P r a && allReps P as (r + 1)

theorem allReps_iff {β : Type} (P : Nat → β → Bool) :
    ∀ (A : List β) (r : Nat), allReps P A r = true ↔ ∀ i (h : i < A.length), P (r + i) A[i] = true
  | [], _ => by simp [allReps]
  | a :: as, r => by
    simp only [allReps, Bool.and_eq_true, allReps_iff P as (r + 1), List.length_cons]
    constructor
    · rintro ⟨h0, h⟩ i hi
      cases i with
      | zero => simpa using h0
      | succ i => simpa [show r + (i + 1) = r + 1 + i by omega, List.getElem_cons_succ] using h i (by omega)
    · intro h
      refine ⟨by simpa using h 0 (by omega), fun i hi => ?_⟩
      have e := h (i + 1) (by omega)
      rw [List.getElem_cons_succ, show r + (i + 1) = r + 1 + i by omega] at e
      exact e

/-- Independent repetitions: if every repetition's predicate holds on at most `B` of the entries
of `V`, all `R` hold together on at most `B^R` of the tuples in `V^R`. -/
theorem allReps_count {β : Type} (V : List β) (P : Nat → β → Bool) (B : Nat)
    (h : ∀ r, (V.filter (P r)).length ≤ B) :
    ∀ (R r : Nat), ((prodN V R).filter fun A => allReps P A r).length ≤ B ^ R
  | 0, r => by simp only [prodN, Nat.pow_zero]; exact List.length_filter_le _ _
  | R + 1, r => by
    rw [prodN_succ_count]
    have hc := allReps_count V P B h R (r + 1)
    have e : (V.map fun a => ((prodN V R).filter fun t => allReps P (a :: t) r).length) =
        V.map fun a => if P r a then ((prodN V R).filter fun t => allReps P t (r + 1)).length else 0 := by
      apply List.map_congr_left
      intro a _
      cases hp : P r a <;> simp [allReps, hp]
    rw [e, sum_map_ite, Nat.pow_succ, Nat.mul_comm (B ^ R)]
    exact Nat.mul_le_mul (h r) hc

/-! ## Part A: the tensor MAC over a binary field -/

section binary

variable {F : Type} [Lean.Grind.Field F]

/-- Block `j`'s weight: `Π_t (bit t of j ? β_t : 1)`, bit `0` of `j` with the first `β`. -/
def tw : List F → Nat → F
  | [], _ => 1
  | β :: βs, j => (if j % 2 = 1 then β else 1) * tw βs (j / 2)

/-- `Σ_{j < 2^|βs|} c_j · tw βs j`. -/
def tsum (βs : List F) (c : Nat → F) : F := fsum (2 ^ βs.length) fun j => c j * tw βs j

theorem tw_zero : ∀ βs : List F, tw βs 0 = 1
  | [] => rfl
  | β :: βs => by simp only [tw, Nat.zero_mod, Nat.zero_div, tw_zero βs]; grind

theorem tsum_nil (c : Nat → F) : tsum [] c = c 0 := by
  simp only [tsum, List.length_nil, Nat.pow_zero, fsum, tw]; grind

/-- **The first variable.** -/
theorem tsum_cons (β : F) (βs : List F) (c : Nat → F) :
    tsum (β :: βs) c = tsum βs (fun j => c (2 * j)) + β * tsum βs (fun j => c (2 * j + 1)) := by
  simp only [tsum, List.length_cons, Nat.pow_succ, Nat.mul_comm _ 2]
  rw [fsum_double, fsum_mul_left, ← fsum_add]
  refine fsum_congr _ _ _ fun j _ => ?_
  have h0 : (2 * j) % 2 = 0 := by omega
  have h1 : (2 * j + 1) % 2 = 1 := by omega
  have d0 : (2 * j) / 2 = j := by omega
  have d1 : (2 * j + 1) / 2 = j := by omega
  simp only [tw, h0, h1, d0, d1, ↓reduceIte, Nat.zero_ne_one]
  grind

theorem tsum_add (βs : List F) (c d : Nat → F) :
    tsum βs (fun j => c j + d j) = tsum βs c + tsum βs d := by
  simp only [tsum]
  rw [← fsum_add]
  exact fsum_congr _ _ _ fun _ _ => by grind

theorem tsum_eq_zero (βs : List F) (c : Nat → F) (h : ∀ j, j < 2 ^ βs.length → c j = 0) :
    tsum βs c = 0 :=
  fsum_eq_zero _ _ fun j hj => by rw [h j hj]; grind

/-- At most one root of `A + β B` when `B ≠ 0`. -/
theorem affine_root_unique {A B β β' : F} (hB : B ≠ 0) (h : A + β * B = 0) (h' : A + β' * B = 0) :
    β = β' := by
  have e : (β - β') * B = 0 := by grind
  have hi : B * B⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hB
  have : β - β' = 0 := by
    calc β - β' = (β - β') * (B * B⁻¹) := by rw [hi]; grind
      _ = (β - β') * B * B⁻¹ := by grind
      _ = 0 := by rw [e]; grind
  grind

variable [DecidableEq F]

/-- **Multilinear Schwartz–Zippel.** A tensor sum with some coefficient `c_j ≠ 0` (`j < 2^k`)
vanishes on at most `k |univ|^(k-1)` of the `|univ|^k` points of `univ^k`. -/
theorem tsum_count (univ : List F) (hnd : univ.Nodup) :
    ∀ (k : Nat) (c : Nat → F), (∃ j, j < 2 ^ k ∧ c j ≠ 0) →
      ((prodN univ k).filter fun βs => decide (tsum βs c = 0)).length ≤ k * univ.length ^ (k - 1)
  | 0, c, ⟨j, hj, hc⟩ => by
    have : j = 0 := by simpa using hj
    subst this
    simp [prodN, tsum_nil, hc]
  | k + 1, c, ⟨j, hj, hc⟩ => by
    rw [prodN_succ_count]
    have hmem : ∀ βs ∈ prodN univ k, βs.length = k := mem_prodN_length univ k
    let c0 : Nat → F := fun j => c (2 * j)
    let c1 : Nat → F := fun j => c (2 * j + 1)
    have e : (univ.map fun β => ((prodN univ k).filter fun βs => decide (tsum (β :: βs) c = 0)).length) =
        univ.map fun β => ((prodN univ k).filter fun βs =>
          decide (tsum βs c0 + β * tsum βs c1 = 0)).length := by
      apply List.map_congr_left
      intro β _
      simp only [tsum_cons, c0, c1]
    rw [e, Nat.add_sub_cancel]
    by_cases h1 : ∃ j, j < 2 ^ k ∧ c1 j ≠ 0
    · rw [sum_swap (fun β βs => decide (tsum βs c0 + β * tsum βs c1 = 0))]
      have hb : ∀ βs ∈ prodN univ k, (univ.filter fun β => decide (tsum βs c0 + β * tsum βs c1 = 0)).length ≤
          if decide (tsum βs c1 = 0) then univ.length else 1 := by
        intro βs _
        by_cases hz : tsum βs c1 = 0
        · simp only [hz, decide_true, ↓reduceIte]
          exact List.length_filter_le _ _
        · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact filter_le_one univ hnd _ fun β _ β' _ hne hb hb' => by
            simp only [decide_eq_true_eq] at hb hb'
            exact hne (affine_root_unique hz hb hb')
      have hs := sum_map_le_split _ _ _ _ hb
      have ih := tsum_count univ hnd k c1 h1
      rw [length_prodN] at hs
      have hk : univ.length * (k * univ.length ^ (k - 1)) = k * univ.length ^ k := by
        cases k with
        | zero => simp
        | succ k => rw [Nat.add_sub_cancel, Nat.pow_succ]; grind
      have := Nat.mul_le_mul_left univ.length ih
      rw [hk] at this
      rw [Nat.succ_mul]
      omega
    · have hz : ∀ βs ∈ prodN univ k, tsum βs c1 = 0 := fun βs hβ =>
        tsum_eq_zero βs c1 fun j hj => by
          rw [hmem βs hβ] at hj
          exact Classical.byContradiction fun hn => h1 ⟨j, hj, hn⟩
      have h0 : ∃ j, j < 2 ^ k ∧ c0 j ≠ 0 := by
        refine ⟨j / 2, ?_, ?_⟩
        · rw [Nat.pow_succ] at hj; omega
        · rcases Nat.mod_two_eq_zero_or_one j with hp | hp
          · simp only [c0, show 2 * (j / 2) = j by omega]; exact hc
          · exfalso
            refine h1 ⟨j / 2, by rw [Nat.pow_succ] at hj; omega, ?_⟩
            simp only [c1, show 2 * (j / 2) + 1 = j by omega]; exact hc
      have ih := tsum_count univ hnd k c0 h0
      have hb : ∀ β ∈ univ, ((prodN univ k).filter fun βs =>
          decide (tsum βs c0 + β * tsum βs c1 = 0)).length ≤ k * univ.length ^ (k - 1) := by
        intro β _
        have e : (prodN univ k).filter (fun βs => decide (tsum βs c0 + β * tsum βs c1 = 0)) =
            (prodN univ k).filter fun βs => decide (tsum βs c0 = 0) :=
          List.filter_congr fun βs hβ => by rw [hz βs hβ]; congr 1; apply propext; constructor <;> intro h <;> grind
        rw [e]; exact ih
      have hs := sum_map_le_mul _ _ univ hb
      have hk : univ.length * (k * univ.length ^ (k - 1)) ≤ (k + 1) * univ.length ^ k := by
        cases k with
        | zero => simp
        | succ k =>
          rw [Nat.add_sub_cancel, Nat.pow_succ]
          have : univ.length * ((k + 1) * univ.length ^ k) = (k + 1) * (univ.length ^ k * univ.length) := by
            grind
          rw [this]
          exact Nat.mul_le_mul_right _ (Nat.le_succ _)
      omega

/-- **The MAC** of blocks `X` under challenge `β_0, βs` and mask `b`: `β_0 Σ_j tw βs j X_j + b`. -/
def mac (β0 : F) (βs : List F) (X : Nat → F) (b : F) : F := β0 * tsum βs X + b

/-- The MAC of one repetition's challenge list `β_0 :: βs`. -/
def macL (L : List F) (X : Nat → F) (b : F) : F := mac (L.headD 0) L.tail X b

variable [Lean.Grind.IsCharP F 2]

omit [DecidableEq F] in
theorem eq_iff_add_eq_zero (x y : F) : x = y ↔ x + y = 0 := by
  constructor <;> intro h <;> grind

/-- The coefficients whose tensor sum over `β_0 :: βs` is the sum of the two MACs. -/
def macCoeff (X X' : Nat → F) (b b' : F) (j : Nat) : F :=
  if j % 2 = 1 then X (j / 2) + X' (j / 2) else if j = 0 then b + b' else 0

omit [DecidableEq F] in
theorem tsum_macCoeff (β0 : F) (βs : List F) (X X' : Nat → F) (b b' : F) :
    tsum (β0 :: βs) (macCoeff X X' b b') = mac β0 βs X b + mac β0 βs X' b' := by
  rw [tsum_cons]
  have e0 : tsum βs (fun j => macCoeff X X' b b' (2 * j)) = b + b' := by
    have : tsum βs (fun j => macCoeff X X' b b' (2 * j)) =
        fsum (2 ^ βs.length) (fun j => if j = 0 then (b + b') * tw βs j else 0) := by
      refine fsum_congr _ _ _ fun j _ => ?_
      simp only [macCoeff, show (2 * j) % 2 = 0 by omega, Nat.zero_ne_one, ↓reduceIte]
      by_cases h : j = 0
      · simp only [h, Nat.mul_zero, ↓reduceIte]
      · simp only [show 2 * j ≠ 0 by omega, h, ↓reduceIte]; grind
    rw [this, fsum_ite, tw_zero]; simp only [Nat.two_pow_pos, ↓reduceIte]; grind
  have e1 : tsum βs (fun j => macCoeff X X' b b' (2 * j + 1)) = tsum βs X + tsum βs X' := by
    rw [← tsum_add]
    simp only [macCoeff, show ∀ j, (2 * j + 1) % 2 = 1 from fun j => by omega,
      show ∀ j, (2 * j + 1) / 2 = j from fun j => by omega, ↓reduceIte]
  rw [e0, e1]
  simp only [mac]
  grind

/-- **One repetition.** If the blocks differ at some `j < 2^k`, then for every pair of masks at
most `(k+1) |univ|^k` of the `|univ|^(k+1)` challenges `β_0 :: βs` make the MACs agree. -/
theorem mac_count (univ : List F) (hnd : univ.Nodup) (k : Nat) (X X' : Nat → F) (b b' : F)
    (hX : ∃ j, j < 2 ^ k ∧ X j ≠ X' j) :
    ((prodN univ (k + 1)).filter fun L => decide (macL L X b = macL L X' b')).length ≤
      (k + 1) * univ.length ^ k := by
  have e : (prodN univ (k + 1)).filter (fun L => decide (macL L X b = macL L X' b')) =
      (prodN univ (k + 1)).filter fun L => decide (tsum L (macCoeff X X' b b') = 0) := by
    apply List.filter_congr
    intro L hL
    obtain ⟨β0, βs, rfl, _, _⟩ := mem_prodN_cons univ k L hL
    simp only [macL, List.headD_cons, List.tail_cons, tsum_macCoeff]
    exact decide_eq_decide.2 (eq_iff_add_eq_zero _ _)
  rw [e]
  obtain ⟨j, hj, hne⟩ := hX
  have := tsum_count univ hnd (k + 1) (macCoeff X X' b b') ⟨2 * j + 1, by rw [Nat.pow_succ]; omega, by
    simp only [macCoeff, show (2 * j + 1) % 2 = 1 by omega, show (2 * j + 1) / 2 = j by omega, ↓reduceIte]
    exact fun h => hne ((eq_iff_add_eq_zero _ _).2 h)⟩
  simpa using this

/-- Repetition `r`'s MACs agree. -/
def repAgree (X X' : Nat → F) (bs bs' : Nat → F) (r : Nat) (L : List F) : Bool :=
  decide (macL L X (bs r) = macL L X' (bs' r))

/-- **`R` repetitions.** If the blocks differ at some `j < 2^k`, then for all masks `bs r`,
`bs' r`, at most `((k+1) |univ|^k)^R` of the `|univ|^((k+1) R)` challenge tuples make all `R`
MACs agree. -/
theorem mac_reps_count (univ : List F) (hnd : univ.Nodup) (k R : Nat) (X X' : Nat → F) (bs bs' : Nat → F)
    (hX : ∃ j, j < 2 ^ k ∧ X j ≠ X' j) :
    ((prodN (prodN univ (k + 1)) R).filter fun A => allReps (repAgree X X' bs bs') A 0).length ≤
        ((k + 1) * univ.length ^ k) ^ R ∧
      (prodN (prodN univ (k + 1)) R).length = univ.length ^ ((k + 1) * R) := by
  refine ⟨allReps_count _ _ _ (fun r => mac_count univ hnd k X X' (bs r) (bs' r) hX) R 0, ?_⟩
  rw [length_prodN, length_prodN, Nat.pow_mul]

end binary

/-! ## Part B: the prime side's integers -/

/-- A bit decomposition of a binary field: `bit y c` is coefficient `c` of `y` in the basis
`basis 0, …, basis 127` (for `GF(2^128)`, `basis a = z^a`). -/
structure BitRep (F : Type) [Lean.Grind.Field F] where
  bit : F → Nat → Bool
  basis : Nat → F
  bit_add : ∀ x y c, bit (x + y) c = (bit x c ^^ bit y c)
  decomp : ∀ y, y = fsum 128 fun a => if bit y a then basis a else 0
  bit_basis : ∀ a c, a < 128 → bit (basis a) c = (a == c)
  bit_high : ∀ y c, 128 ≤ c → bit y c = false

/-- `e_ℓ`. -/
def unit (ℓ a : Nat) : Nat := if a = ℓ then 1 else 0

/-- Weight of block `j` in the bound: `128` per odd digit among the low `k`. -/
def wt : Nat → Nat → Nat
  | 0, _ => 1
  | k + 1, j => (if j % 2 = 1 then 128 else 1) * wt k (j / 2)

theorem wt_sum : ∀ k, fsum (2 ^ k) (wt k) = 129 ^ k
  | 0 => by simp [fsum, wt]
  | k + 1 => by
    rw [Nat.pow_succ, Nat.mul_comm, nsum_double]
    have e : ∀ j, j < 2 ^ k → wt (k + 1) (2 * j) + wt (k + 1) (2 * j + 1) = 129 * wt k j := by
      intro j _
      have h0 : (2 * j) % 2 = 0 := by omega
      have h1 : (2 * j + 1) % 2 = 1 := by omega
      have d0 : (2 * j) / 2 = j := by omega
      have d1 : (2 * j + 1) / 2 = j := by omega
      simp only [wt, h0, h1, d0, d1, ↓reduceIte, Nat.zero_ne_one]
      omega
    rw [fsum_congr _ _ _ e, nsum_mul_left, wt_sum k, Nat.pow_succ, Nat.mul_comm]

/-- `2^7 · 129^k`: the bound on the prime side's integer `S`. -/
def bound (k : Nat) : Nat := 2 ^ 7 * 129 ^ k

/-- secp256k1's base field prime. -/
def secpP : Nat := 2 ^ 256 - 2 ^ 32 - 977

section bits

variable {F : Type} [Lean.Grind.Field F] (R : BitRep F)

theorem BitRep.bit_zero (c : Nat) : R.bit 0 c = false := by
  have h := R.bit_add 0 0 c
  rw [show (0 : F) + 0 = 0 by grind] at h
  cases e : R.bit 0 c <;> simp_all

theorem BitRep.ext {y y' : F} (h : ∀ c, R.bit y c = R.bit y' c) : y = y' :=
  calc y = _ := R.decomp y
    _ = fsum 128 (fun a => if R.bit y' a then R.basis a else 0) :=
      fsum_congr _ _ _ fun a _ => by rw [h a]
    _ = y' := (R.decomp y').symm

/-- **Parity of a sum.** If each integer `u i` has the parity of bit `c` of `f i`, then
`Σ u i` has the parity of bit `c` of `Σ f i`. -/
theorem BitRep.bit_fsum_par (R : BitRep F) (c : Nat) (u : Nat → Nat) (f : Nat → F) :
    ∀ n, (∀ i, i < n → u i % 2 = (R.bit (f i) c).toNat) → fsum n u % 2 = (R.bit (fsum n f) c).toNat
  | 0, _ => by simp [fsum, R.bit_zero]
  | n + 1, h => by
    simp only [fsum, R.bit_add]
    have h1 := BitRep.bit_fsum_par R c u f n fun i hi => h i (by omega)
    have h2 := h n (by omega)
    revert h1 h2
    cases R.bit (fsum n f) c <;> cases R.bit (f n) c <;> simp <;> omega

/-- Entry `(c, a)` of the 0/1 matrix of multiplication by `g`. -/
def BitRep.mat (g : F) (c a : Nat) : Nat := (R.bit (g * R.basis a) c).toNat

/-- The matrix of multiplication by `g` times `v`, over `ℕ`. -/
def BitRep.liftVec (g : F) (v : Nat → Nat) (c : Nat) : Nat := fsum 128 fun a => R.mat g c a * v a

/-- Multiplication by `β_t` for every odd digit `t` of `j`, lowest digit first. -/
def BitRep.chainLow (R : BitRep F) : List F → Nat → (Nat → Nat) → (Nat → Nat)
  | [], _, v => v
  | β :: βs, j, v => BitRep.chainLow R βs (j / 2) (if j % 2 = 1 then R.liftVec β v else v)

/-- **The integer lift of position `p`'s multiplier**: column `p % 128` of the integer product
of the matrices of `β_0` and of `β_{t+1}` for the odd digits `t` of `p / 128`. -/
def BitRep.lift (β0 : F) (βs : List F) (p : Nat) : Nat → Nat :=
  R.liftVec β0 (R.chainLow βs (p / 128) (unit (p % 128)))

/-- `v` is `y` modulo 2 on the 128 bits. -/
def BitRep.Reps (v : Nat → Nat) (y : F) : Prop := ∀ a, a < 128 → v a % 2 = (R.bit y a).toNat

theorem BitRep.liftVec_mod (g y : F) (v : Nat → Nat) (hv : R.Reps v y) (c : Nat) :
    R.liftVec g v c % 2 = (R.bit (g * y) c).toNat := by
  have hy : g * y = fsum 128 (fun a => if R.bit y a then g * R.basis a else 0) := by
    calc g * y = g * fsum 128 (fun a => if R.bit y a then R.basis a else 0) := congrArg (g * ·) (R.decomp y)
      _ = _ := by rw [fsum_mul_left]; exact fsum_congr _ _ _ fun a _ => by split <;> grind
  rw [hy]
  refine R.bit_fsum_par c _ _ 128 fun a ha => ?_
  have h := hv a ha
  simp only [BitRep.mat]
  cases hb : R.bit y a <;> cases hm : R.bit (g * R.basis a) c <;>
    simp [hb, hm, R.bit_zero] at h ⊢ <;> omega

theorem BitRep.chainLow_reps (R : BitRep F) : ∀ (βs : List F) (j : Nat) (v : Nat → Nat) (y : F),
    R.Reps v y → R.Reps (R.chainLow βs j v) (tw βs j * y)
  | [], j, v, y, h => by
    simp only [BitRep.chainLow, tw]
    rw [show (1 : F) * y = y by grind]
    exact h
  | β :: βs, j, v, y, h => by
    simp only [BitRep.chainLow]
    have e : tw (β :: βs) j * y = tw βs (j / 2) * ((if j % 2 = 1 then β else 1) * y) := by
      simp only [tw]; grind
    rw [e]
    apply BitRep.chainLow_reps R βs (j / 2)
    by_cases hj : j % 2 = 1
    · simp only [hj, ↓reduceIte]
      exact fun a _ => R.liftVec_mod β y v h a
    · simp only [hj, ↓reduceIte]
      rw [show (1 : F) * y = y by grind]
      exact h

theorem BitRep.unit_reps (ℓ : Nat) (hℓ : ℓ < 128) : R.Reps (unit ℓ) (R.basis ℓ) := by
  intro a _
  rw [R.bit_basis ℓ a hℓ]
  by_cases h : a = ℓ
  · subst h; simp [unit]
  · have hb : (ℓ == a) = false := by simpa using Ne.symm h
    simp [unit, h, hb]

/-- **The lift's parity is the multiplier's bit**: entry `c` of `lift p` is odd exactly when bit
`c` of `β_0 · tw βs (p / 128) · z^(p % 128)` is set. -/
theorem BitRep.lift_mod_two (β0 : F) (βs : List F) (p c : Nat) :
    R.lift β0 βs p c % 2 = (R.bit (β0 * tw βs (p / 128) * R.basis (p % 128)) c).toNat := by
  rw [show β0 * tw βs (p / 128) * R.basis (p % 128) = β0 * (tw βs (p / 128) * R.basis (p % 128)) by grind]
  exact R.liftVec_mod β0 _ _ (R.chainLow_reps βs _ _ _ (R.unit_reps _ (Nat.mod_lt _ (by decide)))) c

theorem BitRep.liftVec_le (g : F) (v : Nat → Nat) (c : Nat) : R.liftVec g v c ≤ fsum 128 v :=
  nsum_le _ _ 128 fun a _ => by
    simp only [BitRep.mat]; cases R.bit (g * R.basis a) c <;> simp

theorem BitRep.liftVec_mass (g : F) (v : Nat → Nat) :
    fsum 128 (R.liftVec g v) ≤ 128 * fsum 128 v := by
  rw [← nsum_const]
  exact nsum_le _ _ 128 fun c _ => R.liftVec_le g v c

theorem BitRep.chainLow_mass (R : BitRep F) : ∀ (βs : List F) (j : Nat) (v : Nat → Nat),
    fsum 128 (R.chainLow βs j v) ≤ wt βs.length j * fsum 128 v
  | [], j, v => by simp [BitRep.chainLow, wt]
  | β :: βs, j, v => by
    simp only [BitRep.chainLow, List.length_cons, wt]
    have ih := BitRep.chainLow_mass R βs (j / 2) (if j % 2 = 1 then R.liftVec β v else v)
    by_cases hj : j % 2 = 1
    · simp only [hj, ↓reduceIte] at ih ⊢
      have h := Nat.mul_le_mul_left (wt βs.length (j / 2)) (R.liftVec_mass β v)
      have e : wt βs.length (j / 2) * (128 * fsum 128 v) = 128 * wt βs.length (j / 2) * fsum 128 v := by
        rw [Nat.mul_left_comm, Nat.mul_assoc]
      omega
    · simp only [hj, ↓reduceIte, Nat.one_mul] at ih ⊢
      exact ih

theorem BitRep.lift_le (β0 : F) (βs : List F) (p c : Nat) : R.lift β0 βs p c ≤ wt βs.length (p / 128) := by
  have h1 := R.liftVec_le β0 (R.chainLow βs (p / 128) (unit (p % 128))) c
  have h2 := R.chainLow_mass βs (p / 128) (unit (p % 128))
  have h3 : fsum 128 (unit (p % 128)) = 1 := by
    show fsum 128 (fun a => if a = p % 128 then 1 else 0) = 1
    rw [nsum_ite]; simp [Nat.mod_lt p (show 128 > 0 by decide)]
  rw [h3, Nat.mul_one] at h2
  exact Nat.le_trans h1 h2

/-- **The prime side's integer is bounded**: for every bit `c`, `Σ_{p < 2^(7+k)} lift p c`
is at most `2^7 · 129^k`. -/
theorem BitRep.lift_sum_le (β0 : F) (βs : List F) (c : Nat) :
    fsum (2 ^ (7 + βs.length)) (fun p => R.lift β0 βs p c) ≤ bound βs.length := by
  rw [Nat.pow_add, show (2 : Nat) ^ 7 = 128 from rfl, nsum_mul_split]
  calc _ ≤ fsum (2 ^ βs.length) (fun j => fsum 128 (fun _ => wt βs.length j)) :=
        nsum_le _ _ _ fun j _ => nsum_le _ _ _ fun l hl => by
          have := R.lift_le β0 βs (128 * j + l) c
          rwa [show (128 * j + l) / 128 = j by omega] at this
    _ = bound βs.length := by
      simp only [nsum_const]
      rw [nsum_mul_left, wt_sum]
      rfl

/-- The field element with bits `m 0, …, m 127`. -/
def BitRep.ofBits (m : Nat → Nat) : F := fsum 128 fun c => if m c = 1 then R.basis c else 0

/-- Block `j` of a bit string: positions `128 j .. 128 j + 127`. -/
def BitRep.blocks (x : Nat → Nat) (j : Nat) : F := R.ofBits fun ℓ => x (128 * j + ℓ)

theorem BitRep.bit_ofBits (m : Nat → Nat) (c : Nat) (hc : c < 128) (hm : m c ≤ 1) :
    (R.bit (R.ofBits m) c).toNat = m c := by
  have h := R.bit_fsum_par c (fun a => if a = c then m c else 0)
    (fun a => if m a = 1 then R.basis a else 0) 128 fun a ha => by
      by_cases h : a = c
      · subst h
        by_cases h1 : m a = 1
        · simp [h1, R.bit_basis _ _ ha]
        · simp [h1, R.bit_zero]; omega
      · have hb : (a == c) = false := by simpa using h
        by_cases h1 : m a = 1 <;> simp [h, h1, R.bit_basis _ _ ha, R.bit_zero, hb]
  rw [nsum_ite] at h
  simp only [hc, ↓reduceIte] at h
  simp only [BitRep.ofBits]
  omega

/-- **The prime side's parity is the MAC's bit.** For bits `x p ≤ 1` and a mask whose bit `c`
is `bm c`, `bm c + Σ_p x p · lift p c` has the parity of bit `c` of `MAC(blocks x, bF)`. -/
theorem BitRep.parity_mac (β0 : F) (βs : List F) (x bm : Nat → Nat) (bF : F) (c : Nat)
    (hx : ∀ p, p < 2 ^ (7 + βs.length) → x p ≤ 1) (hbF : (R.bit bF c).toNat = bm c) :
    (bm c + fsum (2 ^ (7 + βs.length)) (fun p => x p * R.lift β0 βs p c)) % 2 =
      (R.bit (mac β0 βs (R.blocks x) bF) c).toNat := by
  have hS : fsum (2 ^ (7 + βs.length)) (fun p => x p * R.lift β0 βs p c) % 2 =
      (R.bit (β0 * tsum βs (R.blocks x)) c).toNat := by
    have e : β0 * tsum βs (R.blocks x) = fsum (2 ^ βs.length) (fun j =>
        fsum 128 (fun ℓ => if x (128 * j + ℓ) = 1 then β0 * tw βs j * R.basis ℓ else 0)) := by
      simp only [tsum]
      rw [fsum_mul_left]
      refine fsum_congr _ _ _ fun j _ => ?_
      simp only [BitRep.blocks, BitRep.ofBits]
      rw [fsum_mul_right, fsum_mul_left]
      exact fsum_congr _ _ _ fun ℓ _ => by split <;> grind
    rw [e, Nat.pow_add, show (2 : Nat) ^ 7 = 128 from rfl, nsum_mul_split]
    refine R.bit_fsum_par c _ _ _ fun j hj => R.bit_fsum_par c _ _ _ fun ℓ hℓ => ?_
    have hxv := hx (128 * j + ℓ) (by rw [Nat.pow_add, show (2 : Nat) ^ 7 = 128 from rfl]; omega)
    by_cases h1 : x (128 * j + ℓ) = 1
    · simp only [h1, ↓reduceIte, Nat.one_mul]
      have := R.lift_mod_two β0 βs (128 * j + ℓ) c
      rwa [show (128 * j + ℓ) / 128 = j by omega, show (128 * j + ℓ) % 128 = ℓ by omega] at this
    · have h0 : x (128 * j + ℓ) = 0 := by omega
      simp [h0, R.bit_zero]
  have key : ∀ (A B : Bool) (S : Nat), S % 2 = A.toNat → (B.toNat + S) % 2 = (A ^^ B).toNat := by
    intro A B S h; cases A <;> cases B <;> simp at h ⊢ <;> omega
  rw [mac, R.bit_add, ← hbF]
  exact key _ _ _ hS

end bits

/-! ## Part C: the prime side's equations -/

/-- **An equation modulo `P` between unwrapped sides gives the parity.** -/
theorem parity_of_eq {P S q μ : Nat} (h1 : S < P) (h2 : 2 * q + μ < P) (h : S % P = (2 * q + μ) % P)
    (hμ : μ ≤ 1) : μ = S % 2 := by
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h
  omega

/-- **The random linear combination.** If some `E m ≠ 0` (`m < M`), then for every constant `d`
at most `|univ|^(M-1)` of the `|univ|^M` challenges `γ ∈ univ^M` make `d + Σ_m γ_m E_m` zero. -/
theorem lin_count {K : Type} [Lean.Grind.Field K] [DecidableEq K] (univ : List K) (hnd : univ.Nodup) :
    ∀ (M : Nat) (E : Nat → K) (d : K), (∃ m, m < M ∧ E m ≠ 0) →
      ((prodN univ M).filter fun γ => decide (d + fsum M (fun i => γ.getD i 0 * E i) = 0)).length ≤
        univ.length ^ (M - 1)
  | 0, _, _, ⟨_, hm, _⟩ => absurd hm (Nat.not_lt_zero _)
  | M + 1, E, d, ⟨m, hm, hE⟩ => by
    rw [prodN_succ_count, Nat.add_sub_cancel]
    have e : ∀ (g : K) (t : List K), d + fsum (M + 1) (fun i => (g :: t).getD i 0 * E i) =
        d + g * E 0 + fsum M (fun i => t.getD i 0 * E (i + 1)) := by
      intro g t
      rw [fsum_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      grind
    simp only [e]
    cases m with
    | zero =>
      rw [sum_swap (fun (g : K) (t : List K) => decide (d + g * E 0 + fsum M (fun i => t.getD i 0 * E (i + 1)) = 0))]
      have hb : ∀ t ∈ prodN univ M, (univ.filter fun g =>
          decide (d + g * E 0 + fsum M (fun i => t.getD i 0 * E (i + 1)) = 0)).length ≤ 1 := by
        intro t _
        exact filter_le_one univ hnd _ fun g _ g' _ hne hg hg' => by
          simp only [decide_eq_true_eq] at hg hg'
          exact hne (affine_root_unique (A := d + fsum M (fun i => t.getD i 0 * E (i + 1))) hE
            (by grind) (by grind))
      have := sum_map_le_mul _ 1 _ hb
      rw [length_prodN, Nat.mul_one] at this
      exact this
    | succ m =>
      have hb : ∀ g ∈ univ, ((prodN univ M).filter fun t =>
          decide (d + g * E 0 + fsum M (fun i => t.getD i 0 * E (i + 1)) = 0)).length ≤
            univ.length ^ (M - 1) :=
        fun g _ => lin_count univ hnd M (fun i => E (i + 1)) (d + g * E 0) ⟨m, by omega, hE⟩
      have := sum_map_le_mul _ _ univ hb
      rw [show univ.length * univ.length ^ (M - 1) = univ.length ^ M by
        rw [← Nat.pow_succ', show (M - 1).succ = M by omega]] at this
      exact this

section modP

attribute [local instance] Lean.Grind.Semiring.natCast

variable {K : Type} [Lean.Grind.Field K] [DecidableEq K] {P : Nat} [Lean.Grind.IsCharP K P]

/-- The `γ`-combination of the equations `A m = B m` in `K`. -/
def linComb (A B : Nat → Nat) (M : Nat) (γ : List K) : K :=
  fsum M fun i => γ.getD i 0 * ((A i : K) - (B i : K))

/-- **The `γ`-combined claim in a field of characteristic `P`.** If `Σ_m γ_m (A m - B m) = 0` in
`K`, then either `A m ≡ B m (mod P)` for every `m < M`, or `γ` lies in a set fixed by `A` and `B`
of at most `|univ|^(M-1)` of the `|univ|^M` challenges (`lin_count`). -/
theorem lin_modP (univ : List K) (hnd : univ.Nodup) (M : Nat) (A B : Nat → Nat) (γ : List K)
    (hγ : γ ∈ prodN univ M) (hcheck : linComb A B M γ = 0) :
    (∀ m, m < M → A m % P = B m % P) ∨
      (γ ∈ (prodN univ M).filter (fun γ => decide (linComb A B M γ = 0)) ∧
        ((prodN univ M).filter fun γ => decide (linComb A B M γ = 0)).length ≤ univ.length ^ (M - 1)) := by
  by_cases h : ∀ m, m < M → A m % P = B m % P
  · exact Or.inl h
  · right
    refine ⟨List.mem_filter.2 ⟨hγ, decide_eq_true hcheck⟩, ?_⟩
    obtain ⟨m, hm, hne⟩ : ∃ m, m < M ∧ ¬ A m % P = B m % P :=
      Classical.byContradiction fun hn => h fun m hm => Classical.byContradiction fun hne => hn ⟨m, hm, hne⟩
    have hE : (A m : K) - (B m : K) ≠ 0 := fun he =>
      hne ((Lean.Grind.IsCharP.natCast_ext_iff (α := K) P).1 (by grind))
    have hc := lin_count univ hnd M (fun i => (A i : K) - (B i : K)) 0 ⟨m, hm, hE⟩
    have e : (prodN univ M).filter (fun γ => decide (linComb A B M γ = 0)) =
        (prodN univ M).filter fun γ => decide (0 + fsum M (fun i => γ.getD i 0 * ((A i : K) - (B i : K))) = 0) :=
      List.filter_congr fun γ _ => by
        simp only [linComb]
        exact decide_eq_decide.2 ⟨fun h => by grind, fun h => by grind⟩
    rw [e]
    exact hc

end modP

/-- **The revealed sums fit in 128 bits** for `k ≤ 17` (at most `2^24` link positions): the
prover sends each sum as a `u128` (`dsig-sidecar/src/parity_link.rs`, `sum_bound`), and `k = 18`
would not fit. -/
theorem bound_lt_two128 {k : Nat} (hk : k ≤ 17) : bound k < 2 ^ 128 := by
  have hm : 129 ^ k ≤ 129 ^ 17 := Nat.pow_le_pow_right (by decide) hk
  have h17 : 2 ^ 7 * 129 ^ 17 < 2 ^ 128 := by decide
  simp only [bound]
  have := Nat.mul_le_mul_left (2 ^ 7) hm
  omega

/-- **The bound is below secp256k1's `P`** whenever the sums fit in 128 bits; the field allows far
more (`P > 2^255`), the 128-bit sums are what bind. -/
theorem bound_lt_secpP {k : Nat} (hk : k ≤ 17) : bound k < secpP :=
  Nat.lt_trans (bound_lt_two128 hk) (by decide)

section link

variable {F : Type} [Lean.Grind.Field F] (R : BitRep F)

/-- The prime side's integer for bit `c` of the MAC: `Σ_{p < 2^(7+k)} x p · lift p c`. -/
def BitRep.primeSum (β0 : F) (βs : List F) (x : Nat → Nat) (c : Nat) : Nat :=
  fsum (2 ^ (7 + βs.length)) fun p => x p * R.lift β0 βs p c

theorem BitRep.primeSum_le (β0 : F) (βs : List F) (x : Nat → Nat) (c : Nat)
    (hx : ∀ p, p < 2 ^ (7 + βs.length) → x p ≤ 1) : R.primeSum β0 βs x c ≤ bound βs.length :=
  Nat.le_trans (nsum_le _ _ _ fun p hp => Nat.le_trans (Nat.mul_le_mul_right _ (hx p hp)) (Nat.le_of_eq (Nat.one_mul _)))
    (R.lift_sum_le β0 βs c)

/-- **One repetition, deterministic core.** If the prime side's bits `x` satisfy
`S_c = 2 q_c + μ_c` over `ℕ` for every `c < 128` and `μ` holds the bits of the binary side's
`β_0 · tsum βs X'`, then `β_0 · tsum βs (blocks x) = β_0 · tsum βs X'` in `F`.

Who discharges: `hx` the prime circuit's bit checks; `heq` the prime proof's linear claim with
the revealed sums (`link_rep_revealed`); `hμ` the binary proof, which computes `X'` from its
bits. -/
theorem BitRep.link_rep (β0 : F) (βs : List F) (x q μ : Nat → Nat) (X' : Nat → F)
    (hx : ∀ p, p < 2 ^ (7 + βs.length) → x p ≤ 1)
    (heq : ∀ c, c < 128 → R.primeSum β0 βs x c = 2 * q c + μ c)
    (hμ : ∀ c, c < 128 → μ c = (R.bit (β0 * tsum βs X') c).toNat) :
    β0 * tsum βs (R.blocks x) = β0 * tsum βs X' := by
  apply R.ext
  intro c
  by_cases hc : c < 128
  · have h1 := R.parity_mac β0 βs x (fun _ => 0) 0 c hx (by simp [R.bit_zero])
    have h2 := hμ c hc
    have h3 := heq c hc
    simp only [BitRep.primeSum] at h3
    simp only [Nat.zero_add, mac] at h1
    rw [show β0 * tsum βs (R.blocks x) + 0 = β0 * tsum βs (R.blocks x) by grind, h3] at h1
    have hμ1 : μ c ≤ 1 := by rw [h2]; exact Bool.toNat_le _
    rw [show (2 * q c + μ c) % 2 = μ c by omega, h2] at h1
    revert h1
    cases R.bit (β0 * tsum βs (R.blocks x)) c <;> cases R.bit (β0 * tsum βs X') c <;> simp
  · rw [R.bit_high _ _ (by omega), R.bit_high _ _ (by omega)]

/-- **One repetition, from the revealed sums.** If the prime side reveals `S_c ≤ 2^7 · 129^k`,
its integer agrees with `S_c` modulo `P > 2^7 · 129^k`, and `S_c mod 2` is bit `c` of the binary
side's MAC, then the two MACs are equal (`link_rep` with `q = S / 2`, `μ = S mod 2`). -/
theorem BitRep.link_rep_revealed (P : Nat) (β0 : F) (βs : List F) (x S : Nat → Nat) (X' : Nat → F)
    (hP : bound βs.length < P)
    (hx : ∀ p, p < 2 ^ (7 + βs.length) → x p ≤ 1)
    (hS : ∀ c, c < 128 → S c ≤ bound βs.length)
    (hmod : ∀ c, c < 128 → R.primeSum β0 βs x c % P = S c % P)
    (hμ : ∀ c, c < 128 → S c % 2 = (R.bit (β0 * tsum βs X') c).toNat) :
    β0 * tsum βs (R.blocks x) = β0 * tsum βs X' :=
  R.link_rep β0 βs x (fun c => S c / 2) (fun c => S c % 2) X' hx (fun c hc => by
    have h1 := R.primeSum_le β0 βs x c hx
    have h2 := hS c hc
    have := hmod c hc
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega) hμ

/-- Equal blocks are equal bits. -/
theorem BitRep.bits_eq_of_blocks_eq (x x' : Nat → Nat) (k : Nat)
    (hx : ∀ p, p < 2 ^ (7 + k) → x p ≤ 1) (hx' : ∀ p, p < 2 ^ (7 + k) → x' p ≤ 1)
    (h : ∀ j, j < 2 ^ k → R.blocks x j = R.blocks x' j) : ∀ p, p < 2 ^ (7 + k) → x p = x' p := by
  intro p hp
  have hp' : p < 128 * 2 ^ k := by rw [Nat.pow_add, show (2 : Nat) ^ 7 = 128 from rfl] at hp; exact hp
  have hj : p / 128 < 2 ^ k := by omega
  have hpe : 128 * (p / 128) + p % 128 = p := by omega
  have e := congrArg (fun y => (R.bit y (p % 128)).toNat) (h _ hj)
  simp only [BitRep.blocks] at e
  rw [R.bit_ofBits _ _ (Nat.mod_lt _ (by decide)) (by simp only [hpe]; exact hx p hp),
    R.bit_ofBits _ _ (Nat.mod_lt _ (by decide)) (by simp only [hpe]; exact hx' p hp)] at e
  simpa only [hpe] using e

variable [DecidableEq F] [Lean.Grind.IsCharP F 2]

/-- **`R` repetitions.** Let the prime side commit bits `x` and the binary side bits `x'`, and let
the challenge `A` (repetition `r`'s list `β_0 :: βs` at `A[r]`) be drawn from `univ^(k+1)` per
repetition. If for every repetition and bit `c < 128` the prime side's integer is
`2 q_{r,c} + μ_{r,c}` and `μ_{r,c}` is bit `c` of the binary side's MAC, then either the two bit
strings agree at every position `p < 2^(7+k)`, or `A` is one of the challenges on which all `R`
MACs of the two (differing) commitments agree, a set fixed by the commitments of at most
`((k+1) |univ|^k)^R` of the `|univ|^((k+1) R)` challenges (`mac_reps_count`).

Who discharges: `hx`, `hx'` the bit checks of the two circuits; `heq` the prime proof's linear
claim with the revealed sums (`link_bits_revealed`); `hμ` the binary proof. -/
theorem BitRep.link_bits (univ : List F) (hnd : univ.Nodup) (k Rn : Nat) (A : List (List F))
    (hA : A ∈ prodN (prodN univ (k + 1)) Rn)
    (x x' : Nat → Nat) (hx : ∀ p, p < 2 ^ (7 + k) → x p ≤ 1) (hx' : ∀ p, p < 2 ^ (7 + k) → x' p ≤ 1)
    (q μ : Nat → Nat → Nat)
    (heq : ∀ r c, r < Rn → c < 128 →
      R.primeSum ((A.getD r []).headD 0) (A.getD r []).tail x c = 2 * q r c + μ r c)
    (hμ : ∀ r c, r < Rn → c < 128 →
      μ r c = (R.bit (macL (A.getD r []) (R.blocks x') 0) c).toNat) :
    (∀ p, p < 2 ^ (7 + k) → x p = x' p) ∨
      (allReps (repAgree (R.blocks x) (R.blocks x') (fun _ => 0) (fun _ => 0)) A 0 = true ∧
        ((prodN (prodN univ (k + 1)) Rn).filter fun A =>
          allReps (repAgree (R.blocks x) (R.blocks x') (fun _ => 0) (fun _ => 0)) A 0).length ≤
          ((k + 1) * univ.length ^ k) ^ Rn) := by
  have hlen : A.length = Rn := mem_prodN_length _ _ _ hA
  by_cases hb : ∀ j, j < 2 ^ k → R.blocks x j = R.blocks x' j
  · exact Or.inl (R.bits_eq_of_blocks_eq x x' k hx hx' hb)
  · right
    have hX : ∃ j, j < 2 ^ k ∧ R.blocks x j ≠ R.blocks x' j :=
      Classical.byContradiction fun hn => hb fun j hj => Classical.byContradiction fun hne => hn ⟨j, hj, hne⟩
    refine ⟨?_, (mac_reps_count univ hnd k Rn _ _ _ _ hX).1⟩
    rw [allReps_iff]
    intro i hi
    have hL := mem_prodN_mem _ _ _ hA _ (List.getElem_mem hi)
    obtain ⟨β0, βs, hLe, _, hβs⟩ := mem_prodN_cons univ k _ hL
    have hk : βs.length = k := mem_prodN_length _ _ _ hβs
    have hg : A.getD i [] = β0 :: βs := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      exact hLe
    have hr : i < Rn := by omega
    have := R.link_rep β0 βs x (q i) (μ i) (R.blocks x') (by rw [hk]; exact hx)
      (fun c hc => by have e := heq i c hr hc; rw [hg] at e; exact e)
      (fun c hc => by
        have e := hμ i c hr hc
        rw [hg] at e
        simp only [macL, mac, List.headD_cons, List.tail_cons] at e
        rw [show β0 * tsum βs (R.blocks x') + 0 = β0 * tsum βs (R.blocks x') by grind] at e
        exact e)
    simp only [repAgree, decide_eq_true_eq, hLe, macL, mac, List.headD_cons, List.tail_cons]
    rw [this]

/-- **`R` repetitions, from the revealed sums.** The prime side reveals `S_{r,c}`; the verifier
checks `S_{r,c} ≤ 2^7 · 129^k` and that `S_{r,c} mod 2` is bit `c` of the binary side's `MAC_r`,
and the prime proof gives `primeSum_{r,c}(x) ≡ S_{r,c} (mod P)`. Then, as in `link_bits`, either
the two bit strings agree at every position below `2^(7+k)`, or the challenge `A` lies in a set
fixed by the commitments of at most `((k+1) |univ|^k)^R` of the `|univ|^((k+1) R)` challenges.

Who discharges: `hx`, `hx'` the two circuits' bit checks; `hS`, `hμ` the verifier's checks of the
revealed sums; `hmod` the prime proof's `γ`-combined linear claim (`lin_count`); `hP`
`bound_lt_secpP` for `k ≤ 17`. -/
theorem BitRep.link_bits_revealed (univ : List F) (hnd : univ.Nodup) (k Rn : Nat) (A : List (List F))
    (hA : A ∈ prodN (prodN univ (k + 1)) Rn)
    (x x' : Nat → Nat) (hx : ∀ p, p < 2 ^ (7 + k) → x p ≤ 1) (hx' : ∀ p, p < 2 ^ (7 + k) → x' p ≤ 1)
    (P : Nat) (hP : bound k < P) (S : Nat → Nat → Nat)
    (hS : ∀ r c, r < Rn → c < 128 → S r c ≤ bound k)
    (hmod : ∀ r c, r < Rn → c < 128 →
      R.primeSum ((A.getD r []).headD 0) (A.getD r []).tail x c % P = S r c % P)
    (hμ : ∀ r c, r < Rn → c < 128 →
      S r c % 2 = (R.bit (macL (A.getD r []) (R.blocks x') 0) c).toNat) :
    (∀ p, p < 2 ^ (7 + k) → x p = x' p) ∨
      (allReps (repAgree (R.blocks x) (R.blocks x') (fun _ => 0) (fun _ => 0)) A 0 = true ∧
        ((prodN (prodN univ (k + 1)) Rn).filter fun A =>
          allReps (repAgree (R.blocks x) (R.blocks x') (fun _ => 0) (fun _ => 0)) A 0).length ≤
          ((k + 1) * univ.length ^ k) ^ Rn) := by
  have hlen : ∀ r, r < Rn → (A.getD r []).tail.length = k := by
    intro r hr
    have hl := mem_prodN_length _ _ _ hA
    have hg : A.getD r [] = A[r]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    have hm := mem_prodN_mem _ _ _ hA (A.getD r []) (by rw [hg]; exact List.getElem_mem _)
    obtain ⟨β0, βs, he, _, hβs⟩ := mem_prodN_cons _ _ _ hm
    rw [he]
    exact mem_prodN_length _ _ _ hβs
  refine R.link_bits univ hnd k Rn A hA x x' hx hx' (fun r c => S r c / 2) (fun r c => S r c % 2)
    (fun r c hr hc => ?_) hμ
  have hb := R.primeSum_le ((A.getD r []).headD 0) (A.getD r []).tail x c (by rw [hlen r hr]; exact hx)
  rw [hlen r hr] at hb
  have h2 := hS r c hr hc
  have := hmod r c hr hc
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  omega

attribute [local instance] Lean.Grind.Semiring.natCast

/-- **The parity link's soundness, deterministic part.** Repetition `r`'s challenge is `A[r]`
over the binary field `F`; the prime side reveals `S r c`; the prime proof checks one claim in a
field `K` of characteristic `P`, `Σ_{r,c} γ_{128 r + c} (primeSum_{r,c}(x) - S r c) = 0`. If the
verifier's checks pass (`S ≤ 2^7 · 129^k`, `S mod 2` the binary side's MAC bit) and both sides'
linked values are bits, then the bits agree at every position below `2^(7+k)`, or `A` lies in the
set of `mac_reps_count` (at most `((k+1) |univ|^k)^R` of `|univ|^((k+1) R)`), or `γ` lies in the
set of `lin_modP` (at most `|univK|^(128 R - 1)` of `|univK|^(128 R)`); both sets are fixed by
what was committed or revealed before the challenge that selects from them.

Who discharges: `hx`, `hx'` the two circuits' bit checks; `hS`, `hμ` the verifier's checks;
`hcheck` the prime proof's opening: `ParityLinkSound.claim_hcheck` derives it from the linear
claim on `V_D` the verifier checks, and `ParityLinkSound.link_claim_sound` composes this theorem
from that opening; `hP` `bound_lt_secpP` for `k ≤ 17`. -/
theorem BitRep.link_sound {K : Type} [Lean.Grind.Field K] [DecidableEq K] {P : Nat} [Lean.Grind.IsCharP K P]
    (univ : List F) (hnd : univ.Nodup) (univK : List K) (hndK : univK.Nodup) (k Rn : Nat)
    (A : List (List F)) (hA : A ∈ prodN (prodN univ (k + 1)) Rn) (γ : List K) (hγ : γ ∈ prodN univK (128 * Rn))
    (x x' : Nat → Nat) (hx : ∀ p, p < 2 ^ (7 + k) → x p ≤ 1) (hx' : ∀ p, p < 2 ^ (7 + k) → x' p ≤ 1)
    (hP : bound k < P) (S : Nat → Nat → Nat)
    (hS : ∀ r c, r < Rn → c < 128 → S r c ≤ bound k)
    (hμ : ∀ r c, r < Rn → c < 128 →
      S r c % 2 = (R.bit (macL (A.getD r []) (R.blocks x') 0) c).toNat)
    (hcheck : linComb (fun m => R.primeSum ((A.getD (m / 128) []).headD 0) (A.getD (m / 128) []).tail x (m % 128))
      (fun m => S (m / 128) (m % 128)) (128 * Rn) γ = 0) :
    (∀ p, p < 2 ^ (7 + k) → x p = x' p) ∨
      (allReps (repAgree (R.blocks x) (R.blocks x') (fun _ => 0) (fun _ => 0)) A 0 = true ∧
        ((prodN (prodN univ (k + 1)) Rn).filter fun A =>
          allReps (repAgree (R.blocks x) (R.blocks x') (fun _ => 0) (fun _ => 0)) A 0).length ≤
          ((k + 1) * univ.length ^ k) ^ Rn) ∨
      (∃ m, m < 128 * Rn ∧ ¬ R.primeSum ((A.getD (m / 128) []).headD 0) (A.getD (m / 128) []).tail x (m % 128) % P =
          S (m / 128) (m % 128) % P) ∧
        ((prodN univK (128 * Rn)).filter fun γ => decide (linComb
          (fun m => R.primeSum ((A.getD (m / 128) []).headD 0) (A.getD (m / 128) []).tail x (m % 128))
          (fun m => S (m / 128) (m % 128)) (128 * Rn) γ = 0)).length ≤ univK.length ^ (128 * Rn - 1) := by
  by_cases h : ∀ m, m < 128 * Rn →
      R.primeSum ((A.getD (m / 128) []).headD 0) (A.getD (m / 128) []).tail x (m % 128) % P =
        S (m / 128) (m % 128) % P
  · have hmod : ∀ r c, r < Rn → c < 128 →
        R.primeSum ((A.getD r []).headD 0) (A.getD r []).tail x c % P = S r c % P := by
      intro r c hr hc
      have := h (128 * r + c) (by omega)
      rwa [show (128 * r + c) / 128 = r by omega, show (128 * r + c) % 128 = c by omega] at this
    rcases R.link_bits_revealed univ hnd k Rn A hA x x' hx hx' P hP S hS hmod hμ with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
  · rcases lin_modP univK hndK (128 * Rn) _ _ γ hγ hcheck with h' | ⟨_, hc⟩
    · exact absurd h' h
    · exact Or.inr (Or.inr ⟨Classical.byContradiction fun hn => h fun m hm =>
        Classical.byContradiction fun hne => hn ⟨m, hm, hne⟩, hc⟩)

end link

end Dsig.Sidecar.ParityLink
