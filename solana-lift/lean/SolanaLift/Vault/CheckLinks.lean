-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Claims
import Dsig.Tooth

/-!
# Queue links and verifier keys in the full vault

The queue link uses the 32-byte beneficiary padded with 18 zeros by
`Settle.flow`. For equal-length lists starting at the same index, a
discrepancy with the same final digest identifies two different byte
strings hashed at the same step. A natural index is serialized modulo
2^64, so injectivity here always fixes the index.

The two key commitments name the execution instance and allowed keys,
and the verifier owner, circuit and five fixed statement words.
-/

namespace SolanaLift.Vault.Settle
open PanZk.Zkvm.SolanaSquared.Book (Dg)
set_option autoImplicit false

/-- Located Keccak-256 collision between two distinct byte strings (used for `"SSQKEYS1"`,
`"SSQLAST1"`, and `"SSQDLNK2"`). -/
def KeccakCollides (K : List UInt8 → Nat → UInt64) (xs ys : List UInt8) : Prop :=
  xs ≠ ys ∧ K4 K xs = K4 K ys

/-- Exact 146-byte preimage hashed by `Queue.link` (`"SSQDLNK2"`). -/
def linkBytes (prev : Dg) (idx : Nat) (x : PanZk.Zkvm.SolanaSquared.Book.Crossing) : List UInt8 :=
  tagB "SSQDLNK2" ++ dgB prev ++ leB 8 (.ofNat idx) ++ leB 8 (UInt64.ofBitVec x.n) ++
    dgB x.to ++ List.replicate 18 0 ++ leB 8 (UInt64.ofBitVec x.kind) ++ dgB x.data

/-- One `"SSQDLNK2"` hash step. -/
def linkDg (K : List UInt8 → Nat → UInt64) (prev : Dg) (idx : Nat)
    (x : PanZk.Zkvm.SolanaSquared.Book.Crossing) : Dg :=
  K4 K (linkBytes prev idx x)

/-- Rolling `"SSQDLNK2"` chain from `(acc, idx)` over a list of crossings. -/
def linkChain (K : List UInt8 → Nat → UInt64) :
    Dg → Nat → List PanZk.Zkvm.SolanaSquared.Book.Crossing → Dg
  | acc, _, [] => acc
  | acc, idx, x :: xs => linkChain K (linkDg K acc idx x) (idx + 1) xs

theorem linkChain_append (K : List UInt8 → Nat → UInt64) (acc : Dg) (idx : Nat)
    (xs ys : List PanZk.Zkvm.SolanaSquared.Book.Crossing) :
    linkChain K acc idx (xs ++ ys) = linkChain K (linkChain K acc idx xs) (idx + xs.length) ys := by
  induction xs generalizing acc idx with
  | nil => simp [linkChain]
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons, linkChain, ih]
    rw [show idx + 1 + xs.length = idx + (xs.length + 1) by omega]

theorem linkChain_snoc (K : List UInt8 → Nat → UInt64) (acc : Dg) (idx : Nat)
    (xs : List PanZk.Zkvm.SolanaSquared.Book.Crossing) (x : PanZk.Zkvm.SolanaSquared.Book.Crossing) :
    linkChain K acc idx (xs ++ [x]) = linkDg K (linkChain K acc idx xs) (idx + xs.length) x := by
  rw [linkChain_append]; rfl

/-- Injectivity of `linkBytes` (for fixed `idx`): distinct `(prev, x)` yield distinct 146-byte preimages. -/
theorem linkBytes_inj {prev₁ prev₂ : Dg} {idx : Nat}
    {x₁ x₂ : PanZk.Zkvm.SolanaSquared.Book.Crossing}
    (h : linkBytes prev₁ idx x₁ = linkBytes prev₂ idx x₂) :
    prev₁ = prev₂ ∧ x₁ = x₂ := by
  simp only [linkBytes, List.append_assoc] at h
  have h1 := (List.append_inj h rfl).2
  have hp_len : (dgB prev₁).length = (dgB prev₂).length := by rw [dgB_length, dgB_length]
  obtain ⟨hp, h2⟩ := List.append_inj h1 hp_len
  have h3 := (List.append_inj h2 rfl).2
  have hn_len : (leB 8 (UInt64.ofBitVec x₁.n)).length = (leB 8 (UInt64.ofBitVec x₂.n)).length := by
    simp [leB]
  obtain ⟨hn, h4⟩ := List.append_inj h3 hn_len
  have ht_len : (dgB x₁.to).length = (dgB x₂.to).length := by rw [dgB_length, dgB_length]
  obtain ⟨ht, h5⟩ := List.append_inj h4 ht_len
  have h6 := (List.append_inj h5 rfl).2
  have hk_len : (leB 8 (UInt64.ofBitVec x₁.kind)).length = (leB 8 (UInt64.ofBitVec x₂.kind)).length := by
    simp [leB]
  obtain ⟨hk, hd⟩ := List.append_inj h6 hk_len
  have eprev := dgB_inj hp
  have eto := dgB_inj ht
  have edata := dgB_inj hd
  have en : x₁.n = x₂.n := congrArg UInt64.toBitVec (leB_inj hn)
  have ek : x₁.kind = x₂.kind := congrArg UInt64.toBitVec (leB_inj hk)
  refine ⟨eprev, ?_⟩
  cases x₁; cases x₂; simp only at eto en ek edata; subst eto en ek edata; rfl

theorem linkBytes_length (prev : Dg) (idx : Nat) (x : PanZk.Zkvm.SolanaSquared.Book.Crossing) :
    (linkBytes prev idx x).length = 146 := by
  simp [linkBytes, tagB, dgB_length, leB_length]

/-- Both preimages are on the supplied chains, at the same offset. -/
def LinkConflict (K : List UInt8 → Nat → UInt64) (a b : Dg) (first : Nat)
    (xs ys : List PanZk.Zkvm.SolanaSquared.Book.Crossing) : Prop :=
  ∃ k x y, xs[k]? = some x ∧ ys[k]? = some y ∧
    KeccakCollides K (linkBytes (linkChain K a first (xs.take k)) (first + k) x)
                     (linkBytes (linkChain K b first (ys.take k)) (first + k) y)

abbrev LinkCollides (K : List UInt8 → Nat → UInt64) (init : Dg) := LinkConflict K init init

/-- Start with two accumulators so the induction can follow both chains forward. -/
theorem linkChain_agree (K : List UInt8 → Nat → UInt64) (a b : Dg) (first : Nat)
    (xs ys : List PanZk.Zkvm.SolanaSquared.Book.Crossing)
    (len : xs.length = ys.length) (eq : linkChain K a first xs = linkChain K b first ys) :
    (a = b ∧ xs = ys) ∨ LinkConflict K a b first xs ys := by
  induction xs generalizing a b first ys with
  | nil =>
    cases ys with
    | nil => exact .inl ⟨eq, rfl⟩
    | cons => simp at len
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      rw [linkChain, linkChain] at eq
      rcases ih _ _ _ ys (Nat.succ.inj len) eq with ⟨step, rfl⟩ | ⟨k, u, v, hu, hv, col⟩
      · by_cases same : linkBytes a first x = linkBytes b first y
        · obtain ⟨rfl, rfl⟩ := linkBytes_inj same
          exact .inl ⟨rfl, rfl⟩
        · exact .inr ⟨0, x, y, rfl, rfl, same, step⟩
      · refine .inr ⟨k + 1, u, v, ?_, ?_, ?_⟩
        · simpa using hu
        · simpa using hv
        · simp only [List.take_succ_cons, linkChain, show first + (k + 1) = first + 1 + k by omega]
          exact col

/-- **Equal-length entry lists with matching `"SSQDLNK2"` chain are identical, or yield a located collision.** -/
theorem linkChain_eq_or_collide (K : List UInt8 → Nat → UInt64) (init : Dg) (first : Nat) :
    ∀ (xs ys : List PanZk.Zkvm.SolanaSquared.Book.Crossing),
      xs.length = ys.length →
      linkChain K init first xs = linkChain K init first ys →
      xs = ys ∨ LinkCollides K init first xs ys := by
  intro xs ys len eq
  exact (linkChain_agree K init init first xs ys len eq).imp And.right id

/-- Exact preimage hashed by `Settle.checkSettle` (`"SSQKEYS1" ‖ inst ‖ keys`). -/
def keysBytes (inst : Dg) (keys : List Dg) : List UInt8 :=
  tagB "SSQKEYS1" ++ dgB inst ++ keys.flatMap dgB

/-- Exact preimage hashed by `Settle.take` (`"SSQLAST1" ‖ owner ‖ circ ‖ p0..p3 ‖ p10`). -/
def lastKeyBytes (owner circ : Dg) (p0 p1 p2 p3 p10 : UInt64) : List UInt8 :=
  tagB "SSQLAST1" ++ dgB owner ++ dgB circ ++
    leB 8 p0 ++ leB 8 p1 ++ leB 8 p2 ++ leB 8 p3 ++ leB 8 p10

private theorem flatMap_dgB_inj : ∀ {xs ys : List Dg}, xs.flatMap dgB = ys.flatMap dgB → xs = ys
  | [], [], _ => rfl
  | [], y :: _, h => by
    have hl := congrArg List.length h
    simp [dgB_length] at hl
    omega
  | x :: _, [], h => by
    have hl := congrArg List.length h
    simp [dgB_length] at hl
  | x :: xs, y :: ys, h => by
    simp only [List.flatMap_cons] at h
    obtain ⟨hxy, hrest⟩ := List.append_inj h (by rw [dgB_length, dgB_length])
    rw [dgB_inj hxy, flatMap_dgB_inj hrest]

theorem keysBytes_inj {i₁ i₂ : Dg} {ks₁ ks₂ : List Dg}
    (h : keysBytes i₁ ks₁ = keysBytes i₂ ks₂) : i₁ = i₂ ∧ ks₁ = ks₂ := by
  unfold keysBytes at h
  simp only [List.append_assoc] at h
  have h1 := (List.append_inj h rfl).2
  obtain ⟨hi, hk⟩ := List.append_inj h1 (by rw [dgB_length, dgB_length])
  exact ⟨dgB_inj hi, flatMap_dgB_inj hk⟩

theorem lastKeyBytes_inj {o₁ o₂ c₁ c₂ : Dg} {a0 a1 a2 a3 a10 b0 b1 b2 b3 b10 : UInt64}
    (h : lastKeyBytes o₁ c₁ a0 a1 a2 a3 a10 = lastKeyBytes o₂ c₂ b0 b1 b2 b3 b10) :
    o₁ = o₂ ∧ c₁ = c₂ ∧ a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a10 = b10 := by
  unfold lastKeyBytes at h
  simp only [List.append_assoc] at h
  have h1 := (List.append_inj h rfl).2
  obtain ⟨ho, h2⟩ := List.append_inj h1 (by rw [dgB_length, dgB_length])
  obtain ⟨hc, h3⟩ := List.append_inj h2 (by rw [dgB_length, dgB_length])
  obtain ⟨h0, h4⟩ := List.append_inj h3 (by simp [leB])
  obtain ⟨h1', h5⟩ := List.append_inj h4 (by simp [leB])
  obtain ⟨h2', h6⟩ := List.append_inj h5 (by simp [leB])
  obtain ⟨h3', h10⟩ := List.append_inj h6 (by simp [leB])
  exact ⟨dgB_inj ho, dgB_inj hc, leB_inj h0, leB_inj h1', leB_inj h2', leB_inj h3', leB_inj h10⟩

theorem keys_eq_or_collide (K : List UInt8 → Nat → UInt64) {i₁ i₂ : Dg} {ks₁ ks₂ : List Dg}
    (h : K4 K (keysBytes i₁ ks₁) = K4 K (keysBytes i₂ ks₂)) :
    (i₁ = i₂ ∧ ks₁ = ks₂) ∨ KeccakCollides K (keysBytes i₁ ks₁) (keysBytes i₂ ks₂) := by
  by_cases eq : keysBytes i₁ ks₁ = keysBytes i₂ ks₂
  · exact .inl (keysBytes_inj eq)
  · exact .inr ⟨eq, h⟩

theorem lastKey_eq_or_collide (K : List UInt8 → Nat → UInt64)
    {o₁ o₂ c₁ c₂ : Dg} {a0 a1 a2 a3 a10 b0 b1 b2 b3 b10 : UInt64}
    (h : K4 K (lastKeyBytes o₁ c₁ a0 a1 a2 a3 a10) = K4 K (lastKeyBytes o₂ c₂ b0 b1 b2 b3 b10)) :
    (o₁ = o₂ ∧ c₁ = c₂ ∧ a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a10 = b10) ∨
    KeccakCollides K (lastKeyBytes o₁ c₁ a0 a1 a2 a3 a10) (lastKeyBytes o₂ c₂ b0 b1 b2 b3 b10) := by
  by_cases eq : lastKeyBytes o₁ c₁ a0 a1 a2 a3 a10 = lastKeyBytes o₂ c₂ b0 b1 b2 b3 b10
  · exact .inl (lastKeyBytes_inj eq)
  · exact .inr ⟨eq, h⟩

/-- Two distinct crossings at the same queue index always produce distinct `"SSQDLNK2"` preimages. -/
#tooth tooth_linkBytes_distinct_entries_differ :
    ∀ (prev : Dg) (idx : Nat) (x₁ x₂ : PanZk.Zkvm.SolanaSquared.Book.Crossing),
      x₁ ≠ x₂ → linkBytes prev idx x₁ ≠ linkBytes prev idx x₂ := by
  intro prev idx x₁ x₂ hne heq
  exact hne (linkBytes_inj heq).2

/-- Equal-length distinct entry lists can only share a `"SSQDLNK2"` chain via a located collision. -/
#tooth tooth_linkChain_distinct_needs_collision :
    ∀ (K : List UInt8 → Nat → UInt64) (init : Dg) (first : Nat)
      (xs ys : List PanZk.Zkvm.SolanaSquared.Book.Crossing),
      xs.length = ys.length → xs ≠ ys →
      linkChain K init first xs = linkChain K init first ys →
      LinkCollides K init first xs ys := by
  intro K init first xs ys hlen hne heq
  exact (linkChain_eq_or_collide K init first xs ys hlen heq).resolve_left hne

/-- A constant hash really does give a collision on two different entries. -/
#tooth tooth_constant_link_collision :
    LinkCollides (fun _ _ => 0) Dg.zero 0
      [⟨Dg.zero, 1#64, 0#64, Dg.zero⟩] [⟨Dg.zero, 2#64, 0#64, Dg.zero⟩] := by
  apply tooth_linkChain_distinct_needs_collision
  · rfl
  · decide
  · rfl

#assert_std_axioms linkBytes_inj linkBytes_length linkChain_append linkChain_snoc linkChain_agree
  linkChain_eq_or_collide keysBytes_inj lastKeyBytes_inj keys_eq_or_collide lastKey_eq_or_collide
  tooth_linkBytes_distinct_entries_differ tooth_linkChain_distinct_needs_collision
  tooth_constant_link_collision

end SolanaLift.Vault.Settle
