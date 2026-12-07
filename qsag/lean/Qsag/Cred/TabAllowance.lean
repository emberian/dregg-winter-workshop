module
import Qsag.Tactic.AssuranceKit

/-!
# Post-Quantum Rolling `Tab` & `Allowance` Channels Settled by a Neutral Escrow

Models the neutral `TabEscrowState` adjudicator of `qsag-cred/src/tab.rs`: a consensus clock
(`advanceEra`, monotone), an append-only registry of budget intervals that every allowance and
sub-tab must occupy disjointly (`register`, `grantSubTab`), payee vouchers and payee-signed
cooperative closes accepted for as long as an allowance is open, a two-phase expiry reclaim
(`initiateReclaim` after `eraTtl + claimGrace`, `finalizeReclaim` at least `minClaimGrace` eras
after the initiation), and sub-tab reclaim returning `budget - childPaid`.

Main results:
* `disjoint_budget_intervals_prevent_cross_payee_overcommit`: pairwise disjoint intervals inside
  `[0, B)` have total length at most `B`; with `sibling_equivocation_rejected` and
  `escrow_registry_never_overcommits` this bounds every sibling allowance a stateless signer emits.
* `tab_conservation_invariant`: paid + released + locked budget never exceeds the escrow budget,
  and settled spend equals payee payouts including sub-tab payouts.
* `malicious_payer_cannot_steal_within_grace`: across any adversarial trace whose clock stays
  within `eraTtl + claimGrace`, the payee's voucher still lands and is protected forever after, or
  the allowance was closed paying at least the voucher, or the payee's signature was forged.
* `honest_payee_never_underpaid`, `crashed_worker_lockup_bounded`,
  `finalize_reclaim_requires_public_challenge_window`, `sub_tab_reclaim_after_child_run_succeeds`.
* Teeth: a worker-signed close, a payer-clocked single-phase reclaim, and a registry without the
  disjointness check each break the corresponding guarantee on an explicit trace.

Every proof uses only `propext` and `Quot.sound`.
-/

public section
namespace Qsag.Cred.TabAllowance

set_option autoImplicit false

/-! ## 1. Constructive PayWord Iterated Hash Chain -/

/-- Iterate hash function `H` `n` times starting from `x`. -/
def iterHash {D : Type} (H : D → D) : Nat → D → D
  | 0, x => x
  | n + 1, x => H (iterHash H n x)

theorem iterHash_zero {D : Type} (H : D → D) (x : D) :
    iterHash H 0 x = x := by rfl

theorem iterHash_succ {D : Type} (H : D → D) (n : Nat) (x : D) :
    iterHash H (n + 1) x = H (iterHash H n x) := by rfl

theorem iterHash_add {D : Type} (H : D → D) (m n : Nat) (x : D) :
    iterHash H (m + n) x = iterHash H m (iterHash H n x) := by
  induction m with
  | zero =>
    simp only [Nat.zero_add, iterHash]
  | succ m ih =>
    rw [Nat.succ_add, iterHash, iterHash, ih]

theorem iterHash_succ_right {D : Type} (H : D → D) (n : Nat) (x : D) :
    iterHash H (n + 1) x = iterHash H n (H x) := by
  have h := iterHash_add H n 1 x
  simpa only [iterHash] using h

/-- Incremental PayWord verification (`H^{k - lastK}(preimage) = lastHash`) is sound with
    respect to full root verification (`H^k(preimage) = payRoot`). -/
theorem payword_incremental_sound {D : Type} (H : D → D)
    (lastK k : Nat) (lastHash preimage payRoot : D)
    (hLast : iterHash H lastK lastHash = payRoot)
    (hMono : lastK ≤ k)
    (hDelta : iterHash H (k - lastK) preimage = lastHash) :
    iterHash H k preimage = payRoot := by
  have hk : lastK + (k - lastK) = k := Nat.add_sub_of_le hMono
  rw [← hk, iterHash_add, hDelta, hLast]

/-- Explicit constructive collision witness for `H : D → D`. -/
structure HashCollision {D : Type} (H : D → D) : Type where
  x : D
  y : D
  hne : x ≠ y
  heq : H x = H y

/-- Explicit constructive preimage witness for `seed` under `H`. -/
structure SeedPreimage {D : Type} (H : D → D) (seed : D) : Type where
  pre : D
  hpre : H pre = seed

/-- Constructively decide equality of two inputs with equal `n`-step iterated hash images,
    or extract an explicit colliding pair `(x, y)` for `H`. -/
def iterHash_eq_or_collision {D : Type} [DecidableEq D] (H : D → D) :
    ∀ (n : Nat) (a b : D),
      iterHash H n a = iterHash H n b → PLift (a = b) ⊕ HashCollision H
  | 0, _, _, h => Sum.inl (PLift.up h)
  | n + 1, a, b, h =>
    have hStep : iterHash H n (H a) = iterHash H n (H b) := by
      rw [← iterHash_succ_right, ← iterHash_succ_right]
      exact h
    match iterHash_eq_or_collision H n (H a) (H b) hStep with
    | Sum.inr col => Sum.inr col
    | Sum.inl ⟨hHaHb⟩ =>
      if hab : a = b then
        Sum.inl (PLift.up hab)
      else
        Sum.inr ⟨a, b, hab, hHaHb⟩

/-- Unconditional constructive trichotomy for an accepted PayWord preimage `(k, preimage)`
    satisfying `H^k(preimage) = H^{maxTicks}(seed)`:
    either `k ≤ maxTicks` and `preimage = H^{maxTicks - k}(seed)`,
    or `preimage` yields an explicit preimage of `seed`,
    or we constructively extract an explicit `HashCollision H`. -/
def payword_chain_trichotomy {D : Type} [DecidableEq D]
    (H : D → D) (maxTicks k : Nat) (seed preimage : D)
    (hValid : iterHash H k preimage = iterHash H maxTicks seed) :
    PLift (k ≤ maxTicks ∧ preimage = iterHash H (maxTicks - k) seed) ⊕
      SeedPreimage H seed ⊕ HashCollision H :=
  if hk : k ≤ maxTicks then
    have hEq : iterHash H k preimage = iterHash H k (iterHash H (maxTicks - k) seed) := by
      rw [hValid, ← iterHash_add, Nat.add_sub_of_le hk]
    match iterHash_eq_or_collision H k preimage (iterHash H (maxTicks - k) seed) hEq with
    | Sum.inl ⟨hp⟩ => Sum.inl (PLift.up ⟨hk, hp⟩)
    | Sum.inr col => Sum.inr (Sum.inr col)
  else
    have hGt : maxTicks < k := Nat.lt_of_not_ge hk
    have hEq : iterHash H maxTicks (iterHash H (k - maxTicks) preimage) =
        iterHash H maxTicks seed := by
      rw [← iterHash_add, Nat.add_sub_of_le (Nat.le_of_lt hGt)]
      exact hValid
    match iterHash_eq_or_collision H maxTicks (iterHash H (k - maxTicks) preimage) seed hEq with
    | Sum.inr col => Sum.inr (Sum.inr col)
    | Sum.inl ⟨hSeed⟩ =>
      have hSubPos : 1 ≤ k - maxTicks := by omega
      have hPred : (k - maxTicks - 1) + 1 = k - maxTicks := by omega
      have hPre : H (iterHash H (k - maxTicks - 1) preimage) = seed := by
        rw [← iterHash_succ H (k - maxTicks - 1) preimage, hPred]
        exact hSeed
      Sum.inr (Sum.inl ⟨iterHash H (k - maxTicks - 1) preimage, hPre⟩)

/-- Two distinct valid preimages for the same tick `k` directly yield a `HashCollision H`. -/
def payword_distinct_preimages_collision {D : Type} [DecidableEq D]
    (H : D → D) (k : Nat) (p₁ p₂ payRoot : D)
    (h₁ : iterHash H k p₁ = payRoot) (h₂ : iterHash H k p₂ = payRoot)
    (hne : p₁ ≠ p₂) : HashCollision H :=
  match iterHash_eq_or_collision H k p₁ p₂ (h₁.trans h₂.symm) with
  | Sum.inl ⟨heq⟩ => False.elim (hne heq)
  | Sum.inr col => col

/-! ## 2. Self-Contained List Association Helpers (Zero External Dependencies) -/

def UniqueIds {α : Type} (getId : α → Nat) : List α → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, getId y ≠ getId x) ∧ UniqueIds getId xs

def findById {α : Type} (getId : α → Nat) (id : Nat) : List α → Option α
  | [] => none
  | x :: xs => if getId x = id then some x else findById getId id xs

def removeById {α : Type} (getId : α → Nat) (id : Nat) : List α → List α
  | [] => []
  | x :: xs => if getId x = id then xs else x :: removeById getId id xs

def updateById {α : Type} (getId : α → Nat) (id : Nat) (f : α → α) : List α → List α
  | [] => []
  | x :: xs => if getId x = id then f x :: xs else x :: updateById getId id f xs

def sumBy {α : Type} (weight : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => weight x + sumBy weight xs

private theorem findById_some_mem {α : Type} (getId : α → Nat) (id : Nat) :
    ∀ (xs : List α) (x : α), findById getId id xs = some x → x ∈ xs ∧ getId x = id
  | [], _, h => nomatch h
  | y :: ys, x, h => by
    unfold findById at h
    by_cases hy : getId y = id
    · simp only [hy, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨List.Mem.head _, hy⟩
    · simp only [hy, ↓reduceIte] at h
      obtain ⟨hMem, hId⟩ := findById_some_mem getId id ys x h
      exact ⟨List.Mem.tail _ hMem, hId⟩

private theorem findById_of_mem {α : Type} (getId : α → Nat) :
    ∀ (xs : List α), UniqueIds getId xs → ∀ {x : α}, x ∈ xs → findById getId (getId x) xs = some x
  | [], _, _, h => nomatch h
  | y :: ys, ⟨hFresh, hUniq⟩, x, hMem => by
    unfold findById
    cases hMem with
    | head =>
      simp only [↓reduceIte]
    | tail _ hTail =>
      have hNe : getId y ≠ getId x := fun heq => hFresh x hTail heq.symm
      simp only [hNe, ↓reduceIte]
      exact findById_of_mem getId ys hUniq hTail

private theorem uniqueIds_eq_of_id_eq {α : Type} (getId : α → Nat) :
    ∀ (xs : List α), UniqueIds getId xs → ∀ {x y : α}, x ∈ xs → y ∈ xs → getId x = getId y → x = y
  | [], _, _, _, hx, _, _ => nomatch hx
  | z :: zs, ⟨hFresh, hUniq⟩, x, y, hx, hy, hid => by
    cases hx with
    | head =>
      cases hy with
      | head => rfl
      | tail _ hyTail => exact False.elim (hFresh y hyTail hid.symm)
    | tail _ hxTail =>
      cases hy with
      | head => exact False.elim (hFresh x hxTail hid)
      | tail _ hyTail => exact uniqueIds_eq_of_id_eq getId zs hUniq hxTail hyTail hid

private theorem sumBy_removeById {α : Type} (getId : α → Nat) (weight : α → Nat) (id : Nat) :
    ∀ (xs : List α) (x : α), findById getId id xs = some x →
      sumBy weight (removeById getId id xs) + weight x = sumBy weight xs
  | [], _, h => nomatch h
  | y :: ys, x, h => by
    dsimp only [findById] at h
    dsimp only [removeById]
    by_cases hy : getId y = id
    · simp only [hy, ↓reduceIte, Option.some.injEq] at h ⊢
      subst h
      simp only [sumBy]
      omega
    · simp only [hy, ↓reduceIte] at h ⊢
      have ih := sumBy_removeById getId weight id ys x h
      simp only [sumBy]
      omega

private theorem sumBy_updateById {α : Type} (getId : α → Nat) (weight : α → Nat) (id : Nat)
    (f : α → α) (hf : ∀ y, weight (f y) = weight y) :
    ∀ (xs : List α), sumBy weight (updateById getId id f xs) = sumBy weight xs
  | [] => rfl
  | y :: ys => by
    dsimp only [updateById]
    by_cases hy : getId y = id
    · simp only [hy, ↓reduceIte, sumBy, hf y]
    · simp only [hy, ↓reduceIte, sumBy, sumBy_updateById getId weight id f hf ys]

private theorem mem_removeById_mem {α : Type} (getId : α → Nat) (id : Nat) :
    ∀ (xs : List α) {y : α}, y ∈ removeById getId id xs → y ∈ xs
  | [], _, h => nomatch h
  | x :: xs, y, h => by
    unfold removeById at h
    by_cases hx : getId x = id
    · simp only [hx, ↓reduceIte] at h
      exact List.Mem.tail _ h
    · simp only [hx, ↓reduceIte] at h
      cases h with
      | head => exact List.Mem.head _
      | tail _ ht => exact List.Mem.tail _ (mem_removeById_mem getId id xs ht)

private theorem mem_removeById_ne {α : Type} (getId : α → Nat) (id : Nat) :
    ∀ (xs : List α), UniqueIds getId xs → ∀ {y : α}, y ∈ removeById getId id xs → getId y ≠ id
  | [], _, _, h => nomatch h
  | x :: xs, ⟨hFresh, hUniq⟩, y, h => by
    unfold removeById at h
    by_cases hx : getId x = id
    · simp only [hx, ↓reduceIte] at h
      rw [← hx]
      exact hFresh y h
    · simp only [hx, ↓reduceIte] at h
      cases h with
      | head => exact hx
      | tail _ ht => exact mem_removeById_ne getId id xs hUniq ht

private theorem mem_removeById_of_ne {α : Type} (getId : α → Nat) (id : Nat) :
    ∀ (xs : List α) {y : α}, y ∈ xs → getId y ≠ id → y ∈ removeById getId id xs
  | [], _, h, _ => nomatch h
  | x :: xs, y, h, hne => by
    unfold removeById
    by_cases hx : getId x = id
    · simp only [hx, ↓reduceIte]
      cases h with
      | head => exact False.elim (hne hx)
      | tail _ ht => exact ht
    · simp only [hx, ↓reduceIte]
      cases h with
      | head => exact List.Mem.head _
      | tail _ ht => exact List.Mem.tail _ (mem_removeById_of_ne getId id xs ht hne)

private theorem uniqueIds_removeById {α : Type} (getId : α → Nat) (id : Nat) :
    ∀ (xs : List α), UniqueIds getId xs → UniqueIds getId (removeById getId id xs)
  | [], _ => trivial
  | x :: xs, ⟨hFresh, hUniq⟩ => by
    unfold removeById
    by_cases hx : getId x = id
    · simp only [hx, ↓reduceIte]
      exact hUniq
    · simp only [hx, ↓reduceIte]
      refine ⟨fun y hy => hFresh y (mem_removeById_mem getId id xs hy),
        uniqueIds_removeById getId id xs hUniq⟩

private theorem mem_updateById_unique {α : Type} (getId : α → Nat) (id : Nat) (f : α → α) :
    ∀ (xs : List α), UniqueIds getId xs → ∀ {y : α}, y ∈ updateById getId id f xs →
      (∃ x ∈ xs, getId x = id ∧ y = f x) ∨ (y ∈ xs ∧ getId y ≠ id)
  | [], _, _, h => nomatch h
  | x :: xs, ⟨hFresh, hUniq⟩, y, h => by
    unfold updateById at h
    by_cases hx : getId x = id
    · simp only [hx, ↓reduceIte] at h
      cases h with
      | head => exact Or.inl ⟨x, List.Mem.head _, hx, rfl⟩
      | tail _ ht =>
        have hne : getId y ≠ id := by rw [← hx]; exact hFresh y ht
        exact Or.inr ⟨List.Mem.tail _ ht, hne⟩
    · simp only [hx, ↓reduceIte] at h
      cases h with
      | head => exact Or.inr ⟨List.Mem.head _, hx⟩
      | tail _ ht =>
        rcases mem_updateById_unique getId id f xs hUniq ht with ⟨z, hz, hzid, hyz⟩ | ⟨hy, hyne⟩
        · exact Or.inl ⟨z, List.Mem.tail _ hz, hzid, hyz⟩
        · exact Or.inr ⟨List.Mem.tail _ hy, hyne⟩

private theorem mem_updateById_of_find {α : Type} (getId : α → Nat) (id : Nat) (f : α → α) :
    ∀ (xs : List α) {x : α}, findById getId id xs = some x → f x ∈ updateById getId id f xs
  | [], _, h => nomatch h
  | y :: ys, x, h => by
    unfold findById at h
    unfold updateById
    by_cases hy : getId y = id
    · simp only [hy, ↓reduceIte, Option.some.injEq] at h ⊢
      subst h
      exact List.Mem.head _
    · simp only [hy, ↓reduceIte] at h ⊢
      exact List.Mem.tail _ (mem_updateById_of_find getId id f ys h)

private theorem mem_updateById_of_ne {α : Type} (getId : α → Nat) (id : Nat) (f : α → α) :
    ∀ (xs : List α) {y : α}, y ∈ xs → getId y ≠ id → y ∈ updateById getId id f xs
  | [], _, h, _ => nomatch h
  | x :: xs, y, h, hne => by
    unfold updateById
    by_cases hx : getId x = id
    · simp only [hx, ↓reduceIte]
      cases h with
      | head => exact False.elim (hne hx)
      | tail _ ht => exact List.Mem.tail _ ht
    · simp only [hx, ↓reduceIte]
      cases h with
      | head => exact List.Mem.head _
      | tail _ ht => exact List.Mem.tail _ (mem_updateById_of_ne getId id f xs ht hne)

private theorem uniqueIds_updateById {α : Type} (getId : α → Nat) (id : Nat) (f : α → α)
    (hf : ∀ y, getId (f y) = getId y) :
    ∀ (xs : List α), UniqueIds getId xs → UniqueIds getId (updateById getId id f xs)
  | [], _ => trivial
  | x :: xs, ⟨hFresh, hUniq⟩ => by
    unfold updateById
    by_cases hx : getId x = id
    · simp only [hx, ↓reduceIte]
      refine ⟨fun y hy => ?_, hUniq⟩
      rw [hf x]
      exact hFresh y hy
    · simp only [hx, ↓reduceIte]
      refine ⟨fun y hy => ?_, uniqueIds_updateById getId id f hf xs hUniq⟩
      rcases mem_updateById_unique getId id f xs hUniq hy with ⟨z, hz, _, rfl⟩ | ⟨hyMem, _⟩
      · rw [hf z]
        exact hFresh z hz
      · exact hFresh y hyMem

private theorem findById_updateById_self {α : Type} (getId : α → Nat) (id : Nat) (f : α → α)
    (hf : ∀ y, getId (f y) = getId y) :
    ∀ (xs : List α) {x : α}, findById getId id xs = some x →
      findById getId id (updateById getId id f xs) = some (f x)
  | [], _, h => nomatch h
  | y :: ys, x, h => by
    unfold findById at h
    unfold updateById
    by_cases hy : getId y = id
    · simp only [hy, ↓reduceIte, Option.some.injEq] at h ⊢
      subst h
      unfold findById
      simp only [hf, hy, ↓reduceIte]
    · simp only [hy, ↓reduceIte] at h ⊢
      unfold findById
      simp only [hy, ↓reduceIte]
      exact findById_updateById_self getId id f hf ys h

private theorem bind_some {α β : Type} {o : Option α} {f : α → Option β} {b : β}
    (h : o.bind f = some b) : ∃ a, o = some a ∧ f a = some b := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

private theorem ite_some {α : Type} {p : Prop} [Decidable p] {x y : α}
    (h : (if p then some x else none) = some y) : p ∧ x = y := by
  split at h
  · rename_i hp
    injection h with h
    exact ⟨hp, h⟩
  · cases h

/-! ## 3. Budget Interval Packing -/

/-- Half-open budget interval `[lo, lo + len)`. -/
structure Interval where
  lo : Nat
  len : Nat
  deriving DecidableEq, Repr

/-- Exclusive end of an interval. -/
def Interval.hi (i : Interval) : Nat := i.lo + i.len

/-- Two intervals share no budget unit. -/
def Interval.Disjoint (a b : Interval) : Prop := a.hi ≤ b.lo ∨ b.hi ≤ a.lo

instance (a b : Interval) : Decidable (Interval.Disjoint a b) :=
  inferInstanceAs (Decidable (a.hi ≤ b.lo ∨ b.hi ≤ a.lo))

theorem Interval.disjoint_symm {a b : Interval} (h : a.Disjoint b) : b.Disjoint a := h.symm

/-- Every pair of list entries is disjoint. -/
def PairwiseDisjoint : List Interval → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, Interval.Disjoint x y) ∧ PairwiseDisjoint xs

/-- Total budget covered by a list of intervals. -/
def totalLen (xs : List Interval) : Nat := sumBy (fun i => i.len) xs

/-- `Σ_{n < B} f n`. -/
def rangeSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => rangeSum f n + f n

/-- Indicator of budget unit `n` inside interval `i`. -/
def cover (i : Interval) (n : Nat) : Nat := if i.lo ≤ n then (if n < i.hi then 1 else 0) else 0

private theorem rangeSum_cover (i : Interval) :
    ∀ B, rangeSum (cover i) B = min B i.hi - i.lo
  | 0 => by simp [rangeSum]
  | B + 1 => by
    rw [rangeSum, rangeSum_cover i B]
    unfold cover
    rw [Nat.min_def, Nat.min_def]
    repeat' split
    all_goals omega

private theorem rangeSum_add (f g : Nat → Nat) :
    ∀ B, rangeSum (fun n => f n + g n) B = rangeSum f B + rangeSum g B
  | 0 => rfl
  | B + 1 => by
    simp only [rangeSum, rangeSum_add f g B]
    omega

private theorem rangeSum_zero : ∀ B, rangeSum (fun _ => 0) B = 0
  | 0 => rfl
  | B + 1 => by simp only [rangeSum, rangeSum_zero B]

private theorem rangeSum_le_of_le_one (f : Nat → Nat) (hf : ∀ n, f n ≤ 1) :
    ∀ B, rangeSum f B ≤ B
  | 0 => Nat.le_refl 0
  | B + 1 => by
    have ih := rangeSum_le_of_le_one f hf B
    have h1 := hf B
    simp only [rangeSum]
    omega

private theorem rangeSum_sumBy_cover (B : Nat) :
    ∀ xs : List Interval,
      rangeSum (fun n => sumBy (fun i => cover i n) xs) B = sumBy (fun i => rangeSum (cover i) B) xs
  | [] => rangeSum_zero B
  | x :: xs => by
    have h := rangeSum_add (cover x) (fun n => sumBy (fun i => cover i n) xs) B
    simp only [sumBy]
    rw [h, rangeSum_sumBy_cover B xs]

private theorem sumBy_cover_zero (n : Nat) :
    ∀ xs : List Interval, (∀ y ∈ xs, cover y n = 0) → sumBy (fun i => cover i n) xs = 0
  | [], _ => rfl
  | x :: xs, h => by
    simp only [sumBy]
    rw [h x (List.Mem.head _), sumBy_cover_zero n xs (fun y hy => h y (List.Mem.tail _ hy))]

private theorem sumBy_cover_le_one (n : Nat) :
    ∀ xs : List Interval, PairwiseDisjoint xs → sumBy (fun i => cover i n) xs ≤ 1
  | [], _ => Nat.zero_le _
  | x :: xs, ⟨hFresh, hRest⟩ => by
    simp only [sumBy]
    have ih := sumBy_cover_le_one n xs hRest
    by_cases h1 : x.lo ≤ n
    · by_cases h2 : n < x.hi
      · have hz : sumBy (fun i => cover i n) xs = 0 := by
          refine sumBy_cover_zero n xs (fun y hy => ?_)
          have hd := hFresh y hy
          unfold Interval.Disjoint Interval.hi at hd
          unfold Interval.hi at h2
          show (if y.lo ≤ n then (if n < y.hi then 1 else 0) else 0) = 0
          by_cases g1 : y.lo ≤ n
          · rw [ite_eq_left g1, ite_eq_right (fun g2 => by unfold Interval.hi at g2; omega)]
          · rw [ite_eq_right g1]
        have hc : cover x n = 1 := by
          show (if x.lo ≤ n then (if n < x.hi then 1 else 0) else 0) = 1
          rw [ite_eq_left h1, ite_eq_left h2]
        omega
      · have hc : cover x n = 0 := by
          show (if x.lo ≤ n then (if n < x.hi then 1 else 0) else 0) = 0
          rw [ite_eq_left h1, ite_eq_right h2]
        omega
    · have hc : cover x n = 0 := by
        show (if x.lo ≤ n then (if n < x.hi then 1 else 0) else 0) = 0
        rw [ite_eq_right h1]
      omega

private theorem sumBy_rangeSum_cover_eq (B : Nat) :
    ∀ xs : List Interval, (∀ i ∈ xs, i.hi ≤ B) → sumBy (fun i => rangeSum (cover i) B) xs = totalLen xs
  | [], _ => rfl
  | x :: xs, h => by
    have hx := h x (List.Mem.head _)
    have ih := sumBy_rangeSum_cover_eq B xs (fun i hi => h i (List.Mem.tail _ hi))
    unfold totalLen at ih ⊢
    simp only [sumBy]
    rw [ih, rangeSum_cover x B]
    unfold Interval.hi at hx ⊢
    rw [Nat.min_def]
    split <;> omega

/-- **Budget partitions cannot overcommit (`disjoint_budget_intervals_prevent_cross_payee_overcommit`)**:
    any family of pairwise disjoint budget intervals inside `[0, B)` (sibling allowances and
    sub-tabs of one escrow, however many a stateless signer issues) has total length at most `B`. -/
theorem disjoint_budget_intervals_prevent_cross_payee_overcommit
    (B : Nat) (xs : List Interval)
    (hDisj : PairwiseDisjoint xs) (hIn : ∀ i ∈ xs, i.hi ≤ B) :
    totalLen xs ≤ B := by
  rw [← sumBy_rangeSum_cover_eq B xs hIn, ← rangeSum_sumBy_cover B xs]
  exact rangeSum_le_of_le_one _ (fun n => sumBy_cover_le_one n xs hDisj) B

/-! ## 4. Neutral Escrow Transition System -/

/-- Minimum claim grace and minimum post-initiation challenge window (`MIN_CLAIM_GRACE_ERAS`). -/
def minClaimGrace : Nat := 1

/-- An allowance occupying `[offset, offset + cap)` of the escrow budget. -/
structure AllowanceSpec (D : Type) where
  id : Nat
  payee : Nat
  worker : Nat
  unitPrice : Nat
  maxTicks : Nat
  eraTtl : Nat
  claimGrace : Nat
  offset : Nat
  payRoot : D
  deriving DecidableEq, Repr

/-- Exact budget cap (`unitPrice * maxTicks`). -/
def AllowanceSpec.cap {D : Type} (a : AllowanceSpec D) : Nat :=
  a.unitPrice * a.maxTicks

/-- `eraTtl + claimGrace`: no reclaim can be initiated at or before this era. -/
def AllowanceSpec.claimDeadline {D : Type} (a : AllowanceSpec D) : Nat :=
  a.eraTtl + a.claimGrace

/-- Open allowance with its highest settled voucher and pending reclaim initiation. -/
structure ActiveAllowance (D : Type) where
  spec : AllowanceSpec D
  highestClaimedTick : Nat
  highestClaimedPreimage : D
  reclaimInit : Option Nat
  deriving DecidableEq, Repr

/-- Reason an allowance was closed. -/
inductive CloseReason where
  | cooperativePayeeSigned
  | expiredReclaim
  deriving DecidableEq, Repr

/-- Final settlement record of an allowance. -/
structure ClosedAllowance (D : Type) where
  spec : AllowanceSpec D
  finalTick : Nat
  payout : Nat
  slackReclaimed : Nat
  reason : CloseReason
  deriving DecidableEq, Repr

/-- A sub-tab occupying `[offset, offset + budget)`; its child escrow is a separate `TabState`. -/
structure SubTabSpec where
  id : Nat
  offset : Nat
  budget : Nat
  eraExpiry : Nat
  claimGrace : Nat
  deriving DecidableEq, Repr

/-- A sub-tab returned to its parent: `childPaid` went to payees, `refunded` back to the parent. -/
structure ClosedSubTab where
  spec : SubTabSpec
  childPaid : Nat
  refunded : Nat
  deriving DecidableEq, Repr

/-- Full escrow state. -/
structure TabState (D : Type) where
  totalBudget : Nat
  eraExpiry : Nat
  era : Nat
  settledSpent : Nat
  released : Nat
  registry : List Interval
  active : List (ActiveAllowance D)
  closed : List (ClosedAllowance D)
  subTabs : List SubTabSpec
  closedSubTabs : List ClosedSubTab
  nextId : Nat
  deriving DecidableEq, Repr

/-- Empty escrow holding `totalBudget` until `eraExpiry`, clock at era `0`. -/
def TabState.init {D : Type} (totalBudget eraExpiry : Nat) : TabState D :=
  { totalBudget := totalBudget
    eraExpiry := eraExpiry
    era := 0
    settledSpent := 0
    released := 0
    registry := []
    active := []
    closed := []
    subTabs := []
    closedSubTabs := []
    nextId := 0 }

/-- Budget held by open allowances and open sub-tabs. -/
def lockedBudget {D : Type} (st : TabState D) : Nat :=
  sumBy (fun a => a.spec.cap) st.active + sumBy (fun s => s.budget) st.subTabs

/-- Total paid to payees: closed allowance payouts plus payouts inside closed sub-tabs. -/
def totalPayeePayouts {D : Type} (st : TabState D) : Nat :=
  sumBy (fun c => c.payout) st.closed + sumBy (fun c => c.childPaid) st.closedSubTabs

/-- Record a verified voucher. -/
def setClaim {D : Type} (tick : Nat) (pre : D) (x : ActiveAllowance D) : ActiveAllowance D :=
  { x with highestClaimedTick := tick, highestClaimedPreimage := pre }

/-- Record a reclaim initiation at era `e`. -/
def setReclaim {D : Type} (e : Nat) (x : ActiveAllowance D) : ActiveAllowance D :=
  { x with reclaimInit := some e }

/-- Close open allowance `a` at `ft` ticks: pay `ft * unitPrice`, release the slack. -/
abbrev TabState.closeWith {D : Type} (st : TabState D) (a : ActiveAllowance D) (ft : Nat)
    (reason : CloseReason) : TabState D :=
  { st with
    settledSpent := st.settledSpent + ft * a.spec.unitPrice
    released := st.released + (a.spec.cap - ft * a.spec.unitPrice)
    active := removeById (fun x => x.spec.id) a.spec.id st.active
    closed :=
      { spec := a.spec, finalTick := ft, payout := ft * a.spec.unitPrice,
        slackReclaimed := a.spec.cap - ft * a.spec.unitPrice, reason := reason } :: st.closed }

/-- Escrow transitions. Only `advanceEra` reads a caller-supplied era (the consensus clock). -/
inductive TabAction (D Sig : Type) where
  | advanceEra (newEra : Nat)
  | register (payee worker unitPrice maxTicks eraTtl claimGrace offset : Nat) (payRoot : D)
  | grantSubTab (offset budget eraExpiry claimGrace : Nat)
  | payeeClaimVoucher (aid tick : Nat) (preimage : D)
  | cooperativeClose (aid finalTick : Nat) (finalPreimage : D) (payeeSig : Sig)
  | initiateReclaim (aid : Nat)
  | finalizeReclaim (aid : Nat)
  | reclaimSubTab (sid childPaid : Nat)
  deriving DecidableEq, Repr

/-- Deterministic escrow step. `payeeSigVerify payee aid finalTick finalPreimage sig`
    authenticates the bound payee's signature on a cooperative close. -/
def tabStep {D Sig : Type} [DecidableEq D]
    (H : D → D)
    (payeeSigVerify : Nat → Nat → Nat → D → Sig → Bool)
    (st : TabState D) : TabAction D Sig → Option (TabState D)
  | .advanceEra e => if st.era ≤ e then some { st with era := e } else none
  | .register payee worker unitPrice maxTicks eraTtl claimGrace offset payRoot =>
    if st.era ≤ eraTtl ∧ eraTtl ≤ st.eraExpiry ∧ minClaimGrace ≤ claimGrace ∧
        offset + unitPrice * maxTicks ≤ st.totalBudget ∧
        (∀ r ∈ st.registry, Interval.Disjoint r ⟨offset, unitPrice * maxTicks⟩) then
      some
        { st with
          registry := ⟨offset, unitPrice * maxTicks⟩ :: st.registry
          active :=
            { spec := { id := st.nextId, payee := payee, worker := worker, unitPrice := unitPrice,
                        maxTicks := maxTicks, eraTtl := eraTtl, claimGrace := claimGrace,
                        offset := offset, payRoot := payRoot }
              highestClaimedTick := 0
              highestClaimedPreimage := payRoot
              reclaimInit := none } :: st.active
          nextId := st.nextId + 1 }
    else
      none
  | .grantSubTab offset budget eraExpiry claimGrace =>
    if st.era ≤ eraExpiry ∧ eraExpiry ≤ st.eraExpiry ∧ minClaimGrace ≤ claimGrace ∧
        offset + budget ≤ st.totalBudget ∧
        (∀ r ∈ st.registry, Interval.Disjoint r ⟨offset, budget⟩) then
      some
        { st with
          registry := ⟨offset, budget⟩ :: st.registry
          subTabs :=
            { id := st.nextId, offset := offset, budget := budget, eraExpiry := eraExpiry,
              claimGrace := claimGrace } :: st.subTabs
          nextId := st.nextId + 1 }
    else
      none
  | .payeeClaimVoucher aid tick preimage =>
    (findById (fun a => a.spec.id) aid st.active).bind fun a =>
      if tick ≤ a.spec.maxTicks ∧ iterHash H tick preimage = a.spec.payRoot then
        some
          (if a.highestClaimedTick < tick then
            { st with active := updateById (fun x => x.spec.id) aid (setClaim tick preimage) st.active }
          else st)
      else
        none
  | .cooperativeClose aid finalTick finalPreimage payeeSig =>
    (findById (fun a => a.spec.id) aid st.active).bind fun a =>
      if a.highestClaimedTick ≤ finalTick ∧ finalTick ≤ a.spec.maxTicks ∧
          iterHash H finalTick finalPreimage = a.spec.payRoot ∧
          payeeSigVerify a.spec.payee aid finalTick finalPreimage payeeSig = true then
        some (st.closeWith a finalTick .cooperativePayeeSigned)
      else
        none
  | .initiateReclaim aid =>
    (findById (fun a => a.spec.id) aid st.active).bind fun a =>
      if a.spec.claimDeadline < st.era ∧ a.reclaimInit = none then
        some { st with active := updateById (fun x => x.spec.id) aid (setReclaim st.era) st.active }
      else
        none
  | .finalizeReclaim aid =>
    (findById (fun a => a.spec.id) aid st.active).bind fun a =>
      a.reclaimInit.bind fun e0 =>
        if a.spec.claimDeadline < st.era ∧ e0 + minClaimGrace ≤ st.era then
          some (st.closeWith a a.highestClaimedTick .expiredReclaim)
        else
          none
  | .reclaimSubTab sid childPaid =>
    (findById (fun s => s.id) sid st.subTabs).bind fun s =>
      if s.eraExpiry + s.claimGrace < st.era ∧ childPaid ≤ s.budget then
        some
          { st with
            settledSpent := st.settledSpent + childPaid
            released := st.released + (s.budget - childPaid)
            subTabs := removeById (fun x => x.id) sid st.subTabs
            closedSubTabs := { spec := s, childPaid := childPaid, refunded := s.budget - childPaid } ::
              st.closedSubTabs }
      else
        none

/-- Execute a finite trace. -/
def runTrace {D Sig : Type} [DecidableEq D]
    (H : D → D)
    (payeeSigVerify : Nat → Nat → Nat → D → Sig → Bool) :
    TabState D → List (TabAction D Sig) → Option (TabState D)
  | st, [] => some st
  | st, act :: rest =>
    match tabStep H payeeSigVerify st act with
    | none => none
    | some st' => runTrace H payeeSigVerify st' rest

/-! ## 5. Conservation Invariant -/

/-- Well-formedness of an open allowance relative to the escrow's clock and counters. -/
def ActiveWf {D : Type} (H : D → D) (st : TabState D) (a : ActiveAllowance D) : Prop :=
  a.highestClaimedTick ≤ a.spec.maxTicks ∧
  iterHash H a.highestClaimedTick a.highestClaimedPreimage = a.spec.payRoot ∧
  a.spec.eraTtl ≤ st.eraExpiry ∧
  a.spec.id < st.nextId ∧
  ∀ e, a.reclaimInit = some e → a.spec.claimDeadline < e ∧ e ≤ st.era

/-- Invariant preserved by every escrow transition. -/
structure TabInvariant {D : Type} (H : D → D) (st : TabState D) : Prop where
  packed : PairwiseDisjoint st.registry
  inRange : ∀ r ∈ st.registry, r.hi ≤ st.totalBudget
  ledgerEq : st.settledSpent + st.released + lockedBudget st = totalLen st.registry
  settledEqPayouts : st.settledSpent = totalPayeePayouts st
  activeWf : ∀ a ∈ st.active, ActiveWf H st a
  closedWf : ∀ c ∈ st.closed,
    c.finalTick ≤ c.spec.maxTicks ∧
    c.payout = c.finalTick * c.spec.unitPrice ∧
    c.payout + c.slackReclaimed = c.spec.cap ∧
    c.spec.id < st.nextId
  subWf : ∀ s ∈ st.subTabs, s.id < st.nextId
  closedSubWf : ∀ c ∈ st.closedSubTabs, c.childPaid + c.refunded = c.spec.budget
  activeUnique : UniqueIds (fun a => a.spec.id) st.active
  closedUnique : UniqueIds (fun c => c.spec.id) st.closed
  disjointIds : ∀ a ∈ st.active, ∀ c ∈ st.closed, a.spec.id ≠ c.spec.id
  subUnique : UniqueIds (fun s => s.id) st.subTabs

theorem tab_init_invariant {D : Type} (H : D → D) (totalBudget eraExpiry : Nat) :
    TabInvariant H (TabState.init (D := D) totalBudget eraExpiry) where
  packed := trivial
  inRange := fun _ h => nomatch h
  ledgerEq := rfl
  settledEqPayouts := rfl
  activeWf := fun _ h => nomatch h
  closedWf := fun _ h => nomatch h
  subWf := fun _ h => nomatch h
  closedSubWf := fun _ h => nomatch h
  activeUnique := trivial
  closedUnique := trivial
  disjointIds := fun _ h => nomatch h
  subUnique := trivial

private theorem mul_le_cap {D : Type} (s : AllowanceSpec D) {k : Nat} (hk : k ≤ s.maxTicks) :
    k * s.unitPrice ≤ s.cap := by
  unfold AllowanceSpec.cap
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_left s.unitPrice hk

private theorem closeWith_preserves {D : Type} (H : D → D) {st : TabState D}
    {a : ActiveAllowance D} {ft : Nat} (reason : CloseReason)
    (hInv : TabInvariant H st)
    (hFind : findById (fun x => x.spec.id) a.spec.id st.active = some a)
    (hft : ft ≤ a.spec.maxTicks) :
    TabInvariant H (st.closeWith a ft reason) := by
  obtain ⟨hMem, _⟩ := findById_some_mem (fun x => x.spec.id) a.spec.id st.active a hFind
  have hSumRem : sumBy (fun x => x.spec.cap) (removeById (fun x => x.spec.id) a.spec.id st.active) +
      a.spec.cap = sumBy (fun x => x.spec.cap) st.active :=
    sumBy_removeById (fun x => x.spec.id) (fun x => x.spec.cap) a.spec.id st.active a hFind
  have hPay : ft * a.spec.unitPrice ≤ a.spec.cap := mul_le_cap a.spec hft
  have hLedger := hInv.ledgerEq
  have hSettled := hInv.settledEqPayouts
  unfold lockedBudget at hLedger
  unfold totalPayeePayouts at hSettled
  refine
    { packed := hInv.packed
      inRange := hInv.inRange
      ledgerEq := ?_
      settledEqPayouts := ?_
      activeWf := fun b hb => hInv.activeWf b (mem_removeById_mem (fun x => x.spec.id) a.spec.id st.active hb)
      closedWf := ?_
      subWf := hInv.subWf
      closedSubWf := hInv.closedSubWf
      activeUnique := uniqueIds_removeById (fun x => x.spec.id) a.spec.id st.active hInv.activeUnique
      closedUnique := ⟨fun c hc => (hInv.disjointIds a hMem c hc).symm, hInv.closedUnique⟩
      disjointIds := ?_
      subUnique := hInv.subUnique }
  · unfold lockedBudget
    dsimp only [TabState.closeWith]
    omega
  · unfold totalPayeePayouts
    dsimp only [TabState.closeWith, sumBy]
    omega
  · intro c hc
    cases hc with
    | head =>
      obtain ⟨_, _, _, hLt, _⟩ := hInv.activeWf a hMem
      exact ⟨hft, rfl, by dsimp only; omega, hLt⟩
    | tail _ ht => exact hInv.closedWf c ht
  · intro b hb c hc
    cases hc with
    | head => exact mem_removeById_ne (fun x => x.spec.id) a.spec.id st.active hInv.activeUnique hb
    | tail _ ht =>
      exact hInv.disjointIds b (mem_removeById_mem (fun x => x.spec.id) a.spec.id st.active hb) c ht

private theorem update_preserves {D : Type} (H : D → D) {st : TabState D}
    {aid : Nat} {a : ActiveAllowance D} (f : ActiveAllowance D → ActiveAllowance D)
    (hf : ∀ x, (f x).spec = x.spec)
    (hInv : TabInvariant H st)
    (hFind : findById (fun x => x.spec.id) aid st.active = some a)
    (hfa : ActiveWf H st (f a)) :
    TabInvariant H { st with active := updateById (fun x => x.spec.id) aid f st.active } := by
  obtain ⟨hMem, hIdEq⟩ := findById_some_mem (fun x => x.spec.id) aid st.active a hFind
  have hIdf : ∀ y, (f y).spec.id = y.spec.id := fun y => by rw [hf y]
  have hLockEq : sumBy (fun x => x.spec.cap) (updateById (fun x => x.spec.id) aid f st.active) =
      sumBy (fun x => x.spec.cap) st.active :=
    sumBy_updateById (fun x => x.spec.id) (fun x => x.spec.cap) aid f (fun y => by rw [hf y]) st.active
  refine
    { packed := hInv.packed
      inRange := hInv.inRange
      ledgerEq := ?_
      settledEqPayouts := hInv.settledEqPayouts
      activeWf := ?_
      closedWf := hInv.closedWf
      subWf := hInv.subWf
      closedSubWf := hInv.closedSubWf
      activeUnique := uniqueIds_updateById (fun x => x.spec.id) aid f hIdf st.active hInv.activeUnique
      closedUnique := hInv.closedUnique
      disjointIds := ?_
      subUnique := hInv.subUnique }
  · have h := hInv.ledgerEq
    unfold lockedBudget at h ⊢
    dsimp only
    rw [hLockEq]
    exact h
  · intro b hb
    rcases mem_updateById_unique (fun x => x.spec.id) aid f st.active hInv.activeUnique hb with
      ⟨x, hx, hxid, rfl⟩ | ⟨hbMem, _⟩
    · have hxa : x = a :=
        uniqueIds_eq_of_id_eq (fun z => z.spec.id) st.active hInv.activeUnique hx hMem (hxid.trans hIdEq.symm)
      subst hxa
      exact hfa
    · exact hInv.activeWf b hbMem
  · intro b hb c hc
    rcases mem_updateById_unique (fun x => x.spec.id) aid f st.active hInv.activeUnique hb with
      ⟨x, hx, _, rfl⟩ | ⟨hbMem, _⟩
    · rw [hIdf x]
      exact hInv.disjointIds x hx c hc
    · exact hInv.disjointIds b hbMem c hc

/-- Every accepted escrow transition preserves `TabInvariant`. -/
theorem tab_step_preserves_invariant {D Sig : Type} [DecidableEq D]
    (H : D → D) (payeeSigVerify : Nat → Nat → Nat → D → Sig → Bool)
    {st st' : TabState D} {act : TabAction D Sig}
    (hInv : TabInvariant H st)
    (hStep : tabStep H payeeSigVerify st act = some st') :
    TabInvariant H st' := by
  cases act with
  | advanceEra e =>
    obtain ⟨hle, rfl⟩ := ite_some hStep
    refine
      { packed := hInv.packed, inRange := hInv.inRange, ledgerEq := hInv.ledgerEq
        settledEqPayouts := hInv.settledEqPayouts, activeWf := ?_, closedWf := hInv.closedWf
        subWf := hInv.subWf, closedSubWf := hInv.closedSubWf, activeUnique := hInv.activeUnique
        closedUnique := hInv.closedUnique, disjointIds := hInv.disjointIds
        subUnique := hInv.subUnique }
    intro a ha
    obtain ⟨h1, h2, h3, h4, h5⟩ := hInv.activeWf a ha
    exact ⟨h1, h2, h3, h4, fun e0 he => ⟨(h5 e0 he).1, Nat.le_trans (h5 e0 he).2 hle⟩⟩
  | register payee worker unitPrice maxTicks eraTtl claimGrace offset payRoot =>
    obtain ⟨hCond, rfl⟩ := ite_some hStep
    obtain ⟨_, hTtl, _, hFit, hFree⟩ := hCond
    refine
      { packed := ⟨fun y hy => Interval.disjoint_symm (hFree y hy), hInv.packed⟩
        inRange := ?_
        ledgerEq := ?_
        settledEqPayouts := hInv.settledEqPayouts
        activeWf := ?_
        closedWf := ?_
        subWf := fun s hs => Nat.lt_succ_of_lt (hInv.subWf s hs)
        closedSubWf := hInv.closedSubWf
        activeUnique := ⟨fun y hy => ?_, hInv.activeUnique⟩
        closedUnique := hInv.closedUnique
        disjointIds := ?_
        subUnique := hInv.subUnique }
    · intro r hr
      cases hr with
      | head => exact hFit
      | tail _ ht => exact hInv.inRange r ht
    · have h := hInv.ledgerEq
      unfold lockedBudget totalLen at h ⊢
      dsimp only [sumBy, AllowanceSpec.cap] at h ⊢
      omega
    · intro a ha
      cases ha with
      | head => exact ⟨Nat.zero_le _, rfl, hTtl, Nat.lt_succ_self _, fun e h => nomatch h⟩
      | tail _ ht =>
        obtain ⟨h1, h2, h3, h4, h5⟩ := hInv.activeWf a ht
        exact ⟨h1, h2, h3, Nat.lt_succ_of_lt h4, h5⟩
    · intro c hc
      obtain ⟨h1, h2, h3, h4⟩ := hInv.closedWf c hc
      exact ⟨h1, h2, h3, Nat.lt_succ_of_lt h4⟩
    · have hlt := (hInv.activeWf y hy).2.2.2.1
      dsimp only
      omega
    · intro a ha c hc
      cases ha with
      | head =>
        have hlt := (hInv.closedWf c hc).2.2.2
        dsimp only
        omega
      | tail _ ht => exact hInv.disjointIds a ht c hc
  | grantSubTab offset budget eraExpiry claimGrace =>
    obtain ⟨hCond, rfl⟩ := ite_some hStep
    obtain ⟨_, _, _, hFit, hFree⟩ := hCond
    refine
      { packed := ⟨fun y hy => Interval.disjoint_symm (hFree y hy), hInv.packed⟩
        inRange := ?_
        ledgerEq := ?_
        settledEqPayouts := hInv.settledEqPayouts
        activeWf := ?_
        closedWf := ?_
        subWf := ?_
        closedSubWf := hInv.closedSubWf
        activeUnique := hInv.activeUnique
        closedUnique := hInv.closedUnique
        disjointIds := hInv.disjointIds
        subUnique := ⟨fun y hy => ?_, hInv.subUnique⟩ }
    · intro r hr
      cases hr with
      | head => exact hFit
      | tail _ ht => exact hInv.inRange r ht
    · have h := hInv.ledgerEq
      unfold lockedBudget totalLen at h ⊢
      dsimp only [sumBy] at h ⊢
      omega
    · intro a ha
      obtain ⟨h1, h2, h3, h4, h5⟩ := hInv.activeWf a ha
      exact ⟨h1, h2, h3, Nat.lt_succ_of_lt h4, h5⟩
    · intro c hc
      obtain ⟨h1, h2, h3, h4⟩ := hInv.closedWf c hc
      exact ⟨h1, h2, h3, Nat.lt_succ_of_lt h4⟩
    · intro s hs
      cases hs with
      | head => exact Nat.lt_succ_self _
      | tail _ ht => exact Nat.lt_succ_of_lt (hInv.subWf s ht)
    · have hlt := hInv.subWf y hy
      dsimp only
      omega
  | payeeClaimVoucher aid tick preimage =>
    obtain ⟨a, hFind, h2⟩ := bind_some hStep
    obtain ⟨hCond, rfl⟩ := ite_some h2
    obtain ⟨hMem, _⟩ := findById_some_mem (fun x => x.spec.id) aid st.active a hFind
    split
    · obtain ⟨_, _, h3, h4, h5⟩ := hInv.activeWf a hMem
      exact update_preserves H (setClaim tick preimage) (fun _ => rfl) hInv hFind
        ⟨hCond.1, hCond.2, h3, h4, h5⟩
    · exact hInv
  | cooperativeClose aid finalTick finalPreimage payeeSig =>
    obtain ⟨a, hFind, h2⟩ := bind_some hStep
    obtain ⟨hCond, rfl⟩ := ite_some h2
    obtain ⟨_, hIdEq⟩ := findById_some_mem (fun x => x.spec.id) aid st.active a hFind
    rw [← hIdEq] at hFind
    exact closeWith_preserves H _ hInv hFind hCond.2.1
  | initiateReclaim aid =>
    obtain ⟨a, hFind, h2⟩ := bind_some hStep
    obtain ⟨hCond, rfl⟩ := ite_some h2
    obtain ⟨hMem, _⟩ := findById_some_mem (fun x => x.spec.id) aid st.active a hFind
    obtain ⟨h1, h2, h3, h4, _⟩ := hInv.activeWf a hMem
    refine update_preserves H (setReclaim st.era) (fun _ => rfl) hInv hFind
      ⟨h1, h2, h3, h4, fun e he => ?_⟩
    injection he with he
    subst he
    exact ⟨hCond.1, Nat.le_refl _⟩
  | finalizeReclaim aid =>
    obtain ⟨a, hFind, h2⟩ := bind_some hStep
    obtain ⟨e0, _, h3⟩ := bind_some h2
    obtain ⟨_, rfl⟩ := ite_some h3
    obtain ⟨hMem, hIdEq⟩ := findById_some_mem (fun x => x.spec.id) aid st.active a hFind
    rw [← hIdEq] at hFind
    exact closeWith_preserves H _ hInv hFind (hInv.activeWf a hMem).1
  | reclaimSubTab sid childPaid =>
    obtain ⟨s, hFind, h2⟩ := bind_some hStep
    obtain ⟨hCond, rfl⟩ := ite_some h2
    have hSumRem : sumBy (fun x => x.budget) (removeById (fun x => x.id) sid st.subTabs) + s.budget =
        sumBy (fun x => x.budget) st.subTabs :=
      sumBy_removeById (fun x => x.id) (fun x => x.budget) sid st.subTabs s hFind
    have hLedger := hInv.ledgerEq
    have hSettled := hInv.settledEqPayouts
    unfold lockedBudget at hLedger
    unfold totalPayeePayouts at hSettled
    refine
      { packed := hInv.packed, inRange := hInv.inRange, ledgerEq := ?_
        settledEqPayouts := ?_, activeWf := hInv.activeWf, closedWf := hInv.closedWf
        subWf := fun x hx => hInv.subWf x (mem_removeById_mem (fun x => x.id) sid st.subTabs hx)
        closedSubWf := ?_
        activeUnique := hInv.activeUnique, closedUnique := hInv.closedUnique
        disjointIds := hInv.disjointIds
        subUnique := uniqueIds_removeById (fun x => x.id) sid st.subTabs hInv.subUnique }
    · unfold lockedBudget
      dsimp only
      have := hCond.2
      omega
    · unfold totalPayeePayouts
      dsimp only [sumBy]
      omega
    · intro c hc
      cases hc with
      | head =>
        have := hCond.2
        dsimp only
        omega
      | tail _ ht => exact hInv.closedSubWf c ht

/-- Frame facts of every step: budget and expiry fixed, clock monotone, closed records kept. -/
theorem tab_step_frame {D Sig : Type} [DecidableEq D]
    (H : D → D) (payeeSigVerify : Nat → Nat → Nat → D → Sig → Bool)
    {st st' : TabState D} {act : TabAction D Sig}
    (hStep : tabStep H payeeSigVerify st act = some st') :
    st'.totalBudget = st.totalBudget ∧ st'.eraExpiry = st.eraExpiry ∧ st.era ≤ st'.era ∧
    ∀ c ∈ st.closed, c ∈ st'.closed := by
  cases act with
  | advanceEra e =>
    obtain ⟨hle, rfl⟩ := ite_some hStep
    exact ⟨rfl, rfl, hle, fun _ hc => hc⟩
  | register =>
    obtain ⟨_, rfl⟩ := ite_some hStep
    exact ⟨rfl, rfl, Nat.le_refl _, fun _ hc => hc⟩
  | grantSubTab =>
    obtain ⟨_, rfl⟩ := ite_some hStep
    exact ⟨rfl, rfl, Nat.le_refl _, fun _ hc => hc⟩
  | payeeClaimVoucher aid tick preimage =>
    obtain ⟨a, _, h2⟩ := bind_some hStep
    obtain ⟨_, rfl⟩ := ite_some h2
    split
    · exact ⟨rfl, rfl, Nat.le_refl _, fun _ hc => hc⟩
    · exact ⟨rfl, rfl, Nat.le_refl _, fun _ hc => hc⟩
  | cooperativeClose =>
    obtain ⟨a, _, h2⟩ := bind_some hStep
    obtain ⟨_, rfl⟩ := ite_some h2
    exact ⟨rfl, rfl, Nat.le_refl _, fun _ hc => List.Mem.tail _ hc⟩
  | initiateReclaim =>
    obtain ⟨a, _, h2⟩ := bind_some hStep
    obtain ⟨_, rfl⟩ := ite_some h2
    exact ⟨rfl, rfl, Nat.le_refl _, fun _ hc => hc⟩
  | finalizeReclaim =>
    obtain ⟨a, _, h2⟩ := bind_some hStep
    obtain ⟨_, _, h3⟩ := bind_some h2
    obtain ⟨_, rfl⟩ := ite_some h3
    exact ⟨rfl, rfl, Nat.le_refl _, fun _ hc => List.Mem.tail _ hc⟩
  | reclaimSubTab =>
    obtain ⟨s, _, h2⟩ := bind_some hStep
    obtain ⟨_, rfl⟩ := ite_some h2
    exact ⟨rfl, rfl, Nat.le_refl _, fun _ hc => hc⟩

theorem tab_trace_preserves_invariant {D Sig : Type} [DecidableEq D]
    (H : D → D) (payeeSigVerify : Nat → Nat → Nat → D → Sig → Bool)
    {st st' : TabState D} (acts : List (TabAction D Sig))
    (hInv : TabInvariant H st)
    (hRun : runTrace H payeeSigVerify st acts = some st') :
    TabInvariant H st' ∧ st'.totalBudget = st.totalBudget ∧ st'.eraExpiry = st.eraExpiry ∧
      st.era ≤ st'.era := by
  induction acts generalizing st with
  | nil =>
    unfold runTrace at hRun
    injection hRun with hEq
    subst hEq
    exact ⟨hInv, rfl, rfl, Nat.le_refl _⟩
  | cons act rest ih =>
    unfold runTrace at hRun
    cases hStep : tabStep H payeeSigVerify st act with
    | none => rw [hStep] at hRun; cases hRun
    | some stMid =>
      rw [hStep] at hRun
      obtain ⟨hTB, hEE, hEra, _⟩ := tab_step_frame H payeeSigVerify hStep
      obtain ⟨hInvEnd, hTB', hEE', hEra'⟩ :=
        ih (tab_step_preserves_invariant H payeeSigVerify hInv hStep) hRun
      exact ⟨hInvEnd, hTB'.trans hTB, hEE'.trans hEE, Nat.le_trans hEra hEra'⟩

/-- **Spend Conservation (`tab_conservation_invariant`)**: across ANY finite trace from
    `TabState.init totalBudget eraExpiry`, payee payouts plus released slack plus locked budget
    never exceed `totalBudget`, and settled spend equals payouts including sub-tab payouts. -/
theorem tab_conservation_invariant {D Sig : Type} [DecidableEq D]
    (H : D → D) (payeeSigVerify : Nat → Nat → Nat → D → Sig → Bool)
    (totalBudget eraExpiry : Nat) (acts : List (TabAction D Sig)) (st : TabState D)
    (hRun : runTrace H payeeSigVerify (TabState.init totalBudget eraExpiry) acts = some st) :
    TabInvariant H st ∧
    st.settledSpent + st.released + lockedBudget st ≤ totalBudget ∧
    totalPayeePayouts st + st.released + lockedBudget st ≤ totalBudget := by
  obtain ⟨hInv, hTB, _, _⟩ :=
    tab_trace_preserves_invariant H payeeSigVerify acts (tab_init_invariant H totalBudget eraExpiry) hRun
  have hPack := disjoint_budget_intervals_prevent_cross_payee_overcommit st.totalBudget st.registry
    hInv.packed hInv.inRange
  have hEq := hInv.ledgerEq
  have hSet := hInv.settledEqPayouts
  dsimp only [TabState.init] at hTB
  refine ⟨hInv, ?_, ?_⟩ <;> omega

/-- **Total Payee Payout Bound (`total_payee_payout_le_total_budget`)**. -/
theorem total_payee_payout_le_total_budget {D Sig : Type} [DecidableEq D]
    (H : D → D) (payeeSigVerify : Nat → Nat → Nat → D → Sig → Bool)
    (totalBudget eraExpiry : Nat) (acts : List (TabAction D Sig)) (st : TabState D)
    (hRun : runTrace H payeeSigVerify (TabState.init totalBudget eraExpiry) acts = some st) :
    totalPayeePayouts st ≤ totalBudget := by
  obtain ⟨_, _, h⟩ := tab_conservation_invariant H payeeSigVerify totalBudget eraExpiry acts st hRun
  omega

/-- **Sibling equivocation is refused (`sibling_equivocation_rejected`)**: a registration is
    accepted only if its interval lies in the budget and misses every registered interval. -/
theorem sibling_equivocation_rejected {D Sig : Type} [DecidableEq D]
    (H : D → D) (payeeSigVerify : Nat → Nat → Nat → D → Sig → Bool)
    (st st' : TabState D) (payee worker unitPrice maxTicks eraTtl claimGrace offset : Nat) (payRoot : D)
    (hStep : tabStep H payeeSigVerify st
      (.register payee worker unitPrice maxTicks eraTtl claimGrace offset payRoot) = some st') :
    (⟨offset, unitPrice * maxTicks⟩ : Interval).hi ≤ st.totalBudget ∧
    ∀ r ∈ st.registry, Interval.Disjoint r ⟨offset, unitPrice * maxTicks⟩ := by
  obtain ⟨hCond, _⟩ := ite_some hStep
  exact ⟨hCond.2.2.2.1, hCond.2.2.2.2⟩

/-- **Registry never overcommits (`escrow_registry_never_overcommits`)**: after ANY trace, the
    registered intervals are pairwise disjoint, inside the budget, and cover at most `totalBudget`. -/
theorem escrow_registry_never_overcommits {D Sig : Type} [DecidableEq D]
    (H : D → D) (payeeSigVerify : Nat → Nat → Nat → D → Sig → Bool)
    (totalBudget eraExpiry : Nat) (acts : List (TabAction D Sig)) (st : TabState D)
    (hRun : runTrace H payeeSigVerify (TabState.init totalBudget eraExpiry) acts = some st) :
    PairwiseDisjoint st.registry ∧ (∀ r ∈ st.registry, r.hi ≤ totalBudget) ∧
    totalLen st.registry ≤ totalBudget := by
  obtain ⟨hInv, hTB, _, _⟩ :=
    tab_trace_preserves_invariant H payeeSigVerify acts (tab_init_invariant H totalBudget eraExpiry) hRun
  dsimp only [TabState.init] at hTB
  rw [← hTB]
  exact ⟨hInv.packed, hInv.inRange,
    disjoint_budget_intervals_prevent_cross_payee_overcommit _ _ hInv.packed hInv.inRange⟩

/-! ## 6. Fate of an Open Allowance -/

/-- One step either keeps `a` open (with a voucher no lower) or closes it, and a close is either a
    cooperative close carrying the bound payee's verified signature at a final tick no lower than
    `a`'s voucher, or a finalized reclaim at `a`'s voucher strictly after `a.spec.claimDeadline`. -/
theorem active_allowance_fate {D Sig : Type} [DecidableEq D]
    (H : D → D) (payeeSigVerify : Nat → Nat → Nat → D → Sig → Bool)
    {st st' : TabState D} {act : TabAction D Sig} {a : ActiveAllowance D}
    (hInv : TabInvariant H st) (hMem : a ∈ st.active)
    (hStep : tabStep H payeeSigVerify st act = some st') :
    (∃ a' ∈ st'.active, a'.spec = a.spec ∧ a.highestClaimedTick ≤ a'.highestClaimedTick) ∨
    (∃ c ∈ st'.closed, c.spec = a.spec ∧ c.payout = c.finalTick * a.spec.unitPrice ∧
      ((∃ (fp : D) (sig : Sig),
          payeeSigVerify a.spec.payee a.spec.id c.finalTick fp sig = true ∧
          a.highestClaimedTick ≤ c.finalTick) ∨
       (a.spec.claimDeadline < st.era ∧ c.finalTick = a.highestClaimedTick))) := by
  have keep : a ∈ st.active → (∃ a' ∈ st.active, a'.spec = a.spec ∧
      a.highestClaimedTick ≤ a'.highestClaimedTick) := fun h => ⟨a, h, rfl, Nat.le_refl _⟩
  cases act with
  | advanceEra e =>
    obtain ⟨_, rfl⟩ := ite_some hStep
    exact Or.inl (keep hMem)
  | register =>
    obtain ⟨_, rfl⟩ := ite_some hStep
    exact Or.inl ⟨a, List.Mem.tail _ hMem, rfl, Nat.le_refl _⟩
  | grantSubTab =>
    obtain ⟨_, rfl⟩ := ite_some hStep
    exact Or.inl (keep hMem)
  | reclaimSubTab =>
    obtain ⟨s, _, h2⟩ := bind_some hStep
    obtain ⟨_, rfl⟩ := ite_some h2
    exact Or.inl (keep hMem)
  | payeeClaimVoucher aid tick preimage =>
    obtain ⟨b, hFind, h2⟩ := bind_some hStep
    obtain ⟨_, rfl⟩ := ite_some h2
    obtain ⟨hbMem, hbId⟩ := findById_some_mem (fun x => x.spec.id) aid st.active b hFind
    split
    · rename_i hLt
      by_cases hEq : a.spec.id = aid
      · have hba : b = a := uniqueIds_eq_of_id_eq (fun z => z.spec.id) st.active hInv.activeUnique
          hbMem hMem (hbId.trans hEq.symm)
        rw [hba] at hFind hLt
        exact Or.inl ⟨setClaim tick preimage a,
          mem_updateById_of_find (fun x => x.spec.id) aid (setClaim tick preimage) st.active hFind,
          rfl, Nat.le_of_lt hLt⟩
      · exact Or.inl ⟨a, mem_updateById_of_ne (fun x => x.spec.id) aid (setClaim tick preimage)
          st.active hMem hEq, rfl, Nat.le_refl _⟩
    · exact Or.inl (keep hMem)
  | initiateReclaim aid =>
    obtain ⟨b, hFind, h2⟩ := bind_some hStep
    obtain ⟨_, rfl⟩ := ite_some h2
    obtain ⟨hbMem, hbId⟩ := findById_some_mem (fun x => x.spec.id) aid st.active b hFind
    by_cases hEq : a.spec.id = aid
    · have hba : b = a := uniqueIds_eq_of_id_eq (fun z => z.spec.id) st.active hInv.activeUnique
        hbMem hMem (hbId.trans hEq.symm)
      rw [hba] at hFind
      exact Or.inl ⟨setReclaim st.era a,
        mem_updateById_of_find (fun x => x.spec.id) aid (setReclaim st.era) st.active hFind,
        rfl, Nat.le_refl _⟩
    · exact Or.inl ⟨a, mem_updateById_of_ne (fun x => x.spec.id) aid (setReclaim st.era)
        st.active hMem hEq, rfl, Nat.le_refl _⟩
  | cooperativeClose aid finalTick finalPreimage payeeSig =>
    obtain ⟨b, hFind, h2⟩ := bind_some hStep
    obtain ⟨hCond, rfl⟩ := ite_some h2
    obtain ⟨hbMem, hbId⟩ := findById_some_mem (fun x => x.spec.id) aid st.active b hFind
    by_cases hEq : a.spec.id = aid
    · have hba : b = a := uniqueIds_eq_of_id_eq (fun z => z.spec.id) st.active hInv.activeUnique
        hbMem hMem (hbId.trans hEq.symm)
      rw [hba] at hCond ⊢
      refine Or.inr ⟨_, List.Mem.head _, rfl, rfl, Or.inl ⟨finalPreimage, payeeSig, ?_, hCond.1⟩⟩
      rw [hEq]
      exact hCond.2.2.2
    · exact Or.inl ⟨a, mem_removeById_of_ne (fun x => x.spec.id) b.spec.id st.active hMem
        (fun h => hEq (h.trans hbId)), rfl, Nat.le_refl _⟩
  | finalizeReclaim aid =>
    obtain ⟨b, hFind, h2⟩ := bind_some hStep
    obtain ⟨_, _, h3⟩ := bind_some h2
    obtain ⟨hCond, rfl⟩ := ite_some h3
    obtain ⟨hbMem, hbId⟩ := findById_some_mem (fun x => x.spec.id) aid st.active b hFind
    by_cases hEq : a.spec.id = aid
    · have hba : b = a := uniqueIds_eq_of_id_eq (fun z => z.spec.id) st.active hInv.activeUnique
        hbMem hMem (hbId.trans hEq.symm)
      rw [hba] at hCond ⊢
      exact Or.inr ⟨_, List.Mem.head _, rfl, rfl, Or.inr ⟨hCond.1, rfl⟩⟩
    · exact Or.inl ⟨a, mem_removeById_of_ne (fun x => x.spec.id) b.spec.id st.active hMem
        (fun h => hEq (h.trans hbId)), rfl, Nat.le_refl _⟩

/-! ## 7. Honest Payee Never Underpaid -/

/-- Allowance `spec` is guaranteed to pay at least `k` ticks: still open with a voucher of at least
    `k` on record, or closed with `payout ≥ k * unitPrice`. -/
def PayeeClaimProtected {D : Type} (spec : AllowanceSpec D) (k : Nat) (st : TabState D) : Prop :=
  (∃ a ∈ st.active, a.spec = spec ∧ k ≤ a.highestClaimedTick) ∨
  (∃ c ∈ st.closed, c.spec = spec ∧ k * spec.unitPrice ≤ c.payout)

/-- An accepted payee signature on a close at a tick the honest payee never signed. -/
def PayeeForgery {D Sig : Type} (payeeSigVerify : Nat → Nat → Nat → D → Sig → Bool)
    (honestLog : List (Nat × Nat)) (spec : AllowanceSpec D) : Prop :=
  ∃ (ft : Nat) (fp : D) (sig : Sig),
    payeeSigVerify spec.payee spec.id ft fp sig = true ∧ (spec.id, ft) ∉ honestLog

private theorem payeeClaimProtected_step {D Sig : Type} [DecidableEq D]
    (H : D → D) (payeeSigVerify : Nat → Nat → Nat → D → Sig → Bool)
    {st st' : TabState D} {act : TabAction D Sig} {spec : AllowanceSpec D} {k : Nat}
    (hInv : TabInvariant H st)
    (hProt : PayeeClaimProtected spec k st)
    (hStep : tabStep H payeeSigVerify st act = some st') :
    PayeeClaimProtected spec k st' := by
  rcases hProt with ⟨a, haMem, haSpec, haTick⟩ | ⟨c, hc, hcSpec, hcPay⟩
  · subst haSpec
    rcases active_allowance_fate H payeeSigVerify hInv haMem hStep with
      ⟨a', ha', hs, hle⟩ | ⟨c, hc, hcs, hpay, hwhy⟩
    · exact Or.inl ⟨a', ha', hs, Nat.le_trans haTick hle⟩
    · refine Or.inr ⟨c, hc, hcs, ?_⟩
      have hkft : k ≤ c.finalTick := by
        rcases hwhy with ⟨_, _, _, hle⟩ | ⟨_, heq⟩
        · exact Nat.le_trans haTick hle
        · rw [heq]
          exact haTick
      rw [hpay]
      exact Nat.mul_le_mul_right _ hkft
  · exact Or.inr ⟨c, (tab_step_frame H payeeSigVerify hStep).2.2.2 c hc, hcSpec, hcPay⟩

private theorem payeeClaimProtected_trace {D Sig : Type} [DecidableEq D]
    (H : D → D) (payeeSigVerify : Nat → Nat → Nat → D → Sig → Bool)
    {st st' : TabState D} (acts : List (TabAction D Sig))
    {spec : AllowanceSpec D} {k : Nat}
    (hInv : TabInvariant H st)
    (hProt : PayeeClaimProtected spec k st)
    (hRun : runTrace H payeeSigVerify st acts = some st') :
    PayeeClaimProtected spec k st' := by
  induction acts generalizing st with
  | nil =>
    unfold runTrace at hRun; injection hRun with h; subst h; exact hProt
  | cons act rest ih =>
    unfold runTrace at hRun
    cases hStep : tabStep H payeeSigVerify st act with
    | none => rw [hStep] at hRun; cases hRun
    | some stMid =>
      rw [hStep] at hRun
      exact ih (tab_step_preserves_invariant H payeeSigVerify hInv hStep)
        (payeeClaimProtected_step H payeeSigVerify hInv hProt hStep) hRun

/-- **Honest Payee Never Underpaid (`honest_payee_never_underpaid`)**: let the payee of an open
    allowance `a` hold a valid voucher `(k, preimage)` and sign cooperative closes for `a` only at
    ticks `≥ k` (its `honestLog`).
    1. Submitting the voucher ALWAYS succeeds, at any era, and across ANY later trace the payee is
       guaranteed `k` ticks (`PayeeClaimProtected`).
    2. If a cooperative close of `a` fires first, it pays at least `k * unitPrice`, or the accepted
       payee signature is a forgery on a message the honest payee never signed. -/
theorem honest_payee_never_underpaid {D Sig : Type} [DecidableEq D]
    (H : D → D) (payeeSigVerify : Nat → Nat → Nat → D → Sig → Bool)
    (honestLog : List (Nat × Nat))
    (st₁ : TabState D) (a : ActiveAllowance D) (k : Nat) (preimage : D)
    (hInv : TabInvariant H st₁)
    (hMem : a ∈ st₁.active)
    (hk : k ≤ a.spec.maxTicks)
    (hPre : iterHash H k preimage = a.spec.payRoot)
    (hHonest : ∀ ft, (a.spec.id, ft) ∈ honestLog → k ≤ ft) :
    (∃ stClaim : TabState D,
      tabStep H payeeSigVerify st₁ (.payeeClaimVoucher a.spec.id k preimage) = some stClaim ∧
      ∀ (acts : List (TabAction D Sig)) (stEnd : TabState D),
        runTrace H payeeSigVerify stClaim acts = some stEnd →
        PayeeClaimProtected a.spec k stEnd) ∧
    (∀ (finalTick : Nat) (finalPreimage : D) (sig : Sig) (stClosed : TabState D),
      tabStep H payeeSigVerify st₁ (.cooperativeClose a.spec.id finalTick finalPreimage sig) =
        some stClosed →
      (∃ c ∈ stClosed.closed, c.spec = a.spec ∧ k * a.spec.unitPrice ≤ c.payout) ∨
      PayeeForgery payeeSigVerify honestLog a.spec) := by
  have hFind : findById (fun x => x.spec.id) a.spec.id st₁.active = some a :=
    findById_of_mem (fun x => x.spec.id) st₁.active hInv.activeUnique hMem
  have hStep : tabStep H payeeSigVerify st₁ (.payeeClaimVoucher a.spec.id k preimage) =
      some (if a.highestClaimedTick < k then
        { st₁ with active := updateById (fun x => x.spec.id) a.spec.id (setClaim k preimage) st₁.active }
        else st₁) := by
    show (findById (fun x => x.spec.id) a.spec.id st₁.active).bind _ = _
    rw [hFind]
    exact ite_eq_left ⟨hk, hPre⟩
  refine ⟨⟨_, hStep, fun acts stEnd hRun => ?_⟩, ?_⟩
  · have hInvC := tab_step_preserves_invariant H payeeSigVerify hInv hStep
    have hProt : PayeeClaimProtected a.spec k (if a.highestClaimedTick < k then
        { st₁ with active := updateById (fun x => x.spec.id) a.spec.id (setClaim k preimage) st₁.active }
        else st₁) := by
      split
      · exact Or.inl ⟨setClaim k preimage a,
          mem_updateById_of_find (fun x => x.spec.id) a.spec.id (setClaim k preimage) st₁.active hFind,
          rfl, Nat.le_refl k⟩
      · rename_i hNot
        exact Or.inl ⟨a, hMem, rfl, Nat.le_of_not_lt hNot⟩
    exact payeeClaimProtected_trace H payeeSigVerify acts hInvC hProt hRun
  · intro ft fp sig stClosed hClose
    obtain ⟨b, hFindB, h2⟩ := bind_some hClose
    rw [hFind] at hFindB
    injection hFindB with hab
    subst hab
    obtain ⟨hCond, rfl⟩ := ite_some h2
    rcases Decidable.em ((a.spec.id, ft) ∈ honestLog) with hIn | hOut
    · exact Or.inl ⟨_, List.Mem.head _, rfl, Nat.mul_le_mul_right _ (hHonest ft hIn)⟩
    · exact Or.inr ⟨ft, fp, sig, hCond.2.2.2, hOut⟩

/-! ## 8. Adversarial Payer Within the Claim Grace -/

private def PayeeStatus {D Sig : Type} (payeeSigVerify : Nat → Nat → Nat → D → Sig → Bool)
    (honestLog : List (Nat × Nat)) (spec : AllowanceSpec D) (k : Nat) (st : TabState D) : Prop :=
  (∃ a ∈ st.active, a.spec = spec) ∨
  (∃ c ∈ st.closed, c.spec = spec ∧ k * spec.unitPrice ≤ c.payout) ∨
  PayeeForgery payeeSigVerify honestLog spec

private theorem payeeStatus_step {D Sig : Type} [DecidableEq D]
    (H : D → D) (payeeSigVerify : Nat → Nat → Nat → D → Sig → Bool)
    (honestLog : List (Nat × Nat)) {spec : AllowanceSpec D} {k : Nat}
    {st st' : TabState D} {act : TabAction D Sig}
    (hInv : TabInvariant H st)
    (hS : PayeeStatus payeeSigVerify honestLog spec k st)
    (hStep : tabStep H payeeSigVerify st act = some st')
    (hEra : st'.era ≤ spec.claimDeadline)
    (hHonest : ∀ ft, (spec.id, ft) ∈ honestLog → k ≤ ft) :
    PayeeStatus payeeSigVerify honestLog spec k st' := by
  obtain ⟨_, _, hMono, hKeep⟩ := tab_step_frame H payeeSigVerify hStep
  rcases hS with ⟨a, haMem, haSpec⟩ | ⟨c, hc, hcs, hcp⟩ | hForge
  · subst haSpec
    rcases active_allowance_fate H payeeSigVerify hInv haMem hStep with
      ⟨a', ha', hs, _⟩ | ⟨c, hc, hcs, hpay, hwhy⟩
    · exact Or.inl ⟨a', ha', hs⟩
    · rcases hwhy with ⟨fp, sig, hVer, _⟩ | ⟨hLate, _⟩
      · rcases Decidable.em ((a.spec.id, c.finalTick) ∈ honestLog) with hIn | hOut
        · refine Or.inr (Or.inl ⟨c, hc, hcs, ?_⟩)
          rw [hpay]
          exact Nat.mul_le_mul_right _ (hHonest _ hIn)
        · exact Or.inr (Or.inr ⟨c.finalTick, fp, sig, hVer, hOut⟩)
      · exact absurd (Nat.lt_of_lt_of_le hLate (Nat.le_trans hMono hEra)) (Nat.lt_irrefl _)
  · exact Or.inr (Or.inl ⟨c, hKeep c hc, hcs, hcp⟩)
  · exact Or.inr (Or.inr hForge)

private theorem payeeStatus_trace {D Sig : Type} [DecidableEq D]
    (H : D → D) (payeeSigVerify : Nat → Nat → Nat → D → Sig → Bool)
    (honestLog : List (Nat × Nat)) {spec : AllowanceSpec D} {k : Nat}
    (hHonest : ∀ ft, (spec.id, ft) ∈ honestLog → k ≤ ft)
    {st₁ : TabState D} :
    ∀ (acts : List (TabAction D Sig)) (st : TabState D), TabInvariant H st →
      PayeeStatus payeeSigVerify honestLog spec k st →
      runTrace H payeeSigVerify st acts = some st₁ → st₁.era ≤ spec.claimDeadline →
      PayeeStatus payeeSigVerify honestLog spec k st₁
  | [], st, _, hS, hRun, _ => by
    unfold runTrace at hRun; injection hRun with h; subst h; exact hS
  | act :: rest, st, hInv, hS, hRun, hEra => by
    unfold runTrace at hRun
    cases hStep : tabStep H payeeSigVerify st act with
    | none => rw [hStep] at hRun; cases hRun
    | some stMid =>
      rw [hStep] at hRun
      have hInvMid := tab_step_preserves_invariant H payeeSigVerify hInv hStep
      obtain ⟨_, _, _, hEraMid⟩ := tab_trace_preserves_invariant H payeeSigVerify rest hInvMid hRun
      exact payeeStatus_trace H payeeSigVerify honestLog hHonest rest stMid hInvMid
        (payeeStatus_step H payeeSigVerify honestLog hInv hS hStep (Nat.le_trans hEraMid hEra) hHonest)
        hRun hEra

/-- **A malicious payer cannot steal within the grace (`malicious_payer_cannot_steal_within_grace`)**:
    let the payee of an open allowance `a` hold a valid voucher `(k, preimage)` and sign closes
    only at ticks `≥ k`. For EVERY adversarial trace `acts₁` (arbitrary registrations, clock
    advances, reclaim attempts, closes) ending at a state whose consensus era is still at most
    `eraTtl + claimGrace`, either
    * the payee's voucher submission now succeeds and protects `k` ticks across every later trace,
    * or `a` was already closed paying at least `k * unitPrice`,
    * or the adversary forged a payee signature the honest payee never produced. -/
theorem malicious_payer_cannot_steal_within_grace {D Sig : Type} [DecidableEq D]
    (H : D → D) (payeeSigVerify : Nat → Nat → Nat → D → Sig → Bool)
    (honestLog : List (Nat × Nat))
    (st₀ : TabState D) (a : ActiveAllowance D) (k : Nat) (preimage : D)
    (hInv : TabInvariant H st₀)
    (hMem : a ∈ st₀.active)
    (hk : k ≤ a.spec.maxTicks)
    (hPre : iterHash H k preimage = a.spec.payRoot)
    (hHonest : ∀ ft, (a.spec.id, ft) ∈ honestLog → k ≤ ft)
    (acts₁ : List (TabAction D Sig)) (st₁ : TabState D)
    (hRun₁ : runTrace H payeeSigVerify st₀ acts₁ = some st₁)
    (hGrace : st₁.era ≤ a.spec.claimDeadline) :
    PayeeForgery payeeSigVerify honestLog a.spec ∨
    (∃ c ∈ st₁.closed, c.spec = a.spec ∧ k * a.spec.unitPrice ≤ c.payout) ∨
    (∃ stClaim : TabState D,
      tabStep H payeeSigVerify st₁ (.payeeClaimVoucher a.spec.id k preimage) = some stClaim ∧
      ∀ (acts₂ : List (TabAction D Sig)) (stEnd : TabState D),
        runTrace H payeeSigVerify stClaim acts₂ = some stEnd →
        PayeeClaimProtected a.spec k stEnd) := by
  obtain ⟨hInv₁, _⟩ := tab_trace_preserves_invariant H payeeSigVerify acts₁ hInv hRun₁
  have hS := payeeStatus_trace H payeeSigVerify honestLog hHonest acts₁ st₀ hInv
    (Or.inl ⟨a, hMem, rfl⟩) hRun₁ hGrace
  rcases hS with ⟨a', ha', hs⟩ | hClosed | hForge
  · refine Or.inr (Or.inr ?_)
    have h := (honest_payee_never_underpaid H payeeSigVerify honestLog st₁ a' k preimage hInv₁ ha'
      (by rw [hs]; exact hk) (by rw [hs]; exact hPre) (by rw [hs]; exact hHonest)).1
    rw [hs] at h
    exact h
  · exact Or.inr (Or.inl hClosed)
  · exact Or.inl hForge

/-- **Reclaim needs a public challenge window (`finalize_reclaim_requires_public_challenge_window`)**:
    a finalized reclaim was initiated at an era `e0` strictly after `eraTtl + claimGrace`, and at
    least `minClaimGrace` eras before the finalizing era. -/
theorem finalize_reclaim_requires_public_challenge_window {D Sig : Type} [DecidableEq D]
    (H : D → D) (payeeSigVerify : Nat → Nat → Nat → D → Sig → Bool)
    {st st' : TabState D} {aid : Nat}
    (hInv : TabInvariant H st)
    (hStep : tabStep H payeeSigVerify st (.finalizeReclaim aid) = some st') :
    ∃ a ∈ st.active, a.spec.id = aid ∧ ∃ e0, a.reclaimInit = some e0 ∧
      a.spec.claimDeadline < e0 ∧ e0 + minClaimGrace ≤ st.era := by
  obtain ⟨a, hFind, h2⟩ := bind_some hStep
  obtain ⟨e0, hR, h3⟩ := bind_some h2
  obtain ⟨hCond, _⟩ := ite_some h3
  obtain ⟨hMem, hId⟩ := findById_some_mem (fun x => x.spec.id) aid st.active a hFind
  exact ⟨a, hMem, hId, e0, hR, ((hInv.activeWf a hMem).2.2.2.2 e0 hR).1, hCond.2⟩

/-! ## 9. Bounded Lockup & Sub-Tab Reclaim -/

/-- **Crashed Worker Lockup Bounded (`crashed_worker_lockup_bounded`)**: for any open allowance
    with no pending reclaim, the four-step permissionless trace
    `advanceEra e₁, initiateReclaim, advanceEra (e₁ + minClaimGrace), finalizeReclaim` with
    `e₁ = era + eraTtl + claimGrace + 1` always succeeds with zero worker interaction, pays the
    voucher on record, releases `cap - claimed`, and removes the allowance. -/
theorem crashed_worker_lockup_bounded {D Sig : Type} [DecidableEq D]
    (H : D → D) (payeeSigVerify : Nat → Nat → Nat → D → Sig → Bool)
    (st : TabState D) (a : ActiveAllowance D)
    (hInv : TabInvariant H st)
    (hMem : a ∈ st.active)
    (hNone : a.reclaimInit = none) :
    ∃ st' : TabState D,
      runTrace H payeeSigVerify st
        [.advanceEra (st.era + a.spec.claimDeadline + 1), .initiateReclaim a.spec.id,
         .advanceEra (st.era + a.spec.claimDeadline + 1 + minClaimGrace), .finalizeReclaim a.spec.id] =
        some st' ∧
      TabInvariant H st' ∧
      a.highestClaimedTick * a.spec.unitPrice ≤ a.spec.cap ∧
      st'.settledSpent = st.settledSpent + a.highestClaimedTick * a.spec.unitPrice ∧
      st'.released = st.released + (a.spec.cap - a.highestClaimedTick * a.spec.unitPrice) ∧
      (∀ a' ∈ st'.active, a'.spec.id ≠ a.spec.id) := by
  have hFind : findById (fun x => x.spec.id) a.spec.id st.active = some a :=
    findById_of_mem (fun x => x.spec.id) st.active hInv.activeUnique hMem
  have h1 : tabStep H payeeSigVerify st (.advanceEra (st.era + a.spec.claimDeadline + 1)) =
      some { st with era := st.era + a.spec.claimDeadline + 1 } :=
    ite_eq_left (by omega)
  have h2 : tabStep H payeeSigVerify { st with era := st.era + a.spec.claimDeadline + 1 }
      (.initiateReclaim a.spec.id) =
      some { st with
        era := st.era + a.spec.claimDeadline + 1
        active := updateById (fun x => x.spec.id) a.spec.id
          (setReclaim (st.era + a.spec.claimDeadline + 1)) st.active } := by
    show (findById (fun x => x.spec.id) a.spec.id st.active).bind _ = _
    rw [hFind]
    exact ite_eq_left ⟨by show a.spec.claimDeadline < st.era + a.spec.claimDeadline + 1; omega, hNone⟩
  have hFind3 : findById (fun x => x.spec.id) a.spec.id
      (updateById (fun x => x.spec.id) a.spec.id (setReclaim (st.era + a.spec.claimDeadline + 1)) st.active) =
      some (setReclaim (st.era + a.spec.claimDeadline + 1) a) :=
    findById_updateById_self (fun x => x.spec.id) a.spec.id (setReclaim (st.era + a.spec.claimDeadline + 1))
      (fun _ => rfl) st.active hFind
  have h3 : tabStep H payeeSigVerify
      { st with
        era := st.era + a.spec.claimDeadline + 1
        active := updateById (fun x => x.spec.id) a.spec.id
          (setReclaim (st.era + a.spec.claimDeadline + 1)) st.active }
      (.advanceEra (st.era + a.spec.claimDeadline + 1 + minClaimGrace)) =
      some { st with
        era := st.era + a.spec.claimDeadline + 1 + minClaimGrace
        active := updateById (fun x => x.spec.id) a.spec.id
          (setReclaim (st.era + a.spec.claimDeadline + 1)) st.active } :=
    ite_eq_left (Nat.le_add_right _ _)
  have h4 : tabStep H payeeSigVerify
      { st with
        era := st.era + a.spec.claimDeadline + 1 + minClaimGrace
        active := updateById (fun x => x.spec.id) a.spec.id
          (setReclaim (st.era + a.spec.claimDeadline + 1)) st.active }
      (.finalizeReclaim a.spec.id) =
      some (TabState.closeWith
        { st with
          era := st.era + a.spec.claimDeadline + 1 + minClaimGrace
          active := updateById (fun x => x.spec.id) a.spec.id
            (setReclaim (st.era + a.spec.claimDeadline + 1)) st.active }
        (setReclaim (st.era + a.spec.claimDeadline + 1) a)
        (setReclaim (st.era + a.spec.claimDeadline + 1) a).highestClaimedTick .expiredReclaim) := by
    show (findById (fun x => x.spec.id) a.spec.id
      (updateById (fun x => x.spec.id) a.spec.id (setReclaim (st.era + a.spec.claimDeadline + 1)) st.active)).bind _ = _
    rw [hFind3]
    exact ite_eq_left ⟨by show a.spec.claimDeadline < st.era + a.spec.claimDeadline + 1 + minClaimGrace; omega,
      Nat.le_refl _⟩
  have hI1 := tab_step_preserves_invariant H payeeSigVerify hInv h1
  have hI2 := tab_step_preserves_invariant H payeeSigVerify hI1 h2
  have hI3 := tab_step_preserves_invariant H payeeSigVerify hI2 h3
  have hI4 := tab_step_preserves_invariant H payeeSigVerify hI3 h4
  refine ⟨_, ?_, hI4, mul_le_cap a.spec (hInv.activeWf a hMem).1, rfl, rfl, fun a' ha' => ?_⟩
  · simp only [runTrace, h1, h2, h3, h4]
  · exact mem_removeById_ne (fun x : ActiveAllowance D => x.spec.id) a.spec.id _ hI3.activeUnique ha'

/-- **Sub-tab reclaim composes with the child escrow (`sub_tab_reclaim_after_child_run_succeeds`)**:
    whatever trace the child escrow of sub-tab `s` ran from `TabState.init s.budget s.eraExpiry`,
    its total payout is at most `s.budget`, so after `eraExpiry + claimGrace` the parent's reclaim
    at that payout succeeds, preserves the invariant, and returns `budget - childPaid`. -/
theorem sub_tab_reclaim_after_child_run_succeeds {D Sig : Type} [DecidableEq D]
    (H : D → D) (payeeSigVerify : Nat → Nat → Nat → D → Sig → Bool)
    (st : TabState D) (s : SubTabSpec)
    (hInv : TabInvariant H st)
    (hMem : s ∈ st.subTabs)
    (hLate : s.eraExpiry + s.claimGrace < st.era)
    (childActs : List (TabAction D Sig)) (child : TabState D)
    (hChild : runTrace H payeeSigVerify (TabState.init s.budget s.eraExpiry) childActs = some child) :
    ∃ st' : TabState D,
      tabStep H payeeSigVerify st (.reclaimSubTab s.id child.settledSpent) = some st' ∧
      TabInvariant H st' ∧
      st'.settledSpent = st.settledSpent + child.settledSpent ∧
      st'.released = st.released + (s.budget - child.settledSpent) := by
  have hPaid : child.settledSpent ≤ s.budget := by
    have h := (tab_conservation_invariant H payeeSigVerify s.budget s.eraExpiry childActs child hChild).2.1
    omega
  have hFind : findById (fun x => x.id) s.id st.subTabs = some s :=
    findById_of_mem (fun x => x.id) st.subTabs hInv.subUnique hMem
  have hStep : tabStep H payeeSigVerify st (.reclaimSubTab s.id child.settledSpent) =
      some { st with
        settledSpent := st.settledSpent + child.settledSpent
        released := st.released + (s.budget - child.settledSpent)
        subTabs := removeById (fun x => x.id) s.id st.subTabs
        closedSubTabs :=
          ⟨s, child.settledSpent, s.budget - child.settledSpent⟩ :: st.closedSubTabs } := by
    show (findById (fun x => x.id) s.id st.subTabs).bind _ = _
    rw [hFind]
    exact ite_eq_left ⟨hLate, hPaid⟩
  exact ⟨_, hStep, tab_step_preserves_invariant H payeeSigVerify hInv hStep, rfl, rfl⟩

/-! ## 10. Negative Separation Teeth -/

/-- Concrete signature model: a signature `(signer, aid, finalTick)` verifies iff it names the
    expected party and the bound fields. -/
def demoSigVerify (expectedParty aid finalTick : Nat) (_preimage : Nat)
    (sig : Nat × Nat × Nat) : Bool :=
  decide (sig.1 = expectedParty ∧ sig.2.1 = aid ∧ sig.2.2 = finalTick)

/-- Concrete hash step `H(x) = x + 1`. -/
def demoHash (x : Nat) : Nat := x + 1

/-- Broken escrow whose cooperative close checks the **worker's** signature instead of the payee's. -/
def insecureWorkerSignedCloseStep {D Sig : Type} [DecidableEq D]
    (H : D → D) (workerSigVerify : Nat → Nat → Nat → D → Sig → Bool)
    (st : TabState D) : TabAction D Sig → Option (TabState D)
  | .cooperativeClose aid finalTick finalPreimage sig =>
    (findById (fun a => a.spec.id) aid st.active).bind fun a =>
      if a.highestClaimedTick ≤ finalTick ∧ finalTick ≤ a.spec.maxTicks ∧
          iterHash H finalTick finalPreimage = a.spec.payRoot ∧
          workerSigVerify a.spec.worker aid finalTick finalPreimage sig = true then
        some (st.closeWith a finalTick .cooperativePayeeSigned)
      else
        none
  | act => tabStep H workerSigVerify st act

/-- Broken escrow whose reclaim is single-phase and trusts the caller's timing. -/
def insecurePayerClockStep {D Sig : Type} [DecidableEq D]
    (H : D → D) (payeeSigVerify : Nat → Nat → Nat → D → Sig → Bool)
    (st : TabState D) : TabAction D Sig → Option (TabState D)
  | .finalizeReclaim aid =>
    (findById (fun a => a.spec.id) aid st.active).bind fun a =>
      some (st.closeWith a a.highestClaimedTick .expiredReclaim)
  | act => tabStep H payeeSigVerify st act

/-- Broken escrow that registers allowances without the interval-disjointness check. -/
def insecureNoPartitionStep {D Sig : Type} [DecidableEq D]
    (H : D → D) (payeeSigVerify : Nat → Nat → Nat → D → Sig → Bool)
    (st : TabState D) : TabAction D Sig → Option (TabState D)
  | .register payee worker unitPrice maxTicks eraTtl claimGrace offset payRoot =>
    if st.era ≤ eraTtl ∧ eraTtl ≤ st.eraExpiry ∧ minClaimGrace ≤ claimGrace then
      some
        { st with
          registry := ⟨offset, unitPrice * maxTicks⟩ :: st.registry
          active :=
            { spec := { id := st.nextId, payee := payee, worker := worker, unitPrice := unitPrice,
                        maxTicks := maxTicks, eraTtl := eraTtl, claimGrace := claimGrace,
                        offset := offset, payRoot := payRoot }
              highestClaimedTick := 0
              highestClaimedPreimage := payRoot
              reclaimInit := none } :: st.active
          nextId := st.nextId + 1 }
    else
      none
  | act => tabStep H payeeSigVerify st act

/-- Allowance `0`: payee `1`, worker `101`, 10 ticks at 10, `eraTtl = 30`, grace `5`, offset `0`. -/
def demoSpec₁ : AllowanceSpec Nat :=
  { id := 0, payee := 1, worker := 101, unitPrice := 10, maxTicks := 10, eraTtl := 30,
    claimGrace := 5, offset := 0, payRoot := iterHash demoHash 10 0 }

def demoActive₁ : ActiveAllowance Nat :=
  { spec := demoSpec₁, highestClaimedTick := 0, highestClaimedPreimage := iterHash demoHash 10 0,
    reclaimInit := none }

/-- Escrow of budget `100` after registering `demoSpec₁` at era `0`. -/
def demoState₁ : TabState Nat :=
  { totalBudget := 100, eraExpiry := 50, era := 0, settledSpent := 0, released := 0,
    registry := [⟨0, 100⟩], active := [demoActive₁], closed := [], subTabs := [],
    closedSubTabs := [], nextId := 1 }

/-- The state after `demoActive₁` is closed paying `0` ticks. -/
def demoZeroPaid (reason : CloseReason) : TabState Nat :=
  { demoState₁ with
    released := 100, active := [],
    closed := [⟨demoSpec₁, 0, 0, 100, reason⟩] }

/-- **Tooth: a worker-signed close underpays the payee (`unilateral_worker_stitch_underpays_payee`)**.
    The payee of allowance `0` holds a valid 10-tick voucher (owed `100`), yet the worker alone
    closes it at tick `0` under `insecureWorkerSignedCloseStep`, paying `0`; the real `tabStep`
    rejects the same close. -/
theorem unilateral_worker_stitch_underpays_payee :
    ∃ (st₁ st₂ : TabState Nat) (a₁ : ActiveAllowance Nat),
      insecureWorkerSignedCloseStep demoHash demoSigVerify (TabState.init 100 50)
          (.register 1 101 10 10 30 5 0 (iterHash demoHash 10 0)) = some st₁ ∧
      a₁ ∈ st₁.active ∧
      iterHash demoHash 10 0 = a₁.spec.payRoot ∧ 10 ≤ a₁.spec.maxTicks ∧
      insecureWorkerSignedCloseStep demoHash demoSigVerify st₁
          (.cooperativeClose 0 0 (iterHash demoHash 10 0) (101, 0, 0)) = some st₂ ∧
      (∃ c ∈ st₂.closed, c.spec = a₁.spec ∧ c.payout < 10 * a₁.spec.unitPrice) ∧
      tabStep demoHash demoSigVerify st₁
          (.cooperativeClose 0 0 (iterHash demoHash 10 0) (101, 0, 0)) = none :=
  ⟨demoState₁, demoZeroPaid .cooperativePayeeSigned, demoActive₁,
    by decide, List.Mem.head _, rfl, by decide, by decide,
    ⟨_, List.Mem.head _, rfl, by decide⟩, by decide⟩

/-- **Tooth: a payer-clocked single-phase reclaim steals the voucher
    (`payer_clock_single_phase_reclaim_steals_voucher`)**. At era `0`, inside the claim grace
    (`0 ≤ 35`), `insecurePayerClockStep` closes allowance `0` at its empty record, paying `0` to a
    payee that holds a valid 10-tick voucher; the real `tabStep` refuses the finalization. -/
theorem payer_clock_single_phase_reclaim_steals_voucher :
    ∃ (st₂ : TabState Nat) (a₁ : ActiveAllowance Nat),
      a₁ ∈ demoState₁.active ∧
      demoState₁.era ≤ a₁.spec.claimDeadline ∧
      iterHash demoHash 10 0 = a₁.spec.payRoot ∧ 10 ≤ a₁.spec.maxTicks ∧
      insecurePayerClockStep demoHash demoSigVerify demoState₁ (.finalizeReclaim 0) = some st₂ ∧
      (∃ c ∈ st₂.closed, c.spec = a₁.spec ∧ c.payout < 10 * a₁.spec.unitPrice) ∧
      tabStep demoHash demoSigVerify demoState₁ (.finalizeReclaim 0) = none :=
  ⟨demoZeroPaid .expiredReclaim, demoActive₁, List.Mem.head _, by decide, rfl, by decide, by decide,
    ⟨_, List.Mem.head _, rfl, by decide⟩, by decide⟩

/-- Two full-budget siblings registered over the same interval `[0, 100)`. -/
def demoOvercommitted : TabState Nat :=
  { totalBudget := 100, eraExpiry := 50, era := 0, settledSpent := 0, released := 0,
    registry := [⟨0, 100⟩, ⟨0, 100⟩],
    active :=
      [⟨⟨1, 2, 102, 10, 10, 30, 5, 0, 9⟩, 0, 9, none⟩,
       ⟨{ demoSpec₁ with payRoot := 7 }, 0, 7, none⟩],
    closed := [], subTabs := [], closedSubTabs := [], nextId := 2 }

/-- Escrow after the first sibling only. -/
def demoFirstSibling : TabState Nat :=
  { demoState₁ with
    active := [⟨{ demoSpec₁ with payRoot := 7 }, 0, 7, none⟩] }

/-- **Tooth: without the partition check siblings overcommit (`overlapping_sibling_grants_overcommit`)**.
    `insecureNoPartitionStep` registers two full-budget allowances for different payees over the
    same interval: the registry covers `200 > 100`, is not pairwise disjoint, and locks `200`;
    the real `tabStep` rejects the second registration. -/
theorem overlapping_sibling_grants_overcommit :
    ∃ st₁ st₂ : TabState Nat,
      insecureNoPartitionStep (Sig := Nat × Nat × Nat) demoHash demoSigVerify (TabState.init 100 50)
          (.register 1 101 10 10 30 5 0 7) = some st₁ ∧
      insecureNoPartitionStep (Sig := Nat × Nat × Nat) demoHash demoSigVerify st₁
          (.register 2 102 10 10 30 5 0 9) = some st₂ ∧
      totalLen st₂.registry = 200 ∧
      st₂.totalBudget < totalLen st₂.registry ∧
      st₂.totalBudget < lockedBudget st₂ ∧
      ¬ PairwiseDisjoint st₂.registry ∧
      tabStep (Sig := Nat × Nat × Nat) demoHash demoSigVerify st₁
          (.register 2 102 10 10 30 5 0 9) = none := by
  refine ⟨demoFirstSibling, demoOvercommitted, by decide, by decide, by decide, by decide, by decide,
    fun h => ?_, by decide⟩
  exact (by decide : ¬ Interval.Disjoint ⟨0, 100⟩ ⟨0, 100⟩) (h.1 ⟨0, 100⟩ (List.Mem.head _))

end Qsag.Cred.TabAllowance
end

#verify_kernel Qsag.Cred.TabAllowance.payword_chain_trichotomy
#verify_kernel Qsag.Cred.TabAllowance.payword_distinct_preimages_collision

#verify_constructive Qsag.Cred.TabAllowance.payword_incremental_sound
#verify_constructive Qsag.Cred.TabAllowance.disjoint_budget_intervals_prevent_cross_payee_overcommit
#verify_constructive Qsag.Cred.TabAllowance.tab_step_preserves_invariant
#verify_constructive Qsag.Cred.TabAllowance.tab_conservation_invariant
#verify_constructive Qsag.Cred.TabAllowance.total_payee_payout_le_total_budget
#verify_constructive Qsag.Cred.TabAllowance.sibling_equivocation_rejected
#verify_constructive Qsag.Cred.TabAllowance.escrow_registry_never_overcommits
#verify_constructive Qsag.Cred.TabAllowance.honest_payee_never_underpaid
#verify_constructive Qsag.Cred.TabAllowance.malicious_payer_cannot_steal_within_grace
#verify_constructive Qsag.Cred.TabAllowance.finalize_reclaim_requires_public_challenge_window
#verify_constructive Qsag.Cred.TabAllowance.crashed_worker_lockup_bounded
#verify_constructive Qsag.Cred.TabAllowance.sub_tab_reclaim_after_child_run_succeeds
#verify_constructive Qsag.Cred.TabAllowance.unilateral_worker_stitch_underpays_payee
#verify_constructive Qsag.Cred.TabAllowance.payer_clock_single_phase_reclaim_steals_voucher
#verify_constructive Qsag.Cred.TabAllowance.overlapping_sibling_grants_overcommit

#tooth_pair Qsag.Cred.TabAllowance.honest_payee_never_underpaid vs
  Qsag.Cred.TabAllowance.unilateral_worker_stitch_underpays_payee
#tooth_pair Qsag.Cred.TabAllowance.malicious_payer_cannot_steal_within_grace vs
  Qsag.Cred.TabAllowance.payer_clock_single_phase_reclaim_steals_voucher
#tooth_pair Qsag.Cred.TabAllowance.disjoint_budget_intervals_prevent_cross_payee_overcommit vs
  Qsag.Cred.TabAllowance.overlapping_sibling_grants_overcommit
#tooth_pair Qsag.Cred.TabAllowance.tab_conservation_invariant vs
  Qsag.Cred.TabAllowance.overlapping_sibling_grants_overcommit
