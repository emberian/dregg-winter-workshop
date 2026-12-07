module
import Qsag.Tactic.AssuranceKit

/-!
# Post-Quantum Rolling `Tab` & `Allowance` Transition System

Formalizes the stateful `Tab` budget ledger (`grant`, `payeeClaimVoucher`,
`earlyCloseWithPayeeSig`, `expireReclaim`), its iterated `TurboSHAKE256` PayWord
micro-streaming chain, and the negative separation tooth proving that trusting a worker's
unilateral early-close signature breaks spend conservation.

Every definition and proof is strictly constructive (`{propext, Quot.sound}` only;
no `Classical.choice`, no `sorry`, no `native_decide`).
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

/-- **Constructive PayWord Chain Soundness (`payword_chain_sound_or_collision`)**:
    When `seed` has no preimage under `H`, any `(k, preimage)` authenticating against
    `payRoot = H^{maxTicks}(seed)` constructively satisfies either
    `k ≤ maxTicks ∧ preimage = H^{maxTicks - k}(seed)` or yields an explicit `HashCollision H`. -/
def payword_chain_sound_or_collision {D : Type} [DecidableEq D]
    (H : D → D) (maxTicks k : Nat) (seed preimage : D)
    (hNoSeedPre : ∀ x, H x ≠ seed)
    (hValid : iterHash H k preimage = iterHash H maxTicks seed) :
    PLift (k ≤ maxTicks ∧ preimage = iterHash H (maxTicks - k) seed) ⊕ HashCollision H :=
  match payword_chain_trichotomy H maxTicks k seed preimage hValid with
  | Sum.inl ok => Sum.inl ok
  | Sum.inr (Sum.inl ⟨pre, hPre⟩) => False.elim (hNoSeedPre pre hPre)
  | Sum.inr (Sum.inr col) => Sum.inr col

/-- Direct `k ≤ maxTicks ⊕ HashCollision` projection of `payword_chain_sound_or_collision`. -/
def payword_chain_k_le_or_collision {D : Type} [DecidableEq D]
    (H : D → D) (maxTicks k : Nat) (seed preimage : D)
    (hNoSeedPre : ∀ x, H x ≠ seed)
    (hValid : iterHash H k preimage = iterHash H maxTicks seed) :
    PLift (k ≤ maxTicks) ⊕ HashCollision H :=
  match payword_chain_sound_or_collision H maxTicks k seed preimage hNoSeedPre hValid with
  | Sum.inl ⟨h⟩ => Sum.inl (PLift.up h.1)
  | Sum.inr col => Sum.inr col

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

/-! ## 3. Stateful `Tab` & `Allowance` Transition System -/

/-- Specification of an individual `Allowance` partitioned from a `Tab`. -/
structure AllowanceSpec (D : Type) where
  id : Nat
  payee : Nat
  worker : Nat
  unitPrice : Nat
  maxTicks : Nat
  eraTtl : Nat
  claimGrace : Nat
  payRoot : D
  deriving DecidableEq, Repr

/-- Exact budget cap locked by an allowance (`unitPrice * maxTicks`). -/
def AllowanceSpec.cap {D : Type} (a : AllowanceSpec D) : Nat :=
  a.unitPrice * a.maxTicks

/-- Inclusive deadline `eraTtl + claimGrace` during which payee vouchers and early-close
    receipts are accepted. -/
def AllowanceSpec.claimDeadline {D : Type} (a : AllowanceSpec D) : Nat :=
  a.eraTtl + a.claimGrace

/-- An active (not yet closed) allowance tracked inside `TabState.active`. -/
structure ActiveAllowance (D : Type) where
  spec : AllowanceSpec D
  highestClaimedTick : Nat
  highestClaimedPreimage : D
  deriving DecidableEq, Repr

/-- Reason an allowance transitioned from active to closed. -/
inductive CloseReason where
  | earlyPayeeSigned
  | expiredReclaim
  deriving DecidableEq, Repr

/-- Immutable final settlement record for a closed allowance. -/
structure ClosedAllowance (D : Type) where
  spec : AllowanceSpec D
  finalTick : Nat
  payout : Nat
  slackReclaimed : Nat
  reason : CloseReason
  deriving DecidableEq, Repr

/-- Full state of a rolling post-quantum `Tab`. -/
structure TabState (D : Type) where
  totalBudget : Nat
  eraExpiry : Nat
  settledSpent : Nat
  active : List (ActiveAllowance D)
  closed : List (ClosedAllowance D)
  nextId : Nat
  deriving DecidableEq, Repr

/-- Initial empty `TabState` with `totalBudget` locked through `eraExpiry`. -/
def TabState.init {D : Type} (totalBudget eraExpiry : Nat) : TabState D :=
  { totalBudget := totalBudget
    eraExpiry := eraExpiry
    settledSpent := 0
    active := []
    closed := []
    nextId := 0 }

/-- Total budget currently locked across all active allowances. -/
def lockedBudget {D : Type} (st : TabState D) : Nat :=
  sumBy (fun a => a.spec.cap) st.active

/-- Total payee payouts settled across all closed allowances. -/
def totalPayeePayouts {D : Type} (st : TabState D) : Nat :=
  sumBy (fun c => c.payout) st.closed

/-- Uncommitted budget currently available to grant new allowances. -/
def TabState.availableBudget {D : Type} (st : TabState D) : Nat :=
  st.totalBudget - (st.settledSpent + lockedBudget st)

/-- Transitions of the stateful `Tab` ledger. -/
inductive TabAction (D Sig : Type) where
  | grant (payee worker unitPrice maxTicks eraTtl claimGrace : Nat) (payRoot : D) (eraNow : Nat)
  | payeeClaimVoucher (aid tick : Nat) (preimage : D) (eraNow : Nat)
  | earlyCloseWithPayeeSig (aid finalTick : Nat) (finalPreimage : D) (eraNow : Nat) (payeeSig : Sig)
  | expireReclaim (aid eraNow : Nat)
  deriving DecidableEq, Repr

/-- Deterministic state transition function `tabStep` for `Grant`, `PayeeClaimVoucher`,
    `EarlyCloseWithPayeeSig`, and `ExpireReclaim`.

    `payeeSigVerify payee aid finalTick finalPreimage sig` authenticates the bound payee's
    post-quantum signature over the early-close receipt. -/
def tabStep {D Sig : Type} [DecidableEq D]
    (H : D → D)
    (payeeSigVerify : Nat → Nat → Nat → D → Sig → Bool)
    (st : TabState D) : TabAction D Sig → Option (TabState D)
  | .grant payee worker unitPrice maxTicks eraTtl claimGrace payRoot eraNow =>
    let cap := unitPrice * maxTicks
    if eraNow ≤ eraTtl ∧ eraTtl ≤ st.eraExpiry ∧
        st.settledSpent + lockedBudget st + cap ≤ st.totalBudget then
      let spec : AllowanceSpec D :=
        { id := st.nextId
          payee := payee
          worker := worker
          unitPrice := unitPrice
          maxTicks := maxTicks
          eraTtl := eraTtl
          claimGrace := claimGrace
          payRoot := payRoot }
      let recActive : ActiveAllowance D :=
        { spec := spec
          highestClaimedTick := 0
          highestClaimedPreimage := payRoot }
      some
        { st with
          active := recActive :: st.active
          nextId := st.nextId + 1 }
    else
      none
  | .payeeClaimVoucher aid tick preimage eraNow =>
    match findById (fun a => a.spec.id) aid st.active with
    | none => none
    | some a =>
      if eraNow ≤ a.spec.claimDeadline ∧ tick ≤ a.spec.maxTicks ∧
          iterHash H tick preimage = a.spec.payRoot then
        if a.highestClaimedTick < tick then
          let updated :=
            updateById (fun x => x.spec.id) aid
              (fun x => { x with highestClaimedTick := tick, highestClaimedPreimage := preimage })
              st.active
          some { st with active := updated }
        else
          some st
      else
        none
  | .earlyCloseWithPayeeSig aid finalTick finalPreimage eraNow payeeSig =>
    match findById (fun a => a.spec.id) aid st.active with
    | none => none
    | some a =>
      if eraNow ≤ a.spec.claimDeadline ∧
          a.highestClaimedTick ≤ finalTick ∧
          finalTick ≤ a.spec.maxTicks ∧
          iterHash H finalTick finalPreimage = a.spec.payRoot ∧
          payeeSigVerify a.spec.payee aid finalTick finalPreimage payeeSig = true then
        let payout := finalTick * a.spec.unitPrice
        let slack := a.spec.cap - payout
        let closedRec : ClosedAllowance D :=
          { spec := a.spec
            finalTick := finalTick
            payout := payout
            slackReclaimed := slack
            reason := .earlyPayeeSigned }
        some
          { st with
            settledSpent := st.settledSpent + payout
            active := removeById (fun x => x.spec.id) aid st.active
            closed := closedRec :: st.closed }
      else
        none
  | .expireReclaim aid eraNow =>
    match findById (fun a => a.spec.id) aid st.active with
    | none => none
    | some a =>
      if a.spec.claimDeadline < eraNow then
        let finalTick := a.highestClaimedTick
        let payout := finalTick * a.spec.unitPrice
        let slack := a.spec.cap - payout
        let closedRec : ClosedAllowance D :=
          { spec := a.spec
            finalTick := finalTick
            payout := payout
            slackReclaimed := slack
            reason := .expiredReclaim }
        some
          { st with
            settledSpent := st.settledSpent + payout
            active := removeById (fun x => x.spec.id) aid st.active
            closed := closedRec :: st.closed }
      else
        none

/-- Execute a finite trace of `TabAction` transitions from `st`. -/
def runTrace {D Sig : Type} [DecidableEq D]
    (H : D → D)
    (payeeSigVerify : Nat → Nat → Nat → D → Sig → Bool) :
    TabState D → List (TabAction D Sig) → Option (TabState D)
  | st, [] => some st
  | st, act :: rest =>
    match tabStep H payeeSigVerify st act with
    | none => none
    | some st' => runTrace H payeeSigVerify st' rest

/-! ## 4. Spend Conservation & Honest Payee Payout Invariants -/

/-- Structural and financial invariant preserved across every valid `Tab` transition. -/
structure TabInvariant {D : Type} (H : D → D) (st : TabState D) : Prop where
  budgetBound : st.settledSpent + lockedBudget st ≤ st.totalBudget
  settledEqPayouts : st.settledSpent = totalPayeePayouts st
  activeWf : ∀ a ∈ st.active,
    a.highestClaimedTick ≤ a.spec.maxTicks ∧
    iterHash H a.highestClaimedTick a.highestClaimedPreimage = a.spec.payRoot ∧
    a.spec.eraTtl ≤ st.eraExpiry ∧
    a.spec.id < st.nextId
  closedWf : ∀ c ∈ st.closed,
    c.finalTick ≤ c.spec.maxTicks ∧
    c.payout = c.finalTick * c.spec.unitPrice ∧
    c.payout + c.slackReclaimed = c.spec.cap ∧
    c.spec.id < st.nextId
  activeUnique : UniqueIds (fun a => a.spec.id) st.active
  closedUnique : UniqueIds (fun c => c.spec.id) st.closed
  disjointIds : ∀ a ∈ st.active, ∀ c ∈ st.closed, a.spec.id ≠ c.spec.id

theorem tab_init_invariant {D : Type} (H : D → D) (totalBudget eraExpiry : Nat) :
    TabInvariant H (TabState.init (D := D) totalBudget eraExpiry) where
  budgetBound := by simp [TabState.init, lockedBudget, sumBy]
  settledEqPayouts := by simp [TabState.init, totalPayeePayouts, sumBy]
  activeWf := fun _ h => nomatch h
  closedWf := fun _ h => nomatch h
  activeUnique := trivial
  closedUnique := trivial
  disjointIds := fun _ h => nomatch h

private theorem mul_le_cap {D : Type} (s : AllowanceSpec D) {k : Nat} (hk : k ≤ s.maxTicks) :
    k * s.unitPrice ≤ s.cap := by
  unfold AllowanceSpec.cap
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_left s.unitPrice hk

/-- Every accepted `tabStep` transition preserves `TabInvariant`. -/
theorem tab_step_preserves_invariant {D Sig : Type} [DecidableEq D]
    (H : D → D) (payeeSigVerify : Nat → Nat → Nat → D → Sig → Bool)
    {st st' : TabState D} {act : TabAction D Sig}
    (hInv : TabInvariant H st)
    (hStep : tabStep H payeeSigVerify st act = some st') :
    TabInvariant H st' := by
  cases act with
  | grant payee worker unitPrice maxTicks eraTtl claimGrace payRoot eraNow =>
    dsimp only [tabStep] at hStep
    split at hStep
    · rename_i hCond
      injection hStep with hEq
      subst hEq
      refine
        { budgetBound := ?_
          settledEqPayouts := hInv.settledEqPayouts
          activeWf := ?_
          closedWf := ?_
          activeUnique := ?_
          closedUnique := hInv.closedUnique
          disjointIds := ?_ }
      · change st.settledSpent + (unitPrice * maxTicks + lockedBudget st) ≤ st.totalBudget
        have hB := hCond.2.2
        omega
      · intro a ha
        cases ha with
        | head =>
          refine ⟨Nat.zero_le _, rfl, hCond.2.1, Nat.lt_succ_self _⟩
        | tail _ ht =>
          obtain ⟨h1, h2, h3, h4⟩ := hInv.activeWf a ht
          exact ⟨h1, h2, h3, Nat.lt_trans h4 (Nat.lt_succ_self _)⟩
      · intro c hc
        obtain ⟨h1, h2, h3, h4⟩ := hInv.closedWf c hc
        exact ⟨h1, h2, h3, Nat.lt_trans h4 (Nat.lt_succ_self _)⟩
      · refine ⟨fun y hy => ?_, hInv.activeUnique⟩
        dsimp only
        have hlt := (hInv.activeWf y hy).2.2.2
        omega
      · intro a ha c hc
        cases ha with
        | head =>
          dsimp only
          have hlt := (hInv.closedWf c hc).2.2.2
          omega
        | tail _ ht => exact hInv.disjointIds a ht c hc
    · cases hStep
  | payeeClaimVoucher aid tick preimage eraNow =>
    dsimp only [tabStep] at hStep
    cases hFind : findById (fun a => a.spec.id) aid st.active with
    | none =>
      rw [hFind] at hStep
      cases hStep
    | some a =>
      rw [hFind] at hStep
      dsimp only at hStep
      obtain ⟨hMem, hIdEq⟩ := findById_some_mem (fun a => a.spec.id) aid st.active a hFind
      split at hStep
      · rename_i hValid
        split at hStep
        · rename_i hGt
          injection hStep with hEq
          subst hEq
          let f : ActiveAllowance D → ActiveAllowance D :=
            fun x => { x with highestClaimedTick := tick, highestClaimedPreimage := preimage }
          have hLockEq : lockedBudget { st with active := updateById (fun x => x.spec.id) aid f st.active } =
              lockedBudget st := by
            unfold lockedBudget
            exact sumBy_updateById (fun x => x.spec.id) (fun x => x.spec.cap) aid f (fun _ => rfl) st.active
          refine
            { budgetBound := by rw [hLockEq]; exact hInv.budgetBound
              settledEqPayouts := hInv.settledEqPayouts
              activeWf := ?_
              closedWf := hInv.closedWf
              activeUnique := uniqueIds_updateById (fun x => x.spec.id) aid f (fun _ => rfl) st.active hInv.activeUnique
              closedUnique := hInv.closedUnique
              disjointIds := ?_ }
          · intro b hb
            rcases mem_updateById_unique (fun x => x.spec.id) aid f st.active hInv.activeUnique hb with
              ⟨x, hx, hxid, rfl⟩ | ⟨hbMem, _⟩
            · have hxa : x = a := uniqueIds_eq_of_id_eq (fun z => z.spec.id) st.active hInv.activeUnique hx hMem (hxid.trans hIdEq.symm)
              subst hxa
              obtain ⟨_, _, hEra, hLt⟩ := hInv.activeWf x hMem
              exact ⟨hValid.2.1, hValid.2.2, hEra, hLt⟩
            · exact hInv.activeWf b hbMem
          · intro b hb c hc
            rcases mem_updateById_unique (fun x => x.spec.id) aid f st.active hInv.activeUnique hb with
              ⟨x, hx, _, rfl⟩ | ⟨hbMem, _⟩
            · exact hInv.disjointIds x hx c hc
            · exact hInv.disjointIds b hbMem c hc
        · injection hStep with hEq
          subst hEq
          exact hInv
      · cases hStep
  | earlyCloseWithPayeeSig aid finalTick finalPreimage eraNow payeeSig =>
    dsimp only [tabStep] at hStep
    cases hFind : findById (fun a => a.spec.id) aid st.active with
    | none =>
      rw [hFind] at hStep
      cases hStep
    | some a =>
      rw [hFind] at hStep
      dsimp only at hStep
      obtain ⟨hMem, hIdEq⟩ := findById_some_mem (fun a => a.spec.id) aid st.active a hFind
      split at hStep
      · rename_i hCond
        injection hStep with hEq
        subst hEq
        have hSumRem : sumBy (fun x => x.spec.cap) (removeById (fun x => x.spec.id) aid st.active) + a.spec.cap =
            lockedBudget st :=
          sumBy_removeById (fun x => x.spec.id) (fun x => x.spec.cap) aid st.active a hFind
        have hPayoutLeCap : finalTick * a.spec.unitPrice ≤ a.spec.cap :=
          mul_le_cap a.spec hCond.2.2.1
        refine
          { budgetBound := ?_
            settledEqPayouts := ?_
            activeWf := fun b hb => hInv.activeWf b (mem_removeById_mem (fun x => x.spec.id) aid st.active hb)
            closedWf := ?_
            activeUnique := uniqueIds_removeById (fun x => x.spec.id) aid st.active hInv.activeUnique
            closedUnique := ?_
            disjointIds := ?_ }
        · unfold lockedBudget
          dsimp only
          have hB := hInv.budgetBound
          omega
        · unfold totalPayeePayouts sumBy
          dsimp only
          have hEq := hInv.settledEqPayouts
          unfold totalPayeePayouts at hEq
          omega
        · intro c hc
          cases hc with
          | head =>
            obtain ⟨_, _, _, hLt⟩ := hInv.activeWf a hMem
            exact ⟨hCond.2.2.1, rfl, by dsimp only; omega, hLt⟩
          | tail _ ht => exact hInv.closedWf c ht
        · refine ⟨fun c hc => ?_, hInv.closedUnique⟩
          exact (hInv.disjointIds a hMem c hc).symm
        · intro b hb c hc
          cases hc with
          | head =>
            have hNeAid := mem_removeById_ne (fun x => x.spec.id) aid st.active hInv.activeUnique hb
            rw [hIdEq]
            exact hNeAid
          | tail _ ht =>
            exact hInv.disjointIds b (mem_removeById_mem (fun x => x.spec.id) aid st.active hb) c ht
      · cases hStep
  | expireReclaim aid eraNow =>
    dsimp only [tabStep] at hStep
    cases hFind : findById (fun a => a.spec.id) aid st.active with
    | none =>
      rw [hFind] at hStep
      cases hStep
    | some a =>
      rw [hFind] at hStep
      dsimp only at hStep
      obtain ⟨hMem, hIdEq⟩ := findById_some_mem (fun a => a.spec.id) aid st.active a hFind
      split at hStep
      · injection hStep with hEq
        subst hEq
        obtain ⟨hTickLe, _, _, hLt⟩ := hInv.activeWf a hMem
        have hSumRem : sumBy (fun x => x.spec.cap) (removeById (fun x => x.spec.id) aid st.active) + a.spec.cap =
            lockedBudget st :=
          sumBy_removeById (fun x => x.spec.id) (fun x => x.spec.cap) aid st.active a hFind
        have hPayoutLeCap : a.highestClaimedTick * a.spec.unitPrice ≤ a.spec.cap :=
          mul_le_cap a.spec hTickLe
        refine
          { budgetBound := ?_
            settledEqPayouts := ?_
            activeWf := fun b hb => hInv.activeWf b (mem_removeById_mem (fun x => x.spec.id) aid st.active hb)
            closedWf := ?_
            activeUnique := uniqueIds_removeById (fun x => x.spec.id) aid st.active hInv.activeUnique
            closedUnique := ?_
            disjointIds := ?_ }
        · unfold lockedBudget
          dsimp only
          have hB := hInv.budgetBound
          omega
        · unfold totalPayeePayouts sumBy
          dsimp only
          have hEq := hInv.settledEqPayouts
          unfold totalPayeePayouts at hEq
          omega
        · intro c hc
          cases hc with
          | head => exact ⟨hTickLe, rfl, by dsimp only; omega, hLt⟩
          | tail _ ht => exact hInv.closedWf c ht
        · refine ⟨fun c hc => ?_, hInv.closedUnique⟩
          exact (hInv.disjointIds a hMem c hc).symm
        · intro b hb c hc
          cases hc with
          | head =>
            have hNeAid := mem_removeById_ne (fun x => x.spec.id) aid st.active hInv.activeUnique hb
            rw [hIdEq]
            exact hNeAid
          | tail _ ht =>
            exact hInv.disjointIds b (mem_removeById_mem (fun x => x.spec.id) aid st.active hb) c ht
      · cases hStep

theorem tab_trace_preserves_invariant {D Sig : Type} [DecidableEq D]
    (H : D → D) (payeeSigVerify : Nat → Nat → Nat → D → Sig → Bool)
    {st st' : TabState D} (acts : List (TabAction D Sig))
    (hInv : TabInvariant H st)
    (hRun : runTrace H payeeSigVerify st acts = some st') :
    TabInvariant H st' ∧ st'.totalBudget = st.totalBudget ∧ st'.eraExpiry = st.eraExpiry := by
  induction acts generalizing st with
  | nil =>
    unfold runTrace at hRun
    injection hRun with hEq
    subst hEq
    exact ⟨hInv, rfl, rfl⟩
  | cons act rest ih =>
    unfold runTrace at hRun
    cases hStep : tabStep H payeeSigVerify st act with
    | none =>
      rw [hStep] at hRun
      cases hRun
    | some stMid =>
      rw [hStep] at hRun
      have hInvMid := tab_step_preserves_invariant H payeeSigVerify hInv hStep
      have hConst : stMid.totalBudget = st.totalBudget ∧ stMid.eraExpiry = st.eraExpiry := by
        cases act with
        | grant _ _ _ _ _ _ _ _ =>
          dsimp only [tabStep] at hStep
          split at hStep
          · injection hStep with h; subst h; exact ⟨rfl, rfl⟩
          · cases hStep
        | payeeClaimVoucher aid tick preimage eraNow =>
          dsimp only [tabStep] at hStep
          cases hF : findById (fun a => a.spec.id) aid st.active with
          | none => rw [hF] at hStep; cases hStep
          | some a =>
            rw [hF] at hStep; dsimp only at hStep
            split at hStep
            · split at hStep
              · injection hStep with h; subst h; exact ⟨rfl, rfl⟩
              · injection hStep with h; subst h; exact ⟨rfl, rfl⟩
            · cases hStep
        | earlyCloseWithPayeeSig aid _ _ _ _ =>
          dsimp only [tabStep] at hStep
          cases hF : findById (fun a => a.spec.id) aid st.active with
          | none => rw [hF] at hStep; cases hStep
          | some a =>
            rw [hF] at hStep; dsimp only at hStep
            split at hStep
            · injection hStep with h; subst h; exact ⟨rfl, rfl⟩
            · cases hStep
        | expireReclaim aid _ =>
          dsimp only [tabStep] at hStep
          cases hF : findById (fun a => a.spec.id) aid st.active with
          | none => rw [hF] at hStep; cases hStep
          | some a =>
            rw [hF] at hStep; dsimp only at hStep
            split at hStep
            · injection hStep with h; subst h; exact ⟨rfl, rfl⟩
            · cases hStep
      obtain ⟨hInvEnd, hTB, hEE⟩ := ih hInvMid hRun
      exact ⟨hInvEnd, hTB.trans hConst.1, hEE.trans hConst.2⟩

/-- **Spend Conservation Invariant (`tab_conservation_invariant`)**:
    Across ANY finite trace of `Grant`, `PayeeClaimVoucher`, `EarlyCloseWithPayeeSig`, and
    `ExpireReclaim` starting from `TabState.init totalBudget eraExpiry`, the sum of settled
    spend (exact sum of closed payee payouts) plus all currently locked active allowance caps
    never exceeds `totalBudget`. -/
theorem tab_conservation_invariant {D Sig : Type} [DecidableEq D]
    (H : D → D) (payeeSigVerify : Nat → Nat → Nat → D → Sig → Bool)
    (totalBudget eraExpiry : Nat) (acts : List (TabAction D Sig)) (st : TabState D)
    (hRun : runTrace H payeeSigVerify (TabState.init totalBudget eraExpiry) acts = some st) :
    TabInvariant H st ∧
    st.settledSpent + lockedBudget st ≤ totalBudget ∧
    totalPayeePayouts st + lockedBudget st ≤ totalBudget := by
  obtain ⟨hInv, hTB, _⟩ :=
    tab_trace_preserves_invariant H payeeSigVerify acts (tab_init_invariant H totalBudget eraExpiry) hRun
  dsimp only [TabState.init] at hTB
  refine ⟨hInv, ?_, ?_⟩
  · rw [← hTB]; exact hInv.budgetBound
  · rw [← hTB, ← hInv.settledEqPayouts]; exact hInv.budgetBound

/-- **Total Payee Payout Bound (`total_payee_payout_le_total_budget`)**:
    Across ANY finite trace, total settled payee payouts never exceed `totalBudget`. -/
theorem total_payee_payout_le_total_budget {D Sig : Type} [DecidableEq D]
    (H : D → D) (payeeSigVerify : Nat → Nat → Nat → D → Sig → Bool)
    (totalBudget eraExpiry : Nat) (acts : List (TabAction D Sig)) (st : TabState D)
    (hRun : runTrace H payeeSigVerify (TabState.init totalBudget eraExpiry) acts = some st) :
    totalPayeePayouts st ≤ totalBudget := by
  obtain ⟨_, _, hSum⟩ := tab_conservation_invariant H payeeSigVerify totalBudget eraExpiry acts st hRun
  omega

/-! ## 5. Honest Payee Never Underpaid -/

/-- State predicate: allowance `spec` has guaranteed payout floor `k * spec.unitPrice`, either
    still active with `highestClaimedTick ≥ k` (or protected by unforgeable honest payee policy),
    or already closed with `payout ≥ k * spec.unitPrice`. -/
def PayeeClaimProtected {D : Type} (spec : AllowanceSpec D) (k : Nat) (st : TabState D) : Prop :=
  (∃ a ∈ st.active, a.spec = spec ∧ k ≤ a.highestClaimedTick) ∨
  (∃ c ∈ st.closed, c.spec = spec ∧ k * spec.unitPrice ≤ c.payout)

private theorem payeeClaimProtected_step {D Sig : Type} [DecidableEq D]
    (H : D → D) (payeeSigVerify : Nat → Nat → Nat → D → Sig → Bool)
    {st st' : TabState D} {act : TabAction D Sig} {spec : AllowanceSpec D} {k : Nat}
    (hInv : TabInvariant H st)
    (hProt : PayeeClaimProtected spec k st)
    (hStep : tabStep H payeeSigVerify st act = some st') :
    PayeeClaimProtected spec k st' := by
  cases hProt with
  | inr hClosed =>
    obtain ⟨c, hcMem, hcSpec, hcPay⟩ := hClosed
    refine Or.inr ⟨c, ?_, hcSpec, hcPay⟩
    cases act with
    | grant _ _ _ _ _ _ _ _ =>
      dsimp only [tabStep] at hStep
      split at hStep
      · injection hStep with h; subst h; exact hcMem
      · cases hStep
    | payeeClaimVoucher aid _ _ _ =>
      dsimp only [tabStep] at hStep
      cases hF : findById (fun a => a.spec.id) aid st.active with
      | none => rw [hF] at hStep; cases hStep
      | some a =>
        rw [hF] at hStep; dsimp only at hStep
        split at hStep
        · split at hStep
          · injection hStep with h; subst h; exact hcMem
          · injection hStep with h; subst h; exact hcMem
        · cases hStep
    | earlyCloseWithPayeeSig aid _ _ _ _ =>
      dsimp only [tabStep] at hStep
      cases hF : findById (fun a => a.spec.id) aid st.active with
      | none => rw [hF] at hStep; cases hStep
      | some a =>
        rw [hF] at hStep; dsimp only at hStep
        split at hStep
        · injection hStep with h; subst h; exact List.Mem.tail _ hcMem
        · cases hStep
    | expireReclaim aid _ =>
      dsimp only [tabStep] at hStep
      cases hF : findById (fun a => a.spec.id) aid st.active with
      | none => rw [hF] at hStep; cases hStep
      | some a =>
        rw [hF] at hStep; dsimp only at hStep
        split at hStep
        · injection hStep with h; subst h; exact List.Mem.tail _ hcMem
        · cases hStep
  | inl hAct =>
    obtain ⟨a, haMem, haSpec, haTick⟩ := hAct
    cases act with
    | grant _ _ _ _ _ _ _ _ =>
      dsimp only [tabStep] at hStep
      split at hStep
      · injection hStep with h; subst h
        exact Or.inl ⟨a, List.Mem.tail _ haMem, haSpec, haTick⟩
      · cases hStep
    | payeeClaimVoucher aid tick preimage eraNow =>
      dsimp only [tabStep] at hStep
      cases hF : findById (fun x => x.spec.id) aid st.active with
      | none => rw [hF] at hStep; cases hStep
      | some b =>
        rw [hF] at hStep; dsimp only at hStep
        obtain ⟨hbMem, hbId⟩ := findById_some_mem (fun x => x.spec.id) aid st.active b hF
        split at hStep
        · split at hStep
          · rename_i hValid hGt
            injection hStep with h; subst h
            by_cases hEqId : a.spec.id = aid
            · have hba : b = a :=
                uniqueIds_eq_of_id_eq (fun x => x.spec.id) st.active hInv.activeUnique hbMem haMem (hbId.trans hEqId.symm)
              subst hba
              let f : ActiveAllowance D → ActiveAllowance D :=
                fun x => { x with highestClaimedTick := tick, highestClaimedPreimage := preimage }
              exact Or.inl ⟨f b, mem_updateById_of_find (fun x => x.spec.id) aid f st.active hF, haSpec, by dsimp only [f]; omega⟩
            · let f : ActiveAllowance D → ActiveAllowance D :=
                fun x => { x with highestClaimedTick := tick, highestClaimedPreimage := preimage }
              exact Or.inl ⟨a, mem_updateById_of_ne (fun x => x.spec.id) aid f st.active haMem hEqId, haSpec, haTick⟩
          · injection hStep with h; subst h
            exact Or.inl ⟨a, haMem, haSpec, haTick⟩
        · cases hStep
    | earlyCloseWithPayeeSig aid finalTick finalPreimage eraNow payeeSig =>
      dsimp only [tabStep] at hStep
      cases hF : findById (fun x => x.spec.id) aid st.active with
      | none => rw [hF] at hStep; cases hStep
      | some b =>
        rw [hF] at hStep; dsimp only at hStep
        obtain ⟨hbMem, hbId⟩ := findById_some_mem (fun x => x.spec.id) aid st.active b hF
        split at hStep
        · rename_i hCond
          injection hStep with h; subst h
          by_cases hEqId : a.spec.id = aid
          · have hba : b = a :=
              uniqueIds_eq_of_id_eq (fun x => x.spec.id) st.active hInv.activeUnique hbMem haMem (hbId.trans hEqId.symm)
            subst hba
            refine Or.inr ⟨_, List.Mem.head _, haSpec, ?_⟩
            rw [← haSpec]
            have hKLe : k ≤ finalTick := Nat.le_trans haTick hCond.2.1
            exact Nat.mul_le_mul_right b.spec.unitPrice hKLe
          · exact Or.inl ⟨a, mem_removeById_of_ne (fun x => x.spec.id) aid st.active haMem hEqId, haSpec, haTick⟩
        · cases hStep
    | expireReclaim aid eraNow =>
      dsimp only [tabStep] at hStep
      cases hF : findById (fun x => x.spec.id) aid st.active with
      | none => rw [hF] at hStep; cases hStep
      | some b =>
        rw [hF] at hStep; dsimp only at hStep
        obtain ⟨hbMem, hbId⟩ := findById_some_mem (fun x => x.spec.id) aid st.active b hF
        split at hStep
        · injection hStep with h; subst h
          by_cases hEqId : a.spec.id = aid
          · have hba : b = a :=
              uniqueIds_eq_of_id_eq (fun x => x.spec.id) st.active hInv.activeUnique hbMem haMem (hbId.trans hEqId.symm)
            subst hba
            refine Or.inr ⟨_, List.Mem.head _, haSpec, ?_⟩
            rw [← haSpec]
            exact Nat.mul_le_mul_right b.spec.unitPrice haTick
          · exact Or.inl ⟨a, mem_removeById_of_ne (fun x => x.spec.id) aid st.active haMem hEqId, haSpec, haTick⟩
        · cases hStep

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
      exact ih
        (tab_step_preserves_invariant H payeeSigVerify hInv hStep)
        (payeeClaimProtected_step H payeeSigVerify hInv hProt hStep)
        hRun

/-- **Honest Payee Never Underpaid (`honest_payee_never_underpaid`)**:
    Suppose an active allowance `a ∈ st₁.active` is valid under `TabInvariant H st₁`, and the
    honest payee holds a valid PayWord voucher `(k, preimage)` (`k ≤ a.spec.maxTicks`,
    `iterHash H k preimage = a.spec.payRoot`).
    1. If the honest payee submits `payeeClaimVoucher` at any `eraClaim ≤ a.spec.claimDeadline`,
       the submission ALWAYS succeeds (`= some stClaim`), and across ANY subsequent finite trace
       `acts` ending in `stEnd`, the allowance is either still active with
       `highestClaimedTick ≥ k` or closed with `payout ≥ k * a.spec.unitPrice`.
    2. Even during an arbitrary pre-submission race where `earlyCloseWithPayeeSig` fires BEFORE
       `payeeClaimVoucher`, under unforgeability of the payee's signature (`hHonestSig`: any
       accepted signature for `(a.spec.payee, a.spec.id, finalTick, ...)` satisfies `k ≤ finalTick`),
       any resulting closed record satisfies `k * a.spec.unitPrice ≤ c.payout`! -/
theorem honest_payee_never_underpaid {D Sig : Type} [DecidableEq D]
    (H : D → D) (payeeSigVerify : Nat → Nat → Nat → D → Sig → Bool)
    (st₁ : TabState D) (a : ActiveAllowance D)
    (k : Nat) (preimage : D) (eraClaim : Nat)
    (hInv : TabInvariant H st₁)
    (hMem : a ∈ st₁.active)
    (hk : k ≤ a.spec.maxTicks)
    (hPre : iterHash H k preimage = a.spec.payRoot)
    (hBeforeDeadline : eraClaim ≤ a.spec.claimDeadline) :
    (∃ stClaim : TabState D,
      tabStep H payeeSigVerify st₁ (.payeeClaimVoucher a.spec.id k preimage eraClaim) = some stClaim ∧
      ∀ (acts : List (TabAction D Sig)) (stEnd : TabState D),
        runTrace H payeeSigVerify stClaim acts = some stEnd →
        PayeeClaimProtected a.spec k stEnd) ∧
    (∀ (finalTick : Nat) (finalPreimage : D) (eraClose : Nat) (sig : Sig) (stClosed : TabState D),
      (∀ ft fp s, payeeSigVerify a.spec.payee a.spec.id ft fp s = true → k ≤ ft) →
      tabStep H payeeSigVerify st₁ (.earlyCloseWithPayeeSig a.spec.id finalTick finalPreimage eraClose sig) = some stClosed →
      ∃ c ∈ stClosed.closed, c.spec = a.spec ∧ k * a.spec.unitPrice ≤ c.payout) := by
  have hFind : findById (fun x => x.spec.id) a.spec.id st₁.active = some a :=
    findById_of_mem (fun x => x.spec.id) st₁.active hInv.activeUnique hMem
  constructor
  · by_cases hGt : a.highestClaimedTick < k
    · let f : ActiveAllowance D → ActiveAllowance D :=
        fun x => { x with highestClaimedTick := k, highestClaimedPreimage := preimage }
      let stClaim : TabState D := { st₁ with active := updateById (fun x => x.spec.id) a.spec.id f st₁.active }
      have hStep : tabStep H payeeSigVerify st₁ (.payeeClaimVoucher a.spec.id k preimage eraClaim) = some stClaim := by
        dsimp only [tabStep]
        rw [hFind]
        simp only [hBeforeDeadline, hk, hPre, and_self, ↓reduceIte, hGt]
        rfl
      refine ⟨stClaim, hStep, fun acts stEnd hRun => ?_⟩
      have hInvC := tab_step_preserves_invariant H payeeSigVerify hInv hStep
      have hProt : PayeeClaimProtected a.spec k stClaim :=
        Or.inl ⟨f a, mem_updateById_of_find (fun x => x.spec.id) a.spec.id f st₁.active hFind, rfl, Nat.le_refl k⟩
      exact payeeClaimProtected_trace H payeeSigVerify acts hInvC hProt hRun
    · have hStep : tabStep H payeeSigVerify st₁ (.payeeClaimVoucher a.spec.id k preimage eraClaim) = some st₁ := by
        dsimp only [tabStep]
        rw [hFind]
        simp only [hBeforeDeadline, hk, hPre, and_self, ↓reduceIte, hGt]
      refine ⟨st₁, hStep, fun acts stEnd hRun => ?_⟩
      have hProt : PayeeClaimProtected a.spec k st₁ :=
        Or.inl ⟨a, hMem, rfl, by omega⟩
      exact payeeClaimProtected_trace H payeeSigVerify acts hInv hProt hRun
  · intro finalTick finalPreimage eraClose sig stClosed hHonestSig hClose
    dsimp only [tabStep] at hClose
    rw [hFind] at hClose
    dsimp only at hClose
    split at hClose
    · rename_i hCond
      injection hClose with hEq
      subst hEq
      have hkLe : k ≤ finalTick := hHonestSig finalTick finalPreimage sig hCond.2.2.2.2
      refine ⟨_, List.Mem.head _, rfl, Nat.mul_le_mul_right a.spec.unitPrice hkLe⟩
    · cases hClose

/-! ## 6. Bounded Lockup for Crashed or Silent Workers -/

/-- **Crashed Worker Lockup Bounded (`crashed_worker_lockup_bounded`)**:
    For ANY active allowance `a ∈ st.active` with cap `b = a.spec.cap` and rolling expiry `eraTtl`,
    even if the worker crashes or withholds all messages forever, invoking `expireReclaim` at
    `era = a.spec.eraTtl + a.spec.claimGrace + 1` ALWAYS succeeds with zero worker interaction,
    preserves `TabInvariant`, settles `claimed = a.highestClaimedTick * a.spec.unitPrice ≤ b`,
    removes `a.spec.id` from `active`, and returns `b - claimed` directly to `availableBudget`. -/
theorem crashed_worker_lockup_bounded {D Sig : Type} [DecidableEq D]
    (H : D → D) (payeeSigVerify : Nat → Nat → Nat → D → Sig → Bool)
    (st : TabState D) (a : ActiveAllowance D)
    (hInv : TabInvariant H st)
    (hMem : a ∈ st.active) :
    let era := a.spec.eraTtl + a.spec.claimGrace + 1
    let claimed := a.highestClaimedTick * a.spec.unitPrice
    ∃ st' : TabState D,
      tabStep H payeeSigVerify st (.expireReclaim a.spec.id era) = some st' ∧
      TabInvariant H st' ∧
      claimed ≤ a.spec.cap ∧
      st'.availableBudget = st.availableBudget + (a.spec.cap - claimed) ∧
      (∀ a' ∈ st'.active, a'.spec.id ≠ a.spec.id) := by
  intro era claimed
  have hFind : findById (fun x => x.spec.id) a.spec.id st.active = some a :=
    findById_of_mem (fun x => x.spec.id) st.active hInv.activeUnique hMem
  have hPast : a.spec.claimDeadline < era := by
    show a.spec.eraTtl + a.spec.claimGrace < a.spec.eraTtl + a.spec.claimGrace + 1
    omega
  obtain ⟨hTickLe, _, _, _⟩ := hInv.activeWf a hMem
  have hClaimedLe : claimed ≤ a.spec.cap := mul_le_cap a.spec hTickLe
  let closedRec : ClosedAllowance D :=
    { spec := a.spec
      finalTick := a.highestClaimedTick
      payout := claimed
      slackReclaimed := a.spec.cap - claimed
      reason := .expiredReclaim }
  let st' : TabState D :=
    { st with
      settledSpent := st.settledSpent + claimed
      active := removeById (fun x => x.spec.id) a.spec.id st.active
      closed := closedRec :: st.closed }
  have hStep : tabStep H payeeSigVerify st (.expireReclaim a.spec.id era) = some st' := by
    dsimp only [tabStep]
    rw [hFind]
    simp only [hPast, ↓reduceIte]
    rfl
  have hInv' := tab_step_preserves_invariant H payeeSigVerify hInv hStep
  have hSumRem : lockedBudget st' + a.spec.cap = lockedBudget st :=
    sumBy_removeById (fun x => x.spec.id) (fun x => x.spec.cap) a.spec.id st.active a hFind
  have hAvail : st'.availableBudget = st.availableBudget + (a.spec.cap - claimed) := by
    unfold TabState.availableBudget
    have hBound := hInv.budgetBound
    have hStSettled : st'.settledSpent = st.settledSpent + claimed := rfl
    have hStTotal : st'.totalBudget = st.totalBudget := rfl
    omega
  refine ⟨st', hStep, hInv', hClaimedLe, hAvail, fun a' ha' =>
    mem_removeById_ne (fun x => x.spec.id) a.spec.id st.active hInv.activeUnique ha'⟩

/-! ## 7. Negative Separation Tooth: Unilateral Worker Stitch Breaks Spend Conservation -/

/-- Broken variant of `tabStep` where `earlyCloseWithPayeeSig` mistakenly checks the **worker's**
    signature (`workerSigVerify a.spec.worker ...`) instead of the bound payee's signature. -/
def insecureWorkerStitchStep {D Sig : Type} [DecidableEq D]
    (H : D → D)
    (workerSigVerify : Nat → Nat → Nat → D → Sig → Bool)
    (st : TabState D) : TabAction D Sig → Option (TabState D)
  | .earlyCloseWithPayeeSig aid finalTick finalPreimage eraNow sig =>
    match findById (fun a => a.spec.id) aid st.active with
    | none => none
    | some a =>
      if eraNow ≤ a.spec.claimDeadline ∧
          a.highestClaimedTick ≤ finalTick ∧
          finalTick ≤ a.spec.maxTicks ∧
          iterHash H finalTick finalPreimage = a.spec.payRoot ∧
          workerSigVerify a.spec.worker aid finalTick finalPreimage sig = true then
        let payout := finalTick * a.spec.unitPrice
        let slack := a.spec.cap - payout
        let closedRec : ClosedAllowance D :=
          { spec := a.spec
            finalTick := finalTick
            payout := payout
            slackReclaimed := slack
            reason := .earlyPayeeSigned }
        some
          { st with
            settledSpent := st.settledSpent + payout
            active := removeById (fun x => x.spec.id) aid st.active
            closed := closedRec :: st.closed }
      else
        none
  | act => tabStep H workerSigVerify st act

/-- Concrete signature model for the negative separation tooth: a signature carries `(signer, aid, ft)`
    and verifies iff `signer = expectedParty` and the bound fields match. -/
def demoSigVerify (expectedParty aid finalTick : Nat) (_preimage : Nat)
    (sig : Nat × Nat × Nat) : Bool :=
  decide (sig.1 = expectedParty ∧ sig.2.1 = aid ∧ sig.2.2 = finalTick)

/-- Simple concrete hash step `H(x) = x + 1` for the explicit 4-step counterexample trace. -/
def demoHash (x : Nat) : Nat := x + 1

/-- **Negative Separation Tooth (`unilateral_worker_stitch_breaks_conservation`)**:
    Explicit 4-step trace proving that if `EarlyClose` trusts the worker's signature alone
    without the payee's co-signature:
    - Step 1: `Tab` (`totalBudget = cap = 100`) grants allowance `0` (`cap = 100`) to `W₁` for `payee₁`.
    - Step 2: Malicious `W₁` spends all `10` ticks (`cap = 100`) off-chain at `payee₁`, giving
      `payee₁` a cryptographically valid PayWord voucher (`iterHash demoHash 10 0 = payRoot₁`).
    - Step 3: Malicious `W₁` unilaterally signs `EarlyClose(aid = 0, finalTick = 0)` with its own
      key; `insecureWorkerStitchStep` accepts it and restores `availableBudget = 100`!
    - Step 4: `Tab` re-grants allowance `1` (`cap = 100`) to `W₂` for `payee₂`, who spends all
      `10` ticks (`cap = 100`) at `payee₂` (`iterHash demoHash 10 100 = payRoot₂`).
    Result: `payee₁` and `payee₂` hold two distinct, cryptographically valid vouchers totaling
    `2 * cap = 200 > 100 = totalBudget`, breaking spend conservation!
    Meanwhile, under the real `tabStep` requiring `payee₁`'s signature, Step 3 is rejected (`none`). -/
theorem unilateral_worker_stitch_breaks_conservation :
    ∃ (st1 st2 st3 : TabState Nat) (a1 a2 : ActiveAllowance Nat),
      -- Step 1: Grant cap = 100 to W1 (101) for payee 1 (allowance id 0)
      insecureWorkerStitchStep demoHash demoSigVerify (TabState.init 100 50)
          (.grant 1 101 10 10 30 5 (iterHash demoHash 10 0) 1) = some st1 ∧
      a1 ∈ st1.active ∧ a1.spec.id = 0 ∧ a1.spec.payee = 1 ∧ a1.spec.cap = 100 ∧
      -- Step 2: W1 delivers valid full-cap PayWord voucher (10 ticks = 100) to payee 1
      iterHash demoHash 10 0 = a1.spec.payRoot ∧
      -- Step 3 (broken): Worker-only unilateral stitch finalTick=0 succeeds and frees cap = 100 back to Tab
      insecureWorkerStitchStep demoHash demoSigVerify st1
          (.earlyCloseWithPayeeSig 0 0 (iterHash demoHash 10 0) 2 (101, 0, 0)) = some st2 ∧
      st2.availableBudget = 100 ∧
      -- Step 3 (real): Real tabStep requiring payee 1's signature REJECTS worker 1's unilateral stitch
      tabStep demoHash demoSigVerify st1
          (.earlyCloseWithPayeeSig 0 0 (iterHash demoHash 10 0) 2 (101, 0, 0)) = none ∧
      -- Step 4: Tab re-grants cap = 100 to W2 (102) for payee 2 (allowance id 1), who delivers valid full-cap voucher
      insecureWorkerStitchStep demoHash demoSigVerify st2
          (.grant 2 102 10 10 30 5 (iterHash demoHash 10 100) 3) = some st3 ∧
      a2 ∈ st3.active ∧ a2.spec.id = 1 ∧ a2.spec.payee = 2 ∧ a2.spec.cap = 100 ∧
      a1.spec.id ≠ a2.spec.id ∧
      iterHash demoHash 10 100 = a2.spec.payRoot ∧
      -- Conservation broken: combined valid payee claims = 2 * cap > cap = totalBudget!
      10 * a1.spec.unitPrice + 10 * a2.spec.unitPrice = 2 * 100 ∧
      2 * 100 > st3.totalBudget := by
  let payRoot1 := iterHash demoHash 10 0
  let payRoot2 := iterHash demoHash 10 100
  let spec1 : AllowanceSpec Nat :=
    { id := 0, payee := 1, worker := 101, unitPrice := 10, maxTicks := 10,
      eraTtl := 30, claimGrace := 5, payRoot := payRoot1 }
  let a1 : ActiveAllowance Nat :=
    { spec := spec1, highestClaimedTick := 0, highestClaimedPreimage := payRoot1 }
  let c1 : ClosedAllowance Nat :=
    { spec := spec1, finalTick := 0, payout := 0, slackReclaimed := 100,
      reason := .earlyPayeeSigned }
  let spec2 : AllowanceSpec Nat :=
    { id := 1, payee := 2, worker := 102, unitPrice := 10, maxTicks := 10,
      eraTtl := 30, claimGrace := 5, payRoot := payRoot2 }
  let a2 : ActiveAllowance Nat :=
    { spec := spec2, highestClaimedTick := 0, highestClaimedPreimage := payRoot2 }
  let st1 : TabState Nat :=
    { totalBudget := 100, eraExpiry := 50, settledSpent := 0, active := [a1], closed := [], nextId := 1 }
  let st2 : TabState Nat :=
    { totalBudget := 100, eraExpiry := 50, settledSpent := 0, active := [], closed := [c1], nextId := 1 }
  let st3 : TabState Nat :=
    { totalBudget := 100, eraExpiry := 50, settledSpent := 0, active := [a2], closed := [c1], nextId := 2 }
  exact ⟨st1, st2, st3, a1, a2,
    by decide, List.Mem.head _, rfl, rfl, rfl,
    rfl,
    by decide, rfl,
    by decide,
    by decide, List.Mem.head _, rfl, rfl, rfl,
    by decide, rfl,
    by decide, by decide⟩

end Qsag.Cred.TabAllowance
end

#verify_kernel Qsag.Cred.TabAllowance.payword_chain_trichotomy
#verify_kernel Qsag.Cred.TabAllowance.payword_chain_sound_or_collision
#verify_kernel Qsag.Cred.TabAllowance.payword_chain_k_le_or_collision
#verify_kernel Qsag.Cred.TabAllowance.payword_distinct_preimages_collision

#verify_constructive Qsag.Cred.TabAllowance.payword_incremental_sound
#verify_constructive Qsag.Cred.TabAllowance.tab_step_preserves_invariant
#verify_constructive Qsag.Cred.TabAllowance.tab_conservation_invariant
#verify_constructive Qsag.Cred.TabAllowance.total_payee_payout_le_total_budget
#verify_constructive Qsag.Cred.TabAllowance.honest_payee_never_underpaid
#verify_constructive Qsag.Cred.TabAllowance.crashed_worker_lockup_bounded
#verify_constructive Qsag.Cred.TabAllowance.unilateral_worker_stitch_breaks_conservation

#tooth_pair Qsag.Cred.TabAllowance.tab_conservation_invariant vs
  Qsag.Cred.TabAllowance.unilateral_worker_stitch_breaks_conservation
