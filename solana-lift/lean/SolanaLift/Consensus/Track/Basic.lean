import Svm.Spec.Chain
import Svm.Proof.Lib.Post

/-!
# The lattice hash relation and the slot's own steps

`Tracks b b'` (see `SolanaLift.Consensus.Track`) and its algebra: the lanes of
`Svm.LtHash.lanes`, sums over covering lists, `Tracks.refl`, `Tracks.trans`, one write
(`Tracks.put`), and the steps of a slot outside the epoch transition: the sysvar updates of
`Svm.SlotBank.prepare`, committing transactions, the Alpenglow footer and finalization.
-/

set_option autoImplicit false

namespace SolanaLift.Consensus.Track

open Svm

/-- Lane `i` of a lattice hash, as `Svm.LtHash.lanes` reads it. -/
def lane (h : ByteArray) (i : Nat) : Nat := (h.get! (2 * i)).toNat + 256 * (h.get! (2 * i + 1)).toNat

/-- Lane `i` of the lattice hash of what an address holds (an absent account hashes to zero). -/
def term (k : Svm.Pubkey) (a : Option Svm.Account) (i : Nat) : Int :=
  lane (Svm.LtHash.ofAccount k (a.getD Svm.emptyAccount)) i

/-- The fields `Svm.SlotBank.child` sets and block execution keeps. -/
structure Frame (b b' : Svm.SlotBank) : Prop where
  parentStore : b'.parentStore = b.parentStore
  parentBankHash : b'.parentBankHash = b.parentBankHash
  slot : b'.slot = b.slot
  parentSlot : b'.parentSlot = b.parentSlot
  hardForks : b'.hardForks = b.hardForks

/-- `b'` is `b` after writes that kept the lattice hash in step with the accounts. -/
structure Tracks (b b' : Svm.SlotBank) : Prop where
  frame : Frame b b'
  size : b.lthash.size = 2048 → b'.lthash.size = 2048
  lanes : ∃ K : List Svm.Pubkey, K.Nodup ∧ (∀ k, b'.account k ≠ b.account k → k ∈ K) ∧
    ∀ i, i < 1024 → (lane b'.lthash i : Int) =
      ((lane b.lthash i : Int) + (K.map fun k => term k (b'.account k) i - term k (b.account k) i).sum) % 65536

/-! ## Lanes of `Svm.LtHash.lanes` -/

/-- A byte of a `ByteArray` after `push`. -/
theorem get!_push (a : ByteArray) (x : UInt8) (j : Nat) :
    (a.push x).get! j = if j = a.size then x else a.get! j := by
  have e : ∀ c : ByteArray, c.get! j = c[j]! := by
    intro c
    by_cases h : j < c.size
    · simp [ByteArray.get!, h, getElem!_pos, ByteArray.getElem_eq_getElem_data]
    · simp [ByteArray.get!, h, getElem!_neg]
  rw [e, e, ByteArray.getElem!_push]

/-- A lane is a 16-bit value. -/
theorem lane_lt (h : ByteArray) (i : Nat) : lane h i < 65536 := by
  have h1 := (h.get! (2 * i)).toNat_lt
  have h2 := (h.get! (2 * i + 1)).toNat_lt
  unfold lane
  omega

/-- The step of `Svm.LtHash.lanes`: lane `i` of the combination, as two bytes. -/
def lanesStep (f : Nat → Nat → Nat) (a b : ByteArray) (acc : ByteArray) (i : Nat) : ByteArray :=
  let x := f ((a.get! (2 * i)).toNat + 256 * (a.get! (2 * i + 1)).toNat)
             ((b.get! (2 * i)).toNat + 256 * (b.get! (2 * i + 1)).toNat) % 65536
  (acc.push (UInt8.ofNat (x % 256))).push (UInt8.ofNat (x / 256))

/-- The bytes `Svm.LtHash.lanes` writes for the first `n` lanes. -/
theorem lanes_fold (f : Nat → Nat → Nat) (a b : ByteArray) (n : Nat) :
    ((List.range n).foldl (lanesStep f a b) ByteArray.empty).size = 2 * n ∧
      ∀ i, i < n → lane ((List.range n).foldl (lanesStep f a b) ByteArray.empty) i =
        f (lane a i) (lane b i) % 65536 := by
  induction n with
  | zero => exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ n ih =>
    obtain ⟨hs, hl⟩ := ih
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range n).foldl (lanesStep f a b) ByteArray.empty = r at hs hl
    refine ⟨by simp only [lanesStep, ByteArray.size_push, hs]; omega, fun i hi => ?_⟩
    unfold lanesStep lane
    rw [get!_push, get!_push, get!_push, get!_push]
    simp only [ByteArray.size_push, hs]
    by_cases e : i = n
    · subst e
      have hx := Nat.mod_lt (f (lane a i) (lane b i)) (show 65536 > 0 by decide)
      simp only [lane] at hx ⊢
      simp only [show 2 * i ≠ 2 * i + 1 by omega, ite_false, ite_true, UInt8.toNat_ofNat']
      omega
    · have hl' := hl i (by omega)
      unfold lane at hl'
      simp only [show 2 * i ≠ 2 * n + 1 by omega, show 2 * i ≠ 2 * n by omega,
        show 2 * i + 1 ≠ 2 * n + 1 by omega, show 2 * i + 1 ≠ 2 * n by omega, ite_false]
      exact hl'

/-- `Svm.LtHash.lanes` writes 1024 lanes. -/
theorem lanes_size (f : Nat → Nat → Nat) (a b : ByteArray) : (Svm.LtHash.lanes f a b).size = 2048 :=
  (lanes_fold f a b 1024).1

/-- Lane `i` of `Svm.LtHash.lanes f a b` is `f` of the two lanes, modulo `2^16`. -/
theorem lane_lanes (f : Nat → Nat → Nat) (a b : ByteArray) (i : Nat) (hi : i < 1024) :
    lane (Svm.LtHash.lanes f a b) i = f (lane a i) (lane b i) % 65536 :=
  (lanes_fold f a b 1024).2 i hi

/-- Lane `i` of the sum of two lattice hashes. -/
theorem lane_add (a b : ByteArray) (i : Nat) (hi : i < 1024) :
    lane (Svm.LtHash.add a b) i = (lane a i + lane b i) % 65536 :=
  lane_lanes _ a b i hi

/-- Lane `i` of the difference of two lattice hashes. -/
theorem lane_sub (a b : ByteArray) (i : Nat) (hi : i < 1024) :
    lane (Svm.LtHash.sub a b) i = (lane a i + 65536 - lane b i) % 65536 :=
  lane_lanes _ a b i hi

/-- `Svm.LtHash.update` returns a 2048-byte hash. -/
theorem update_size (h : ByteArray) (k : Svm.Pubkey) (old new : Svm.Account) :
    (Svm.LtHash.update h k old new).size = 2048 := by
  unfold Svm.LtHash.update Svm.LtHash.add
  exact lanes_size (· + ·) _ _

/-- Lane `i` after `Svm.LtHash.update`: the old account's lane taken away, the new one's added. -/
theorem lane_update (h : ByteArray) (k : Svm.Pubkey) (old new : Svm.Account) (i : Nat) (hi : i < 1024) :
    (lane (Svm.LtHash.update h k old new) i : Int) =
      ((lane h i : Int) + (lane (Svm.LtHash.ofAccount k new) i - lane (Svm.LtHash.ofAccount k old) i)) % 65536 := by
  unfold Svm.LtHash.update
  rw [lane_add _ _ i hi, lane_sub _ _ i hi]
  have := lane_lt (Svm.LtHash.ofAccount k old) i
  omega

/- Unfolding these in a definitional check evaluates `List.range 1024` and BLAKE3; the proofs
below reason about them through the lemmas above. -/
attribute [local irreducible] Svm.LtHash.update Svm.LtHash.add Svm.LtHash.sub Svm.LtHash.lanes
  Svm.LtHash.ofAccount Svm.LtHash.zero

/-! ## Sums over covering lists -/

/-- A permutation keeps an integer sum. -/
theorem sum_perm_int {l₁ l₂ : List Int} (p : l₁.Perm l₂) : l₁.sum = l₂.sum := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp only [List.sum_cons, ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Dropping zero terms keeps a sum. -/
theorem sum_filter_ne_zero {α : Type} (f : α → Int) (L : List α) :
    (L.map f).sum = ((L.filter fun k => decide (f k ≠ 0)).map f).sum := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : f x = 0
    · simp [hx, ih]
    · simp [hx, ih]

/-- A sum over a duplicate-free list that holds every point where `f` is not zero does not depend
on the list. -/
theorem sum_cover {α : Type} [DecidableEq α] (f : α → Int) {L₁ L₂ : List α} (n₁ : L₁.Nodup) (n₂ : L₂.Nodup)
    (c₁ : ∀ k, f k ≠ 0 → k ∈ L₁) (c₂ : ∀ k, f k ≠ 0 → k ∈ L₂) :
    (L₁.map f).sum = (L₂.map f).sum := by
  rw [sum_filter_ne_zero f L₁, sum_filter_ne_zero f L₂]
  apply sum_perm_int
  apply List.Perm.map
  rw [List.perm_ext_iff_of_nodup (n₁.sublist (List.filter_sublist)) (n₂.sublist (List.filter_sublist))]
  intro k
  simp only [List.mem_filter, decide_eq_true_eq]
  exact ⟨fun ⟨_, h⟩ => ⟨c₂ k h, h⟩, fun ⟨_, h⟩ => ⟨c₁ k h, h⟩⟩

/-- The change of lane `i` of address `k`'s term from `b` to `b'`. -/
def delta (b b' : SlotBank) (i : Nat) (k : Pubkey) : Int := term k (b'.account k) i - term k (b.account k) i

/-- An address whose account did not change contributes nothing. -/
theorem delta_eq_zero {b b' : SlotBank} {i : Nat} {k : Pubkey} (h : b'.account k = b.account k) :
    delta b b' i k = 0 := by
  simp [delta, h]

/-- Every duplicate-free list that holds the changed addresses gives the same sum. -/
theorem sum_delta_cover {b b' : SlotBank} (i : Nat) {L₁ L₂ : List Pubkey} (n₁ : L₁.Nodup) (n₂ : L₂.Nodup)
    (c₁ : ∀ k, b'.account k ≠ b.account k → k ∈ L₁) (c₂ : ∀ k, b'.account k ≠ b.account k → k ∈ L₂) :
    (L₁.map (delta b b' i)).sum = (L₂.map (delta b b' i)).sum :=
  sum_cover _ n₁ n₂ (fun k h => c₁ k fun e => h (delta_eq_zero e)) (fun k h => c₂ k fun e => h (delta_eq_zero e))

/-- A sum of pointwise sums. -/
theorem sum_map_add_int {α : Type} (f g : α → Int) (L : List α) :
    (L.map fun k => f k + g k).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

/-! ## The relation -/

/-- Nothing changed. -/
theorem Tracks.refl (b : Svm.SlotBank) : Tracks b b := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, id, [], List.nodup_nil, fun k h => absurd rfl h, fun i _ => ?_⟩
  have := lane_lt b.lthash i
  simp only [List.map_nil, List.sum_nil, Int.add_zero]
  omega

/-- Two runs of writes that each kept the lattice hash in step compose. -/
theorem Tracks.trans {a b c : Svm.SlotBank} : Tracks a b → Tracks b c → Tracks a c := by
  intro ⟨f₁, s₁, K₁, n₁, c₁, l₁⟩ ⟨f₂, s₂, K₂, n₂, c₂, l₂⟩
  refine ⟨⟨f₂.1.trans f₁.1, f₂.2.trans f₁.2, f₂.3.trans f₁.3, f₂.4.trans f₁.4, f₂.5.trans f₁.5⟩,
    s₂ ∘ s₁, K₁ ++ K₂.filter (· ∉ K₁), ?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨n₁, n₂.sublist List.filter_sublist, ?_⟩
    intro x hx y hy e
    subst e
    simp only [List.mem_filter, decide_eq_true_eq] at hy
    exact hy.2 hx
  · intro k hk
    rw [List.mem_append, List.mem_filter, decide_eq_true_eq]
    by_cases h₁ : k ∈ K₁
    · exact .inl h₁
    · refine .inr ⟨c₂ k fun e => ?_, h₁⟩
      exact h₁ (c₁ k fun e' => hk (e.trans e'))
  · intro i hi
    have nU : (K₁ ++ K₂.filter (· ∉ K₁)).Nodup := by
      rw [List.nodup_append]
      refine ⟨n₁, n₂.sublist List.filter_sublist, ?_⟩
      intro x hx y hy e
      subst e
      simp only [List.mem_filter, decide_eq_true_eq] at hy
      exact hy.2 hx
    have cU₁ : ∀ k, b.account k ≠ a.account k → k ∈ K₁ ++ K₂.filter (· ∉ K₁) :=
      fun k h => List.mem_append_left _ (c₁ k h)
    have cU₂ : ∀ k, c.account k ≠ b.account k → k ∈ K₁ ++ K₂.filter (· ∉ K₁) := by
      intro k h
      rw [List.mem_append, List.mem_filter, decide_eq_true_eq]
      by_cases h₁ : k ∈ K₁
      · exact .inl h₁
      · exact .inr ⟨c₂ k h, h₁⟩
    have l₁ : ∀ i, i < 1024 → (lane b.lthash i : Int) = ((lane a.lthash i : Int) + (K₁.map (delta a b i)).sum) % 65536 := l₁
    have l₂ : ∀ i, i < 1024 → (lane c.lthash i : Int) = ((lane b.lthash i : Int) + (K₂.map (delta b c i)).sum) % 65536 := l₂
    show (lane c.lthash i : Int) = ((lane a.lthash i : Int) + ((K₁ ++ K₂.filter (· ∉ K₁)).map (delta a c i)).sum) % 65536
    have split : ((K₁ ++ K₂.filter (· ∉ K₁)).map (delta a c i)).sum =
        ((K₁ ++ K₂.filter (· ∉ K₁)).map (delta a b i)).sum + ((K₁ ++ K₂.filter (· ∉ K₁)).map (delta b c i)).sum := by
      rw [← sum_map_add_int]
      congr 1
      apply List.map_congr_left
      intro k _
      simp only [delta]
      omega
    rw [split, ← sum_delta_cover i n₁ nU c₁ cU₁, ← sum_delta_cover i n₂ nU c₂ cU₂, l₂ i hi, l₁ i hi]
    omega

/-- A bank that agrees with `x` on the accounts, the lattice hash and the frame fields tracks
whatever `x` does. -/
theorem Tracks.congr {b x y : SlotBank} (h : Tracks b x) (hs : y.parentStore = x.parentStore)
    (hc : y.changes = x.changes) (hl : y.lthash = x.lthash) (hp : y.parentBankHash = x.parentBankHash)
    (hsl : y.slot = x.slot) (hps : y.parentSlot = x.parentSlot) (hf : y.hardForks = x.hardForks) :
    Tracks b y := by
  have ha : y.account = x.account := by
    funext k
    simp only [SlotBank.account, hs, hc]
  obtain ⟨⟨f₁, f₂, f₃, f₄, f₅⟩, s, l⟩ := h
  exact ⟨⟨hs.trans f₁, hp.trans f₂, hsl.trans f₃, hps.trans f₄, hf.trans f₅⟩, hl ▸ s, ha ▸ hl ▸ l⟩

/-- A record update of the fields block execution may change without a write leaves the
relation alone. -/
theorem Tracks.upd {b x : SlotBank} (h : Tracks b x) (features : FeatureSet) (rent : RentSysvar)
    (epochSchedule : EpochSchedule) (slotParamsDefault : SlotParams) (blockhashQueue : Array (ByteArray × Nat))
    (feeRateGovernor : FeeRateGovernor) (lamportsPerSignature capitalization parentSignatureCount : Nat)
    (leaderStakes : Array VoteStake) (epochStakes : EpochStakes) (epochInputs : Epoch.Inputs)
    (cost : CostTracker) (processed : ProcessedSet) (signatureCount executionFees priorityFees : Nat) :
    Tracks b { x with
      features := features, rent := rent, epochSchedule := epochSchedule,
      slotParamsDefault := slotParamsDefault, blockhashQueue := blockhashQueue, feeRateGovernor := feeRateGovernor,
      lamportsPerSignature := lamportsPerSignature, capitalization := capitalization,
      parentSignatureCount := parentSignatureCount, leaderStakes := leaderStakes, epochStakes := epochStakes,
      epochInputs := epochInputs, cost := cost, processed := processed, signatureCount := signatureCount,
      executionFees := executionFees, priorityFees := priorityFees } :=
  h.congr rfl rfl rfl rfl rfl rfl rfl

/-- **One write.** `Svm.SlotBank.put` keeps the lattice hash in step with the accounts: lane `i`
moves by the written address's new term minus its old one. -/
theorem Tracks.put (b : Svm.SlotBank) (k : Svm.Pubkey) (a : Svm.Account) : Tracks b (b.put k a) := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ => update_size .., [k], List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩, ?_, ?_⟩
  · intro q hq
    rw [SlotBank.account_put] at hq
    by_cases e : q = k
    · exact List.mem_singleton.2 e
    · exact absurd (ite_eq_right_iff.2 fun h => absurd h e) hq
  · intro i hi
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero, term,
      SlotBank.account_put, ite_true]
    exact lane_update _ _ _ _ i hi

/-- `Tracks.put` after a run of writes. -/
theorem Tracks.put_right {b x : SlotBank} (h : Tracks b x) (k : Pubkey) (a : Account) : Tracks b (x.put k a) :=
  h.trans (Tracks.put x k a)

/-- `Svm.SlotBank.putTracked` is a `put` and a capitalization update. -/
theorem Tracks.putTracked (b : SlotBank) (k : Pubkey) (a : Account) : Tracks b (b.putTracked k a) :=
  (Tracks.put b k a).upd ..

/-- `Tracks.putTracked` after a run of writes. -/
theorem Tracks.putTracked_right {b x : SlotBank} (h : Tracks b x) (k : Pubkey) (a : Account) :
    Tracks b (x.putTracked k a) :=
  h.trans (Tracks.putTracked x k a)

/-- `Svm.SlotBank.setSysvar` is a `putTracked`. -/
theorem Tracks.setSysvar (b : SlotBank) (k : Pubkey) (d : ByteArray) : Tracks b (b.setSysvar k d) :=
  Tracks.putTracked ..

/-- `Tracks.setSysvar` after a run of writes. -/
theorem Tracks.setSysvar_right {b x : SlotBank} (h : Tracks b x) (k : Pubkey) (d : ByteArray) :
    Tracks b (x.setSysvar k d) :=
  h.trans (Tracks.setSysvar x k d)

/-- Closes `Tracks b T` when `T` is built from banks the context already relates to `b` by
writes (`put`, `putTracked`, `setSysvar`) and record updates of the other fields. -/
scoped syntax "tracks_step" : tactic
scoped macro_rules | `(tactic| tracks_step) => `(tactic| with_reducible apply Tracks.upd)
scoped macro_rules | `(tactic| tracks_step) => `(tactic| with_reducible apply Tracks.setSysvar_right)
scoped macro_rules | `(tactic| tracks_step) => `(tactic| with_reducible apply Tracks.putTracked_right)
scoped macro_rules | `(tactic| tracks_step) => `(tactic| with_reducible apply Tracks.put_right)
scoped macro_rules | `(tactic| tracks_step) => `(tactic| with_reducible exact Tracks.refl _)
scoped macro_rules | `(tactic| tracks_step) => `(tactic| assumption)

/-- Closes `Tracks b T` when `T` is built from banks the context already relates to `b` by
writes (`put`, `putTracked`, `setSysvar`, and the steps added to `tracks_step`) and record
updates of the other fields. -/
scoped macro "tracks" : tactic => `(tactic| (
  iterate 40 (try tracks_step)
  done))

/-- Closes `Tracks b b'` from `h : f b = some b'` when `f` only writes accounts and updates
other fields (the shape of `SameCache`'s `same_cache`). -/
scoped macro "tracks_opt " h:ident : tactic => `(tactic| (
  simp only [bind, Option.bind, pure] at $h:ident
  iterate 10 (all_goals (try (dsimp only at $h:ident)); all_goals (try (split at $h:ident)))
  all_goals (try (dsimp only at $h:ident))
  all_goals (try (simp only [Option.some.injEq, reduceCtorEq] at $h:ident))
  all_goals (try subst $h:ident)
  iterate 6 (all_goals (try split))
  all_goals tracks))

/-- `Svm.Post` of a computation that returns a bank related to `b`. -/
abbrev PostTracks {ε : Type} (b : SlotBank) (m : Except ε SlotBank) : Prop := Post (fun b' => Tracks b b') m

/-! ## Preparing the bank

Each theorem from here on states `Tracks` from the bank a step starts with to the bank it
returns (for a step in `Except`, `PostTracks`: every bank it can return). -/

namespace Slot

open SlotBank

/-- `fd_runtime_new_fee_rate_governor_derived` writes no account. -/
theorem deriveFeeRate (b : SlotBank) : Tracks b b.deriveFeeRate := by
  unfold SlotBank.deriveFeeRate
  simp only []
  split <;> tracks

/-- The clock sysvar update of a new slot (`fd_sysvar_clock_update_slot`) writes through `setSysvar`. -/
theorem updateClock {b b' : SlotBank} (h : b.updateClock = some b') : Tracks b b' := by
  unfold SlotBank.updateClock at h
  tracks_opt h

/-- `fd_sysvar_slot_hashes_update` writes through `setSysvar` and `putTracked`. -/
theorem updateSlotHashes {b b' : SlotBank} (h : b.updateSlotHashes = some b') : Tracks b b' := by
  unfold SlotBank.updateSlotHashes at h
  tracks_opt h

/-- `fd_sysvar_last_restart_slot_update` writes through `setSysvar`. -/
theorem updateLastRestartSlot (b : SlotBank) : Tracks b b.updateLastRestartSlot := by
  unfold SlotBank.updateLastRestartSlot
  simp only []
  split <;> tracks

/-- The slot sysvar updates before execution (`fd_runtime_block_sysvar_update_pre_execute`). -/
theorem prepare {b b' : SlotBank} (h : b.prepare = some b') : Tracks b b' := by
  unfold SlotBank.prepare at h
  simp only [bind, Option.bind, pure] at h
  split at h
  · simp at h
  · rename_i b1 h1
    dsimp only at h
    split at h
    · simp at h
    · rename_i b2 h2
      simp only [Option.some.injEq] at h
      subst h
      exact ((deriveFeeRate b).trans (updateClock h1)).trans
        ((updateSlotHashes h2).trans (updateLastRestartSlot b2))

/-- `takeEpoch b e` copies `e`'s accounts and lattice hash onto `b`. -/
theorem takeEpoch {b e : SlotBank} (h : Tracks b e) : Tracks b (b.takeEpoch e) :=
  h.congr h.frame.parentStore.symm rfl rfl h.frame.parentBankHash.symm h.frame.slot.symm
    h.frame.parentSlot.symm h.frame.hardForks.symm

/-! ## Committing transactions -/

/-- Storing a successful transaction's writable accounts one by one. -/
theorem foldl_commitStep (keys : Array Pubkey) (writable : Array Bool) (after : Array Account) :
    ∀ (l : List Nat) (b x : SlotBank), Tracks b x → Tracks b (l.foldl (commitStep keys writable after) x) := by
  intro l
  induction l with
  | nil => intro b x h; exact h
  | cons i rest ih =>
    intro b x h
    rw [List.foldl_cons]
    apply ih
    unfold SlotBank.commitStep
    split
    · exact h.put_right ..
    · exact h

/-- What a failed transaction stores: its advanced nonce account and its charged fee payer. -/
theorem rollback (b : SlotBank) (p : PaidTxn) : Tracks b (b.rollback p) := by
  unfold SlotBank.rollback
  simp only []
  repeat' split
  all_goals tracks

/-- `fd_runtime_commit_txn`'s account writes, for every kind of outcome. -/
theorem commitAccounts (b : SlotBank) (n : Nat) (o : TxnOutcome) : Tracks b (b.commitAccounts n o) := by
  unfold SlotBank.commitAccounts
  have := rollback b
  split
  · exact Tracks.refl b
  · tracks
  · exact (rollback b _).upd ..
  · exact (rollback b _).upd ..
  · exact (foldl_commitStep _ _ _ _ b b (Tracks.refl b)).upd ..

/-- Committing a transaction (cost tracking and the status cache write no account). -/
theorem commit {b next : SlotBank} {tx : Txn} {o : TxnOutcome} (h : b.commit tx o = .ok next) :
    Tracks b next := by
  unfold SlotBank.commit at h
  have hc := commitAccounts b tx.numSignatures o
  revert h
  split
  · intro h; simp at h
  · rename_i a _
    cases hr : b.cost.tryAdd b.features b.slotParams
      ((List.range a.keys.size).filterMap fun i => if a.writable.getD i false then a.keys[i]? else none)
      (txnCost b.features tx o) with
    | none => intro h; dsimp only at h; rw [hr] at h; simp at h
    | some cost =>
      intro h
      dsimp only at h; rw [hr] at h
      simp only [Except.ok.injEq] at h
      subst h
      split
      · exact (hc.upd ..).upd ..
      · exact hc.upd ..

end Slot

/-- Running a block's transactions keeps the lattice hash in step. -/
theorem executeBlockTxns : ∀ (txs : List Txn) {b last : SlotBank} {os : List TxnOutcome},
    Svm.executeBlockTxns b txs = .ok (last, os) → Tracks b last := by
  intro txs
  induction txs with
  | nil => intro b last os h; cases h; exact Tracks.refl b
  | cons t rest ih =>
    intro b last os h
    obtain ⟨_, next, _, _, hc, hr, _⟩ := executeBlockTxns_cons_ok h
    exact (Slot.commit hc).trans (ih hr)

/-! ## Finalizing the slot -/

namespace Slot

open SlotBank

/-- `fd_sysvar_recent_hashes_update` writes through `setSysvar`. -/
theorem updateRecentBlockhashes (b : SlotBank) (h : ByteArray) : Tracks b (b.updateRecentBlockhashes h) := by
  unfold SlotBank.updateRecentBlockhashes
  simp only []
  tracks

/-- `fd_sysvar_slot_history_update` writes through `putTracked`. -/
theorem updateSlotHistory {b b' : SlotBank} (h : b.updateSlotHistory = some b') : Tracks b b' := by
  unfold SlotBank.updateSlotHistory at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨a, _, rfl⟩ := h
  exact Tracks.putTracked ..

/-- The SIMD-0085 fee deposit to the leader's identity writes through `putTracked`. -/
theorem depositToIdentity {b b' : SlotBank} {k : Pubkey} {fee : Nat}
    (h : b.depositToIdentity k fee = some b') : Tracks b b' := by
  unfold SlotBank.depositToIdentity at h
  tracks_opt h

/-- The SIMD-0232 fee deposit to the block revenue collector writes through `putTracked`. -/
theorem depositToCollector {b b' : SlotBank} {l : VoteStake} {fee : Nat}
    (h : b.depositToCollector l fee = some b') : Tracks b b' := by
  unfold SlotBank.depositToCollector at h
  tracks_opt h

/-- The SIMD-0123 delegators' share writes through `putTracked`. -/
theorem depositToDelegators {b b' : SlotBank} {k : Pubkey} {fee : Nat}
    (h : b.depositToDelegators k fee = some b') : Tracks b b' := by
  unfold SlotBank.depositToDelegators at h
  tracks_opt h

/-- A step that may not apply (`Option.getD` back to the bank before it). -/
theorem getD {b x : SlotBank} {r : Option SlotBank} (hx : Tracks b x)
    (hr : ∀ b', r = some b' → Tracks x b') : Tracks b (r.getD x) := by
  cases r with
  | none => exact hx
  | some y => exact hx.trans (hr y rfl)

/-- `fd_runtime_settle_fees`: the burn is a capitalization update, the deposits are writes. -/
theorem settleFees {b b' : SlotBank} (h : b.settleFees = some b') : Tracks b b' := by
  unfold SlotBank.settleFees at h
  simp only [bind, Option.bind, pure] at h
  try dsimp only at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; exact (Tracks.refl b).upd ..
  · split at h
    · simp at h
    · try dsimp only at h
      simp only [Option.some.injEq] at h
      subst h
      repeat' first
        | exact (Tracks.refl b).upd ..
        | split
        | apply getD
        | (intro b' hdep
           first
             | exact depositToDelegators hdep
             | exact depositToCollector hdep
             | exact depositToIdentity hdep
             | (split at hdep <;> first | exact depositToCollector hdep | exact depositToIdentity hdep))

/-- Burning the incinerator's lamports writes through `putTracked`. -/
theorem burnIncinerator (b : SlotBank) : Tracks b b.burnIncinerator := by
  unfold SlotBank.burnIncinerator
  split
  · exact Tracks.putTracked ..
  · exact Tracks.refl b

/-- `fd_runtime_block_execute_finalize`: recent blockhashes, slot history, fees and the incinerator. -/
theorem finalize {b b' : SlotBank} {blockhash hash : ByteArray} (h : b.finalize blockhash = some (b', hash)) :
    Tracks b b' := by
  unfold SlotBank.finalize at h
  simp only [bind, Option.bind, pure] at h
  have h0 : Tracks b (if b.slot ≠ 0 then b.updateRecentBlockhashes blockhash else b) := by
    split
    · exact updateRecentBlockhashes b blockhash
    · exact Tracks.refl b
  revert h0 h
  generalize (if b.slot ≠ 0 then b.updateRecentBlockhashes blockhash else b) = b1
  intro h h0
  split at h
  · simp at h
  · rename_i b2 h2
    dsimp only at h
    split at h
    · simp at h
    · rename_i b3 h3
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ((h0.trans (updateSlotHistory h2)).trans (settleFees h3)).trans (burnIncinerator b3)

end Slot

/-! ## The block footer -/

namespace Footer

open Alpenglow

/-- `vote_account_store` writes through `put`. -/
theorem storeVote (b : SlotBank) (key : Pubkey) (a : Account) (s : Vote.VoteState) :
    Tracks b (Alpenglow.storeVote b key a s) :=
  Tracks.put ..

/-- `apply_footer_clock`: the clock sysvar and the producer timestamp account. -/
theorem applyClock {b b' : SlotBank} {f : Svm.Footer} (h : Alpenglow.applyClock b f = some b') :
    Tracks b b' := by
  unfold Alpenglow.applyClock at h
  tracks_opt h

/-- `fd_alpenglow_rewards_apply`: every signer's vote account is stored through `put`. -/
theorem applyRewards (b : SlotBank) (p : FooterPlan) : PostTracks b (Alpenglow.applyRewards b p) := by
  unfold Alpenglow.applyRewards
  dsimp only
  refine Post.bind (fun acc => Tracks b acc.1) ?_ ?_
  · apply Post.forIn_list
    · intro key acc hacc
      repeat' split
      all_goals first
        | exact Post.pure hacc
        | exact Post.pure (hacc.trans (storeVote ..))
        | exact Post.throw_bind _ _
    · exact Tracks.refl b
  · intro acc hacc
    repeat' split
    all_goals first
      | exact Post.pure hacc
      | exact Post.pure (hacc.trans (storeVote ..))
      | exact Post.throw _

/-- Applying an Alpenglow footer (`apply_footer`); the reward plan writes no account. -/
theorem apply {b b' : SlotBank} {f : Svm.Footer} (h : Alpenglow.apply b f = .ok b') : Tracks b b' := by
  unfold Alpenglow.apply at h
  cases hc : Alpenglow.applyClock b f with
  | none => simp [hc, throw] at h
  | some b1 =>
    simp only [hc, bind, Except.bind, Except.mapError] at h
    cases hp : plan b1 f with
    | error e => simp [hp] at h
    | ok p? =>
      simp only [hp] at h
      cases p? with
      | none => simp [throw] at h
      | some p =>
        simp only at h
        cases hr : Alpenglow.applyRewards b1 p with
        | error e => simp [hr] at h
        | ok b2 =>
          simp only [hr, Except.ok.injEq] at h
          subst h
          exact (applyClock hc).trans ((applyRewards b1 p).out b2 hr)

/-- A block's footer step, with or without a footer. -/
theorem applyFooter {b b' : SlotBank} {f : Option Svm.Footer} (h : b.applyFooter f = .ok b') : Tracks b b' := by
  unfold SlotBank.applyFooter at h
  split at h
  · split at h
    · simp at h
    · simp only [Except.ok.injEq] at h; subst h; exact Tracks.refl b
  · exact apply h

end Footer

end SolanaLift.Consensus.Track
