import Svm.Spec.Alpenglow
import SolanaLift.Refine.AccountMap
import Solana.Votor

/-!
# The runtime specification's ranked validators are a Votor schedule's ranks

`Svm.Alpenglow.ranked` (Firedancer `fd_vote_stakes_finalize`) is the validator set of an epoch in
rank order: validators with stake and a BLS key, without any that shares its BLS key or node
identity with another, sorted by stake (larger first), then by BLS key in `memcmp` order. The
consensus statement's Votor schedule (`Solana.Votor.Schedule`) lists `Votor.Voter` rows
`(vote, node, key, stake)` of natural numbers, ranked by `Votor.before` (stake descending, then key
ascending), with the key the big-endian reading of the 48 compressed bytes, and requires the votes,
nodes and keys to be distinct and the stakes positive (`Votor.wellFormed`).

`rows stakes` reads `ranked stakes` as voters (addresses and keys by `beNat`, the big-endian
reading), and `schedule` makes them an epoch's schedule. For 48-byte BLS keys:
* `ranks_schedule`: `Votor.ranks` of the schedule is `ranked stakes` itself, in its order, so a
  certificate's signer bitmap selects the validators Svm's footer processing pays (`signersOf`);
* `wellFormed_schedule`: the schedule passes Votor's checks, given distinct vote addresses and the
  bounds Agave enforces outside `ranked` (at most 2,000 voters, total stake below `2^64`).
-/
namespace SolanaLift.Consensus.Ranked

open Svm
open SolanaLift.Refine (keyOf)

set_option autoImplicit false

/-- The big-endian reading of a byte string. -/
def beNat : List UInt8 → Nat
  | [] => 0
  | x :: xs => x.toNat * 256 ^ xs.length + beNat xs

theorem beNat_lt : ∀ l : List UInt8, beNat l < 256 ^ l.length
  | [] => by decide
  | x :: xs => by
    have hx := x.toNat_lt
    have ih := beNat_lt xs
    simp only [beNat, List.length_cons, Nat.pow_succ]
    have : x.toNat * 256 ^ xs.length ≤ 255 * 256 ^ xs.length := Nat.mul_le_mul_right _ (by omega)
    omega

/-- On byte strings of one length, the lexicographic order is the order of their readings. -/
theorem lt_iff_beNat : ∀ (l₁ l₂ : List UInt8), l₁.length = l₂.length → (l₁ < l₂ ↔ beNat l₁ < beNat l₂)
  | [], [], _ => by simp [beNat, List.lt_irrefl]
  | x :: xs, y :: ys, h => by
    have hl : xs.length = ys.length := by simpa using h
    have ih := lt_iff_beNat xs ys hl
    have bx := beNat_lt xs
    have byy := beNat_lt ys
    rw [List.cons_lt_cons_iff, ih]
    simp only [beNat, hl]
    rw [hl] at bx
    generalize 256 ^ ys.length = P at bx byy
    have xy : x < y ↔ x.toNat < y.toNat := UInt8.lt_iff_toNat_lt
    have exy : x = y ↔ x.toNat = y.toNat := ⟨congrArg _, UInt8.toNat_inj.1⟩
    rw [xy, exy]
    constructor
    · rintro (h | ⟨h, h'⟩)
      · have : x.toNat * P + P ≤ y.toNat * P := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h
        omega
      · rw [h]; omega
    · intro h
      rcases Nat.lt_trichotomy x.toNat y.toNat with c | c | c
      · exact .inl c
      · rw [c] at h; exact .inr ⟨c, by omega⟩
      · have : y.toNat * P + P ≤ x.toNat * P := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ c
        omega
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem beNat_inj : ∀ (l₁ l₂ : List UInt8), l₁.length = l₂.length → beNat l₁ = beNat l₂ → l₁ = l₂
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, h, e => by
    have hl : xs.length = ys.length := by simpa using h
    have bx := beNat_lt xs
    have byy := beNat_lt ys
    simp only [beNat, hl] at e
    rw [hl] at bx
    generalize 256 ^ ys.length = P at bx byy e
    have hxy : x.toNat = y.toNat := by
      rcases Nat.lt_trichotomy x.toNat y.toNat with c | c | c
      · have : x.toNat * P + P ≤ y.toNat * P := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ c
        omega
      · exact c
      · have : y.toNat * P + P ≤ x.toNat * P := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ c
        omega
    rw [hxy] at e
    have : beNat xs = beNat ys := by omega
    rw [UInt8.toNat_inj.1 hxy, beNat_inj xs ys hl this]
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h

/-- The BLS key bytes of a validator (empty if it has none). -/
def keyBytes (v : VoteStake) : List UInt8 := (v.blsPubkey.getD .empty).data.toList

/-- A validator as a Votor schedule row: vote address, node identity and BLS key, each read
big-endian, and stake. -/
def row (v : VoteStake) : Solana.Votor.Voter := ⟨beNat (keyOf v.vote), beNat (keyOf v.node), beNat (keyBytes v), v.stake⟩

/-- The rows of `Svm.Alpenglow.ranked stakes`, in its order. -/
def rows (stakes : Array VoteStake) : List Solana.Votor.Voter := (Alpenglow.ranked stakes).toList.map row

/-! ## What `ranked` is -/

/-- The candidates `ranked` considers. -/
def cands (stakes : Array VoteStake) : List VoteStake :=
  stakes.toList.filter fun v => v.stake ≠ 0 && v.blsPubkey.isSome

/-- The comparator `ranked` sorts by. -/
def cmp (a b : VoteStake) : Bool :=
  a.stake > b.stake || (a.stake = b.stake && !(b.blsPubkey.getD .empty < a.blsPubkey.getD .empty))

theorem ranked_eq (stakes : Array VoteStake) :
    (Alpenglow.ranked stakes).toList = (Alpenglow.uniqueRankCandidates (cands stakes)).mergeSort cmp := rfl

theorem cmp_iff (a b : VoteStake) :
    cmp a b = true ↔ a.stake > b.stake ∨ (a.stake = b.stake ∧ keyBytes a ≤ keyBytes b) := by
  simp only [cmp, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not]
  rfl

theorem sorted (stakes : Array VoteStake) :
    (Alpenglow.ranked stakes).toList.Pairwise
      (fun a b => a.stake > b.stake ∨ (a.stake = b.stake ∧ keyBytes a ≤ keyBytes b)) := by
  rw [ranked_eq]
  refine (List.pairwise_mergeSort (le := cmp) ?_ ?_ _).imp fun h => (cmp_iff _ _).1 h
  · intro a b c hab hbc
    rw [cmp_iff] at hab hbc ⊢
    rcases hab with h1 | ⟨h1, k1⟩ <;> rcases hbc with h2 | ⟨h2, k2⟩
    · exact .inl (by omega)
    · exact .inl (by omega)
    · exact .inl (by omega)
    · exact .inr ⟨by omega, List.le_trans k1 k2⟩
  · intro a b
    rw [Bool.or_eq_true, cmp_iff, cmp_iff]
    rcases Nat.lt_trichotomy a.stake b.stake with c | c | c
    · exact .inr (.inl c)
    · rcases List.le_total (keyBytes a) (keyBytes b) with k | k
      · exact .inl (.inr ⟨c, k⟩)
      · exact .inr (.inr ⟨c.symm, k⟩)
    · exact .inl (.inl c)

theorem mem_ranked {stakes : Array VoteStake} {v : VoteStake} (h : v ∈ (Alpenglow.ranked stakes).toList) :
    v ∈ Alpenglow.uniqueRankCandidates (cands stakes) := by
  rw [ranked_eq] at h
  exact List.mem_mergeSort.1 h

theorem mem_cands {stakes : Array VoteStake} {v : VoteStake} (h : v ∈ (Alpenglow.ranked stakes).toList) :
    v ∈ stakes.toList ∧ v.stake ≠ 0 ∧ v.blsPubkey.isSome := by
  have h1 := mem_ranked h
  simp only [Alpenglow.uniqueRankCandidates, List.mem_filter, cands, Bool.and_eq_true,
    decide_eq_true_eq] at h1
  exact ⟨h1.1.1, h1.1.2.1, h1.1.2.2⟩

/-! ## Distinct columns -/

/-- In a sublist of `l` whose every element `v` is the only one of `l` with its value of `f`,
the values of `f` are distinct. -/
theorem pairwise_unique {α β : Type} [DecidableEq β] (f : α → β) {l l' : List α} (sub : List.Sublist l' l)
    (one : ∀ v ∈ l', (l.filter fun w => decide (f w = f v)).length = 1) :
    l'.Pairwise fun a b => f a ≠ f b := by
  apply List.pairwise_of_forall_sublist
  intro a b hab e
  have ha : a ∈ l' := hab.subset (List.mem_cons_self ..)
  have two : List.Sublist [a, b] (l.filter fun w => decide (f w = f a)) := by
    have := (hab.trans sub).filter (fun w => decide (f w = f a))
    simpa [e] using this
  have := two.length_le
  rw [one a ha] at this
  simp at this

theorem nodup_unique {α β : Type} [DecidableEq β] (f : α → β) (P : α → Bool) (l : List α)
    (one : ∀ v ∈ l, P v = true → (l.filter fun w => decide (f w = f v)).length = 1)
    (s : List α) (perm : s.Perm (l.filter P)) : (s.map f).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  refine (perm.pairwise_iff (fun h => Ne.symm h)).2 ?_
  exact pairwise_unique f List.filter_sublist fun v hv => by
    rw [List.mem_filter] at hv
    exact one v hv.1 hv.2

theorem ranked_perm (stakes : Array VoteStake) :
    (Alpenglow.ranked stakes).toList.Perm
      ((cands stakes).filter fun v =>
        ((cands stakes).filter fun w => w.blsPubkey = v.blsPubkey).length = 1
          && ((cands stakes).filter fun w => w.node = v.node).length = 1) := by
  rw [ranked_eq]
  exact List.mergeSort_perm _ _

/-- The node identities of `ranked` are distinct. -/
theorem nodes_nodup (stakes : Array VoteStake) : ((Alpenglow.ranked stakes).toList.map (·.node)).Nodup :=
  nodup_unique (·.node) _ (cands stakes)
    (fun v _ h => by simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2) _ (ranked_perm stakes)

/-- The BLS keys of `ranked` are distinct. -/
theorem keys_nodup (stakes : Array VoteStake) :
    ((Alpenglow.ranked stakes).toList.map (·.blsPubkey)).Nodup :=
  nodup_unique (·.blsPubkey) _ (cands stakes)
    (fun v _ h => by simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1) _ (ranked_perm stakes)

/-! ## The rows -/

/-- Distinct values that a function separates stay distinct. -/
theorem nodup_map_of {α β γ : Type} {l : List α} (f : α → β) (g : α → γ) (h : (l.map f).Nodup)
    (sep : ∀ a ∈ l, ∀ b ∈ l, g a = g b → f a = f b) : (l.map g).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at h ⊢
  exact h.imp_of_mem fun ha hb ne e => ne (sep _ ha _ hb e)

/-- **The rows are in Votor's order.** When every BLS key among `stakes` has 48 bytes, the rows of
`ranked stakes` are sorted by `a.stake > b.stake ∨ (a.stake = b.stake ∧ a.key ≤ b.key)`.
`keys48` is discharged by the epoch boundary, which records a BLS key only when it has 48 bytes
(`Svm.Epoch.readVotes`); for a captured bank the loader checks it. -/
theorem rows_ordered (stakes : Array VoteStake)
    (keys48 : ∀ v ∈ stakes.toList, ∀ k, v.blsPubkey = some k → k.size = 48) :
    (rows stakes).Pairwise fun a b => a.stake > b.stake ∨ (a.stake = b.stake ∧ a.key ≤ b.key) := by
  unfold rows
  rw [List.pairwise_map]
  have len : ∀ v ∈ (Alpenglow.ranked stakes).toList, (keyBytes v).length = 48 := by
    intro v hv
    obtain ⟨hs, _, hk⟩ := mem_cands hv
    obtain ⟨k, hk'⟩ := Option.isSome_iff_exists.1 hk
    simp only [keyBytes, hk', Option.getD_some, Array.length_toList]
    exact keys48 v hs k hk'
  refine (sorted stakes).imp_of_mem fun ha hb h => ?_
  simp only [row]
  rcases h with h | ⟨h, k⟩
  · exact .inl h
  · refine .inr ⟨h, ?_⟩
    have := not_congr (lt_iff_beNat (keyBytes _) (keyBytes _) ((len _ hb).trans (len _ ha).symm))
    exact Nat.not_lt.1 (this.1 k)

/-- **Ranking the rows again changes nothing**: sorting them by Votor's order returns them, so
`Votor.ranks` of a schedule whose voters are these rows is the rows. -/
theorem rows_mergeSort (stakes : Array VoteStake)
    (keys48 : ∀ v ∈ stakes.toList, ∀ k, v.blsPubkey = some k → k.size = 48) :
    (rows stakes).mergeSort Solana.Votor.before = rows stakes :=
  List.mergeSort_of_pairwise ((rows_ordered stakes keys48).imp fun h => by simpa [Solana.Votor.before] using h)

/-- **The rows' node identities are distinct.** -/
theorem rows_nodes (stakes : Array VoteStake) : ((rows stakes).map Solana.Votor.Voter.node).Nodup := by
  unfold rows
  rw [List.map_map]
  exact nodup_map_of (·.node) _ (nodes_nodup stakes) fun a _ b _ e => by
    simp only [Function.comp_apply, row] at e
    exact Refine.keyOf_injective (beNat_inj _ _ ((Refine.keyOf_length _).trans (Refine.keyOf_length _).symm) e)

/-- **The rows' BLS keys are distinct**, for 48-byte keys. -/
theorem rows_keys (stakes : Array VoteStake)
    (keys48 : ∀ v ∈ stakes.toList, ∀ k, v.blsPubkey = some k → k.size = 48) :
    ((rows stakes).map Solana.Votor.Voter.key).Nodup := by
  unfold rows
  rw [List.map_map]
  refine nodup_map_of (·.blsPubkey) _ (keys_nodup stakes) fun a ha b hb e => ?_
  obtain ⟨sa, _, ka⟩ := mem_cands ha
  obtain ⟨sb, _, kb⟩ := mem_cands hb
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ka
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 kb
  have lx := keys48 a sa x hx
  have ly := keys48 b sb y hy
  simp only [Function.comp_apply, row, keyBytes, hx, hy, Option.getD_some] at e
  have := beNat_inj _ _ (by simp only [Array.length_toList]; exact lx.trans ly.symm) e
  simp only [hx, hy, Option.some.injEq]
  obtain ⟨xd⟩ := x
  obtain ⟨yd⟩ := y
  simp only at this
  rw [Array.toList_inj.1 this]

/-- **The rows' vote addresses are distinct**, when the vote addresses among `stakes` are
(`ranked` does not remove repeated votes; the epoch boundary's `readVotes` lists each vote
account once). -/
theorem rows_votes (stakes : Array VoteStake) (votes : (stakes.toList.map (·.vote)).Nodup) :
    ((rows stakes).map Solana.Votor.Voter.vote).Nodup := by
  unfold rows
  rw [List.map_map]
  have sub : ((Alpenglow.ranked stakes).toList.map (·.vote)).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    refine ((ranked_perm stakes).pairwise_iff (fun h => Ne.symm h)).2 ?_
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at votes
    exact votes.sublist (List.filter_sublist.trans List.filter_sublist)
  exact nodup_map_of (·.vote) _ sub fun a _ b _ e => by
    simp only [Function.comp_apply, row] at e
    exact Refine.keyOf_injective (beNat_inj _ _ ((Refine.keyOf_length _).trans (Refine.keyOf_length _).symm) e)

/-- **The rows' stakes are positive.** -/
theorem rows_stake (stakes : Array VoteStake) : ∀ r ∈ rows stakes, 0 < r.stake := by
  intro r hr
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hr
  exact Nat.pos_of_ne_zero (mem_cands hv).2.1

/-! ## The schedule -/

/-- The Votor schedule of an epoch whose validator set is `ranked stakes`. -/
def schedule (network version width epoch anchor : Nat) (stakes : Array VoteStake) :
    Solana.Votor.Schedule :=
  ⟨network, version, width, epoch, anchor, rows stakes⟩

/-- **Votor ranks the schedule's voters in `ranked`'s order.** `keys48` as in `rows_ordered`. -/
theorem ranks_schedule (network version width epoch anchor : Nat) (stakes : Array VoteStake)
    (keys48 : ∀ v ∈ stakes.toList, ∀ k, v.blsPubkey = some k → k.size = 48) :
    Solana.Votor.ranks (schedule network version width epoch anchor stakes) = rows stakes :=
  rows_mergeSort stakes keys48

/-- **The schedule is well formed.** Who discharges each hypothesis: `keys48` and `votes`, the epoch
boundary (`Svm.Epoch.readVotes` records 48-byte keys and each vote account once; the loader checks a
captured bank); `hwidth` and `hversion`, the cluster's constants; `voters`, `cap` and `total`, Agave's
epoch-stakes computation (a nonempty set of at most 2,000 voters, stake a `u64` sum), checked by the
loader for a captured epoch. -/
theorem wellFormed_schedule (network version width epoch anchor : Nat) (stakes : Array VoteStake)
    (keys48 : ∀ v ∈ stakes.toList, ∀ k, v.blsPubkey = some k → k.size = 48)
    (votes : (stakes.toList.map (·.vote)).Nodup) (hwidth : 0 < width) (hversion : version < 65536)
    (voters : 0 < (rows stakes).length) (cap : (rows stakes).length ≤ 2000)
    (total : Solana.Votor.weight (rows stakes) < 2 ^ 64) :
    Solana.Votor.wellFormed (schedule network version width epoch anchor stakes) = true := by
  have pos : 0 < Solana.Votor.weight (rows stakes) := by
    obtain ⟨r, rs, e⟩ : ∃ r rs, rows stakes = r :: rs := by
      cases h : rows stakes with
      | nil => rw [h] at voters; exact absurd voters (by decide)
      | cons r rs => exact ⟨r, rs, rfl⟩
    have := rows_stake stakes r (by rw [e]; exact List.mem_cons_self ..)
    simp only [Solana.Votor.weight, e, List.map_cons, List.sum_cons]
    omega
  simp only [Solana.Votor.wellFormed, schedule, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true]
  exact ⟨decide_eq_true ⟨hwidth, hversion, voters, cap, rows_votes stakes votes,
    rows_nodes stakes, rows_keys stakes keys48, pos, total⟩, fun r hr => rows_stake stakes r hr⟩

end SolanaLift.Consensus.Ranked
