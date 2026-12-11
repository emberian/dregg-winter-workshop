/-
# `Dsig.Piop.PointerLinkParts` — targets made of parts

`crates/dsig-slab/src/pointer_link.rs` lets a `LinkTarget` be a list of `TargetPart`s: part `k`
has `2^{w_k}` records; `LinkTarget::placement` puts the parts at offsets `first_k` of one entry
space of `2^w` slots, **largest first** (a stable sort on `Reverse(w_k)`, then a running sum), and
an entry of no part reads as the all-zero record. The index side sums `access(j) M(j)` over the
whole space, with `M` built by `entry_table` (`m[first_k + j] ^= γ_c T_kc(j)`), and the verifier
evaluates `M~(r)` from one value per part and column as

  `T_c~(r) = Σ_k eq(r[w_k..], first_k >> w_k) · T_kc~(r[..w_k])`   (`part_selectors`, `entry_eval`).

The hiding link (`pointer_link_zk.rs`) uses the same `entry_table`, `part_selectors` and finals.

## What is proved

* `placeAlong_aligned`, `placeAlong_disjoint`, `placeAlong_fit`: along any order whose sizes do not
  increase (the Rust order: `rust_order_sorted`, from `List.sorted_mergeSort`), every offset is a
  multiple of its part's size, the intervals are pairwise disjoint, and they fit in the total,
  which fits in `2^w` (`clog2_spec`).
* `mle_placed`: an aligned part's table, placed at `first`, has extension
  `mle T (r.take w_k) · eq(r.drop w_k, first >> w_k)` — the Rust selector formula
  (`eqAtIndexRs_eq`: `eq_at_index` is `mle (ind c)`).
* `mle_entryTable`: the Rust `M` (the sum of the placed parts) has exactly the extension the
  verifier computes; `entryTable_at`: on disjoint intervals `M(j)` is the compressed record of the
  part covering `j`, and the compressed zero record in a gap. `entryTable_eq_coord` packages both
  as `M(j) = coord(entryAt j)`, which is the `entry` that `lookup_link_rejects` and
  `zk_lookup_rejects` take: the per-part lookup conclusion `parts_lookup_rejects`.

## Falsifiers (the hypotheses carry weight)

* `misaligned_selector_wrong`: placed in the given order (smallest first), part `[b, c]` sits at
  offset 1; the selector formula then evaluates a different table than the one summed.
* `overlap_xor_forges`: two parts at the same entry XOR into one slot (`entry_table` uses `^=`), and
  a port reading `x ^^^ y` passes against records `x` and `y` at every coin
  (`compress_xor`); no part holds that record.
* `gap_zero_port_passes`: a port whose coordinates are all zero passes against a gap at every
  coin. A lookup into a target with gaps therefore needs a coordinate that no enabled port can
  set to zero (the exec record's `en` column; `PanZk.Zkvm.ExecLookup`).

Chunk boundaries of a pointer do not interact with part boundaries: `pointer_product` is over the
global index `σ < 2^w`, whatever part it lands in.
-/
import Dsig.Piop.PointerLinkZk
import Dsig.Tactics.StdAxioms

namespace Dsig.Piop.PointerLink

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing

/-! ## 1. Placement -/

section Placement

/-- The Rust loop `for k in order { first[k] = next; next += 1 << w_k }`, as `(k, first_k)`. -/
def placeAlong (ws : List Nat) : List Nat → Nat → List (Nat × Nat)
  | [], _ => []
  | k :: ks, next => (k, next) :: placeAlong ws ks (next + 2 ^ ws.getD k 0)

/-- The total size of the parts of `order`. -/
def sizeSum (ws : List Nat) : List Nat → Nat
  | [] => 0
  | k :: ks => 2 ^ ws.getD k 0 + sizeSum ws ks

/-- Insert `k` into a list sorted by decreasing size, after every strictly larger part and
before the first part of equal size (indices are inserted from the highest down, so equal sizes
end up in index order: a stable sort). -/
def insDesc (ws : List Nat) (k : Nat) : List Nat → List Nat
  | [] => [k]
  | a :: l => if ws.getD k 0 < ws.getD a 0 then a :: insDesc ws k l else k :: a :: l

def sortDesc (ws : List Nat) : List Nat → List Nat
  | [] => []
  | k :: l => insDesc ws k (sortDesc ws l)

/-- The Rust order: indices sorted by decreasing `w_k`, ties in index order
(`order.sort_by_key(|&k| Reverse(entry_vars))`, a stable sort). -/
def rustOrder (ws : List Nat) : List Nat := sortDesc ws (List.range ws.length)

/-- `next.next_power_of_two().trailing_zeros()`: the least `w` with `n ≤ 2^w` (structural on a
fuel bound, so that `decide` can run it). -/
def clog2Aux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n ≤ 1 then 0 else clog2Aux fuel ((n + 1) / 2) + 1

def clog2 (n : Nat) : Nat := clog2Aux n n

theorem clog2Aux_spec : ∀ fuel n, n ≤ fuel + 1 → n ≤ 2 ^ clog2Aux fuel n
  | 0, n, h => by simp only [clog2Aux, Nat.pow_zero]; omega
  | fuel + 1, n, h => by
    simp only [clog2Aux]
    by_cases hn : n ≤ 1
    · simp only [hn, ↓reduceIte, Nat.pow_zero]
    · simp only [hn, ↓reduceIte, Nat.pow_succ]
      have := clog2Aux_spec fuel ((n + 1) / 2) (by omega)
      omega

theorem clog2_spec (n : Nat) : n ≤ 2 ^ clog2 n := clog2Aux_spec n n (by omega)

/-- `w` of `LinkTarget::placement`: at least 1. -/
def entryVarsOf (ws : List Nat) : Nat := max 1 (clog2 (sizeSum ws (rustOrder ws)))

/-- Sizes do not increase along the order. -/
def NonIncreasing (ws : List Nat) (order : List Nat) : Prop :=
  order.Pairwise (fun a b => ws.getD b 0 ≤ ws.getD a 0)

theorem insDesc_perm (ws : List Nat) (k : Nat) : ∀ l, (insDesc ws k l).Perm (k :: l)
  | [] => List.Perm.refl _
  | a :: l => by
    unfold insDesc
    split
    · exact ((insDesc_perm ws k l).cons a).trans (List.Perm.swap k a l)
    · exact List.Perm.refl _

theorem sortDesc_perm (ws : List Nat) : ∀ l, (sortDesc ws l).Perm l
  | [] => List.Perm.refl _
  | k :: l => (insDesc_perm ws k _).trans ((sortDesc_perm ws l).cons k)

theorem insDesc_sorted (ws : List Nat) (k : Nat) : ∀ l, NonIncreasing ws l →
    NonIncreasing ws (insDesc ws k l)
  | [] => fun _ => List.pairwise_singleton _ _
  | a :: l => fun h => by
    have ⟨ha, hl⟩ := List.pairwise_cons.mp h
    unfold insDesc
    split
    · next hlt =>
      refine List.pairwise_cons.mpr ⟨fun x hx => ?_, insDesc_sorted ws k l hl⟩
      rcases List.mem_cons.mp ((insDesc_perm ws k l).mem_iff.mp hx) with rfl | hx'
      · omega
      · exact ha x hx'
    · next hge =>
      refine List.pairwise_cons.mpr ⟨fun x hx => ?_, h⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · omega
      · have := ha x hx'; omega

theorem sortDesc_sorted (ws : List Nat) : ∀ l, NonIncreasing ws (sortDesc ws l)
  | [] => List.Pairwise.nil
  | k :: l => insDesc_sorted ws k _ (sortDesc_sorted ws l)

theorem rust_order_sorted (ws : List Nat) : NonIncreasing ws (rustOrder ws) :=
  sortDesc_sorted ws _

theorem rust_order_nodup (ws : List Nat) : (rustOrder ws).Nodup :=
  (sortDesc_perm ws _).nodup_iff.mpr List.nodup_range

theorem rust_order_mem (ws : List Nat) (k : Nat) : k ∈ rustOrder ws ↔ k < ws.length := by
  unfold rustOrder
  rw [(sortDesc_perm ws _).mem_iff, List.mem_range]

theorem pow_dvd_pow_of_le' {a b : Nat} (h : a ≤ b) : 2 ^ a ∣ 2 ^ b :=
  ⟨2 ^ (b - a), by rw [← Nat.pow_add, Nat.add_sub_cancel' h]⟩

/-- Every placement lies in `[next, next + sizeSum)`. -/
theorem placeAlong_bounds (ws : List Nat) : ∀ (order : List Nat) (next k f : Nat),
    (k, f) ∈ placeAlong ws order next → next ≤ f ∧ f + 2 ^ ws.getD k 0 ≤ next + sizeSum ws order
  | [], _, _, _, h => by simp [placeAlong] at h
  | k' :: ks, next, k, f, h => by
    simp only [placeAlong, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · simp only [sizeSum]; omega
    · have := placeAlong_bounds ws ks _ k f h
      simp only [sizeSum]
      generalize 2 ^ ws.getD k' 0 = P at *
      generalize 2 ^ ws.getD k 0 = Q at *
      omega

theorem placeAlong_keys (ws : List Nat) : ∀ (order : List Nat) (next k f : Nat),
    (k, f) ∈ placeAlong ws order next → k ∈ order
  | [], _, _, _, h => by simp [placeAlong] at h
  | k' :: ks, next, k, f, h => by
    simp only [placeAlong, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (placeAlong_keys ws ks _ k f h)

/-- **Aligned.** Along a non-increasing order from an offset aligned to the first part, each
offset is a multiple of its part's size. -/
theorem placeAlong_aligned (ws : List Nat) : ∀ (order : List Nat) (next : Nat),
    NonIncreasing ws order → (∀ k ∈ order, 2 ^ ws.getD k 0 ∣ next) →
    ∀ k f, (k, f) ∈ placeAlong ws order next → 2 ^ ws.getD k 0 ∣ f
  | [], _, _, _, _, _, h => by simp [placeAlong] at h
  | k' :: ks, next, hni, hal, k, f, h => by
    simp only [placeAlong, List.mem_cons, Prod.mk.injEq] at h
    have hni' : NonIncreasing ws ks := (List.pairwise_cons.mp hni).2
    rcases h with ⟨rfl, rfl⟩ | h
    · exact hal _ List.mem_cons_self
    · refine placeAlong_aligned ws ks _ hni' (fun j hj => ?_) k f h
      have hle : ws.getD j 0 ≤ ws.getD k' 0 := (List.pairwise_cons.mp hni).1 j hj
      exact Nat.dvd_add (hal j (List.mem_cons_of_mem _ hj)) (pow_dvd_pow_of_le' hle)

/-- **Disjoint.** Two different parts of a duplicate-free order occupy disjoint intervals. -/
theorem placeAlong_disjoint (ws : List Nat) : ∀ (order : List Nat) (next : Nat), order.Nodup →
    ∀ k f k' f', (k, f) ∈ placeAlong ws order next → (k', f') ∈ placeAlong ws order next → k ≠ k' →
      f + 2 ^ ws.getD k 0 ≤ f' ∨ f' + 2 ^ ws.getD k' 0 ≤ f
  | [], _, _, _, _, _, _, h, _, _ => by simp [placeAlong] at h
  | a :: ks, next, hnd, k, f, k', f', h, h', hne => by
    simp only [placeAlong, List.mem_cons, Prod.mk.injEq] at h h'
    have hnd' := (List.nodup_cons.mp hnd)
    rcases h with ⟨rfl, rfl⟩ | h <;> rcases h' with ⟨rfl, rfl⟩ | h'
    · exact absurd rfl hne
    · exact Or.inl (placeAlong_bounds ws ks _ k' f' h').1
    · exact Or.inr (placeAlong_bounds ws ks _ k f h).1
    · exact placeAlong_disjoint ws ks _ hnd'.2 k f k' f' h h' hne

/-- **Fits.** Every interval ends inside `next + sizeSum`. -/
theorem placeAlong_fit (ws : List Nat) (order : List Nat) (next k f : Nat)
    (h : (k, f) ∈ placeAlong ws order next) : f + 2 ^ ws.getD k 0 ≤ next + sizeSum ws order :=
  (placeAlong_bounds ws order next k f h).2

/-- **The Rust placement** has all three properties, and the total fits in `2^w`. -/
theorem rust_placement_sound (ws : List Nat) :
    (∀ k f, (k, f) ∈ placeAlong ws (rustOrder ws) 0 → 2 ^ ws.getD k 0 ∣ f) ∧
    (∀ k f k' f', (k, f) ∈ placeAlong ws (rustOrder ws) 0 → (k', f') ∈ placeAlong ws (rustOrder ws) 0 →
      k ≠ k' → f + 2 ^ ws.getD k 0 ≤ f' ∨ f' + 2 ^ ws.getD k' 0 ≤ f) ∧
    (∀ k f, (k, f) ∈ placeAlong ws (rustOrder ws) 0 → f + 2 ^ ws.getD k 0 ≤ 2 ^ entryVarsOf ws) := by
  refine ⟨placeAlong_aligned ws _ 0 (rust_order_sorted ws) (fun _ _ => Nat.dvd_zero _),
    placeAlong_disjoint ws _ 0 (rust_order_nodup ws), fun k f h => ?_⟩
  have h1 := placeAlong_fit ws _ 0 k f h
  have h2 := clog2_spec (sizeSum ws (rustOrder ws))
  have h3 : 2 ^ clog2 (sizeSum ws (rustOrder ws)) ≤ 2 ^ entryVarsOf ws :=
    Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
  omega

/-- The exec target of a `sem_vm` trace with regions of `2^3`, `2^0`, `2^2` lanes: the largest
first, ties in order, and a gap at the end (13 entries in `2^4`). -/
theorem rust_placement_example :
    placeAlong [3, 0, 2] (rustOrder [3, 0, 2]) 0 = [(0, 0), (2, 8), (1, 12)] ∧
    entryVarsOf [3, 0, 2] = 4 := by decide

/-- Ties keep their order; a single part of one entry gets `w = 1` (entry 1 is a gap). -/
theorem rust_placement_ties :
    placeAlong [1, 2, 1] (rustOrder [1, 2, 1]) 0 = [(1, 0), (0, 4), (2, 6)] ∧
    entryVarsOf [0] = 1 := by decide

end Placement

/-! ## 2. The extension of a placed part, and the selector -/

section Selector

variable {R : Type} [LawfulCommRing R]

/-- The part table `V` (on `2^n` entries) placed at `first` in the entry space, zero elsewhere. -/
def placed (n first : Nat) (V : Nat → R) : Nat → R :=
  fun j => if first ≤ j ∧ j < first + 2 ^ n then V (j - first) else zero

theorem block_iff (P c i lo : Nat) (hlo : lo < P) :
    (P * c ≤ lo + P * i ∧ lo + P * i < P * c + P) ↔ i = c := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases Nat.lt_trichotomy i c with h | h | h
    · have := Nat.mul_le_mul_left P (show i + 1 ≤ c by omega)
      rw [Nat.mul_succ] at this
      generalize P * i = A at *
      generalize P * c = B at *
      omega
    · exact h
    · have := Nat.mul_le_mul_left P (show c + 1 ≤ i by omega)
      rw [Nat.mul_succ] at this
      generalize P * i = A at *
      generalize P * c = B at *
      omega
  · rintro rfl
    omega

/-- **The selector formula.** For an aligned offset `first = 2^n c`,
`placed~(xs ++ ys) = V~(xs) · eq(ys, c)` (`xs` the `n` low variables). -/
theorem mle_placed (n first : Nat) (V : Nat → R) (xs ys : List R) (hxs : xs.length = n)
    (hal : 2 ^ n ∣ first) :
    mle (placed n first V) (xs ++ ys) = mul (mle V xs) (mle (ind (first / 2 ^ n)) ys) := by
  obtain ⟨c, hc⟩ := hal
  have hP : 0 < 2 ^ n := Nat.two_pow_pos n
  have hcdiv : first / 2 ^ n = c := by rw [hc, Nat.mul_div_cancel_left _ hP]
  rw [mle_append_left, hcdiv]
  have hfold : foldAll (placed n first V) xs = fun i => mul (ind c i) (mle V xs) := by
    funext i
    rw [foldAll_eq_mle_low, ← mle_scale]
    refine mle_congr xs (fun lo hlo => ?_)
    rw [hxs] at hlo
    unfold placed ind bitVal
    rw [hxs, hc]
    by_cases hi : i = c
    · subst hi
      rw [ite_eq_left_of_eq_true _ _ (eq_true ((block_iff _ _ _ _ hlo).mpr rfl)), decide_eq_true rfl]
      simp only [↓reduceIte, one_mul]
      congr 1
      omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hi ((block_iff _ _ _ _ hlo).mp h))), decide_eq_false hi]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact (LawfulCommRing.zero_mul _).symm
  rw [hfold, mle_scale_right, mul_comm]

/-- `eq_at_index(point, idx) = Π_i (bit i of idx ? r_i : 1 - r_i)`, as the Rust folds it. -/
def eqAtIndexRs : List R → Nat → R
  | [], _ => one
  | r :: rs, c => mul (if c % 2 = 1 then r else sub one r) (eqAtIndexRs rs (c / 2))

/-- **`eq_at_index` is the extension of the indicator.** -/
theorem eqAtIndexRs_eq : ∀ (ys : List R) (c : Nat), c < 2 ^ ys.length →
    eqAtIndexRs ys c = mle (ind c) ys
  | [], c, h => by
    have : c = 0 := by simp at h; omega
    subst this
    show (one : R) = bitVal (decide (0 = 0))
    rfl
  | y :: ys, c, h => by
    have h2 : c / 2 < 2 ^ ys.length := by
      simp only [List.length_cons, Nat.pow_succ] at h; omega
    rw [mle_ind_cons, ← eqAtIndexRs_eq ys (c / 2) h2]
    rfl

/-- The Rust `M` of a target without index: the placed parts' compressed records, summed (the
`^=` of `entry_table`). `pl` is the placement `(k, first_k)`, `V k` part `k`'s table. -/
def entryTable (ws : List Nat) (V : Nat → Nat → R) : List (Nat × Nat) → Nat → R
  | [], _ => zero
  | (k, f) :: pl, j => add (placed (ws.getD k 0) f (V k) j) (entryTable ws V pl j)

/-- The verifier's `M~(r)`: `Σ_k eq(r[w_k..], first_k >> w_k) · T_k~(r[..w_k])` (`entry_eval` with
`part_selectors`, the part values combined by `γ`). -/
def entryEvalParts (ws : List Nat) (V : Nat → Nat → R) (r : List R) : List (Nat × Nat) → R
  | [] => zero
  | (k, f) :: pl => add (mul (eqAtIndexRs (r.drop (ws.getD k 0)) (f / 2 ^ ws.getD k 0))
      (mle (V k) (r.take (ws.getD k 0)))) (entryEvalParts ws V r pl)

/-- **The verifier evaluates the table the prover sums.** For aligned parts inside `2^|r|`,
the extension of the Rust `M` at `r` is the selector-weighted sum of the parts' values. -/
theorem mle_entryTable (ws : List Nat) (V : Nat → Nat → R) (r : List R) : ∀ pl : List (Nat × Nat),
    (∀ k f, (k, f) ∈ pl → 2 ^ ws.getD k 0 ∣ f ∧ f + 2 ^ ws.getD k 0 ≤ 2 ^ r.length) →
    mle (entryTable ws V pl) r = entryEvalParts ws V r pl
  | [], _ => mle_const zero r
  | (k, f) :: pl, h => by
    have ⟨hal, hfit⟩ := h k f List.mem_cons_self
    have ih := mle_entryTable ws V r pl (fun k' f' h' => h k' f' (List.mem_cons_of_mem _ h'))
    show mle (fun j => add (placed (ws.getD k 0) f (V k) j) (entryTable ws V pl j)) r = _
    rw [mle_add, ih]
    simp only [entryEvalParts]
    congr 1
    have hn : ws.getD k 0 ≤ r.length := by
      apply Classical.byContradiction; intro hn
      have : 2 ^ r.length < 2 ^ ws.getD k 0 := Nat.pow_lt_pow_right (by decide) (by omega)
      omega
    have hidx : f / 2 ^ ws.getD k 0 < 2 ^ (r.drop (ws.getD k 0)).length := by
      rw [List.length_drop, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
        Nat.sub_add_cancel hn]
      have := Nat.two_pow_pos (ws.getD k 0)
      omega
    rw [eqAtIndexRs_eq _ _ hidx, mul_comm]
    conv => lhs; rw [← List.take_append_drop (ws.getD k 0) r]
    exact mle_placed _ _ _ _ _ (by rw [List.length_take]; omega) hal

/-- **`M(j)` on disjoint intervals**: the covering part's value, or zero. -/
theorem entryTable_at (ws : List Nat) (V : Nat → Nat → R) : ∀ (pl : List (Nat × Nat)) (j : Nat),
    (pl.map Prod.fst).Nodup →
    (∀ k f k' f', (k, f) ∈ pl → (k', f') ∈ pl → k ≠ k' →
      f + 2 ^ ws.getD k 0 ≤ f' ∨ f' + 2 ^ ws.getD k' 0 ≤ f) →
    (∀ k f, (k, f) ∈ pl → f ≤ j → j < f + 2 ^ ws.getD k 0 → entryTable ws V pl j = V k (j - f)) ∧
    ((∀ k f, (k, f) ∈ pl → ¬ (f ≤ j ∧ j < f + 2 ^ ws.getD k 0)) → entryTable ws V pl j = zero)
  | [], j, _, _ => ⟨fun _ _ h => by simp at h, fun _ => rfl⟩
  | (k0, f0) :: pl, j, hnd, hdis => by
    have hnd' : k0 ∉ pl.map Prod.fst ∧ (pl.map Prod.fst).Nodup := List.nodup_cons.mp hnd
    have ih := entryTable_at ws V pl j hnd'.2
      (fun k f k' f' h h' hne => hdis k f k' f' (List.mem_cons_of_mem _ h) (List.mem_cons_of_mem _ h') hne)
    refine ⟨fun k f hkf h1 h2 => ?_, fun hgap => ?_⟩
    · simp only [entryTable]
      rcases List.mem_cons.mp hkf with he | hkf'
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        rw [ih.2 (fun k' f' hk' hin => ?_)]
        · unfold placed; rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, h2⟩), add_zero]
        · have hne : k ≠ k' := fun hkk => hnd'.1 (by subst hkk; exact List.mem_map.mpr ⟨_, hk', rfl⟩)
          rcases hdis k f k' f' List.mem_cons_self (List.mem_cons_of_mem _ hk') hne with h | h <;> omega
      · have hne : k0 ≠ k := fun hkk => hnd'.1 (by subst hkk; exact List.mem_map.mpr ⟨_, hkf', rfl⟩)
        have hout : ¬ (f0 ≤ j ∧ j < f0 + 2 ^ ws.getD k0 0) := fun hin => by
          rcases hdis k0 f0 k f List.mem_cons_self (List.mem_cons_of_mem _ hkf') hne with h | h <;> omega
        unfold placed
        rw [ite_eq_right_of_eq_false _ _ (eq_false hout), zero_add]
        exact ih.1 k f hkf' h1 h2
    · simp only [entryTable]
      unfold placed
      rw [ite_eq_right_of_eq_false _ _ (eq_false (hgap k0 f0 List.mem_cons_self)), zero_add]
      exact ih.2 (fun k f h => hgap k f (List.mem_cons_of_mem _ h))

end Selector

/-! ## 3. The record of an entry, and the per-part lookup -/

section Records

variable {R : Type} [LawfulIntegralDomain R]

/-- The record at global entry `j`: the covering part's record `rec k (j - first_k)`, or the
all-zero record of `C` words in a gap. -/
def entryAt (ws : List Nat) (rec : Nat → Nat → List Nat) (C : Nat) (pl : List (Nat × Nat)) (j : Nat) :
    List Nat :=
  match pl.find? (fun kf => decide (kf.2 ≤ j ∧ j < kf.2 + 2 ^ ws.getD kf.1 0)) with
  | some (k, f) => rec k (j - f)
  | none => List.replicate C 0

theorem compress_zero (τb : List R) : compress τb 0 = zero := by
  unfold compress
  rw [mle_congr (w := fun _ => zero) τb (fun b _ => by unfold wordBits; simp [bitVal]), mle_const]

theorem coord_zeros (τb γ : List R) : ∀ C, coord τb γ (List.replicate C 0) = zero := by
  intro C
  unfold coord
  rw [List.map_replicate, compress_zero]
  generalize γ = γ
  induction C generalizing γ with
  | zero => cases γ <;> rfl
  | succ C ih =>
    cases γ with
    | nil => rfl
    | cons g gs =>
      show linComb (add zero (mul g zero)) _ gs = zero
      rw [LawfulCommRing.mul_zero, add_zero]
      exact ih gs

/-- **`M(j)` is the compressed record at `j`.** With the Rust's coordinate compression per part
(`V k j' = coord(rec k j')`) on disjoint intervals, `entry_table` is `coord ∘ entryAt`. -/
theorem entryTable_eq_coord (ws : List Nat) (rec : Nat → Nat → List Nat) (C : Nat)
    (τb γ : List R) (pl : List (Nat × Nat)) (hnd : (pl.map Prod.fst).Nodup)
    (hdis : ∀ k f k' f', (k, f) ∈ pl → (k', f') ∈ pl → k ≠ k' →
      f + 2 ^ ws.getD k 0 ≤ f' ∨ f' + 2 ^ ws.getD k' 0 ≤ f) (j : Nat) :
    entryTable ws (fun k j' => coord τb γ (rec k j')) pl j = coord τb γ (entryAt ws rec C pl j) := by
  have hat := entryTable_at ws (fun k j' => coord τb γ (rec k j')) pl j hnd hdis
  unfold entryAt
  cases hf : pl.find? (fun kf => decide (kf.2 ≤ j ∧ j < kf.2 + 2 ^ ws.getD kf.1 0)) with
  | none =>
    simp only []
    rw [coord_zeros]
    refine hat.2 (fun k f hkf hin => ?_)
    have := List.find?_eq_none.mp hf (k, f) hkf
    simp only [decide_eq_true_eq] at this
    exact this hin
  | some kf =>
    obtain ⟨k, f⟩ := kf
    simp only []
    have hmem := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [decide_eq_true_eq] at hp
    exact hat.1 k f hmem hp.1 hp.2

/-- In a gap the record is all zeros; in part `k` at lane `u` it is `rec k u`. -/
theorem entryAt_part (ws : List Nat) (rec : Nat → Nat → List Nat) (C : Nat) (pl : List (Nat × Nat))
    (hnd : (pl.map Prod.fst).Nodup)
    (hdis : ∀ k f k' f', (k, f) ∈ pl → (k', f') ∈ pl → k ≠ k' →
      f + 2 ^ ws.getD k 0 ≤ f' ∨ f' + 2 ^ ws.getD k' 0 ≤ f)
    (k f u : Nat) (hkf : (k, f) ∈ pl) (hu : u < 2 ^ ws.getD k 0) :
    entryAt ws rec C pl (f + u) = rec k u := by
  unfold entryAt
  cases hf : pl.find? (fun kf => decide (kf.2 ≤ f + u ∧ f + u < kf.2 + 2 ^ ws.getD kf.1 0)) with
  | none =>
    have := List.find?_eq_none.mp hf (k, f) hkf
    simp only [decide_eq_true_eq] at this
    omega
  | some kf =>
    obtain ⟨k', f'⟩ := kf
    have hmem := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [decide_eq_true_eq] at hp
    by_cases hk : k' = k
    · subst hk
      have hff : f' = f := by
        apply Classical.byContradiction; intro hne
        have h1 : (k', f') ∈ pl := hmem
        -- same key twice in a duplicate-free key list
        have := List.nodup_iff_pairwise_ne.mp hnd
        clear this
        have hkeys : ∀ (l : List (Nat × Nat)), (l.map Prod.fst).Nodup → ∀ a b b',
            (a, b) ∈ l → (a, b') ∈ l → b = b' := by
          intro l hl a b b' h1 h2
          induction l with
          | nil => simp at h1
          | cons x xs ih =>
            have hl' : x.1 ∉ xs.map Prod.fst ∧ (xs.map Prod.fst).Nodup := List.nodup_cons.mp hl
            rcases List.mem_cons.mp h1 with e1 | e1 <;> rcases List.mem_cons.mp h2 with e2 | e2
            · rw [← e1] at e2; cases e2; rfl
            · exact absurd (List.mem_map.mpr ⟨_, e2, by rw [← e1]⟩) hl'.1
            · exact absurd (List.mem_map.mpr ⟨_, e1, by rw [← e2]⟩) hl'.1
            · exact ih hl'.2 e1 e2
        exact hne (hkeys pl hnd k' f' f hmem hkf)
      subst hff
      simp only []
      congr 1
      omega
    · rcases hdis k f k' f' hkf hmem (Ne.symm hk) with h | h <;> omega

/-- **The per-part lookup conclusion.** Over the Rust placement, if an enabled port of row `u₀`
reads a tuple other than the record at its pointer — part `k`'s record `rec k u` when
`σ = first_k + u`, the zero record in a gap — the lookup defect vanishes on at most
`(6 + C + m_k + P) · |S|^(n-1)` of the coins. (`lookup_link_rejects` with `entry := entryAt`,
which `entryTable_eq_coord` identifies with the table the index side sums.) -/
theorem parts_lookup_rejects [DecidableEq R] (S : List R) (hS : S.Nodup) (ws : List Nat)
    (rec : Nat → Nat → List Nat) (ms : List Nat) (host : Nat → Nat)
    (P C : Nat) (en : Nat → Nat → R) (σ : Nat → Nat → Nat) (port : Nat → Nat → List Nat)
    (s₀ u₀ : Nat) (hs : s₀ < P) (hk : host s₀ < ms.length)
    (hu : u₀ < 2 ^ ms.getD (host s₀) 0) (hen : en s₀ u₀ ≠ zero)
    (hlp : (port s₀ u₀).length = C)
    (hrecC : ∀ k u, (rec k u).length = C)
    (hwp : ∀ x ∈ port s₀ u₀, x < 2 ^ 64) (hwr : ∀ k u, ∀ x ∈ rec k u, x < 2 ^ 64)
    (hbad : entryAt ws rec C (placeAlong ws (rustOrder ws) 0) (σ s₀ u₀) ≠ port s₀ u₀) :
    ((tuples S ((6 + C) + (ms.sum + P))).filter (fun z => decide
        (lookupDefect ms host P en σ port (entryAt ws rec C (placeAlong ws (rustOrder ws) 0))
          ((z.take (6 + C)).take 6) ((z.take (6 + C)).drop 6)
          ((z.drop (6 + C)).take ms.sum) ((z.drop (6 + C)).drop ms.sum) = zero))).length * S.length
      ≤ ((6 + C) + (ms.getD (host s₀) 0 + P)) * S.length ^ ((6 + C) + (ms.sum + P)) := by
  have hlenC : ∀ j, (entryAt ws rec C (placeAlong ws (rustOrder ws) 0) j).length = C := fun j => by
    unfold entryAt
    split
    · exact hrecC _ _
    · simp
  have hwe : ∀ j, ∀ x ∈ entryAt ws rec C (placeAlong ws (rustOrder ws) 0) j, x < 2 ^ 64 := fun j x hx => by
    unfold entryAt at hx
    split at hx
    · exact hwr _ _ x hx
    · rw [List.eq_of_mem_replicate hx]; exact Nat.two_pow_pos 64
  exact lookup_link_rejects S hS ms host P C en σ port _ s₀ u₀ hs hk hu hen hlp (hlenC _) hwp
    (hwe _) hbad

end Records

/-! ## 4. Falsifiers -/

section Falsifiers

attribute [local instance] boolRing

/-- Part 0 of one entry `[a]` and part 1 of two entries `[b, c]`, placed in the GIVEN order
(smallest first): part 1 lands at the misaligned offset 1. -/
def misPl : List (Nat × Nat) := placeAlong [0, 1] [0, 1] 0

def misV : Nat → Nat → Bool := fun k j => if k = 0 then false else (j == 0)

/-- **Misaligned placement breaks the selector formula.** With `a = 0, b = 1, c = 0` the table
summed is `(0, 1, 0, 0)`, its extension at `(1, 0)` is `1`, and the verifier's formula gives `0`. -/
theorem misaligned_selector_wrong :
    misPl = [(0, 0), (1, 1)] ∧
    mle (entryTable [0, 1] misV misPl) [true, false] = true ∧
    entryEvalParts [0, 1] misV [true, false] misPl = false := by decide

/-- The Rust order on the same parts aligns them (`[b, c]` first, at 0; `[a]` at 2) and the
formula agrees with the table at every Boolean point. -/
theorem aligned_selector_right :
    placeAlong [0, 1] (rustOrder [0, 1]) 0 = [(1, 0), (0, 2)] ∧
    ∀ r ∈ tuples [false, true] 2,
      mle (entryTable [0, 1] misV (placeAlong [0, 1] (rustOrder [0, 1]) 0)) r
        = entryEvalParts [0, 1] misV r (placeAlong [0, 1] (rustOrder [0, 1]) 0) := by decide

end Falsifiers

section Overlap

variable {R : Type} [LawfulIntegralDomain R]

/-- `compress` is additive over XOR in characteristic 2. -/
theorem compress_xor (h2 : Char2 R) (τb : List R) (x y : Nat) :
    compress τb (x ^^^ y) = add (compress τb x) (compress τb y) := by
  unfold compress
  rw [← mle_add]
  refine mle_congr τb (fun b _ => ?_)
  unfold wordBits bitVal
  rw [Nat.testBit_xor]
  cases x.testBit b <;> cases y.testBit b <;>
    simp only [Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ↓reduceIte, add_zero, zero_add]
  exact (add_self_char2 h2 one).symm

/-- **Overlapping parts forge a record.** If two one-word parts shared an entry, `entry_table`
would hold `x_τ + y_τ` there, and a port reading `x ^^^ y` (neither part's record) would have
zero defect at every coin `(τ_b, γ)`. Disjoint placement (`placeAlong_disjoint`) rules it out. -/
theorem overlap_xor_forges (h2 : Char2 R) (τb γ : List R) (x y : Nat) :
    sub (add (coord τb γ [x]) (coord τb γ [y])) (coord τb γ [x ^^^ y]) = zero := by
  cases γ with
  | nil => show sub (add zero zero) zero = zero; rw [add_zero, LawfulCommRing.sub_zero]
  | cons g gs =>
    show sub (add (linComb (add zero (mul g (compress τb x))) [] gs)
        (linComb (add zero (mul g (compress τb y))) [] gs))
      (linComb (add zero (mul g (compress τb (x ^^^ y)))) [] gs) = zero
    cases gs <;>
    · show sub (add (add zero (mul g (compress τb x))) (add zero (mul g (compress τb y))))
          (add zero (mul g (compress τb (x ^^^ y)))) = zero
      rw [compress_xor h2, zero_add, zero_add, zero_add, ← left_distrib, LawfulCommRing.sub_self]

/-- **A gap passes an all-zero port.** The gap's record is all zeros, so a port whose `C`
coordinates are all zero has zero defect against it at every coin. -/
theorem gap_zero_port_passes (τb γ : List R) (C : Nat) :
    portDefect τb γ (List.replicate C 0) (List.replicate C 0) = zero := by
  unfold portDefect
  exact LawfulCommRing.sub_self _

end Overlap

#assert_std_axioms rust_placement_sound
#assert_std_axioms mle_placed
#assert_std_axioms mle_entryTable
#assert_std_axioms entryTable_eq_coord
#assert_std_axioms entryAt_part
#assert_std_axioms parts_lookup_rejects
#assert_std_axioms misaligned_selector_wrong
#assert_std_axioms overlap_xor_forges

end Dsig.Piop.PointerLink
