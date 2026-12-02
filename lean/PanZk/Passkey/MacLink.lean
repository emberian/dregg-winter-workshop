/-! # The MAC that links the passkey's two proofs

The zero-knowledge passkey proves its binary half by VOLE-in-the-head and P-256 over `F_p`, and
both commit the bits P-256 reads: the key `(x, y)` and the digest `e`, 768 bits in six blocks
`X_1 .. X_6` of a binary field `F` (`GF(2^128)` in the design). Each proof also commits a mask
`b ∈ F`. After both commitments the verifier draws `a_1 .. a_6`, the prover reveals
`m = Σ a_j X_j + b`, and each proof checks it against its own copy of the blocks and the mask
(Frigo and shelat, ePrint 2024/2010, Protocol 3.8, with the key's multiplier public).

* `mac_change_one` (single-coordinate binding): if the two proofs hold different blocks at `j`, two
  challenge vectors that differ only at `j` do not both make the MACs agree.
* `mac_one_rep_count` / `mac_reps_sound` (multi-repetition independent-challenge binding): across
  `r` independent challenge tuples over `F^m`, if `X_vole ≠ X_fp`, at most `|F|^{r (m - 1)}` out of
  `|F|^{r m}` challenge tuples make all `r` MACs agree, so the accepting fraction is at most
  `|F|^{-r}`. For `REPS = 3`, `BLOCKS = 6`, `|F| = 2^128`, at most `|F|^{15}` of `|F|^{18}` tuples
  accept (`error ≤ 2^-384 < 2^-265`).
* `mac_hiding` / `mac_reps_hiding` (joint `r`-mask HVZK bijection): in characteristic 2,
  `bs ↦ macTuple A xs bs` is an explicit involution on `F^r`; every observed MAC tuple `ms ∈ F^r`
  has a unique mask tuple `bs = macTuple A xs ms`, and `reprogMasks` bijectively reprograms masks
  between any two witness block vectors `xs, xs'`.
* `parity_eq_xor`: how the `F_p` proof computes a bit of `m` without binary arithmetic. A bit of
  `Σ a_j X_j + b` is a XOR of bits, and the XOR of bits `c_k ∧ x_k` is the parity of the integer
  `S = Σ c_k x_k`; if `S = 2 q + m` with `m ≤ 1`, then `m` is that XOR.

Composition with the full passkey proof system is in `PanZk.Passkey.ZkPasskeySound`. -/

namespace PanZk.Passkey.MacLink

set_option autoImplicit false

section field

variable {F : Type} [Lean.Grind.Field F] [Lean.Grind.IsCharP F 2]

/-- `Σ a_j X_j + b` over paired lists. -/
def mac : List F → List F → F → F
  | a :: as, x :: xs, b => a * x + mac as xs b
  | _, _, b => b

theorem mac_add_index (as as' xs : List F) (b : F) (j : Nat) (hj : j < xs.length)
    (hl : as.length = xs.length) (hl' : as'.length = xs.length)
    (hsame : ∀ i (hi : i < xs.length), i ≠ j → as[i]'(by omega) = as'[i]'(by omega)) :
    mac as xs b + mac as' xs b = (as[j]'(by omega) + as'[j]'(by omega)) * xs[j] := by
  induction xs generalizing as as' j with
  | nil => simp at hj
  | cons x xs ih =>
    match as, as', hl, hl' with
    | a :: as, a' :: as', hl, hl' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl hl'
      simp only [mac]
      match j with
      | 0 =>
        have heq : as = as' := List.ext_getElem (by omega) fun i h1 h2 =>
          hsame (i + 1) (by simp; omega) (by omega)
        have hrest : mac as xs b = mac as' xs b := by rw [heq]
        simp only [List.getElem_cons_zero, hrest]
        grind
      | j + 1 =>
        have ha : a = a' := hsame 0 (by simp) (by omega)
        have := ih as as' j (by simp at hj; omega) hl hl' fun i hi hne => hsame (i + 1) (by simp; omega) (by omega)
        simp only [List.getElem_cons_succ, ha] at this ⊢
        grind

/-- **Binding.** Blocks that differ at `j`, under masks fixed before the challenge: two
challenge vectors that differ only at `j` do not both make the MACs agree. -/
theorem mac_change_one (as as' xs xs' : List F) (b b' : F) (j : Nat) (hj : j < xs.length)
    (hlx : xs'.length = xs.length) (hl : as.length = xs.length) (hl' : as'.length = xs.length)
    (hdiff : xs[j] ≠ xs'[j]'(by omega))
    (hsame : ∀ i (hi : i < xs.length), i ≠ j → as[i]'(by omega) = as'[i]'(by omega))
    (hne : as[j]'(by omega) ≠ as'[j]'(by omega)) :
    ¬ (mac as xs b = mac as xs' b' ∧ mac as' xs b = mac as' xs' b') := by
  intro ⟨h, h'⟩
  have e1 := mac_add_index as as' xs b j hj hl hl' hsame
  have e2 := mac_add_index as as' xs' b' j (by omega) (by omega) (by omega)
    fun i hi hne => hsame i (by omega) hne
  have hsum : (as[j]'(by omega) + as'[j]'(by omega)) * (xs[j] + xs'[j]'(by omega)) = 0 := by
    rw [Lean.Grind.Semiring.left_distrib, ← e1, ← e2, h, h']
    grind
  have ha : as[j]'(by omega) + as'[j]'(by omega) ≠ 0 := fun e => hne (by grind)
  have hx : xs[j] + xs'[j]'(by omega) ≠ 0 := fun e => hdiff (by grind)
  exact hx (by
    have := congrArg (fun z => (as[j]'(by omega) + as'[j]'(by omega))⁻¹ * z) hsum
    simp only at this
    grind)

/-- **Hiding.** For fixed challenges and blocks, the mask determines the MAC one to one. -/
theorem mac_hiding (as xs : List F) (b b' : F) : mac as xs b = mac as xs b' ↔ b = b' := by
  induction as generalizing xs with
  | nil => simp [mac]
  | cons a as ih =>
    cases xs with
    | nil => simp [mac]
    | cons x xs => simp only [mac]; constructor <;> intro h <;> grind

theorem mac_add_mask (as xs : List F) (b c : F) : mac as xs (b + c) = mac as xs b + c := by
  induction as generalizing xs with
  | nil => rfl
  | cons a as ih =>
    cases xs with
    | nil => rfl
    | cons x xs => simp only [mac, ih xs]; grind

/-- In characteristic 2, adding the MAC twice cancels the witness sum and recovers the mask. -/
theorem mac_invol (as xs : List F) (b : F) : mac as xs (mac as xs b) = b := by
  induction as generalizing xs with
  | nil => rfl
  | cons a as ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [mac]
      rw [show a * x + mac as xs b = mac as xs b + a * x by grind, mac_add_mask, ih xs]
      grind

/-! ## Multi-repetition MAC binding and joint HVZK -/

/-- The deployed MAC link parameters (`crates/panzk-passkey/src/mac.rs`). -/
def BLOCKS : Nat := 6
def REPS : Nat := 3

/-- Evaluate `r` independent MACs `mac A[rep] xs bs[rep]` in parallel. -/
def macTuple : List (List F) → List F → List F → List F
  | a :: as, xs, b :: bs => mac a xs b :: macTuple as xs bs
  | _, _, _ => []

omit [Lean.Grind.IsCharP F 2] in
theorem macTuple_length : ∀ (A : List (List F)) (xs bs : List F),
    A.length = bs.length → (macTuple A xs bs).length = A.length
  | [], _, [], _ => rfl
  | _ :: as, xs, _ :: bs, h => by
    simp only [macTuple, List.length_cons] at h ⊢
    rw [macTuple_length as xs bs (by omega)]
  | [], _, _ :: _, h | _ :: _, _, [], h => by simp at h

/-- **Joint involution.** Applying `macTuple A xs` twice recovers every mask. -/
theorem macTuple_invol : ∀ (A : List (List F)) (xs bs : List F),
    A.length = bs.length → macTuple A xs (macTuple A xs bs) = bs
  | [], _, [], _ => rfl
  | a :: as, xs, b :: bs, h => by
    simp only [macTuple, List.length_cons] at h ⊢
    rw [mac_invol, macTuple_invol as xs bs (by omega)]
  | [], _, _ :: _, h | _ :: _, _, [], h => by simp at h

/-- Reprogramming map from masks for `xs` to masks for `xs'` that produces the exact same
observed MAC tuple `ms`. -/
def reprogMasks (A : List (List F)) (xs xs' bs : List F) : List F :=
  macTuple A xs' (macTuple A xs bs)

/-- **Joint `r`-mask HVZK bijection (`mac_reps_hiding`).**
For any fixed repetition challenges `A` of length `r` and any witness block vectors `xs, xs'`:
1. `bs ↦ macTuple A xs bs` is an explicit involution on `F^r` (hence a bijection);
2. every target MAC tuple `ms` of length `r` has a unique preimage mask `bs = macTuple A xs ms`;
3. `reprogMasks A xs xs'` bijectively maps any `r`-mask tuple for `xs` to the unique `r`-mask
   tuple for `xs'` yielding the identical MAC tuple, with explicit inverse `reprogMasks A xs' xs`. -/
theorem mac_reps_hiding (r : Nat) (A : List (List F)) (xs xs' : List F) (hA : A.length = r) :
    (∀ bs : List F, bs.length = r → macTuple A xs (macTuple A xs bs) = bs) ∧
    (∀ bs bs' : List F, bs.length = r → bs'.length = r →
      (macTuple A xs bs = macTuple A xs bs' ↔ bs = bs')) ∧
    (∀ ms : List F, ms.length = r →
      (macTuple A xs ms).length = r ∧
      macTuple A xs (macTuple A xs ms) = ms ∧
      ∀ bs : List F, bs.length = r → macTuple A xs bs = ms → bs = macTuple A xs ms) ∧
    (∀ bs : List F, bs.length = r →
      (reprogMasks A xs xs' bs).length = r ∧
      macTuple A xs' (reprogMasks A xs xs' bs) = macTuple A xs bs ∧
      reprogMasks A xs' xs (reprogMasks A xs xs' bs) = bs) := by
  have hinv : ∀ (ys bs : List F), bs.length = r → macTuple A ys (macTuple A ys bs) = bs :=
    fun ys bs hbs => macTuple_invol A ys bs (by omega)
  have hlen : ∀ (ys bs : List F), bs.length = r → (macTuple A ys bs).length = r :=
    fun ys bs hbs => (macTuple_length A ys bs (by omega)).trans hA
  refine ⟨fun bs hbs => hinv xs bs hbs, fun bs bs' hbs hbs' => ?_, fun ms hms => ?_, fun bs hbs => ?_⟩
  · constructor
    · intro h
      have := congrArg (macTuple A xs) h
      rwa [hinv xs bs hbs, hinv xs bs' hbs'] at this
    · intro h; rw [h]
  · refine ⟨hlen xs ms hms, hinv xs ms hms, fun bs hbs h => ?_⟩
    rw [← h, hinv xs bs hbs]
  · refine ⟨hlen xs' _ (hlen xs bs hbs), hinv xs' _ (hlen xs bs hbs), ?_⟩
    simp only [reprogMasks, hinv xs' _ (hlen xs bs hbs), hinv xs bs hbs]

/-! ### Cartesian product counting for independent challenges -/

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

theorem mem_prodN {α : Type} (univ : List α) (hall : ∀ x : α, x ∈ univ) :
    ∀ (m : Nat) (l : List α), l.length = m → l ∈ prodN univ m
  | 0, [], _ => by simp [prodN]
  | 0, _ :: _, h => by simp at h
  | m + 1, [], h => by simp at h
  | m + 1, x :: t, h => by
    simp only [prodN, List.mem_flatMap, List.mem_map]
    exact ⟨x, hall x, t, mem_prodN univ hall m t (by simpa using h), rfl⟩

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

theorem sum_map_le_mul {α : Type} (f : α → Nat) (c : Nat) :
    ∀ l : List α, (∀ a ∈ l, f a ≤ c) → (l.map f).sum ≤ l.length * c
  | [], _ => by simp
  | a :: l, h => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have ha := h a List.mem_cons_self
    have hl := sum_map_le_mul f c l fun x hx => h x (List.mem_cons_of_mem _ hx)
    omega

/-- Double counting over a Cartesian product `A × B`. -/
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

/-- Filtering a list with at most one satisfying element. -/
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

theorem filter_false_nil {α : Type} : ∀ l : List α, l.filter (fun _ => false) = []
  | [] => rfl
  | _ :: l => by simp [filter_false_nil l]

/-- Exact counting for a conjunction on `A × B` whose two predicates depend on separate factors. -/
theorem prod_filter_and {α β : Type} (A : List α) (B : List β) (P : α → Bool) (Q : β → Bool) :
    ((A.flatMap fun a => B.map fun b => (a, b)).filter fun p => P p.1 && Q p.2).length =
      (A.filter P).length * (B.filter Q).length := by
  induction A with
  | nil => simp
  | cons a A ih =>
    rw [List.flatMap_cons, List.filter_append, List.length_append, filter_map_length, ih, List.filter_cons]
    cases hp : P a
    · simp only [hp, Bool.false_and, Bool.false_eq_true, ↓reduceIte, filter_false_nil, List.length_nil, Nat.zero_add]
    · simp only [hp, Bool.true_and, ↓reduceIte, List.length_cons, Nat.succ_mul]
      exact Nat.add_comm _ _

def consAnd {α : Type} (P : α → Bool) (Q : List α → Bool) : List α → Bool
  | a :: rest => P a && Q rest
  | [] => false

theorem prodN_succ_filter_and {α : Type} (U : List α) (r : Nat) (P : α → Bool) (Q : List α → Bool) :
    ((prodN U (r + 1)).filter (consAnd P Q)).length =
      (U.filter P).length * ((prodN U r).filter Q).length := by
  have h1 := prod_filter_and U (prodN U r) P Q
  rw [← h1, prodN, filter_flatMap_length, filter_flatMap_length]
  congr 1
  apply List.map_congr_left
  intro a _
  rw [filter_map_length, filter_map_length]
  rfl

/-- Exact counting form of `mac_reps_hiding`: for fixed challenges `A` of length `r`, any witness
`xs`, and any observed MAC tuple `ms` of length `r`, exactly one mask tuple in `univ^r` maps to
`ms` (so uniform `bs ∈ F^r` induces the uniform distribution on `F^r`, independent of `xs`). -/
theorem mac_reps_hiding_count [DecidableEq F] (univ : List F) (hnd : univ.Nodup)
    (hall : ∀ x : F, x ∈ univ) :
    ∀ (r : Nat) (A : List (List F)) (xs ms : List F), A.length = r → ms.length = r →
      ((prodN univ r).filter fun bs => decide (macTuple A xs bs = ms)).length = 1
  | 0, [], _, [], _, _ => by simp [prodN, macTuple]
  | 0, _ :: _, _, _, hA, _ => by simp at hA
  | 0, _, _, _ :: _, _, hm => by simp at hm
  | r + 1, [], _, _, hA, _ => by simp at hA
  | r + 1, _, _, [], _, hm => by simp at hm
  | r + 1, a :: as, xs, m :: ms, hA, hm => by
    have hcongr : (prodN univ (r + 1)).filter (fun bs => decide (macTuple (a :: as) xs bs = m :: ms)) =
        (prodN univ (r + 1)).filter (consAnd (fun b => decide (mac a xs b = m))
          (fun rest => decide (macTuple as xs rest = ms))) := by
      apply List.filter_congr
      intro bs hbs
      cases bs with
      | nil => have := mem_prodN_length univ (r + 1) [] hbs; simp at this
      | cons b rest => simp [consAnd, macTuple]
    rw [hcongr, prodN_succ_filter_and,
      mac_reps_hiding_count univ hnd hall r as xs ms (by simpa using hA) (by simpa using hm),
      Nat.mul_one]
    have hle : (univ.filter fun b => decide (mac a xs b = m)).length ≤ 1 :=
      filter_le_one univ hnd _ fun x _ y _ hxy hx hy => by
        simp only [decide_eq_true_eq] at hx hy
        exact hxy ((mac_hiding a xs x y).mp (hx.trans hy.symm))
    have hmem : mac a xs m ∈ univ.filter fun b => decide (mac a xs b = m) := by
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨hall _, mac_invol a xs m⟩
    have hge : 1 ≤ (univ.filter fun b => decide (mac a xs b = m)).length :=
      List.length_pos_of_mem hmem
    omega

/-- **Single-repetition counting bound.** If `xs` and `xs'` of length `m` differ at some index
`j < m`, then out of all `|F|^m` challenge vectors in `univ^m`, at most `|F|^{m - 1}` make the
MACs agree. -/
theorem mac_one_rep_count [DecidableEq F] (univ : List F) (hnd : univ.Nodup) :
    ∀ (m : Nat) (xs xs' : List F) (b b' : F) (j : Nat)
      (hj : j < m) (hlx : xs.length = m) (hlx' : xs'.length = m),
      xs[j]'(by omega) ≠ xs'[j]'(by omega) →
      ((prodN univ m).filter fun as => decide (mac as xs b = mac as xs' b')).length ≤
        univ.length ^ (m - 1)
  | 0, _, _, _, _, _, hj, _, _, _ => by omega
  | m + 1, [], _, _, _, _, _, hlx, _, _ => by simp at hlx
  | m + 1, _, [], _, _, _, _, _, hlx', _ => by simp at hlx'
  | m + 1, x :: xs, x' :: xs', b, b', j, hj, hlx, hlx', hdiff => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlx hlx'
    rw [prodN, filter_flatMap_length]
    have hmap : (univ.map fun a => (((prodN univ m).map (a :: ·)).filter fun as =>
          decide (mac as (x :: xs) b = mac as (x' :: xs') b')).length) =
        univ.map fun a => ((prodN univ m).filter fun tail =>
          decide (mac (a :: tail) (x :: xs) b = mac (a :: tail) (x' :: xs') b')).length := by
      apply List.map_congr_left
      intro a _
      exact filter_map_length (a :: ·) _ (prodN univ m)
    rw [hmap, Nat.add_sub_cancel]
    match j with
    | 0 =>
      rw [sum_swap (fun a tail => decide (mac (a :: tail) (x :: xs) b = mac (a :: tail) (x' :: xs') b'))]
      have hbound : ∀ tail ∈ prodN univ m,
          (univ.filter fun a => decide (mac (a :: tail) (x :: xs) b = mac (a :: tail) (x' :: xs') b')).length ≤ 1 := by
        intro tail htail
        have htl := mem_prodN_length univ m tail htail
        apply filter_le_one univ hnd
        intro a _ a' _ hne ha ha'
        simp only [decide_eq_true_eq] at ha ha'
        exact mac_change_one (a :: tail) (a' :: tail) (x :: xs) (x' :: xs') b b' 0
          (by simp) (by simp [hlx, hlx']) (by simp [htl, hlx]) (by simp [htl, hlx])
          hdiff (fun i hi h0 => by cases i with | zero => exact absurd rfl h0 | succ i => rfl)
          hne ⟨ha, ha'⟩
      have hle := sum_map_le_mul _ 1 (prodN univ m) hbound
      rw [length_prodN, Nat.mul_one] at hle
      exact hle
    | j + 1 =>
      have hm1 : 1 ≤ m := by omega
      have hbound : ∀ a ∈ univ,
          ((prodN univ m).filter fun tail =>
            decide (mac (a :: tail) (x :: xs) b = mac (a :: tail) (x' :: xs') b')).length ≤
            univ.length ^ (m - 1) := by
        intro a _
        have hpred : (fun tail : List F =>
              decide (mac (a :: tail) (x :: xs) b = mac (a :: tail) (x' :: xs') b')) =
            (fun tail : List F =>
              decide (mac tail xs (b + a * x) = mac tail xs' (b' + a * x'))) := by
          funext tail
          simp only [mac, mac_add_mask]
          have hiff : (a * x + mac tail xs b = a * x' + mac tail xs' b') ↔
              (mac tail xs b + a * x = mac tail xs' b' + a * x') := by constructor <;> intro h <;> grind
          simp [hiff]
        rw [hpred]
        exact mac_one_rep_count univ hnd m xs xs' (b + a * x) (b' + a * x') j
          (by omega) hlx hlx' hdiff
      have hle := sum_map_le_mul _ (univ.length ^ (m - 1)) univ hbound
      have hpow : univ.length * univ.length ^ (m - 1) = univ.length ^ m := by
        rw [← Nat.pow_succ', show (m - 1).succ = m by omega]
      rw [hpow] at hle
      exact hle

/-- **Multi-repetition independent-challenge MAC binding (`mac_reps_sound`).**
If the two proofs hold different witness block lists `xs ≠ xs'` of length `m ≥ 1`, then across
`r` independent repetitions with challenge tuples in `(F^m)^r`, at most `|F|^{r (m - 1)}` tuples
out of `|F|^{r m}` make all `r` MACs agree, so the accepting count satisfies
`accepted.length * |F|^r ≤ |F|^{r m}`. -/
theorem mac_reps_count [DecidableEq F] (univ : List F) (hnd : univ.Nodup) (m : Nat)
    (xs xs' : List F) (hlx : xs.length = m) (hlx' : xs'.length = m) (hne : xs ≠ xs') :
    ∀ (r : Nat) (bs bs' : List F), bs.length = r → bs'.length = r →
      ((prodN (prodN univ m) r).filter fun A => decide (macTuple A xs bs = macTuple A xs' bs')).length ≤
        univ.length ^ (r * (m - 1))
  | 0, [], [], _, _ => by simp [prodN, macTuple]
  | 0, _ :: _, _, hb, _ => by simp at hb
  | 0, _, _ :: _, _, hb' => by simp at hb'
  | r + 1, [], _, hb, _ => by simp at hb
  | r + 1, _, [], _, hb' => by simp at hb'
  | r + 1, b :: bs, b' :: bs', hb, hb' => by
    have hdiff : ∃ j, ∃ hj : j < m, xs[j]'(by omega) ≠ xs'[j]'(by omega) := by
      apply Classical.byContradiction
      intro hno
      apply hne
      apply List.ext_getElem (by omega)
      intro j h1 h2
      apply Classical.byContradiction
      intro hd
      exact hno ⟨j, by omega, hd⟩
    obtain ⟨j, hj, hjd⟩ := hdiff
    have hcongr : (prodN (prodN univ m) (r + 1)).filter
          (fun A => decide (macTuple A xs (b :: bs) = macTuple A xs' (b' :: bs'))) =
        (prodN (prodN univ m) (r + 1)).filter
          (consAnd (fun a => decide (mac a xs b = mac a xs' b'))
            (fun rest => decide (macTuple rest xs bs = macTuple rest xs' bs'))) := by
      apply List.filter_congr
      intro A hA
      cases A with
      | nil => have := mem_prodN_length (prodN univ m) (r + 1) [] hA; simp at this
      | cons a rest => simp [consAnd, macTuple]
    rw [hcongr, prodN_succ_filter_and]
    have h1 := mac_one_rep_count univ hnd m xs xs' b b' j hj hlx hlx' hjd
    have h2 := mac_reps_count univ hnd m xs xs' hlx hlx' hne r bs bs' (by simpa using hb) (by simpa using hb')
    have hmul := Nat.mul_le_mul h1 h2
    rw [← Nat.pow_add, show (m - 1) + r * (m - 1) = (r + 1) * (m - 1) by rw [Nat.succ_mul, Nat.add_comm]] at hmul
    exact hmul

/-- **Multi-repetition MAC binding (ratio form + deployed `REPS = 3`, `BLOCKS = 6` specialization).**
For any `m ≥ 1`, `r` independent repetitions over `F`, and any `xs ≠ xs'` of length `m`:
1. at most `|F|^{r * (m - 1)}` out of `|F|^{r * m}` challenge tuples make all `r` MACs agree;
2. `accepted.length * |F|^r ≤ (prodN (prodN univ m) r).length`. -/
theorem mac_reps_sound [DecidableEq F] (univ : List F) (hnd : univ.Nodup) (r m : Nat) (hm : 1 ≤ m)
    (xs xs' : List F) (hlx : xs.length = m) (hlx' : xs'.length = m) (hne : xs ≠ xs')
    (bs bs' : List F) (hb : bs.length = r) (hb' : bs'.length = r) :
    ((prodN (prodN univ m) r).filter fun A => decide (macTuple A xs bs = macTuple A xs' bs')).length ≤
        univ.length ^ (r * (m - 1)) ∧
    ((prodN (prodN univ m) r).filter fun A => decide (macTuple A xs bs = macTuple A xs' bs')).length *
        univ.length ^ r ≤ (prodN (prodN univ m) r).length := by
  have hc := mac_reps_count univ hnd m xs xs' hlx hlx' hne r bs bs' hb hb'
  refine ⟨hc, ?_⟩
  rw [length_prodN, length_prodN, ← Nat.pow_mul, Nat.mul_comm m r]
  have hmul := Nat.mul_le_mul_right (univ.length ^ r) hc
  rw [← Nat.pow_add, show r * (m - 1) + r = r * m by
    have : r * (m - 1) + r * 1 = r * (m - 1 + 1) := (Nat.mul_add r (m - 1) 1).symm
    rw [Nat.mul_one, show m - 1 + 1 = m by omega] at this
    exact this] at hmul
  exact hmul

/-- **Deployed 3-repetition `GF(2^128)` passkey MAC link bound (`REPS = 3`, `BLOCKS = 6`).**
At `|F| = 2^128` (`GF(2^128)`), across `3` independent repetitions over the `6` interface blocks
`(qx, qy, e)`, at most `|F|^{3 * 5}` of `|F|^{3 * 6}` challenge tuples agree on differing blocks,
achieving RBR error `2^{-384} ≤ 2^{-B}` for every target `B ≤ 384` (in particular `B = 265`). -/
theorem mac_passkey_reps_sound [DecidableEq F] (univ : List F) (hnd : univ.Nodup)
    (hcard : univ.length = 2 ^ 128) (B : Nat) (hB : B ≤ 128 * REPS)
    (xs xs' : List F) (hlx : xs.length = BLOCKS) (hlx' : xs'.length = BLOCKS) (hne : xs ≠ xs')
    (bs bs' : List F) (hb : bs.length = REPS) (hb' : bs'.length = REPS) :
    ((prodN (prodN univ BLOCKS) REPS).filter fun A => decide (macTuple A xs bs = macTuple A xs' bs')).length ≤
        univ.length ^ (REPS * 5) ∧
    ((prodN (prodN univ BLOCKS) REPS).filter fun A => decide (macTuple A xs bs = macTuple A xs' bs')).length *
        2 ^ B ≤ (prodN (prodN univ BLOCKS) REPS).length := by
  obtain ⟨hc, hr⟩ := mac_reps_sound univ hnd REPS BLOCKS (by decide) xs xs' hlx hlx' hne bs bs' hb hb'
  refine ⟨hc, ?_⟩
  have hpow : 2 ^ B ≤ univ.length ^ REPS := by
    rw [hcard, ← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) hB
  exact Nat.le_trans (Nat.mul_le_mul_left _ hpow) hr

/-- Negative check: `2` repetitions over `GF(2^128)` give only `256` bits, below the QROM target
`B = 265`; `REPS = 3` gives `384 ≥ 265`. -/
theorem two_reps_below_qrom_target : ¬ (265 ≤ 128 * 2) ∧ 265 ≤ 128 * REPS := by
  decide

/-- Negative check: without fresh masks (fixing `b = 0`), two distinct block vectors produce
distinguishable MACs under challenge `[1, 0, ..., 0]`, breaking hiding. -/
theorem zero_mask_distinguishes_witness_blocks (x x' : F) (hne : x ≠ x') :
    mac [1] [x] 0 ≠ mac [1] [x'] 0 := by
  simp only [mac]
  intro h
  exact hne (by grind)

end field

/-! ## Parity -/

/-- The XOR of `c_k ∧ x_k`. -/
def xorAnd : List (Bool × Bool) → Bool
  | [] => false
  | (c, x) :: rest => (c && x) ^^ xorAnd rest

/-- The integer `Σ c_k x_k`. -/
def countAnd : List (Bool × Bool) → Nat
  | [] => 0
  | (c, x) :: rest => (if c && x then 1 else 0) + countAnd rest

theorem countAnd_mod_two (l : List (Bool × Bool)) : countAnd l % 2 = (xorAnd l).toNat := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨c, x⟩ := p
    simp only [countAnd, xorAnd]
    generalize xorAnd rest = r at ih ⊢
    generalize countAnd rest = n at ih ⊢
    cases c <;> cases x <;> cases r <;> simp [Bool.toNat] at ih ⊢ <;> omega

/-- **Parity.** If the integer sum of the selected bits is `2 q + m` with `m ≤ 1`, then `m` is
their XOR. -/
theorem parity_eq_xor (l : List (Bool × Bool)) (q m : Nat) (hm : m ≤ 1) (h : countAnd l = 2 * q + m) :
    m = (xorAnd l).toNat := by
  rw [← countAnd_mod_two, h]
  omega

end PanZk.Passkey.MacLink
