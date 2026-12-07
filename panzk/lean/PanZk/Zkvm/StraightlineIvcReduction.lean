/-!
# `PanZk.Zkvm.StraightlineIvcReduction` — Straight-line RO-Log Knowledge Extraction for `FlatSpineStep` IVC

`PanZk.Zkvm.BinExtRecursion.flatSpineStep_implies_chained_steps` inducts over an already-given
derivation of valid steps. A real recursive argument has no such derivation: it has a tip proof
and the adversary's random-oracle queries. Rewinding extractors re-run the prover `k` times per
level, `k^H` in total for depth `H`. This module extracts straight-line from the query log
(`[BCS16]` Merkle-tree extraction, round-by-round soundness as in `[CDHZ25]`):

1. `lookupRoot`: one pass over the log `List (Q × D)` returns the unique preimage of a digest, or
   no preimage, or an explicit collision `q₁ ≠ q₂` with equal digests (`lookupRoot_none`,
   `lookupRoot_unique`, `lookupRoot_collision`).
2. `extractIvcChain`: from the tip `(cur, root)` at height `H` it decodes the committed step table
   of `root`, checks the pinned `stepVk`, the transition `stepOk prev next`, and recurses on the
   predecessor root recorded in the table, down to genesis. No rewinding.
3. `straightline_ivc_knowledge_sound`: if the verifier accepts the tip, the extractor returns a
   complete chain `genesis = s₀ → s₁ → … → s_{H+1} = cur` (every link `stepOk`), OR an explicit
   collision in the log, OR a round-by-round bad event at some height `k ≤ H`. The only
   assumption is single-step straight-line soundness (`StepSound`): an accepted step proof either
   commits (through a logged oracle query) to a step table satisfying the step relation, which
   includes acceptance of the predecessor proof under the SAME `stepVk`, or hits that step's bad event.
4. `extractIvcChain_cost_linear_in_H`: the extractor's cost is at most `(H + 1) · (|roLog| + 1)`,
   linear in `H` with no `k^H` factor (`straightline_vs_rewinding_at_64`).
5. Error accounting: `union_bound_heights` (bad events over `H + 1` heights) and the birthday
   bound `birthday_collision_count` (`2 · #collisions ≤ Q (Q - 1) · N^(Q-1)` over `Q` uniform
   digests in a set of size `N`), composed in `straightline_ivc_error_bound`:
   `Pr[fail] ≤ (H + 1) ε_step + Q(Q-1)/(2N)`.
6. Negative tooth `collision_forges_unreachable_state`: for a Merkle-style step verifier that
   checks a boundary opening and a transition opening against one root, a hash with a collision
   lets the prover open a valid transition `0 → 1` and the boundary `0 → 1000` under the same
   root. The verifier accepts the unreachable state `1000`, the log contains the collision, and
   `lookupRoot` reports it. With an injective hash the same verifier is sound
   (`merkle_verifier_sound_of_injective`).
-/

namespace PanZk.Zkvm.StraightlineIvcReduction

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! ## 1. Random-oracle query log lookup -/

/-- Result of scanning a query log for the preimages of one digest. -/
inductive Lookup (Q : Type) where
  | none
  | unique (q : Q)
  | collision (q₁ q₂ : Q)
  deriving Repr

section Lookup

variable {Q D : Type} [DecidableEq Q] [DecidableEq D]

/-- One pass over the log collecting the preimages of `root`. -/
def lookupRoot (root : D) : List (Q × D) → Lookup Q
  | [] => .none
  | (q, d) :: rest =>
    if d = root then
      match lookupRoot root rest with
      | .none => .unique q
      | .unique q' => if q = q' then .unique q else .collision q q'
      | .collision a b => .collision a b
    else lookupRoot root rest

theorem lookupRoot_none (root : D) :
    ∀ log : List (Q × D), lookupRoot root log = .none → ∀ q, (q, root) ∉ log
  | [], _, q => by simp
  | (q₀, d) :: rest, h, q => by
    intro hm
    by_cases hd : d = root
    · subst hd
      cases hr : lookupRoot d rest with
      | none => simp [lookupRoot, hr] at h
      | unique q' =>
        by_cases hq : q₀ = q'
        · subst hq; simp [lookupRoot, hr] at h
        · simp [lookupRoot, hr, hq] at h
      | collision a b => simp [lookupRoot, hr] at h
    · simp only [lookupRoot, hd, ↓reduceIte] at h
      rcases List.mem_cons.mp hm with he | hm
      · exact hd (Prod.mk.inj he).2.symm
      · exact lookupRoot_none root rest h q hm

theorem lookupRoot_unique (root : D) :
    ∀ (log : List (Q × D)) (q : Q), lookupRoot root log = .unique q →
      (q, root) ∈ log ∧ ∀ q', (q', root) ∈ log → q' = q
  | [], q, h => by cases h
  | (q₀, d) :: rest, q, h => by
    by_cases hd : d = root
    · subst hd
      cases hr : lookupRoot d rest with
      | none =>
        simp only [lookupRoot, ↓reduceIte, hr, Lookup.unique.injEq] at h
        subst h
        refine ⟨List.mem_cons_self, fun q' hq' => ?_⟩
        rcases List.mem_cons.mp hq' with he | hm
        · exact (Prod.mk.inj he).1
        · exact absurd hm (lookupRoot_none d rest hr q')
      | unique q' =>
        by_cases hq : q₀ = q'
        · subst hq
          simp only [lookupRoot, ↓reduceIte, hr, Lookup.unique.injEq] at h
          subst h
          obtain ⟨_, huniq⟩ := lookupRoot_unique d rest q₀ hr
          refine ⟨List.mem_cons_self, fun q' hq' => ?_⟩
          rcases List.mem_cons.mp hq' with he | hm
          · exact (Prod.mk.inj he).1
          · exact huniq q' hm
        · simp [lookupRoot, hr, hq] at h
      | collision a b => simp [lookupRoot, hr] at h
    · simp only [lookupRoot, hd, ↓reduceIte] at h
      obtain ⟨hm, huniq⟩ := lookupRoot_unique root rest q h
      refine ⟨List.mem_cons_of_mem _ hm, fun q' hq' => ?_⟩
      rcases List.mem_cons.mp hq' with he | hm'
      · exact absurd (Prod.mk.inj he).2.symm hd
      · exact huniq q' hm'

theorem lookupRoot_collision (root : D) :
    ∀ (log : List (Q × D)) (a b : Q), lookupRoot root log = .collision a b →
      a ≠ b ∧ (a, root) ∈ log ∧ (b, root) ∈ log
  | [], a, b, h => by cases h
  | (q₀, d) :: rest, a, b, h => by
    by_cases hd : d = root
    · subst hd
      cases hr : lookupRoot d rest with
      | none => simp [lookupRoot, hr] at h
      | unique q' =>
        by_cases hq : q₀ = q'
        · subst hq; simp [lookupRoot, hr] at h
        · simp only [lookupRoot, ↓reduceIte, hr, hq, Lookup.collision.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨hq, List.mem_cons_self, List.mem_cons_of_mem _ (lookupRoot_unique d rest q' hr).1⟩
      | collision a' b' =>
        simp only [lookupRoot, ↓reduceIte, hr, Lookup.collision.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hne, ha, hb⟩ := lookupRoot_collision d rest a' b' hr
        exact ⟨hne, List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb⟩
    · simp only [lookupRoot, hd, ↓reduceIte] at h
      obtain ⟨hne, ha, hb⟩ := lookupRoot_collision root rest a b h
      exact ⟨hne, List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb⟩

/-- No two distinct logged queries share a digest. -/
def CollisionFree (log : List (Q × D)) : Prop :=
  ∀ q₁ q₂ d, (q₁, d) ∈ log → (q₂, d) ∈ log → q₁ = q₂

theorem lookupRoot_ne_collision_of_cf (log : List (Q × D)) (hcf : CollisionFree log) (root : D)
    (a b : Q) : lookupRoot root log ≠ .collision a b := fun h => by
  obtain ⟨hne, ha, hb⟩ := lookupRoot_collision root log a b h
  exact hne (hcf a b root ha hb)

end Lookup

/-! ## 2. Step tables, the step relation, and the extractor -/

/-- A decoded committed step table: the pinned step key, the transition `prev → next`, and the
root of the predecessor proof (none at genesis). -/
structure StepWit (S D : Type) where
  vk : D
  prev : S
  next : S
  prevRoot : Option D
  deriving DecidableEq, Repr

section Ivc

variable {S Q D : Type} [DecidableEq S] [DecidableEq Q] [DecidableEq D]

/-- The step relation at height `h` (`h + 1` transitions from genesis) for statement
`(vk, g, cur)`: the table pins `vk`, ends at `cur`, makes one valid transition, and either starts
at genesis (`h = 0`) or carries a predecessor root accepted at height `h - 1` under the SAME `vk`. -/
def StepSat (stepOk : S → S → Bool) (Accepts : D → S → S → Nat → D → Prop)
    (vk : D) (g cur : S) : Nat → StepWit S D → Prop
  | 0, w => w.vk = vk ∧ w.next = cur ∧ stepOk w.prev w.next = true ∧ w.prev = g ∧ w.prevRoot = none
  | k + 1, w => w.vk = vk ∧ w.next = cur ∧ stepOk w.prev w.next = true ∧
      ∃ r, w.prevRoot = some r ∧ Accepts vk g w.prev k r

/-- **Single-step straight-line soundness.** An accepted step proof with committed root `root`
either commits, through a query recorded in `log`, to a table satisfying `StepSat`, or hits the
step's round-by-round bad event `RbrBad h cur root` (which covers an unqueried root). -/
def StepSound (log : List (Q × D)) (decode : Q → StepWit S D) (stepOk : S → S → Bool)
    (Accepts : D → S → S → Nat → D → Prop) (RbrBad : Nat → S → D → Prop) (vk : D) (g : S) : Prop :=
  ∀ cur h root, Accepts vk g cur h root →
    (∃ q, (q, root) ∈ log ∧ StepSat stepOk Accepts vk g cur h (decode q)) ∨ RbrBad h cur root

/-- Extractor output. -/
inductive Extracted (S Q D : Type) where
  | chain (states : List S)
  | collision (q₁ q₂ : Q) (root : D)
  | bad (height : Nat) (cur : S) (root : D)

/-- Append the next state to an extracted chain. -/
def Extracted.extend {Q D : Type} (s : S) : Extracted S Q D → Extracted S Q D
  | .chain ss => .chain (ss ++ [s])
  | e => e

/-- Local, decidable part of `StepSat`. -/
def localOk (stepOk : S → S → Bool) (vk : D) (cur : S) (w : StepWit S D) : Bool :=
  decide (w.vk = vk) && decide (w.next = cur) && stepOk w.prev w.next

/-- **The straight-line extractor** with its cost (log entries scanned plus one decode per step). -/
def extractIvcChain (log : List (Q × D)) (decode : Q → StepWit S D) (stepOk : S → S → Bool)
    (vk : D) (g : S) : Nat → S → D → Extracted S Q D × Nat
  | 0, cur, root =>
    match lookupRoot root log with
    | .none => (.bad 0 cur root, log.length + 1)
    | .collision a b => (.collision a b root, log.length + 1)
    | .unique q =>
      let w := decode q
      if localOk stepOk vk cur w && decide (w.prev = g) && decide (w.prevRoot = none) then
        (.chain [w.prev, w.next], log.length + 1)
      else (.bad 0 cur root, log.length + 1)
  | k + 1, cur, root =>
    match lookupRoot root log with
    | .none => (.bad (k + 1) cur root, log.length + 1)
    | .collision a b => (.collision a b root, log.length + 1)
    | .unique q =>
      let w := decode q
      if localOk stepOk vk cur w then
        match w.prevRoot with
        | some r =>
          let rec_ := extractIvcChain log decode stepOk vk g k w.prev r
          (rec_.1.extend w.next, rec_.2 + (log.length + 1))
        | none => (.bad (k + 1) cur root, log.length + 1)
      else (.bad (k + 1) cur root, log.length + 1)

/-- Consecutive states are related by `stepOk`. -/
def ChainOk (stepOk : S → S → Bool) : List S → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => stepOk a b = true ∧ ChainOk stepOk (b :: rest)

theorem chainOk_append (stepOk : S → S → Bool) :
    ∀ (ss : List S) (a b : S), ChainOk stepOk ss → ss.getLast? = some a → stepOk a b = true →
      ChainOk stepOk (ss ++ [b])
  | [], _, _, _, h, _ => by cases h
  | [x], a, b, _, h, hab => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    subst h
    exact ⟨hab, trivial⟩
  | x :: y :: rest, a, b, hc, h, hab => by
    obtain ⟨hxy, hrest⟩ := hc
    have h' : (y :: rest).getLast? = some a := by
      rw [List.getLast?_cons_cons] at h; exact h
    exact ⟨hxy, chainOk_append stepOk (y :: rest) a b hrest h' hab⟩

/-- A complete extracted execution of `h + 1` transitions from `g` to `cur`. -/
def ValidChain (stepOk : S → S → Bool) (g cur : S) (h : Nat) (ss : List S) : Prop :=
  ss.length = h + 2 ∧ ss.head? = some g ∧ ss.getLast? = some cur ∧ ChainOk stepOk ss

/-- The extractor outcomes the soundness theorem allows: a valid chain, a genuine collision, or
a `bad` output backed by a round-by-round bad event at some height `≤ H`. -/
def ExtractOk (log : List (Q × D)) (stepOk : S → S → Bool) (RbrBad : Nat → S → D → Prop)
    (g cur : S) (h : Nat) (e : Extracted S Q D) : Prop :=
  (∃ ss, e = .chain ss ∧ ValidChain stepOk g cur h ss) ∨
  (∃ a b r, e = .collision a b r ∧ a ≠ b ∧ (a, r) ∈ log ∧ (b, r) ∈ log) ∨
  ((∃ k c r, e = .bad k c r) ∧ ∃ k c r, k ≤ h ∧ RbrBad k c r)

/-- Outputs are correct by the extractor's own checks: a `chain` is a valid execution, a
`collision` is a genuine collision in the log. -/
theorem extract_intrinsic (log : List (Q × D)) (decode : Q → StepWit S D) (stepOk : S → S → Bool)
    (vk : D) (g : S) : ∀ (H : Nat) (cur : S) (root : D),
      let e := (extractIvcChain log decode stepOk vk g H cur root).1
      (∃ ss, e = .chain ss ∧ ValidChain stepOk g cur H ss) ∨
      (∃ a b r, e = .collision a b r ∧ a ≠ b ∧ (a, r) ∈ log ∧ (b, r) ∈ log) ∨
      (∃ k c r, e = .bad k c r) := by
  intro H
  induction H with
  | zero =>
    intro cur root
    simp only [extractIvcChain]
    split
    · exact Or.inr (Or.inr ⟨_, _, _, rfl⟩)
    · rename_i a b hc
      exact Or.inr (Or.inl ⟨a, b, root, rfl, lookupRoot_collision root log a b hc⟩)
    · split
      · rename_i q0 _ hok
        simp only [localOk, Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨⟨⟨⟨_, hnext⟩, hst⟩, hprev⟩, _⟩ := hok
        refine Or.inl ⟨_, rfl, rfl, by simp [hprev], by simp [hnext], hst, trivial⟩
      · exact Or.inr (Or.inr ⟨_, _, _, rfl⟩)
  | succ k ih =>
    intro cur root
    simp only [extractIvcChain]
    split
    · exact Or.inr (Or.inr ⟨_, _, _, rfl⟩)
    · rename_i a b hc
      exact Or.inr (Or.inl ⟨a, b, root, rfl, lookupRoot_collision root log a b hc⟩)
    · rename_i q0 _
      split
      · rename_i hok
        simp only [localOk, Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨⟨_, hnext⟩, hst⟩ := hok
        split
        · rename_i r _
          rcases ih (decode q0).prev r with ⟨ss, hss, hlen, hhead, hlast, hchain⟩ | ⟨a, b, r2, he, hab⟩ |
              ⟨k', c, r2, he⟩
          · refine Or.inl ⟨ss ++ [(decode q0).next], by rw [hss]; rfl, by simp [hlen], ?_,
              by simp [hnext], chainOk_append stepOk ss _ _ hchain hlast hst⟩
            cases ss with
            | nil => simp at hlen
            | cons x xs => simpa using hhead
          · exact Or.inr (Or.inl ⟨a, b, r2, by rw [he]; rfl, hab⟩)
          · exact Or.inr (Or.inr ⟨k', c, r2, by rw [he]; rfl⟩)
        · exact Or.inr (Or.inr ⟨_, _, _, rfl⟩)
      · exact Or.inr (Or.inr ⟨_, _, _, rfl⟩)

theorem extend_eq_bad {Q D : Type} (s : S) (e : Extracted S Q D) (k : Nat) (c : S) (r : D)
    (h : e.extend s = .bad k c r) : e = .bad k c r := by
  cases e with
  | chain ss => cases h
  | collision a b r' => cases h
  | bad k' c' r' => exact h

/-- A `bad` output on an accepted statement is backed by a bad event at some height `≤ H`. -/
theorem extract_bad_backed (log : List (Q × D)) (decode : Q → StepWit S D)
    (stepOk : S → S → Bool) (Accepts : D → S → S → Nat → D → Prop) (RbrBad : Nat → S → D → Prop)
    (vk : D) (g : S) (hstep : StepSound log decode stepOk Accepts RbrBad vk g) :
    ∀ (H : Nat) (cur : S) (root : D), Accepts vk g cur H root →
      ∀ k c r, (extractIvcChain log decode stepOk vk g H cur root).1 = .bad k c r →
        ∃ k₂ c₂ r₂, k₂ ≤ H ∧ RbrBad k₂ c₂ r₂ := by
  intro H
  induction H with
  | zero =>
    intro cur root hacc k c r he
    refine ⟨0, cur, root, Nat.le_refl 0, ?_⟩
    rcases hstep cur 0 root hacc with ⟨q, hq, hsat⟩ | hb
    · exfalso
      simp only [extractIvcChain] at he
      split at he
      · rename_i hn; exact lookupRoot_none root log hn q hq
      · cases he
      · rename_i q0 hu
        rw [(lookupRoot_unique root log q0 hu).2 q hq] at hsat
        obtain ⟨hvk, hnext, hst, hprev, hpr⟩ := hsat
        have hok : (localOk stepOk vk cur (decode q0) && decide ((decode q0).prev = g) &&
            decide ((decode q0).prevRoot = none)) = true := by
          have hst' : stepOk g cur = true := by rw [← hprev, ← hnext]; exact hst
          simp only [localOk, hvk, hnext, hprev, hpr, hst', decide_true, Bool.and_self]
        simp only [hok, ↓reduceIte] at he
        cases he
    · exact hb
  | succ k ih =>
    intro cur root hacc k' c r he
    rcases hstep cur (k + 1) root hacc with ⟨q, hq, hsat⟩ | hb
    · simp only [extractIvcChain] at he
      split at he
      · rename_i hn; exact absurd hq (lookupRoot_none root log hn q)
      · cases he
      · rename_i q0 hu
        rw [(lookupRoot_unique root log q0 hu).2 q hq] at hsat
        obtain ⟨hvk, hnext, hst, r', hr', hpacc⟩ := hsat
        have hok : localOk stepOk vk cur (decode q0) = true := by
          have hst' : stepOk (decode q0).prev cur = true := by rw [← hnext]; exact hst
          simp only [localOk, hvk, hnext, hst', decide_true, Bool.and_self]
        simp only [hok, ↓reduceIte, hr'] at he
        obtain ⟨k₂, c₂, r₂, hk₂, hb₂⟩ := ih (decode q0).prev r' hpacc k' c r (extend_eq_bad _ _ _ _ _ he)
        exact ⟨k₂, c₂, r₂, by omega, hb₂⟩
    · exact ⟨k + 1, cur, root, Nat.le_refl _, hb⟩

/-- **Total straight-line extraction soundness (`straightline_ivc_knowledge_sound`).** For ANY
depth `H` and any query log, if the verifier accepts the tip statement `(vk, g, cur)` at height
`H` with root `root`, then `extractIvcChain` (no rewinding) returns a complete valid chain
`g = s₀ → s₁ → … → s_{H+1} = cur`, or an explicit collision `q₁ ≠ q₂` with equal digests in the
log, or a failure backed by a round-by-round bad event at some height `≤ H`. -/
theorem straightline_ivc_knowledge_sound (log : List (Q × D)) (decode : Q → StepWit S D)
    (stepOk : S → S → Bool) (Accepts : D → S → S → Nat → D → Prop) (RbrBad : Nat → S → D → Prop)
    (vk : D) (g : S) (hstep : StepSound log decode stepOk Accepts RbrBad vk g)
    (H : Nat) (cur : S) (root : D) (hacc : Accepts vk g cur H root) :
    ExtractOk log stepOk RbrBad g cur H (extractIvcChain log decode stepOk vk g H cur root).1 := by
  rcases extract_intrinsic log decode stepOk vk g H cur root with h | h | ⟨k, c, r, he⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨⟨k, c, r, he⟩,
      extract_bad_backed log decode stepOk Accepts RbrBad vk g hstep H cur root hacc k c r he⟩)

/-- With a collision-free log, extraction yields a valid chain or a bad event. -/
theorem straightline_ivc_knowledge_sound_cf (log : List (Q × D)) (hcf : CollisionFree log)
    (decode : Q → StepWit S D) (stepOk : S → S → Bool) (Accepts : D → S → S → Nat → D → Prop)
    (RbrBad : Nat → S → D → Prop) (vk : D) (g : S)
    (hstep : StepSound log decode stepOk Accepts RbrBad vk g)
    (H : Nat) (cur : S) (root : D) (hacc : Accepts vk g cur H root) :
    (∃ ss, ValidChain stepOk g cur H ss) ∨ ∃ k c r, k ≤ H ∧ RbrBad k c r := by
  rcases straightline_ivc_knowledge_sound log decode stepOk Accepts RbrBad vk g hstep H cur root hacc
    with ⟨ss, _, hv⟩ | ⟨a, b, r, _, hne, ha, hb⟩ | ⟨_, hbad⟩
  · exact Or.inl ⟨ss, hv⟩
  · exact absurd (hcf a b r ha hb) hne
  · exact Or.inr hbad

/-! ## 3. Linear extraction cost -/

/-- **Linear runtime (`extractIvcChain_cost_linear_in_H`).** The extractor scans the log once per
height: cost `≤ (H + 1) · stepExtractCost |roLog|` with `stepExtractCost L = L + 1`. -/
theorem extractIvcChain_cost_linear_in_H (log : List (Q × D)) (decode : Q → StepWit S D)
    (stepOk : S → S → Bool) (vk : D) (g : S) :
    ∀ (H : Nat) (cur : S) (root : D),
      (extractIvcChain log decode stepOk vk g H cur root).2 ≤ (H + 1) * (log.length + 1) := by
  intro H
  induction H with
  | zero =>
    intro cur root
    simp only [extractIvcChain]
    split
    · simp
    · simp
    · split <;> simp
  | succ k ih =>
    intro cur root
    simp only [extractIvcChain]
    split
    · rw [Nat.succ_mul]; omega
    · rw [Nat.succ_mul]; omega
    · rename_i q0 _
      split
      · split
        · rename_i r _
          have := ih (decode q0).prev r
          show (extractIvcChain log decode stepOk vk g k (decode q0).prev r).2 + (log.length + 1) ≤ _
          rw [Nat.succ_mul]; omega
        · rw [Nat.succ_mul]; omega
      · rw [Nat.succ_mul]; omega

/-- Rewinding comparison: at depth `64` with a `2^40`-entry log, straight-line extraction costs
`< 2^47` steps, while a 2-way rewinding tree alone has `2^64` leaves. -/
theorem straightline_vs_rewinding_at_64 : (64 + 1) * (2 ^ 40 + 1) < 2 ^ 47 ∧ 2 ^ 47 < 2 ^ 64 := by
  decide

end Ivc

/-! ## 4. Error accounting: union over heights and the birthday bound -/

section Errors

theorem sum_map_const {A : Type} (l : List A) (c : Nat) : (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul]; omega

theorem sum_map_add' {A : Type} (l : List A) (f g : A → Nat) :
    (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_map_mul_right' {A : Type} (l : List A) (f : A → Nat) (c : Nat) :
    (l.map fun a => f a * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]

theorem filter_length_mono {A : Type} (l : List A) (p q : A → Bool) (h : ∀ x ∈ l, p x = true → q x = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have ih' := ih fun y hy => h y (List.mem_cons_of_mem x hy)
    simp only [List.filter_cons]
    cases hp : p x
    · cases hq : q x <;> simp <;> omega
    · have hq := h x List.mem_cons_self hp
      simp [hq]; omega

theorem length_filter_flatMap_cons {A : Type} (C : List A) (T : List (List A)) (p : List A → Bool) :
    ((C.flatMap fun a => T.map (a :: ·)).filter p).length =
      (C.map fun a => (T.filter fun l => p (a :: l)).length).sum := by
  induction C with
  | nil => rfl
  | cons a C ih =>
    rw [List.flatMap_cons, List.filter_append, List.length_append, ih, List.map_cons,
      List.sum_cons, List.filter_map, List.length_map]
    rfl

/-- `Q`-tuples over `S`. -/
def tuples {α : Type} (S : List α) : Nat → List (List α)
  | 0 => [[]]
  | k + 1 => S.flatMap fun a => (tuples S k).map (a :: ·)

theorem tuples_length {α : Type} (S : List α) : ∀ k, (tuples S k).length = S.length ^ k
  | 0 => rfl
  | k + 1 => by
    simp only [tuples, List.length_flatMap, List.length_map, tuples_length S k]
    rw [sum_map_const, Nat.pow_succ, Nat.mul_comm]

theorem tuples_mem_length {α : Type} (S : List α) : ∀ k xs, xs ∈ tuples S k → xs.length = k
  | 0, xs, h => by simp [tuples] at h; subst h; rfl
  | k + 1, xs, h => by
    simp only [tuples, List.mem_flatMap, List.mem_map] at h
    obtain ⟨a, _, ys, hys, rfl⟩ := h
    simp [tuples_mem_length S k ys hys]

theorem length_filter_or_le {A : Type} (l : List A) (p q : A → Bool) :
    (l.filter fun x => p x || q x).length ≤ (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.filter_cons]
    cases hp : p x <;> cases hq : q x <;> simp [hp, hq] <;> omega

/-- Union bound over `n` events on a finite coin list. -/
theorem union_bound_heights {Ω : Type} (coins : List Ω) (bad : Nat → Ω → Bool) :
    ∀ n, (coins.filter fun ω => (List.range n).any fun k => bad k ω).length ≤
      ((List.range n).map fun k => (coins.filter (bad k)).length).sum
  | 0 => by simp
  | n + 1 => by
    have ih := union_bound_heights coins bad n
    have e : (coins.filter fun ω => (List.range (n + 1)).any fun k => bad k ω) =
        coins.filter fun ω => ((List.range n).any fun k => bad k ω) || bad n ω := by
      apply List.filter_congr; intro ω _; rw [List.range_succ, List.any_append]; simp
    rw [e, List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    exact Nat.le_trans (length_filter_or_le coins _ _) (Nat.add_le_add_right ih _)

variable {α : Type} [DecidableEq α]

/-- Some digest value repeats. -/
def hasDup : List α → Bool
  | [] => false
  | a :: l => decide (a ∈ l) || hasDup l

theorem filter_eq_length_le_one (S : List α) (hS : S.Nodup) (d : α) :
    (S.filter fun a => decide (a = d)).length ≤ 1 := by
  induction S with
  | nil => simp
  | cons x S ih =>
    have hnd := List.nodup_cons.mp hS
    simp only [List.filter_cons]
    by_cases hx : x = d
    · subst hx
      have : (S.filter fun a => decide (a = x)) = [] :=
        List.filter_eq_nil_iff.mpr fun a ha => by simp; intro h; subst h; exact hnd.1 ha
      simp [this]
    · simp [hx]; exact ih hnd.2

theorem filter_mem_length_le (S : List α) (hS : S.Nodup) :
    ∀ ds : List α, (S.filter fun a => decide (a ∈ ds)).length ≤ ds.length
  | [] => by simp
  | d :: ds => by
    have h1 := length_filter_or_le S (fun a => decide (a = d)) (fun a => decide (a ∈ ds))
    have h2 := filter_eq_length_le_one S hS d
    have h3 := filter_mem_length_le S hS ds
    have e : (S.filter fun a => decide (a ∈ d :: ds)) =
        S.filter fun a => decide (a = d) || decide (a ∈ ds) := by
      apply List.filter_congr; intro a _; simp
    rw [e, List.length_cons]; omega

theorem sum_swap {A B : Type} (S : List A) (T : List B) (f : A → B → Bool) :
    (S.map fun a => (T.filter (f a)).length).sum = (T.map fun b => (S.filter fun a => f a b).length).sum := by
  induction S with
  | nil => simp only [List.map_nil, List.sum_nil, List.filter_nil, List.length_nil]; rw [sum_map_const]; simp
  | cons a S ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.filter_cons]
    clear ih
    induction T with
    | nil => simp
    | cons b T ihT =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases h : f a b <;> simp [h] <;> omega

theorem sum_map_le {A : Type} (l : List A) (f g : A → Nat) (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem a hb))


/-- **Birthday bound (`birthday_collision_count`).** Among the `N^Q` tuples of `Q` digests drawn
from a set of `N` values, those with a repeated digest number at most `Q (Q - 1) / 2 · N^(Q-1)`. -/
theorem birthday_collision_count (S : List α) (hS : S.Nodup) :
    ∀ Q, ((tuples S Q).filter hasDup).length * 2 ≤ Q * (Q - 1) * S.length ^ (Q - 1)
  | 0 => by simp [tuples, hasDup]
  | Q + 1 => by
    have ih := birthday_collision_count S hS Q
    simp only [tuples]
    have hcount : ((S.flatMap fun a => (tuples S Q).map (a :: ·)).filter hasDup).length =
        (S.map fun a => ((tuples S Q).filter fun ds => decide (a ∈ ds) || hasDup ds).length).sum :=
      length_filter_flatMap_cons S (tuples S Q) hasDup
    rw [hcount]
    have hle : (S.map fun a => ((tuples S Q).filter fun ds => decide (a ∈ ds) || hasDup ds).length).sum ≤
        (S.map fun a => ((tuples S Q).filter fun ds => decide (a ∈ ds)).length).sum +
          S.length * ((tuples S Q).filter hasDup).length := by
      have := sum_map_le S _ (fun a => ((tuples S Q).filter fun ds => decide (a ∈ ds)).length +
        ((tuples S Q).filter hasDup).length) (fun a _ => length_filter_or_le _ _ _)
      rw [sum_map_add', sum_map_const] at this
      exact this
    have hswap := sum_swap S (tuples S Q) (fun a ds => decide (a ∈ ds))
    have hmem : ((tuples S Q).map fun ds => (S.filter fun a => decide (a ∈ ds)).length).sum ≤
        ((tuples S Q).map fun _ => Q).sum :=
      sum_map_le _ _ _ fun ds hds => by
        have := filter_mem_length_le S hS ds
        rw [tuples_mem_length S Q ds hds] at this; exact this
    rw [sum_map_const, tuples_length] at hmem
    rw [← hswap] at hmem
    show _ ≤ (Q + 1) * (Q + 1 - 1) * S.length ^ (Q + 1 - 1)
    simp only [Nat.add_sub_cancel]
    cases Q with
    | zero =>
      simp [tuples, hasDup] at ih hmem hle ⊢
      omega
    | succ Q' =>
      simp only [Nat.add_sub_cancel] at ih
      have hpow : S.length * S.length ^ Q' = S.length ^ (Q' + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have h2 := Nat.mul_le_mul_left S.length ih
      have e1 : S.length * ((Q' + 1) * Q' * S.length ^ Q') = (Q' + 1) * Q' * S.length ^ (Q' + 1) := by
        rw [← hpow]; grind
      rw [e1] at h2
      have e2 : (Q' + 1 + 1) * (Q' + 1) * S.length ^ (Q' + 1) =
          2 * ((Q' + 1) * S.length ^ (Q' + 1)) + (Q' + 1) * Q' * S.length ^ (Q' + 1) := by grind
      rw [e2]
      grind

/-- **Error budget (`straightline_ivc_error_bound`).** Over a finite coin space, if each of the
`H + 1` heights' bad events has count `≤ εnum · |Ω| / εden`, and the collision event has count
`≤ cnum · |Ω| / cden`, then extraction fails (no valid chain) on at most
`(H + 1) εnum / εden + cnum / cden` of the coins. With `cnum / cden = Q (Q - 1) / (2 N)` from
`birthday_collision_count` this is `(H + 1) ε_step + Q^2 / 2^λ`. -/
theorem straightline_ivc_error_bound {Ω : Type} (coins : List Ω) (H : Nat)
    (fail : Ω → Bool) (badAt : Nat → Ω → Bool) (coll : Ω → Bool)
    (hfail : ∀ ω, fail ω = true → coll ω = true ∨ (List.range (H + 1)).any (fun k => badAt k ω) = true)
    (εnum εden cnum cden : Nat)
    (hbad : ∀ k, k < H + 1 → (coins.filter (badAt k)).length * εden ≤ εnum * coins.length)
    (hcoll : (coins.filter coll).length * cden ≤ cnum * coins.length) :
    (coins.filter fail).length * (εden * cden) ≤
      ((H + 1) * εnum * cden + cnum * εden) * coins.length := by
  have h1 : (coins.filter fail).length ≤ (coins.filter coll).length +
      (coins.filter fun ω => (List.range (H + 1)).any fun k => badAt k ω).length := by
    have hsub : (coins.filter fail).length ≤
        (coins.filter fun ω => coll ω || (List.range (H + 1)).any fun k => badAt k ω).length :=
      filter_length_mono coins _ _ fun ω _ hf => by
        rcases hfail ω hf with h | h <;> simp [h]
    exact Nat.le_trans hsub (length_filter_or_le coins _ _)
  have h2 := union_bound_heights coins badAt (H + 1)
  have h3 : ((List.range (H + 1)).map fun k => (coins.filter (badAt k)).length).sum * εden ≤
      (H + 1) * (εnum * coins.length) := by
    have := sum_map_le (List.range (H + 1)) (fun k => (coins.filter (badAt k)).length * εden)
      (fun _ => εnum * coins.length) (fun k hk => hbad k (List.mem_range.mp hk))
    rw [sum_map_const, List.length_range] at this
    rw [sum_map_mul_right'] at this
    exact this
  have h4 := Nat.mul_le_mul_right (εden * cden) h1
  rw [Nat.add_mul] at h4
  have h5 : (coins.filter coll).length * (εden * cden) ≤ cnum * εden * coins.length := by
    have := Nat.mul_le_mul_right εden hcoll
    grind
  have h6 : (coins.filter fun ω => (List.range (H + 1)).any fun k => badAt k ω).length * (εden * cden)
      ≤ (H + 1) * εnum * cden * coins.length := by
    have := Nat.mul_le_mul_right cden (Nat.le_trans (Nat.mul_le_mul_right εden h2) h3)
    grind
  grind

theorem mem_zip_snd {A B : Type} : ∀ (l₁ : List A) (l₂ : List B) {x : A} {y : B},
    (x, y) ∈ List.zip l₁ l₂ → y ∈ l₂
  | [], _, _, _, h => by simp at h
  | _, [], _, _, h => by simp at h
  | _ :: as, _ :: bs, _, _, h => by
    simp only [List.zip_cons_cons, List.mem_cons] at h
    rcases h with heq | hmem
    · cases heq; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_zip_snd as bs hmem)

theorem zip_collision_implies_hasDup {Q_ty D_ty : Type} [DecidableEq D_ty] :
    ∀ (qs : List Q_ty) (ds : List D_ty) {a b : Q_ty} {r : D_ty},
      a ≠ b → (a, r) ∈ List.zip qs ds → (b, r) ∈ List.zip qs ds → hasDup ds = true
  | [], _, _, _, _, _, ha, _ => by simp at ha
  | _, [], _, _, _, _, ha, _ => by simp at ha
  | _ :: qs, _ :: ds, _, _, _, hne, ha, hb => by
    simp only [List.zip_cons_cons, List.mem_cons] at ha hb
    simp only [hasDup, Bool.or_eq_true, decide_eq_true_eq]
    rcases ha with ha0 | ha' <;> rcases hb with hb0 | hb'
    · cases ha0; cases hb0; exact absurd rfl hne
    · cases ha0; exact Or.inl (mem_zip_snd qs ds hb')
    · cases hb0; exact Or.inl (mem_zip_snd qs ds ha')
    · exact Or.inr (zip_collision_implies_hasDup qs ds hne ha' hb')

/-- Cartesian product of finite coin lists (RO digest draws × interactive step coins). -/
def ivcCoinPairs {A B : Type} (la : List A) (lb : List B) : List (A × B) :=
  la.flatMap fun a => lb.map fun b => (a, b)

theorem ivcCoinPairs_length {A B : Type} (la : List A) (lb : List B) :
    (ivcCoinPairs la lb).length = la.length * lb.length := by
  unfold ivcCoinPairs
  induction la with
  | nil => simp
  | cons _ la ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons,
      Nat.succ_mul]; omega

theorem ivcCoinPairs_filter_fst_length {A B : Type} (la : List A) (lb : List B) (p : A → Bool) :
    ((ivcCoinPairs la lb).filter fun c => p c.1).length = (la.filter p).length * lb.length := by
  unfold ivcCoinPairs
  induction la with
  | nil => simp
  | cons a la ih =>
    rw [List.flatMap_cons, List.filter_append, List.length_append, ih, List.filter_cons]
    rw [List.filter_map, List.length_map]
    cases hp : p a
    · have e : (lb.filter ((fun c : A × B => p c.1) ∘ fun b => (a, b))) = [] :=
        List.filter_eq_nil_iff.mpr fun b _ => by simp [Function.comp, hp]
      rw [e]; simp
    · have e : (lb.filter ((fun c : A × B => p c.1) ∘ fun b => (a, b))) = lb :=
        List.filter_eq_self.mpr fun b _ => by simp [Function.comp, hp]
      rw [e]; simp only [hp, ↓reduceIte, List.length_cons, Nat.succ_mul]; omega

/-- **End-to-end `extractIvcChain` soundness implication (`extractIvcChain_unreachable_accept_implies_coll_or_bad`).**
For ANY execution coin `ω`, let `log := List.zip (queriesOf ω) (digestsOf ω)`. If `cur` is
unreachable from `g` in `H + 1` valid steps (`∀ ss, ¬ ValidChain stepOk g cur H ss`) and
`StepSound` holds at `ω` with coin-bound step bad events `fun k _ _ => badAt k ω = true`, then tip
acceptance `acceptsOf ω vk g cur H (rootOf ω) = true` implies a digest collision
`hasDup (digestsOf ω) = true` OR a step round-by-round bad event at some height `k < H + 1`
— proved directly via `extractIvcChain` with NO external `hfail` hypothesis. -/
theorem extractIvcChain_unreachable_accept_implies_coll_or_bad
    {S Q_ty D_ty Ω : Type} [DecidableEq S] [DecidableEq Q_ty] [DecidableEq D_ty]
    (decode : Q_ty → StepWit S D_ty) (stepOk : S → S → Bool)
    (queriesOf : Ω → List Q_ty) (digestsOf : Ω → List D_ty)
    (acceptsOf : Ω → D_ty → S → S → Nat → D_ty → Bool)
    (badAt : Nat → Ω → Bool) (rootOf : Ω → D_ty)
    (vk : D_ty) (g cur : S) (H : Nat)
    (hunreach : ∀ ss, ¬ ValidChain stepOk g cur H ss)
    (hstep : ∀ ω, StepSound (List.zip (queriesOf ω) (digestsOf ω)) decode stepOk
      (fun v g0 c0 h r => acceptsOf ω v g0 c0 h r = true)
      (fun k _ _ => badAt k ω = true) vk g)
    (ω : Ω) (hacc : acceptsOf ω vk g cur H (rootOf ω) = true) :
    hasDup (digestsOf ω) = true ∨ (List.range (H + 1)).any (fun k => badAt k ω) = true := by
  rcases straightline_ivc_knowledge_sound (List.zip (queriesOf ω) (digestsOf ω)) decode stepOk
    (fun v g0 c0 h r => acceptsOf ω v g0 c0 h r = true) (fun k _ _ => badAt k ω = true)
    vk g (hstep ω) H cur (rootOf ω) hacc with
    ⟨ss, _, hv⟩ | ⟨a, b, _, _, hne, ha, hb⟩ | ⟨_, k, _, _, hk, hbad⟩
  · exact absurd hv (hunreach ss)
  · exact Or.inl (zip_collision_implies_hasDup (queriesOf ω) (digestsOf ω) hne ha hb)
  · exact Or.inr (List.any_eq_true.mpr ⟨k, List.mem_range.mpr (by omega), hbad⟩)

/-- **Composed end-to-end straight-line IVC soundness bound (`extractIvcChain_unreachable_accept_bound`).**
Over the joint coin space `AllCoins = ivcCoinPairs (tuples digests Q) stepCoins` (`Q` uniform
random-oracle digest draws from `digests` with `digests.Nodup`, paired with step verifier coins),
if each height `k ≤ H` has RBR bad-event rate `≤ εnum / εden` and `cur` is unreachable from `g`
in `H + 1` steps, then the verifier accepts `cur` on at most
`(H + 1) · (εnum / εden) + Q (Q - 1) / (2 · |digests|)` of `AllCoins` — derived end-to-end from
`extractIvcChain`, `union_bound_heights`, and `birthday_collision_count` without a free `hfail`
hypothesis. -/
theorem extractIvcChain_unreachable_accept_bound
    {S Q_ty D_ty StepCoin : Type} [DecidableEq S] [DecidableEq Q_ty] [DecidableEq D_ty]
    (digests : List D_ty) (hNodup : digests.Nodup) (Q : Nat) (stepCoins : List StepCoin)
    (decode : Q_ty → StepWit S D_ty) (stepOk : S → S → Bool)
    (queriesOf : List D_ty × StepCoin → List Q_ty)
    (acceptsOf : List D_ty × StepCoin → D_ty → S → S → Nat → D_ty → Bool)
    (badAt : Nat → List D_ty × StepCoin → Bool) (rootOf : List D_ty × StepCoin → D_ty)
    (vk : D_ty) (g cur : S) (H : Nat)
    (hunreach : ∀ ss, ¬ ValidChain stepOk g cur H ss)
    (hstep : ∀ ω, StepSound (List.zip (queriesOf ω) ω.1) decode stepOk
      (fun v g0 c0 h r => acceptsOf ω v g0 c0 h r = true)
      (fun k _ _ => badAt k ω = true) vk g)
    (εnum εden : Nat)
    (hbad : ∀ k, k < H + 1 →
      ((ivcCoinPairs (tuples digests Q) stepCoins).filter (badAt k)).length * εden ≤
        εnum * (ivcCoinPairs (tuples digests Q) stepCoins).length) :
    let AllCoins := ivcCoinPairs (tuples digests Q) stepCoins
    (AllCoins.filter fun ω => acceptsOf ω vk g cur H (rootOf ω)).length *
      (εden * (2 * digests.length)) ≤
      ((H + 1) * εnum * (2 * digests.length) + Q * (Q - 1) * εden) * AllCoins.length := by
  intro AllCoins
  have hcoll : (AllCoins.filter fun ω => hasDup ω.1).length * (2 * digests.length) ≤
      Q * (Q - 1) * AllCoins.length := by
    rw [ivcCoinPairs_filter_fst_length, ivcCoinPairs_length, tuples_length]
    cases Q with
    | zero => simp [tuples, hasDup]
    | succ Q' =>
      have hb := birthday_collision_count digests hNodup (Q' + 1)
      simp only [Nat.add_sub_cancel] at hb ⊢
      have hpow : digests.length ^ (Q' + 1) = digests.length ^ Q' * digests.length :=
        Nat.pow_succ digests.length Q'
      rw [hpow]
      have hm := Nat.mul_le_mul_right (digests.length * stepCoins.length) hb
      grind
  exact straightline_ivc_error_bound AllCoins H
    (fun ω => acceptsOf ω vk g cur H (rootOf ω)) badAt (fun ω => hasDup ω.1)
    (fun ω hacc => extractIvcChain_unreachable_accept_implies_coll_or_bad
      decode stepOk queriesOf Prod.fst acceptsOf badAt rootOf vk g cur H hunreach hstep ω hacc)
    εnum εden (Q * (Q - 1)) (2 * digests.length) hbad hcoll

end Errors

/-! ## 5. Negative tooth: a hash collision forges an unreachable state -/

section Tooth

/-- A Merkle-style step verifier: a boundary opening `bOpen` (endpoints) and a transition opening
`tOpen` (the transition check), both checked against the same committed root by the hash `Hh`. -/
def merkleVerify (Hh : StepWit Nat Nat → Nat) (stepOk : Nat → Nat → Bool) (vk g cur root : Nat)
    (bOpen tOpen : StepWit Nat Nat) : Bool :=
  decide (Hh bOpen = root) && decide (Hh tOpen = root) && decide (bOpen.vk = vk) &&
    decide (bOpen.prev = g) && decide (bOpen.next = cur) && stepOk tOpen.prev tOpen.next

/-- Positive control: with an injective hash both openings are the same table, so acceptance
implies the transition `g → cur` is valid. -/
theorem merkle_verifier_sound_of_injective (Hh : StepWit Nat Nat → Nat)
    (hinj : ∀ a b, Hh a = Hh b → a = b) (stepOk : Nat → Nat → Bool) (vk g cur root : Nat)
    (bOpen tOpen : StepWit Nat Nat)
    (hacc : merkleVerify Hh stepOk vk g cur root bOpen tOpen = true) : stepOk g cur = true := by
  simp only [merkleVerify, Bool.and_eq_true, decide_eq_true_eq] at hacc
  obtain ⟨⟨⟨⟨⟨hb, ht⟩, _⟩, hg⟩, hc⟩, hst⟩ := hacc
  have := hinj bOpen tOpen (hb.trans ht.symm)
  subst this
  rw [← hg, ← hc]; exact hst

/-- **Negative tooth (`collision_forges_unreachable_state`).** With the successor relation
`stepOk a b := b = a + 1` from genesis `0`, the state `1000` is unreachable in one step. Under a
hash with a collision (here constant), the prover opens the boundary `0 → 1000` and the valid
transition `0 → 1` under the same root; the verifier accepts. The log of the two openings
contains a collision, which `lookupRoot` reports, so without `CollisionFree roLog` the
extraction theorem cannot conclude a valid chain. -/
theorem collision_forges_unreachable_state :
    let stepOk : Nat → Nat → Bool := fun a b => b == a + 1
    let Hh : StepWit Nat Nat → Nat := fun _ => 7
    let bOpen : StepWit Nat Nat := ⟨42, 0, 1000, none⟩
    let tOpen : StepWit Nat Nat := ⟨42, 0, 1, none⟩
    let log : List (StepWit Nat Nat × Nat) := [(bOpen, Hh bOpen), (tOpen, Hh tOpen)]
    merkleVerify Hh stepOk 42 0 1000 7 bOpen tOpen = true ∧
      stepOk 0 1000 = false ∧
      (∀ s, stepOk 0 s = true → s = 1) ∧
      ¬ CollisionFree log ∧
      lookupRoot 7 log = .collision bOpen tOpen := by
  refine ⟨rfl, rfl, fun s h => by simpa using h, fun hcf => ?_, rfl⟩
  have := hcf ⟨42, 0, 1000, none⟩ ⟨42, 0, 1, none⟩ 7 List.mem_cons_self
    (List.mem_cons_of_mem _ List.mem_cons_self)
  cases this

end Tooth

/-- info: 'PanZk.Zkvm.StraightlineIvcReduction.straightline_ivc_knowledge_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms straightline_ivc_knowledge_sound
/-- info: 'PanZk.Zkvm.StraightlineIvcReduction.straightline_ivc_knowledge_sound_cf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms straightline_ivc_knowledge_sound_cf
/-- info: 'PanZk.Zkvm.StraightlineIvcReduction.extractIvcChain_cost_linear_in_H' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms extractIvcChain_cost_linear_in_H
/-- info: 'PanZk.Zkvm.StraightlineIvcReduction.birthday_collision_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms birthday_collision_count
/-- info: 'PanZk.Zkvm.StraightlineIvcReduction.straightline_ivc_error_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms straightline_ivc_error_bound
/-- info: 'PanZk.Zkvm.StraightlineIvcReduction.union_bound_heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms union_bound_heights
/-- info: 'PanZk.Zkvm.StraightlineIvcReduction.collision_forges_unreachable_state' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms collision_forges_unreachable_state
/-- info: 'PanZk.Zkvm.StraightlineIvcReduction.merkle_verifier_sound_of_injective' depends on axioms: [propext] -/
#guard_msgs in
#print axioms merkle_verifier_sound_of_injective
/-- info: 'PanZk.Zkvm.StraightlineIvcReduction.lookupRoot_unique' depends on axioms: [propext] -/
#guard_msgs in
#print axioms lookupRoot_unique
/-- info: 'PanZk.Zkvm.StraightlineIvcReduction.lookupRoot_collision' depends on axioms: [propext] -/
#guard_msgs in
#print axioms lookupRoot_collision
/-- info: 'PanZk.Zkvm.StraightlineIvcReduction.extractIvcChain_unreachable_accept_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms extractIvcChain_unreachable_accept_bound

end PanZk.Zkvm.StraightlineIvcReduction

