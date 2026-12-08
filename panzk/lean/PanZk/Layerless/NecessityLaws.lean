/-!
# `PanZk.Layerless.NecessityLaws` — where state must live, and why

There are no layers in this design. A piece of state goes on the shared spine only when some
property *forces* every participant to agree on it. This file mechanizes the three-tier placement
rule.

* **Tier 0: invariant-confluent state** (`IConfluent`). If replicas' states form a join-semilattice
  and the invariant is closed under join, then any arrival order and any duplication of merges
  gives the same state, and it satisfies the invariant (`tier0_order_free`). No ordering and no
  checkpoint is needed under any network partition.
* **Tier 1: state shared only among known, bonded peers.** A turn whose effect is confined to its
  participants' state commutes with every turn on a disjoint footprint (`disjoint_turns_commute`).
  It needs agreement inside its participant set and nothing from anyone else. A channel's spine
  touches are its anchor plus contested exits; payments add none (`tab_happy_path_spine_touches`).
* **Tier 2: irreducible common knowledge.** Three duties have explicit witnesses that no local
  rule can discharge:
  * stranger double-spend exclusivity: `nf_exclusivity_not_iconfluent`, and every *live* local
    acceptance rule admits a partitioned double spend (`live_local_rule_double_spends`);
  * causal anti-backdating and timeouts: no decider on a party's local view decides "deadline
    passed" (`no_local_deadline_decider`), while a shared era index decides it exactly;
  * open anonymous clearing: a crossable pair split across two private pools is unmatched by any
    pool-local matcher, and a shared rendezvous realizes the surplus (`rendezvous_strictly_better`).

`modality_placement_classification` collects the three tiers in one statement.
-/

namespace PanZk.Layerless.Necessity

set_option autoImplicit false

/-! ## 1. Tier 0: join-semilattices and invariant confluence -/

/-- A join-semilattice presented by its join operation. -/
structure Semilattice (α : Type) where
  join : α → α → α
  assoc : ∀ a b c, join (join a b) c = join a (join b c)
  comm : ∀ a b, join a b = join b a
  idem : ∀ a, join a a = a

variable {α : Type}

/-- The invariant is closed under merge. -/
def IConfluent (L : Semilattice α) (I : α → Prop) : Prop :=
  ∀ a b, I a → I b → I (L.join a b)

/-- Merge a list of replica states into a base state. -/
def mergeAll (L : Semilattice α) (base : α) : List α → α
  | [] => base
  | x :: xs => L.join x (mergeAll L base xs)

theorem mergeAll_perm (L : Semilattice α) (base : α) {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    mergeAll L base l₁ = mergeAll L base l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [mergeAll, ih]
  | swap x y l =>
    simp only [mergeAll]
    rw [← L.assoc, L.comm y x, L.assoc]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem mergeAll_dup (L : Semilattice α) (base : α) (x : α) :
    ∀ l : List α, x ∈ l → mergeAll L base (x :: l) = mergeAll L base l
  | [], h => nomatch h
  | y :: ys, h => by
    rcases List.mem_cons.mp h with rfl | hm
    · simp only [mergeAll]; rw [← L.assoc, L.idem]
    · have ih := mergeAll_dup L base x ys hm
      simp only [mergeAll] at ih ⊢
      rw [← L.assoc, L.comm x y, L.assoc, ih]

theorem mergeAll_inv (L : Semilattice α) (I : α → Prop) (hc : IConfluent L I) (base : α)
    (hb : I base) : ∀ l : List α, (∀ x ∈ l, I x) → I (mergeAll L base l)
  | [], _ => hb
  | x :: xs, h =>
    hc _ _ (h x List.mem_cons_self) (mergeAll_inv L I hc base hb xs (fun y hy => h y (List.mem_cons_of_mem _ hy)))

/-- **Tier 0 needs no order (`tier0_order_free`).** For an invariant-confluent invariant, every
delivery order of replica states merges to the same state, re-delivery changes nothing, and the
result satisfies the invariant. -/
theorem tier0_order_free (L : Semilattice α) (I : α → Prop) (hc : IConfluent L I) (base : α)
    (hb : I base) (l₁ l₂ : List α) (hperm : l₁.Perm l₂) (hI : ∀ x ∈ l₁, I x) :
    mergeAll L base l₁ = mergeAll L base l₂ ∧ I (mergeAll L base l₁) ∧
      ∀ x ∈ l₁, mergeAll L base (x :: l₁) = mergeAll L base l₁ :=
  ⟨mergeAll_perm L base hperm, mergeAll_inv L I hc base hb l₁ hI,
    fun x hx => mergeAll_dup L base x l₁ hx⟩

/-! ## 2. Tier 2 witness: stranger double-spend exclusivity -/

/-- A spend record `(nf, tx)`: transaction `tx` revealed nullifier `nf`. A replica's state is the
set of records it has seen; merge is union. -/
abbrev SpendSet := Nat × Nat → Prop

def spendLattice : Semilattice SpendSet where
  join a b := fun r => a r ∨ b r
  assoc _ _ _ := funext fun _ => propext or_assoc
  comm _ _ := funext fun _ => propext or_comm
  idem _ := funext fun _ => propext or_self_iff

/-- Exclusivity: each nullifier is revealed by at most one transaction. -/
def NoDoubleSpend (s : SpendSet) : Prop := ∀ nf t₁ t₂, s (nf, t₁) → s (nf, t₂) → t₁ = t₂

def single (r : Nat × Nat) : SpendSet := fun r' => r' = r

/-- **Exclusivity is not invariant-confluent (`nf_exclusivity_not_iconfluent`).** Two replicas
each accept a different spend of nullifier `5`; each state is fine, the merge is not. -/
theorem nf_exclusivity_not_iconfluent : ¬ IConfluent spendLattice NoDoubleSpend := by
  intro h
  have hA : NoDoubleSpend (single (5, 1)) := by
    intro nf a b ha hb; simp only [single, Prod.mk.injEq] at ha hb; omega
  have hB : NoDoubleSpend (single (5, 2)) := by
    intro nf a b ha hb; simp only [single, Prod.mk.injEq] at ha hb; omega
  have := h _ _ hA hB 5 1 2 (Or.inl rfl) (Or.inr rfl)
  omega

/-- A local acceptance rule sees only its own replica's spend set. It is *live* if it accepts
every spend of a nullifier its view has not seen spent. -/
def LiveLocalRule (accept : SpendSet → Nat × Nat → Bool) : Prop :=
  ∀ v r, (∀ t, ¬ v (r.1, t)) → accept v r = true

/-- **A live local rule double-spends under partition (`live_local_rule_double_spends`).** Two
partitioned replicas at genesis accept conflicting spends; their merge violates exclusivity.
Exclusivity among strangers therefore needs one shared order. -/
theorem live_local_rule_double_spends (accept : SpendSet → Nat × Nat → Bool)
    (hlive : LiveLocalRule accept) :
    let genesis : SpendSet := fun _ => False
    accept genesis (5, 1) = true ∧ accept genesis (5, 2) = true ∧
      ¬ NoDoubleSpend (spendLattice.join (single (5, 1)) (single (5, 2))) := by
  refine ⟨hlive _ _ (fun _ h => h), hlive _ _ (fun _ h => h), ?_⟩
  intro h
  have := h 5 1 2 (Or.inl rfl) (Or.inr rfl)
  omega

/-! ## 3. Tier 2 witness: causal clocks and timeouts -/

/-- A party's local view: everything it can inspect without the shared spine. The global time is
not part of it, because a local clock is controlled by whoever runs it. -/
structure Scenario (LV : Type) where
  view : LV
  globalTime : Nat

/-- **No local view decides a deadline (`no_local_deadline_decider`).** For any decider on local
views and any positive deadline, some scenario with that view is decided wrongly. -/
theorem no_local_deadline_decider {LV : Type} (decideLocal : LV → Bool) (lv : LV) (d : Nat)
    (hd : 0 < d) :
    ∃ sc : Scenario LV, sc.view = lv ∧ decideLocal sc.view ≠ decide (d ≤ sc.globalTime) := by
  cases h : decideLocal lv
  · exact ⟨⟨lv, d⟩, rfl, by simp [h]⟩
  · exact ⟨⟨lv, 0⟩, rfl, by simp [h]; omega⟩

/-- With a shared era index `e` that every party reads from the spine, the timeout predicate is
a function of shared state and two parties never disagree. -/
theorem era_decides_deadline (era₁ era₂ d : Nat) (hsame : era₁ = era₂) :
    decide (d ≤ era₁) = decide (d ≤ era₂) := by rw [hsame]

/-! ## 4. Tier 2 witness: open anonymous clearing needs a rendezvous -/

/-- A limit order on one pair: `isBuy` orders pay at most `limit`, sell orders receive at least
`limit`. -/
structure Order where
  isBuy : Bool
  limit : Nat
  deriving DecidableEq, Repr

/-- Surplus of crossing a buy with a sell, zero if they do not cross. -/
def crossSurplus (b s : Order) : Nat :=
  if b.isBuy = true ∧ s.isBuy = false ∧ s.limit ≤ b.limit then b.limit - s.limit else 0

/-- A pool-local matcher only pairs orders inside one pool. -/
def poolMatches (pool : List Order) : List (Order × Order) :=
  pool.flatMap fun b => (pool.filter fun s => decide (crossSurplus b s > 0)).map fun s => (b, s)

/-- **A shared rendezvous strictly beats pool-local matching (`rendezvous_strictly_better`).** A
buyer and a seller who do not know each other sit in different private pools; no pool-local
matcher ever pairs them, and the shared batch realizes surplus `5`. -/
theorem rendezvous_strictly_better :
    let b : Order := ⟨true, 15⟩
    let s : Order := ⟨false, 10⟩
    poolMatches [b] = [] ∧ poolMatches [s] = [] ∧ (b, s) ∈ poolMatches [b, s] ∧
      crossSurplus b s = 5 := by
  decide

/-! ## 5. Tier 1: footprint-confined turns -/

/-- Shared state, as a function from owner id to that owner's state. -/
abbrev World (σ : Type) := Nat → σ

/-- A turn touches only its participants `P`: outside `P` nothing changes, and inside `P` the
result depends only on the participants' prior state. -/
structure Confined {σ : Type} (P : Nat → Prop) (f : World σ → World σ) : Prop where
  frame : ∀ w k, ¬ P k → f w k = w k
  local_ : ∀ w w', (∀ k, P k → w k = w' k) → ∀ k, P k → f w k = f w' k

/-- **Turns on disjoint participant sets commute (`disjoint_turns_commute`).** An `N`-leg turn
among known peers (including offline legs whose state lives on no shared machine) needs no order
relative to any turn outside its participant set. -/
theorem disjoint_turns_commute {σ : Type} {P Q : Nat → Prop} {f g : World σ → World σ}
    (hf : Confined P f) (hg : Confined Q g) (hdisj : ∀ k, P k → Q k → False) (w : World σ) :
    f (g w) = g (f w) := by
  funext k
  by_cases hp : P k
  · have hq : ¬ Q k := fun hq => hdisj k hp hq
    rw [hg.frame (f w) k hq]
    exact hf.local_ (g w) w (fun j hj => hg.frame w j (fun hq => hdisj j hj hq)) k hp
  · rw [hf.frame (g w) k hp]
    by_cases hq : Q k
    · exact hg.local_ w (f w) (fun j hj => (hf.frame w j (fun hp => hdisj j hp hj)).symm) k hq
    · rw [hg.frame w k hq, hg.frame (f w) k hq, hf.frame w k hp]

/-- A turn reads `R` and writes `W`: outside `W` nothing changes, and what it leaves in `W`
depends only on what was in `R`. A key the turn may leave as it was or overwrite is in both. -/
structure ConfinedRW {σ : Type} (R W : Nat → Prop) (f : World σ → World σ) : Prop where
  frame : ∀ w k, ¬ W k → f w k = w k
  local_ : ∀ w w', (∀ k, R k → w k = w' k) → ∀ k, W k → f w k = f w' k

/-- A turn confined to `P` reads and writes within `P`. -/
theorem Confined.toRW {σ : Type} {P : Nat → Prop} {f : World σ → World σ} (h : Confined P f) :
    ConfinedRW P P f :=
  ⟨h.frame, h.local_⟩

/-- **Turns commute when neither writes what the other reads or writes
(`rw_disjoint_turns_commute`).** Two turns that only read a key in common need no order between
them. -/
theorem rw_disjoint_turns_commute {σ : Type} {R₁ W₁ R₂ W₂ : Nat → Prop}
    {f g : World σ → World σ} (hf : ConfinedRW R₁ W₁ f) (hg : ConfinedRW R₂ W₂ g)
    (h₁ : ∀ k, W₁ k → ¬ R₂ k ∧ ¬ W₂ k) (h₂ : ∀ k, W₂ k → ¬ R₁ k ∧ ¬ W₁ k) (w : World σ) :
    f (g w) = g (f w) := by
  funext k
  by_cases hw₁ : W₁ k
  · rw [hg.frame (f w) k (h₁ k hw₁).2]
    exact hf.local_ (g w) w (fun j hj => hg.frame w j (fun hq => (h₂ j hq).1 hj)) k hw₁
  · rw [hf.frame (g w) k hw₁]
    by_cases hw₂ : W₂ k
    · exact hg.local_ w (f w) (fun j hj => (hf.frame w j (fun hp => (h₁ j hp).1 hj)).symm) k hw₂
    · rw [hg.frame w k hw₂, hg.frame (f w) k hw₂, hf.frame w k hw₁]

/-- Events in the life of a bilateral channel (a `Tab` stream or a bonded leg set). -/
inductive ChannelEvent where
  | anchor
  | pay
  | coopUpdate
  | contestedExit
  deriving DecidableEq, Repr

def touchesSpine : ChannelEvent → Bool
  | .anchor | .contestedExit => true
  | .pay | .coopUpdate => false

def spineTouches (tr : List ChannelEvent) : Nat := (tr.filter touchesSpine).length

/-- **A channel's spine cost is its anchor (`tab_happy_path_spine_touches`).** For any trace with
one anchor and no contested exit, the spine is touched exactly once, however many payments and
cooperative updates occur. -/
theorem tab_happy_path_spine_touches (body : List ChannelEvent)
    (hbody : ∀ e ∈ body, e = .pay ∨ e = .coopUpdate) :
    spineTouches (.anchor :: body) = 1 := by
  have h0 : body.filter touchesSpine = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he
    rcases hbody e he with rfl | rfl <;> decide
  simp [spineTouches, List.filter_cons, touchesSpine, h0]

/-! ## 6. The classification -/

/-- **Placement by necessity (`modality_placement_classification`).**
1. Tier 0: invariant-confluent state is order-free and duplicate-free under any partition.
2. Tier 1: footprint-confined turns on disjoint participant sets commute, and a channel's spine
   cost is its anchor.
3. Tier 2: exclusivity is not invariant-confluent and every live local rule double-spends; no
   local view decides a deadline; pool-local matching misses a crossable pair that a shared
   rendezvous clears. -/
theorem modality_placement_classification :
    (∀ (β : Type) (L : Semilattice β) (I : β → Prop), IConfluent L I → ∀ base, I base →
        ∀ l₁ l₂ : List β, l₁.Perm l₂ → (∀ x ∈ l₁, I x) →
          mergeAll L base l₁ = mergeAll L base l₂ ∧ I (mergeAll L base l₁)) ∧
    (∀ (σ : Type) (P Q : Nat → Prop) (f g : World σ → World σ), Confined P f → Confined Q g →
        (∀ k, P k → Q k → False) → ∀ w, f (g w) = g (f w)) ∧
    (∀ body : List ChannelEvent, (∀ e ∈ body, e = .pay ∨ e = .coopUpdate) →
        spineTouches (.anchor :: body) = 1) ∧
    ¬ IConfluent spendLattice NoDoubleSpend ∧
    (∀ accept, LiveLocalRule accept →
        ¬ NoDoubleSpend (spendLattice.join (single (5, 1)) (single (5, 2)))) ∧
    (∀ (LV : Type) (f : LV → Bool) (lv : LV) (d : Nat), 0 < d →
        ∃ sc : Scenario LV, sc.view = lv ∧ f sc.view ≠ decide (d ≤ sc.globalTime)) ∧
    (poolMatches [⟨true, 15⟩] = [] ∧ poolMatches [⟨false, 10⟩] = [] ∧
        ((⟨true, 15⟩ : Order), (⟨false, 10⟩ : Order)) ∈ poolMatches [⟨true, 15⟩, ⟨false, 10⟩]) :=
  ⟨fun _ L I hc base hb l₁ l₂ hp hI =>
      let h := tier0_order_free L I hc base hb l₁ l₂ hp hI
      ⟨h.1, h.2.1⟩,
    fun _ _ _ _ _ hf hg hd w => disjoint_turns_commute hf hg hd w,
    tab_happy_path_spine_touches,
    nf_exclusivity_not_iconfluent,
    fun accept hl => (live_local_rule_double_spends accept hl).2.2,
    fun _ f lv d hd => no_local_deadline_decider f lv d hd,
    by decide⟩

end PanZk.Layerless.Necessity
