import Hfhss.Tactics

/-!
# Committee-Free `DPWT` Checkpoint Verification, Sybil-Proof 1-Pass Bonding, & ASERT Work Soundness

Formalizes the layerless committee-free `DPWT` consensus checkpoint work rule implemented in
`crates/dark-pouw/src/chain.rs`:

1. **Constructive Merkle Binding (`merkle_verify_sound_or_collision`)**:
   Every verified Merkle inclusion path over a depth-`d` tree either opens the genuine leaf
   committed at that index OR constructively produces an explicit `HashCollision` witness
   `(x₁ ≠ x₂ ∧ H x₁ = H x₂)` — zero injectivity assumptions on any hash function.
2. **Committee-Free `DPWT` Public Verification (`dpwt_fork_choice_committee_free`,
   `dpwt_public_verify_sound_or_collision`)**:
   Consensus checkpoint validity and cumulative-work progression are 100% public, stateless,
   and independent of custodian `LpnSettleKey` probes or secret shares (custodian probes gate
   only off-spine escrow/Tab payout). Acceptance of a checkpoint against `weight_registry_root`
   implies canonical weight membership, admissibility, target satisfaction, and (for useful
   bounty tickets) `eta = 0` + bonded-era eligibility + sigma binding, OR yields an explicit
   hash collision witness.
3. **Sybil-Proof 1-Pass Ephemeral-`miner_pk` Grinding Prevention (`ephemeral_miner_pk_rejected`,
   `bonded_one_pass_grinding_cap`, `bonded_grinding_cost_lower_bound`, `eligible_was_bonded_before`,
   `distinct_sigma_requires_distinct_bonded_pk_or_collision`,
   `rejects_ephemeral_grinding_without_era_gate`)**:
   Enforcing `activeSinceEra + 1 ≤ currentEra ∧ minBond ≤ bond` on `eta = 0` caps the number
   of distinct 1-pass `σ = H(prev || job_id || bonded_miner_pk)` draws at `currentEra` to the
   cardinality of the pre-frozen active bonded set (requiring `≥ K · minBond` prior stake for
   `K` passes, or a hash collision). A bond is what `BondedWorker.add` was given. That somebody
   paid it, and loses it, is a premise: the running host has its set from its genesis file and no
   operation that takes a bond out of an account.
4. **ASERT Difficulty-Weighted Cumulative Work & Discounted Idle Weight (`γ < 1`)
   (`asert_halflife_jump_scales_work_down`, `asert_timestamp_jump_no_work_amplification`,
   `asert_chain_timestamp_jump_bound`, `idle_work_strictly_discounted`,
   `idle_expected_work_strictly_less`, `rejects_block_count_fork_choice_under_timestamp_jump`)**:
   Proves that forward timestamp jumps relaxing ASERT targets by `2^k` scale each block's work
   down by `2^k`, preventing block-count inflation attacks, and that idle audit checkpoints
   with `0 < γNum < γDen` earn strictly discounted consensus work. Idle and useful tickets verify at
   the same required target; a useful ticket earns the idle base plus a bonus capped by the fee
   burned for it (`nextCumWork`, `chain.rs::checkpoint_block_work`).
-/

namespace Hfhss.ConsensusTicketSound

set_option autoImplicit false

/-! ## 1. Constructive Binary Merkle Tree Soundness (No Hash Injectivity Assumed) -/

/-- Complete binary Merkle tree of exact depth `d` storing leaves of type `Leaf`. -/
inductive FullTree (Leaf : Type) : Nat → Type where
  | leaf : Leaf → FullTree Leaf 0
  | node : ∀ {d : Nat}, FullTree Leaf d → FullTree Leaf d → FullTree Leaf (d + 1)

/-- Recursive root commitment of a `FullTree`. -/
def FullTree.root {Leaf Digest : Type} (HLeaf : Leaf → Digest) (HNode : Digest → Digest → Digest) :
    ∀ {d : Nat}, FullTree Leaf d → Digest
  | 0, .leaf x => HLeaf x
  | _ + 1, .node l r => HNode (l.root HLeaf HNode) (r.root HLeaf HNode)

/-- Leaf stored at a path of left/right steps (top-down: `false` = left, `true` = right). -/
def FullTree.get {Leaf : Type} : ∀ {d : Nat}, FullTree Leaf d → (Fin d → Bool) → Leaf
  | 0, .leaf x, _ => x
  | _ + 1, .node l r, dir =>
    if dir 0 then r.get (fun i => dir i.succ) else l.get (fun i => dir i.succ)

/-- Bottom-up Merkle opening of depth `d`: at each level `0..d-1`, `(isRight, siblingDigest)`
ordered top-down to match `FullTree.get`. -/
def MerklePath (Digest : Type) (d : Nat) : Type := Fin d → Bool × Digest

/-- Compute the Merkle root implied by leaf `x` and top-down path `path`. -/
def evalPath {Leaf Digest : Type} (HLeaf : Leaf → Digest) (HNode : Digest → Digest → Digest) :
    ∀ {d : Nat}, Leaf → MerklePath Digest d → Digest
  | 0, x, _ => HLeaf x
  | _ + 1, x, path =>
    let child := evalPath HLeaf HNode x (fun i => path i.succ)
    if (path 0).1 then HNode (path 0).2 child else HNode child (path 0).2

/-- Explicit constructive collision witness for `(HLeaf, HNode)`. -/
inductive HashCollision {Leaf Digest : Type}
    (HLeaf : Leaf → Digest) (HNode : Digest → Digest → Digest) : Prop where
  | leaf (a b : Leaf) (hne : a ≠ b) (heq : HLeaf a = HLeaf b)
  | node (l₁ r₁ l₂ r₂ : Digest) (hne : (l₁, r₁) ≠ (l₂, r₂)) (heq : HNode l₁ r₁ = HNode l₂ r₂)

/-- **Constructive Merkle Binding (`merkle_verify_sound_or_collision`)**:
If a leaf `x` with path `path` evaluates to `t.root`, then EITHER `x` is literally the committed
leaf at `(fun i => (path i).1)` in `t`, OR we constructively exhibit an explicit `HashCollision`
witness. Zero injectivity assumption on `HLeaf` or `HNode`. -/
theorem merkle_verify_sound_or_collision {Leaf Digest : Type} [DecidableEq Leaf] [DecidableEq Digest]
    (HLeaf : Leaf → Digest) (HNode : Digest → Digest → Digest) :
    ∀ {d : Nat} (t : FullTree Leaf d) (x : Leaf) (path : MerklePath Digest d),
      evalPath HLeaf HNode x path = t.root HLeaf HNode →
      t.get (fun i => (path i).1) = x ∨ HashCollision HLeaf HNode
  | 0, .leaf y, x, _, hEq => by
    simp only [evalPath, FullTree.root, FullTree.get] at hEq ⊢
    by_cases hxy : y = x
    · exact Or.inl hxy
    · exact Or.inr (.leaf y x hxy hEq.symm)
  | _ + 1, .node l r, x, path, hEq => by
    simp only [evalPath, FullTree.root, FullTree.get] at hEq ⊢
    let child := evalPath HLeaf HNode x (fun i => path i.succ)
    let lRoot := l.root HLeaf HNode
    let rRoot := r.root HLeaf HNode
    change (if (path 0).1 then HNode (path 0).2 child else HNode child (path 0).2) = HNode lRoot rRoot at hEq
    cases hdir : (path 0).1
    · simp only [hdir, Bool.false_eq_true, ↓reduceIte] at hEq ⊢
      by_cases hpair : (child, (path 0).2) = (lRoot, rRoot)
      · have hcl : child = lRoot := (Prod.mk.inj hpair).1
        exact merkle_verify_sound_or_collision HLeaf HNode l x (fun i => path i.succ) hcl
      · exact Or.inr (.node child (path 0).2 lRoot rRoot hpair hEq)
    · simp only [hdir, ↓reduceIte] at hEq ⊢
      by_cases hpair : ((path 0).2, child) = (lRoot, rRoot)
      · have hcr : child = rRoot := (Prod.mk.inj hpair).2
        exact merkle_verify_sound_or_collision HLeaf HNode r x (fun i => path i.succ) hcr
      · exact Or.inr (.node (path 0).2 child lRoot rRoot hpair hEq)

/-! ## 2. Bonded Worker Registry & Sybil-Proof 1-Pass (`eta == 0`) Grinding Prevention -/

/-- A bonded worker entry registered in the chain state. -/
structure BondedWorker (Pk : Type) where
  pk : Pk
  activeSinceEra : Nat
  bond : Nat
  deriving DecidableEq, Repr

/-- Eligibility predicate matching `BondedWorkerSet::is_active_at_era` in `chain.rs`:
requires `activeSinceEra + 1 ≤ currentEra` (at least one full era warm-up) and `minBond ≤ bond`. -/
def workerEligible {Pk : Type} (minBond curEra : Nat) (w : BondedWorker Pk) : Bool :=
  decide (w.activeSinceEra + 1 ≤ curEra ∧ minBond ≤ w.bond)

/-- Active bonded workers at `curEra`. -/
def activeWorkers {Pk : Type} (reg : List (BondedWorker Pk)) (minBond curEra : Nat) :
    List (BondedWorker Pk) :=
  reg.filter (workerEligible minBond curEra)

/-- 1-pass (`eta == 0`) admission predicate for `(pk, eta)` under bonded worker set `reg`. -/
def acceptOnePass {Pk : Type} [DecidableEq Pk]
    (reg : List (BondedWorker Pk)) (minBond curEra : Nat) (pk : Pk) (eta : Nat) : Bool :=
  decide (eta = 0) && reg.any (fun w => decide (w.pk = pk) && workerEligible minBond curEra w)

/-- **Ephemeral `miner_pk` rejection (`ephemeral_miner_pk_rejected`)**:
Any worker registered in `curEra` or later (`curEra ≤ activeSinceEra`) is ineligible for 1-pass
tickets at `curEra`. Hence an attacker minting fresh ephemeral `miner_pk`s at `curEra` gets ZERO
accepted 1-pass draws. -/
theorem ephemeral_miner_pk_rejected {Pk : Type} [DecidableEq Pk]
    (reg : List (BondedWorker Pk)) (minBond curEra : Nat) (pk : Pk)
    (heph : ∀ w ∈ reg, w.pk = pk → curEra ≤ w.activeSinceEra) :
    acceptOnePass reg minBond curEra pk 0 = false := by
  unfold acceptOnePass
  simp only [decide_true, Bool.true_and, List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq, not_and]
  intro w hw hpk helig
  have hge := heph w hw hpk
  simp only [workerEligible, decide_eq_true_eq] at helig
  omega

/-- Non-zero `eta` is unconditionally rejected on 1-pass bounty jobs. -/
theorem nonzero_eta_rejected_on_one_pass {Pk : Type} [DecidableEq Pk]
    (reg : List (BondedWorker Pk)) (minBond curEra : Nat) (pk : Pk) (eta : Nat)
    (hne : eta ≠ 0) :
    acceptOnePass reg minBond curEra pk eta = false := by
  unfold acceptOnePass
  simp [hne]

/-- Helper: if every element of a duplicate-free list `xs` maps into `ys`, then `xs.length ≤ ys.length`. -/
private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, hnd, hsub => by
    have ⟨hxnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hxys : x ∈ ys := hsub x List.mem_cons_self
    have hsub' : ∀ z ∈ xs, z ∈ ys.erase x := fun z hz => by
      have hne : z ≠ x := fun h => hxnot (h ▸ hz)
      exact List.mem_erase_of_ne hne |>.mpr (hsub z (List.mem_cons_of_mem x hz))
    have hih := nodup_length_le_of_subset xs (ys.erase x) hnd' hsub'
    have herase : (ys.erase x).length + 1 = ys.length := by
      have hlen := List.length_erase_of_mem hxys
      have hpos : 0 < ys.length := List.length_pos_of_mem hxys
      omega
    simp only [List.length_cons]
    omega

/-- **Exact Sybil-Proof 1-Pass Grinding Cap (`bonded_one_pass_grinding_cap`)**:
For any duplicate-free list `cands` of candidate `miner_pk`s at era `curEra`, the number of
distinct keys accepted for 1-pass (`eta = 0`) tickets is at most `(activeWorkers reg minBond curEra).length`,
which was frozen strictly before `curEra` (`activeSinceEra < curEra`). -/
theorem bonded_one_pass_grinding_cap {Pk : Type} [DecidableEq Pk]
    (reg : List (BondedWorker Pk)) (minBond curEra : Nat) (cands : List Pk) (hnd : cands.Nodup) :
    (cands.filter (fun pk => acceptOnePass reg minBond curEra pk 0)).length ≤
      (activeWorkers reg minBond curEra).length := by
  let acc := cands.filter (fun pk => acceptOnePass reg minBond curEra pk 0)
  let actPks := (activeWorkers reg minBond curEra).map (·.pk)
  have hndAcc : acc.Nodup := hnd.filter _
  have hsub : ∀ pk ∈ acc, pk ∈ actPks := by
    intro pk hpk
    have ⟨_, hacc⟩ := List.mem_filter.mp hpk
    simp only [acceptOnePass, decide_true, Bool.true_and, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at hacc
    obtain ⟨w, hw, hwEq, helig⟩ := hacc
    exact List.mem_map.mpr ⟨w, List.mem_filter.mpr ⟨hw, helig⟩, hwEq⟩
  have hle := nodup_length_le_of_subset acc actPks hndAcc hsub
  simpa [actPks] using hle

private theorem sum_ge_length_mul {α : Type} (l : List α) (f : α → Nat) (c : Nat)
    (h : ∀ x ∈ l, c ≤ f x) : l.length * c ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.succ_mul]
    have hx := h x List.mem_cons_self
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

/-- **Prior-Era Stake Lower Bound (`bonded_grinding_cost_lower_bound`)**:
Obtaining `K` distinct accepted 1-pass `miner_pk` draws at era `curEra` requires a total bond of
`≥ K * minBond` on workers of an earlier era. That each had its `minBond` before `curEra` is
`eligible_was_bonded_before`. -/
theorem bonded_grinding_cost_lower_bound {Pk : Type} [DecidableEq Pk]
    (reg : List (BondedWorker Pk)) (minBond curEra : Nat) (cands : List Pk) (hnd : cands.Nodup) :
    (cands.filter (fun pk => acceptOnePass reg minBond curEra pk 0)).length * minBond ≤
      ((activeWorkers reg minBond curEra).map (·.bond)).sum := by
  have hcap := bonded_one_pass_grinding_cap reg minBond curEra cands hnd
  have h1 := Nat.mul_le_mul_right minBond hcap
  have h2 : (activeWorkers reg minBond curEra).length * minBond ≤
      ((activeWorkers reg minBond curEra).map BondedWorker.bond).sum :=
    sum_ge_length_mul (activeWorkers reg minBond curEra) BondedWorker.bond minBond (fun w hw => by
      have helig := (List.mem_filter.mp hw).2
      simp only [workerEligible, decide_eq_true_eq] at helig
      exact helig.2)
  exact Nat.le_trans h1 h2

/-- A bond of `amount` more in `era` (Rust `BondedWorkerSet::register_worker` of a worker that is
there): while the bond was short of `minBond` the worker's era is this one. -/
def BondedWorker.add {Pk : Type} (minBond : Nat) (w : BondedWorker Pk) (x : Nat × Nat) :
    BondedWorker Pk :=
  { w with
    activeSinceEra := if w.bond < minBond then x.1 else w.activeSinceEra
    bond := w.bond + x.2 }

/-- What was bonded before `era`, of a history of `(era, amount)`. -/
def bondedBefore (era : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | x :: l => (if x.1 < era then x.2 else 0) + bondedBefore era l

/-- All that was bonded. -/
def bondedAll : List (Nat × Nat) → Nat
  | [] => 0
  | x :: l => x.2 + bondedAll l

private theorem bondedBefore_append (era : Nat) (a b : List (Nat × Nat)) :
    bondedBefore era (a ++ b) = bondedBefore era a + bondedBefore era b := by
  induction a with
  | nil => simp [bondedBefore]
  | cons x l ih => simp only [List.cons_append, bondedBefore, ih]; omega

private theorem bondedAll_append (a b : List (Nat × Nat)) :
    bondedAll (a ++ b) = bondedAll a + bondedAll b := by
  induction a with
  | nil => simp [bondedAll]
  | cons x l ih => simp only [List.cons_append, bondedAll, ih]; omega

private theorem bondedBefore_mono {e f : Nat} (h : e ≤ f) (l : List (Nat × Nat)) :
    bondedBefore e l ≤ bondedBefore f l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    simp only [bondedBefore]
    split <;> split <;> omega

private theorem bondedBefore_all {era : Nat} :
    ∀ (l : List (Nat × Nat)), (∀ x ∈ l, x.1 < era) → bondedBefore era l = bondedAll l
  | [], _ => rfl
  | x :: l, h => by
    have hx := h x List.mem_cons_self
    have hl := bondedBefore_all l (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [bondedBefore, bondedAll, hx, ite_true, hl]

private theorem add_inv {Pk : Type} (minBond : Nat) :
    ∀ (rest seen : List (Nat × Nat)) (w : BondedWorker Pk),
      w.bond = bondedAll seen →
      (minBond ≤ w.bond → minBond ≤ bondedBefore (w.activeSinceEra + 1) seen) →
      (seen ++ rest).Pairwise (fun a b => a.1 ≤ b.1) →
      minBond ≤ (rest.foldl (BondedWorker.add minBond) w).bond →
      minBond ≤ bondedBefore ((rest.foldl (BondedWorker.add minBond) w).activeSinceEra + 1)
        (seen ++ rest)
  | [], seen, w, _, hp, _, h => by simpa using hp h
  | x :: rest, seen, w, hb, hp, hs, h => by
    have hs' : ((seen ++ [x]) ++ rest).Pairwise (fun a b => a.1 ≤ b.1) := by simpa using hs
    have hle : ∀ y ∈ seen, y.1 ≤ x.1 := fun y hy =>
      (List.pairwise_append.mp hs).2.2 y hy x List.mem_cons_self
    have hb' : (w.add minBond x).bond = bondedAll (seen ++ [x]) := by
      simp [BondedWorker.add, bondedAll_append, bondedAll, hb]
    have hp' : minBond ≤ (w.add minBond x).bond →
        minBond ≤ bondedBefore ((w.add minBond x).activeSinceEra + 1) (seen ++ [x]) := by
      intro hm
      by_cases hw : w.bond < minBond
      · have he : (w.add minBond x).activeSinceEra = x.1 := by simp [BondedWorker.add, hw]
        rw [he, bondedBefore_all, ← hb']
        · exact hm
        · intro y hy
          rcases List.mem_append.mp hy with hy | hy
          · exact Nat.lt_succ_of_le (hle y hy)
          · rw [List.mem_singleton.mp hy]; exact Nat.lt_succ_self _
      · have he : (w.add minBond x).activeSinceEra = w.activeSinceEra := by
          simp [BondedWorker.add, hw]
        rw [he, bondedBefore_append]
        exact Nat.le_trans (hp (Nat.le_of_not_lt hw)) (Nat.le_add_right _ _)
    simpa using add_inv minBond rest (seen ++ [x]) (w.add minBond x) hb' hp' hs' h

/-- **Who is eligible had its bond before the era**: a worker registered with `first` and given
`rest`, in the order of their eras, is eligible at `curEra` only if at least `minBond` of it was
bonded before `curEra`. -/
theorem eligible_was_bonded_before {Pk : Type} (minBond curEra : Nat) (pk : Pk)
    (first : Nat × Nat) (rest : List (Nat × Nat))
    (order : (first :: rest).Pairwise (fun a b => a.1 ≤ b.1))
    (h : workerEligible minBond curEra
      (rest.foldl (BondedWorker.add minBond) ⟨pk, first.1, first.2⟩) = true) :
    minBond ≤ bondedBefore curEra (first :: rest) := by
  simp only [workerEligible, decide_eq_true_eq] at h
  have := add_inv minBond rest [first] ⟨pk, first.1, first.2⟩ (by simp [bondedAll])
    (by simp [bondedBefore]) (by simpa using order) h.2
  exact Nat.le_trans this (bondedBefore_mono h.1 _)

/-- A top-up that leaves the era as it was lets a key that was registered with nothing in era 0 be
eligible in the era in which its bond is paid. -/
theorem rejects_top_up_that_keeps_the_era :
    let kept : BondedWorker Nat := ⟨7, 0, 0 + 100⟩
    let anew : BondedWorker Nat := BondedWorker.add 100 ⟨7, 0, 0⟩ (5, 100)
    workerEligible 100 5 kept = true ∧ bondedBefore 5 [(0, 0), (5, 100)] = 0 ∧
      workerEligible 100 5 anew = false ∧ workerEligible 100 6 anew = true := by
  decide

/-- **Constructive Sigma-Grinding Dichotomy (`distinct_sigma_requires_distinct_bonded_pk_or_collision`)**:
For fixed `(prev, jobId)` and `eta = 0`, two accepted 1-pass tickets with distinct seeds `σ₁ ≠ σ₂`
MUST come from distinct pre-bonded workers `pk₁ ≠ pk₂` (both registered at era `< curEra`), while
two distinct keys yielding equal seeds constructively exhibit a hash collision in `H`. -/
theorem distinct_sigma_requires_distinct_bonded_pk_or_collision {Pk Digest : Type} [DecidableEq Pk]
    (H : Digest → Nat → Pk → Digest) (reg : List (BondedWorker Pk)) (minBond curEra : Nat)
    (prev : Digest) (jobId : Nat) (pk₁ pk₂ : Pk)
    (h1 : acceptOnePass reg minBond curEra pk₁ 0 = true)
    (h2 : acceptOnePass reg minBond curEra pk₂ 0 = true) :
    (H prev jobId pk₁ ≠ H prev jobId pk₂ →
      pk₁ ≠ pk₂ ∧
      (∃ w₁ ∈ reg, w₁.pk = pk₁ ∧ w₁.activeSinceEra + 1 ≤ curEra ∧ minBond ≤ w₁.bond) ∧
      (∃ w₂ ∈ reg, w₂.pk = pk₂ ∧ w₂.activeSinceEra + 1 ≤ curEra ∧ minBond ≤ w₂.bond)) ∧
    (pk₁ ≠ pk₂ → H prev jobId pk₁ = H prev jobId pk₂ →
      ∃ a b : Pk, a ≠ b ∧ H prev jobId a = H prev jobId b) := by
  constructor
  · intro hneSigma
    have hnePk : pk₁ ≠ pk₂ := fun heq => hneSigma (by rw [heq])
    simp only [acceptOnePass, decide_true, Bool.true_and, List.any_eq_true, Bool.and_eq_true,
      workerEligible, decide_eq_true_eq] at h1 h2
    obtain ⟨w₁, hw1, hpk1, hera1, hbond1⟩ := h1
    obtain ⟨w₂, hw2, hpk2, hera2, hbond2⟩ := h2
    exact ⟨hnePk, ⟨w₁, hw1, hpk1, hera1, hbond1⟩, ⟨w₂, hw2, hpk2, hera2, hbond2⟩⟩
  · intro hne heq
    exact ⟨pk₁, pk₂, hne, heq⟩

/-- **Negative Counterexample (`rejects_ephemeral_grinding_without_era_gate`)**:
Without the `activeSinceEra + 1 ≤ curEra` warm-up gate (allowing `activeSinceEra ≤ curEra`),
registering 4 fresh ephemeral keys in `curEra = 1` with 0 prior-era workers yields 4 accepted
1-pass draws in `curEra = 1`, whereas the era-gated rule accepts 0. -/
theorem rejects_ephemeral_grinding_without_era_gate :
    let reg : List (BondedWorker Nat) :=
      [⟨10, 1, 100⟩, ⟨11, 1, 100⟩, ⟨12, 1, 100⟩, ⟨13, 1, 100⟩]
    let cands : List Nat := [10, 11, 12, 13]
    let brokenAccept (pk : Nat) : Bool :=
      reg.any (fun w => decide (w.pk = pk ∧ w.activeSinceEra ≤ 1 ∧ 100 ≤ w.bond))
    (cands.filter brokenAccept).length = 4 ∧
    (cands.filter (fun pk => acceptOnePass reg 100 1 pk 0)).length = 0 := by
  decide

/-! ## 3. ASERT Cumulative-Work Timestamp-Jump Resistance & Discounted Idle Weight (`γ < 1`) -/

/-- Exact integer ASERT block work matching `chain.rs::target_work` (`W / target`). -/
def blockWork (W target : Nat) : Nat := W / target

/-- Discounted idle consensus work matching `chain.rs::checkpoint_block_work` (`(W / target) * γNum / γDen`). -/
def idleBlockWork (W target γNum γDen : Nat) : Nat := (blockWork W target * γNum) / γDen

/-- ASERT block work is antitone in target: easier targets (larger `target`) produce less work. -/
theorem asert_work_antitone_in_target (W t₁ t₂ : Nat) (ht₁ : 0 < t₁) (hle : t₁ ≤ t₂) :
    blockWork W t₂ ≤ blockWork W t₁ :=
  Nat.div_le_div_left hle ht₁

/-- **Halflife Jump Scaling (`asert_halflife_jump_scales_work_down`)**:
Jumping timestamps forward by `k` halflives (`target' = target * 2^k`) reduces the credited work
per block by at least `2^k`: `2^k * blockWork W (target * 2^k) ≤ blockWork W target`. -/
theorem asert_halflife_jump_scales_work_down (W target k : Nat) :
    2 ^ k * blockWork W (target * 2 ^ k) ≤ blockWork W target := by
  unfold blockWork
  rw [← Nat.div_div_eq_div_mul, Nat.mul_comm]
  exact Nat.div_mul_le_self (W / target) (2 ^ k)

/-- **ASERT Timestamp-Jump Resistance (`asert_timestamp_jump_no_work_amplification`)**:
Mining `m` easy blocks at a `k`-halflife forward-jumped target (`target * 2^k`) yields cumulative
work satisfying:
1. `2^k * (m * blockWork W (target * 2^k)) ≤ m * blockWork W target`;
2. Whenever `m ≤ 2^k`, `m * blockWork W (target * 2^k) ≤ blockWork W target` (even `2^k` easy blocks
   cannot beat 1 honest block!);
3. Whenever `m < 2^k` and `0 < blockWork W target`, `m * blockWork W (target * 2^k) < blockWork W target`. -/
theorem asert_timestamp_jump_no_work_amplification (W target k m : Nat) :
    2 ^ k * (m * blockWork W (target * 2 ^ k)) ≤ m * blockWork W target ∧
    (m ≤ 2 ^ k → m * blockWork W (target * 2 ^ k) ≤ blockWork W target) ∧
    (m < 2 ^ k → 0 < blockWork W target → m * blockWork W (target * 2 ^ k) < blockWork W target) := by
  have hstep := asert_halflife_jump_scales_work_down W target k
  have hpowPos : 0 < 2 ^ k := Nat.two_pow_pos k
  refine ⟨?_, ?_, ?_⟩
  · have hmul := Nat.mul_le_mul_left m hstep
    calc 2 ^ k * (m * blockWork W (target * 2 ^ k))
        = m * (2 ^ k * blockWork W (target * 2 ^ k)) := by rw [Nat.mul_left_comm]
      _ ≤ m * blockWork W target := hmul
  · intro hm
    have h1 : m * blockWork W (target * 2 ^ k) ≤ 2 ^ k * blockWork W (target * 2 ^ k) :=
      Nat.mul_le_mul_right _ hm
    exact Nat.le_trans h1 hstep
  · intro hm hpos
    by_cases hw0 : blockWork W (target * 2 ^ k) = 0
    · rw [hw0, Nat.mul_zero]; exact hpos
    · have hwPos : 0 < blockWork W (target * 2 ^ k) := Nat.pos_of_ne_zero hw0
      have h1 : m * blockWork W (target * 2 ^ k) < 2 ^ k * blockWork W (target * 2 ^ k) :=
        Nat.mul_lt_mul_of_pos_right hm hwPos
      exact Nat.lt_of_lt_of_le h1 hstep

/-- **Multi-Block Variable-Target Timestamp-Jump Bound (`asert_chain_timestamp_jump_bound`)**:
For any attacker chain of blocks with targets `ts`, if every block was mined at target
`t ≥ baseTarget * 2^k`, then `2^k * (∑ t ∈ ts, blockWork W t) ≤ ts.length * blockWork W baseTarget`. -/
theorem asert_chain_timestamp_jump_bound (W baseTarget k : Nat) (hb : 0 < baseTarget) :
    ∀ (ts : List Nat), (∀ t ∈ ts, baseTarget * 2 ^ k ≤ t) →
      2 ^ k * (ts.map (blockWork W)).sum ≤ ts.length * blockWork W baseTarget
  | [], _ => by simp
  | t :: rest, hall => by
    have ht : baseTarget * 2 ^ k ≤ t := hall t List.mem_cons_self
    have hrest := asert_chain_timestamp_jump_bound W baseTarget k hb rest
      (fun x hx => hall x (List.mem_cons_of_mem t hx))
    have hpos : 0 < baseTarget * 2 ^ k := Nat.mul_pos hb (Nat.two_pow_pos k)
    have hanti : blockWork W t ≤ blockWork W (baseTarget * 2 ^ k) :=
      asert_work_antitone_in_target W (baseTarget * 2 ^ k) t hpos ht
    have hhead : 2 ^ k * blockWork W t ≤ blockWork W baseTarget :=
      Nat.le_trans (Nat.mul_le_mul_left (2 ^ k) hanti) (asert_halflife_jump_scales_work_down W baseTarget k)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.succ_mul]
    omega

/-- **Discounted Idle Weight (`idle_work_strictly_discounted`)**:
For any idle discount `0 < γNum < γDen` and `γDen ≤ blockWork W target`, every idle audit block
earns strictly less consensus work than a useful bounty block at the same `target`. -/
theorem idle_work_strictly_discounted (W target γNum γDen : Nat)
    (hγLt : γNum < γDen) (hWorkGe : γDen ≤ blockWork W target) :
    idleBlockWork W target γNum γDen < blockWork W target ∧
    γDen * idleBlockWork W target γNum γDen ≤ γNum * blockWork W target := by
  unfold idleBlockWork
  have hDenPos : 0 < γDen := by omega
  have hWorkPos : 0 < blockWork W target := by omega
  constructor
  · have hlt : blockWork W target * γNum < blockWork W target * γDen :=
      Nat.mul_lt_mul_of_pos_left hγLt hWorkPos
    exact (Nat.div_lt_iff_lt_mul hDenPos).mpr hlt
  · rw [Nat.mul_comm γDen, Nat.mul_comm γNum]
    exact Nat.div_mul_le_self (blockWork W target * γNum) γDen

/-- **Expected Idle Work Per Hash Strictly Dominated (`idle_expected_work_strictly_less`)**:
Idle and fully paid useful tickets verify at the same `target`, so a hash is equally likely to win
either; the idle credit (`γ · work`) is discounted, so `target * idleBlockWork < target * blockWork`. -/
theorem idle_expected_work_strictly_less (W target γNum γDen : Nat)
    (htPos : 0 < target) (hγLt : γNum < γDen) (hWorkGe : γDen ≤ blockWork W target) :
    target * idleBlockWork W target γNum γDen < target * blockWork W target :=
  Nat.mul_lt_mul_of_pos_left (idle_work_strictly_discounted W target γNum γDen hγLt hWorkGe).1 htPos

/-- **Sharp Counterexample (`rejects_block_count_fork_choice_under_timestamp_jump`)**:
With `W = 2^96`, `target = 2^52`, and a `+3`-halflife timestamp jump (`8x` easier target),
an attacker mining 7 easy blocks beats 1 honest block under naive block-count fork choice
(`7 > 1`), yet loses strictly under ASERT difficulty-weighted `cum_work`. -/
theorem rejects_block_count_fork_choice_under_timestamp_jump :
    let W := 2 ^ 96
    let target := 2 ^ 52
    let honestBlocks := 1
    let attackerBlocks := 7
    let honestWork := honestBlocks * blockWork W target
    let attackerWork := attackerBlocks * blockWork W (target * 2 ^ 3)
    attackerBlocks > honestBlocks ∧ attackerWork < honestWork := by
  decide +kernel

/-! ## 4. Committee-Free `DPWT` Public Checkpoint Verification Soundness -/

/-- Canonical `PTQ1_0` registered weight commitment record. -/
structure WeightRec (Digest : Type) where
  root : Digest
  k : Nat
  n : Nat
  deriving DecidableEq, Repr

/-- Public `DPWT` checkpoint proof (contains ZERO custodian secret keys or `LpnSettleKey` probes). -/
structure DpwtCheckpoint (Pk Digest : Type) (regDepth : Nat) where
  prevHash : Digest
  height : Nat
  target : Nat
  eta : Nat
  txRoot : Digest
  jobId : Nat
  payloadDigest : Digest
  minerPk : Pk
  isIdle : Bool
  /-- Fee irreversibly burned for this checkpoint (the settled job's `base_fee`). -/
  feeBurned : Nat
  weight : WeightRec Digest
  weightPath : MerklePath Digest regDepth
  ticketVal : Nat
  tileProofOk : Bool
  weightAdmissible : Bool

/-- Public consensus state required to verify a `DPWT` checkpoint (100% stateless & committee-free). -/
structure PublicChainView (Pk Digest : Type) (regDepth : Nat) where
  tipHash : Digest
  nextHeight : Nat
  cumWork : Nat
  workNum : Nat
  requiredTarget : Nat
  idleGammaNum : Nat
  idleGammaDen : Nat
  /-- Work one burned fee unit buys for a useful ticket's bonus (`ChainState::work_per_burned_unit`). -/
  workPerBurn : Nat
  weightRegistryRoot : Digest
  bondedWorkers : List (BondedWorker Pk)
  minBond : Nat
  currentEra : Nat

/-- Arbitrary off-spine custodian secret state (e.g., `LpnSettleKey` probes, secret shares, retired flag). -/
structure CustodianSecretState where
  probeKeyHash : Nat
  retired : Bool
  escrowSettled : Bool
  deriving DecidableEq, Repr

/-- 100% public, stateless, committee-free `DPWT` checkpoint verifier mirroring `chain.rs::verify_dpwt_checkpoint_block`. -/
def verifyDpwtPublic {Pk Digest : Type} [DecidableEq Pk] [DecidableEq Digest] {regDepth : Nat}
    (HWeightLeaf : WeightRec Digest → Digest)
    (HNode : Digest → Digest → Digest)
    (HSigma : Digest → Nat → Nat → Nat → Digest → Pk → Digest)
    (st : PublicChainView Pk Digest regDepth)
    (cp : DpwtCheckpoint Pk Digest regDepth) : Bool :=
  let linkOk := decide (cp.prevHash = st.tipHash ∧ cp.height = st.nextHeight)
  let weightRegOk := decide (evalPath HWeightLeaf HNode cp.weight cp.weightPath = st.weightRegistryRoot)
  let workerOk :=
    if cp.isIdle then
      st.bondedWorkers.any (fun w => decide (w.pk = cp.minerPk) && workerEligible st.minBond st.currentEra w)
    else
      acceptOnePass st.bondedWorkers st.minBond st.currentEra cp.minerPk cp.eta &&
        decide (cp.txRoot = HSigma st.tipHash st.nextHeight st.requiredTarget cp.jobId cp.payloadDigest cp.minerPk)
  let targetOk := decide (cp.target = st.requiredTarget ∧ cp.ticketVal < st.requiredTarget)
  linkOk && weightRegOk && workerOk && targetOk && cp.tileProofOk && cp.weightAdmissible

/-- Next cumulative work produced by an accepted public `DPWT` checkpoint, matching
`chain.rs::checkpoint_block_work`: the idle base `γ · W`, plus for a useful ticket the bonus
`min((1 - γ) · W, feeBurned · workPerBurn)`. -/
def nextCumWork {Pk Digest : Type} {regDepth : Nat}
    (st : PublicChainView Pk Digest regDepth) (cp : DpwtCheckpoint Pk Digest regDepth) : Nat :=
  st.cumWork + idleBlockWork st.workNum st.requiredTarget st.idleGammaNum st.idleGammaDen +
    if cp.isIdle then 0
    else
      min (blockWork st.workNum st.requiredTarget -
          idleBlockWork st.workNum st.requiredTarget st.idleGammaNum st.idleGammaDen)
        (cp.feeBurned * st.workPerBurn)

/-- Combined node state separating committee-free consensus advancement from off-spine custodian escrow payout. -/
structure NodeStepResult where
  consensusCumWork : Option Nat
  escrowPaid : Bool
  deriving DecidableEq, Repr

/-- Node transition: public committee-free `DPWT` verification advances consensus `cumWork`
unconditionally on acceptance, while off-spine custodian probes (`cust.retired = false ∧ cust.escrowSettled = true`)
gate ONLY `escrowPaid`. -/
def runConsensusAndEscrow {Pk Digest : Type} [DecidableEq Pk] [DecidableEq Digest] {regDepth : Nat}
    (HWeightLeaf : WeightRec Digest → Digest)
    (HNode : Digest → Digest → Digest)
    (HSigma : Digest → Nat → Nat → Nat → Digest → Pk → Digest)
    (st : PublicChainView Pk Digest regDepth)
    (cp : DpwtCheckpoint Pk Digest regDepth)
    (cust : CustodianSecretState) : NodeStepResult :=
  let ok := verifyDpwtPublic HWeightLeaf HNode HSigma st cp
  { consensusCumWork := if ok then some (nextCumWork st cp) else none
    escrowPaid := ok && !cust.retired && cust.escrowSettled }

/-- **Committee-Free Separation (`dpwt_consensus_independent_of_custodian_escrow`)**:
Consensus `cumWork` is identical for any two custodian states `cust₁, cust₂`, yet whenever a public
checkpoint is accepted, custodian probe states strictly separate off-spine `escrowPaid` (`true` vs `false`). -/
theorem dpwt_consensus_independent_of_custodian_escrow {Pk Digest : Type}
    [DecidableEq Pk] [DecidableEq Digest] {regDepth : Nat}
    (HWeightLeaf : WeightRec Digest → Digest)
    (HNode : Digest → Digest → Digest)
    (HSigma : Digest → Nat → Nat → Nat → Digest → Pk → Digest)
    (st : PublicChainView Pk Digest regDepth)
    (cp : DpwtCheckpoint Pk Digest regDepth)
    (hacc : verifyDpwtPublic HWeightLeaf HNode HSigma st cp = true) :
    (∀ c₁ c₂ : CustodianSecretState,
      (runConsensusAndEscrow HWeightLeaf HNode HSigma st cp c₁).consensusCumWork =
        (runConsensusAndEscrow HWeightLeaf HNode HSigma st cp c₂).consensusCumWork) ∧
    (∃ cOk cRetired : CustodianSecretState,
      (runConsensusAndEscrow HWeightLeaf HNode HSigma st cp cOk).consensusCumWork = some (nextCumWork st cp) ∧
      (runConsensusAndEscrow HWeightLeaf HNode HSigma st cp cRetired).consensusCumWork = some (nextCumWork st cp) ∧
      (runConsensusAndEscrow HWeightLeaf HNode HSigma st cp cOk).escrowPaid = true ∧
      (runConsensusAndEscrow HWeightLeaf HNode HSigma st cp cRetired).escrowPaid = false) := by
  refine ⟨fun _ _ => rfl, ⟨⟨1, false, true⟩, ⟨1, true, false⟩, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp [runConsensusAndEscrow, hacc]

/-- **Committee-Free `DPWT` Public Verification Soundness (`dpwt_public_verify_sound_or_collision`)**:
If `verifyDpwtPublic` accepts a checkpoint `cp` against the canonical `weightTree` committed at
`st.weightRegistryRoot = weightTree.root`, then EITHER:
- `cp.weight` is an actual leaf of `weightTree` (committed canonical `Ptq1WeightTree`),
- parent/height links, structural admissibility, tile proof, and target inequality all hold,
- AND if useful (`cp.isIdle = false`), `cp.eta = 0`, `cp.txRoot` equals the deterministic 1-pass
  sigma binding `(tipHash, nextHeight, requiredTarget, jobId, payloadDigest, minerPk)`, and there
  exists a pre-bonded worker entry with `activeSinceEra + 1 ≤ currentEra ∧ minBond ≤ bond`,
OR we constructively exhibit an explicit `HashCollision HWeightLeaf HNode` witness! -/
theorem dpwt_public_verify_sound_or_collision {Pk Digest : Type} [DecidableEq Pk] [DecidableEq Digest]
    {regDepth : Nat}
    (HWeightLeaf : WeightRec Digest → Digest)
    (HNode : Digest → Digest → Digest)
    (HSigma : Digest → Nat → Nat → Nat → Digest → Pk → Digest)
    (weightTree : FullTree (WeightRec Digest) regDepth)
    (st : PublicChainView Pk Digest regDepth)
    (hroot : st.weightRegistryRoot = weightTree.root HWeightLeaf HNode)
    (cp : DpwtCheckpoint Pk Digest regDepth)
    (hacc : verifyDpwtPublic HWeightLeaf HNode HSigma st cp = true) :
    (weightTree.get (fun i => (cp.weightPath i).1) = cp.weight ∧
      cp.prevHash = st.tipHash ∧
      cp.height = st.nextHeight ∧
      cp.tileProofOk = true ∧
      cp.weightAdmissible = true ∧
      (cp.isIdle = false →
        cp.eta = 0 ∧
        cp.ticketVal < st.requiredTarget ∧
        cp.txRoot = HSigma st.tipHash st.nextHeight st.requiredTarget cp.jobId cp.payloadDigest cp.minerPk ∧
        ∃ w ∈ st.bondedWorkers, w.pk = cp.minerPk ∧ w.activeSinceEra + 1 ≤ st.currentEra ∧ st.minBond ≤ w.bond))
    ∨ HashCollision HWeightLeaf HNode := by
  unfold verifyDpwtPublic at hacc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hacc
  obtain ⟨⟨⟨⟨⟨⟨hprev, hheight⟩, hpath⟩, hworker⟩, ⟨htarg, htick⟩⟩, htile⟩, hadm⟩ := hacc
  rw [hroot] at hpath
  rcases merkle_verify_sound_or_collision HWeightLeaf HNode weightTree cp.weight cp.weightPath hpath
    with hmem | hcoll
  · refine Or.inl ⟨hmem, hprev, hheight, htile, hadm, ?_⟩
    intro hnotIdle
    simp only [hnotIdle, Bool.false_eq_true, ↓reduceIte] at hworker
    simp only [Bool.and_eq_true, acceptOnePass, workerEligible, decide_eq_true_eq,
      List.any_eq_true] at hworker
    obtain ⟨⟨heta, ⟨w, hw, hpk, hera, hbond⟩⟩, hsig⟩ := hworker
    exact ⟨heta, htick, hsig, w, hw, hpk, hera, hbond⟩
  · exact Or.inr hcoll

/-! ## 5. Kernel Axiom & Vacuity Audit -/

#audit_hfhss_theorem merkle_verify_sound_or_collision
#audit_hfhss_theorem ephemeral_miner_pk_rejected
#audit_hfhss_theorem nonzero_eta_rejected_on_one_pass
#audit_hfhss_theorem bonded_one_pass_grinding_cap
#audit_hfhss_theorem bonded_grinding_cost_lower_bound
#audit_hfhss_theorem distinct_sigma_requires_distinct_bonded_pk_or_collision
#audit_hfhss_theorem rejects_ephemeral_grinding_without_era_gate
#audit_hfhss_theorem asert_work_antitone_in_target
#audit_hfhss_theorem asert_halflife_jump_scales_work_down
#audit_hfhss_theorem asert_timestamp_jump_no_work_amplification
#audit_hfhss_theorem asert_chain_timestamp_jump_bound
#audit_hfhss_theorem idle_work_strictly_discounted
#audit_hfhss_theorem idle_expected_work_strictly_less
#audit_hfhss_theorem rejects_block_count_fork_choice_under_timestamp_jump
#audit_hfhss_theorem dpwt_consensus_independent_of_custodian_escrow
#audit_hfhss_theorem dpwt_public_verify_sound_or_collision

end Hfhss.ConsensusTicketSound
