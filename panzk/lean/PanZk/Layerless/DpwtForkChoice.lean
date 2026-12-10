import PanZk.Layerless.SpineTransition
import Dsig.Tactics.StdAxioms

/-!
# `PanZk.Layerless.DpwtForkChoice` — `DPWT` Useful-Inference Checkpoints to `NecessityState.cumWork` & Fork-Choice Soundness

Closes `LAYERLESS-EXPERIMENTAL.md §9 & §11 #8` by bridging committee-free `DPWT` useful-inference
checkpoints directly to `PanZk.Layerless.Spine.NecessityState.cumWork` and proving ASERT
difficulty-weighted fork-choice resistance against timestamp-manipulation / private-subblock-count
attacks over `runDpwtSpine` executions.

## Main Results
1. **Constructive Weight-Registry Binding (`weight_merkle_sound_or_collision`,
   `dpwtSpineStep_weight_sound_or_collision`)**:
   Every accepted `DPWT` checkpoint step verifies a Merkle path against
   `NecessityState.weightRegistryRoot`, constructively yielding either membership in the committed
   weight tree (plus `eta = 0`, `activeSinceEra + 1 ≤ eraRing.era`, and 1-pass `σ` binding on
   useful tickets) OR an explicit `WeightHashCollision` witness.
2. **Strict Positive `NecessityState.cumWork` Progression (`dpwtSpineStep_cumWork`,
   `dpwtSpineStep_cumWork_strict_mono`, `runDpwtSpine_cumWork`)**:
   Each accepted checkpoint adds the exact integer ASERT `checkpointWork`: the idle base
   `idleBlockWork` (`γ·W`, `0 < γNum < γDen`) for every ticket, plus, for a useful ticket, the bonus
   `min((1 - γ)·W, feeBurned · workPerBurn)` bought by the era-pinned fees its block's turns burn
   (`blockBurnedFee`), with zero dependence on off-spine custodian secret state
   (`dpwtSpineStep_committee_free`).
3. **Ephemeral `miner_pk` Rejection (`ephemeral_miner_rejected_by_dpwtSpineStep`)**:
   A worker registered in the current era (`s.eraRing.era.toNat ≤ activeSinceEra`) cannot pass a
   useful 1-pass checkpoint step.
4. **Fork-Choice Order & Timestamp-Manipulation Resistance (`prefersChain_irrefl`,
   `prefersChain_asymm`, `prefersChain_trans`, `dpwt_fork_choice_rejects_timestamp_accelerated_fork`,
   `dpwt_fork_choice_dominates_idle_chain`)**:
   Over arbitrary `runDpwtSpine` executions from a common ancestor `NecessityState`, if an attacker
   accelerates timestamps by `k` ASERT halflives (`target ≥ baseTarget * 2^k`) and mines `m`
   low-difficulty blocks against `h` honest fully paid useful blocks at `target ≤ baseTarget` with
   `m < h * 2^k`, then `prefersChain` strictly prefers the honest chain even when `m > h`
   (`attTip.state.height > honTip.state.height`).
5. **Burn-Capped Useful Work (`checkpointWork_unpaid_eq_idle`,
   `checkpointWork_useful_le_idle_add_burn`, `self_dealing_inference_no_cheaper_than_idle_pow`,
   `uncapped_bonus_lets_self_dealing_undercut_idle`)**:
   A useful ticket with nothing burned earns exactly idle work, and its bonus never exceeds what its
   burn buys. When one burned fee unit buys no more work than one unit of electricity spent on idle
   mining, a miner paying itself through a sockpuppet job pays at least the idle cost per unit of
   cumulative work; under the former uncapped rule it paid strictly less.
6. **Governed Burn Rate (`governedWorkPerBurn`, `governed_useful_strictly_dominates_idle`,
   `governed_bonus_le_safety_share`, `governed_self_deal_no_cheaper_than_idle`,
   `governed_self_deal_strictly_costlier_than_idle`,
   `governed_floor_below_cost_lets_self_dealing_undercut_idle`)**:
   `workPerBurn` is derived from chain state as `η · idleBlockWork / max(burnEma, minBurnRef)` with
   `η ≤ 1/2`. A useful ticket that burned anything then earns strictly more than an idle one, a
   ticket burning at most the reference gains at most `η · idleBlockWork`, and a miner whose cost
   per block `c` satisfies `η · c ≤ max(burnEma, minBurnRef)` gets no cheaper cumulative work by
   burning its own fees. The last hypothesis is necessary: the tooth exhibits a strict undercut when
   the reference sits below `η · c`.
7. **Executable Negative-Control Tooth (`tooth_height_fooled_but_cumWork_rejects_timestamp_fork`)**:
   Concrete `runDpwtSpine` execution from a genesis `NecessityState` where 7 timestamp-accelerated
   blocks (`+3` halflives) defeat 1 honest block under raw block-count fork choice
   (`prefersByHeight`), yet lose strictly under `prefersChain` on `NecessityState.cumWork`.
-/

namespace PanZk.Layerless.DpwtForkChoice

open PanZk.Layerless.Spine

set_option autoImplicit false

/-! ## 1. Constructive Weight-Registry Merkle Binding (Zero Hash Injectivity Assumed) -/

/-- Registered quantized model weight record committed under `NecessityState.weightRegistryRoot`. -/
structure WeightRec where
  root : Digest50
  k : Nat
  n : Nat
  deriving DecidableEq, Repr

/-- Complete binary Merkle tree of exact depth `d` over registered weights. -/
inductive WeightTree : Nat → Type where
  | leaf : WeightRec → WeightTree 0
  | node : ∀ {d : Nat}, WeightTree d → WeightTree d → WeightTree (d + 1)

/-- Root digest of a `WeightTree`. -/
def WeightTree.root (HLeaf : WeightRec → Digest50) (HNode : Digest50 → Digest50 → Digest50) :
    ∀ {d : Nat}, WeightTree d → Digest50
  | 0, .leaf w => HLeaf w
  | _ + 1, .node l r => HNode (l.root HLeaf HNode) (r.root HLeaf HNode)

/-- Leaf stored along top-down direction bits (`false` = left, `true` = right). -/
def WeightTree.get : ∀ {d : Nat}, WeightTree d → (Fin d → Bool) → WeightRec
  | 0, .leaf w, _ => w
  | _ + 1, .node l r, dir =>
    if dir 0 then r.get (fun i => dir i.succ) else l.get (fun i => dir i.succ)

/-- Top-down Merkle path of depth `d`: `(isRight, siblingDigest)` per level. -/
abbrev WeightPath (d : Nat) : Type := Fin d → Bool × Digest50

/-- Recompute the Merkle root implied by a leaf and top-down path. -/
def evalWeightPath (HLeaf : WeightRec → Digest50) (HNode : Digest50 → Digest50 → Digest50) :
    ∀ {d : Nat}, WeightRec → WeightPath d → Digest50
  | 0, w, _ => HLeaf w
  | _ + 1, w, path =>
    let child := evalWeightPath HLeaf HNode w (fun i => path i.succ)
    if (path 0).1 then HNode (path 0).2 child else HNode child (path 0).2

/-- Explicit constructive collision witness for `(HLeaf, HNode)`. -/
inductive WeightHashCollision (HLeaf : WeightRec → Digest50)
    (HNode : Digest50 → Digest50 → Digest50) : Prop where
  | leaf (a b : WeightRec) (hne : a ≠ b) (heq : HLeaf a = HLeaf b)
  | node (l₁ r₁ l₂ r₂ : Digest50) (hne : (l₁, r₁) ≠ (l₂, r₂))
      (heq : HNode l₁ r₁ = HNode l₂ r₂)

/-- **Constructive Weight-Registry Binding (`weight_merkle_sound_or_collision`)**:
Any verified path against `t.root` either opens the exact committed leaf of `t` or exhibits an
explicit hash collision. -/
theorem weight_merkle_sound_or_collision (HLeaf : WeightRec → Digest50)
    (HNode : Digest50 → Digest50 → Digest50) :
    ∀ {d : Nat} (t : WeightTree d) (w : WeightRec) (path : WeightPath d),
      evalWeightPath HLeaf HNode w path = t.root HLeaf HNode →
      t.get (fun i => (path i).1) = w ∨ WeightHashCollision HLeaf HNode
  | 0, .leaf y, w, _, hEq => by
    simp only [evalWeightPath, WeightTree.root, WeightTree.get] at hEq ⊢
    by_cases hyw : y = w
    · exact Or.inl hyw
    · exact Or.inr (.leaf y w hyw hEq.symm)
  | _ + 1, .node l r, w, path, hEq => by
    simp only [evalWeightPath, WeightTree.root, WeightTree.get] at hEq ⊢
    let child := evalWeightPath HLeaf HNode w (fun i => path i.succ)
    let lRoot := l.root HLeaf HNode
    let rRoot := r.root HLeaf HNode
    change (if (path 0).1 then HNode (path 0).2 child else HNode child (path 0).2) =
      HNode lRoot rRoot at hEq
    cases hdir : (path 0).1
    · simp only [hdir, Bool.false_eq_true, ↓reduceIte] at hEq ⊢
      by_cases hpair : (child, (path 0).2) = (lRoot, rRoot)
      · exact weight_merkle_sound_or_collision HLeaf HNode l w (fun i => path i.succ)
          (Prod.mk.inj hpair).1
      · exact Or.inr (.node child (path 0).2 lRoot rRoot hpair hEq)
    · simp only [hdir, ↓reduceIte] at hEq ⊢
      by_cases hpair : ((path 0).2, child) = (lRoot, rRoot)
      · exact weight_merkle_sound_or_collision HLeaf HNode r w (fun i => path i.succ)
          (Prod.mk.inj hpair).2
      · exact Or.inr (.node (path 0).2 child lRoot rRoot hpair hEq)

/-! ## 2. Era-Gated Bonded Workers & Exact Integer ASERT Work -/

/-- Exact fixed-point numerator `2^96` matching `dark-pouw::chain::WORK_NUMERATOR`. -/
def workNumerator : Nat := 2 ^ 96

/-- Bonded inference worker entry gated by a 1-era warm-up (`activeSinceEra + 1 ≤ curEra`). -/
structure BondedWorker (Pk : Type) where
  pk : Pk
  activeSinceEra : Nat
  bond : Nat
  deriving DecidableEq, Repr

/-- Era-gated worker eligibility (`activeSinceEra + 1 ≤ curEra ∧ minBond ≤ bond`). -/
def workerEligible {Pk : Type} (minBond curEra : Nat) (w : BondedWorker Pk) : Bool :=
  decide (w.activeSinceEra + 1 ≤ curEra ∧ minBond ≤ w.bond)

/-- 1-pass (`eta = 0`) admission predicate for useful bounty tickets. -/
def acceptOnePass {Pk : Type} [DecidableEq Pk]
    (reg : List (BondedWorker Pk)) (minBond curEra : Nat) (pk : Pk) (eta : Nat) : Bool :=
  decide (eta = 0) && reg.any (fun w => decide (w.pk = pk) && workerEligible minBond curEra w)

/-- Public ASERT work and bonding parameters for `DPWT` checkpoints. -/
structure DpwtWorkParams where
  workNum : Nat
  idleGammaNum : Nat
  idleGammaDen : Nat
  minBond : Nat
  /-- Work one irreversibly burned fee unit buys for a useful ticket's bonus
  (`ChainState::work_per_burned_unit`). -/
  workPerBurn : Nat
  hGammaPos : 0 < idleGammaNum
  hGammaLt : idleGammaNum < idleGammaDen

/-- Exact integer ASERT block work `floor(W / target)` matching `dark-pouw::chain::target_work`. -/
def blockWork (W target : Nat) : Nat := W / target

/-- Discounted idle block work `floor(blockWork W target * γNum / γDen)`. -/
def idleBlockWork (W target γNum γDen : Nat) : Nat := (blockWork W target * γNum) / γDen

/-- Useful-work bonus `min((1 - γ)·W, feeBurned · workPerBurn)`: the gap between full and idle work,
bought only by irreversibly burned fees. -/
def usefulBonus (wp : DpwtWorkParams) (requiredTarget feeBurned : Nat) : Nat :=
  min (blockWork wp.workNum requiredTarget -
      idleBlockWork wp.workNum requiredTarget wp.idleGammaNum wp.idleGammaDen)
    (feeBurned * wp.workPerBurn)

/-- Work credited to a verified `DPWT` checkpoint (`dark-pouw::chain::checkpoint_block_work`): every
ticket, useful or idle, verifies at `requiredTarget` and earns the idle base `γ·W`; a useful ticket
adds `usefulBonus`, so it earns full work only when enough fee was burned for it, and with
`feeBurned = 0` it earns exactly the idle work. -/
def checkpointWork (wp : DpwtWorkParams) (requiredTarget : Nat) (isIdle : Bool) (feeBurned : Nat) :
    Nat :=
  idleBlockWork wp.workNum requiredTarget wp.idleGammaNum wp.idleGammaDen +
    if isIdle then 0 else usefulBonus wp requiredTarget feeBurned

theorem blockWork_pos (W target : Nat) (ht : 0 < target) (hle : target ≤ W) :
    0 < blockWork W target := by
  unfold blockWork
  exact Nat.div_pos hle ht

theorem blockWork_antitone (W t₁ t₂ : Nat) (ht₁ : 0 < t₁) (hle : t₁ ≤ t₂) :
    blockWork W t₂ ≤ blockWork W t₁ :=
  Nat.div_le_div_left hle ht₁

theorem idleBlockWork_pos (W target γNum γDen : Nat)
    (hγPos : 0 < γNum) (hγDenPos : 0 < γDen)
    (hGe : γDen ≤ blockWork W target) :
    0 < idleBlockWork W target γNum γDen := by
  unfold idleBlockWork
  have hmul : γDen ≤ blockWork W target * γNum := by
    calc γDen ≤ blockWork W target := hGe
      _ = blockWork W target * 1 := (Nat.mul_one _).symm
      _ ≤ blockWork W target * γNum := Nat.mul_le_mul_left _ hγPos
  exact Nat.div_pos hmul hγDenPos

theorem idleBlockWork_lt_blockWork (W target γNum γDen : Nat)
    (hγLt : γNum < γDen) (hWorkGe : γDen ≤ blockWork W target) :
    idleBlockWork W target γNum γDen < blockWork W target := by
  unfold idleBlockWork
  have hDenPos : 0 < γDen := by omega
  have hWorkPos : 0 < blockWork W target := by omega
  exact (Nat.div_lt_iff_lt_mul hDenPos).mpr (Nat.mul_lt_mul_of_pos_left hγLt hWorkPos)

theorem idleBlockWork_le_blockWork (W target γNum γDen : Nat) (hγLe : γNum ≤ γDen) :
    idleBlockWork W target γNum γDen ≤ blockWork W target := by
  unfold idleBlockWork
  by_cases hDen : γDen = 0
  · subst hDen; simp
  · have hDenPos : 0 < γDen := Nat.pos_of_ne_zero hDen
    exact Nat.div_le_of_le_mul (by
      rw [Nat.mul_comm γDen]
      exact Nat.mul_le_mul_left _ hγLe)

theorem checkpointWork_le_blockWork (wp : DpwtWorkParams) (target : Nat) (isIdle : Bool)
    (feeBurned : Nat) :
    checkpointWork wp target isIdle feeBurned ≤ blockWork wp.workNum target := by
  have hle := idleBlockWork_le_blockWork wp.workNum target wp.idleGammaNum wp.idleGammaDen
    (Nat.le_of_lt wp.hGammaLt)
  have hb : usefulBonus wp target feeBurned ≤
      blockWork wp.workNum target - idleBlockWork wp.workNum target wp.idleGammaNum wp.idleGammaDen :=
    Nat.min_le_left _ _
  cases isIdle
  · simp only [checkpointWork, Bool.false_eq_true, ↓reduceIte]
    omega
  · simp only [checkpointWork, ↓reduceIte, Nat.add_zero]
    exact hle

theorem checkpointWork_pos (wp : DpwtWorkParams) (target : Nat) (isIdle : Bool) (feeBurned : Nat)
    (hWork : wp.idleGammaDen ≤ blockWork wp.workNum target) :
    0 < checkpointWork wp target isIdle feeBurned := by
  have hpos := idleBlockWork_pos wp.workNum target wp.idleGammaNum wp.idleGammaDen
    wp.hGammaPos (Nat.lt_trans wp.hGammaPos wp.hGammaLt) hWork
  unfold checkpointWork
  exact Nat.lt_of_lt_of_le hpos (Nat.le_add_right _ _)

/-- **Unpaid useful work is idle work (`checkpointWork_unpaid_eq_idle`)**: a useful ticket for which
nothing was burned earns exactly what an idle ticket earns. -/
theorem checkpointWork_unpaid_eq_idle (wp : DpwtWorkParams) (target feeBurned : Nat) :
    checkpointWork wp target false 0 = checkpointWork wp target true feeBurned := by
  simp [checkpointWork, usefulBonus]

/-- **The bonus never exceeds what the burn buys (`checkpointWork_useful_le_idle_add_burn`)**. -/
theorem checkpointWork_useful_le_idle_add_burn (wp : DpwtWorkParams) (target feeBurned : Nat) :
    checkpointWork wp target false feeBurned ≤
      idleBlockWork wp.workNum target wp.idleGammaNum wp.idleGammaDen +
        feeBurned * wp.workPerBurn := by
  simp only [checkpointWork, usefulBonus, Bool.false_eq_true, ↓reduceIte]
  exact Nat.add_le_add_left (Nat.min_le_right _ _) _

/-- **A fully paid useful ticket earns full work (`checkpointWork_paid_eq_blockWork`)**. -/
theorem checkpointWork_paid_eq_blockWork (wp : DpwtWorkParams) (target feeBurned : Nat)
    (hPaid : blockWork wp.workNum target -
        idleBlockWork wp.workNum target wp.idleGammaNum wp.idleGammaDen ≤
      feeBurned * wp.workPerBurn) :
    checkpointWork wp target false feeBurned = blockWork wp.workNum target := by
  have hle := idleBlockWork_le_blockWork wp.workNum target wp.idleGammaNum wp.idleGammaDen
    (Nat.le_of_lt wp.hGammaLt)
  simp only [checkpointWork, usefulBonus, Bool.false_eq_true, ↓reduceIte, Nat.min_eq_left hPaid]
  omega

/-- **Self-dealing inference is no cheaper than idle PoW
(`self_dealing_inference_no_cheaper_than_idle_pow`)**:
A useful and an idle ticket both verify at `target`, so both cost the same raw mining work `R`. Let
`c` be the electricity per raw work unit, and calibrate `workPerBurn` so that one burned fee unit buys
no more work than one unit of electricity spent on idle mining: `c · R · workPerBurn ≤ idleWork`.
Then a miner that pays itself through a sockpuppet job, spending `c · R` on mining and burning `f`,
pays at least the idle cost per unit of cumulative work:
`useful cost / useful work ≥ idle cost / idle work`, stated without division as
`c·R · usefulWork ≤ (c·R + f) · idleWork`. -/
theorem self_dealing_inference_no_cheaper_than_idle_pow (wp : DpwtWorkParams) (target c R f : Nat)
    (hCal : c * R * wp.workPerBurn ≤
      idleBlockWork wp.workNum target wp.idleGammaNum wp.idleGammaDen) :
    c * R * checkpointWork wp target false f ≤ (c * R + f) * checkpointWork wp target true 0 := by
  have hU := checkpointWork_useful_le_idle_add_burn wp target f
  have hI : checkpointWork wp target true 0 =
      idleBlockWork wp.workNum target wp.idleGammaNum wp.idleGammaDen := by
    simp [checkpointWork]
  rw [hI]
  generalize idleBlockWork wp.workNum target wp.idleGammaNum wp.idleGammaDen = I at hU hCal ⊢
  have h1 : c * R * (I + f * wp.workPerBurn) = c * R * I + f * (c * R * wp.workPerBurn) := by
    rw [Nat.mul_add, Nat.mul_left_comm (c * R) f wp.workPerBurn]
  calc c * R * checkpointWork wp target false f
      ≤ c * R * (I + f * wp.workPerBurn) := Nat.mul_le_mul_left _ hU
    _ = c * R * I + f * (c * R * wp.workPerBurn) := h1
    _ ≤ c * R * I + f * I := Nat.add_le_add_left (Nat.mul_le_mul_left f hCal) _
    _ = (c * R + f) * I := (Nat.add_mul _ _ _).symm

/-- **Why the cap (`uncapped_bonus_lets_self_dealing_undercut_idle`)**: under the old rule a useful
ticket earned full `blockWork` whatever it burned. With `W / target = 1000`, `γ = 1/2`, mining
electricity `c·R = 1000` and a burn of `f = 1`, a sockpuppet job then cost `1001` for `1000` work
while idle mining cost `1000` for `500` work: strictly cheaper per unit of cumulative work. -/
theorem uncapped_bonus_lets_self_dealing_undercut_idle :
    (1000 + 1) * idleBlockWork 1000 1 1 2 < 1000 * blockWork 1000 1 := by
  decide

/-! ## 2b. Governed burn rate (`dark-pouw::chain::BurnGovernor`) -/

/-- Endogenous burn-rate governor. `emaScale` is the fixed-point scale of the trailing burn average
(`2^16` in Rust), `safetyNum / safetyDen = η ≤ 1/2`, and `minBurnRef > 0` floors the reference. -/
structure BurnGovernor where
  emaWindow : Nat
  minBurnRef : Nat
  safetyNum : Nat
  safetyDen : Nat
  emaScale : Nat
  hWindow : 0 < emaWindow
  hRef : 0 < minBurnRef
  hScale : 0 < emaScale
  hSafetyPos : 0 < safetyNum
  hSafety : 2 * safetyNum ≤ safetyDen

/-- One trailing-average step `floor(((n - 1)·ema + fee·scale) / n)`
(`BurnGovernor::next_burn_ema_fp`). -/
def burnEmaStep (g : BurnGovernor) (ema fee : Nat) : Nat :=
  ((g.emaWindow - 1) * ema + fee * g.emaScale) / g.emaWindow

/-- Reference burn `max(ema, minBurnRef·scale)` (`BurnGovernor::burn_ref_fp`). -/
def burnRef (g : BurnGovernor) (ema : Nat) : Nat := max ema (g.minBurnRef * g.emaScale)

/-- Governed rate `floor(idleWork · η · scale / burnRef)` (`governed_work_per_burned_unit`). -/
def governedWorkPerBurn (g : BurnGovernor) (idleWork ema : Nat) : Nat :=
  idleWork * g.safetyNum * g.emaScale / (g.safetyDen * burnRef g ema)

/-- `wp` with `workPerBurn` replaced by the governed rate at `target` and trailing average `ema`
(`ChainState::work_per_burned_unit`). -/
def governedParams (wp : DpwtWorkParams) (g : BurnGovernor) (target ema : Nat) : DpwtWorkParams :=
  { wp with
    workPerBurn :=
      governedWorkPerBurn g (idleBlockWork wp.workNum target wp.idleGammaNum wp.idleGammaDen) ema }

theorem burnRef_pos (g : BurnGovernor) (ema : Nat) : 0 < burnRef g ema :=
  Nat.lt_of_lt_of_le (Nat.mul_pos g.hRef g.hScale) (Nat.le_max_right _ _)

theorem burnRef_ge_floor (g : BurnGovernor) (ema : Nat) :
    g.minBurnRef * g.emaScale ≤ burnRef g ema := Nat.le_max_right _ _

/-- A block burning exactly the running average leaves the average where it was. -/
theorem burnEmaStep_fixed (g : BurnGovernor) (ema fee : Nat) (h : fee * g.emaScale = ema) :
    burnEmaStep g ema fee = ema := by
  obtain ⟨n, hn⟩ : ∃ n, g.emaWindow = n + 1 := ⟨g.emaWindow - 1, by have := g.hWindow; omega⟩
  unfold burnEmaStep
  rw [h, hn, Nat.add_sub_cancel,
    show n * ema + ema = (n + 1) * ema from by rw [Nat.add_mul, Nat.one_mul]]
  exact Nat.mul_div_cancel_left _ (Nat.succ_pos n)

/-- The trailing average never overshoots both its previous value and the new block's burn. -/
theorem burnEmaStep_le_max (g : BurnGovernor) (ema fee : Nat) :
    burnEmaStep g ema fee ≤ max ema (fee * g.emaScale) := by
  obtain ⟨n, hn⟩ : ∃ n, g.emaWindow = n + 1 := ⟨g.emaWindow - 1, by have := g.hWindow; omega⟩
  unfold burnEmaStep
  rw [hn, Nat.add_sub_cancel]
  apply Nat.div_le_of_le_mul
  rw [Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left n (Nat.le_max_left _ _)) (Nat.le_max_right _ _)

theorem governedWorkPerBurn_mul_le (g : BurnGovernor) (idleWork ema : Nat) :
    governedWorkPerBurn g idleWork ema * (g.safetyDen * burnRef g ema) ≤
      idleWork * (g.safetyNum * g.emaScale) := by
  unfold governedWorkPerBurn
  rw [← Nat.mul_assoc idleWork]
  exact Nat.div_mul_le_self _ _

theorem governedWorkPerBurn_pos (g : BurnGovernor) (idleWork ema : Nat)
    (hLarge : g.safetyDen * burnRef g ema ≤ idleWork * g.safetyNum * g.emaScale) :
    0 < governedWorkPerBurn g idleWork ema := by
  have hDen : 0 < g.safetyDen := by have := g.hSafetyPos; have := g.hSafety; omega
  exact Nat.div_pos hLarge (Nat.mul_pos hDen (burnRef_pos g ema))

/-- If `w·D ≤ I·k` and `k·c ≤ D` with `D > 0`, then `c·w ≤ I`. -/
private theorem rate_calibrated (c w D I k : Nat) (hD : 0 < D) (h1 : w * D ≤ I * k)
    (h2 : k * c ≤ D) : c * w ≤ I := by
  have h : c * w * D ≤ I * D :=
    calc c * w * D = c * (w * D) := Nat.mul_assoc _ _ _
      _ ≤ c * (I * k) := Nat.mul_le_mul_left _ h1
      _ = I * (k * c) := by ac_rfl
      _ ≤ I * D := Nat.mul_le_mul_left _ h2
  exact Nat.le_of_mul_le_mul_right h hD

private theorem rate_calibrated_strict (c w D I k : Nat) (hI : 0 < I) (h1 : w * D ≤ I * k)
    (h2 : k * c < D) : c * w < I := by
  have h : c * w * D < I * D :=
    calc c * w * D = c * (w * D) := Nat.mul_assoc _ _ _
      _ ≤ c * (I * k) := Nat.mul_le_mul_left _ h1
      _ = I * (k * c) := by ac_rfl
      _ < I * D := Nat.mul_lt_mul_of_pos_left h2 hI
  exact Nat.lt_of_mul_lt_mul_right h

/-- **A burn buys a strictly better ticket whenever the rate is positive
(`useful_strictly_dominates_idle_of_rate_pos`)**. -/
theorem useful_strictly_dominates_idle_of_rate_pos (wp : DpwtWorkParams) (target f : Nat)
    (hFee : 0 < f) (hRate : 0 < wp.workPerBurn)
    (hWork : wp.idleGammaDen ≤ blockWork wp.workNum target) :
    checkpointWork wp target true 0 < checkpointWork wp target false f := by
  have hlt := idleBlockWork_lt_blockWork wp.workNum target wp.idleGammaNum wp.idleGammaDen
    wp.hGammaLt hWork
  have hb : 0 < usefulBonus wp target f := by
    unfold usefulBonus
    exact Nat.lt_min.mpr ⟨Nat.sub_pos_of_lt hlt, Nat.mul_pos hFee hRate⟩
  simp only [checkpointWork, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  omega

/-- **Governed useful work strictly dominates idle work
(`governed_useful_strictly_dominates_idle`)**: under the governed rate, with `γ < 1`, a useful block
for which any fee was burned earns strictly more `checkpointWork` than an idle block at the same
target. No price input appears: the rate is a function of the target and the trailing burn. -/
theorem governed_useful_strictly_dominates_idle (wp : DpwtWorkParams) (g : BurnGovernor)
    (target ema f : Nat) (hFee : 0 < f)
    (hRate : 0 < governedWorkPerBurn g
      (idleBlockWork wp.workNum target wp.idleGammaNum wp.idleGammaDen) ema)
    (hWork : wp.idleGammaDen ≤ blockWork wp.workNum target) :
    checkpointWork (governedParams wp g target ema) target true 0 <
      checkpointWork (governedParams wp g target ema) target false f :=
  useful_strictly_dominates_idle_of_rate_pos (governedParams wp g target ema) target f hFee hRate
    hWork

/-- **A reference-sized burn buys at most the safety share (`governed_bonus_le_safety_share`)**:
burning `f ≤ burnRef` buys at most `η · idleWork`, stated without division. Burning the running
average every block therefore gains `η` of an idle block however large that average is. -/
theorem governed_bonus_le_safety_share (g : BurnGovernor) (idleWork ema f : Nat)
    (hf : f * g.emaScale ≤ burnRef g ema) :
    f * governedWorkPerBurn g idleWork ema * g.safetyDen ≤ idleWork * g.safetyNum := by
  have hw := governedWorkPerBurn_mul_le g idleWork ema
  generalize governedWorkPerBurn g idleWork ema = w at hw ⊢
  have h : f * w * g.safetyDen * g.emaScale ≤ idleWork * g.safetyNum * g.emaScale :=
    calc f * w * g.safetyDen * g.emaScale = w * g.safetyDen * (f * g.emaScale) := by ac_rfl
      _ ≤ w * g.safetyDen * burnRef g ema := Nat.mul_le_mul_left _ hf
      _ = w * (g.safetyDen * burnRef g ema) := Nat.mul_assoc _ _ _
      _ ≤ idleWork * (g.safetyNum * g.emaScale) := hw
      _ = idleWork * g.safetyNum * g.emaScale := (Nat.mul_assoc _ _ _).symm
  exact Nat.le_of_mul_le_mul_right h g.hScale

/-- **Governed self-dealing is no cheaper than idle PoW
(`governed_self_deal_no_cheaper_than_idle`)**: let `cBlock` be a miner's cost of mining one block at
`target`, in fee units. If `η · cBlock ≤ max(burnEma, minBurnRef)`, burning `f` of its own fees
costs at least the idle cost per unit of cumulative work:
`cBlock · usefulWork ≤ (cBlock + f) · idleWork`. -/
theorem governed_self_deal_no_cheaper_than_idle (wp : DpwtWorkParams) (g : BurnGovernor)
    (target ema cBlock f : Nat)
    (hMargin : g.safetyNum * g.emaScale * cBlock ≤ g.safetyDen * burnRef g ema) :
    cBlock * checkpointWork (governedParams wp g target ema) target false f ≤
      (cBlock + f) * checkpointWork (governedParams wp g target ema) target true 0 := by
  have hCal : cBlock * 1 * (governedParams wp g target ema).workPerBurn ≤
      idleBlockWork wp.workNum target wp.idleGammaNum wp.idleGammaDen := by
    rw [Nat.mul_one]
    exact rate_calibrated _ _ _ _ _
      (Nat.mul_pos (by have := g.hSafetyPos; have := g.hSafety; omega) (burnRef_pos g ema))
      (governedWorkPerBurn_mul_le g _ ema) hMargin
  have h := self_dealing_inference_no_cheaper_than_idle_pow (governedParams wp g target ema) target
    cBlock 1 f hCal
  rwa [Nat.mul_one] at h

/-- **Governed self-dealing is strictly costlier than idle PoW
(`governed_self_deal_strictly_costlier_than_idle`)**: with a strict margin
`η · cBlock < max(burnEma, minBurnRef)`, positive idle work and a positive burn, the self-dealer
pays strictly more per unit of cumulative work than an idle miner. -/
theorem governed_self_deal_strictly_costlier_than_idle (wp : DpwtWorkParams) (g : BurnGovernor)
    (target ema cBlock f : Nat) (hFee : 0 < f)
    (hIdle : 0 < idleBlockWork wp.workNum target wp.idleGammaNum wp.idleGammaDen)
    (hMargin : g.safetyNum * g.emaScale * cBlock < g.safetyDen * burnRef g ema) :
    cBlock * checkpointWork (governedParams wp g target ema) target false f <
      (cBlock + f) * checkpointWork (governedParams wp g target ema) target true 0 := by
  have hU := checkpointWork_useful_le_idle_add_burn (governedParams wp g target ema) target f
  have hI : checkpointWork (governedParams wp g target ema) target true 0 =
      idleBlockWork wp.workNum target wp.idleGammaNum wp.idleGammaDen := by
    simp [checkpointWork, governedParams]
  have hCal : cBlock * (governedParams wp g target ema).workPerBurn <
      idleBlockWork wp.workNum target wp.idleGammaNum wp.idleGammaDen :=
    rate_calibrated_strict _ _ _ _ _ hIdle (governedWorkPerBurn_mul_le g _ ema) hMargin
  rw [hI]
  change cBlock * checkpointWork (governedParams wp g target ema) target false f <
    (cBlock + f) * idleBlockWork wp.workNum target wp.idleGammaNum wp.idleGammaDen
  have hU' : checkpointWork (governedParams wp g target ema) target false f ≤
      idleBlockWork wp.workNum target wp.idleGammaNum wp.idleGammaDen +
        f * (governedParams wp g target ema).workPerBurn := hU
  generalize idleBlockWork wp.workNum target wp.idleGammaNum wp.idleGammaDen = I at hU' hCal ⊢
  generalize (governedParams wp g target ema).workPerBurn = w at hU' hCal ⊢
  calc cBlock * checkpointWork (governedParams wp g target ema) target false f
      ≤ cBlock * (I + f * w) := Nat.mul_le_mul_left _ hU'
    _ = cBlock * I + f * (cBlock * w) := by rw [Nat.mul_add, Nat.mul_left_comm cBlock f w]
    _ < cBlock * I + f * I := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hCal hFee) _
    _ = (cBlock + f) * I := (Nat.add_mul _ _ _).symm

/-- With `η ≤ 1/2`, a block cost at or below the reference burn already gives the strict margin. -/
theorem governed_self_deal_strictly_costlier_of_cost_le_ref (wp : DpwtWorkParams)
    (g : BurnGovernor) (target ema cBlock f : Nat) (hFee : 0 < f)
    (hIdle : 0 < idleBlockWork wp.workNum target wp.idleGammaNum wp.idleGammaDen)
    (hCost : cBlock * g.emaScale ≤ burnRef g ema) :
    cBlock * checkpointWork (governedParams wp g target ema) target false f <
      (cBlock + f) * checkpointWork (governedParams wp g target ema) target true 0 := by
  have h1 : g.safetyNum * g.emaScale * cBlock ≤ g.safetyNum * burnRef g ema := by
    rw [Nat.mul_assoc, Nat.mul_comm g.emaScale]
    exact Nat.mul_le_mul_left _ hCost
  have h2 : g.safetyNum * burnRef g ema < g.safetyDen * burnRef g ema :=
    Nat.mul_lt_mul_of_pos_right (by have := g.hSafetyPos; have := g.hSafety; omega)
      (burnRef_pos g ema)
  exact governed_self_deal_strictly_costlier_than_idle wp g target ema cBlock f hFee hIdle
    (Nat.lt_of_le_of_lt h1 h2)

/-- **The margin is necessary (`governed_floor_below_cost_lets_self_dealing_undercut_idle`)**: with
`W / target = 1000`, `γ = 1/2`, `η = 1/2`, no trailing burn and `minBurnRef = 1`, the reference is
`1` while a block costs `1000`. A burn of `1` then buys `250` work: `1001` spent for `750` against
`1000` for `500` idle, strictly cheaper per unit. The floor `minBurnRef` must be set at or above
`η` times the cost of mining a block for chains whose trailing burn can fall to zero. -/
theorem governed_floor_below_cost_lets_self_dealing_undercut_idle :
    let wp : DpwtWorkParams :=
      { workNum := 1000, idleGammaNum := 1, idleGammaDen := 2, minBond := 0, workPerBurn := 0,
        hGammaPos := by decide, hGammaLt := by decide }
    let g : BurnGovernor :=
      { emaWindow := 16, minBurnRef := 1, safetyNum := 1, safetyDen := 2, emaScale := 1,
        hWindow := by decide, hRef := by decide, hScale := by decide, hSafetyPos := by decide,
        hSafety := by decide }
    (1000 + 1) * checkpointWork (governedParams wp g 1 0) 1 true 0 <
      1000 * checkpointWork (governedParams wp g 1 0) 1 false 1 := by
  decide

/-- **ASERT Halflife Work Scaling (`asert_halflife_work_bound`)**:
Accelerating timestamps by `k` halflives (`target' = target * 2^k`) scales credited work down by at
least `2^k`: `2^k * blockWork W (target * 2^k) ≤ blockWork W target`. -/
theorem asert_halflife_work_bound (W target k : Nat) :
    2 ^ k * blockWork W (target * 2 ^ k) ≤ blockWork W target := by
  unfold blockWork
  rw [← Nat.div_div_eq_div_mul, Nat.mul_comm]
  exact Nat.div_mul_le_self (W / target) (2 ^ k)

/-! ## 3. Bridging `DPWT` Checkpoints Directly to `NecessityState` & `spineStep` -/

/-- A public, stateless, committee-free `DPWT` checkpoint header verified against `NecessityState`. -/
structure DpwtCheckpoint (Pk : Type) (regDepth : Nat) where
  prevTip : Digest50
  height : Nat
  requiredTarget : Nat
  claimedTarget : Nat
  eta : Nat
  txRoot : Digest50
  jobId : Nat
  payloadDigest : Digest50
  minerPk : Pk
  isIdle : Bool
  /-- Fees irreversibly burned for this checkpoint: the era-pinned fees of its block's turns
  (`blockBurnedFee`). Sizes the useful-work bonus only. -/
  feeBurned : Nat
  weight : WeightRec
  weightPath : WeightPath regDepth
  ticketVal : Nat
  tileProofOk : Bool
  weightAdmissible : Bool
  blockTip : Digest50

/-- Public verification context for `DPWT` checkpoints (zero custodian secrets). -/
structure DpwtContext (Pk : Type) (regDepth : Nat) where
  wp : DpwtWorkParams
  HWeightLeaf : WeightRec → Digest50
  HWeightNode : Digest50 → Digest50 → Digest50
  HSigma : Digest50 → Nat → Nat → Nat → Digest50 → Pk → Digest50
  bondedWorkers : List (BondedWorker Pk)

/-- Public stateless verification of a `DPWT` checkpoint against `s : NecessityState` and `tip`. -/
def verifyDpwtCheckpoint {Pk : Type} [DecidableEq Pk] {regDepth : Nat}
    (ctx : DpwtContext Pk regDepth) (s : NecessityState) (tip : Digest50)
    (cp : DpwtCheckpoint Pk regDepth) : Bool :=
  let nextH := s.height.toNat + 1
  let curEra := s.eraRing.era.toNat
  let linkOk := decide (cp.prevTip = tip ∧ cp.height = nextH)
  let weightRegOk :=
    decide (evalWeightPath ctx.HWeightLeaf ctx.HWeightNode cp.weight cp.weightPath =
      s.weightRegistryRoot)
  let workerOk :=
    if cp.isIdle then
      ctx.bondedWorkers.any
        (fun w => decide (w.pk = cp.minerPk) && workerEligible ctx.wp.minBond curEra w)
    else
      acceptOnePass ctx.bondedWorkers ctx.wp.minBond curEra cp.minerPk cp.eta &&
        decide (cp.txRoot =
          ctx.HSigma tip nextH cp.requiredTarget cp.jobId cp.payloadDigest cp.minerPk)
  let targetOk := decide (cp.claimedTarget = cp.requiredTarget ∧ cp.ticketVal < cp.requiredTarget)
  linkOk && weightRegOk && workerOk && targetOk && cp.tileProofOk && cp.weightAdmissible

/-- Fees a spine block irreversibly burns: one era-pinned fee per turn
(`panzk_zkvm::layerless_spine` sums `envelope_fee` over the block's turns). -/
def blockBurnedFee (P : SpineParams) (s : NecessityState) (blk : SpineBlock) : Nat :=
  (blk.turns.map (envelopeFee P s)).sum

/-- A spine block coupled with its public `DPWT` useful-inference checkpoint. -/
structure DpwtSpineBlock (Pk : Type) (regDepth : Nat) where
  spine : SpineBlock
  cp : DpwtCheckpoint Pk regDepth

/-- A consensus chain tip: the pruned `NecessityState` paired with its tip digest. -/
structure ChainTip where
  state : NecessityState
  tipHash : Digest50

/-- **The coupled `DPWT` + `SpineTransition` step (`dpwtSpineStep`)**:
Verifies the public `DPWT` checkpoint against `tip.state.weightRegistryRoot` and
`tip.state.eraRing.era`, pins the checkpoint's burned fee to the fees the block's turns burn,
enforces that `blk.spine.work` equals the ASERT `checkpointWork`, and applies
`PanZk.Layerless.Spine.spineStep`. -/
def dpwtSpineStep {Pk : Type} [DecidableEq Pk] {regDepth : Nat}
    (P : SpineParams) (ctx : DpwtContext Pk regDepth)
    (tip : ChainTip) (blk : DpwtSpineBlock Pk regDepth) : Option ChainTip :=
  if verifyDpwtCheckpoint ctx tip.state tip.tipHash blk.cp &&
      decide (blk.cp.feeBurned = blockBurnedFee P tip.state blk.spine) &&
      decide (blk.spine.work =
        checkpointWork ctx.wp blk.cp.requiredTarget blk.cp.isIdle blk.cp.feeBurned) then
    match spineStep P tip.state blk.spine with
    | some s' => some ⟨s', blk.cp.blockTip⟩
    | none => none
  else
    none

theorem dpwtSpineStep_parts {Pk : Type} [DecidableEq Pk] {regDepth : Nat}
    {P : SpineParams} {ctx : DpwtContext Pk regDepth}
    {t t' : ChainTip} {blk : DpwtSpineBlock Pk regDepth}
    (h : dpwtSpineStep P ctx t blk = some t') :
    verifyDpwtCheckpoint ctx t.state t.tipHash blk.cp = true ∧
      blk.cp.feeBurned = blockBurnedFee P t.state blk.spine ∧
      blk.spine.work =
        checkpointWork ctx.wp blk.cp.requiredTarget blk.cp.isIdle blk.cp.feeBurned ∧
      spineStep P t.state blk.spine = some t'.state ∧
      t'.tipHash = blk.cp.blockTip := by
  unfold dpwtSpineStep at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    cases hstep : spineStep P t.state blk.spine with
    | none => rw [hstep] at h; cases h
    | some s' =>
      rw [hstep] at h
      cases h
      exact ⟨hcond.1.1, hcond.1.2, hcond.2, rfl, rfl⟩
  · cases h

/-- **Height advances by 1 (`dpwtSpineStep_height`)**. -/
theorem dpwtSpineStep_height {Pk : Type} [DecidableEq Pk] {regDepth : Nat}
    {P : SpineParams} {ctx : DpwtContext Pk regDepth}
    {t t' : ChainTip} {blk : DpwtSpineBlock Pk regDepth}
    (h : dpwtSpineStep P ctx t blk = some t') :
    t'.state.height.toNat = t.state.height.toNat + 1 :=
  spineStep_height (dpwtSpineStep_parts h).2.2.2.1

/-- **Cumulative work advances by exact ASERT `checkpointWork` (`dpwtSpineStep_cumWork`)**. -/
theorem dpwtSpineStep_cumWork {Pk : Type} [DecidableEq Pk] {regDepth : Nat}
    {P : SpineParams} {ctx : DpwtContext Pk regDepth}
    {t t' : ChainTip} {blk : DpwtSpineBlock Pk regDepth}
    (h : dpwtSpineStep P ctx t blk = some t') :
    t'.state.cumWork.toNat =
      t.state.cumWork.toNat +
        checkpointWork ctx.wp blk.cp.requiredTarget blk.cp.isIdle blk.cp.feeBurned := by
  obtain ⟨_, _, hwork, hstep, _⟩ := dpwtSpineStep_parts h
  rw [spineStep_cumWork hstep, hwork]

/-- **Strict monotone cumulative-work progression (`dpwtSpineStep_cumWork_strict_mono`)**:
Every accepted `DPWT` checkpoint strictly increases `NecessityState.cumWork`. -/
theorem dpwtSpineStep_cumWork_strict_mono {Pk : Type} [DecidableEq Pk] {regDepth : Nat}
    {P : SpineParams} {ctx : DpwtContext Pk regDepth}
    {t t' : ChainTip} {blk : DpwtSpineBlock Pk regDepth}
    (h : dpwtSpineStep P ctx t blk = some t')
    (hWork : ctx.wp.idleGammaDen ≤ blockWork ctx.wp.workNum blk.cp.requiredTarget) :
    t.state.cumWork.toNat < t'.state.cumWork.toNat := by
  rw [dpwtSpineStep_cumWork h]
  have hpos := checkpointWork_pos ctx.wp blk.cp.requiredTarget blk.cp.isIdle blk.cp.feeBurned hWork
  omega

/-- **`weightRegistryRoot` is preserved across `dpwtSpineStep`**. -/
theorem dpwtSpineStep_weightRegistry_preserved {Pk : Type} [DecidableEq Pk] {regDepth : Nat}
    {P : SpineParams} {ctx : DpwtContext Pk regDepth}
    {t t' : ChainTip} {blk : DpwtSpineBlock Pk regDepth}
    (h : dpwtSpineStep P ctx t blk = some t') :
    t'.state.weightRegistryRoot = t.state.weightRegistryRoot := by
  obtain ⟨_, _, _, hstep, _⟩ := dpwtSpineStep_parts h
  obtain ⟨_, hpost⟩ := spineStep_some hstep
  rw [hpost]; rfl

/-- **Ephemeral `miner_pk` rejection on `dpwtSpineStep` (`ephemeral_miner_rejected_by_dpwtSpineStep`)**:
A worker registered in `t.state.eraRing.era` or later cannot produce an accepted useful 1-pass
checkpoint block. -/
theorem ephemeral_miner_rejected_by_dpwtSpineStep {Pk : Type} [DecidableEq Pk] {regDepth : Nat}
    (P : SpineParams) (ctx : DpwtContext Pk regDepth)
    (t : ChainTip) (blk : DpwtSpineBlock Pk regDepth)
    (hUseful : blk.cp.isIdle = false)
    (heph : ∀ w ∈ ctx.bondedWorkers, w.pk = blk.cp.minerPk →
      t.state.eraRing.era.toNat ≤ w.activeSinceEra) :
    dpwtSpineStep P ctx t blk = none := by
  unfold dpwtSpineStep
  have hfalse : verifyDpwtCheckpoint ctx t.state t.tipHash blk.cp = false := by
    unfold verifyDpwtCheckpoint
    simp only [hUseful, Bool.false_eq_true, ↓reduceIte]
    have haccFalse :
        acceptOnePass ctx.bondedWorkers ctx.wp.minBond t.state.eraRing.era.toNat
          blk.cp.minerPk blk.cp.eta = false := by
      unfold acceptOnePass
      cases heta : decide (blk.cp.eta = 0)
      · rfl
      · simp only [Bool.true_and, List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq, not_and]
        intro w hw hpk helig
        have hge := heph w hw hpk
        simp only [workerEligible, decide_eq_true_eq] at helig
        omega
    simp [haccFalse]
  simp [hfalse]

/-- **Constructive Weight-Registry & 1-Pass Binding (`dpwtSpineStep_weight_sound_or_collision`)**:
An accepted `dpwtSpineStep` against `weightTree` committed at `t.state.weightRegistryRoot` implies
either that `blk.cp.weight` is a genuine committed leaf (with `eta = 0`, era-gated pre-bonded
worker, and `σ`-bound `txRoot` on useful tickets) OR yields an explicit `WeightHashCollision`. -/
theorem dpwtSpineStep_weight_sound_or_collision {Pk : Type} [DecidableEq Pk] {regDepth : Nat}
    {P : SpineParams} {ctx : DpwtContext Pk regDepth}
    (weightTree : WeightTree regDepth)
    {t t' : ChainTip} {blk : DpwtSpineBlock Pk regDepth}
    (hroot : t.state.weightRegistryRoot = weightTree.root ctx.HWeightLeaf ctx.HWeightNode)
    (h : dpwtSpineStep P ctx t blk = some t') :
    (weightTree.get (fun i => (blk.cp.weightPath i).1) = blk.cp.weight ∧
      blk.cp.prevTip = t.tipHash ∧
      blk.cp.height = t.state.height.toNat + 1 ∧
      blk.cp.tileProofOk = true ∧
      blk.cp.weightAdmissible = true ∧
      (blk.cp.isIdle = false →
        blk.cp.eta = 0 ∧
        blk.cp.ticketVal < blk.cp.requiredTarget ∧
        blk.cp.txRoot = ctx.HSigma t.tipHash (t.state.height.toNat + 1)
          blk.cp.requiredTarget blk.cp.jobId blk.cp.payloadDigest blk.cp.minerPk ∧
        ∃ w ∈ ctx.bondedWorkers,
          w.pk = blk.cp.minerPk ∧
          w.activeSinceEra + 1 ≤ t.state.eraRing.era.toNat ∧
          ctx.wp.minBond ≤ w.bond))
    ∨ WeightHashCollision ctx.HWeightLeaf ctx.HWeightNode := by
  obtain ⟨hver, _, _, _, _⟩ := dpwtSpineStep_parts h
  unfold verifyDpwtCheckpoint at hver
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hver
  obtain ⟨⟨⟨⟨⟨⟨hprev, hheight⟩, hpath⟩, hworker⟩, ⟨_, htick⟩⟩, htile⟩, hadm⟩ := hver
  rw [hroot] at hpath
  rcases weight_merkle_sound_or_collision ctx.HWeightLeaf ctx.HWeightNode weightTree
      blk.cp.weight blk.cp.weightPath hpath with hmem | hcoll
  · refine Or.inl ⟨hmem, hprev, hheight, htile, hadm, ?_⟩
    intro hnotIdle
    simp only [hnotIdle, Bool.false_eq_true, ↓reduceIte] at hworker
    simp only [Bool.and_eq_true, acceptOnePass, workerEligible, decide_eq_true_eq,
      List.any_eq_true] at hworker
    obtain ⟨⟨heta, ⟨w, hw, hpk, hera, hbond⟩⟩, hsig⟩ := hworker
    exact ⟨heta, htick, hsig, w, hw, hpk, hera, hbond⟩
  · exact Or.inr hcoll

/-- Arbitrary off-spine custodian secret state (gates off-spine escrow payout ONLY, never spine consensus). -/
structure CustodianState where
  probeKeyDigest : Nat
  retired : Bool
  settled : Bool
  deriving DecidableEq, Repr

/-- Coupled consensus + off-spine custodian execution. -/
def runWithCustodian {Pk : Type} [DecidableEq Pk] {regDepth : Nat}
    (P : SpineParams) (ctx : DpwtContext Pk regDepth)
    (t : ChainTip) (blk : DpwtSpineBlock Pk regDepth) (cust : CustodianState) :
    Option ChainTip × Bool :=
  let next := dpwtSpineStep P ctx t blk
  (next, next.isSome && !cust.retired && cust.settled)

/-- **Committee-Free Separation (`dpwtSpineStep_committee_free`)**:
Consensus state progression (`NecessityState` and `cumWork`) is identical across all off-spine
custodian states, while custodian state strictly separates off-spine escrow settlement. -/
theorem dpwtSpineStep_committee_free {Pk : Type} [DecidableEq Pk] {regDepth : Nat}
    (P : SpineParams) (ctx : DpwtContext Pk regDepth)
    (t t' : ChainTip) (blk : DpwtSpineBlock Pk regDepth)
    (h : dpwtSpineStep P ctx t blk = some t') :
    (∀ c₁ c₂ : CustodianState,
      (runWithCustodian P ctx t blk c₁).1 = (runWithCustodian P ctx t blk c₂).1) ∧
    (∃ cLive cRetired : CustodianState,
      (runWithCustodian P ctx t blk cLive) = (some t', true) ∧
      (runWithCustodian P ctx t blk cRetired) = (some t', false)) := by
  refine ⟨fun _ _ => rfl, ⟨⟨1, false, true⟩, ⟨1, true, false⟩, ?_, ?_⟩⟩ <;>
    simp [runWithCustodian, h]

/-! ## 4. Multi-Block `runDpwtSpine` & Exact Cumulative-Work Telescoping -/

/-- Run a sequence of `DPWT`-backed spine blocks from `tip`. -/
def runDpwtSpine {Pk : Type} [DecidableEq Pk] {regDepth : Nat}
    (P : SpineParams) (ctx : DpwtContext Pk regDepth) :
    ChainTip → List (DpwtSpineBlock Pk regDepth) → Option ChainTip
  | t, [] => some t
  | t, b :: bs =>
    match dpwtSpineStep P ctx t b with
    | some t' => runDpwtSpine P ctx t' bs
    | none => none

/-- Sum of ASERT `checkpointWork` across a block list. -/
def totalCheckpointWork {Pk : Type} {regDepth : Nat} (wp : DpwtWorkParams) :
    List (DpwtSpineBlock Pk regDepth) → Nat
  | [] => 0
  | b :: bs =>
    checkpointWork wp b.cp.requiredTarget b.cp.isIdle b.cp.feeBurned + totalCheckpointWork wp bs

/-- **Height over a multi-block `DPWT` spine (`runDpwtSpine_height`)**. -/
theorem runDpwtSpine_height {Pk : Type} [DecidableEq Pk] {regDepth : Nat}
    (P : SpineParams) (ctx : DpwtContext Pk regDepth) :
    ∀ (t t' : ChainTip) (bs : List (DpwtSpineBlock Pk regDepth)),
      runDpwtSpine P ctx t bs = some t' →
      t'.state.height.toNat = t.state.height.toNat + bs.length
  | t, t', [], h => by
    simp only [runDpwtSpine, Option.some.injEq] at h
    subst h; simp
  | t, t', b :: bs, h => by
    simp only [runDpwtSpine] at h
    cases h1 : dpwtSpineStep P ctx t b with
    | none => rw [h1] at h; cases h
    | some t1 =>
      rw [h1] at h
      have hH1 := dpwtSpineStep_height h1
      have hRest := runDpwtSpine_height P ctx t1 t' bs h
      simp only [List.length_cons]
      omega

/-- **Exact cumulative-work telescoping over `runDpwtSpine` (`runDpwtSpine_cumWork`)**. -/
theorem runDpwtSpine_cumWork {Pk : Type} [DecidableEq Pk] {regDepth : Nat}
    (P : SpineParams) (ctx : DpwtContext Pk regDepth) :
    ∀ (t t' : ChainTip) (bs : List (DpwtSpineBlock Pk regDepth)),
      runDpwtSpine P ctx t bs = some t' →
      t'.state.cumWork.toNat = t.state.cumWork.toNat + totalCheckpointWork ctx.wp bs
  | t, t', [], h => by
    simp only [runDpwtSpine, Option.some.injEq] at h
    subst h; simp [totalCheckpointWork]
  | t, t', b :: bs, h => by
    simp only [runDpwtSpine] at h
    cases h1 : dpwtSpineStep P ctx t b with
    | none => rw [h1] at h; cases h
    | some t1 =>
      rw [h1] at h
      have hW1 := dpwtSpineStep_cumWork h1
      have hRest := runDpwtSpine_cumWork P ctx t1 t' bs h
      simp only [totalCheckpointWork]
      omega

/-! ## 5. Fork-Choice Order & Timestamp-Manipulation / Subblock-Count Resistance -/

/-- **ASERT difficulty-weighted fork choice (`prefersChain`)**:
Strictly prefers higher `NecessityState.cumWork` (never block/subblock count), breaking exact ties
by the smaller tip digest read as an unsigned little-endian integer (`Digest50.toNat`; byte 49 is
the most significant, `prefersChain_tie_is_little_endian`). Matches `dark-pouw::chain::prefers_chain`
and `panzk_zkvm::layerless_spine::prefers_fork`. -/
def prefersChain (cand cur : ChainTip) : Bool :=
  decide (cand.state.cumWork.toNat > cur.state.cumWork.toNat ∨
    (cand.state.cumWork.toNat = cur.state.cumWork.toNat ∧
      cand.tipHash.toNat < cur.tipHash.toNat))

/-- Naive raw block-count / height fork choice (contrasted against `prefersChain`). -/
def prefersByHeight (cand cur : ChainTip) : Bool :=
  decide (cand.state.height.toNat > cur.state.height.toNat)

theorem prefersChain_irrefl (a : ChainTip) : prefersChain a a = false := by
  unfold prefersChain
  simp

theorem prefersChain_asymm (a b : ChainTip) (h : prefersChain a b = true) :
    prefersChain b a = false := by
  unfold prefersChain at h ⊢
  simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢
  omega

theorem prefersChain_trans (a b c : ChainTip)
    (hab : prefersChain a b = true) (hbc : prefersChain b c = true) :
    prefersChain a c = true := by
  unfold prefersChain at hab hbc ⊢
  simp only [decide_eq_true_eq] at hab hbc ⊢
  omega

set_option exponentiation.threshold 512 in
/-- **The tie-break reads the tip digest little-endian (`prefersChain_tie_is_little_endian`).**
At equal `cumWork`, the tip whose 50 bytes are `01 00 .. 00` (the integer `1`) beats the tip
whose bytes are `00 .. 00 01` (the integer `2^392`), although byte 0 alone would order them the
other way. `panzk_zkvm::layerless_spine::prefers_fork` compares with `cmp_digest50` and its test
`fork_choice_ties_break_on_the_little_endian_digest` checks these two byte strings
(`panzk/docs/DRIFT_LEDGER.md`, S-1). -/
theorem prefersChain_tie_is_little_endian (s : NecessityState) :
    prefersChain ⟨s, Dsig.Digest50.ofLeBytes (1 :: List.replicate 49 0)⟩
      ⟨s, Dsig.Digest50.ofLeBytes (List.replicate 49 0 ++ [1])⟩ = true ∧
    prefersChain ⟨s, Dsig.Digest50.ofLeBytes (List.replicate 49 0 ++ [1])⟩
      ⟨s, Dsig.Digest50.ofLeBytes (1 :: List.replicate 49 0)⟩ = false := by
  have hlt : (Dsig.Digest50.ofLeBytes (1 :: List.replicate 49 0)).toNat <
      (Dsig.Digest50.ofLeBytes (List.replicate 49 0 ++ [1])).toNat := by decide
  refine ⟨?_, ?_⟩
  · unfold prefersChain
    exact decide_eq_true (Or.inr ⟨rfl, hlt⟩)
  · unfold prefersChain
    exact decide_eq_false fun h =>
      h.elim (fun h => Nat.lt_irrefl _ h) (fun h => Nat.lt_asymm hlt h.2)

theorem prefersChain_of_gt_cumWork (a b : ChainTip)
    (hgt : b.state.cumWork.toNat < a.state.cumWork.toNat) :
    prefersChain a b = true ∧ prefersChain b a = false := by
  have hab : prefersChain a b = true := by
    unfold prefersChain
    simp only [decide_eq_true_eq]
    exact Or.inl hgt
  exact ⟨hab, prefersChain_asymm a b hab⟩

/-- Upper bound on total ASERT work for any chain (useful or idle) whose blocks all run at
timestamp-accelerated targets `≥ baseTarget * 2^k`. -/
theorem totalCheckpointWork_timestamp_jump_bound {Pk : Type} {regDepth : Nat}
    (wp : DpwtWorkParams) (baseTarget k : Nat) (hb : 0 < baseTarget) :
    ∀ (bs : List (DpwtSpineBlock Pk regDepth)),
      (∀ b ∈ bs, baseTarget * 2 ^ k ≤ b.cp.requiredTarget) →
      2 ^ k * totalCheckpointWork wp bs ≤ bs.length * blockWork wp.workNum baseTarget
  | [], _ => by simp [totalCheckpointWork]
  | b :: rest, hall => by
    have hbTarget : baseTarget * 2 ^ k ≤ b.cp.requiredTarget := hall b List.mem_cons_self
    have hrest := totalCheckpointWork_timestamp_jump_bound wp baseTarget k hb rest
      (fun x hx => hall x (List.mem_cons_of_mem b hx))
    have hpos : 0 < baseTarget * 2 ^ k := Nat.mul_pos hb (Nat.two_pow_pos k)
    have hle1 : checkpointWork wp b.cp.requiredTarget b.cp.isIdle b.cp.feeBurned ≤
        blockWork wp.workNum b.cp.requiredTarget :=
      checkpointWork_le_blockWork wp b.cp.requiredTarget b.cp.isIdle b.cp.feeBurned
    have hle2 : blockWork wp.workNum b.cp.requiredTarget ≤
        blockWork wp.workNum (baseTarget * 2 ^ k) :=
      blockWork_antitone wp.workNum (baseTarget * 2 ^ k) b.cp.requiredTarget hpos hbTarget
    have hhead : 2 ^ k * checkpointWork wp b.cp.requiredTarget b.cp.isIdle b.cp.feeBurned ≤
        blockWork wp.workNum baseTarget :=
      Nat.le_trans (Nat.mul_le_mul_left (2 ^ k) (Nat.le_trans hle1 hle2))
        (asert_halflife_work_bound wp.workNum baseTarget k)
    simp only [totalCheckpointWork, List.length_cons, Nat.mul_add, Nat.succ_mul]
    omega

/-- An honest useful checkpoint: useful, at a target in `(0, baseTarget]`, and fully paid (its block
burned enough fee for the bonus to reach full work). -/
def HonestPaid {Pk : Type} {regDepth : Nat} (wp : DpwtWorkParams) (baseTarget : Nat)
    (b : DpwtSpineBlock Pk regDepth) : Prop :=
  b.cp.isIdle = false ∧ 0 < b.cp.requiredTarget ∧ b.cp.requiredTarget ≤ baseTarget ∧
    blockWork wp.workNum b.cp.requiredTarget -
        idleBlockWork wp.workNum b.cp.requiredTarget wp.idleGammaNum wp.idleGammaDen ≤
      b.cp.feeBurned * wp.workPerBurn

/-- Lower bound on total ASERT work for an honest, fully paid useful-work chain whose blocks all
run at targets `0 < requiredTarget ≤ baseTarget`. -/
theorem totalCheckpointWork_honest_lower_bound {Pk : Type} {regDepth : Nat}
    (wp : DpwtWorkParams) (baseTarget : Nat) :
    ∀ (hs : List (DpwtSpineBlock Pk regDepth)),
      (∀ b ∈ hs, HonestPaid wp baseTarget b) →
      hs.length * blockWork wp.workNum baseTarget ≤ totalCheckpointWork wp hs
  | [], _ => by simp [totalCheckpointWork]
  | b :: rest, hall => by
    obtain ⟨hNotIdle, hPos, hLe, hPaid⟩ := hall b List.mem_cons_self
    have hrest := totalCheckpointWork_honest_lower_bound wp baseTarget rest
      (fun x hx => hall x (List.mem_cons_of_mem b hx))
    have hhead : blockWork wp.workNum baseTarget ≤
        checkpointWork wp b.cp.requiredTarget b.cp.isIdle b.cp.feeBurned := by
      rw [hNotIdle, checkpointWork_paid_eq_blockWork wp b.cp.requiredTarget b.cp.feeBurned hPaid]
      exact blockWork_antitone wp.workNum b.cp.requiredTarget baseTarget hPos hLe
    simp only [totalCheckpointWork, List.length_cons, Nat.succ_mul]
    omega

/-- **Main Fork-Choice Theorem (`dpwt_fork_choice_rejects_timestamp_accelerated_fork`)**:
From any common ancestor `anc : ChainTip`, if an honest chain mines `h` fully paid useful blocks at
targets `≤ baseTarget` (`honTip`) and an attacker mines `m` blocks (useful or idle, paid or not) at
timestamp-accelerated
targets `≥ baseTarget * 2^k` (`attTip`), then whenever `m < h * 2^k` and
`0 < blockWork ctx.wp.workNum baseTarget`, `prefersChain` STRICTLY prefers `honTip` over `attTip`
(and rejects `attTip`), even when `m > h` (`attTip.state.height > honTip.state.height`). -/
theorem dpwt_fork_choice_rejects_timestamp_accelerated_fork {Pk : Type} [DecidableEq Pk]
    {regDepth : Nat}
    (P : SpineParams) (ctx : DpwtContext Pk regDepth)
    (anc honTip attTip : ChainTip)
    (honBlks attBlks : List (DpwtSpineBlock Pk regDepth))
    (baseTarget k : Nat)
    (hbPos : 0 < baseTarget)
    (hWorkPos : 0 < blockWork ctx.wp.workNum baseTarget)
    (hHonRun : runDpwtSpine P ctx anc honBlks = some honTip)
    (hAttRun : runDpwtSpine P ctx anc attBlks = some attTip)
    (hHonSpec : ∀ b ∈ honBlks, HonestPaid ctx.wp baseTarget b)
    (hAttSpec : ∀ b ∈ attBlks, baseTarget * 2 ^ k ≤ b.cp.requiredTarget)
    (hCount : attBlks.length < honBlks.length * 2 ^ k) :
    attTip.state.cumWork.toNat < honTip.state.cumWork.toNat ∧
      prefersChain honTip attTip = true ∧
      prefersChain attTip honTip = false := by
  have hHonWork := runDpwtSpine_cumWork P ctx anc honTip honBlks hHonRun
  have hAttWork := runDpwtSpine_cumWork P ctx anc attTip attBlks hAttRun
  have hHonLb := totalCheckpointWork_honest_lower_bound ctx.wp baseTarget honBlks hHonSpec
  have hAttUb := totalCheckpointWork_timestamp_jump_bound ctx.wp baseTarget k hbPos attBlks hAttSpec
  have hPowPos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hStrictMul :
      2 ^ k * totalCheckpointWork ctx.wp attBlks < 2 ^ k * totalCheckpointWork ctx.wp honBlks := by
    have h1 : attBlks.length * blockWork ctx.wp.workNum baseTarget <
        (honBlks.length * 2 ^ k) * blockWork ctx.wp.workNum baseTarget :=
      Nat.mul_lt_mul_of_pos_right hCount hWorkPos
    have h2 : (honBlks.length * 2 ^ k) * blockWork ctx.wp.workNum baseTarget =
        2 ^ k * (honBlks.length * blockWork ctx.wp.workNum baseTarget) := by
      rw [Nat.mul_right_comm, Nat.mul_comm]
    have h3 : 2 ^ k * (honBlks.length * blockWork ctx.wp.workNum baseTarget) ≤
        2 ^ k * totalCheckpointWork ctx.wp honBlks :=
      Nat.mul_le_mul_left (2 ^ k) hHonLb
    exact Nat.lt_of_le_of_lt hAttUb (Nat.lt_of_lt_of_le (h2 ▸ h1) h3)
  have hTotalLt : totalCheckpointWork ctx.wp attBlks < totalCheckpointWork ctx.wp honBlks :=
    Nat.lt_of_mul_lt_mul_left hStrictMul
  have hCumLt : attTip.state.cumWork.toNat < honTip.state.cumWork.toNat := by
    rw [hAttWork, hHonWork]; omega
  obtain ⟨hPref, hRej⟩ := prefersChain_of_gt_cumWork honTip attTip hCumLt
  exact ⟨hCumLt, hPref, hRej⟩

/-- Upper bound on an idle-only audit chain at targets `≥ baseTarget`. -/
theorem totalCheckpointWork_idle_upper_bound {Pk : Type} {regDepth : Nat}
    (wp : DpwtWorkParams) (baseTarget : Nat) (hb : 0 < baseTarget) :
    ∀ (bs : List (DpwtSpineBlock Pk regDepth)),
      (∀ b ∈ bs, b.cp.isIdle = true ∧ baseTarget ≤ b.cp.requiredTarget) →
      totalCheckpointWork wp bs ≤
        bs.length * idleBlockWork wp.workNum baseTarget wp.idleGammaNum wp.idleGammaDen
  | [], _ => by simp [totalCheckpointWork]
  | b :: rest, hall => by
    obtain ⟨hIdle, hGe⟩ := hall b List.mem_cons_self
    have hrest := totalCheckpointWork_idle_upper_bound wp baseTarget hb rest
      (fun x hx => hall x (List.mem_cons_of_mem b hx))
    have hanti : blockWork wp.workNum b.cp.requiredTarget ≤ blockWork wp.workNum baseTarget :=
      blockWork_antitone wp.workNum baseTarget b.cp.requiredTarget hb hGe
    have hhead : checkpointWork wp b.cp.requiredTarget b.cp.isIdle b.cp.feeBurned ≤
        idleBlockWork wp.workNum baseTarget wp.idleGammaNum wp.idleGammaDen := by
      simp only [checkpointWork, hIdle, ↓reduceIte, Nat.add_zero, idleBlockWork]
      exact Nat.div_le_div_right (Nat.mul_le_mul_right wp.idleGammaNum hanti)
    simp only [totalCheckpointWork, List.length_cons, Nat.succ_mul]
    omega

/-- **Idle-Only Fork Strictly Dominated (`dpwt_fork_choice_dominates_idle_chain`)**:
From any common ancestor, an honest, fully paid useful-work chain of length `L ≥ 1` strictly beats an
idle-only audit fork of equal length `L` at target `≥ baseTarget`. -/
theorem dpwt_fork_choice_dominates_idle_chain {Pk : Type} [DecidableEq Pk] {regDepth : Nat}
    (P : SpineParams) (ctx : DpwtContext Pk regDepth)
    (anc honTip idleTip : ChainTip)
    (honBlks idleBlks : List (DpwtSpineBlock Pk regDepth))
    (baseTarget : Nat)
    (hbPos : 0 < baseTarget)
    (hWorkGe : ctx.wp.idleGammaDen ≤ blockWork ctx.wp.workNum baseTarget)
    (hLenPos : 0 < honBlks.length)
    (hLenEq : idleBlks.length = honBlks.length)
    (hHonRun : runDpwtSpine P ctx anc honBlks = some honTip)
    (hIdleRun : runDpwtSpine P ctx anc idleBlks = some idleTip)
    (hHonSpec : ∀ b ∈ honBlks, HonestPaid ctx.wp baseTarget b)
    (hIdleSpec : ∀ b ∈ idleBlks, b.cp.isIdle = true ∧ baseTarget ≤ b.cp.requiredTarget) :
    idleTip.state.cumWork.toNat < honTip.state.cumWork.toNat ∧
      prefersChain honTip idleTip = true ∧
      prefersChain idleTip honTip = false := by
  have hHonWork := runDpwtSpine_cumWork P ctx anc honTip honBlks hHonRun
  have hIdleWork := runDpwtSpine_cumWork P ctx anc idleTip idleBlks hIdleRun
  have hHonLb := totalCheckpointWork_honest_lower_bound ctx.wp baseTarget honBlks hHonSpec
  have hIdleUb := totalCheckpointWork_idle_upper_bound ctx.wp baseTarget hbPos idleBlks hIdleSpec
  have hStrict : idleBlockWork ctx.wp.workNum baseTarget ctx.wp.idleGammaNum ctx.wp.idleGammaDen <
      blockWork ctx.wp.workNum baseTarget :=
    idleBlockWork_lt_blockWork ctx.wp.workNum baseTarget ctx.wp.idleGammaNum ctx.wp.idleGammaDen
      ctx.wp.hGammaLt hWorkGe
  have hTotalLt : totalCheckpointWork ctx.wp idleBlks < totalCheckpointWork ctx.wp honBlks := by
    rw [hLenEq] at hIdleUb
    have hmul := Nat.mul_lt_mul_of_pos_left hStrict hLenPos
    exact Nat.lt_of_le_of_lt hIdleUb (Nat.lt_of_lt_of_le hmul hHonLb)
  have hCumLt : idleTip.state.cumWork.toNat < honTip.state.cumWork.toNat := by
    rw [hIdleWork, hHonWork]; omega
  obtain ⟨hPref, hRej⟩ := prefersChain_of_gt_cumWork honTip idleTip hCumLt
  exact ⟨hCumLt, hPref, hRej⟩

/-! ## 6. Concrete Executable Negative-Control Tooth -/

private def tagDigest (b : UInt8) : Digest50 :=
  BitVec.ofNat 400 b.toNat

private def toyWorkParams : DpwtWorkParams where
  workNum := workNumerator
  idleGammaNum := 1
  idleGammaDen := 2
  minBond := 100
  workPerBurn := 1
  hGammaPos := by decide
  hGammaLt := by decide

private def toyWeight : WeightRec := ⟨tagDigest 7, 256, 128⟩

private def toySpineParams : SpineParams where
  HLeaf := fun _ => tagDigest 0
  HNode := fun a _ => a
  depth := 4
  MAX := 2 ^ 32
  tctAppend := fun r _ => r
  verifyTurn := fun _ _ _ => true
  target := 10
  bucketWeight := fun _ => 1
  bucketFactor := fun _ => 100
  den := 800
  eraLen := 16
  eraWindow := 8

private def toyCtx : DpwtContext Nat 0 where
  wp := toyWorkParams
  HWeightLeaf := fun w => w.root
  HWeightNode := fun a _ => a
  HSigma := fun prev _ _ _ _ _ => prev
  bondedWorkers := [⟨1, 0, 200⟩]

private def toyGenesis : ChainTip where
  state :=
    { tctRoot := tagDigest 0
      nftRoot := tagDigest 0
      nftNextFree := 1
      eraRing := ⟨1, [(tagDigest 0, 0)]⟩
      feeExcess := 0
      height := 0
      cumWork := 0#128
      weightRegistryRoot := tagDigest 7 }
  tipHash := tagDigest 1

private def mkToyBlock (prev next : Digest50) (h target : Nat) : DpwtSpineBlock Nat 0 where
  spine :=
    { turns := []
      nftRuns := []
      postNftRoot := tagDigest 0
      work := idleBlockWork workNumerator target 1 2 }
  cp :=
    { prevTip := prev
      height := h
      requiredTarget := target
      claimedTarget := target
      eta := 0
      txRoot := prev
      jobId := h
      payloadDigest := tagDigest 3
      minerPk := 1
      isIdle := false
      feeBurned := 0
      weight := toyWeight
      weightPath := Fin.elim0
      ticketVal := 0
      tileProofOk := true
      weightAdmissible := true
      blockTip := next }

private def toyHonestBlocks : List (DpwtSpineBlock Nat 0) :=
  [mkToyBlock (tagDigest 1) (tagDigest 10) 1 (2 ^ 52)]

private def toyAttackBlocks : List (DpwtSpineBlock Nat 0) :=
  let tAtt := 2 ^ 52 * 2 ^ 3
  [ mkToyBlock (tagDigest 1) (tagDigest 21) 1 tAtt,
    mkToyBlock (tagDigest 21) (tagDigest 22) 2 tAtt,
    mkToyBlock (tagDigest 22) (tagDigest 23) 3 tAtt,
    mkToyBlock (tagDigest 23) (tagDigest 24) 4 tAtt,
    mkToyBlock (tagDigest 24) (tagDigest 25) 5 tAtt,
    mkToyBlock (tagDigest 25) (tagDigest 26) 6 tAtt,
    mkToyBlock (tagDigest 26) (tagDigest 27) 7 tAtt ]

/-- Fork-choice verdict between two run results: the first strictly preferred. -/
private def forkVerdict : Option ChainTip → Option ChainTip → Bool
  | some h, some a => decide (prefersChain h a = true ∧ prefersChain a h = false)
  | _, _ => false

/-- **Negative-Control Tooth (`tooth_height_fooled_but_cumWork_rejects_timestamp_fork`)**:
Running `runDpwtSpine` from `toyGenesis` (blocks without turns, so they burn no fee and every
useful ticket earns the idle work `γ·W`):
- 1 honest useful block at `target = 2^52` yields `honTip` with `height = 1`;
- 7 timestamp-accelerated blocks (`+3` ASERT halflives, `8×` easier target `2^55`) yield `attTip`
  with `height = 7`;
- Raw block-count fork choice `prefersByHeight` WRONGLY prefers the attacker (`7 > 1`), whereas
  difficulty-weighted `prefersChain` on `NecessityState.cumWork` STRICTLY prefers `honTip` and
  rejects `attTip`. -/
theorem tooth_height_fooled_but_cumWork_rejects_timestamp_fork :
    ∃ honTip attTip,
      runDpwtSpine toySpineParams toyCtx toyGenesis toyHonestBlocks = some honTip ∧
      runDpwtSpine toySpineParams toyCtx toyGenesis toyAttackBlocks = some attTip ∧
      honTip.state.height.toNat = 1 ∧
      attTip.state.height.toNat = 7 ∧
      prefersByHeight attTip honTip = true ∧
      prefersChain honTip attTip = true ∧
      prefersChain attTip honTip = false := by
  have hHon : (runDpwtSpine toySpineParams toyCtx toyGenesis toyHonestBlocks).isSome = true := by
    decide +kernel
  have hAtt : (runDpwtSpine toySpineParams toyCtx toyGenesis toyAttackBlocks).isSome = true := by
    decide +kernel
  cases hH : runDpwtSpine toySpineParams toyCtx toyGenesis toyHonestBlocks with
  | none => rw [hH] at hHon; cases hHon
  | some honTip =>
    cases hA : runDpwtSpine toySpineParams toyCtx toyGenesis toyAttackBlocks with
    | none => rw [hA] at hAtt; cases hAtt
    | some attTip =>
      have hHgt := runDpwtSpine_height toySpineParams toyCtx toyGenesis honTip toyHonestBlocks hH
      have hAgt := runDpwtSpine_height toySpineParams toyCtx toyGenesis attTip toyAttackBlocks hA
      have hH1 : honTip.state.height.toNat = 1 := by
        simpa [toyGenesis, toyHonestBlocks] using hHgt
      have hA7 : attTip.state.height.toNat = 7 := by
        simpa [toyGenesis, toyAttackBlocks] using hAgt
      have hByH : prefersByHeight attTip honTip = true := by
        unfold prefersByHeight
        rw [hH1, hA7]
        decide
      have hv : forkVerdict (runDpwtSpine toySpineParams toyCtx toyGenesis toyHonestBlocks)
          (runDpwtSpine toySpineParams toyCtx toyGenesis toyAttackBlocks) = true := by
        decide +kernel
      rw [hH, hA] at hv
      have hpref := of_decide_eq_true hv
      exact ⟨honTip, attTip, rfl, rfl, hH1, hA7, hByH, hpref.1, hpref.2⟩

/-! ## 7. Axiom Audit -/

#assert_std_axioms weight_merkle_sound_or_collision

#assert_std_axioms dpwtSpineStep_cumWork_strict_mono

#assert_std_axioms dpwtSpineStep_weight_sound_or_collision

#assert_std_axioms ephemeral_miner_rejected_by_dpwtSpineStep

#assert_std_axioms dpwtSpineStep_committee_free

#assert_std_axioms dpwt_fork_choice_rejects_timestamp_accelerated_fork

#assert_std_axioms dpwt_fork_choice_dominates_idle_chain

#assert_std_axioms self_dealing_inference_no_cheaper_than_idle_pow

#assert_std_axioms uncapped_bonus_lets_self_dealing_undercut_idle

#assert_std_axioms tooth_height_fooled_but_cumWork_rejects_timestamp_fork

#assert_std_axioms prefersChain_tie_is_little_endian

#assert_std_axioms mortalBatchOk_touches

#assert_std_axioms spineStep_mortalRing_ascending

end PanZk.Layerless.DpwtForkChoice
