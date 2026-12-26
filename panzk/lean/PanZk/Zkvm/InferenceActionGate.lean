-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredShown
import PanZk.Zkvm.FractalSolanaSquared
import PanZk.Zkvm.InferenceGateModel
import Dsig.Tooth

/-!
# A SolanaSquared account that releases funds on verified inference, in two gears

The gate is a `VkAccount`: its key's circuit admits exactly the steps of the machine that the EVM gate
`Dreggference.Evm.Erc8551ActionGate` is proved to run (`InferenceGateModel`), and its balances are the
kernel's (`GateMove`). The claim is ERC-8551's: model, input, output, policy, and a context that names gate
and action.

**Gear A, a proof.** The leg that settles an action proves, by recursion inside the key's circuit, that the
model of the action's epoch gives this output on the snapshotted input. No bond and no window: the release is in
the same kernel action (`gearA_release`). An action made of legs alone consults no evidence about sBPF at all
(`legs_run_no_program`). By the draft's definition its class is `WrappedValidityProof`, because its soundness rests on
a zkVM and a recursion; `ValidityProof` names a circuit checked with neither in between.

**Gear B, a bond.** An operator signs a verdict and commits to the state after every layer.

* `first_false_layer`: a trace that starts at the input and ends at another output than the model's has a layer that is
  entered right and left wrong, so anyone with the weights can compute the true next state there;
* `one_step_convicts`, `honest_never_convicted`: one step proof refutes a false claim, and none refutes a true one;
* `matured_claim_true`: a claim that outlived a window in which a refutation that exists would have been posted is true;
* `cap_deters`: releasing before the window is over is a bet covered by the bond: with
  `VaR ≤ pAudit · burn`, cheating does not pay, even for a cheater who collects its own bounty.

**What gear B does not do.** Nine tenths of a slashed bond are burned, so a release on a verdict that is refuted later
leaves the vault short (`tooth_slash_does_not_refill_the_vault`): a bond deters, it does not insure. The gate therefore
settles on a matured claim, up to the epoch's `cap`, and an unmatured verdict only stops or diverts an action.

**The payee.** The kernel balances an action, but a leg speaks only of its own account: a gate whose circuit ignores the
transaction can have its release collected by whoever assembles the action (`tooth_leg_names_no_payee`). `GateMove`
requires that the transaction pays the action's recipient (`Gate.pays`).
-/

namespace PanZk.Zkvm.InferenceActionGate
open PanZk.Bushel (DeltaVec AssetDelta)
open PanZk.Zkvm.SolanaSquared
set_option autoImplicit false

/-! ## The claim and the gate's circuit -/

/-- ERC-8551's `InferenceClaim`. -/
structure InferenceClaim where
  modelCommitment : Nat
  inputCommitment : Nat
  outputCommitment : Nat
  policyCommitment : Nat
  context : Nat
  deriving DecidableEq, Repr

/-- `AssuranceClass` codes of the two gears. -/
def wrappedValidityProof : Nat := 2
def optimistic : Nat := 3

/-- What a gate's circuit is built over. -/
structure Gate where
  timing : InferenceGate.Timing
  asset : Asset
  /-- The commitment of the gate's state. -/
  commit : InferenceGate.View → Digest
  /-- The single-use context of an action. -/
  context : Key → Nat → Nat
  /-- The commitment of the verdict that releases at once. -/
  clean : Nat
  /-- `evaluates model policy input output`: the committed model gives this output on this input under this policy. -/
  evaluates : Nat → Nat → Nat → Nat → Prop
  /-- `matured slot claim`: a bonded assertion of the claim outlived its window by `slot`, unrefuted. -/
  matured : Nat → InferenceClaim → Prop
  /-- `pays key tx recipient amount`: the transaction moves the amount from the account at `key` to the recipient. -/
  pays : Key → Digest → Nat → Nat → Prop

/-- The claim action `id` waits for. -/
def claimOf (G : Gate) (k : Key) (s : InferenceGate.View) (id output : Nat) : InferenceClaim :=
  ⟨(s.config (s.action id).epoch).model, (s.action id).input, output, (s.config (s.action id).epoch).policy, G.context k id⟩

/-- Why a claim stands, with its class. -/
inductive Ground (G : Gate) (slot amount cap : Nat) (c : InferenceClaim) : Nat → Prop where
  /-- Gear A. -/
  | proof (h : G.evaluates c.modelCommitment c.policyCommitment c.inputCommitment c.outputCommitment) :
      Ground G slot amount cap c wrappedValidityProof
  /-- Gear B: only up to the epoch's cap. -/
  | bond (h : G.matured slot c) (covered : amount ≤ cap) : Ground G slot amount cap c optimistic

/-- A pending action settled in a step was settled by a claim of its own epoch, in a class that epoch accepts; and
released at once only on the clean verdict. -/
def SettledByClaim (G : Gate) (k : Key) (slot : Nat) (s t : InferenceGate.View) : Prop :=
  ∀ id, (s.action id).status = 1 → (t.action id).status = 2 → ∃ output cls,
    Ground G slot (s.action id).amount (s.config (s.action id).epoch).cap (claimOf G k s id output) cls ∧ cls ≠ 0 ∧
    (s.config (s.action id).epoch).mask / 2 ^ cls % 2 = 1 ∧ ((t.action id).released = 1 → output = G.clean)

/-- **What the gate's circuit admits**: one step of the gate machine between the committed states, settling by claims
only; the balances fall by exactly what the step pays; and what it pays, the transaction gives to the
action's recipient. -/
def GateMove (G : Gate) (st : LegStatement) : Prop :=
  ∃ s t bal paid, G.commit s = st.before ∧ G.commit t = st.after ∧ InferenceGate.Inv s ∧
    InferenceGate.Step G.timing st.slot bal s t paid ∧ SettledByClaim G st.key st.slot s t ∧
    DeltaVec.net st.deltas G.asset = -(paid : Int) ∧ (∀ a, a ≠ G.asset → DeltaVec.net st.deltas a = 0) ∧
    (paid ≠ 0 → ∃ id, (s.action id).released = 0 ∧ (t.action id).released = 1 ∧ paid = (s.action id).amount ∧
      G.pays st.key st.tx (s.action id).recipient paid)

variable {P : Type}

/-- The key's proofs are true: what the soundness of its circuit gives. As a floor, it binds every later key too. -/
def GateKey (be : Backend P) (G : Gate) (vk : Digest) : Prop := ∀ st p, be.leg vk st p = true → GateMove G st

/-! ## Gear A -/

/-- The statements carry the account's commitment from `a` to `b`, each starting where the one before it ended. -/
def Linked : Digest → List LegStatement → Digest → Prop
  | a, [], b => a = b
  | a, st :: sts, b => st.before = a ∧ Linked st.after sts b

/-- Every leg between two values of an account was a gate move, the moves lead from the one commitment to the other, and
the balance fell by what they paid. -/
theorem moves_of_updated {be : Backend P} {G : Gate} {tx : Digest} {slot : Nat} {k : Key} {v w : VkAccount}
    (u : Updated be tx slot k v w) (hk : GateKey be G v.vk) :
    ∃ sts : List LegStatement, Linked v.commitment sts w.commitment ∧
      (∀ st ∈ sts, GateMove G st ∧ st.tx = tx ∧ st.slot = slot ∧ st.key = k) ∧
      ∀ a, net w.port a = net v.port a + (sts.map fun st => DeltaVec.net st.deltas a).sum := by
  induction u with
  | same v => exact ⟨[], rfl, fun _ h => (List.not_mem_nil h).elim, fun a => by simp⟩
  | @leg v w g key ok rest ih =>
    obtain ⟨sts, h0, h1, h2⟩ := ih hk
    refine ⟨v.states tx slot g :: sts, ⟨rfl, h0⟩, fun st h => ?_, fun a => ?_⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨hk _ _ ok, rfl, rfl, key⟩
      · exact h1 st h
    · rw [h2 a]
      simp only [VkAccount.after, net_adjust, net_ofDeltas, List.map_cons, List.sum_cons, VkAccount.states]; omega

theorem exists_neg : ∀ (l : List Int), l.sum < 0 → ∃ x ∈ l, x < 0
  | [], h => absurd h (by decide)
  | x :: l, h => by
    by_cases q : x < 0
    · exact ⟨x, List.mem_cons_self, q⟩
    · obtain ⟨y, hy, hn⟩ := exists_neg l (by simp only [List.sum_cons] at h; omega)
      exact ⟨y, List.mem_cons_of_mem _ hy, hn⟩

/-- Replay just this account in execution order. Every later nonce and pre-commitment is
computed from the legs before it, including their skips. -/
def accountStatements (tx : Digest) (slot : Nat) (k : Key) : VkAccount → List (Leg P) → List LegStatement
  | _, [] => []
  | v, x :: xs =>
    if x.key = k then v.states tx slot x :: accountStatements tx slot k (v.after x) xs
    else accountStatements tx slot k v xs

/-- What the verifier was shown for an actual leg, including the proof carried by that leg. -/
structure AcceptedLeg (be : Backend P) (tx : Digest) (slot : Nat) (k : Key) (vk : Digest)
    (legs : List (Leg P)) (st : LegStatement) : Prop where
  transaction : st.tx = tx
  time : st.slot = slot
  account : st.key = k
  checked : ∃ x ∈ legs, ∃ u : VkAccount, x.key = k ∧ u.vk = vk ∧ st = u.states tx slot x ∧ be.leg vk st x.proof = true

private theorem AcceptedLeg.cons {be : Backend P} {tx : Digest} {slot : Nat} {k : Key} {vk : Digest}
    {xs : List (Leg P)} {st : LegStatement} (h : AcceptedLeg be tx slot k vk xs st) (y : Leg P) :
    AcceptedLeg be tx slot k vk (y :: xs) st := by
  obtain ⟨x, m, rest⟩ := h.checked
  exact ⟨h.transaction, h.time, h.account, x, List.mem_cons_of_mem _ m, rest⟩

/-- The per-account replay agrees with the kernel even with interleaved updates of other keys. -/
theorem statements_of_legs {cfg : Config} {be : Backend P} {tx : Digest} {slot : Nat} {k : Key} :
    ∀ (xs : List (Leg P)) {l l' : Ledger} {v w : VkAccount},
    legAllCfg cfg be tx slot l xs = some l' → get k l = some (.vk v) → get k l' = some (.vk w) →
    let sts := accountStatements tx slot k v xs
    Linked v.commitment sts w.commitment ∧ (∀ st ∈ sts, AcceptedLeg be tx slot k v.vk xs st) ∧
      ∀ a, net w.port a = net v.port a + (sts.map fun st => DeltaVec.net st.deltas a).sum
  | [], l, l', v, w, h, g, g' => by
    simp only [legAllCfg, Option.some.injEq] at h
    subst h
    obtain rfl := Account.vk.inj (Option.some.inj (g.symm.trans g'))
    exact ⟨rfl, fun _ m => (List.not_mem_nil m).elim, fun _ => by simp [accountStatements]⟩
  | x :: xs, l, l', v, w, h, g, g' => by
    simp only [legAllCfg] at h
    split at h
    · cases h
    rename_i l₁ one
    obtain ⟨u, gu, ok, _, rfl⟩ := legCfg_some one
    by_cases key : x.key = k
    · subst key
      obtain rfl := Account.vk.inj (Option.some.inj (gu.symm.trans g))
      obtain ⟨linked, each, balance⟩ := statements_of_legs xs h (by rw [get_put, ite_eq_left rfl]) g'
      simp only [accountStatements, ite_true]
      refine ⟨⟨rfl, linked⟩, fun st m => ?_, fun a => ?_⟩
      · rcases List.mem_cons.mp m with rfl | m
        · exact ⟨rfl, rfl, rfl, x, List.mem_cons_self, u, rfl, rfl, rfl, ok⟩
        · exact (each st m).cons x
      · rw [balance a]
        simp only [VkAccount.after, net_adjust, net_ofDeltas, List.map_cons, List.sum_cons, VkAccount.states]
        omega
    · obtain ⟨linked, each, balance⟩ := statements_of_legs xs h (by rw [get_put, ite_eq_right key]; exact g) g'
      simp only [accountStatements, ite_eq_right key]
      exact ⟨linked, fun st m => (each st m).cons x, balance⟩

/-- The full, accepted sequence at this key, with one strictly negative member selected. -/
structure ExecutedDebit (be : Backend P) (e : Exec P) (slot : Nat) (k : Key) (v w : VkAccount)
    (asset : Asset) (move : LegStatement → Prop) (sts : List LegStatement) (st : LegStatement) : Prop where
  replay : sts = accountStatements e.tx slot k v e.legs
  linked : Linked v.commitment sts w.commitment
  each : ∀ q ∈ sts, AcceptedLeg be e.tx slot k v.vk e.legs q ∧ move q
  balance : ∀ a, net w.port a = net v.port a + (sts.map fun q => DeltaVec.net q.deltas a).sum
  member : st ∈ sts
  negative : DeltaVec.net st.deltas asset < 0

theorem executed_debit {cfg : Config} {be : Backend P} {s s' : L2State} {act : Action P}
    (h : apply cfg be s act = some s') {k : Key} {v w : VkAccount} (g : get k s.accounts = some (.vk v))
    (g' : get k s'.accounts = some (.vk w)) {move : LegStatement → Prop}
    (hk : ∀ st p, be.leg v.vk st p = true → move st) {asset : Asset} (less : net w.port asset < net v.port asset) :
    ∃ e, act = .exec e ∧ ∃ sts st, ExecutedDebit be e s.slot k v w asset move sts st := by
  obtain ⟨w', gw, -, how⟩ := vkAccount_needs_its_key h g
  obtain rfl := Account.vk.inj (Option.some.inj (gw.symm.trans g'))
  rcases how with rfl | ⟨e, rfl, -⟩ | ⟨vk, _, auth, p, rfl, up⟩ | ⟨d, -, -, rfl⟩
  · exact absurd less (Int.lt_irrefl _)
  · obtain ⟨_, _, l, written, l', ew, el, _, _, rfl⟩ := clear_some (exec_clears h).2
    obtain ⟨linked, each, balance⟩ := statements_of_legs _ el (writeAll_vk _ ew g) g'
    let sts := accountStatements e.tx s.slot k v e.legs
    obtain ⟨x, hx, hn⟩ := exists_neg _ (show (sts.map fun st => DeltaVec.net st.deltas asset).sum < 0 by
      have := balance asset; unfold sts; omega)
    obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hx
    refine ⟨e, rfl, sts, st, rfl, linked, fun q m => ?_, balance, hst, hn⟩
    obtain ⟨y, _, _, _, _, _, ok⟩ := (each q m).checked
    exact ⟨each q m, hk _ y.proof ok⟩
  · rw [up.after] at less; exact absurd less (Int.lt_irrefl _)
  · simp only [net_bump] at less; split at less <;> omega

/-- Linking alone misses a substituted delta. Even an always-accepting verifier cannot supply
the altered statement from the original execution's single leg. -/
#tooth tooth_linked_delta_substitution :
    ∀ (be : Backend P) (v : VkAccount) (x : Leg P) (tx : Digest) (slot : Nat) (ds : DeltaVec),
    ds ≠ x.deltas →
    let altered := { v.states tx slot x with deltas := ds }
    Linked v.commitment [altered] (v.after x).commitment ∧
      ¬ AcceptedLeg be tx slot x.key v.vk [x] altered := by
  intro be v x tx slot ds changed
  refine ⟨⟨rfl, rfl⟩, fun accepted => ?_⟩
  obtain ⟨y, mem, u, _, _, eq, _⟩ := accepted.checked
  obtain rfl := List.mem_singleton.mp mem
  exact changed (congrArg LegStatement.deltas eq)

/-- **A release has a claim behind it, in the action that makes it.** If any kernel action lowers the gate account's
balance, it was an execution, and among the updates that led from the account's commitment before to the one after
(`Linked`), one, between the gate states `gs` and `gt`, closed an unpaid action `id`: the balance fell by its amount in
that update, and the transaction pays its recipient that amount. If `id` was still pending, then in that same action, with no window, a claim about its own epoch's model
and policy, its snapshotted input and the clean output stands on an accepted ground: the model's evaluation, proved by
recursion in the leg (gear A), or a matured bond that covers the amount (gear B). If it was not pending, its review was
over. A user's key, a Solana program, another leg or a proposer has no other way to the balance. -/
theorem gearA_release {cfg : Config} {be : Backend P} {G : Gate} {s s' : L2State} {act : Action P}
    (h : apply cfg be s act = some s') {k : Key} {v w : VkAccount} (g : get k s.accounts = some (.vk v))
    (g' : get k s'.accounts = some (.vk w)) (hk : GateKey (be.shown cfg s act) G v.vk) (less : net w.port G.asset < net v.port G.asset) :
    ∃ e, act = .exec e ∧ ∃ (sts : List LegStatement) (st : LegStatement) (gs gt : InferenceGate.View) (id : Nat),
      ExecutedDebit (be.shown cfg s act) e s.slot k v w G.asset (GateMove G) sts st ∧
      G.commit gs = st.before ∧ G.commit gt = st.after ∧
      (∃ bal, InferenceGate.Step G.timing s.slot bal gs gt (gs.action id).amount ∧ SettledByClaim G k s.slot gs gt) ∧
      DeltaVec.net st.deltas G.asset = -((gs.action id).amount : Int) ∧ (gs.action id).released = 0 ∧ (gt.action id).released = 1 ∧
      G.pays k e.tx (gs.action id).recipient (gs.action id).amount ∧
      ((gs.action id).status = 1 → ∃ cls, Ground G s.slot (gs.action id).amount (gs.config (gs.action id).epoch).cap
        (claimOf G k gs id G.clean) cls ∧ cls ≠ 0 ∧ (gs.config (gs.action id).epoch).mask / 2 ^ cls % 2 = 1 ∧
        s.slot ≤ (gs.action id).deadline) ∧
      ((gs.action id).status ≠ 1 → (gs.action id).unlockAt ≠ 0 ∧ (gs.action id).unlockAt ≤ s.slot) := by
  obtain ⟨e, he, sts, st, debit⟩ := executed_debit (apply_shown.trans h) g g' (move := GateMove G) hk less
  obtain ⟨accepted, gs, gt, bal, paid, c0, c1, inv, step, byClaim, hd, -, pay⟩ := debit.each st debit.member
  have hn := debit.negative
  have ne : paid ≠ 0 := by omega
  obtain ⟨id, r0, r1, amount, pays⟩ := pay ne
  rw [accepted.transaction, accepted.account, amount] at pays
  have hd : DeltaVec.net st.deltas G.asset = -((gs.action id).amount : Int) := by rw [hd, amount]
  clear pay
  rw [accepted.time] at step byClaim
  rw [accepted.account] at byClaim
  refine ⟨e, he, sts, st, gs, gt, id, debit, c0, c1, ⟨bal, by rw [← amount]; exact step, byClaim⟩,
    hd, r0, r1, pays, ?_⟩
  have other : ∀ (j : Nat) (x : InferenceGate.Action), InferenceGate.set gs.action j x id = gt.action id →
      gt.action = InferenceGate.set gs.action j x → id = j := by
    intro j x _ e
    apply Classical.byContradiction; intro ne
    rw [e, InferenceGate.set_ne _ _ ne, r0] at r1; cases r1
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · -- a pending action that is released in one step was settled clean
    have q : (gt.action id).status = 2 ∧ s.slot ≤ (gs.action id).deadline := by
      cases step with
      | settlePaid j _ hi => obtain rfl := other j _ rfl rfl; exact ⟨by simp, hi⟩
      | release j hl _ _ _ _ => obtain rfl := other j _ rfl rfl; exact absurd (inv.pending _ hp).1 hl
      | queue _ _ _ _ _ _ => exact absurd rfl ne
      | settleLocked _ _ _ => exact absurd rfl ne
      | fallback _ _ _ => exact absurd rfl ne
      | cancel _ _ _ _ _ => exact absurd rfl ne
      | propose _ _ _ _ _ => exact absurd rfl ne
      | apply _ _ _ => exact absurd rfl ne
    obtain ⟨output, cls, ground, z0, mask, cl⟩ := byClaim id hp q.1
    obtain rfl := cl r1
    exact ⟨cls, ground, z0, mask, q.2⟩
  · cases step with
    | settlePaid j hj _ => obtain rfl := other j _ rfl rfl; exact absurd hj hp
    | release j hl ho _ _ _ => obtain rfl := other j _ rfl rfl; exact ⟨hl, ho⟩
    | queue _ _ _ _ _ _ => exact absurd rfl ne
    | settleLocked _ _ _ => exact absurd rfl ne
    | fallback _ _ _ => exact absurd rfl ne
    | cancel _ _ _ _ _ => exact absurd rfl ne
    | propose _ _ _ _ _ => exact absurd rfl ne
    | apply _ _ _ => exact absurd rfl ne

theorem legAllCfg_congr {cfg : Config} {be be' : Backend P} (hl : be'.leg = be.leg) (tx : Digest) (slot : Nat) :
    ∀ (gs : List (Leg P)) (l : Ledger), legAllCfg cfg be' tx slot l gs = legAllCfg cfg be tx slot l gs
  | [], _ => rfl
  | g :: gs, l => by
    have : legCfg cfg be' tx slot l g = legCfg cfg be tx slot l g := by unfold legCfg; rw [hl]
    simp only [legAllCfg, this]
    split
    · rfl
    · exact legAllCfg_congr hl tx slot gs _

/-- **An action of legs alone runs no sBPF.** Its acceptance does not depend on what the verifiers of program runs
accept: no instruction of the VM is executed or proved for it. -/
theorem legs_run_no_program {cfg : Config} {be be' : Backend P} (hl : be'.leg = be.leg) (s : L2State) (e : Exec P) (hw : e.writes = []) :
    apply cfg be' s (.exec e) = apply cfg be s (.exec e) := by
  show exec cfg be' s e = exec cfg be s e
  unfold exec clear
  simp only [hw, List.isEmpty_nil, Bool.true_or, Bool.not_true, Bool.false_eq_true, ite_false, legAllCfg_congr hl]

/-- What a fallback's leg states, of the account `v` at `k` whose commitment opens to `gs`. -/
def fallbackLeg (G : Gate) (tx : Digest) (k : Key) (v : VkAccount) (slot : Nat) (gs : InferenceGate.View) (id : Nat) : LegStatement :=
  ⟨tx, k, v.nonce, slot, v.commitment, G.commit (InferenceGate.fallen G.timing slot gs id), []⟩

/-- **The way out asks no model.** For a pending action past its deadline, if the fallback's leg has a proof (which the
gate's circuit gives for every such action: `InferenceGateCircuit.fallback_complete`), the kernel accepts a fallback
that anyone can submit: one leg, no inference claim, no bond, no program. `mine`: it is done under a transaction that
names no account but the gate, which its sender writes. -/
theorem fallback_accepted {cfg : Config} {be : Backend P} {G : Gate} {s : L2State} {k : Key} {v : VkAccount}
    (g : get k s.accounts = some (.vk v))
    (funds : solvent v.port = true) (vault : solvent s.vault = true) {gs : InferenceGate.View}
    {id : Nat} (pending : (gs.action id).status = 1) (late : (gs.action id).deadline < s.slot)
    {tx : Digest} (proof : ∃ p, be.leg v.vk (fallbackLeg G tx k v s.slot gs id) p = true) (fresh : tx ∉ s.done) {ks : List Key} (names : cfg.names tx = some ks) (mine : ∀ j ∈ ks, j = k) (ev : Evidence P) :
    let gt := InferenceGate.fallen G.timing s.slot gs id
    ∃ p s', InferenceGate.Step G.timing s.slot 0 gs gt 0 ∧ (gt.action id).status = 3 ∧
      s.slot + G.timing.review ≤ (gt.action id).unlockAt ∧
      apply cfg be s (.exec ⟨tx, [], ev, [⟨k, G.commit gt, [], p, 0⟩], [], 0⟩) = some s' ∧
      get k s'.accounts = some (.vk { v with commitment := G.commit gt, nonce := v.nonce + 1 }) := by
  dsimp only
  have st : InferenceGate.Step G.timing s.slot 0 gs (InferenceGate.fallen G.timing s.slot gs id) 0 := .fallback id pending late
  have h3 : ((InferenceGate.fallen G.timing s.slot gs id).action id).status = 3 := by simp [InferenceGate.fallen]
  have hu : s.slot + G.timing.review ≤ ((InferenceGate.fallen G.timing s.slot gs id).action id).unlockAt := by
    simp only [InferenceGate.fallen, InferenceGate.set_self]; exact Nat.le_max_right _ _
  obtain ⟨p, hp⟩ := proof
  unfold fallbackLeg at hp
  generalize InferenceGate.fallen G.timing s.slot gs id = gt at st h3 hu hp
  let v' : VkAccount := { v with commitment := G.commit gt, nonce := v.nonce + 1 }
  refine ⟨p, { s with accounts := put k (.vk v') s.accounts, done := tx :: s.done }, st, h3, hu, ?_, ?_⟩
  · have hf : s.done.contains tx = false := by simpa using fresh
    have hport : (VkAccount.after v (⟨k, G.commit gt, [], p, 0⟩ : Leg P)) = { v with commitment := G.commit gt, nonce := v.nonce + 1 } := rfl
    have does : Exec.does cfg (⟨tx, [], ev, [⟨k, G.commit gt, [], p, 0⟩], [], 0⟩ : Exec P) = true := by
      simp only [Exec.does, Exec.touches, names, List.map_nil, List.map_cons, List.nil_append, List.isEmpty_cons, Bool.not_false,
        Bool.true_and, List.all_eq_true, List.contains_iff_mem, List.mem_singleton]
      exact mine
    have hps : portSolvent cfg k v.port = true := portSolvent_of_solvent cfg k funds
    show exec cfg be s _ = _
    unfold exec clear
    simp only [does, hf, Bool.false_eq_true, ite_false, List.isEmpty_nil, Bool.true_or, Bool.not_true, writeAll, legAllCfg, legCfg, g,
      VkAccount.states, Nat.add_zero, inKey_zero, hp, hport, hps, Bool.and_self, ite_true, amounts, List.map_nil, neg, adjust, List.foldl_nil, vault]
    rfl
  · rw [get_put, ite_eq_left rfl]

/-- **No upgrade leaves the gate's rules.** An account whose floor is the gate's (every key it may ever have proves only
`GateMove`s) keeps the property under every action, key changes included. -/
theorem gate_survives_upgrades {cfg : Config} {be : Backend P} {G : Gate} {allows : Floors} (sound : FloorSound be allows)
    {f : Digest} (hf : ∀ st, allows f st → GateMove G st) {k : Key} {acts : List (Action P)} {s s' : L2State}
    (h : applyAll cfg be s acts = some s') (fl : Floored be allows s) {v : VkAccount} (g : get k s.accounts = some (.vk v))
    (ef : v.floor = some f) : ∃ w, get k s'.accounts = some (.vk w) ∧ GateKey be G w.vk := by
  obtain ⟨-, ⟨w, gw, -, hw⟩, -⟩ := solanaSquared_upgrade_preserves_floor sound acts h fl g ef
  exact ⟨w, gw, fun st p hp => hf st (hw st p hp)⟩

/-! ## Gear B: one false layer -/

section Layers
variable {S : Type}

/-- The true state after `i` layers from `x`; `f i` is the model's layer `i` on committed states. -/
def honest (f : Nat → S → S) (x : S) : Nat → S
  | 0 => x
  | i + 1 => f i (honest f x i)

/-- **A false claim has a first false layer.** A trace that starts at the input and does not end at the model's output
after `n` layers has a layer entered at the true state and left at a wrong one. -/
theorem first_false_layer [DecidableEq S] (f : Nat → S → S) (x : S) (trace : Nat → S) (h0 : trace 0 = x) : ∀ n, trace n ≠ honest f x n →
    ∃ i, i < n ∧ trace i = honest f x i ∧ trace (i + 1) ≠ f i (trace i)
  | 0, h => absurd h0 h
  | n + 1, h => by
    by_cases e : trace n = honest f x n
    · exact ⟨n, Nat.lt_succ_self n, e, by rw [e]; exact h⟩
    · obtain ⟨i, hi, h1, h2⟩ := first_false_layer f x trace h0 n e
      exact ⟨i, Nat.lt_succ_of_lt hi, h1, h2⟩

/-- One transaction's evidence: a layer, the true next state, and a proof of that one step. -/
structure Refutation (S Pr : Type) where
  layer : Nat
  next : S
  proof : Pr

/-- What the chain checks of it. -/
def convicts {Pr : Type} [DecidableEq S] (n : Nat) (check : Nat → S → S → Pr → Bool) (trace : Nat → S) (r : Refutation S Pr) : Bool :=
  decide (r.layer < n) && decide (r.next ≠ trace (r.layer + 1)) && check r.layer (trace r.layer) r.next r.proof

variable {Pr : Type} [DecidableEq S] {n : Nat} {f : Nat → S → S} {check : Nat → S → S → Pr → Bool} {x : S} {trace : Nat → S}

/-- **One transaction convicts a false claim**, whoever sends it and whatever the operator withholds: the layer is
entered at the true state, so the evidence is computed from the input and the public weights. -/
theorem one_step_convicts (complete : ∀ i a, ∃ p, check i a (f i a) p = true) (h0 : trace 0 = x) (false_ : trace n ≠ honest f x n) :
    ∃ r : Refutation S Pr, convicts n check trace r = true ∧ trace r.layer = honest f x r.layer ∧ r.next = honest f x (r.layer + 1) := by
  obtain ⟨i, hi, h1, h2⟩ := first_false_layer f x trace h0 n false_
  obtain ⟨p, hp⟩ := complete i (trace i)
  refine ⟨⟨i, f i (trace i), p⟩, ?_, h1, by rw [h1]; rfl⟩
  simp only [convicts, hi, decide_true, hp, Bool.and_true, Bool.true_and, decide_eq_true_eq]
  exact fun e => h2 e.symm

/-- **An honest trace is never convicted.** -/
theorem honest_never_convicted (sound : ∀ i a b p, check i a b p = true → b = f i a) (h : ∀ i, i ≤ n → trace i = honest f x i)
    (r : Refutation S Pr) : convicts n check trace r = false := by
  cases hc : convicts n check trace r with
  | false => rfl
  | true =>
    simp only [convicts, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨h1, h2⟩, h3⟩ := hc
    refine absurd ?_ h2
    rw [sound _ _ _ _ h3, h _ (by omega), h _ (by omega)]; rfl

/-- **A matured claim is true** if somebody watched: `watched` says that when a refutation of the trace exists, one was
posted inside the window, and `matured` that none was. -/
theorem matured_claim_true (complete : ∀ i a, ∃ p, check i a (f i a) p = true) (h0 : trace 0 = x) (posted : Prop)
    (watched : (∃ r : Refutation S Pr, convicts n check trace r = true) → posted) (matured : ¬ posted) : trace n = honest f x n := by
  apply Classical.byContradiction; intro h
  obtain ⟨r, hr, -⟩ := one_step_convicts (Pr := Pr) complete h0 h
  exact matured (watched ⟨r, hr⟩)

end Layers

/-! ## Gear B: the bond -/

open FractalSolanaSquared (Bond burnOf bountyOf netLoss)

/-- The value at risk of one bond: every amount released or releasable on its operator's unmatured verdicts. -/
def valueAtRisk (inflight : List Nat) : Nat := inflight.sum

/-- **Deterrence.** While the amounts in flight on one bond add up to no more than `pAudit · burn` (in basis points), an
operator that signs false verdicts for all of them gains at most what a conviction costs it in expectation, even when
it reports itself and takes the bounty. -/
theorem cap_deters (inflight : List Nat) (pAuditBps gain recovered : Nat) (b : Bond)
    (law : 10000 * valueAtRisk inflight ≤ pAuditBps * burnOf b.slashable) (hg : gain ≤ valueAtRisk inflight)
    (hr : recovered ≤ bountyOf b.slashable) : 10000 * gain ≤ pAuditBps * netLoss b.slashable recovered :=
  FractalSolanaSquared.operator_bond_deterrence _ gain pAuditBps recovered b (FractalSolanaSquared.capacity_law_on_burn _ _ _ b law hr) hg

/-- **One bond behind two verdicts.** A bond of 1,000 with certain audit covers 900. Each of two verdicts for 600 is under
900; together they gain 1,200 against a loss of 900. The law is on the sum. -/
#tooth tooth_bond_reused_per_claim :
    let b : Bond := ⟨1000, 0⟩
    600 ≤ burnOf b.slashable ∧ ¬ (10000 * valueAtRisk [600, 600] ≤ 10000 * burnOf b.slashable) ∧
      netLoss b.slashable (bountyOf b.slashable) < 600 + 600 := by decide

/-- **A slash does not refill the vault.** A release of 800 on a verdict refuted afterwards, with a bond of 1,000: 900 are
burned and 100 go to the finder; the vault is still short 800. Deterred is not insured, so the gate settles on matured
claims. -/
#tooth tooth_slash_does_not_refill_the_vault :
    let b : Bond := ⟨1000, 0⟩
    let toVault := b.slashable - burnOf b.slashable - bountyOf b.slashable
    10000 * 800 ≤ 10000 * burnOf b.slashable ∧ toVault = 0 := by decide

/-! ## The payee -/

section Payee

private def gateKey : Key := 1#400
private def thief : Key := 2#400
private def usd : Asset := 7#64

/-- A gate account with 100 dollars, and an account whose owner's key accepts anything. -/
private def start : L2State where
  accounts := [(gateKey, .vk ⟨10#400, none, 0#400, [(usd, 100)], 0⟩), (thief, .vk ⟨11#400, none, 0#400, [], 0⟩)]
  registry := []
  vault := [(usd, 100)]
  fees := 0
  inbox := 0
  done := []
  bondPool := 0
  slot := 5

private def cfg : Config := ⟨fun _ => true, fun _ => 0#64, [], 0#400, BitVec.toNat, fun _ => some [gateKey, thief], fun _ => none, fun k _ _ => k, fun vk _ _ _ => vk,
  SolanaSquared.subAsset, fun _ => none⟩

/-- Accepts every leg: in particular the gate's release leg, true of the gate's own account, whatever the transaction. -/
private def anyLeg : Backend Unit := ⟨fun _ _ => true, fun _ _ => true, fun _ _ => false, fun _ _ _ => true, fun _ _ _ _ _ _ => true, fun _ _ _ => true, fun _ _ _ => false⟩

/-- **A leg names no payee.** The gate's leg releases 60 for its action's recipient, and is true: the gate's balance and state
move as its machine says. The kernel balances the action with any other leg that takes the 60. If the gate's circuit does
not bind the transaction to the recipient (`Gate.pays`), the assembler of the action keeps the money. -/
#tooth tooth_leg_names_no_payee :
    (apply cfg anyLeg start (.exec ⟨9#400, [], .builtin (), [⟨gateKey, 1#400, [⟨usd, -60#64⟩], (), 0⟩, ⟨thief, 1#400, [⟨usd, 60#64⟩], (), 0⟩], [], 0⟩)).map
      (fun s => (get thief s.accounts).map fun a => net a.holds usd) = some (some 60) := by
  kernel_decide

end Payee

#assert_std_axioms AcceptedLeg.cons statements_of_legs executed_debit tooth_linked_delta_substitution
#assert_std_axioms gearA_release legs_run_no_program fallback_accepted gate_survives_upgrades first_false_layer one_step_convicts
  honest_never_convicted matured_claim_true cap_deters tooth_bond_reused_per_claim tooth_slash_does_not_refill_the_vault
  tooth_leg_names_no_payee

end PanZk.Zkvm.InferenceActionGate
