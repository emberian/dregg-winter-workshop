-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredPool5FlowClear

/-!
# From the admitted aggregate and the spends to the account's two balances

The aggregate relation recovers the schedules of the very orders that
admission checked. Both escrow and fee must open the commitments of the
spends, or the two different blocks with the same commitment are identified.
Only change becomes spendable. The two port equations count old and new
entitlements and the actual reserve on each side.
-/

namespace PanZk.Zkvm.SolanaSquared.Pool5FlowClear

open PanZk.Pool
open PanZk.Pool.FlowCurve
open PanZk.Pool.MultiVenueSuperposition
open PanZk.Pool.FlowKeeperSettle (Market Order Clear boughtOf soldOf)
open PanZk.Pool.FlowOrderAdmission (Ladder)
open PanZk.Pool.NoteLedger
open PanZk.Pool.SwapClear (Each)
open PanZk.Zkvm.ShieldedPublicLiquidity
open PanZk.Zkvm.ShieldedFlowFrozenExit
open PanZk.Zkvm.ShieldedFlowDeferred
open PanZk.Zkvm.ShieldedFlowOpening
open PanZk.Zkvm.ShieldedFlowCompact (Submission Witness Resolved fromWire)
open PanZk.Zkvm.ShieldedIntentReclaim (act_spent spendAll_spent)

set_option autoImplicit false

variable {d : Nat} {scope : List Word} {m : Market} {l : Ladder}
  {a : Fin flowRank → CrtVecFlow} {s pk : FlowCoeffs}
  {ys : List Submission} {rs : List Witness} {xs : List SpendPub} {os : List (SpendOpen d scope)}

def feeNote (m : Market) (o : Order) : Note :=
  ⟨m.pick o.sell, BitVec.ofNat 64 (FlowReserve.feeOf o), o.owner, o.note m, o.saltIn⟩

/-- A particular submitted note and a particular spend output, from these lists. -/
def Clash (m : Market) (us : List Order) (os : List (SpendOpen d scope)) : Prop :=
  ∃ z ∈ os, ∃ o ∈ us, ∃ x y : Note,
    ((x = z.intent ∧ y = escrowNote m o) ∨ (x = z.keep₁ ∧ y = feeNote m o)) ∧
      x.block ≠ y.block ∧ x.cm = y.cm

private theorem align (hm : m.Shaped) :
    ∀ {xs : List SpendPub} {os : List (SpendOpen d scope)} {rs : List Witness},
    Each SpendOpen.Of xs os →
    (∀ p ∈ rs, FlowOrderAdmission.Admitted m l p.2.cm p.2.fee p.2.dg [] p.1.ord p.1.bs) →
    xs.map SpendPub.intent = rs.map (fun p => p.2.cm) →
    xs.map SpendPub.keep₁ = rs.map (fun p => p.2.fee) →
    (os.map SpendOpen.intent = (orders rs).map (escrowNote m) ∧
      os.map SpendOpen.keep₁ = (orders rs).map (feeNote m)) ∨ Clash m (orders rs) os
  | _, _, [], .nil, _, _, _ => .inl ⟨rfl, rfl⟩
  | _, _, _ :: _, .nil, _, e, _ => by cases e
  | _, _, [], .cons _ _, _, e, _ => by cases e
  | _ :: _, z :: os, p :: ps, .cons hz rest, admitted, e, f => by
    obtain ⟨e, et⟩ := List.cons.inj e
    obtain ⟨f, ft⟩ := List.cons.inj f
    have hp := admitted p List.mem_cons_self
    have intent : z.intent.cm = (escrowNote m p.1.ord).cm := hz.cms.1.trans (e.trans hp.note)
    obtain ⟨amt, ha, fee⟩ := hp.fee
    have paid : z.keep₁.cm = (feeNote m p.1.ord).cm := by
      dsimp only at f
      rw [hz.cms.2.2, f, fee, hp.note, feeNote, ← ha, BitVec.ofNat_toNat]
      rfl
    by_cases i : z.intent.block = (escrowNote m p.1.ord).block
    · by_cases j : z.keep₁.block = (feeNote m p.1.ord).block
      · have hi := Note.block_inj hz.shaped.1 (escrowNote_shaped hm hp.shaped) i
        have hf := Note.block_inj hz.shaped.2.2
          (show (feeNote m p.1.ord).Shaped from
            ⟨(escrowNote_shaped hm hp.shaped).asset, hp.shaped.owner, rfl, hp.shaped.saltIn⟩) j
        rcases align hm rest (fun q h => admitted q (List.mem_cons_of_mem _ h)) et ft with ⟨ei, ef⟩ | bad
        · refine .inl ⟨?_, ?_⟩
          · change z.intent :: os.map SpendOpen.intent = escrowNote m p.1.ord :: (orders ps).map (escrowNote m)
            rw [hi, ei]
          · change z.keep₁ :: os.map SpendOpen.keep₁ = feeNote m p.1.ord :: (orders ps).map (feeNote m)
            rw [hf, ef]
        · obtain ⟨z', hz', o, ho, b⟩ := bad
          exact .inr ⟨z', List.mem_cons_of_mem _ hz', o, List.mem_cons_of_mem _ ho, b⟩
      · exact .inr ⟨z, List.mem_cons_self, p.1.ord, List.mem_cons_self, _, _, .inr ⟨rfl, rfl⟩, j, paid⟩
    · exact .inr ⟨z, List.mem_cons_self, p.1.ord, List.mem_cons_self, _, _, .inl ⟨rfl, rfl⟩, i, intent⟩

private theorem fee_totals (hm : m.Shaped) (us : List Order)
    (fits : ∀ o ∈ us, FlowReserve.feeOf o < 2^64) :
    total m.money (us.map (feeNote m)) = (us.map FlowReserve.feeOf).sum ∧
    total m.goods (us.map (feeNote m)) = 0 := by
  induction us with
  | nil => exact ⟨rfl, rfl⟩
  | cons o us ih =>
    obtain ⟨a, b⟩ := ih fun y hy => fits y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, total, List.sum_cons, a, b, feeNote, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (fits o List.mem_cons_self)]
    cases h : o.sell <;> simp [FlowKeeperSettle.Market.pick, h, hm.ne, Ne.symm hm.ne, FlowReserve.feeOf]

private theorem split_change (k : List Word) (os : List (SpendOpen d scope)) :
    total k (os.flatMap fun z => [z.keep₀, z.keep₁]) =
    total k (os.map SpendOpen.keep₀) + total k (os.map SpendOpen.keep₁) := by
  induction os with
  | nil => rfl
  | cons z os ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons, total, ih]
    omega

/-- The transition spends both inputs and places only change on the frontier. -/
def changes (os : List (SpendOpen d scope)) : Act d scope :=
  ⟨os.flatMap (fun z => [z.in₀, z.in₁]), os.map SpendOpen.keep₀, fun _ => 0, fun _ => 0⟩

private theorem fresh : ∀ (zs : List (Input d scope)) {L M : Notes}, L.spendAll zs = some M →
    (zs.map Input.nf).Nodup
  | [], _, _, _ => List.nodup_nil
  | x :: zs, _, _, h => by
    rw [Notes.spendAll] at h
    split at h
    · refine List.nodup_cons.mpr ⟨?_, fresh zs h⟩
      intro mem
      obtain ⟨y, hy, e⟩ := List.mem_map.mp mem
      exact (spendAll_spent zs h).2.2 y hy (List.mem_cons.mpr (.inl e))
    · cases h

theorem replay {L M : Notes} (step : L.act (changes os) = some M) :
    ((changes os).ins.map Input.nf).Nodup ∧
    (∀ x ∈ (changes os).ins, x.nf ∉ L.spent ∧ x.nf ∈ M.spent) ∧
    ∀ {N : Notes} {u : Act d scope}, M.act u = some N →
      ∀ x ∈ (changes os).ins, ∀ y ∈ u.ins, x.nf ≠ y.nf := by
  have h := act_spent step
  refine ⟨?_, fun x hx => ⟨h.2.2 x hx, h.2.1 x hx⟩,
    fun next x hx y hy eq => (act_spent next).2.2 y hy (eq ▸ h.2.1 x hx)⟩
  obtain ⟨_, spent, _⟩ := Option.map_eq_some_iff.mp step
  exact fresh _ spent

variable {L M : Notes} {Q : Asked} {old : List Waits} {reserve : Nat × Nat}
  {idx : Nat} {paid : Option Nat} {r : Result} {mask : CrtPoly}

/-- The entire liability of the account, including money held in reserve.
The order of the waiting list makes no difference to its sums. -/
def Backed (m : Market) (L M : Notes) (old : List Waits) (reserve : Nat × Nat)
    (us : List Order) (r : Result) : Prop :=
  let w := ShieldedFlowDeferred.waiting r.clear us ++ old
  r.pending.Perm (table m w) ∧
  (cash m M w : Int) + r.movement.reserve.1 = (cash m L old : Int) + reserve.1 + r.movement.d0 ∧
  (stock m M w : Int) + r.movement.reserve.2 = (stock m L old : Int) + reserve.2 + r.movement.d1

private theorem balances {us : List Order}
    (hm : m.Shaped) (ops : Each SpendOpen.Of xs os)
    (esc : os.map SpendOpen.intent = us.map (escrowNote m))
    (fees : os.map SpendOpen.keep₁ = us.map (feeNote m))
    (fits : ∀ o ∈ us, FlowReserve.feeOf o < 2^64)
    (ticks : ∀ o ∈ us, o.tick.toNat < 128)
    (funded : ∀ o ∈ us, o.spent r.clear ≤ o.amount.toNat)
    (names : xs.map SpendPub.intent = us.map (fun o => o.note m))
    (v : ∀ k, M.live k + NoteLedger.taken k (changes os).ins = L.live k + total k (changes os).outs)
    (ok : Checked l (sumSchedules (us.map Order.schedule)) xs (table m old) reserve idx paid r) :
    Backed m L M old reserve us r := by
  have notes (k : List Word) :
      M.live k + total k (us.map (escrowNote m)) + total k (us.map (feeNote m)) = L.live k := by
    have n := v k
    simp only [changes, total_intents k ops, split_change, esc, fees] at n
    omega
  have cashEq := notes m.money
  have stockEq := notes m.goods
  rw [(escrow_totals hm.ne us).1, (fee_totals hm us fits).1, ← FlowReserve.charge_eq ticks] at cashEq
  rw [(escrow_totals hm.ne us).2, (fee_totals hm us fits).2] at stockEq
  obtain ⟨p, q, _⟩ := FlowKeeperSettle.exact_fill_or_full_refund_conservation ok.atTick ticks funded
  obtain ⟨a, b⟩ := FlowClearMove.port ok.moved
  dsimp only [quote] at a b
  unfold FlowReserve.charge at cashEq
  refine ⟨?_, ?_, ?_⟩
  · have e := congrArg (List.map (fun x => (x, r.clear))) names
    simp only [List.map_map, Function.comp_def] at e
    simpa only [table, ShieldedFlowDeferred.waiting, List.map_append, List.map_map, Function.comp_def, Waits.entry, e] using ok.entries
  · simp only [cash, ShieldedFlowDeferred.waiting, List.map_append, List.sum_append, List.map_map, Function.comp_def, Waits.money]
    omega
  · simp only [stock, ShieldedFlowDeferred.waiting, List.map_append, List.sum_append, List.map_map, Function.comp_def, goods]
    omega

/-- Successful admission and opening feed the executable transition. A valid
spend trace gives no license to replace the fee note by a second change.
The only exceptions identify the conflicting commitments or a specific
broken input opening in the pre-state. -/
theorem settle_backed (hm : m.Shaped) (resolved : Resolved m l a s pk ys rs)
    (opened : fromWire ys mask = sumSchedules ((orders rs).map Order.schedule))
    (intent : xs.map SpendPub.intent = ys.map Submission.cm)
    (fee : xs.map SpendPub.keep₁ = ys.map Submission.fee)
    (ops : Each SpendOpen.Of xs os) (g : Good Q d scope L)
    (hq : (changes os).Hashed Q) (step : L.act (changes os) = some M)
    (run : settle l (fromWire ys mask) xs (table m old) reserve idx paid = some r) :
    (Good Q d scope M ∧ Backed m L M old reserve (orders rs) r ∧
      FlowReserve.charge (orders rs) = ((orders rs).map FlowReserve.feeOf).sum) ∨
    Clash m (orders rs) os ∨ ∃ x ∈ (changes os).ins, Break Q d L.made x := by
  rw [← resolved.submitted, List.map_map] at intent fee
  rcases align hm ops resolved.admitted intent fee with ⟨esc, fees⟩ | bad
  · rcases act_ok g hq step with ⟨good, v⟩ | bad
    · rw [opened] at run
      have ok := checked run
      have terms : ∀ o ∈ orders rs, o.tick.toNat < 128 ∧ o.spent r.clear ≤ o.amount.toNat ∧
          FlowReserve.feeOf o < 2^64 := by
        intro o ho
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ho
        have h := resolved.admitted p hp
        obtain ⟨amt, ha, _⟩ := h.fee
        exact ⟨h.tick, enough ok.priced h.least h.funded, ha ▸ amt.isLt⟩
      have ticks := fun o h => (terms o h).1
      have names : xs.map SpendPub.intent = (orders rs).map (fun o => o.note m) := by
        rw [intent, orders, List.map_map]
        exact List.map_congr_left fun p hp => (resolved.admitted p hp).note
      exact .inl ⟨good, balances hm ops esc fees (fun o h => (terms o h).2.2) ticks
        (fun o h => (terms o h).2.1) names v ok, FlowReserve.charge_eq ticks⟩
    · exact .inr (.inr bad)
  · exact .inr (.inl bad)

#assert_std_axioms replay settle_backed

end PanZk.Zkvm.SolanaSquared.Pool5FlowClear
