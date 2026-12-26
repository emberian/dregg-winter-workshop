-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.InferenceGateComplete
import PanZk.Zkvm.InferenceGateVault
import Dsig.Compiler.SlabCircuitKat

/-! # A gate verifier given the trace itself

The leg verifier reads the statement, checks its deltas and widths, then
checks the public wires and every row of the selected circuit. This gives
both directions for one backend. A succinct proof in place of a trace
would separately need extraction and prover completeness.

The many-withdrawal vault can use the same model. The screen checks the
six withdrawal words and verdict. The receiver matches the model, policy
and input to the pending action. The four digest words alone do not bind
that claim. -/

namespace PanZk.Zkvm.InferenceGateWitness
open SolanaSquared InferenceGateCell InferenceGateCircuit InferenceGateComplete
open WithdrawalScreen
set_option autoImplicit false

inductive Branch where
  | settle | fallback | release

structure Witness where
  branch : Branch
  paid : Nat
  trace : Nat → BitVec 64

def verify (S : Setup) (st : LegStatement) (p : Witness) : Bool :=
  decide (st.deltas = deltasOf p.paid ∧ p.paid < 2 ^ 48 ∧ st.slot < 2 ^ 62) &&
    match p.branch with
    | .settle => decide ((settleCircuit S).Sat (publicOf st p.paid) p.trace)
    | .fallback => decide ((fallbackCircuit S).Sat (publicOf st p.paid) p.trace)
    | .release => decide (releaseCircuit.Sat (publicOf st p.paid) p.trace)

/-- Install the gate at just its own key. All other checks keep their previous meaning. -/
def install (be : Backend Witness) (S : Setup) (vk : Digest) : Backend Witness :=
  { be with leg := fun k st p => if k = vk then verify S st p else be.leg k st p }

theorem checked (be : Backend Witness) (S : Setup) (vk : Digest) :
    GateProofs (install be S vk) S vk := by
  intro st p h
  simp only [install, ↓reduceIte, verify, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨d, n, t⟩, sat⟩ := h
  refine ⟨p.paid, ⟨d, n, t⟩, ?_⟩
  cases e : p.branch <;> rw [e] at sat
  · exact .inl ⟨p.trace, of_decide_eq_true sat⟩
  · exact .inr (.inl ⟨p.trace, of_decide_eq_true sat⟩)
  · exact .inr (.inr ⟨p.trace, of_decide_eq_true sat⟩)

/-- The form consumed by `gate_release` and `gate_release_lands`. -/
theorem checked_shown (be : Backend Witness) (S : Setup) (vk : Digest)
    (cfg : Config) (s : L2State) (act : Action Witness) :
    GateProofs ((install be S vk).shown cfg s act) S vk :=
  fun st p ok => checked be S vk st p (only_leg.mp ok).2

/-- Together with `fallback_complete` this constructs the leg proof in `kernel_fallback`. -/
theorem fallback (be : Backend Witness) (S : Setup) (vk : Digest) :
    FallbackProves (install be S vk) S vk := by
  rintro st ⟨d, n, t⟩ ⟨w, sat⟩
  refine ⟨⟨.fallback, 0, w⟩, ?_⟩
  simp only [install, ↓reduceIte, verify, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨d, n, t⟩, sat⟩

theorem key (be : Backend Witness) (S : Setup) (vk : Digest) :
    InferenceActionGate.GateKey (install be S vk) (cellGate S) vk :=
  gate_key (checked be S vk)

open InferenceGateVault

def rules (S : Setup) (furnace : Nat) : Rules :=
  ⟨S.timing, (cellGate S).context, (cellGate S).clean, (cellGate S).evaluates, furnace⟩

theorem input_inj {x y : Withdrawal} (eq : inputOf x = inputOf y) : x = y := by
  have h : x.words = y.words := (limbs_number x.words).symm.trans
    ((congrArg (limbs 6) eq).trans (limbs_number y.words))
  cases x; cases y
  simpa only [Withdrawal.words, List.cons.injEq, and_true, Withdrawal.mk.injEq] using h

theorem one (S : Setup) (furnace : Nat) (m p i a b : Nat)
    (x : (rules S furnace).evaluates m p i a) (y : (rules S furnace).evaluates m p i b) : a = b := by
  obtain ⟨_, _, u, hu, _, _, rfl⟩ := x
  obtain ⟨_, _, v, hv, _, _, rfl⟩ := y
  rw [input_inj (hu.symm.trans hv)]

/-- The output of an actual screen trace, read as a natural with no wrapping. -/
theorem screen_shown (S : Setup) (furnace : Nat) (k : Key) (s : InferenceGate.View) (id : Nat)
    (model : (s.config (s.action id).epoch).model = S.modelCommitment)
    (policy : (s.config (s.action id).epoch).policy = policyId)
    {x : Withdrawal} (input : (s.action id).input = inputOf x)
    (amount : x.amount.toNat < 2 ^ 56) (balance : x.balance.toNat < 2 ^ 56)
    {d : List (BitVec 64)} (hd : d.length = 4) {out : BitVec 64} {w : Nat → BitVec 64}
    (sat : (screenCircuit S.model).Sat (d ++ x.words ++ [out]) w) :
    Shown (rules S furnace) (claimOf (rules S furnace) k s id out.toNat) := by
  refine ⟨model, policy, x, input, amount, balance, ?_⟩
  change out.toNat = verdict S.model x
  rw [screen_sound S.ok hd amount balance sat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  unfold verdict
  split <;> decide

#assert_std_axioms checked checked_shown fallback key input_inj one screen_shown

/-- A nonzero debit checked by this backend identifies the actual transfer
message, including the recipient of the previously unreleased withdrawal. -/
theorem pays_of_checked (be : Backend Witness) (S : Setup) (vk : Digest)
    {st : LegStatement} {p : Witness} (ok : (install be S vk).leg vk st p = true)
    (debit : PanZk.Bushel.DeltaVec.net st.deltas native ≠ 0) :
    ∃ s id, (cellGate S).commit s = st.before ∧ (s.action id).released = 0 ∧
      PanZk.Bushel.DeltaVec.net st.deltas native = -((s.action id).amount : Int) ∧
      InferenceGateCell.Pays st.key st.tx (s.action id).recipient (s.action id).amount := by
  obtain ⟨s, _, _, paid, before, _, _, _, _, delta, _, pays⟩ := key be S vk st p ok
  change PanZk.Bushel.DeltaVec.net st.deltas native = -(paid : Int) at delta
  obtain ⟨id, pending, _, amount, msg⟩ := pays (by
    intro zero
    apply debit
    rw [delta, zero]; rfl)
  subst paid
  exact ⟨s, id, before, pending, delta, msg⟩

/-- The receiver compares the public fields to the action itself.
`Shown` concerns the evaluation only. Identical inputs may use the
same evaluation in multiple actions. -/
def receive (S : Setup) (s : InferenceGate.View) (id : Nat) (x : Withdrawal)
    (d : List (BitVec 64)) (out : BitVec 64) (w : Nat → BitVec 64) : Bool :=
  decide ((s.config (s.action id).epoch).model = S.modelCommitment ∧
    (s.config (s.action id).epoch).policy = policyId ∧ (s.action id).input = inputOf x ∧
    x.amount.toNat < 2 ^ 56 ∧ x.balance.toNat < 2 ^ 56 ∧ d.length = 4 ∧
    (screenCircuit S.model).Sat (d ++ x.words ++ [out]) w)

theorem received (S : Setup) (furnace : Nat) (k : Key) {s : InferenceGate.View} {id : Nat}
    {x : Withdrawal} {d : List (BitVec 64)} {out : BitVec 64} {w : Nat → BitVec 64}
    (ok : receive S s id x d out w = true) :
    Shown (rules S furnace) (claimOf (rules S furnace) k s id out.toNat) := by
  unfold receive at ok
  obtain ⟨model, policy, input, a, b, hd, sat⟩ := of_decide_eq_true ok
  exact screen_shown S furnace k s id model policy input a b hd sat

/-- An accepted screen contradicting a posted verdict takes the bond.
No premise about an abstract receipt or about uniqueness is needed. -/
theorem challenge (S : Setup) (furnace : Nat) (k : Key) (slot finder : Nat)
    {v : InferenceGateVault.Vault} {p : Posted} (here : p ∈ v.posted)
    {x : Withdrawal} {d : List (BitVec 64)} {out : BitVec 64} {w : Nat → BitVec 64}
    (ok : receive S v.view p.id x d out w = true) (other : out.toNat ≠ p.output) :
    ∃ v', Move (rules S furnace) k slot v v'
      [(furnace, FractalSolanaSquared.burnOf v.bond), (finder, FractalSolanaSquared.bountyOf v.bond)] 0 ∧
      v'.bond = 0 ∧ v'.posted = [] :=
  false_verdict_falls here (received S furnace k ok) other finder

#assert_std_axioms pays_of_checked received challenge

/-- Non-vacuity for every setup and key. A withdrawal of 20 queued at
slot 1, with deadline 3, has an accepted fallback at slot 4. -/
theorem admits_fallback (be : Backend Witness) (S : Setup) (vk tx : Digest) (k : Key) :
    let b : Cell := ⟨1, 2, 3, 4, 20, 100, 0, 1, 3, 0, 1, 0⟩
    let st : LegStatement := ⟨tx, k, 0, 4, b.digest, (fallenCell S 4 b).digest, []⟩
    ∃ p, (install be S vk).leg vk st p = true ∧ InferenceActionGate.GateMove (cellGate S) st := by
  intro b st
  have wait : Waiting b := by unfold b; constructor <;> decide
  have shape : Shape st 0 := ⟨rfl, by decide, by change 4 < 2^62; decide⟩
  obtain ⟨p, ok⟩ := fallback be S vk st shape
    (fallback_complete S wait shape.slot (by change (3#64).toNat < 4; decide) rfl rfl)
  exact ⟨p, ok, key be S vk st p ok⟩

#assert_std_axioms admits_fallback
end PanZk.Zkvm.InferenceGateWitness
