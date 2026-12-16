-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Provenance

/-!
What must survive for a particular future reader? Include in `keep` everything
that reader can still obtain after the stipulated losses. Fix deployment,
accepted branch policy and funded input. S ranges over admissible histories,
Q over future requests (possibly whole scripts). The answer is the economic
decision. A witness must also be usable by the recovering party. Encode
negative answers explicitly. An unavailable reader returns outer `none`.

Build Provenance.lean first under the dsig-v2/lean toolchain. These are
semantic projections of the wire rules, without byte decoding or finality.
-/
namespace DurableEffect
set_option autoImplicit false

variable {S K Q A W : Type}

/-- A single reader must work on every history, without consulting the lost state. -/
def Adequate (keep : S → K) (right : S → Q → A) (usable : S → Q → W → Prop) :=
  ∃ read : K → Q → Option (A × W), ∀ s q,
    ∃ w, read (keep s) q = some (right s q, w) ∧ usable s q w

/-- Every indistinguishable set needs one answer and a *common* witness.
The latter is stronger than each history separately admitting an opening.
The reverse implication uses choice, giving no bound on decoding work. -/
theorem adequate_iff (keep : S → K) (right : S → Q → A) (usable : S → Q → W → Prop) :
    Adequate keep right usable ↔
      (∀ s t, keep s = keep t → ∀ q, right s q = right t q) ∧
      (∀ k q, (∃ s, keep s = k) → ∃ w, ∀ s, keep s = k → usable s q w) := by
  constructor
  · rintro ⟨read, ok⟩
    constructor
    · intro s t same q
      obtain ⟨w, hw, _⟩ := ok s q
      obtain ⟨v, hv, _⟩ := ok t q
      rw [same, hv] at hw
      exact congrArg Prod.fst (Option.some.inj hw.symm)
    · rintro k q ⟨s, rfl⟩
      obtain ⟨w, hw, _⟩ := ok s q
      refine ⟨w, ?_⟩
      intro t same
      obtain ⟨v, hv, valid⟩ := ok t q
      rw [same, hw] at hv
      have eq : w = v := congrArg Prod.snd (Option.some.inj hv)
      exact eq.symm ▸ valid
  · rintro ⟨same, common⟩
    let valid (s : S) (q : Q) (p : A × W) := p.1 = right s q ∧ usable s q p.2
    have h := Provenance.recovery_iff keep (fun _ _ => True) valid
    have joint : ∀ k q, (∃ s, keep s = k ∧ True) →
        ∃ p, ∀ s, keep s = k → True → valid s q p := by
      rintro k q ⟨s, rfl, _⟩
      obtain ⟨w, hw⟩ := common _ q ⟨s, rfl⟩
      exact ⟨(right s q, w), fun t he _ => ⟨same s t he.symm q, hw t he⟩⟩
    obtain ⟨read, ok⟩ := h.mpr joint
    refine ⟨read, fun s q => ?_⟩
    obtain ⟨⟨a,w⟩, hr, he, hw⟩ := ok s q trivial
    exact ⟨w, he ▸ hr, hw⟩

namespace ShortLease

/- D12 fork in solana/COMPILATION.md and tests/support/pool5_short.rs.
One fixed public lease at slot 500, 12 ticks of 1000. The old 152-byte
marker is constant on these forks. Tick 0 denotes a successful timeout.
ShortClose::outputs suppresses zero notes and appends worker before buyer.
For a fixed lease and funding index, tick and role also determine the salt.
Use natural indices for successful in-range appends. -/

inductive Role | worker | buyer

structure Receipt where
  tick : Fin 13
  first : Nat

def amount (r : Receipt) : Role → Nat
  | .worker => 1000 * r.tick.val
  | .buyer => 12000 - 1000 * r.tick.val

def position (r : Receipt) (q : Role) : Option Nat :=
  if amount r q = 0 then none else
    match q with
    | .worker => some r.first
    | .buyer => some (if r.tick.val = 0 then r.first else r.first + 1)

theorem forks (i : Nat) :
    (amount ⟨5,i⟩ .worker, amount ⟨5,i⟩ .buyer) = (5000,7000) ∧
    (amount ⟨0,i⟩ .worker, amount ⟨0,i⟩ .buyer) = (0,12000) ∧
    (position ⟨5,i⟩ .worker, position ⟨5,i⟩ .buyer) = (some i, some (i+1)) ∧
    (position ⟨0,i⟩ .worker, position ⟨0,i⟩ .buyer) = (none, some i) ∧
    (position ⟨12,i⟩ .worker, position ⟨12,i⟩ .buyer) = (some i, none) :=
  by simp [position, amount, show (5 : Fin 13).val = 5 by rfl, show (12 : Fin 13).val = 12 by rfl]

/-- Applies even if the reader also knows the actual first index. The two
pool roots differ, so the premise does not hold for the full bank. -/
theorem marker_insufficient (keep : Receipt → K) (i : Nat)
    (collision : keep ⟨5,i⟩ = keep ⟨0,i⟩) (usable : Receipt → Role → W → Prop) :
    ¬ Adequate keep amount usable := by
  intro h
  have bad := (adequate_iff _ _ _ |>.mp h).1 _ _ collision .worker
  exact (by decide : 5000 ≠ 0) bad

/-- An adjudicator deciding just the two amounts can forget the append position. -/
theorem split_iff (keep : Receipt → K) :
    Adequate keep amount (fun _ _ (_ : Unit) => True) ↔
      ∀ r t, keep r = keep t → r.tick = t.tick := by
  rw [adequate_iff]
  constructor
  · intro h r t same
    have price := h.1 _ _ same .worker
    simp only [amount] at price
    exact Fin.ext (by omega)
  · intro h
    refine ⟨?_, fun _ _ _ => ⟨(), fun _ _ => trivial⟩⟩
    intro r t same q
    cases q <;> simp only [amount, h r t same]

/-- Exact lower bound for recovering the economic split AND output locations.
The positive worker output always starts at first. At timeout the buyer does. -/
theorem locate_iff (keep : Receipt → K) :
    Adequate keep amount (fun r q w => w = position r q) ↔
      ∀ r t, keep r = keep t → r = t := by
  rw [adequate_iff]
  constructor
  · rintro ⟨same, common⟩ ⟨a,i⟩ ⟨b,j⟩ h
    have price := same _ _ h .worker
    simp only [amount] at price
    have eq : a = b := Fin.ext (by omega)
    subst b
    have pos (q : Role) : position ⟨a,i⟩ q = position ⟨a,j⟩ q := by
      obtain ⟨w, hw⟩ := common _ q ⟨_, h⟩
      exact (hw _ h).symm.trans (hw _ rfl)
    have ij : i = j := by
      by_cases hz : a.val = 0
      · simpa [position, amount, hz] using pos .buyer
      · simpa [position, amount, Nat.mul_ne_zero (by decide : 1000 ≠ 0) hz] using pos .worker
    rw [ij]
  · intro unique
    refine ⟨fun s t h q => by rw [unique s t h], ?_⟩
    rintro k q ⟨s, rfl⟩
    exact ⟨position s q, fun t h => by rw [unique t s h]⟩

theorem tick_alone_insufficient :
    ¬ Adequate Receipt.tick amount (fun r q w => w = position r q) := by
  intro h
  have bad := (locate_iff _).mp h ⟨5,1⟩ ⟨5,2⟩ rfl
  exact (by decide : (1 : Nat) ≠ 2) (congrArg Receipt.first bad)

/-- An authenticated spend check distinguishes a spent note from an available
opening. Missing data is a third case, outer none in the lookup below. -/
inductive Status (Path : Type)
  | spent
  | live (path : Path)

variable {Path : Type}

/-- One bank snapshot. Only entries for actual outputs matter. -/
structure History (Path : Type) where
  receipt : Receipt
  status : Nat → Status Path

def witness (s : History Path) (q : Role) :=
  (position s.receipt q).map (fun i => (i, s.status i))

/-- A wallet may have a typed record directly or check a supplied opening
against a commitment. The path reader must independently establish membership
at that position and check the output nullifier in the same accepted bank. -/
def recover (record : Option Receipt) (lookup : Nat → Option (Status Path))
    (q : Role) : Option (Nat × Option (Nat × Status Path)) := do
  let r ← record
  match position r q with
  | none => return (amount r q, none)
  | some i => return (amount r q, some (i, ← lookup i))

theorem recovery (keep : History Path → K) (record : K → Option Receipt)
    (lookup : K → Nat → Option (Status Path))
    (associated : ∀ s, record (keep s) = some s.receipt)
    (fresh : ∀ s q i, position s.receipt q = some i → lookup (keep s) i = some (s.status i)) :
    Adequate keep (fun s => amount s.receipt) (fun s q w => w = witness s q) := by
  refine ⟨fun k => recover (record k) (lookup k), fun s q => ⟨_, ?_, rfl⟩⟩
  cases hp : position s.receipt q with
  | none => simp [recover, associated, witness, hp]
  | some i => simp [recover, associated, witness, hp, fresh s q i hp]

/-- Even the exact typed receipt alone cannot decide current spendability. -/
theorem receipt_alone_insufficient (p : Path) :
    ¬ Adequate (History.receipt (Path := Path)) (fun s => amount s.receipt)
        (fun s q w => w = witness s q) := by
  intro h
  let r : Receipt := ⟨5,1⟩
  let live : History Path := ⟨r, fun _ => .live p⟩
  let spent : History Path := ⟨r, fun _ => .spent⟩
  obtain ⟨w, hw⟩ := (adequate_iff _ _ _ |>.mp h).2 r .worker ⟨live, rfl⟩
  have bad : some (1, Status.live p) = some (1, Status.spent) :=
    (hw live rfl).symm.trans (hw spent rfl)
  cases bad

/-- An injective encoding suffices for logical distinguishability (locate_iff).
For this reader, exclude collisions only on supplied candidates. A digest
cannot make *this* check-only interface return a missing opening. This is
not an impossibility result about inversion or finite enumeration. -/
def checked [DecidableEq K] (commit : Receipt → K) (d : K)
    (candidate : Option Receipt) :=
  candidate.filter (fun r => decide (commit r = d))

theorem checked_iff [DecidableEq K] (commit : Receipt → K)
    (r : Receipt) (candidate : Option Receipt)
    (binding : ∀ t, candidate = some t → commit t = commit r → t = r) :
    checked commit (commit r) candidate = some r ↔ candidate.isSome ∧
      ∀ t, candidate = some t → commit t = commit r := by
  cases candidate with
  | none => simp [checked]
  | some t =>
    by_cases h : commit t = commit r
    · simp [checked, binding t rfl h]
    · simp [checked, h, show t ≠ r from fun eq => h (congrArg commit eq)]

theorem missing_opening [DecidableEq K] (commit : Receipt → K) (d : K)
    (lookup : Nat → Option (Status Path)) (q : Role) :
    recover (checked commit d none) lookup q = none := rfl

theorem missing_path (r : Receipt) (q : Role) (i : Nat)
    (existsOutput : position r q = some i) (lookup : Nat → Option (Status Path))
    (missing : lookup i = none) :
    recover (some r) lookup q = none := by
  simp [recover, existsOutput, missing]

end ShortLease

namespace Target

/- DreggFiVaultCrossChain.vaultFillCrossChainIntentOnTarget stores 1 in
targetChainFilled[fillKey] for either ABI. Fix one admissible Solana order,
amount, timestamp, leaf index and all other inputs. The separately supplied
nonzero bytes32 payout can vary without changing the fill key or proceeds
note. Model only these two possible winners, sharing their low 160 bits. -/

def payout (high : Bool) : BitVec 256 :=
  if high then 0x10000000000000000000000000000000000000001 else 1

def targetChainFilled (_ : Bool) := true

theorem bit_and_low160_insufficient (usable : Bool → Unit → W → Prop) :
    ¬ Adequate (fun h => (targetChainFilled h, (payout h).truncate 160))
      (fun h _ => payout h) usable := by
  intro h
  have bad := (adequate_iff _ _ _ |>.mp h).1 false true (by decide) ()
  exact (by decide : payout false ≠ payout true) bad

end Target
end DurableEffect
