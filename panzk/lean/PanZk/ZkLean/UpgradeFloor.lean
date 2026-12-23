/-
# PanZk.ZkLean.UpgradeFloor — a bushel upgrade gate as a Lean theorem about public code

A tab escrow is a phase (`live`, `expired`) and a budget. Its **floor** is a public reference
transition `floorRef` and the relation `FloorAllows s op s'`: the new state is the reference's,
or the call is refused and the state is unchanged. A step function `Refines` the floor when every
transition it makes is one the floor allows; it is `Live` when every live tab can still be closed
(`expire` moves it to `expired` with its budget) and can still be drawn on (`spend` of a positive
budget takes one unit). `Refines` alone is safety only: `deadStep`, which refuses every call,
refines every floor of this shape and bricks every escrow.

**Code.** The step an upgrade installs is `evalStep code` for a `Code` value: one `Act` for each
operation on a live tab, and one for any operation on an expired tab, run by the public
interpreter `runAct`. The public statement of an upgrade is about the code it installs:

    FloorStatement code := Refines (evalStep code) ∧ Live (evalStep code)

The code is a closed constructor term inside the statement, so the statement names it: two codes
give two statements, and a verifier reads the code (and a commitment to it) off the statement's
public words. The proof of the statement (`batch_agrees`, `newLive_allowed`, `newStep_refines`,
`newStep_live`) stays private when exported through `PanZk.ZkLean.LeanExport`: it is bound by
`let`s inside the proof term, which only the circuit's private tables hold.

* `newCode` spends a batch `spendN k` by one budget computation `subSat b k` where the floor
  iterates `k` single spends; the two agree by induction on `k` (`batch_agrees`). It refuses on
  an expired tab where the floor runs its absorbing step, so the proof uses both disjuncts.
* `floorCode` is the floor's own behaviour (`floorCode_refines`, `floorCode_live`): a different
  code, so a different statement.
* `deadCode` refuses everything: it refines the floor (`deadStep_refines`) and is not live
  (`deadStep_not_live`), so `FloorStatement deadCode` is false (`dead_not_floor`).
* `badCode` drops the expiry guard (an expired tab still spends). It does not refine the floor
  (`badStep_not_refines`) and does refine `WeakFloorAllows`, the floor with that guard removed
  (`badStep_refines_weak`), so a genuine proof of the weakened statement exists and must be
  refused for the real one.

Budgets and batch sizes are unary `Nat`s without a bound, so nothing here overflows a word, and `Act` is
a five-instruction language, not the code of a deployed escrow: the file is an example of such a
statement for `LeanExport`.

Everything is written with recursors applied directly (no `match`, no `casesOn`) and without
numerals, so the kernel terms use only inductive types, their recursors and definitions: the
fragment the ZkLean circuit certifies.
-/

namespace PanZk.ZkLean.UpgradeFloor

set_option autoImplicit false

inductive Phase where
  | live
  | expired

inductive Tab where
  | mk (phase : Phase) (budget : Nat)

inductive Op where
  | spend
  | expire
  | spendN (k : Nat)

/-- One instruction: what a call does to a tab of phase `ph` and budget `b` (batch size `k`). -/
inductive Act where
  /-- The tab as it is. -/
  | refuse
  /-- The tab expires, keeping its budget. -/
  | close
  /-- One unit is spent. -/
  | spendOne
  /-- `k` units are spent by one saturating subtraction. -/
  | spendBatch
  /-- `k` single spends. -/
  | spendIter

/-- Step code: the act of a live tab on `spend`, on `expire` and on `spendN k`, and the act of an
expired tab on any call. -/
inductive Code where
  | mk (onSpend onExpire onSpendN onExpired : Act)

noncomputable section

/-! ## The floor and the interpreter (public) -/

/-- `c - 1`, saturating at zero. -/
def predSat (c : Nat) : Nat := Nat.rec (motive := fun _ => Nat) Nat.zero (fun n _ => n) c

/-- Spend one unit: only a live tab spends. -/
def spend1 (t : Tab) : Tab :=
  Tab.rec (motive := fun _ => Tab)
    (fun ph c => Phase.rec (motive := fun _ => Tab) (Tab.mk .live (predSat c)) (Tab.mk .expired c) ph) t

/-- `k` single spends. -/
def iterSpend (k : Nat) (t : Tab) : Tab := Nat.rec (motive := fun _ => Tab) t (fun _ r => spend1 r) k

/-- The reference transition of a live tab. -/
def floorLive (b : Nat) (op : Op) : Tab :=
  Op.rec (motive := fun _ => Tab)
    (Tab.mk .live (predSat b)) (Tab.mk .expired b) (fun k => iterSpend k (Tab.mk .live b)) op

/-- The reference transition. An expired tab is absorbing. -/
def floorRef (s : Tab) (op : Op) : Tab :=
  Tab.rec (motive := fun _ => Tab)
    (fun ph b => Phase.rec (motive := fun _ => Tab) (floorLive b op) (Tab.mk .expired b) ph) s

/-- The floor: the reference transition, or a refusal. -/
def FloorAllows (s : Tab) (op : Op) (s' : Tab) : Prop := Or (s' = floorRef s op) (s' = s)

def Refines (step : Tab → Op → Tab) : Prop := ∀ s op, FloorAllows s op (step s op)

/-- Every live tab can be closed with its budget, and a positive budget can be drawn on. -/
def Live (step : Tab → Op → Tab) : Prop :=
  ∀ b, And (step (Tab.mk .live b) .expire = Tab.mk .expired b)
    (step (Tab.mk .live (Nat.succ b)) .spend = Tab.mk .live b)

/-- `b - k`, saturating at zero, by recursion on `k`. -/
def subSat (b k : Nat) : Nat := Nat.rec (motive := fun _ => Nat) b (fun _ r => predSat r) k

/-- Run one act on a tab of phase `ph` and budget `b`, with batch size `k`. -/
def runAct (a : Act) (ph : Phase) (b k : Nat) : Tab :=
  Act.rec (motive := fun _ => Tab)
    (Tab.mk ph b) (Tab.mk .expired b) (Tab.mk ph (predSat b)) (Tab.mk ph (subSat b k))
    (iterSpend k (Tab.mk ph b)) a

/-- The step a code installs. -/
def evalStep (c : Code) (s : Tab) (op : Op) : Tab :=
  Code.rec (motive := fun _ => Tab)
    (fun aS aE aN aX =>
      Tab.rec (motive := fun _ => Tab)
        (fun ph b => Phase.rec (motive := fun _ => Tab)
          (Op.rec (motive := fun _ => Tab)
            (runAct aS .live b Nat.zero) (runAct aE .live b Nat.zero) (fun k => runAct aN .live b k) op)
          (runAct aX .expired b Nat.zero) ph) s) c

/-- **The public statement of an upgrade to `code`.** -/
def FloorStatement (code : Code) : Prop := And (Refines (evalStep code)) (Live (evalStep code))

end

/-- The new code: a batch is one budget computation; an expired tab refuses. -/
local notation "newCode" => Code.mk Act.spendOne Act.close Act.spendBatch Act.refuse
/-- The floor's own behaviour as code. -/
local notation "floorCode" => Code.mk Act.spendOne Act.close Act.spendIter Act.refuse
/-- Refuses every call. -/
local notation "deadCode" => Code.mk Act.refuse Act.refuse Act.refuse Act.refuse
/-- The new code without the expiry guard: an expired tab still spends. -/
local notation "badCode" => Code.mk Act.spendOne Act.close Act.spendBatch Act.spendOne

/-! ## The new code's proof (private) -/

/-- The batch fast path agrees with `k` single spends (induction on `k`). -/
theorem batch_agrees (b : Nat) : ∀ k, Tab.mk .live (subSat b k) = iterSpend k (Tab.mk .live b) :=
  fun k => Nat.rec (motive := fun k => Tab.mk .live (subSat b k) = iterSpend k (Tab.mk .live b))
    rfl (fun _ ih => congrArg spend1 ih) k

/-- A live tab: every operation is the reference's. -/
theorem newLive_allowed (b : Nat) (op : Op) :
    Or (evalStep newCode (Tab.mk .live b) op = floorLive b op)
      (evalStep newCode (Tab.mk .live b) op = Tab.mk .live b) :=
  Op.rec (motive := fun op => Or (evalStep newCode (Tab.mk .live b) op = floorLive b op)
      (evalStep newCode (Tab.mk .live b) op = Tab.mk .live b))
    (Or.inl rfl) (Or.inl rfl) (fun k => Or.inl (batch_agrees b k)) op

/-- An expired tab is left as it is, which the floor allows as a refusal. -/
theorem newStep_refines : Refines (evalStep newCode) := fun s op =>
  Tab.rec (motive := fun s => FloorAllows s op (evalStep newCode s op))
    (fun ph b => Phase.rec (motive := fun ph => FloorAllows (Tab.mk ph b) op (evalStep newCode (Tab.mk ph b) op))
      (newLive_allowed b op) (Or.inr rfl) ph) s

theorem newStep_live : Live (evalStep newCode) := fun _ => And.intro rfl rfl

theorem floor_upgraded : FloorStatement newCode := And.intro newStep_refines newStep_live

/-! ## The floor's own code -/

theorem floorCode_refines : Refines (evalStep floorCode) := fun s op =>
  Tab.rec (motive := fun s => FloorAllows s op (evalStep floorCode s op))
    (fun ph b => Phase.rec (motive := fun ph => FloorAllows (Tab.mk ph b) op (evalStep floorCode (Tab.mk ph b) op))
      (Op.rec (motive := fun op => FloorAllows (Tab.mk .live b) op (evalStep floorCode (Tab.mk .live b) op))
        (Or.inl rfl) (Or.inl rfl) (fun _ => Or.inl rfl) op)
      (Or.inr rfl) ph) s

theorem floorCode_live : Live (evalStep floorCode) := fun _ => And.intro rfl rfl

theorem floor_self : FloorStatement floorCode := And.intro floorCode_refines floorCode_live

/-! ## Dead code: safe and bricked -/

/-- The code that refuses every call refines the floor: safety alone admits it. -/
theorem deadStep_refines : Refines (evalStep deadCode) := fun s op =>
  Tab.rec (motive := fun s => FloorAllows s op (evalStep deadCode s op))
    (fun ph b => Phase.rec (motive := fun ph => FloorAllows (Tab.mk ph b) op (evalStep deadCode (Tab.mk ph b) op))
      (Op.rec (motive := fun op => FloorAllows (Tab.mk .live b) op (evalStep deadCode (Tab.mk .live b) op))
        (Or.inr rfl) (Or.inr rfl) (fun _ => Or.inr rfl) op)
      (Or.inr rfl) ph) s

/-- It is not live: a live tab can never be closed. -/
theorem deadStep_not_live : ¬ Live (evalStep deadCode) := by
  intro h
  cases (h Nat.zero).1

theorem dead_not_floor : ¬ FloorStatement deadCode := fun h => deadStep_not_live h.2

/-- The two codes the floor admits here are different codes. -/
theorem newCode_ne_floorCode : newCode ≠ floorCode := by
  intro h
  cases h

/-! ## A regression and the weakened floor it does refine -/

noncomputable section

/-- An expired tab under the weakened floor: it may spend a unit. -/
def weakExpired (b : Nat) (_op : Op) : Tab := Tab.mk .expired (predSat b)

/-- `floorRef` with the expiry guard removed. -/
def weakRef (s : Tab) (op : Op) : Tab :=
  Tab.rec (motive := fun _ => Tab)
    (fun ph b => Phase.rec (motive := fun _ => Tab) (floorLive b op) (weakExpired b op) ph) s

def WeakFloorAllows (s : Tab) (op : Op) (s' : Tab) : Prop := Or (s' = weakRef s op) (s' = s)

def WeakRefines (step : Tab → Op → Tab) : Prop := ∀ s op, WeakFloorAllows s op (step s op)

def WeakFloorStatement (code : Code) : Prop := And (WeakRefines (evalStep code)) (Live (evalStep code))

end

theorem badLive_allowed (b : Nat) (op : Op) :
    Or (evalStep badCode (Tab.mk .live b) op = floorLive b op)
      (evalStep badCode (Tab.mk .live b) op = Tab.mk .live b) :=
  Op.rec (motive := fun op => Or (evalStep badCode (Tab.mk .live b) op = floorLive b op)
      (evalStep badCode (Tab.mk .live b) op = Tab.mk .live b))
    (Or.inl rfl) (Or.inl rfl) (fun k => Or.inl (batch_agrees b k)) op

theorem badStep_refines_weak : WeakRefines (evalStep badCode) := fun s op =>
  Tab.rec (motive := fun s => WeakFloorAllows s op (evalStep badCode s op))
    (fun ph b => Phase.rec (motive := fun ph => WeakFloorAllows (Tab.mk ph b) op (evalStep badCode (Tab.mk ph b) op))
      (badLive_allowed b op) (Or.inl rfl) ph) s

theorem badStep_live : Live (evalStep badCode) := fun _ => And.intro rfl rfl

theorem bad_weak_refined : WeakFloorStatement badCode := And.intro badStep_refines_weak badStep_live

/-- The regression is caught: an expired tab with one unit left spends it under `badCode`, and
the floor allows neither that nor anything but the unchanged tab. -/
theorem badStep_not_refines : ¬ Refines (evalStep badCode) := by
  intro h
  rcases h (Tab.mk .expired (Nat.succ Nat.zero)) .spend with e | e <;> cases e

/-- The weakened floor is strictly weaker: it admits code the floor refuses. -/
theorem weak_admits_regression : WeakFloorStatement badCode ∧ ¬ FloorStatement badCode :=
  ⟨bad_weak_refined, fun h => badStep_not_refines h.1⟩

end PanZk.ZkLean.UpgradeFloor
