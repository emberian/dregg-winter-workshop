import PanZk.Bushel.ClockPad
import PanZk.Bushel.Escrow

/-!
# The escrow class as a `BushelProg`

`escrowProg` is `Escrow.step` written in the compiled language: one arm per
operation, each a chain of guards that refuse with the code of their reason
and a body that writes the accepted state (`PArm`, `dispatch`). The program
takes the twenty-five words of a call as its arguments and has fifty-five
cells: the fifty-one state words, then the asset and amount of the delta,
the refusal code and the number of deltas. A refused call is an accepted run
that writes its code and leaves the state cells alone; only a tag that names
no operation is rejected.

`run_words`: on every twenty-five argument words and every state, the
program's run is `step`. It is proved arm by arm from two generic facts:
`guards_run` (a chain of guards is `gate` on the values of its conditions)
and `dispatch_run` (a table of arms is `List.find?` on the tag), so adding an
operation adds one row and no proof beyond its row.

`padded` is the program padded to the small bucket, the form that is
compiled; `padded_run`, `padded_ok`, `padded_ticks`.
-/

namespace PanZk.Bushel.Escrow

open PanZk.Bushel
open PanZk.Pancake (boolWord wordCmp)

set_option autoImplicit false

/-- Twenty-five argument words, fifty-five cells. -/
def sg : ProgSig := ⟨25, 55, 8192#64⟩

/-- The environment a call starts from: its words, the state, four zero
    result cells, and the accept flag. -/
def env (c : Call) (s : St) : List W := opEnv c.words (s.cells ++ [0, 0, 0, 0])

/-! ## Slots -/

namespace Slot

/-- Operand `i` of the call. -/
abbrev p (i : Nat) : BExp := .var (8 + i)
abbrev tag : BExp := .var 0
abbrev caller : BExp := .var 1
abbrev actor : BExp := .var 2
abbrev floor : BExp := .var 3
abbrev ceil : BExp := .var 4
abbrev era : BExp := .var 5
abbrev cseq : BExp := .var 6
abbrev co : BExp := .var 7
abbrev asset : BExp := .var 25
abbrev budget : BExp := .var 26
abbrev expiry : BExp := .var 28
abbrev grace : BExp := .var 27
abbrev settled : BExp := .var 29
abbrev closed : BExp := .var 30
abbrev payer : BExp := .var 31
abbrev payee : BExp := .var 32
abbrev seq : BExp := .var 33
abbrev held : BExp := .var 34
abbrev heldAt : BExp := .var 35
abbrev frozen : BExp := .var 36
abbrev controller : BExp := .var 37
abbrev pwTicks : BExp := .var 52
abbrev pwMax : BExp := .var 53
abbrev pwFee : BExp := .var 54
abbrev pwStep : BExp := .var 55

end Slot

open Slot

/-! ## Guards -/

/-- A guard: comparisons of words joined by `and` and `or`. -/
inductive G where
  | cmp (c : PanZk.Pancake.Cmp) (a b : BExp)
  | and (a b : G)
  | or (a b : G)

namespace G

abbrev eq (a b : BExp) : G := .cmp .Equal a b
abbrev ne (a b : BExp) : G := .cmp .NotEqual a b
/-- Unsigned `a < b`. -/
abbrev ltu (a b : BExp) : G := .cmp .Lower a b
/-- Unsigned `a ≤ b`. -/
abbrev le (a b : BExp) : G := .cmp .NotLower b a

/-- The word expression of a guard: `1` when it holds, `0` when not. -/
def exp : G → BExp
  | .cmp c a b => .cmp c a b
  | .and a b => .and a.exp b.exp
  | .or a b => .or a.exp b.exp

/-- Whether a guard holds in an environment. -/
def val (e : List W) : G → Bool
  | .cmp c a b => wordCmp c (a.eval e) (b.eval e)
  | .and a b => a.val e && b.val e
  | .or a b => a.val e || b.val e

/-- The guard's word is the value of the guard. -/
theorem eval_exp (e : List W) : ∀ g : G, g.exp.eval e = boolWord (g.val e)
  | .cmp _ _ _ => rfl
  | .and a b => by
    show a.exp.eval e &&& b.exp.eval e = _
    rw [eval_exp e a, eval_exp e b]
    show _ = boolWord (a.val e && b.val e)
    cases a.val e <;> cases b.val e <;> rfl
  | .or a b => by
    show a.exp.eval e ||| b.exp.eval e = _
    rw [eval_exp e a, eval_exp e b]
    show _ = boolWord (a.val e || b.val e)
    cases a.val e <;> cases b.val e <;> rfl

/-- The conjunction of guards, nested as `&&` nests. -/
def all : List G → G
  | [] => .cmp .Equal (.lit 0) (.lit 0)
  | g :: r => r.foldl .and g

/-- The disjunction of guards, nested as `||` nests. -/
def any : List G → G
  | [] => .cmp .NotEqual (.lit 0) (.lit 0)
  | g :: r => r.foldl .or g

end G

/-- Write a refusal code and accept: a refused call is a recorded result. -/
def refuseP (y : Why) : BushelProg := .block (.set 78 (.const y.code)) .accept

/-- A chain of guards: the first that does not hold refuses with its
    reason, and a call that passes them all continues with `k`. -/
def guards : List (G × Why) → BushelProg → BushelProg
  | [], k => k
  | g :: gs, k => .ite g.1.exp (guards gs k) (refuseP g.2)

/-- The checks a chain of guards makes in an environment. -/
def checksOf (gs : List (G × Why)) (e : List W) : List (Bool × Why) :=
  gs.map fun g => (g.1.val e, g.2)

/-- **A chain of guards is `gate` on its checks**: the first failing check's
    refusal cells, or the continuation's result. -/
theorem guards_run (gs : List (G × Why)) (k : BushelProg) (e : List W) :
    ((guards gs k).run sg e).1 =
      gate (fun y => some (cellsOf sg (e.set 78 y.code))) (checksOf gs e) (k.run sg e).1 := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    show (if g.1.exp.eval e = 0 then (refuseP g.2).run sg e else (guards gs k).run sg e).1 =
      gate _ ((g.1.val e, g.2) :: checksOf gs e) _
    rw [G.eval_exp]
    cases hb : g.1.val e with
    | false =>
      have z : boolWord false = 0 := rfl
      rw [z, ite_eq_left rfl]
      simp only [gate, Bool.false_eq_true, ↓reduceIte]
      rfl
    | true =>
      have o : ¬ boolWord true = 0 := by decide
      rw [ite_eq_right o, ih]
      simp only [gate, ↓reduceIte]

open Lean Elab Tactic Meta in
/-- Close an equation by reflexivity, checked by the kernel alone. The
    equations here evaluate a program on a symbolic state of eighty-one
    slots; the kernel does that at once and the elaborator's unifier does
    not. A wrong equation is reported when the declaration is checked. -/
elab "kernel_rfl" : tactic => do
  let goal ← getMainGoal
  let t ← goal.getType'
  let some (α, lhs, _) := t.eq? | throwError "kernel_rfl: the goal is not an equation"
  goal.assign (mkApp2 (mkConst ``Eq.refl [← getLevel α]) α lhs)

/-! ## Arms -/

/-- One operation of the program: its tag, its guards and the body of an
    accepted call. -/
structure PArm where
  tag : Nat
  gs : List (G × Why)
  body : BBody

def PArm.prog (a : PArm) : BushelProg := guards a.gs (.block a.body .accept)

/-- The arm whose tag the call names, or `reject`. -/
def dispatch : List PArm → BushelProg
  | [] => .reject
  | a :: r => .ite (.eq (.var 0) (.lit a.tag)) a.prog (dispatch r)

/-- Assign slots in order. -/
def sets : List (Nat × BExp) → BBody
  | [] => .skip
  | a :: r => .seq (.set a.1 a.2) (sets r)

/-- **One arm computes one operation**: its guards make the operation's
    checks at the call's environment, and its body writes the cells of the
    accepted result. -/
theorem arm_run (pa : PArm) (sa : Arm) (c : Call) (s : St)
    (gl : checksOf pa.gs (env c s) = sa.checks c s)
    (bl : cellsOf sg (pa.body.run (env c s)).1 = (sa.ok c s).cells) :
    (pa.prog.run sg (env c s)).1 = some (sa.run c s).cells := by
  unfold PArm.prog Arm.run
  rw [guards_run, gl]
  refine Eq.trans ?_
    (gate_map (fun r : Result => some r.cells) (refuse s) (sa.checks c s) (sa.ok c s)).symm
  have refused : (fun y : Why => some (cellsOf sg ((env c s).set 78 y.code))) =
      fun y => some (refuse s y).cells := funext fun _ => by kernel_rfl
  show gate (fun y => some (cellsOf sg ((env c s).set 78 y.code))) _
      (some (cellsOf sg (pa.body.run (env c s)).1)) =
    gate (fun y => some (refuse s y).cells) _ (some (sa.ok c s).cells)
  rw [refused, bl]

/-- Two lists related entry by entry. -/
inductive Linked {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : Linked R [] []
  | cons {a b l m} : R a b → Linked R l m → Linked R (a :: l) (b :: m)

/-- **A table of arms is the step's table.** When the arms carry the tags of
    the operations in order and each computes its operation, the dispatch
    computes `find?` on the call's tag. -/
theorem dispatch_run (pas : List PArm) (sas : List (W × Arm)) (c : Call) (s : St)
    (link : Linked (fun pa sa => BitVec.ofNat 64 pa.tag = sa.1 ∧
      (pa.prog.run sg (env c s)).1 = some (sa.2.run c s).cells) pas sas) :
    ((dispatch pas).run sg (env c s)).1 =
      ((sas.find? fun a => c.tag == a.1).map fun a => a.2.run c s).map Result.cells := by
  induction link with
  | nil => rfl
  | @cons pa sa pas sas h _ ih =>
    obtain ⟨tag, run⟩ := h
    show (if boolWord (c.tag == BitVec.ofNat 64 pa.tag) = 0 then (dispatch pas).run sg (env c s)
      else pa.prog.run sg (env c s)).1 = _
    rw [tag, List.find?_cons]
    cases hb : c.tag == sa.1 with
    | false =>
      have z : boolWord false = 0 := rfl
      rw [z, ite_eq_left rfl, ih]
    | true =>
      have o : ¬ boolWord true = 0 := by decide
      rw [ite_eq_right o, run]
      rfl

/-- Prove one row of the table: the guards and the body, each by
    evaluation. -/
macro "arm_link" : tactic =>
  `(tactic| exact arm_run _ _ _ _ (by kernel_rfl) (by kernel_rfl))

/-! ## The operations -/

def liveG : List (G × Why) :=
  [(G.ne seq (.lit 0), .vacant), (G.eq cseq seq, .staleSeq), (G.ne seq (.const maxW), .exhausted),
   (G.eq frozen (.lit 0), .frozen)]

def heldG : List (G × Why) :=
  [(G.any [G.eq held (.lit 0), G.eq caller payer, G.eq caller payee], .needsAnchor),
   (G.any [G.eq held (.lit 0), G.eq era heldAt], .heldEra)]

/-- The next sequence number. -/
def bump : Nat × BExp := (33, .add seq (.lit 1))

/-- `m * f` fits a word (`mulFitsW`). -/
def mulFitsE (m f : BExp) : G :=
  G.all [G.eq (.shr (.mul m (.shr f 32)) 32) (.lit 0),
    G.le (.shl (.mul m (.shr f 32)) 32)
      (.add (.shl (.mul m (.shr f 32)) 32) (.mul m (.shr (.shl f 32) 32)))]

/-- Operands `at .. at + n - 1` are the cells in slots `slot ..`. -/
def isE (n at_ slot : Nat) : G :=
  G.all ((List.range n).map fun i => G.eq (p (at_ + i)) (.var (slot + i)))

/-- Copy operands `at .. at + n - 1` to slots `slot ..`. -/
def load (n at_ slot : Nat) : List (Nat × BExp) :=
  (List.range n).map fun i => (slot + i, p (at_ + i))

/-- Zero slots `slot .. slot + n - 1`. -/
def clear (n slot : Nat) : List (Nat × BExp) :=
  (List.range n).map fun i => (slot + i, .lit 0)

def settleP : PArm where
  tag := 0
  gs := liveG ++ heldG ++
    [(G.all [G.eq caller payee, G.eq actor payer], .unauthorizedCaller),
     (G.eq closed (.lit 0), .alreadyClosed),
     (G.ltu settled (p 0), .staleTick),
     (G.all [G.le (p 0) budget, G.le floor settled, G.le (p 0) ceil], .budgetExceeded)]
  body := sets [(76, asset), (77, .sub (.lit 0) (.sub (p 0) settled)), (29, p 0), bump,
    (79, .lit 1)]

def rollP : PArm where
  tag := 1
  gs := liveG ++ heldG ++
    [(G.eq actor payer, .unauthorizedCaller),
     (G.eq closed (.lit 0), .alreadyClosed),
     (G.le expiry (p 0), .expiryRegress)]
  body := sets [(28, p 0), bump]

def expireP : PArm where
  tag := 2
  gs := liveG ++
    [(G.eq actor payer, .unauthorizedCaller),
     (G.eq closed (.lit 0), .alreadyClosed),
     (G.all [G.le expiry era, G.le grace (.sub era expiry)], .graceNotElapsed)]
  body := sets [(76, asset), (77, .sub (.lit 0) (.sub budget settled)), (30, .lit 1), bump,
    (79, .lit 1)]

def openP : PArm where
  tag := 3
  gs :=
    [(G.eq seq (.lit 0), .occupied), (G.eq cseq (.lit 0), .staleSeq),
     (G.eq actor (p 4), .unauthorizedCaller),
     (G.ltu (p 1) (.lit 9223372036854775808), .badParams)]
  body := sets ([(25, p 0), (26, p 1), (27, p 2), (28, p 3), (29, .lit 0), (30, .lit 0),
      (31, p 4), (32, p 5), (33, .lit 1), (34, .lit 0), (35, .lit 0), (36, .lit 0), (37, p 6)] ++
    load 7 7 38 ++ clear 7 45 ++ clear 16 52 ++ [(76, p 0), (77, p 1), (79, .lit 1)])

def holdP : PArm where
  tag := 4
  gs := liveG ++
    [(G.any [G.eq caller payer, G.eq caller payee], .unauthorizedCaller),
     (G.eq held (.lit 0), .held),
     (G.eq pwMax (.lit 0), .pinned)]
  body := sets [(34, .lit 1), (35, era), bump]

def releaseP : PArm where
  tag := 5
  gs := liveG ++
    [(G.ne held (.lit 0), .notHeld),
     (G.any [G.all [G.eq caller payer, G.eq co payee], G.all [G.eq caller payee, G.eq co payer]],
       .notUnanimous)]
  body := sets [(34, .lit 0), (35, .lit 0), bump]

def freezeP : PArm where
  tag := 6
  gs := liveG ++
    [(G.any [G.eq actor controller, G.eq actor payer], .unauthorizedCaller),
     (G.eq pwMax (.lit 0), .pinned)]
  body := sets ([(36, .lit 1)] ++ load 7 0 45 ++ [bump])

def activateP : PArm where
  tag := 7
  gs :=
    [(G.ne seq (.lit 0), .vacant), (G.eq cseq seq, .staleSeq), (G.ne seq (.const maxW), .exhausted),
     (G.ne frozen (.lit 0), .notFrozen),
     (isE 7 0 38, .sourceMismatch)]
  body := sets (((List.range 7).map fun i => (38 + i, BExp.var (45 + i))) ++ clear 7 45 ++
    [(36, .lit 0), bump])

def migrateP : PArm where
  tag := 8
  gs := liveG ++
    [(G.any [G.eq actor controller, G.eq actor payer], .unauthorizedCaller)]
  body := sets (load 7 0 38 ++ [bump])

def pinP : PArm where
  tag := 9
  gs := liveG ++
    [(G.eq held (.lit 0), .held),
     (G.eq actor payer, .unauthorizedCaller),
     (G.eq closed (.lit 0), .alreadyClosed),
     (G.eq pwMax (.lit 0), .pinned),
     (G.all [G.eq (p 15) payer, G.eq (p 16) payee], .anchorMismatch),
     (G.all [G.ne (p 12) (.lit 0), G.le (p 12) (.const maxTicks), G.ne (p 13) (.lit 0),
        G.ne (p 14) (.lit 0),
        G.ne (.or (.or (.or (p 0) (p 1)) (p 2)) (p 3)) (.lit 0),
        G.ne (.or (.or (.or (p 8) (p 9)) (p 10)) (p 11)) (.lit 0),
        mulFitsE (p 12) (p 13), G.le settled budget,
        G.le (.mul (p 12) (p 13)) (.sub budget settled)], .badParams)]
  body := sets ([(52, .lit 0), (53, p 12), (54, p 13), (55, p 14)] ++ load 12 0 56 ++ [bump])

def voucherP : PArm where
  tag := 10
  gs := liveG ++
    [(G.eq held (.lit 0), .held),
     (G.eq closed (.lit 0), .alreadyClosed),
     (G.ne pwMax (.lit 0), .notPinned),
     (G.any [G.eq caller payee, G.eq co payee], .unauthorizedCaller),
     (G.all [isE 4 5 56, isE 4 9 60, isE 4 13 64], .anchorMismatch),
     (G.all [G.ne (p 0) (.lit 0), G.ltu (p 0) (.lit 4294967296), G.le pwTicks pwMax,
        G.le (p 0) (.sub pwMax pwTicks)], .staleOrOutOfRange),
     (G.le (p 0) pwStep, .stepTooLarge),
     (G.all [mulFitsE (p 0) pwFee, G.le settled budget,
        G.le (.mul (p 0) pwFee) (.sub budget settled)], .budgetExceeded),
     (G.ne (.mul (p 0) pwFee) (.lit 0), .staleTick)]
  body := sets ([(76, asset), (77, .sub (.lit 0) (.mul (p 0) pwFee)),
      (29, .add settled (.mul (p 0) pwFee)), (52, .add pwTicks (p 0))] ++ load 4 1 64 ++
    [bump, (79, .lit 1)])

/-- The arms, in the order of `Escrow.arms`. -/
def parms : List PArm :=
  [settleP, rollP, expireP, openP, holdP, releaseP, freezeP, activateP, migrateP, pinP, voucherP]

/-- **The escrow class.** -/
def escrowProg : BushelProg := dispatch parms

theorem settle_run (c : Call) (s : St) :
    (settleP.prog.run sg (env c s)).1 = some (settle.run c s).cells := by arm_link

theorem roll_run (c : Call) (s : St) :
    (rollP.prog.run sg (env c s)).1 = some (roll.run c s).cells := by arm_link

theorem expire_run (c : Call) (s : St) :
    (expireP.prog.run sg (env c s)).1 = some (expire.run c s).cells := by arm_link

theorem open_run (c : Call) (s : St) :
    (openP.prog.run sg (env c s)).1 = some (open_.run c s).cells := by arm_link

theorem hold_run (c : Call) (s : St) :
    (holdP.prog.run sg (env c s)).1 = some (hold.run c s).cells := by arm_link

theorem release_run (c : Call) (s : St) :
    (releaseP.prog.run sg (env c s)).1 = some (release.run c s).cells := by arm_link

theorem freeze_run (c : Call) (s : St) :
    (freezeP.prog.run sg (env c s)).1 = some (freeze.run c s).cells := by arm_link

theorem activate_run (c : Call) (s : St) :
    (activateP.prog.run sg (env c s)).1 = some (activate.run c s).cells := by arm_link

theorem migrate_run (c : Call) (s : St) :
    (migrateP.prog.run sg (env c s)).1 = some (migrate.run c s).cells := by arm_link

theorem pin_run (c : Call) (s : St) :
    (pinP.prog.run sg (env c s)).1 = some (pin.run c s).cells := by arm_link

theorem voucher_run (c : Call) (s : St) :
    (voucherP.prog.run sg (env c s)).1 = some (voucher.run c s).cells := by arm_link

/-- **The program computes the step**, for every twenty-five argument words
    and every state: it accepts exactly the calls whose tag names an
    operation, and commits the cells of `step`'s result, the refusal code
    included. -/
theorem run_words (c : Call) (s : St) :
    (escrowProg.run sg (env c s)).1 = (step c s).map Result.cells :=
  dispatch_run parms arms c s
    (.cons ⟨rfl, settle_run c s⟩ <| .cons ⟨rfl, roll_run c s⟩ <| .cons ⟨rfl, expire_run c s⟩ <|
     .cons ⟨rfl, open_run c s⟩ <| .cons ⟨rfl, hold_run c s⟩ <| .cons ⟨rfl, release_run c s⟩ <|
     .cons ⟨rfl, freeze_run c s⟩ <| .cons ⟨rfl, activate_run c s⟩ <|
     .cons ⟨rfl, migrate_run c s⟩ <| .cons ⟨rfl, pin_run c s⟩ <|
     .cons ⟨rfl, voucher_run c s⟩ .nil)

/-! ## The compiled form -/

/-- The program padded to the small bucket: every run takes three ticks
    after the entry call. This is the program whose circuit is emitted. -/
def padded : BushelProg := padProg .small escrowProg

theorem escrow_ok : escrowProg.ok sg = true := by decide +kernel

theorem padded_ok : padded.ok sg = true := padProg_ok _ _ _ escrow_ok

theorem padded_run (e : List W) :
    padded.run sg e = ((escrowProg.run sg e).1, (escrowProg.run sg e).2.1, 3) :=
  BushelProg.padTo_run sg escrowProg 3 e (by decide +kernel)

/-- Every run fits the fuel of the small bucket. -/
theorem padded_ticks (e : List W) : 1 + (padded.run sg e).2.2 ≤ (4#64 : BitVec 64).toNat := by
  rw [padded_run]
  show 1 + 3 ≤ 4
  decide

/-- The scratch slots of the compiled program: the cells' field slots, the
    accept flag and two temporaries. -/
theorem padded_tmp : progTmp sg padded = 58 := by
  unfold progTmp padded padProg
  rw [BushelProg.padTo_need]
  decide +kernel

#assert_std_axioms guards_run arm_run dispatch_run run_words padded_ok padded_run padded_tmp

end PanZk.Bushel.Escrow
