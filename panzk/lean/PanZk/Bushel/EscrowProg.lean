import PanZk.Bushel.ClockPad
import PanZk.Bushel.Escrow

/-!
# The escrow class as a `BushelProg`

`escrowProg` is `Escrow.step` written in the compiled language with the
class kit (`PanZk.Bushel.ClassKit`): one arm per operation, each a chain of
guards that refuse with the code of their reason and a body that writes the
accepted state. The program takes the twenty-five words of a call as its
arguments and has fifty-five cells: the fifty-one state words, then the
asset and amount of the delta, the refusal code and the number of deltas. A
refused call is an accepted run that writes its code and leaves the state
cells alone; only a tag that names no operation is rejected.

`run_words`: on every twenty-five argument words and every state, the
program's run is `step`. Each operation's row is two equations closed by
evaluation (`arm_link`), so adding an operation adds one row.

`padded` is the program padded to the small bucket, the form that is
compiled; `padded_run`, `padded_ok`, `padded_ticks`.
-/

namespace PanZk.Bushel.Escrow

open PanZk.Bushel
open PanZk.Bushel.Kit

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

/-- The escrow's two sides: its refusal code lives in slot `78`. -/
def shape : Shape Call St Result Why where
  sg := sg
  why := 78
  code := Why.code
  env := env
  cells := Result.cells
  refuse := refuse
  tag := Call.tag
  tag_env := fun _ _ => rfl
  refuse_cells := fun _ _ _ => by kernel_rfl

/-! ## The operations -/

def liveG : List (G × Why) :=
  [(G.ne seq (.lit 0), .vacant), (G.eq cseq seq, .staleSeq), (G.ne seq (.const maxW), .exhausted),
   (G.eq frozen (.lit 0), .frozen)]

def heldG : List (G × Why) :=
  [(G.any [G.eq held (.lit 0), G.eq caller payer, G.eq caller payee], .needsAnchor),
   (G.any [G.eq held (.lit 0), G.eq era heldAt], .heldEra)]

/-- The next sequence number. -/
def bump : Nat × BExp := (33, .add seq (.lit 1))

/-- Operands `at .. at + n - 1` are the cells in slots `slot ..`. -/
def isE (n at_ slot : Nat) : G :=
  G.all ((List.range n).map fun i => G.eq (p (at_ + i)) (.var (slot + i)))

/-- Copy operands `at .. at + n - 1` to slots `slot ..`. -/
def load (n at_ slot : Nat) : List (Nat × BExp) :=
  (List.range n).map fun i => (slot + i, p (at_ + i))

/-- Zero slots `slot .. slot + n - 1`. -/
def clear (n slot : Nat) : List (Nat × BExp) :=
  (List.range n).map fun i => (slot + i, .lit 0)

def settleP : PArm Why where
  tag := 0
  gs := liveG ++ heldG ++
    [(G.all [G.eq caller payee, G.eq actor payer], .unauthorizedCaller),
     (G.eq closed (.lit 0), .alreadyClosed),
     (G.ltu settled (p 0), .staleTick),
     (G.all [G.le (p 0) budget, G.le floor settled, G.le (p 0) ceil], .budgetExceeded)]
  body := sets [(76, asset), (77, .sub (.lit 0) (.sub (p 0) settled)), (29, p 0), bump,
    (79, .lit 1)]

def rollP : PArm Why where
  tag := 1
  gs := liveG ++ heldG ++
    [(G.eq actor payer, .unauthorizedCaller),
     (G.eq closed (.lit 0), .alreadyClosed),
     (G.le expiry (p 0), .expiryRegress)]
  body := sets [(28, p 0), bump]

def expireP : PArm Why where
  tag := 2
  gs := liveG ++
    [(G.eq actor payer, .unauthorizedCaller),
     (G.eq closed (.lit 0), .alreadyClosed),
     (G.all [G.le expiry era, G.le grace (.sub era expiry)], .graceNotElapsed)]
  body := sets [(76, asset), (77, .sub (.lit 0) (.sub budget settled)), (30, .lit 1), bump,
    (79, .lit 1)]

def openP : PArm Why where
  tag := 3
  gs :=
    [(G.eq seq (.lit 0), .occupied), (G.eq cseq (.lit 0), .staleSeq),
     (G.eq actor (p 4), .unauthorizedCaller),
     (G.ltu (p 1) (.lit 9223372036854775808), .badParams)]
  body := sets ([(25, p 0), (26, p 1), (27, p 2), (28, p 3), (29, .lit 0), (30, .lit 0),
      (31, p 4), (32, p 5), (33, .lit 1), (34, .lit 0), (35, .lit 0), (36, .lit 0), (37, p 6)] ++
    load 7 7 38 ++ clear 7 45 ++ clear 16 52 ++ [(76, p 0), (77, p 1), (79, .lit 1)])

def holdP : PArm Why where
  tag := 4
  gs := liveG ++
    [(G.any [G.eq caller payer, G.eq caller payee], .unauthorizedCaller),
     (G.eq held (.lit 0), .held),
     (G.eq pwMax (.lit 0), .pinned)]
  body := sets [(34, .lit 1), (35, era), bump]

def releaseP : PArm Why where
  tag := 5
  gs := liveG ++
    [(G.ne held (.lit 0), .notHeld),
     (G.any [G.all [G.eq caller payer, G.eq co payee], G.all [G.eq caller payee, G.eq co payer]],
       .notUnanimous)]
  body := sets [(34, .lit 0), (35, .lit 0), bump]

def freezeP : PArm Why where
  tag := 6
  gs := liveG ++
    [(G.any [G.eq actor controller, G.eq actor payer], .unauthorizedCaller),
     (G.eq pwMax (.lit 0), .pinned)]
  body := sets ([(36, .lit 1)] ++ load 7 0 45 ++ [bump])

def activateP : PArm Why where
  tag := 7
  gs :=
    [(G.ne seq (.lit 0), .vacant), (G.eq cseq seq, .staleSeq), (G.ne seq (.const maxW), .exhausted),
     (G.ne frozen (.lit 0), .notFrozen),
     (isE 7 0 38, .sourceMismatch)]
  body := sets (((List.range 7).map fun i => (38 + i, BExp.var (45 + i))) ++ clear 7 45 ++
    [(36, .lit 0), bump])

def migrateP : PArm Why where
  tag := 8
  gs := liveG ++
    [(G.any [G.eq actor controller, G.eq actor payer], .unauthorizedCaller)]
  body := sets (load 7 0 38 ++ [bump])

def pinP : PArm Why where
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
        G.mulFits (p 12) (p 13), G.le settled budget,
        G.le (.mul (p 12) (p 13)) (.sub budget settled)], .badParams)]
  body := sets ([(52, .lit 0), (53, p 12), (54, p 13), (55, p 14)] ++ load 12 0 56 ++ [bump])

def voucherP : PArm Why where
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
     (G.all [G.mulFits (p 0) pwFee, G.le settled budget,
        G.le (.mul (p 0) pwFee) (.sub budget settled)], .budgetExceeded),
     (G.ne (.mul (p 0) pwFee) (.lit 0), .staleTick)]
  body := sets ([(76, asset), (77, .sub (.lit 0) (.mul (p 0) pwFee)),
      (29, .add settled (.mul (p 0) pwFee)), (52, .add pwTicks (p 0))] ++ load 4 1 64 ++
    [bump, (79, .lit 1)])

/-- The arms, in the order of `Escrow.arms`. -/
def parms : List (PArm Why) :=
  [settleP, rollP, expireP, openP, holdP, releaseP, freezeP, activateP, migrateP, pinP, voucherP]

/-- **The escrow class.** -/
def escrowProg : BushelProg := dispatch shape parms

theorem settle_run (c : Call) (s : St) :
    ((settleP.prog shape).run sg (env c s)).1 = some (settle.run refuse c s).cells := by
  arm_link shape

theorem roll_run (c : Call) (s : St) :
    ((rollP.prog shape).run sg (env c s)).1 = some (roll.run refuse c s).cells := by
  arm_link shape

theorem expire_run (c : Call) (s : St) :
    ((expireP.prog shape).run sg (env c s)).1 = some (expire.run refuse c s).cells := by
  arm_link shape

theorem open_run (c : Call) (s : St) :
    ((openP.prog shape).run sg (env c s)).1 = some (open_.run refuse c s).cells := by
  arm_link shape

theorem hold_run (c : Call) (s : St) :
    ((holdP.prog shape).run sg (env c s)).1 = some (hold.run refuse c s).cells := by
  arm_link shape

theorem release_run (c : Call) (s : St) :
    ((releaseP.prog shape).run sg (env c s)).1 = some (release.run refuse c s).cells := by
  arm_link shape

theorem freeze_run (c : Call) (s : St) :
    ((freezeP.prog shape).run sg (env c s)).1 = some (freeze.run refuse c s).cells := by
  arm_link shape

theorem activate_run (c : Call) (s : St) :
    ((activateP.prog shape).run sg (env c s)).1 = some (activate.run refuse c s).cells := by
  arm_link shape

theorem migrate_run (c : Call) (s : St) :
    ((migrateP.prog shape).run sg (env c s)).1 = some (migrate.run refuse c s).cells := by
  arm_link shape

theorem pin_run (c : Call) (s : St) :
    ((pinP.prog shape).run sg (env c s)).1 = some (pin.run refuse c s).cells := by
  arm_link shape

theorem voucher_run (c : Call) (s : St) :
    ((voucherP.prog shape).run sg (env c s)).1 = some (voucher.run refuse c s).cells := by
  arm_link shape

/-- **The program computes the step**, for every twenty-five argument words
    and every state: it accepts exactly the calls whose tag names an
    operation, and commits the cells of `step`'s result, the refusal code
    included. -/
theorem run_words (c : Call) (s : St) :
    (escrowProg.run sg (env c s)).1 = (step c s).map Result.cells :=
  dispatch_run shape parms arms c s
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

#assert_std_axioms run_words padded_ok padded_run padded_tmp

end PanZk.Bushel.Escrow
