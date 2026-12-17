import PanZk.Bushel.ClockPad
import PanZk.Bushel.Escrow

/-!
# The escrow class as a `BushelProg`

`escrowProg` is `Escrow.step` written in the compiled language with the
class kit (`PanZk.Bushel.ClassKit`): one arm per operation, each a chain of
guards that refuse with the code of their reason and a body that writes the
accepted state. The program takes the thirty words of a call as its
arguments and has fifty-five cells: the fifty-one state words, then the
asset and amount of the delta, the refusal code and the number of deltas. A
refused call is an accepted run that writes its code and leaves the state
cells alone; only a tag that names no operation is rejected.

`run_words`: on every thirty argument words and every state, the
program's run is `step`. Each operation's row is two equations closed by
evaluation (`arm_link`), so adding an operation adds one row.

`padded` is the program padded to the small bucket, the form that is
compiled; `escrow_ok` and `escrow_ticks` are the two facts `Kit.Class` needs
of it.
-/

namespace PanZk.Bushel.Escrow

open PanZk.Bushel
open PanZk.Bushel.Kit

set_option autoImplicit false

/-- Thirty argument words, fifty-five cells. -/
def sg : ProgSig := ⟨30, 55, 8192#64⟩

/-- The environment a call starts from: its words, the state, four zero
    result cells, and the accept flag. -/
def env (c : Call) (s : St) : List W := opEnv c.words (s.cells ++ [0, 0, 0, 0])

/-! ## Slots

Slots `0 .. 29` are the call. Cell `j` is slot `30 + j`: the state in the
order of `St.cells` (`self` at `73 .. 80`), then the delta's asset `81` and
amount `82`, the refusal code `83` and the number of deltas `84`. -/

namespace Slot

/-- Operand `i` of the call. -/
abbrev p (i : Nat) : BExp := opnd i
abbrev tag : BExp := .var 0
abbrev caller : BExp := .var 1
abbrev actor : BExp := .var 2
abbrev floor : BExp := .var 3
abbrev ceil : BExp := .var 4
abbrev era : BExp := .var 5
abbrev cseq : BExp := .var 6
abbrev co : BExp := .var 7
abbrev asset : BExp := .var 30
abbrev budget : BExp := .var 31
abbrev grace : BExp := .var 32
abbrev expiry : BExp := .var 33
abbrev settled : BExp := .var 34
abbrev closed : BExp := .var 35
abbrev payer : BExp := .var 36
abbrev payee : BExp := .var 37
abbrev seq : BExp := .var 38
abbrev held : BExp := .var 39
abbrev heldAt : BExp := .var 40
abbrev frozen : BExp := .var 41
abbrev controller : BExp := .var 42
abbrev pwTicks : BExp := .var 57
abbrev pwMax : BExp := .var 58
abbrev pwFee : BExp := .var 59
abbrev pwStep : BExp := .var 60

end Slot

open Slot

/-- The escrow's two sides: its refusal code lives in slot `83`. -/
def shape : Shape Call St Result Why where
  sg := sg
  why := 83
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
def bump : Nat × BExp := (38, .add seq (.lit 1))

def settleP : PArm Why where
  tag := 0
  gs := liveG ++ heldG ++
    [(G.all [G.eq caller payee, G.eq actor payer], .unauthorizedCaller),
     (G.eq closed (.lit 0), .alreadyClosed),
     (G.ltu settled (p 0), .staleTick),
     (G.all [G.le (p 0) budget, G.le floor settled, G.le (p 0) ceil], .budgetExceeded)]
  body := sets [(81, asset), (82, .sub (.lit 0) (.sub (p 0) settled)), (34, p 0), bump,
    (84, .lit 1)]

def rollP : PArm Why where
  tag := 1
  gs := liveG ++ heldG ++
    [(G.eq actor payer, .unauthorizedCaller),
     (G.eq closed (.lit 0), .alreadyClosed),
     (G.le expiry (p 0), .expiryRegress)]
  body := sets [(33, p 0), bump]

def expireP : PArm Why where
  tag := 2
  gs := liveG ++
    [(G.eq actor payer, .unauthorizedCaller),
     (G.eq closed (.lit 0), .alreadyClosed),
     (G.all [G.le expiry era, G.le grace (.sub era expiry)], .graceNotElapsed)]
  body := sets [(81, asset), (82, .sub (.lit 0) (.sub budget settled)), (35, .lit 1), bump,
    (84, .lit 1)]

def openP : PArm Why where
  tag := 3
  gs :=
    [(G.eq seq (.lit 0), .occupied), (G.eq cseq (.lit 0), .staleSeq),
     (G.eq actor (p 4), .unauthorizedCaller),
     (G.all [G.ltu (p 1) (.lit 9223372036854775808), G.ne (anyAt 23) (.lit 0)], .badParams)]
  body := sets ([(30, p 0), (31, p 1), (32, p 2), (33, p 3), (34, .lit 0), (35, .lit 0),
      (36, p 4), (37, p 5), (38, .lit 1), (39, .lit 0), (40, .lit 0), (41, .lit 0), (42, p 6)] ++
    load 7 7 43 ++ clear 7 50 ++ clear 16 57 ++ load 8 14 73 ++
    [(81, p 0), (82, p 1), (84, .lit 1)])

def holdP : PArm Why where
  tag := 4
  gs := liveG ++
    [(G.any [G.eq caller payer, G.eq caller payee], .unauthorizedCaller),
     (G.eq held (.lit 0), .held),
     (G.eq pwMax (.lit 0), .pinned)]
  body := sets [(39, .lit 1), (40, era), bump]

def releaseP : PArm Why where
  tag := 5
  gs := liveG ++
    [(G.ne held (.lit 0), .notHeld),
     (G.any [G.all [G.eq caller payer, G.eq co payee], G.all [G.eq caller payee, G.eq co payer]],
       .notUnanimous)]
  body := sets [(39, .lit 0), (40, .lit 0), bump]

def freezeP : PArm Why where
  tag := 6
  gs := liveG ++
    [(G.any [G.eq actor controller, G.eq actor payer], .unauthorizedCaller),
     (G.eq pwMax (.lit 0), .pinned)]
  body := sets ([(41, .lit 1)] ++ load 7 0 50 ++ [bump])

def activateP : PArm Why where
  tag := 7
  gs :=
    [(G.ne seq (.lit 0), .vacant), (G.eq cseq seq, .staleSeq), (G.ne seq (.const maxW), .exhausted),
     (G.ne frozen (.lit 0), .notFrozen),
     (isE 7 0 43, .sourceMismatch)]
  body := sets (copy 7 50 43 ++ clear 7 50 ++ [(41, .lit 0), bump])

def migrateP : PArm Why where
  tag := 8
  gs := liveG ++
    [(G.any [G.eq actor controller, G.eq actor payer], .unauthorizedCaller)]
  body := sets (load 7 0 43 ++ [bump])

/-- The two half-products an arm binds, as slots `86` and `87`. -/
abbrev hi : BExp := .var 86
abbrev lo : BExp := .var 87

def pinP : PArm Why where
  tag := 9
  lets := [mulHi (p 12) (p 13), mulLo (p 12) (p 13)]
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
        G.mulFits hi lo, G.le settled budget,
        G.le (mulOf hi lo) (.sub budget settled)], .badParams)]
  body := sets ([(57, .lit 0), (58, p 12), (59, p 13), (60, p 14)] ++ load 12 0 61 ++ [bump])

def voucherP : PArm Why where
  tag := 10
  lets := [mulHi (p 0) pwFee, mulLo (p 0) pwFee]
  gs := liveG ++
    [(G.eq held (.lit 0), .held),
     (G.eq closed (.lit 0), .alreadyClosed),
     (G.ne pwMax (.lit 0), .notPinned),
     (G.any [G.eq caller payee, G.eq co payee], .unauthorizedCaller),
     (G.all [isE 4 5 61, isE 4 9 65, isE 4 13 69], .anchorMismatch),
     (G.all [G.ne (p 0) (.lit 0), G.ltu (p 0) (.lit 4294967296), G.le pwTicks pwMax,
        G.le (p 0) (.sub pwMax pwTicks)], .staleOrOutOfRange),
     (G.le (p 0) pwStep, .stepTooLarge),
     (G.all [G.mulFits hi lo, G.le settled budget,
        G.le (mulOf hi lo) (.sub budget settled)], .budgetExceeded),
     (G.ne (mulOf hi lo) (.lit 0), .staleTick)]
  body := sets ([(81, asset), (82, .sub (.lit 0) (mulOf hi lo)),
      (34, .add settled (mulOf hi lo)), (57, .add pwTicks (p 0))] ++ load 4 1 69 ++
    [bump, (84, .lit 1)])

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

/-- **The program computes the step**, for every thirty argument words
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
    after the entry call. This is the program whose circuit is emitted
    (`Kit.Class.padded` of `Escrow.cls`). -/
def padded : BushelProg := padProg .small escrowProg

theorem escrow_ok : escrowProg.ok sg = true := by decide +kernel

/-- Every path of the program takes at most three ticks. -/
theorem escrow_ticks : escrowProg.maxTicks ≤ 3 := by decide +kernel

#assert_std_axioms run_words

end PanZk.Bushel.Escrow
