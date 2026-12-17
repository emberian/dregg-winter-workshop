import PanZk.Bushel.ClockPad
import PanZk.Bushel.Escrow

/-!
# The escrow class as a `BushelProg`

`escrowProg` is `Escrow.step` written in the compiled language with the
class kit (`PanZk.Bushel.ClassKit`): one arm per operation, each a chain of
guards that refuse with the code of their reason and a body that writes the
accepted state. The program takes the thirty-four words of a call as its
arguments and has fifty-five cells: the fifty-one state words, then the
asset and amount of the delta, the refusal code and the number of deltas. A
refused call is an accepted run that writes its code and leaves the state
cells alone; only a tag that names no operation is rejected.

`run_words`: on every thirty-four argument words and every state, the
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

/-- Thirty-four argument words, fifty-five cells. -/
def sg : ProgSig := ⟨34, 55, 8192#64⟩

/-- The environment a call starts from: its words, the state, four zero
    result cells, and the accept flag. -/
def env (c : Call) (s : St) : List W := opEnv c.words (s.cells ++ [0, 0, 0, 0])

/-! ## Slots

Slots `0 .. 33` are the call. Cell `j` is slot `34 + j`: the state in the
order of `St.cells` (`self` at `77 .. 84`), then the delta's asset `85` and
amount `86`, the refusal code `87` and the number of deltas `88`. -/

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
abbrev asset : BExp := .var 34
abbrev budget : BExp := .var 35
abbrev grace : BExp := .var 36
abbrev expiry : BExp := .var 37
abbrev settled : BExp := .var 38
abbrev closed : BExp := .var 39
abbrev payer : BExp := .var 40
abbrev payee : BExp := .var 41
abbrev seq : BExp := .var 42
abbrev held : BExp := .var 43
abbrev heldAt : BExp := .var 44
abbrev frozen : BExp := .var 45
abbrev controller : BExp := .var 46
abbrev pwTicks : BExp := .var 61
abbrev pwMax : BExp := .var 62
abbrev pwFee : BExp := .var 63
abbrev pwStep : BExp := .var 64

end Slot

open Slot

/-- The escrow's two sides: its refusal code lives in slot `87`. -/
def shape : Shape Call St Result Why where
  sg := sg
  why := 87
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
def bump : Nat × BExp := (42, .add seq (.lit 1))

def settleP : PArm Why where
  tag := 0
  gs := liveG ++ heldG ++
    [(G.all [G.eq caller payee, G.eq actor payer], .unauthorizedCaller),
     (G.eq closed (.lit 0), .alreadyClosed),
     (G.ltu settled (p 0), .staleTick),
     (G.all [G.le (p 0) budget, G.le floor settled, G.le (p 0) ceil], .budgetExceeded)]
  body := sets [(85, asset), (86, .sub (.lit 0) (.sub (p 0) settled)), (38, p 0), bump,
    (88, .lit 1)]

def rollP : PArm Why where
  tag := 1
  gs := liveG ++ heldG ++
    [(G.eq actor payer, .unauthorizedCaller),
     (G.eq closed (.lit 0), .alreadyClosed),
     (G.le expiry (p 0), .expiryRegress)]
  body := sets [(37, p 0), bump]

def expireP : PArm Why where
  tag := 2
  gs := liveG ++
    [(G.eq actor payer, .unauthorizedCaller),
     (G.eq closed (.lit 0), .alreadyClosed),
     (G.all [G.le expiry era, G.le grace (.sub era expiry)], .graceNotElapsed)]
  body := sets [(85, asset), (86, .sub (.lit 0) (.sub budget settled)), (39, .lit 1), bump,
    (88, .lit 1)]

def openP : PArm Why where
  tag := 3
  gs :=
    [(G.eq seq (.lit 0), .occupied), (G.eq cseq (.lit 0), .staleSeq),
     (G.eq actor (p 4), .unauthorizedCaller),
     (G.all [G.ltu (p 1) (.lit 9223372036854775808), G.ne (anyAt 23) (.lit 0)], .badParams)]
  body := sets ([(34, p 0), (35, p 1), (36, p 2), (37, p 3), (38, .lit 0), (39, .lit 0),
      (40, p 4), (41, p 5), (42, .lit 1), (43, .lit 0), (44, .lit 0), (45, .lit 0), (46, p 6)] ++
    load 7 7 47 ++ clear 7 54 ++ clear 16 61 ++ load 8 14 77 ++
    [(85, p 0), (86, p 1), (88, .lit 1)])

def holdP : PArm Why where
  tag := 4
  gs := liveG ++
    [(G.any [G.eq caller payer, G.eq caller payee], .unauthorizedCaller),
     (G.eq held (.lit 0), .held),
     (G.eq pwMax (.lit 0), .pinned)]
  body := sets [(43, .lit 1), (44, era), bump]

def releaseP : PArm Why where
  tag := 5
  gs := liveG ++
    [(G.ne held (.lit 0), .notHeld),
     (G.any [G.all [G.eq caller payer, G.eq co payee], G.all [G.eq caller payee, G.eq co payer]],
       .notUnanimous)]
  body := sets [(43, .lit 0), (44, .lit 0), bump]

def freezeP : PArm Why where
  tag := 6
  gs := liveG ++
    [(G.any [G.eq actor controller, G.eq actor payer], .unauthorizedCaller),
     (G.eq pwMax (.lit 0), .pinned)]
  body := sets ([(45, .lit 1)] ++ load 7 0 54 ++ [bump])

def activateP : PArm Why where
  tag := 7
  gs :=
    [(G.ne seq (.lit 0), .vacant), (G.eq cseq seq, .staleSeq), (G.ne seq (.const maxW), .exhausted),
     (G.ne frozen (.lit 0), .notFrozen),
     (isE 7 0 47, .sourceMismatch)]
  body := sets (copy 7 54 47 ++ clear 7 54 ++ [(45, .lit 0), bump])

def migrateP : PArm Why where
  tag := 8
  gs := liveG ++
    [(G.any [G.eq actor controller, G.eq actor payer], .unauthorizedCaller)]
  body := sets (load 7 0 47 ++ [bump])

/-- The two half-products an arm binds, as slots `90` and `91`. -/
abbrev hi : BExp := .var 90
abbrev lo : BExp := .var 91

def pinP : PArm Why where
  tag := 9
  lets := [mulHi (p 12) (p 13), mulLo (p 12) (p 13)]
  gs := liveG ++
    [(G.eq held (.lit 0), .held),
     (G.eq actor payer, .unauthorizedCaller),
     (G.eq closed (.lit 0), .alreadyClosed),
     (G.eq pwMax (.lit 0), .pinned),
     (G.all [G.eq (p 15) payer, G.eq (p 16) payee, G.eq (p 21) (.const chainDomain), isE 4 4 30],
       .anchorMismatch),
     (G.all [G.ne (p 12) (.lit 0), G.le (p 12) (.const maxTicks), G.ne (p 13) (.lit 0),
        G.ne (p 14) (.lit 0),
        G.ne (.or (.or (.or (p 0) (p 1)) (p 2)) (p 3)) (.lit 0),
        G.ne (.or (.or (.or (p 8) (p 9)) (p 10)) (p 11)) (.lit 0),
        G.mulFits hi lo, G.le settled budget,
        G.le (mulOf hi lo) (.sub budget settled)], .badParams)]
  body := sets ([(61, .lit 0), (62, p 12), (63, p 13), (64, p 14)] ++ load 12 0 65 ++ [bump])

def voucherP : PArm Why where
  tag := 10
  lets := [mulHi (p 0) pwFee, mulLo (p 0) pwFee]
  gs := liveG ++
    [(G.eq held (.lit 0), .held),
     (G.eq closed (.lit 0), .alreadyClosed),
     (G.ne pwMax (.lit 0), .notPinned),
     (G.any [G.eq caller payee, G.eq co payee], .unauthorizedCaller),
     (G.all [isE 4 5 65, isE 4 9 69, isE 4 13 73], .anchorMismatch),
     (G.all [G.ne (p 0) (.lit 0), G.ltu (p 0) (.lit 4294967296), G.le pwTicks pwMax,
        G.le (p 0) (.sub pwMax pwTicks)], .staleOrOutOfRange),
     (G.le (p 0) pwStep, .stepTooLarge),
     (G.all [G.mulFits hi lo, G.le settled budget,
        G.le (mulOf hi lo) (.sub budget settled)], .budgetExceeded),
     (G.ne (mulOf hi lo) (.lit 0), .staleTick)]
  body := sets ([(85, asset), (86, .sub (.lit 0) (mulOf hi lo)),
      (38, .add settled (mulOf hi lo)), (61, .add pwTicks (p 0))] ++ load 4 1 73 ++
    [bump, (88, .lit 1)])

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

/-- **The program computes the step**, for every thirty-four argument words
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
