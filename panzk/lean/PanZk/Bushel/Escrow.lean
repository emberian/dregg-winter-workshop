import PanZk.Bushel.ClassKit

/-!
# The escrow class: one cell's whole lifecycle as one step function

An escrow is a cell: a payer's budget of one asset, drawn by a payee in
cumulative ticks, returned to the payer after its expiry and grace. This file
is the state machine of that cell, every operation of it: opening it, the
three payment operations (`settle`, `roll`, `expire`), holding it off the
ordering spine and releasing it, freezing it for another ordering domain and
activating it there, moving it between domains, pinning a PayWord chain to
it and settling a voucher of that chain.

Products. The cycle's step programs have no integer-multiply rows, so a
PayWord amount `ticks * fee` is `Kit.mulW`, built from two half-products of
thirty-two masked shifts added up each, which is the product for the tick
counts the checks admit (`Kit.mulW_eq`; `accepted_voucher` states the
amounts as products).

`step c s` is the whole machine: a call `c` (thirty-four words) on a state
`s` (fifty-one words) is one of eleven operations, or names none. Each
operation is a list of checks, each with the reason it refuses for, and the
state and asset delta of the accepted call (`Arm`). A refused call leaves
the state as it was and reports its reason; it is still a result, so a
history records refusals as it records acceptances.

`PanZk.Bushel.EscrowProg` is the same machine as a `BushelProg`, with
`run_words` saying the compiled program computes `step` on every thirty-four
argument words and every state. `PanZk.Bushel.EscrowCell` registers it as a
class of the recursive cycle.

What the words of a call are. `caller`, `actor`, `floor`, `ceil`, `era` and
`co` are the words of a verified call context: the principal that signed, the
principal the call is done for under the operation's grant bit, the slice of
the caller's allowance, the verified era, and a second principal whose
signature on the same call was verified (`0` when there is none). The step
decides on those words. That they come from a verified context is the
receiver's check on each published call, as for the tab escrow
(`CycleTab.Call.at_context`). `seq` is the sequence number the call was
signed at: a call is taken only in the state it names (`accepted_seq`).

Hashes. No operation computes a hash. Every call carries four digest words
(`p22 .. p25`, `Call.digest`) that the class's hash port
(`EscrowCell.cls`) states are the first four words of the image of the
domain word `p21`, the cell's name, the PayWord id `p0 .. p3`, the allowance
`p17 .. p20` and the two parties `p15`, `p16` (`chainInput`). A pin accepts
only the domain word `chainDomain`, the cell's own parties and a chain id
equal to the digest words, so the chain it pins is `chainId` of the cell
(`pin_chain`). A voucher call states the PayWord anchor it settles against
and the preimage it reveals, and the step checks the stated anchor is the
pinned one; that the preimage hashes to the pinned tip in `delta` steps is
the claim `VoucherClaim`, stated on the published words and discharged by a
hash receipt joined to the turn. `voucher_chain` is what the claim gives
along a history. The finality of a freeze is a claim of the same kind
(`ActivateClaim`).
-/

namespace PanZk.Bushel.Escrow

open PanZk.Bushel.Kit

set_option autoImplicit false

/-- The object a cell is: the word of its class and its 50-byte name. -/
structure Ident where
  cls : W
  name : Name
  deriving DecidableEq

/-- The fifty-one state words of an escrow cell. `seq = 0` is a vacant cell;
    an open cell counts its accepted calls from `1`. A PayWord chain is
    pinned exactly when `pwMax ≠ 0`. `self` is the name the opening call
    gave the cell; no later operation writes it (`step_self`). -/
structure St where
  asset : W
  budget : W
  grace : W
  expiry : W
  settled : W
  closed : W
  payer : W
  payee : W
  seq : W
  held : W
  heldAt : W
  frozen : W
  controller : W
  domain : Name
  frozenTo : Name
  pwTicks : W
  pwMax : W
  pwFee : W
  pwStep : W
  pwId : D4
  pwChain : D4
  pwTip : D4
  self : Ident

def St.cells (s : St) : List W :=
  [s.asset, s.budget, s.grace, s.expiry, s.settled, s.closed, s.payer, s.payee,
   s.seq, s.held, s.heldAt, s.frozen, s.controller,
   s.domain.a, s.domain.b, s.domain.c, s.domain.d, s.domain.e, s.domain.f, s.domain.g,
   s.frozenTo.a, s.frozenTo.b, s.frozenTo.c, s.frozenTo.d, s.frozenTo.e, s.frozenTo.f,
   s.frozenTo.g,
   s.pwTicks, s.pwMax, s.pwFee, s.pwStep,
   s.pwId.a, s.pwId.b, s.pwId.c, s.pwId.d,
   s.pwChain.a, s.pwChain.b, s.pwChain.c, s.pwChain.d,
   s.pwTip.a, s.pwTip.b, s.pwTip.c, s.pwTip.d,
   s.self.cls, s.self.name.a, s.self.name.b, s.self.name.c, s.self.name.d, s.self.name.e,
   s.self.name.f, s.self.name.g]

/-- The state whose cells are `g 0 .. g 50`. -/
def St.ofFn (g : Nat → W) : St where
  asset := g 0
  budget := g 1
  grace := g 2
  expiry := g 3
  settled := g 4
  closed := g 5
  payer := g 6
  payee := g 7
  seq := g 8
  held := g 9
  heldAt := g 10
  frozen := g 11
  controller := g 12
  domain := ⟨g 13, g 14, g 15, g 16, g 17, g 18, g 19⟩
  frozenTo := ⟨g 20, g 21, g 22, g 23, g 24, g 25, g 26⟩
  pwTicks := g 27
  pwMax := g 28
  pwFee := g 29
  pwStep := g 30
  pwId := ⟨g 31, g 32, g 33, g 34⟩
  pwChain := ⟨g 35, g 36, g 37, g 38⟩
  pwTip := ⟨g 39, g 40, g 41, g 42⟩
  self := ⟨g 43, ⟨g 44, g 45, g 46, g 47, g 48, g 49, g 50⟩⟩

theorem St.cells_ofFn (g : Nat → W) : (St.ofFn g).cells = (List.range 51).map g := rfl

theorem St.cells_inj {s t : St} (h : s.cells = t.cells) : s = t := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _⟩,
    _, _, _, _, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, ⟨_, _, _, _, _, _, _⟩⟩⟩ := s
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _⟩,
    _, _, _, _, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, ⟨_, _, _, _, _, _, _⟩⟩⟩ := t
  simp only [St.cells, List.cons.injEq, and_true] at h
  simp [h]

/-- The thirty-four words of a call: the operation, the six words of its
    verified context, the sequence number it was signed at, the second
    signer, twenty-two operand words whose meaning the operation gives, and
    the four digest words of the class's hash port (`p22 .. p25`). -/
structure Call where
  tag : W
  caller : W
  actor : W
  floor : W
  ceil : W
  era : W
  seq : W
  co : W
  p0 : W
  p1 : W
  p2 : W
  p3 : W
  p4 : W
  p5 : W
  p6 : W
  p7 : W
  p8 : W
  p9 : W
  p10 : W
  p11 : W
  p12 : W
  p13 : W
  p14 : W
  p15 : W
  p16 : W
  p17 : W
  p18 : W
  p19 : W
  p20 : W
  p21 : W
  p22 : W
  p23 : W
  p24 : W
  p25 : W

def Call.words (c : Call) : List W :=
  [c.tag, c.caller, c.actor, c.floor, c.ceil, c.era, c.seq, c.co,
   c.p0, c.p1, c.p2, c.p3, c.p4, c.p5, c.p6, c.p7, c.p8, c.p9, c.p10, c.p11, c.p12, c.p13,
   c.p14, c.p15, c.p16, c.p17, c.p18, c.p19, c.p20, c.p21, c.p22, c.p23, c.p24, c.p25]

def Call.ofFn (g : Nat → W) : Call :=
  ⟨g 0, g 1, g 2, g 3, g 4, g 5, g 6, g 7, g 8, g 9, g 10, g 11, g 12, g 13, g 14, g 15, g 16,
    g 17, g 18, g 19, g 20, g 21, g 22, g 23, g 24, g 25, g 26, g 27, g 28, g 29, g 30, g 31, g 32,
    g 33⟩

theorem Call.words_ofFn (g : Nat → W) : (Call.ofFn g).words = (List.range 34).map g := rfl

/-- The PayWord id a pin states (`p0 .. p3`). -/
def Call.payword (c : Call) : D4 := ⟨c.p0, c.p1, c.p2, c.p3⟩

/-- The allowance a pin's chain id binds (`p17 .. p20`): `dregg-tab` carries
    it in every tick and voucher frame and binds it only through the chain
    id. -/
def Call.allowance (c : Call) : D4 := ⟨c.p17, c.p18, c.p19, c.p20⟩

/-- The four digest words of the class's hash port (`p22 .. p25`). -/
def Call.digest (c : Call) : D4 := ⟨c.p22, c.p23, c.p24, c.p25⟩

/-! ## The PayWord chain id -/

/-- The domain word of an escrow's chain id: the bytes `DTABCHN1`, little
    endian. -/
def chainDomain : W := 0x314E484342415444#64

/-- The nineteen words a chain id is the image of: a domain word, the cell's
    name, the PayWord id, the allowance and the two parties. -/
def chainInput (dom : W) (self : Ident) (id allowance : D4) (payer payee : W) : List W :=
  [dom, self.cls, self.name.a, self.name.b, self.name.c, self.name.d, self.name.e, self.name.f,
   self.name.g, id.a, id.b, id.c, id.d, allowance.a, allowance.b, allowance.c, allowance.d,
   payer, payee]

/-- The first four words of an image. -/
def first4 (o : List W) : D4 := ⟨o.getD 0 0, o.getD 1 0, o.getD 2 0, o.getD 3 0⟩

/-- **The PayWord chain id of an escrow cell**: the first four words of the
    image `h` of the domain word, the cell's name `self`, the PayWord id, the
    allowance and the two parties. For a registration of the cycle `h` is
    `CycleWork.portHash perm`, the TurboSHAKE12-style sponge the cycle's
    hash ports compute; `bushel_tab_chain_id` in `panzk-zkvm` computes it with
    the cycle's own port image. -/
def chainId (h : List W → List W) (self : Ident) (id allowance : D4) (payer payee : W) : D4 :=
  first4 (h (chainInput chainDomain self id allowance payer payee))

/-- What the class's hash port says of call `c` on state `s`: its digest
    words are the first four words of the image of the domain word, the
    cell's name, the PayWord id and the allowance the call states, and the
    two parties it states. -/
def Pinned (h : List W → List W) (c : Call) (s : St) : Prop :=
  c.digest = first4 (h (chainInput c.p21 s.self c.payword c.allowance c.p15 c.p16))

/-- The object an `open` names the cell: its class word and its name
    (`p14 .. p21`). -/
def Call.ident (c : Call) : Ident :=
  ⟨c.p14, ⟨c.p15, c.p16, c.p17, c.p18, c.p19, c.p20, c.p21⟩⟩

/-! ## Reasons -/

/-- Why a call is refused. Codes `1 .. 6` are the tab escrow's (`tabWhy`). -/
inductive Why where
  /-- The context does not carry the authority the operation needs. -/
  | unauthorizedCaller
  /-- The units drawn are above the budget or outside the caller's slice. -/
  | budgetExceeded
  /-- The verified era has not reached `expiry + grace`. -/
  | graceNotElapsed
  | alreadyClosed
  /-- A settlement that draws nothing. -/
  | staleTick
  | expiryRegress
  /-- The call was signed at another sequence number. -/
  | staleSeq
  /-- The cell is frozen for another ordering domain. -/
  | frozen
  /-- The cell is held off the spine. -/
  | held
  | notHeld
  /-- A held cell takes payment calls only from its two parties. -/
  | needsAnchor
  /-- A held cell takes payment calls only at the era it was held at. -/
  | heldEra
  /-- A release needs both parties. -/
  | notUnanimous
  /-- The cell is already open. -/
  | occupied
  /-- The cell has not been opened. -/
  | vacant
  | badParams
  /-- A PayWord chain is pinned. -/
  | pinned
  | notPinned
  /-- The voucher's tick is not after the last settled tick or is above the pinned total. -/
  | staleOrOutOfRange
  | stepTooLarge
  /-- The anchor words a call states are not the cell's. -/
  | anchorMismatch
  | notFrozen
  /-- The source domain a call states is not the cell's. -/
  | sourceMismatch
  /-- The sequence number has no successor. -/
  | exhausted
  deriving DecidableEq, Repr

def Why.code : Why → W
  | .unauthorizedCaller => 1
  | .budgetExceeded => 2
  | .graceNotElapsed => 3
  | .alreadyClosed => 4
  | .staleTick => 5
  | .expiryRegress => 6
  | .staleSeq => 7
  | .frozen => 8
  | .held => 9
  | .notHeld => 10
  | .needsAnchor => 11
  | .heldEra => 12
  | .notUnanimous => 13
  | .occupied => 14
  | .vacant => 15
  | .badParams => 16
  | .pinned => 17
  | .notPinned => 18
  | .staleOrOutOfRange => 19
  | .stepTooLarge => 20
  | .anchorMismatch => 21
  | .notFrozen => 22
  | .sourceMismatch => 23
  | .exhausted => 24

theorem Why.code_ne_zero (y : Why) : y.code ≠ 0 := by cases y <;> decide

theorem Why.code_inj {y z : Why} (h : y.code = z.code) : y = z := by
  revert h; cases y <;> cases z <;> decide

/-! ## Results -/

/-- What a call leaves: the state after it, the asset delta it emits (a
    positive word is units taken into escrow, a negated word units paid
    out), the code of its refusal (`0` when accepted) and its number of
    deltas. -/
structure Result where
  st : St
  dAsset : W
  dDelta : W
  why : W
  n : W

/-- The four result words a call publishes. -/
def Result.results (r : Result) : List W := [r.dAsset, r.dDelta, r.why, r.n]

def Result.cells (r : Result) : List W := r.st.cells ++ r.results

/-- A refused call: the state as it was, no delta, the reason's code. -/
def refuse (s : St) (y : Why) : Result := ⟨s, 0, 0, y.code, 0⟩

/-- The largest PayWord allowance, in ticks (`dregg_tab::MAX_ALLOWANCE_TICKS`). -/
def maxTicks : W := 1048576#64

/-! ## The operations -/

/-- One operation of the escrow (`Kit.Arm`): its checks in order, each with
    the reason it refuses for, and the result of a call that passes them
    all. -/
abbrev Arm := Kit.Arm Call St Result Why

/-- What every operation on an open cell checks first: the cell is open, the
    call was signed at its sequence number, that number has a successor, and
    the cell is not frozen. -/
def live (c : Call) (s : St) : List (Bool × Why) :=
  [(s.seq != 0, .vacant), (c.seq == s.seq, .staleSeq), (s.seq != maxW, .exhausted),
   (s.frozen == 0, .frozen)]

/-- A held cell takes a payment call only from one of its two parties, and
    only at the era it was held at: the parties' grants are judged at the
    hold, so neither can outwait the other's grant. -/
def heldRule (c : Call) (s : St) : List (Bool × Why) :=
  [(s.held == 0 || c.caller == s.payer || c.caller == s.payee, .needsAnchor),
   (s.held == 0 || c.era == s.heldAt, .heldEra)]

/-- `settle tick` (`p0`): the payee draws up to the cumulative total `tick`,
    out of the slice of its allowance from the payer. -/
def settle : Arm where
  checks c s := live c s ++ heldRule c s ++
    [(c.caller == s.payee && c.actor == s.payer, .unauthorizedCaller),
     (s.closed == 0, .alreadyClosed),
     (ltW s.settled c.p0, .staleTick),
     (leW c.p0 s.budget && leW c.floor s.settled && leW c.p0 c.ceil, .budgetExceeded)]
  ok c s := ⟨{ s with settled := c.p0, seq := s.seq + 1 }, s.asset, 0 - (c.p0 - s.settled), 0, 1⟩

/-- `roll expiry` (`p0`): the payer extends the lease. -/
def roll : Arm where
  checks c s := live c s ++ heldRule c s ++
    [(c.actor == s.payer, .unauthorizedCaller),
     (s.closed == 0, .alreadyClosed),
     (leW s.expiry c.p0, .expiryRegress)]
  ok c s := ⟨{ s with expiry := c.p0, seq := s.seq + 1 }, 0, 0, 0, 0⟩

/-- `expire`: after the expiry and the grace, the remainder returns to the
    payer and the escrow closes. It reads the live era, held or not. -/
def expire : Arm where
  checks c s := live c s ++
    [(c.actor == s.payer, .unauthorizedCaller),
     (s.closed == 0, .alreadyClosed),
     (leW s.expiry c.era && leW s.grace (c.era - s.expiry), .graceNotElapsed)]
  ok _ s := ⟨{ s with closed := 1, seq := s.seq + 1 }, s.asset, 0 - (s.budget - s.settled), 0, 1⟩

/-- `open asset budget grace expiry payer payee controller domain ident`
    (`p0 .. p21`): a vacant cell becomes an escrow of the payer's budget and
    takes the object the call names, whose name is not the zero name. Every
    state word is written. -/
def open_ : Arm where
  checks c s :=
    [(s.seq == 0, .occupied), (c.seq == 0, .staleSeq), (c.actor == c.p4, .unauthorizedCaller),
     (ltW c.p1 9223372036854775808#64 && c.ident.name.any != 0, .badParams)]
  ok c _ :=
    ⟨{ asset := c.p0, budget := c.p1, grace := c.p2, expiry := c.p3, settled := 0, closed := 0,
       payer := c.p4, payee := c.p5, seq := 1, held := 0, heldAt := 0, frozen := 0,
       controller := c.p6, domain := ⟨c.p7, c.p8, c.p9, c.p10, c.p11, c.p12, c.p13⟩,
       frozenTo := .zero, pwTicks := 0, pwMax := 0, pwFee := 0, pwStep := 0, pwId := .zero,
       pwChain := .zero, pwTip := .zero, self := c.ident },
      c.p0, c.p1, 0, 1⟩

/-- `hold`: one of the two parties takes the escrow off the spine, at the
    verified era. -/
def hold : Arm where
  checks c s := live c s ++
    [(c.caller == s.payer || c.caller == s.payee, .unauthorizedCaller),
     (s.held == 0, .held),
     (s.pwMax == 0, .pinned)]
  ok c s := ⟨{ s with held := 1, heldAt := c.era, seq := s.seq + 1 }, 0, 0, 0, 0⟩

/-- `release`: both parties return the escrow to the spine. -/
def release : Arm where
  checks c s := live c s ++
    [(s.held != 0, .notHeld),
     (c.caller == s.payer && c.co == s.payee || c.caller == s.payee && c.co == s.payer,
       .notUnanimous)]
  ok _ s := ⟨{ s with held := 0, heldAt := 0, seq := s.seq + 1 }, 0, 0, 0, 0⟩

/-- `freeze to` (`p0 .. p6`): the controller or the payer stops the cell
    here and names the ordering domain it goes to. -/
def freeze : Arm where
  checks c s := live c s ++
    [(c.actor == s.controller || c.actor == s.payer, .unauthorizedCaller),
     (s.pwMax == 0, .pinned)]
  ok c s :=
    ⟨{ s with frozen := 1, frozenTo := ⟨c.p0, c.p1, c.p2, c.p3, c.p4, c.p5, c.p6⟩,
              seq := s.seq + 1 }, 0, 0, 0, 0⟩

/-- `activate source` (`p0 .. p6`): a frozen cell starts under the domain it
    was frozen for. The call states the domain it leaves (`ActivateClaim`). -/
def activate : Arm where
  checks c s :=
    [(s.seq != 0, .vacant), (c.seq == s.seq, .staleSeq), (s.seq != maxW, .exhausted),
     (s.frozen != 0, .notFrozen),
     (s.domain.is c.p0 c.p1 c.p2 c.p3 c.p4 c.p5 c.p6, .sourceMismatch)]
  ok _ s :=
    ⟨{ s with domain := s.frozenTo, frozenTo := .zero, frozen := 0, seq := s.seq + 1 },
      0, 0, 0, 0⟩

/-- `migrate to` (`p0 .. p6`): the controller or the payer moves the cell to
    another ordering domain of the same host. -/
def migrate : Arm where
  checks c s := live c s ++
    [(c.actor == s.controller || c.actor == s.payer, .unauthorizedCaller)]
  ok c s :=
    ⟨{ s with domain := ⟨c.p0, c.p1, c.p2, c.p3, c.p4, c.p5, c.p6⟩, seq := s.seq + 1 },
      0, 0, 0, 0⟩

/-- `pin id chain root max fee step payer payee allowance domain`
    (`p0 .. p21`): the payer pins a PayWord chain of `max` ticks at `fee`
    units a tick, at most `step` ticks a voucher, that fits what is still
    escrowed. The call states the two parties, the allowance and the domain
    word its chain id binds, and the chain id must be the call's digest
    words: the image of those words and the cell's name (`pin_chain`). -/
def pin : Arm where
  checks c s := live c s ++
    [(s.held == 0, .held),
     (c.actor == s.payer, .unauthorizedCaller),
     (s.closed == 0, .alreadyClosed),
     (s.pwMax == 0, .pinned),
     (c.p15 == s.payer && c.p16 == s.payee && c.p21 == chainDomain &&
        c.digest.is c.p4 c.p5 c.p6 c.p7, .anchorMismatch),
     (c.p12 != 0 && leW c.p12 maxTicks && c.p13 != 0 && c.p14 != 0 &&
        (c.p0 ||| c.p1 ||| c.p2 ||| c.p3) != 0 && (c.p8 ||| c.p9 ||| c.p10 ||| c.p11) != 0 &&
        mulFitsW c.p12 c.p13 && leW s.settled s.budget &&
        leW (mulW c.p12 c.p13) (s.budget - s.settled), .badParams)]
  ok c s :=
    ⟨{ s with pwTicks := 0, pwMax := c.p12, pwFee := c.p13, pwStep := c.p14,
              pwId := ⟨c.p0, c.p1, c.p2, c.p3⟩, pwChain := ⟨c.p4, c.p5, c.p6, c.p7⟩,
              pwTip := ⟨c.p8, c.p9, c.p10, c.p11⟩, seq := s.seq + 1 }, 0, 0, 0, 0⟩

/-- `voucher delta preimage id chain tip` (`p0 .. p16`): the payee, or a
    carrier with the payee's signature, settles `delta` more ticks of the
    pinned chain by revealing the preimage `delta` steps before the pinned
    tip (`VoucherClaim`). The call states the anchor it settles against. -/
def voucher : Arm where
  checks c s := live c s ++
    [(s.held == 0, .held),
     (s.closed == 0, .alreadyClosed),
     (s.pwMax != 0, .notPinned),
     (c.caller == s.payee || c.co == s.payee, .unauthorizedCaller),
     (s.pwId.is c.p5 c.p6 c.p7 c.p8 && s.pwChain.is c.p9 c.p10 c.p11 c.p12 &&
        s.pwTip.is c.p13 c.p14 c.p15 c.p16, .anchorMismatch),
     (c.p0 != 0 && ltW c.p0 4294967296#64 && leW s.pwTicks s.pwMax &&
        leW c.p0 (s.pwMax - s.pwTicks), .staleOrOutOfRange),
     (leW c.p0 s.pwStep, .stepTooLarge),
     (mulFitsW c.p0 s.pwFee && leW s.settled s.budget &&
        leW (mulW c.p0 s.pwFee) (s.budget - s.settled), .budgetExceeded),
     (mulW c.p0 s.pwFee != 0, .staleTick)]
  ok c s :=
    ⟨{ s with settled := s.settled + mulW c.p0 s.pwFee, pwTicks := s.pwTicks + c.p0,
              pwTip := ⟨c.p1, c.p2, c.p3, c.p4⟩, seq := s.seq + 1 },
      s.asset, 0 - mulW c.p0 s.pwFee, 0, 1⟩

/-- The operations by tag. -/
def arms : List (W × Arm) :=
  [(0, settle), (1, roll), (2, expire), (3, open_), (4, hold), (5, release), (6, freeze),
   (7, activate), (8, migrate), (9, pin), (10, voucher)]

/-- **The escrow's step.** The result of call `c` on state `s`, or `none`
    when the tag names no operation. -/
def step (c : Call) (s : St) : Option Result := Kit.step Call.tag refuse arms c s

theorem step_some {c : Call} {s : St} {r : Result} (h : step c s = some r) :
    ∃ a, (c.tag, a) ∈ arms ∧ r = a.run refuse c s :=
  Kit.step_some h

set_option hygiene false in
/-- Split a membership in `arms` into its eleven operations; `tag` names the call's tag. -/
macro "each_arm" h:ident : tactic =>
  `(tactic| (
    simp only [arms, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at $h:ident
    rcases $h:ident with ⟨tag, rfl⟩ | ⟨tag, rfl⟩ | ⟨tag, rfl⟩ | ⟨tag, rfl⟩ | ⟨tag, rfl⟩ |
      ⟨tag, rfl⟩ | ⟨tag, rfl⟩ | ⟨tag, rfl⟩ | ⟨tag, rfl⟩ | ⟨tag, rfl⟩ | ⟨tag, rfl⟩))

/-- The accepted result of every operation reports no refusal. -/
theorem ok_why {t : W} {a : Arm} (mem : (t, a) ∈ arms) (c : Call) (s : St) :
    (a.ok c s).why = 0 := by
  each_arm mem <;> rfl

/-- A call is accepted when its result reports no refusal. -/
def Accepted (c : Call) (s : St) (r : Result) : Prop := step c s = some r ∧ r.why = 0

/-- An accepted call is an operation of the table whose checks all hold,
    and its result is that operation's. -/
theorem Accepted.arm {c : Call} {s : St} {r : Result} (h : Accepted c s r) :
    ∃ a, (c.tag, a) ∈ arms ∧ (∀ ch ∈ a.checks c s, ch.1 = true) ∧ r = a.ok c s := by
  obtain ⟨a, mem, rfl⟩ := step_some h.1
  rcases a.run_cases refuse c s with ⟨e, all⟩ | ⟨y, e⟩
  · exact ⟨a, mem, all, e⟩
  · have := h.2
    rw [e] at this
    exact absurd this y.code_ne_zero

/-- **A refused call changes nothing.** A result with a nonzero code leaves
    the state as it was and emits no delta. -/
theorem step_refused {c : Call} {s : St} {r : Result} (h : step c s = some r) (code : r.why ≠ 0) :
    r.st = s ∧ r.n = 0 ∧ r.dAsset = 0 ∧ r.dDelta = 0 := by
  obtain ⟨a, mem, rfl⟩ := step_some h
  rcases a.run_cases refuse c s with ⟨e, _⟩ | ⟨y, e⟩
  · rw [e] at code
    exact absurd (ok_why mem c s) code
  · rw [e]
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- Each tag names one operation. -/
theorem arm_unique {t : W} {a b : Arm} (ha : (t, a) ∈ arms) (hb : (t, b) ∈ arms) : a = b := by
  each_arm ha <;> subst tag <;> each_arm hb <;> first | rfl | exact absurd tag (by decide)

/-- An accepted call whose tag names operation `a` passed `a`'s checks, and
    its result is `a`'s. -/
theorem Accepted.at {c : Call} {s : St} {r : Result} (h : Accepted c s r) {a : Arm}
    (mem : (c.tag, a) ∈ arms) : (∀ ch ∈ a.checks c s, ch.1 = true) ∧ r = a.ok c s := by
  obtain ⟨b, memb, all, rfl⟩ := h.arm
  obtain rfl := arm_unique mem memb
  exact ⟨all, rfl⟩

/-- Unfold the checks of an operation into the facts they state. -/
macro "arm_facts" h:ident : tactic =>
  `(tactic| simp only [settle, roll, expire, open_, hold, release, freeze, activate, migrate, pin,
      voucher, live, heldRule, List.cons_append, List.nil_append, List.forall_mem_cons,
      List.not_mem_nil, false_imp_iff, implies_true, and_true, Bool.and_eq_true, Bool.or_eq_true,
      beq_iff_eq, bne_iff_ne, ne_eq, leW_iff, ltW_iff, D4.is_iff, Name.is_iff,
      Name.any_eq_zero] at $h:ident)

/-! ## What every accepted call satisfies -/

/-- **A call is good for one state.** An accepted call was signed at the
    cell's sequence number, and the cell's sequence number after it is the
    next one. -/
theorem accepted_seq {c : Call} {s : St} {r : Result} (h : Accepted c s r) :
    c.seq = s.seq ∧ r.st.seq.toNat = s.seq.toNat + 1 := by
  obtain ⟨a, mem, all, rfl⟩ := h.arm
  have next : ∀ x : W, x ≠ maxW → (x + 1).toNat = x.toNat + 1 := by
    intro x hx
    unfold maxW at hx
    bv_omega
  each_arm mem <;> arm_facts all
  case _ => exact ⟨all.2.1, next _ all.2.2.1⟩
  case _ => exact ⟨all.2.1, next _ all.2.2.1⟩
  case _ => exact ⟨all.2.1, next _ all.2.2.1⟩
  case _ => exact ⟨all.2.1.trans all.1.symm, by rw [all.1]; rfl⟩
  case _ => exact ⟨all.2.1, next _ all.2.2.1⟩
  case _ => exact ⟨all.2.1, next _ all.2.2.1⟩
  case _ => exact ⟨all.2.1, next _ all.2.2.1⟩
  case _ => exact ⟨all.2.1, next _ all.2.2.1⟩
  case _ => exact ⟨all.2.1, next _ all.2.2.1⟩
  case _ => exact ⟨all.2.1, next _ all.2.2.1⟩
  case _ => exact ⟨all.2.1, next _ all.2.2.1⟩

/-- **An open cell keeps its name.** No call on an open cell writes the
    object it is. -/
theorem step_self {c : Call} {s : St} {r : Result} (h : step c s = some r) (opened : s.seq ≠ 0) :
    r.st.self = s.self := by
  obtain ⟨a, mem, rfl⟩ := step_some h
  rcases a.run_cases refuse c s with ⟨e, all⟩ | ⟨y, e⟩
  · rw [e]
    each_arm mem
    case _ => rfl
    case _ => rfl
    case _ => rfl
    case _ => arm_facts all; exact absurd all.1 opened
    all_goals rfl
  · rw [e]; rfl

/-- **How an escrow comes to be.** An accepted call on a vacant cell is an
    `open`: the cell takes the object the call names, whose name is not the
    zero name, and is open afterwards. -/
theorem accepted_born {c : Call} {s : St} {r : Result} (h : Accepted c s r) (vacant : s.seq = 0) :
    c.tag = 3 ∧ r.st.self = c.ident ∧ c.ident.name ≠ .zero ∧ r.st.seq ≠ 0 := by
  obtain ⟨a, mem, all, rfl⟩ := h.arm
  each_arm mem <;> arm_facts all
  case _ => exact absurd vacant all.1
  case _ => exact absurd vacant all.1
  case _ => exact absurd vacant all.1
  case _ => exact ⟨tag, rfl, all.2.2.2.2, show (1 : W) ≠ 0 by decide⟩
  all_goals exact absurd vacant all.1

/-- **An open escrow keeps its terms.** A call on an open cell leaves the
    asset, the budget, the grace, the two parties and the controller as
    they were. -/
theorem step_terms {c : Call} {s : St} {r : Result} (h : step c s = some r) (opened : s.seq ≠ 0) :
    r.st.asset = s.asset ∧ r.st.budget = s.budget ∧ r.st.grace = s.grace ∧
      r.st.payer = s.payer ∧ r.st.payee = s.payee ∧ r.st.controller = s.controller := by
  obtain ⟨a, mem, rfl⟩ := step_some h
  rcases a.run_cases refuse c s with ⟨e, all⟩ | ⟨y, e⟩
  · rw [e]
    each_arm mem
    case _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    case _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    case _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    case _ => arm_facts all; exact absurd all.1 opened
    all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [e]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Who can do what.** The authority each accepted operation had: a
    settlement is the payee's own call for the payer; a lease extension, an
    expiry and a pin are done for the payer; a hold is one party's; a
    release is both parties'; a freeze and a move are done for the
    controller or the payer; a voucher is the payee's or carries the
    payee's signature; an opening is done for the payer it names. An
    activation needs no principal: its authority is `ActivateClaim`. -/
theorem accepted_authority {c : Call} {s : St} {r : Result} (h : Accepted c s r) :
    (c.tag = 0 → c.caller = s.payee ∧ c.actor = s.payer) ∧
    (c.tag = 1 ∨ c.tag = 2 ∨ c.tag = 9 → c.actor = s.payer) ∧
    (c.tag = 3 → c.actor = r.st.payer) ∧
    (c.tag = 4 → c.caller = s.payer ∨ c.caller = s.payee) ∧
    (c.tag = 5 → (c.caller = s.payer ∧ c.co = s.payee) ∨ (c.caller = s.payee ∧ c.co = s.payer)) ∧
    (c.tag = 6 ∨ c.tag = 8 → c.actor = s.controller ∨ c.actor = s.payer) ∧
    (c.tag = 10 → c.caller = s.payee ∨ c.co = s.payee) := by
  obtain ⟨a, mem, all, rfl⟩ := h.arm
  each_arm mem <;> arm_facts all <;> rw [tag] <;> simp [open_] <;> simp_all

/-- **A frozen cell takes only its activation.** -/
theorem accepted_frozen {c : Call} {s : St} {r : Result} (h : Accepted c s r)
    (opened : s.seq ≠ 0) (frozen : s.frozen ≠ 0) : c.tag = 7 := by
  obtain ⟨a, mem, all, rfl⟩ := h.arm
  each_arm mem <;> arm_facts all
  case _ => exact absurd all.2.2.2.1 frozen
  case _ => exact absurd all.2.2.2.1 frozen
  case _ => exact absurd all.2.2.2.1 frozen
  case _ => exact absurd all.1 opened
  case _ => exact absurd all.2.2.2.1 frozen
  case _ => exact absurd all.2.2.2.1 frozen
  case _ => exact absurd all.2.2.2.1 frozen
  case _ => exact tag
  case _ => exact absurd all.2.2.2.1 frozen
  case _ => exact absurd all.2.2.2.1 frozen
  case _ => exact absurd all.2.2.2.1 frozen

/-- **A held escrow is its two parties', with the clock stopped.** While
    the cell is held, a settlement or lease extension is accepted only from
    the payer or the payee and only at the era of the hold, and no hold, pin
    or voucher is accepted. -/
theorem accepted_held {c : Call} {s : St} {r : Result} (h : Accepted c s r)
    (opened : s.seq ≠ 0) (held : s.held ≠ 0) :
    (c.tag = 0 ∨ c.tag = 1 → (c.caller = s.payer ∨ c.caller = s.payee) ∧ c.era = s.heldAt) ∧
      c.tag ≠ 4 ∧ c.tag ≠ 9 ∧ c.tag ≠ 10 := by
  obtain ⟨a, mem, all, rfl⟩ := h.arm
  each_arm mem <;> arm_facts all <;> rw [tag] <;> simp <;> simp_all

/-! ## Conservation -/

/-- What every open escrow satisfies: the amount settled is within the
    budget, and the budget is below `2 ^ 63`. -/
def Inv (s : St) : Prop :=
  s.seq ≠ 0 → s.settled.toNat ≤ s.budget.toNat ∧ s.budget.toNat < 2 ^ 63

/-- The units a cell holds in escrow: nothing while vacant or once closed,
    else the budget less the amount settled. -/
def escrowed (s : St) : Nat :=
  if s.seq = 0 ∨ s.closed ≠ 0 then 0 else s.budget.toNat - s.settled.toNat

/-- The units a call moves, as its result publishes them: into escrow when
    positive, out of it when negative. -/
def net (r : Result) : Int := if r.n = 1 then r.dDelta.toInt else 0

private theorem toInt_pos (d : W) (h : d.toNat < 2 ^ 63) : d.toInt = d.toNat := by
  rw [BitVec.toInt_eq_toNat_cond]
  split <;> omega

private theorem toInt_neg (d : W) (h : d.toNat < 2 ^ 63) : (0 - d).toInt = -(d.toNat : Int) := by
  have z : (0 : W).toNat = 0 := rfl
  have := d.isLt
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub, z]
  split <;> omega

theorem escrowed_open (s : St) (h : s.seq ≠ 0) (hc : s.closed = 0) :
    escrowed s = s.budget.toNat - s.settled.toNat :=
  ite_eq_right fun o => o.elim h fun n => n hc

theorem escrowed_closed (s : St) (hc : s.closed ≠ 0) : escrowed s = 0 := ite_eq_left (.inr hc)

theorem escrowed_vacant (s : St) (h : s.seq = 0) : escrowed s = 0 := ite_eq_left (.inl h)

theorem net_one (r : Result) (h : r.n = 1) : net r = r.dDelta.toInt := ite_eq_left h

theorem net_zero (r : Result) (h : r.n = 0) : net r = 0 :=
  ite_eq_right (by rw [h]; decide)

/-- **Every call conserves the escrowed units.** From a state that meets
    `Inv`, the state after any call meets it, and the units escrowed after
    the call are the units escrowed before it plus the units the call's
    result publishes as moved. A vacant cell holds nothing, so an opening
    takes in exactly the budget and every later call pays out of it. -/
theorem step_conserves {c : Call} {s : St} {r : Result} (h : step c s = some r) (inv : Inv s) :
    Inv r.st ∧ (escrowed r.st : Int) = escrowed s + net r := by
  obtain ⟨a, mem, rfl⟩ := step_some h
  have one : (1 : W) ≠ 0 := by decide
  rcases a.run_cases refuse c s with ⟨e, all⟩ | ⟨y, e⟩
  · rw [e]
    have next : ∀ x : W, x ≠ maxW → x + 1 ≠ 0 := by
      intro x hx e
      unfold maxW at hx
      bv_omega
    -- An operation that moves no unit and leaves the escrow's amounts alone.
    have still : ∀ r : Result, s.seq ≠ 0 → r.st.seq ≠ 0 → r.n = 0 → r.st.closed = s.closed →
        r.st.budget = s.budget → r.st.settled = s.settled →
        Inv r.st ∧ (escrowed r.st : Int) = escrowed s + net r := by
      intro r hv ht hn h2 h3 h4
      refine ⟨fun _ => by rw [h3, h4]; exact inv hv, ?_⟩
      have same : escrowed r.st = escrowed s := by
        unfold escrowed
        rw [h2, h3, h4]
        by_cases hc : s.closed = 0
        · rw [ite_eq_right fun o => o.elim ht fun n => n hc, ite_eq_right fun o => o.elim hv fun n => n hc]
        · rw [ite_eq_left (.inr hc), ite_eq_left (.inr hc)]
      rw [same, net_zero _ hn]
      omega
    each_arm mem <;> arm_facts all
    case _ =>
      -- settle
      obtain ⟨hv, -, hm, -, -, -, -, hc, lt, ⟨le, -⟩, -⟩ := all
      obtain ⟨i1, i2⟩ := inv hv
      have sub : (c.p0 - s.settled).toNat = c.p0.toNat - s.settled.toNat :=
        BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))
      refine ⟨fun _ => ⟨le, i2⟩, ?_⟩
      rw [escrowed_open (settle.ok c s).st (next _ hm) hc, escrowed_open s hv hc, net_one _ rfl]
      show ((s.budget.toNat - c.p0.toNat : Nat) : Int) = _ + (0 - (c.p0 - s.settled)).toInt
      rw [toInt_neg _ (by omega), sub]
      omega
    case _ =>
      obtain ⟨hv, -, hm, -⟩ := all
      exact still _ hv (next _ hm) rfl rfl rfl rfl
    case _ =>
      -- expire
      obtain ⟨hv, -, hm, -, -, hc, -⟩ := all
      obtain ⟨i1, i2⟩ := inv hv
      have sub : (s.budget - s.settled).toNat = s.budget.toNat - s.settled.toNat :=
        BitVec.toNat_sub_of_le (BitVec.le_def.mpr i1)
      refine ⟨fun _ => ⟨i1, i2⟩, ?_⟩
      rw [escrowed_closed _ (show (expire.ok c s).st.closed ≠ 0 from one), escrowed_open _ hv hc,
        net_one _ rfl]
      show ((0 : Nat) : Int) = _ + (0 - (s.budget - s.settled)).toInt
      rw [toInt_neg _ (by omega), sub]
      omega
    case _ =>
      -- open
      obtain ⟨hv, -, -, lt, -⟩ := all
      have lt' : c.p1.toNat < 2 ^ 63 := lt
      refine ⟨fun _ => ⟨Nat.zero_le _, lt'⟩, ?_⟩
      rw [escrowed_open _ (show (open_.ok c s).st.seq ≠ 0 from one) rfl, escrowed_vacant _ hv,
        net_one _ rfl]
      show ((c.p1.toNat - 0 : Nat) : Int) = _ + c.p1.toInt
      rw [toInt_pos _ lt']
      omega
    case _ =>
      obtain ⟨hv, -, hm, -⟩ := all
      exact still _ hv (next _ hm) rfl rfl rfl rfl
    case _ =>
      obtain ⟨hv, -, hm, -⟩ := all
      exact still _ hv (next _ hm) rfl rfl rfl rfl
    case _ =>
      obtain ⟨hv, -, hm, -⟩ := all
      exact still _ hv (next _ hm) rfl rfl rfl rfl
    case _ =>
      obtain ⟨hv, -, hm, -⟩ := all
      exact still _ hv (next _ hm) rfl rfl rfl rfl
    case _ =>
      obtain ⟨hv, -, hm, -⟩ := all
      exact still _ hv (next _ hm) rfl rfl rfl rfl
    case _ =>
      obtain ⟨hv, -, hm, -⟩ := all
      exact still _ hv (next _ hm) rfl rfl rfl rfl
    case _ =>
      -- voucher
      obtain ⟨hv, -, hm, -, -, hc, -, -, -, -, -, ⟨⟨-, le⟩, fits⟩, -⟩ := all
      obtain ⟨i1, i2⟩ := inv hv
      have sub : (s.budget - s.settled).toNat = s.budget.toNat - s.settled.toNat :=
        BitVec.toNat_sub_of_le (BitVec.le_def.mpr le)
      rw [sub] at fits
      have add : (s.settled + mulW c.p0 s.pwFee).toNat = s.settled.toNat + (mulW c.p0 s.pwFee).toNat := by
        rw [BitVec.toNat_add]
        exact Nat.mod_eq_of_lt (by omega)
      refine ⟨fun _ => ⟨by show (s.settled + mulW c.p0 s.pwFee).toNat ≤ s.budget.toNat; omega, i2⟩, ?_⟩
      rw [escrowed_open (voucher.ok c s).st (next _ hm) hc, escrowed_open s hv hc, net_one _ rfl]
      show ((s.budget.toNat - (s.settled + mulW c.p0 s.pwFee).toNat : Nat) : Int) =
        _ + (0 - mulW c.p0 s.pwFee).toInt
      rw [toInt_neg _ (by omega), add]
      omega
  · rw [e]
    refine ⟨inv, ?_⟩
    show (escrowed s : Int) = escrowed s + net (refuse s y)
    rw [net_zero _ rfl]
    omega

/-- A vacant cell meets the invariant: it says nothing of one. -/
theorem inv_vacant {s : St} (vacant : s.seq = 0) : Inv s := fun open_ => absurd vacant open_

/-- The state after a list of calls, each accepted or refused. -/
def after (s : St) : List Call → St
  | [] => s
  | c :: cs => match step c s with
    | some r => after r.st cs
    | none => after s cs

/-- **Every escrow is within its budget, for good.** Whatever calls anybody makes from a vacant cell on, what is settled of the open escrow there is
within its budget, which is below `2 ^ 63`. -/
theorem after_inv : ∀ (cs : List Call) {s : St}, Inv s → Inv (after s cs)
  | [], _, inv => inv
  | c :: cs, s, inv => by
    unfold after
    cases h : step c s with
    | none => exact after_inv cs inv
    | some r => exact after_inv cs (step_conserves h inv).1

theorem reached_inv {s : St} (vacant : s.seq = 0) (cs : List Call) : Inv (after s cs) := after_inv cs (inv_vacant vacant)

/-! ## PayWord -/

/-- **What an accepted voucher does.** The anchor the call states is the
    pinned one; the cell has settled `delta` more ticks, within the pinned
    total and the step bound; its tip is the revealed preimage; and it pays
    out exactly `delta` times the pinned fee, in units, out of what was
    escrowed. -/
theorem accepted_voucher {c : Call} {s : St} {r : Result} (h : Accepted c s r) (tag : c.tag = 10) :
    s.pwId = ⟨c.p5, c.p6, c.p7, c.p8⟩ ∧ s.pwChain = ⟨c.p9, c.p10, c.p11, c.p12⟩ ∧
    s.pwTip = ⟨c.p13, c.p14, c.p15, c.p16⟩ ∧
    r.st.pwId = s.pwId ∧ r.st.pwChain = s.pwChain ∧ r.st.pwTip = ⟨c.p1, c.p2, c.p3, c.p4⟩ ∧
    r.st.pwTicks.toNat = s.pwTicks.toNat + c.p0.toNat ∧ r.st.pwTicks.toNat ≤ s.pwMax.toNat ∧
    0 < c.p0.toNat ∧ c.p0.toNat ≤ s.pwStep.toNat ∧ r.st.pwMax = s.pwMax ∧
    (0 - r.dDelta).toNat = c.p0.toNat * s.pwFee.toNat ∧
    r.st.settled.toNat = s.settled.toNat + c.p0.toNat * s.pwFee.toNat ∧
    r.st.settled.toNat ≤ s.budget.toNat := by
  obtain ⟨a, mem, all, rfl⟩ := h.arm
  have ne : ∀ k : Nat, k < 10 → ¬ (c.tag = BitVec.ofNat 64 k) := by
    intro k hk e
    rw [tag] at e
    have := congrArg BitVec.toNat e
    simp at this
    omega
  each_arm mem
  case _ => exact absurd tag (ne 0 (by decide))
  case _ => exact absurd tag (ne 1 (by decide))
  case _ => exact absurd tag (ne 2 (by decide))
  case _ => exact absurd tag (ne 3 (by decide))
  case _ => exact absurd tag (ne 4 (by decide))
  case _ => exact absurd tag (ne 5 (by decide))
  case _ => exact absurd tag (ne 6 (by decide))
  case _ => exact absurd tag (ne 7 (by decide))
  case _ => exact absurd tag (ne 8 (by decide))
  case _ => exact absurd tag (ne 9 (by decide))
  arm_facts all
  obtain ⟨-, -, -, -, -, -, -, -, ⟨⟨id, chain⟩, tip⟩, ⟨⟨⟨nz, small⟩, within⟩, room⟩, stepb,
    ⟨⟨fits, le⟩, fund⟩, -⟩ := all
  have small' : c.p0.toNat < 2 ^ 32 := small
  have pe : mulW c.p0 s.pwFee = c.p0 * s.pwFee := mulW_eq _ _ small'
  have exact : (mulW c.p0 s.pwFee).toNat = c.p0.toNat * s.pwFee.toNat := by
    rw [pe]
    exact mul_toNat_of_fits _ _ ((mulFitsW_iff _ _ small').mp fits)
  have sub : (s.budget - s.settled).toNat = s.budget.toNat - s.settled.toNat := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr le)]
  have sub' : (s.pwMax - s.pwTicks).toNat = s.pwMax.toNat - s.pwTicks.toNat := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr within)]
  rw [sub, exact] at fund
  rw [sub'] at room
  have ticks : (s.pwTicks + c.p0).toNat = s.pwTicks.toNat + c.p0.toNat := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by have := s.pwMax.isLt; omega)
  have settled : (s.settled + mulW c.p0 s.pwFee).toNat = s.settled.toNat + c.p0.toNat * s.pwFee.toNat := by
    rw [BitVec.toNat_add, exact]
    exact Nat.mod_eq_of_lt (by have := s.budget.isLt; omega)
  have pos : 0 < c.p0.toNat := by
    rcases Nat.eq_zero_or_pos c.p0.toNat with z | p
    · exact absurd (BitVec.eq_of_toNat_eq z) nz
    · exact p
  refine ⟨id, chain, tip, rfl, rfl, rfl, ticks,
    by show (s.pwTicks + c.p0).toNat ≤ _; omega, pos, stepb, rfl, ?_, settled,
    by show (s.settled + mulW c.p0 s.pwFee).toNat ≤ _; omega⟩
  show (0 - (0 - mulW c.p0 s.pwFee)).toNat = _
  rw [show (0 : W) - (0 - mulW c.p0 s.pwFee) = mulW c.p0 s.pwFee by bv_omega, exact]

/-- The claim a voucher call states on its published words: iterating the
    chain's hash `delta` times from the revealed preimage reaches the stated
    tip, under the stated chain. `iter id chain x n` is the hash applied `n`
    times to `x`. The step does not check it. -/
def VoucherClaim (iter : D4 → D4 → D4 → Nat → D4) (c : Call) : Prop :=
  iter ⟨c.p5, c.p6, c.p7, c.p8⟩ ⟨c.p9, c.p10, c.p11, c.p12⟩ ⟨c.p1, c.p2, c.p3, c.p4⟩ c.p0.toNat =
    ⟨c.p13, c.p14, c.p15, c.p16⟩

/-- Receiver side of a voucher. Hash exactly the claimed distance and
compare all four words of the advertised tip. -/
def checkVoucher (iter : D4 → D4 → D4 → Nat → D4) (c : Call) : Bool :=
  (iter ⟨c.p5, c.p6, c.p7, c.p8⟩ ⟨c.p9, c.p10, c.p11, c.p12⟩
    ⟨c.p1, c.p2, c.p3, c.p4⟩ c.p0.toNat).is c.p13 c.p14 c.p15 c.p16

theorem checkVoucher_iff (iter : D4 → D4 → D4 → Nat → D4) (c : Call) :
    checkVoucher iter c = true ↔ VoucherClaim iter c :=
  D4.is_iff _ _ _ _ _

/-- The claim an activation states: the ordering domain it names finalized
    this cell frozen at the sequence number the call was signed at. The step
    does not check it. -/
def ActivateClaim (final : Name → Ident → W → Prop) (self : Ident) (c : Call) : Prop :=
  final ⟨c.p0, c.p1, c.p2, c.p3, c.p4, c.p5, c.p6⟩ self c.seq

/-- The pinned chain reaches `root` from the cell's tip in exactly the ticks
    the cell has settled. -/
def Chained (iter : D4 → D4 → D4 → Nat → D4) (root : D4) (s : St) : Prop :=
  iter s.pwId s.pwChain s.pwTip s.pwTicks.toNat = root

/-- **Vouchers chain back to the pinned root.** If the cell's tip reaches
    `root` in the ticks it has settled, then after an accepted voucher whose
    claim holds the new tip reaches `root` in the new number of ticks: the
    cell has paid for exactly as many ticks as hash steps separate its tip
    from the root.

    Hypotheses: `add` is the definition of an iterated hash, and is
    discharged by whoever defines `iter` (the PayWord chain function of the
    hash lane). The receiver checks the published hash words separately
    from the cell step. -/
theorem voucher_chain (iter : D4 → D4 → D4 → Nat → D4)
    (add : ∀ i ch x a b, iter i ch x (a + b) = iter i ch (iter i ch x b) a)
    {c : Call} {s : St} {r : Result} (h : Accepted c s r) (tag : c.tag = 10)
    (checked : checkVoucher iter c = true) {root : D4} (pre : Chained iter root s) :
    Chained iter root r.st := by
  obtain ⟨id, chain, tip, id', chain', tip', ticks, -⟩ := accepted_voucher h tag
  unfold Chained at pre ⊢
  have claim := (checkVoucher_iff iter c).mp checked
  unfold VoucherClaim at claim
  rw [id', chain', tip', ticks, add, id, chain, claim, ← tip, ← id, ← chain]
  exact pre

/-- A pin starts the chain at its root with no tick settled. -/
theorem pin_chained (iter : D4 → D4 → D4 → Nat → D4) (zero : ∀ i ch x, iter i ch x 0 = x)
    {c : Call} {s : St} {r : Result} (h : Accepted c s r) (tag : c.tag = 9) :
    Chained iter ⟨c.p8, c.p9, c.p10, c.p11⟩ r.st := by
  obtain ⟨a, mem, all, rfl⟩ := h.arm
  have ne : ∀ k : Nat, k < 18446744073709551616 → k ≠ 9 → ¬ (c.tag = BitVec.ofNat 64 k) := by
    intro k hk hne e
    rw [tag] at e
    have := congrArg BitVec.toNat e
    simp at this
    omega
  each_arm mem
  case _ => exact absurd tag (ne 0 (by decide) (by decide))
  case _ => exact absurd tag (ne 1 (by decide) (by decide))
  case _ => exact absurd tag (ne 2 (by decide) (by decide))
  case _ => exact absurd tag (ne 3 (by decide) (by decide))
  case _ => exact absurd tag (ne 4 (by decide) (by decide))
  case _ => exact absurd tag (ne 5 (by decide) (by decide))
  case _ => exact absurd tag (ne 6 (by decide) (by decide))
  case _ => exact absurd tag (ne 7 (by decide) (by decide))
  case _ => exact absurd tag (ne 8 (by decide) (by decide))
  case _ => exact zero _ _ _
  case _ => exact absurd tag (ne 10 (by decide) (by decide))

/-- **The chain a pin pins is the cell's own.** If the call's digest words
    meet the class's hash port (`Pinned`), an accepted pin leaves the cell
    pinned to `chainId h` of the cell's own name, its own PayWord id, the
    allowance the call states and the cell's own two parties.

    `port` is the equation the class's hash port makes on every step: the
    registration discharges it (`EscrowCell.relation_step` gives it of every
    step of the registered relation). -/
theorem pin_chain (h : List W → List W) {c : Call} {s : St} {r : Result} (port : Pinned h c s)
    (acc : Accepted c s r) (tag : c.tag = 9) :
    r.st.pwChain = chainId h r.st.self r.st.pwId c.allowance r.st.payer r.st.payee := by
  have opened : s.seq ≠ 0 := by
    intro z
    obtain ⟨t3, -⟩ := accepted_born acc z
    rw [tag] at t3
    exact absurd t3 (by decide)
  obtain ⟨-, -, -, payer, payee, -⟩ := step_terms acc.1 opened
  have self := step_self acc.1 opened
  obtain ⟨all, rfl⟩ := acc.at (a := pin) (by rw [tag]; simp [arms])
  arm_facts all
  obtain ⟨-, -, -, -, -, -, -, -, ⟨⟨⟨p15, p16⟩, dom⟩, dig⟩, -⟩ := all
  rw [payer, payee, self]
  show (⟨c.p4, c.p5, c.p6, c.p7⟩ : D4) = chainId h s.self c.payword c.allowance s.payer s.payee
  rw [← dig, port, chainId, dom, p15, p16]

/-! ## One escrow from opening to expiry

Every operation has a call it accepts and the checks have calls they refuse:
a cell opened with a budget of `1000`, settled, extended, held and settled by
the payee at the hold's era, released, pinned and paid by voucher, moved, and
expired; and beside it the same cell frozen and activated. The codes are the
results' `why` words in order. -/

/-- A call from its context words and its operands. -/
def Call.of (tag caller actor seq : W) (era : W := 0) (co : W := 0) (ceil : W := 0)
    (ps : List W := []) : Call :=
  Call.ofFn fun i =>
    match i with
    | 0 => tag | 1 => caller | 2 => actor | 3 => 0 | 4 => ceil | 5 => era | 6 => seq | 7 => co
    | i + 8 => ps.getD i 0

/-- The refusal codes of a sequence of calls from a state, and the state
    they leave. `none` when a tag names no operation. -/
def codes : List Call → St → Option (List W × St)
  | [], s => some ([], s)
  | c :: cs, s =>
    match step c s with
    | none => none
    | some r => (codes cs r.st).map fun q => (r.why :: q.1, q.2)

private def vacantCell : St := St.ofFn fun _ => 0

private def openedCalls : List Call :=
  [.of 3 7 7 0 (ps := [5, 1000, 10, 100, 7, 8, 9, 1, 2, 3, 4, 5, 6, 7, 40, 41, 42, 43, 44, 45, 46, 47]),
   .of 0 8 7 1 (ceil := 500) (ps := [300]),
   .of 1 7 7 2 (ps := [200])]

private def paidCalls : List Call :=
  openedCalls ++
  [.of 4 7 7 3 (era := 50),
   .of 0 8 7 4 (era := 50) (ceil := 500) (ps := [400]),
   .of 0 8 7 5 (era := 51) (ceil := 500) (ps := [450]),
   .of 5 7 7 5 (co := 8),
   .of 9 7 7 6 (ps := [1, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0, 10, 5, 4, 7, 8, 0, 0, 0, 0, chainDomain,
     2, 0, 0, 0]),
   .of 10 8 8 7 (ps := [3, 4, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0]),
   .of 6 7 7 8 (ps := [11, 12, 13, 14, 15, 16, 17]),
   .of 8 9 9 8 (ps := [11, 12, 13, 14, 15, 16, 17]),
   .of 2 7 7 9 (era := 300),
   .of 0 8 7 10 (ceil := 500) (ps := [460])]

private def movedCalls : List Call :=
  openedCalls ++
  [.of 6 7 7 3 (ps := [11, 12, 13, 14, 15, 16, 17]),
   .of 0 8 7 4 (ceil := 500) (ps := [400]),
   .of 7 0 0 4 (ps := [2, 2, 3, 4, 5, 6, 7]),
   .of 7 0 0 4 (ps := [1, 2, 3, 4, 5, 6, 7]),
   .of 0 8 7 5 (ceil := 500) (ps := [400])]

#guard (codes paidCalls vacantCell).map (·.1) = some [0, 0, 0, 0, 0, 12, 0, 0, 0, 17, 0, 0, 4]
#guard (codes paidCalls vacantCell).map (fun q => (q.2.settled, q.2.closed, q.2.pwTicks, q.2.seq)) =
  some (415, 1, 3, 10)
#guard (codes movedCalls vacantCell).map (·.1) = some [0, 0, 0, 0, 8, 23, 0, 0]
#guard (codes movedCalls vacantCell).map (fun q => (q.2.domain, q.2.frozen, q.2.settled)) =
  some (⟨11, 12, 13, 14, 15, 16, 17⟩, 0, 400)
#guard (codes movedCalls vacantCell).map (·.2.self) = some ⟨40, ⟨41, 42, 43, 44, 45, 46, 47⟩⟩
#guard (step (.of 3 7 7 0 (ps := [5, 1000, 10, 100, 7, 8, 9, 1, 2, 3, 4, 5, 6, 7, 40])) vacantCell).map
  (·.why) = some 16
#guard step (.of 11 0 0 0) vacantCell |>.isNone

#assert_std_axioms step_refused accepted_seq step_self accepted_born step_terms accepted_authority
#assert_std_axioms accepted_frozen accepted_held step_conserves accepted_voucher voucher_chain
#assert_std_axioms pin_chained pin_chain

end PanZk.Bushel.Escrow
