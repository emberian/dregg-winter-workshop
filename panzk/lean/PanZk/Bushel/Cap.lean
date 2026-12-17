import PanZk.Bushel.ClassKit

/-!
# The capability class: a grant as a cell

A capability is a cell that holds one grant: on the objects of its scope,
its holder may act for its root on the operations of its mask, spending the
units of its slice, until its expiry (`Grant`, the words of
`PanZk.Bushel.AuthGrant`). This file is the state machine of that cell.

* `mint`: a principal makes the capability it holds on itself: root and
  holder are the caller, every operation, every object, the whole slice.
* `derive`: a vacant cell becomes a capability with the grant, holder,
  parent and parent epoch the call states, and records the call's caller as
  its `deriver`. The step does not see the parent: that the deriver is the
  parent's holder and the grant is inside the parent's is what a Join of
  the two cells checks (`Derived`), and until then the cell is not vouched.
* `exercise`: the holder uses the capability for the operations `ops` on a
  target, charging `amount` units to its meter. A derived capability is
  exercised only while vouched, and the exercise spends the voucher: each
  use of a derived capability follows a Join with a state of its parent.
  The turn publishes the root and the slice, the words a call context is
  made of.
* `revoke`: the holder moves the capability to its next epoch. A child
  states the epoch it was derived at, so no Join vouches an earlier child
  against this state or a later one (`revoke_blocks`).
* `drop`: the holder ends the capability; a dropped cell accepts nothing.

What moved from the Rust table (`panzk-zkvm/src/bushel_host.rs`, `CapTable`).
There a capability is a slot of its holder's node with the identities of
its ancestors, delegation writes into another object's node, and revocation
walks every node for slots descending from one identity. Here a capability
is its own cell: delegation is a `derive` signed by the parent's holder,
which touches no cell but the child, and revocation is one word of the
parent. `Grant.Within` is `attenuates64` (`PanZk.Authmesh.Decision`) on
words, `Covers` is `covers64`, and the meter is `chargeFits64`.

`joins` is the class's Join and `joinProg joinParms` the program that
computes it (`join_run`): on the words of a parent's state and a child's it
decides `vouches`, which gives `Derived` (`vouches_derived`).

`Lin pubs` is the lineage of a capability in the turns a history published:
the `mint` its root made, or the `derive` its deriver made together with the
lineage of a parent whose holder that deriver is and whose grant its grant
is attenuated from. `PanZk.Bushel.CapCell` shows that every capability a
history can exercise has a lineage in that history's own turns
(`run_lineage`), so its grant is inside the grant of a `mint` its root made
(`lin_origin`).

Not carried over: the rule that a delegation's recipient is an object the
delegator already holds a capability to (the `via` slot of
`CapTable::delegate_slot`), and third-party caveats.
-/

namespace PanZk.Bushel.Cap

open PanZk.Bushel
open PanZk.Bushel.Kit

set_option autoImplicit false

/-! ## Grants -/

/-- What a capability grants: act for `root` on the operations of `mask`, on
    the objects of the scope (`scopeTag` `0`: every object; `1`: every
    object of class `scopeB`; `2`: the object `scope` of class `scopeB`),
    spending the units `[offset, offset + cap)`, until `expiry`. -/
structure Grant where
  root : W
  mask : W
  offset : W
  cap : W
  expiry : W
  scopeTag : W
  scopeB : W
  scope : Name

/-- The scope of `g` contains the object `t` of class `b`. -/
def Covers (g : Grant) (b : W) (t : Name) : Prop :=
  g.scopeTag = 0 ∨ (g.scopeTag = 1 ∧ b = g.scopeB) ∨ (g.scopeTag = 2 ∧ b = g.scopeB ∧ g.scope = t)

/-- The scope of `g` is no wider than the scope of `p` (`narrows64`). -/
def Narrows (g p : Grant) : Prop :=
  (p.scopeTag = 0 ∧ (g.scopeTag = 0 ∨ g.scopeTag = 1 ∨ g.scopeTag = 2)) ∨
  (p.scopeTag = 1 ∧ (g.scopeTag = 1 ∨ g.scopeTag = 2) ∧ g.scopeB = p.scopeB) ∨
  (p.scopeTag = 2 ∧ g.scopeTag = 2 ∧ g.scopeB = p.scopeB ∧ g.scope = p.scope)

/-- `g` grants nothing `p` does not (`attenuates64`): the same root, a scope
    no wider, a sub-mask, a slice inside `p`'s, no later expiry. -/
def Grant.Within (g p : Grant) : Prop :=
  g.root = p.root ∧ Narrows g p ∧ g.mask &&& p.mask = g.mask ∧
    p.offset.toNat ≤ g.offset.toNat ∧
    g.offset.toNat + g.cap.toNat ≤ p.offset.toNat + p.cap.toNat ∧
    g.expiry.toNat ≤ p.expiry.toNat

/-! ## States and calls -/

/-- The thirty-six state words of a capability. `seq = 0` is a vacant cell.
    `parent` is the zero name for a minted capability. -/
structure St where
  seq : W
  dropped : W
  root : W
  holder : W
  mask : W
  offset : W
  cap : W
  expiry : W
  scopeTag : W
  scopeB : W
  scope : Name
  spent : W
  epoch : W
  vouched : W
  deriver : W
  parentEpoch : W
  parent : Name
  self : Name

def St.grant (s : St) : Grant :=
  ⟨s.root, s.mask, s.offset, s.cap, s.expiry, s.scopeTag, s.scopeB, s.scope⟩

def St.cells (s : St) : List W :=
  [s.seq, s.dropped, s.root, s.holder, s.mask, s.offset, s.cap, s.expiry, s.scopeTag, s.scopeB,
   s.scope.a, s.scope.b, s.scope.c, s.scope.d, s.scope.e, s.scope.f, s.scope.g,
   s.spent, s.epoch, s.vouched, s.deriver, s.parentEpoch,
   s.parent.a, s.parent.b, s.parent.c, s.parent.d, s.parent.e, s.parent.f, s.parent.g,
   s.self.a, s.self.b, s.self.c, s.self.d, s.self.e, s.self.f, s.self.g]

def St.ofFn (g : Nat → W) : St where
  seq := g 0
  dropped := g 1
  root := g 2
  holder := g 3
  mask := g 4
  offset := g 5
  cap := g 6
  expiry := g 7
  scopeTag := g 8
  scopeB := g 9
  scope := ⟨g 10, g 11, g 12, g 13, g 14, g 15, g 16⟩
  spent := g 17
  epoch := g 18
  vouched := g 19
  deriver := g 20
  parentEpoch := g 21
  parent := ⟨g 22, g 23, g 24, g 25, g 26, g 27, g 28⟩
  self := ⟨g 29, g 30, g 31, g 32, g 33, g 34, g 35⟩

theorem St.cells_ofFn (g : Nat → W) : (St.ofFn g).cells = (List.range 36).map g := rfl

theorem St.cells_inj {s t : St} (h : s.cells = t.cells) : s = t := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ⟨_, _, _, _, _, _, _⟩, _, _, _, _, _,
    ⟨_, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _⟩⟩ := s
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ⟨_, _, _, _, _, _, _⟩, _, _, _, _, _,
    ⟨_, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _⟩⟩ := t
  simp only [St.cells, List.cons.injEq, and_true] at h
  simp [h]

/-- The thirty-eight words of a call: the operation, the six words of its
    verified context, the sequence number it was signed at, the second
    signer, and thirty operand words whose meaning the operation gives. -/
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
  p26 : W
  p27 : W
  p28 : W
  p29 : W

def Call.words (c : Call) : List W :=
  [c.tag, c.caller, c.actor, c.floor, c.ceil, c.era, c.seq, c.co, c.p0, c.p1, c.p2, c.p3, c.p4,
   c.p5, c.p6, c.p7, c.p8, c.p9, c.p10, c.p11, c.p12, c.p13, c.p14, c.p15, c.p16, c.p17, c.p18,
   c.p19, c.p20, c.p21, c.p22, c.p23, c.p24, c.p25, c.p26, c.p27, c.p28, c.p29]

def Call.ofFn (g : Nat → W) : Call :=
  ⟨g 0, g 1, g 2, g 3, g 4, g 5, g 6, g 7, g 8, g 9, g 10, g 11, g 12, g 13, g 14, g 15, g 16,
   g 17, g 18, g 19, g 20, g 21, g 22, g 23, g 24, g 25, g 26, g 27, g 28, g 29, g 30, g 31,
   g 32, g 33, g 34, g 35, g 36, g 37⟩

theorem Call.words_ofFn (g : Nat → W) : (Call.ofFn g).words = (List.range 38).map g := rfl

/-- The name a `mint` or a `derive` gives the cell (`p14 .. p20`). -/
def Call.selfName (c : Call) : Name := ⟨c.p14, c.p15, c.p16, c.p17, c.p18, c.p19, c.p20⟩

/-- The parent a `derive` states (`p23 .. p29`). -/
def Call.parentName (c : Call) : Name := ⟨c.p23, c.p24, c.p25, c.p26, c.p27, c.p28, c.p29⟩

/-- The target of an `exercise` (`p3 .. p9`), an object of class `p2`. -/
def Call.target (c : Call) : Name := ⟨c.p3, c.p4, c.p5, c.p6, c.p7, c.p8, c.p9⟩

/-! ## Reasons and results -/

/-- Why a call is refused. Codes up to `24` are the escrow's for the same
    reasons. -/
inductive Why where
  /-- The caller is not the capability's holder. -/
  | unauthorizedCaller
  /-- The call was signed at another sequence number. -/
  | staleSeq
  /-- The cell is already open. -/
  | occupied
  /-- The cell has not been opened. -/
  | vacant
  | badParams
  /-- The sequence number or the epoch has no successor. -/
  | exhausted
  /-- The capability was dropped. -/
  | dropped
  /-- The verified era is past the grant's expiry. -/
  | expired
  /-- The mask lacks an operation of the call. -/
  | notPermitted
  /-- The scope does not contain the target. -/
  | outOfScope
  /-- The charge does not fit what is left of the slice. -/
  | overCap
  /-- A derived capability that no Join has vouched since its last use. -/
  | notVouched
  deriving DecidableEq, Repr

def Why.code : Why → W
  | .unauthorizedCaller => 1
  | .staleSeq => 7
  | .occupied => 14
  | .vacant => 15
  | .badParams => 16
  | .exhausted => 24
  | .dropped => 25
  | .expired => 26
  | .notPermitted => 28
  | .outOfScope => 29
  | .overCap => 30
  | .notVouched => 31

theorem Why.code_ne_zero (y : Why) : y.code ≠ 0 := by cases y <;> decide

/-- What a call leaves: the state after it, the code of its refusal (`0`
    when accepted), and for an exercise the root it acts for and the first
    unit and the end of its slice. -/
structure Result where
  st : St
  why : W
  root : W
  floor : W
  ceil : W

/-- The four result words a call publishes. -/
def Result.results (r : Result) : List W := [r.why, r.root, r.floor, r.ceil]

def Result.cells (r : Result) : List W := r.st.cells ++ r.results

def refuse (s : St) (y : Why) : Result := ⟨s, y.code, 0, 0, 0⟩

/-! ## The operations -/

abbrev Arm := Kit.Arm Call St Result Why

/-- `mint name` (`p14 .. p20`): the caller makes the capability it holds on
    itself (`AuthGrant::own`). -/
def mint : Arm where
  checks c s :=
    [(s.seq == 0, .occupied), (c.seq == 0, .staleSeq), (c.selfName.any != 0, .badParams)]
  ok c _ :=
    ⟨{ seq := 1, dropped := 0, root := c.caller, holder := c.caller, mask := maxW, offset := 0,
       cap := maxW, expiry := maxW, scopeTag := 0, scopeB := 0, scope := .zero, spent := 0,
       epoch := 0, vouched := 0, deriver := 0, parentEpoch := 0, parent := .zero,
       self := c.selfName }, 0, 0, 0, 0⟩

/-- `derive holder mask offset cap expiry scope name root epoch parent`
    (`p0 .. p29`): a vacant cell becomes the capability the call states,
    derived by the caller from `parent` at `epoch`. Its slice ends within a
    word. -/
def derive : Arm where
  checks c s :=
    [(s.seq == 0, .occupied), (c.seq == 0, .staleSeq),
     (c.selfName.any != 0 && c.parentName.any != 0, .badParams),
     (leW c.p2 (c.p2 + c.p3), .badParams)]
  ok c _ :=
    ⟨{ seq := 1, dropped := 0, root := c.p21, holder := c.p0, mask := c.p1, offset := c.p2,
       cap := c.p3, expiry := c.p4, scopeTag := c.p5, scopeB := c.p6,
       scope := ⟨c.p7, c.p8, c.p9, c.p10, c.p11, c.p12, c.p13⟩, spent := 0, epoch := 0,
       vouched := 0, deriver := c.caller, parentEpoch := c.p22, parent := c.parentName,
       self := c.selfName }, 0, 0, 0, 0⟩

/-- What every operation on an open capability checks: the cell is open, the
    call was signed at its sequence number, that number has a successor, the
    capability was not dropped, and the caller is its holder. -/
def live (c : Call) (s : St) : List (Bool × Why) :=
  [(s.seq != 0, .vacant), (c.seq == s.seq, .staleSeq), (s.seq != maxW, .exhausted),
   (s.dropped == 0, .dropped), (c.caller == s.holder, .unauthorizedCaller)]

/-- `exercise ops amount class target` (`p0 .. p9`; `p10 .. p16` are words
    the turn publishes and no check reads): the holder uses the capability
    for the operations `ops` on `target`, charging `amount` units. -/
def exercise : Arm where
  checks c s := live c s ++
    [(s.parent.any == 0 || s.vouched != 0, .notVouched),
     (leW c.era s.expiry, .expired),
     (c.p0 != 0 && (c.p0 &&& s.mask) == c.p0, .notPermitted),
     (s.scopeTag == 0 || s.scopeTag == 1 && c.p2 == s.scopeB ||
        s.scopeTag == 2 && c.p2 == s.scopeB && s.scope.is c.p3 c.p4 c.p5 c.p6 c.p7 c.p8 c.p9,
       .outOfScope),
     (leW s.spent s.cap && leW c.p1 (s.cap - s.spent), .overCap)]
  ok c s :=
    ⟨{ s with spent := s.spent + c.p1, vouched := 0, seq := s.seq + 1 }, 0, s.root, s.offset,
      s.offset + s.cap⟩

/-- `revoke`: the holder moves the capability to its next epoch. -/
def revoke : Arm where
  checks c s := live c s ++ [(s.epoch != maxW, .exhausted)]
  ok _ s := ⟨{ s with epoch := s.epoch + 1, seq := s.seq + 1 }, 0, 0, 0, 0⟩

/-- `drop`: the holder ends the capability. -/
def drop : Arm where
  checks := live
  ok _ s := ⟨{ s with dropped := 1, seq := s.seq + 1 }, 0, 0, 0, 0⟩

/-- The operations by tag. -/
def arms : List (W × Arm) := [(0, mint), (1, derive), (2, exercise), (3, revoke), (4, drop)]

/-- **The capability's step.** The result of call `c` on state `s`, or
    `none` when the tag names no operation. -/
def step (c : Call) (s : St) : Option Result := Kit.step Call.tag refuse arms c s

/-! ## The program -/

/-- Thirty-eight argument words, forty cells: the thirty-six state words and
    four result words. -/
def sg : ProgSig := ⟨38, 40, 8192#64⟩

/-- The environment a call starts from: its words, the state, four zero
    result cells, and the accept flag. -/
def env (c : Call) (s : St) : List W := opEnv c.words (s.cells ++ [0, 0, 0, 0])

/-- The capability's two sides: its refusal code lives in slot `74`. -/
def shape : Shape Call St Result Why where
  sg := sg
  why := 74
  code := Why.code
  env := env
  cells := Result.cells
  refuse := refuse
  tag := Call.tag
  tag_env := fun _ _ => rfl
  refuse_cells := fun _ _ _ => by kernel_rfl

namespace Slot

/-- Operand `i` of the call. -/
abbrev p (i : Nat) : BExp := .var (8 + i)
abbrev caller : BExp := .var 1
abbrev era : BExp := .var 5
abbrev cseq : BExp := .var 6
abbrev seq : BExp := .var 38
abbrev dropped : BExp := .var 39
abbrev root : BExp := .var 40
abbrev holder : BExp := .var 41
abbrev mask : BExp := .var 42
abbrev offset : BExp := .var 43
abbrev cap : BExp := .var 44
abbrev expiry : BExp := .var 45
abbrev scopeTag : BExp := .var 46
abbrev scopeB : BExp := .var 47
abbrev spent : BExp := .var 55
abbrev epoch : BExp := .var 56
abbrev vouched : BExp := .var 57

end Slot

open Slot

def bump : Nat × BExp := (38, .add seq (.lit 1))

def liveG : List (G × Why) :=
  [(G.ne seq (.lit 0), .vacant), (G.eq cseq seq, .staleSeq), (G.ne seq (.const maxW), .exhausted),
   (G.eq dropped (.lit 0), .dropped), (G.eq caller holder, .unauthorizedCaller)]

def mintP : PArm Why where
  tag := 0
  gs := [(G.eq seq (.lit 0), .occupied), (G.eq cseq (.lit 0), .staleSeq),
    (G.ne (anyAt 22) (.lit 0), .badParams)]
  body := sets ([(38, .lit 1), (39, .lit 0), (40, caller), (41, caller), (42, .const maxW),
      (43, .lit 0), (44, .const maxW), (45, .const maxW)] ++ clear 9 46 ++ clear 5 55 ++
    clear 7 60 ++ load 7 14 67)

def deriveP : PArm Why where
  tag := 1
  gs := [(G.eq seq (.lit 0), .occupied), (G.eq cseq (.lit 0), .staleSeq),
    (G.all [G.ne (anyAt 22) (.lit 0), G.ne (anyAt 31) (.lit 0)], .badParams),
    (G.le (p 2) (.add (p 2) (p 3)), .badParams)]
  body := sets ([(38, .lit 1), (39, .lit 0), (40, p 21), (41, p 0), (42, p 1), (43, p 2),
      (44, p 3), (45, p 4), (46, p 5), (47, p 6)] ++ load 7 7 48 ++
    [(55, .lit 0), (56, .lit 0), (57, .lit 0), (58, caller), (59, p 22)] ++ load 7 23 60 ++
    load 7 14 67)

def exerciseP : PArm Why where
  tag := 2
  gs := liveG ++
    [(G.any [G.eq (anyAt 60) (.lit 0), G.ne vouched (.lit 0)], .notVouched),
     (G.le era expiry, .expired),
     (G.all [G.ne (p 0) (.lit 0), G.eq (.and (p 0) mask) (p 0)], .notPermitted),
     (G.any [G.eq scopeTag (.lit 0), G.all [G.eq scopeTag (.lit 1), G.eq (p 2) scopeB],
        G.all [G.eq scopeTag (.lit 2), G.eq (p 2) scopeB, isE 7 3 48]], .outOfScope),
     (G.all [G.le spent cap, G.le (p 1) (.sub cap spent)], .overCap)]
  body := sets [(75, root), (76, offset), (77, .add offset cap), (55, .add spent (p 1)),
    (57, .lit 0), bump]

def revokeP : PArm Why where
  tag := 3
  gs := liveG ++ [(G.ne epoch (.const maxW), .exhausted)]
  body := sets [(56, .add epoch (.lit 1)), bump]

def dropP : PArm Why where
  tag := 4
  gs := liveG
  body := sets [(39, .lit 1), bump]

/-- The arms, in the order of `arms`. -/
def parms : List (PArm Why) := [mintP, deriveP, exerciseP, revokeP, dropP]

/-- **The capability class.** -/
def capProg : BushelProg := dispatch shape parms

theorem mint_run (c : Call) (s : St) :
    ((mintP.prog shape).run sg (env c s)).1 = some (mint.run refuse c s).cells := by
  arm_link shape

theorem derive_run (c : Call) (s : St) :
    ((deriveP.prog shape).run sg (env c s)).1 = some (derive.run refuse c s).cells := by
  arm_link shape

theorem exercise_run (c : Call) (s : St) :
    ((exerciseP.prog shape).run sg (env c s)).1 = some (exercise.run refuse c s).cells := by
  arm_link shape

theorem revoke_run (c : Call) (s : St) :
    ((revokeP.prog shape).run sg (env c s)).1 = some (revoke.run refuse c s).cells := by
  arm_link shape

theorem drop_run (c : Call) (s : St) :
    ((dropP.prog shape).run sg (env c s)).1 = some (drop.run refuse c s).cells := by
  arm_link shape

/-- **The program computes the step**, for every thirty-eight argument words
    and every state. -/
theorem run_words (c : Call) (s : St) :
    (capProg.run sg (env c s)).1 = (step c s).map Result.cells :=
  dispatch_run shape parms arms c s
    (.cons ⟨rfl, mint_run c s⟩ <| .cons ⟨rfl, derive_run c s⟩ <| .cons ⟨rfl, exercise_run c s⟩ <|
     .cons ⟨rfl, revoke_run c s⟩ <| .cons ⟨rfl, drop_run c s⟩ .nil)

theorem cap_ok : capProg.ok sg = true := by decide +kernel

/-- Every path of the program takes at most three ticks. -/
theorem cap_ticks : capProg.maxTicks ≤ 3 := by decide +kernel

/-! ## What every call satisfies -/

theorem step_some {c : Call} {s : St} {r : Result} (h : step c s = some r) :
    ∃ a, (c.tag, a) ∈ arms ∧ r = a.run refuse c s :=
  Kit.step_some h

set_option hygiene false in
/-- Split a membership in `arms` into its five operations; `tag` names the call's tag. -/
macro "each_arm" h:ident : tactic =>
  `(tactic| (
    simp only [arms, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at $h:ident
    rcases $h:ident with ⟨tag, rfl⟩ | ⟨tag, rfl⟩ | ⟨tag, rfl⟩ | ⟨tag, rfl⟩ | ⟨tag, rfl⟩))

theorem ok_why {t : W} {a : Arm} (mem : (t, a) ∈ arms) (c : Call) (s : St) :
    (a.ok c s).why = 0 := by
  each_arm mem <;> rfl

/-- A call is accepted when its result reports no refusal. -/
def Accepted (c : Call) (s : St) (r : Result) : Prop := step c s = some r ∧ r.why = 0

theorem Accepted.arm {c : Call} {s : St} {r : Result} (h : Accepted c s r) :
    ∃ a, (c.tag, a) ∈ arms ∧ (∀ ch ∈ a.checks c s, ch.1 = true) ∧ r = a.ok c s := by
  obtain ⟨a, mem, rfl⟩ := step_some h.1
  rcases a.run_cases refuse c s with ⟨e, all⟩ | ⟨y, e⟩
  · exact ⟨a, mem, all, e⟩
  · have := h.2
    rw [e] at this
    exact absurd this y.code_ne_zero

/-- **A refused call changes nothing.** -/
theorem step_refused {c : Call} {s : St} {r : Result} (h : step c s = some r) (code : r.why ≠ 0) :
    r.st = s := by
  obtain ⟨a, mem, rfl⟩ := step_some h
  rcases a.run_cases refuse c s with ⟨e, _⟩ | ⟨y, e⟩
  · rw [e] at code
    exact absurd (ok_why mem c s) code
  · rw [e]
    rfl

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
  `(tactic| simp only [mint, derive, exercise, revoke, drop, live, List.cons_append,
      List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, leW_iff, ltW_iff,
      Name.is_iff, Name.any_eq_zero] at $h:ident)

private theorem next (x : W) (hx : x ≠ maxW) : (x + 1).toNat = x.toNat + 1 := by
  unfold maxW at hx
  bv_omega

/-- **A call is good for one state.** An accepted call was signed at the
    cell's sequence number, and the cell's sequence number after it is the
    next one. -/
theorem accepted_seq {c : Call} {s : St} {r : Result} (h : Accepted c s r) :
    c.seq = s.seq ∧ r.st.seq.toNat = s.seq.toNat + 1 := by
  obtain ⟨a, mem, all, rfl⟩ := h.arm
  each_arm mem <;> arm_facts all
  case _ =>
    obtain ⟨vac, sq, -⟩ := all
    exact ⟨sq.trans vac.symm, by rw [show s.seq = 0#64 from vac]; rfl⟩
  case _ =>
    obtain ⟨vac, sq, -⟩ := all
    exact ⟨sq.trans vac.symm, by rw [show s.seq = 0#64 from vac]; rfl⟩
  case _ => exact ⟨all.2.1, next _ all.2.2.1⟩
  case _ => exact ⟨all.2.1, next _ all.2.2.1⟩
  case _ => exact ⟨all.2.1, next _ all.2.2.1⟩

/-- The words of a capability that no operation on an open cell writes: its
    grant, its holder, who derived it, from what and at which epoch, and its
    name. -/
def St.Same (s t : St) : Prop :=
  t.grant = s.grant ∧ t.holder = s.holder ∧ t.deriver = s.deriver ∧
    t.parentEpoch = s.parentEpoch ∧ t.parent = s.parent ∧ t.self = s.self

/-- A derived capability may be used while vouched; a minted one always. -/
def Entitled (s : St) : Prop := s.parent = .zero ∨ s.vouched ≠ 0

/-- **A capability is never widened in place.** Whatever a call on an open
    cell does, the grant, the holder, the deriver, the parent and its epoch
    and the name stay as they were; the epoch does not go back; the meter
    stays within the slice if it was; and a capability entitled after the
    call was entitled before it. -/
theorem step_open {c : Call} {s : St} {r : Result} (h : step c s = some r) (opened : s.seq ≠ 0) :
    s.Same r.st ∧ s.epoch.toNat ≤ r.st.epoch.toNat ∧ r.st.seq ≠ 0 ∧
      (s.spent.toNat ≤ s.cap.toNat → r.st.spent.toNat ≤ r.st.cap.toNat) ∧
      (Entitled r.st → Entitled s) := by
  by_cases code : r.why = 0
  · have acc : Accepted c s r := ⟨h, code⟩
    have nz : r.st.seq ≠ 0 := by
      intro z
      have := (accepted_seq acc).2
      rw [z] at this
      simp at this
    obtain ⟨a, mem, all, rfl⟩ := acc.arm
    each_arm mem <;> arm_facts all
    case _ => exact absurd all.1 opened
    case _ => exact absurd all.1 opened
    case _ =>
      obtain ⟨-, -, -, -, -, ent, -, -, -, le, room⟩ := all
      refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, Nat.le_refl _, nz, fun _ => ?_, fun e => ?_⟩
      · show (s.spent + c.p1).toNat ≤ s.cap.toNat
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr le)] at room
        rw [BitVec.toNat_add]
        have := s.cap.isLt
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      · rcases e with z | v
        · exact .inl z
        · exact absurd rfl v
    case _ =>
      refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, nz, fun i => i, fun e => e⟩
      show s.epoch.toNat ≤ (s.epoch + 1).toNat
      rw [next _ all.2.2.2.2.2]
      omega
    case _ => exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, Nat.le_refl _, nz, fun i => i, fun e => e⟩
  · rw [step_refused h code]
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, Nat.le_refl _, opened, fun i => i, fun e => e⟩

/-- **How a capability comes to be.** An accepted call on a vacant cell is a
    `mint` or a `derive`. The cell takes the name the call states, is not
    vouched, has spent nothing, and its slice ends within a word. Minted, it
    has no parent and its root and holder are the caller. Derived, it
    records the caller as its deriver. -/
theorem accepted_born {c : Call} {s : St} {r : Result} (h : Accepted c s r) (vacant : s.seq = 0) :
    r.st.vouched = 0 ∧ r.st.spent = 0 ∧ r.st.self = c.selfName ∧
      r.st.offset.toNat + r.st.cap.toNat < 2 ^ 64 ∧
      ((c.tag = 0 ∧ r.st.parent = .zero ∧ r.st.root = r.st.holder ∧ r.st.holder = c.caller) ∨
        (c.tag = 1 ∧ r.st.deriver = c.caller)) := by
  obtain ⟨a, mem, all, rfl⟩ := h.arm
  each_arm mem <;> arm_facts all
  case _ =>
    exact ⟨rfl, rfl, rfl, show (0 : W).toNat + maxW.toNat < 2 ^ 64 by decide,
      .inl ⟨tag, rfl, rfl, rfl⟩⟩
  case _ =>
    obtain ⟨-, -, -, fits⟩ := all
    refine ⟨rfl, rfl, rfl, ?_, .inr ⟨tag, rfl⟩⟩
    show c.p2.toNat + c.p3.toNat < 2 ^ 64
    rw [BitVec.toNat_add] at fits
    have := c.p2.isLt
    have := c.p3.isLt
    omega
  case _ => exact absurd vacant all.1
  case _ => exact absurd vacant all.1
  case _ => exact absurd vacant all.1

/-- Grant `g` admits the operations `ops` on the object `t` of class `b` at
    `era`. -/
def Grant.Admits (g : Grant) (ops b : W) (t : Name) (era : W) : Prop :=
  ops &&& g.mask = ops ∧ Covers g b t ∧ era.toNat ≤ g.expiry.toNat

/-- **What an accepted exercise is.** The caller is the holder of a
    capability that was not dropped and is entitled; its grant admits the
    operations on the target at the verified era; the charge is added to the
    meter, which stays within the slice; the voucher is spent; and the turn
    publishes the root and the slice of the grant. -/
theorem accepted_exercise {c : Call} {s : St} {r : Result} (h : Accepted c s r) (ht : c.tag = 2) :
    c.caller = s.holder ∧ s.dropped = 0 ∧ Entitled s ∧ c.p0 ≠ 0 ∧
      s.grant.Admits c.p0 c.p2 c.target c.era ∧
      r.st.spent.toNat = s.spent.toNat + c.p1.toNat ∧ r.st.spent.toNat ≤ s.cap.toNat ∧
      r.st.vouched = 0 ∧ r.root = s.root ∧ r.floor = s.offset ∧ r.ceil = s.offset + s.cap := by
  obtain ⟨all, rfl⟩ := h.at (a := exercise)
    (by rw [ht]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  arm_facts all
  obtain ⟨-, -, -, alive, caller, ent, era, ⟨nz, sub⟩, cov, le, room⟩ := all
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr le)] at room
  have sum : (s.spent + c.p1).toNat = s.spent.toNat + c.p1.toNat := by
    rw [BitVec.toNat_add]
    have := s.cap.isLt
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨caller, alive, ent, nz, ⟨sub, ?_, era⟩, sum, by show (s.spent + c.p1).toNat ≤ _; omega,
    rfl, rfl, rfl, rfl⟩
  rcases cov with (any | ⟨one, b⟩) | ⟨⟨two, b⟩, t⟩
  · exact .inl any
  · exact .inr (.inl ⟨one, b⟩)
  · exact .inr (.inr ⟨two, b, t⟩)

/-- **What an accepted revoke is.** The caller is the holder, and the
    capability is at its next epoch. -/
theorem accepted_revoke {c : Call} {s : St} {r : Result} (h : Accepted c s r) (ht : c.tag = 3) :
    c.caller = s.holder ∧ r.st.epoch.toNat = s.epoch.toNat + 1 := by
  obtain ⟨all, rfl⟩ := h.at (a := revoke)
    (by rw [ht]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))
  arm_facts all
  exact ⟨all.2.2.2.2.1, next _ all.2.2.2.2.2⟩

/-- **A dropped capability accepts nothing.** -/
theorem accepted_alive {c : Call} {s : St} {r : Result} (h : Accepted c s r) (opened : s.seq ≠ 0) :
    s.dropped = 0 ∧ c.caller = s.holder := by
  obtain ⟨a, mem, all, rfl⟩ := h.arm
  each_arm mem <;> arm_facts all
  case _ => exact absurd all.1 opened
  case _ => exact absurd all.1 opened
  case _ => exact ⟨all.2.2.2.1, all.2.2.2.2.1⟩
  case _ => exact ⟨all.2.2.2.1, all.2.2.2.2.1⟩
  case _ => exact ⟨all.2.2.2.1, all.2.2.2.2⟩

/-! ## Grants inside grants -/

/-- Every object the narrower scope contains, the wider contains. -/
theorem Narrows.covers {g p : Grant} (n : Narrows g p) {b : W} {t : Name} (c : Covers g b t) :
    Covers p b t := by
  have z1 : ¬ ((0 : W) = 1) := by decide
  have z2 : ¬ ((0 : W) = 2) := by decide
  have o2 : ¬ ((1 : W) = 2) := by decide
  rcases n with ⟨any, -⟩ | ⟨one, tags, cls⟩ | ⟨two, tag, cls, obj⟩
  · exact .inl any
  · refine .inr (.inl ⟨one, ?_⟩)
    rcases c with z | ⟨_, b1⟩ | ⟨_, b2, _⟩
    · rcases tags with t1 | t2
      · exact absurd (z.symm.trans t1) z1
      · exact absurd (z.symm.trans t2) z2
    · exact b1.trans cls
    · exact b2.trans cls
  · refine .inr (.inr ⟨two, ?_, ?_⟩)
    · rcases c with z | ⟨o, _⟩ | ⟨_, b2, _⟩
      · exact absurd (z.symm.trans tag) z2
      · exact absurd (o.symm.trans tag) o2
      · exact b2.trans cls
    · rcases c with z | ⟨o, _⟩ | ⟨_, _, t2⟩
      · exact absurd (z.symm.trans tag) z2
      · exact absurd (o.symm.trans tag) o2
      · exact obj.symm.trans t2

/-- `g` is inside `p`: the same root, every use `g` admits `p` admits, and
    the slice of `g` is inside the slice of `p`. -/
def Grant.Inside (g p : Grant) : Prop :=
  g.root = p.root ∧ (∀ ops b t era, g.Admits ops b t era → p.Admits ops b t era) ∧
    p.offset.toNat ≤ g.offset.toNat ∧
    g.offset.toNat + g.cap.toNat ≤ p.offset.toNat + p.cap.toNat

theorem Grant.Inside.refl (g : Grant) : g.Inside g :=
  ⟨rfl, fun _ _ _ _ a => a, Nat.le_refl _, Nat.le_refl _⟩

theorem Grant.Inside.trans {g p q : Grant} (a : g.Inside p) (b : p.Inside q) : g.Inside q :=
  ⟨a.1.trans b.1, fun ops cl t era h => b.2.1 ops cl t era (a.2.1 ops cl t era h),
    Nat.le_trans b.2.2.1 a.2.2.1, Nat.le_trans a.2.2.2 b.2.2.2⟩

/-- **An attenuation grants nothing new.** What `Within` checks on words
    gives `Inside`: every use the attenuated grant admits, the grant it was
    attenuated from admits. -/
theorem Grant.Within.inside {g p : Grant} (w : g.Within p) : g.Inside p := by
  obtain ⟨root, narrows, mask, lo, hi, exp⟩ := w
  refine ⟨root, fun ops b t era a => ⟨?_, narrows.covers a.2.1, Nat.le_trans a.2.2 exp⟩, lo, hi⟩
  rw [← a.1, BitVec.and_assoc, mask]

/-! ## Lineage -/

/-- The words a turn of the class publishes: its call, seven header words
    and its result words. -/
def turnWords (c : Call) (header : List W) (r : Result) : List W :=
  c.words ++ header ++ r.results

/-- Among the published turns `pubs` is the accepted `mint`, by the holder
    of `s`, that named the cell of `s`. -/
def MintedIn (pubs : List (List W)) (s : St) : Prop :=
  ∃ (c : Call) (header : List W) (r : Result), turnWords c header r ∈ pubs ∧ r.why = 0 ∧
    c.tag = 0 ∧ c.caller = s.holder ∧ c.selfName = s.self

/-- Among the published turns `pubs` is the accepted `derive`, by the
    deriver of `s`, that named the cell of `s`. -/
def DerivedIn (pubs : List (List W)) (s : St) : Prop :=
  ∃ (c : Call) (header : List W) (r : Result), turnWords c header r ∈ pubs ∧ r.why = 0 ∧
    c.tag = 1 ∧ c.caller = s.deriver ∧ c.selfName = s.self

/-- The lineage of a capability in the published turns `pubs`. Either it has
    no parent, its root holds it, and `pubs` holds the `mint` its holder
    made. Or `pubs` holds the `derive` that made it, its deriver is the
    holder of a capability with a lineage in `pubs`, which it names as its
    parent, and its grant is attenuated from that one's.

    Every link is a published call: a receiver that holds the turns checks
    one signature for each, by the caller the link names. -/
inductive Lin (pubs : List (List W)) : St → Prop where
  | mint {s : St} : MintedIn pubs s → s.parent = .zero → s.root = s.holder → Lin pubs s
  | derive {p c : St} : Lin pubs p → DerivedIn pubs c → c.grant.Within p.grant →
      c.deriver = p.holder → c.parent = p.self → Lin pubs c

theorem MintedIn.mono {a b : List (List W)} (sub : ∀ x ∈ a, x ∈ b) {s : St} (m : MintedIn a s) :
    MintedIn b s := by
  obtain ⟨c, header, r, mem, rest⟩ := m
  exact ⟨c, header, r, sub _ mem, rest⟩

theorem DerivedIn.mono {a b : List (List W)} (sub : ∀ x ∈ a, x ∈ b) {s : St} (m : DerivedIn a s) :
    DerivedIn b s := by
  obtain ⟨c, header, r, mem, rest⟩ := m
  exact ⟨c, header, r, sub _ mem, rest⟩

/-- A lineage in some turns is a lineage in more. -/
theorem Lin.mono {a b : List (List W)} (sub : ∀ x ∈ a, x ∈ b) {s : St} (l : Lin a s) : Lin b s := by
  induction l with
  | mint m none own => exact .mint (m.mono sub) none own
  | derive _ d within by_ from_ ih => exact .derive ih (d.mono sub) within by_ from_

theorem MintedIn.same {pubs : List (List W)} {s t : St} (m : MintedIn pubs s) (same : s.Same t) :
    MintedIn pubs t := by
  obtain ⟨c, header, r, mem, code, tag, caller, name⟩ := m
  exact ⟨c, header, r, mem, code, tag, caller.trans same.2.1.symm, name.trans same.2.2.2.2.2.symm⟩

theorem DerivedIn.same {pubs : List (List W)} {s t : St} (m : DerivedIn pubs s) (same : s.Same t) :
    DerivedIn pubs t := by
  obtain ⟨c, header, r, mem, code, tag, caller, name⟩ := m
  exact ⟨c, header, r, mem, code, tag, caller.trans same.2.2.1.symm,
    name.trans same.2.2.2.2.2.symm⟩

/-- A lineage is a property of words no operation on an open cell writes. -/
theorem Lin.same {pubs : List (List W)} {s t : St} (l : Lin pubs s) (same : s.Same t) :
    Lin pubs t := by
  obtain ⟨grant, holder, deriver, -, parent, -⟩ := id same
  cases l with
  | mint m none own =>
    exact .mint (m.same same) (parent.trans none)
      ((congrArg Grant.root grant).trans (own.trans holder.symm))
  | derive lin d within by_ from_ =>
    exact .derive lin (d.same same) (grant ▸ within) (deriver.trans by_) (parent.trans from_)

/-- **A lineage ends at a mint by the root, and only narrows.** A capability
    with a lineage in `pubs` has an origin: a capability with no parent,
    held by its own root, whose `mint` by that root is among `pubs`, and
    whose grant the capability's grant is inside. So the capability acts for
    a root that made the origin itself, on nothing the origin did not admit,
    with units of the origin's slice. -/
theorem lin_origin {pubs : List (List W)} {c : St} (l : Lin pubs c) :
    ∃ o : St, MintedIn pubs o ∧ o.parent = .zero ∧ o.root = o.holder ∧ c.grant.Inside o.grant := by
  induction l with
  | mint m none own => exact ⟨_, m, none, own, Grant.Inside.refl _⟩
  | derive _ _ within _ _ ih =>
    obtain ⟨o, m, none, own, inside⟩ := ih
    exact ⟨o, m, none, own, within.inside.trans inside⟩

/-! ## What a Join of a parent and a child checks -/

/-- A state `p` of a parent vouches for a state `c` of a child: `p` is open,
    not dropped and itself entitled; `c` names `p` as its parent, at `p`'s
    epoch; `c` was derived by `p`'s holder; and `c`'s grant is attenuated
    from `p`'s. This is a decision on the words of the two states. -/
def Derived (p c : St) : Prop :=
  p.seq ≠ 0 ∧ p.dropped = 0 ∧ Entitled p ∧ c.seq ≠ 0 ∧ c.parent = p.self ∧
    c.parentEpoch = p.epoch ∧ c.deriver = p.holder ∧ c.grant.Within p.grant

/-- The child after a Join vouched for it. -/
def vouch (c : St) : St := { c with vouched := 1 }

/-- **A revoke ends every earlier derivation.** After an accepted revoke on
    a parent, the parent's state vouches for no child an earlier state of it
    vouched for, and neither does any state the parent reaches later
    (`step_open`: the epoch does not go back). -/
theorem revoke_blocks {c : Call} {p q : St} {r : Result} (h : Accepted c p r) (ht : c.tag = 3)
    (later : r.st.epoch.toNat ≤ q.epoch.toNat) {child : St} (d : Derived p child) :
    ¬ Derived q child := by
  intro d'
  have e1 : child.parentEpoch = p.epoch := d.2.2.2.2.2.1
  have e2 : child.parentEpoch = q.epoch := d'.2.2.2.2.2.1
  have := (accepted_revoke h ht).2
  have same : p.epoch.toNat = q.epoch.toNat := by rw [← e1, e2]
  omega

/-! ## The Join, on words

`vouches p c` is the decision the class's Join program makes on the words of
a parent's state and a child's. Its grant clause `Grant.within` is the word
decision `attenuates64` of `PanZk.Authmesh.Decision` on the two grants
(`PanZk.Bushel.CapAuthmesh.within_attenuates64`): the same root, a scope no
wider, a sub-mask, both slices ending within a word and the child's inside
the parent's, no later expiry. -/

/-- The scope of `g` is no wider than the scope of `p`, on words
    (`narrows64`). -/
def narrows (g p : Grant) : Bool :=
  p.scopeTag == 0 && (g.scopeTag == 0 || g.scopeTag == 1 || g.scopeTag == 2) ||
    p.scopeTag == 1 && (g.scopeTag == 1 || g.scopeTag == 2) && g.scopeB == p.scopeB ||
    p.scopeTag == 2 && g.scopeTag == 2 && g.scopeB == p.scopeB &&
      p.scope.is g.scope.a g.scope.b g.scope.c g.scope.d g.scope.e g.scope.f g.scope.g

/-- `g` grants nothing `p` does not, on words (`attenuates64`). -/
def Grant.within (g p : Grant) : Bool :=
  g.root == p.root && narrows g p && (g.mask &&& p.mask) == g.mask &&
    leW g.cap (maxW - g.offset) && leW p.cap (maxW - p.offset) &&
    leW p.offset g.offset && leW (g.offset + g.cap) (p.offset + p.cap) && leW g.expiry p.expiry

theorem narrows_sound {g p : Grant} (h : narrows g p = true) : Narrows g p := by
  simp only [narrows, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Name.is_iff] at h
  rcases h with (⟨any, tags⟩ | ⟨⟨one, tags⟩, cls⟩) | ⟨⟨⟨two, tag⟩, cls⟩, obj⟩
  · refine .inl ⟨any, ?_⟩
    rcases tags with (t | t) | t
    · exact .inl t
    · exact .inr (.inl t)
    · exact .inr (.inr t)
  · exact .inr (.inl ⟨one, tags, cls⟩)
  · refine .inr (.inr ⟨two, tag, cls, ?_⟩)
    rw [obj]

/-- **The word decision gives the attenuation.** -/
theorem Grant.within_sound {g p : Grant} (h : g.within p = true) : g.Within p := by
  simp only [Grant.within, Bool.and_eq_true, beq_iff_eq, leW_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨root, nar⟩, mask⟩, gfit⟩, pfit⟩, lo⟩, hi⟩, exp⟩ := h
  have m : maxW.toNat = 18446744073709551615 := rfl
  have gsub : (maxW - g.offset).toNat = maxW.toNat - g.offset.toNat :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [m]; have := g.offset.isLt; omega))
  have psub : (maxW - p.offset).toNat = maxW.toNat - p.offset.toNat :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [m]; have := p.offset.isLt; omega))
  rw [gsub, m] at gfit
  rw [psub, m] at pfit
  have gadd : (g.offset + g.cap).toNat = g.offset.toNat + g.cap.toNat := by
    rw [BitVec.toNat_add]
    have := g.offset.isLt
    exact Nat.mod_eq_of_lt (by omega)
  have padd : (p.offset + p.cap).toNat = p.offset.toNat + p.cap.toNat := by
    rw [BitVec.toNat_add]
    have := p.offset.isLt
    exact Nat.mod_eq_of_lt (by omega)
  rw [gadd, padd] at hi
  exact ⟨root, narrows_sound nar, mask, lo, hi, exp⟩

/-- The decision of a Join on a parent's state `p` and a child's `c`
    (`Derived`, with the grant clause as `Grant.within`). -/
def vouches (p c : St) : Bool :=
  p.seq != 0 && p.dropped == 0 && (p.parent.any == 0 || p.vouched != 0) && c.seq != 0 &&
    p.self.is c.parent.a c.parent.b c.parent.c c.parent.d c.parent.e c.parent.f c.parent.g &&
    c.parentEpoch == p.epoch && c.deriver == p.holder && c.grant.within p.grant

/-- **What the Join decides is a derivation.** -/
theorem vouches_derived {p c : St} (h : vouches p c = true) : Derived p c := by
  simp only [vouches, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
    Name.is_iff, Name.any_eq_zero] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨popen, alive⟩, ent⟩, copen⟩, from_⟩, epoch⟩, by_⟩, within⟩ := h
  refine ⟨popen, alive, ent, copen, ?_, epoch, by_, Grant.within_sound within⟩
  rw [from_]

/-- The kinds of Join of the class: `0`, a parent vouches for a child, which
    continues vouched. -/
def joins : List (W × JoinArm St) := [(0, ⟨vouches, fun _ c => vouch c⟩)]

/-- A Join of the class is a derivation, and leaves the child vouched. -/
theorem joined {tag : W} {p c t : St} (h : joinStep joins tag p c = some t) :
    Derived p c ∧ t = vouch c := by
  obtain ⟨a, mem, ok, rfl⟩ := joinStep_some h
  simp only [joins, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
  obtain ⟨-, rfl⟩ := mem
  exact ⟨vouches_derived ok, rfl⟩

/-- The scope clause of the Join's guard: the child's scope at slots
    `45 .. 53`, the parent's at `9 .. 17`. -/
def narrowsG : G :=
  G.any [G.all [G.eq (.var 9) (.lit 0),
      G.any [G.eq (.var 45) (.lit 0), G.eq (.var 45) (.lit 1), G.eq (.var 45) (.lit 2)]],
    G.all [G.eq (.var 9) (.lit 1), G.any [G.eq (.var 45) (.lit 1), G.eq (.var 45) (.lit 2)],
      G.eq (.var 46) (.var 10)],
    G.all [G.eq (.var 9) (.lit 2), G.eq (.var 45) (.lit 2), G.eq (.var 46) (.var 10),
      G.all ((List.range 7).map fun i => G.eq (.var (47 + i)) (.var (11 + i)))]]

/-- The grant clause of the Join's guard (`Grant.within`): the child's grant
    at slots `39 .. 53`, the parent's at `3 .. 17`. -/
def withinG : G :=
  G.all [G.eq (.var 39) (.var 3), narrowsG, G.eq (.and (.var 41) (.var 5)) (.var 41),
    G.le (.var 43) (.sub (.const maxW) (.var 42)), G.le (.var 7) (.sub (.const maxW) (.var 6)),
    G.le (.var 6) (.var 42), G.le (.add (.var 42) (.var 43)) (.add (.var 6) (.var 7)),
    G.le (.var 44) (.var 8)]

/-- The Join program's one kind. Slot `0` is the kind; the parent's state is
    slots `1 .. 36` and the child's `37 .. 72`, each in the order of
    `St.cells`. An accepted Join sets the child's `vouched` word. -/
def deriveJ : JArm where
  tag := 0
  g := G.all [G.ne (.var 1) (.lit 0), G.eq (.var 2) (.lit 0),
    G.any [G.eq (anyAt 23) (.lit 0), G.ne (.var 20) (.lit 0)], G.ne (.var 37) (.lit 0),
    G.all ((List.range 7).map fun i => G.eq (.var (59 + i)) (.var (30 + i))),
    G.eq (.var 58) (.var 19), G.eq (.var 57) (.var 4), withinG]
  body := sets [(56, .lit 1)]

/-- The kinds of the Join program, in the order of `joins`. -/
def joinParms : List JArm := [deriveJ]

/-- **The Join program computes the Join**, for every kind word and every
    two states: it accepts exactly when `joinStep` joins, and commits the
    parent's cells as they were and the cells of the vouched child. -/
theorem join_run (tag : W) (p c : St) :
    ((joinProg joinParms).run ⟨1, 72, 8192#64⟩ (opEnv [tag] (p.cells ++ c.cells))).1 =
      (joinStep joins tag p c).map fun t => p.cells ++ t.cells :=
  joinProg_run _ _ joinParms joins _ tag p c rfl (.cons (by join_link) .nil)

theorem join_ok : (joinProg joinParms).ok ⟨1, 72, 8192#64⟩ = true := by decide +kernel

theorem join_ticks : (joinProg joinParms).maxTicks ≤ 3 := by decide +kernel

#assert_std_axioms run_words accepted_seq step_open accepted_born accepted_exercise
  accepted_revoke accepted_alive Grant.Within.inside Lin.mono Lin.same lin_origin revoke_blocks
/-! ## One derivation, joined and revoked

A root (`800`) mints a capability named `1 .. 7`, and derives from it, for
an agent (`801`), one operation on one class with units `[100, 150)` until
era `40`. The Join vouches for the child against the parent as minted; the
vouched child is exercised once and then needs a Join again; after the
parent's revoke no Join vouches for it; and a child that states another
root than its parent's, or was derived by another principal than the
parent's holder, is never vouched. -/

private def callOf (tag caller seq : W) (ps : List (Nat × W)) : Call :=
  Call.ofFn fun i =>
    match i with
    | 0 => tag | 1 => caller | 6 => seq
    | i => ((ps.find? fun q => q.1 + 8 == i).map (·.2)).getD 0

private def after (cs : List Call) (s : St) : Option St :=
  cs.foldlM (fun s c => (step c s).map (·.st)) s

private def vacantCap : St := St.ofFn fun _ => 0

private def nameAt (at_ : Nat) (first : Nat) : List (Nat × W) :=
  (List.range 7).map fun i => (at_ + i, BitVec.ofNat 64 (first + i))

private def minted : Option St := after [callOf 0 800 0 (nameAt 14 1)] vacantCap

private def deriveCall (by_ root : W) : Call :=
  callOf 1 by_ 0 ([(0, 801), (1, 4), (2, 100), (3, 50), (4, 40), (5, 1), (6, 9), (21, root),
    (22, 0)] ++ nameAt 14 8 ++ nameAt 23 1)

private def useCall (seq : W) : Call :=
  callOf 2 801 seq ([(0, 4), (1, 5), (2, 9)])

private def joinedWith (parent child : Option St) : Option St :=
  parent.bind fun p => child.bind fun c => joinStep joins 0 p c

private def child : Option St := after [deriveCall 800 800] vacantCap

#guard ((joinedWith minted child).map (·.vouched)) = some 1
#guard ((child.bind fun c => step (useCall 1) c).map (·.why)) = some 31
#guard (((joinedWith minted child).bind fun c => step (useCall 1) c).map (·.why)) = some 0
#guard (((joinedWith minted child).bind fun c => after [useCall 1] c).bind fun c =>
  step (useCall 2) c).map (·.why) = some 31
#guard (joinedWith (minted.bind (after [callOf 3 800 1 []])) child).isNone
#guard ((after [deriveCall 800 999] vacantCap).map (·.seq)) = some 1
#guard (joinedWith minted (after [deriveCall 800 999] vacantCap)).isNone
#guard ((after [deriveCall 801 800] vacantCap).map (·.seq)) = some 1
#guard (joinedWith minted (after [deriveCall 801 800] vacantCap)).isNone
#guard (joinedWith child child).isNone
#guard (minted.bind fun p => child.bind fun c => joinStep joins 1 p c).isNone

#assert_std_axioms Grant.within_sound vouches_derived joined join_run


end PanZk.Bushel.Cap
