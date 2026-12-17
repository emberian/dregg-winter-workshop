import PanZk.Bushel.ClassKit

/-!
# The voice class: one statement per sequence number

A home speaks outward through one voice: a principal that makes statements
in order, one per sequence number, so that a receiver of any statement knows
how many came before it and that no other statement holds its place. The
same shape carries an event stream: the publisher's events in order.

A voice is a cell. Its state is three things: the sequence number of the
next call, the principal that speaks, and the cell's name. `open` names a
vacant cell and gives it to its caller; `say` is one statement of seven
words (a 50-byte digest, or an event's words) by the principal that speaks,
at the cell's sequence number; `pass` hands the voice to another principal.
A statement is a turn: its seven words are published by the turn and bound
into the receipt's digest in order with every earlier one. The cell keeps no
hash chain of its own.

`step` is the machine, `voiceProg` the same machine as a `BushelProg`
(`run_words`). `PanZk.Bushel.VoiceCell` registers it and states what a
receipt of a voice says: `receipt_latch`.

What the words of a call are: as for the escrow (`PanZk.Bushel.Escrow`), the
first eight words are a verified call context and the sequence number the
call was signed at. The step decides on `caller` alone.
-/

namespace PanZk.Bushel.Voice

open PanZk.Bushel
open PanZk.Bushel.Kit

set_option autoImplicit false

/-- The nine state words of a voice. `seq = 0` is a vacant cell. -/
structure St where
  seq : W
  voice : W
  self : Name

def St.cells (s : St) : List W :=
  [s.seq, s.voice, s.self.a, s.self.b, s.self.c, s.self.d, s.self.e, s.self.f, s.self.g]

def St.ofFn (g : Nat → W) : St := ⟨g 0, g 1, ⟨g 2, g 3, g 4, g 5, g 6, g 7, g 8⟩⟩

theorem St.cells_ofFn (g : Nat → W) : (St.ofFn g).cells = (List.range 9).map g := rfl

theorem St.cells_inj {s t : St} (h : s.cells = t.cells) : s = t := by
  obtain ⟨_, _, ⟨_, _, _, _, _, _, _⟩⟩ := s
  obtain ⟨_, _, ⟨_, _, _, _, _, _, _⟩⟩ := t
  simp only [St.cells, List.cons.injEq, and_true] at h
  simp [h]

/-- The fifteen words of a call: the operation, the six words of its
    verified context, the sequence number it was signed at, the second
    signer, and seven operand words. -/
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

def Call.words (c : Call) : List W :=
  [c.tag, c.caller, c.actor, c.floor, c.ceil, c.era, c.seq, c.co,
   c.p0, c.p1, c.p2, c.p3, c.p4, c.p5, c.p6]

def Call.ofFn (g : Nat → W) : Call :=
  ⟨g 0, g 1, g 2, g 3, g 4, g 5, g 6, g 7, g 8, g 9, g 10, g 11, g 12, g 13, g 14⟩

theorem Call.words_ofFn (g : Nat → W) : (Call.ofFn g).words = (List.range 15).map g := rfl

/-- The seven operand words as a name or a statement. -/
def Call.name (c : Call) : Name := ⟨c.p0, c.p1, c.p2, c.p3, c.p4, c.p5, c.p6⟩

/-- Why a call is refused. The codes are the escrow's for the same reasons. -/
inductive Why where
  /-- The caller is not the principal that speaks. -/
  | unauthorizedCaller
  /-- The call was signed at another sequence number. -/
  | staleSeq
  /-- The cell is already open. -/
  | occupied
  /-- The cell has not been opened. -/
  | vacant
  | badParams
  /-- The sequence number has no successor. -/
  | exhausted
  deriving DecidableEq, Repr

def Why.code : Why → W
  | .unauthorizedCaller => 1
  | .staleSeq => 7
  | .occupied => 14
  | .vacant => 15
  | .badParams => 16
  | .exhausted => 24

theorem Why.code_ne_zero (y : Why) : y.code ≠ 0 := by cases y <;> decide

/-- What a call leaves: the state after it and the code of its refusal (`0`
    when accepted). -/
structure Result where
  st : St
  why : W

def Result.results (r : Result) : List W := [r.why]

def Result.cells (r : Result) : List W := r.st.cells ++ r.results

def refuse (s : St) (y : Why) : Result := ⟨s, y.code⟩

abbrev Arm := Kit.Arm Call St Result Why

/-- `open name` (`p0 .. p6`): a vacant cell takes the name the call states
    and speaks for its caller. -/
def open_ : Arm where
  checks c s :=
    [(s.seq == 0, .occupied), (c.seq == 0, .staleSeq), (c.name.any != 0, .badParams)]
  ok c _ := ⟨⟨1, c.caller, c.name⟩, 0⟩

/-- What every operation on an open voice checks: the cell is open, the call
    was signed at its sequence number, that number has a successor, and the
    caller is the principal that speaks. -/
def live (c : Call) (s : St) : List (Bool × Why) :=
  [(s.seq != 0, .vacant), (c.seq == s.seq, .staleSeq), (s.seq != maxW, .exhausted),
   (c.caller == s.voice, .unauthorizedCaller)]

/-- `say words` (`p0 .. p6`): one statement, at the cell's sequence number. -/
def say : Arm where
  checks := live
  ok _ s := ⟨{ s with seq := s.seq + 1 }, 0⟩

/-- `pass to` (`p0`): the principal that speaks hands the voice on. -/
def pass : Arm where
  checks c s := live c s ++ [(c.p0 != 0, .badParams)]
  ok c s := ⟨{ s with voice := c.p0, seq := s.seq + 1 }, 0⟩

/-- The operations by tag. -/
def arms : List (W × Arm) := [(0, open_), (1, say), (2, pass)]

/-- **The voice's step.** The result of call `c` on state `s`, or `none`
    when the tag names no operation. -/
def step (c : Call) (s : St) : Option Result := Kit.step Call.tag refuse arms c s

theorem step_some {c : Call} {s : St} {r : Result} (h : step c s = some r) :
    ∃ a, (c.tag, a) ∈ arms ∧ r = a.run refuse c s :=
  Kit.step_some h

set_option hygiene false in
/-- Split a membership in `arms` into its operations; `tag` names the call's tag. -/
macro "each_arm" h:ident : tactic =>
  `(tactic| (
    simp only [arms, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at $h:ident
    rcases $h:ident with ⟨tag, rfl⟩ | ⟨tag, rfl⟩ | ⟨tag, rfl⟩))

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

/-- Unfold the checks of an operation into the facts they state. -/
macro "arm_facts" h:ident : tactic =>
  `(tactic| simp only [open_, say, pass, live, List.cons_append, List.nil_append,
      List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true,
      Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, leW_iff, ltW_iff,
      Name.any_eq_zero] at $h:ident)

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
  case _ => exact ⟨all.2.1, next _ all.2.2.1⟩
  case _ => exact ⟨all.2.1, next _ all.2.2.1⟩

/-- **Only the principal that speaks makes a statement or hands the voice
    on.** An accepted call on an open cell was made by the cell's voice and
    leaves its name as it was; `say` leaves the voice as it was too. -/
theorem accepted_voice {c : Call} {s : St} {r : Result} (h : Accepted c s r) (opened : s.seq ≠ 0) :
    c.caller = s.voice ∧ r.st.self = s.self ∧ (c.tag = 1 → r.st.voice = s.voice) := by
  obtain ⟨a, mem, all, rfl⟩ := h.arm
  each_arm mem <;> arm_facts all
  case _ => exact absurd all.1 opened
  case _ => exact ⟨all.2.2.2, rfl, fun _ => rfl⟩
  case _ =>
    refine ⟨all.2.2.2.1, rfl, fun one => ?_⟩
    rw [one] at tag
    exact absurd tag (by decide)

/-- **A cell is named once.** An accepted call on a vacant cell is `open`:
    the cell takes the name the call states, which is not the zero name,
    and speaks for the caller. -/
theorem accepted_open {c : Call} {s : St} {r : Result} (h : Accepted c s r) (vacant : s.seq = 0) :
    c.tag = 0 ∧ r.st.self = c.name ∧ c.name ≠ Name.zero ∧ r.st.voice = c.caller := by
  obtain ⟨a, mem, all, rfl⟩ := h.arm
  each_arm mem <;> arm_facts all
  case _ => exact ⟨tag, rfl, all.2.2, rfl⟩
  case _ => exact absurd vacant all.1
  case _ => exact absurd vacant all.1

/-! ## The program -/

/-- Fifteen argument words, ten cells: the nine state words and the refusal
    code. -/
def sg : ProgSig := ⟨15, 10, 8192#64⟩

/-- The environment a call starts from: its words, the state, a zero result
    cell, and the accept flag. -/
def env (c : Call) (s : St) : List W := opEnv c.words (s.cells ++ [0])

/-- The voice's two sides: its refusal code lives in slot `24`. -/
def shape : Shape Call St Result Why where
  sg := sg
  why := 24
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
abbrev cseq : BExp := .var 6
abbrev seq : BExp := .var 15
abbrev voice : BExp := .var 16

end Slot

open Slot

/-- The OR of the seven operand words. -/
def anyP : BExp := .or (.or (.or (.or (.or (.or (p 0) (p 1)) (p 2)) (p 3)) (p 4)) (p 5)) (p 6)

def liveG : List (G × Why) :=
  [(G.ne seq (.lit 0), .vacant), (G.eq cseq seq, .staleSeq), (G.ne seq (.const maxW), .exhausted),
   (G.eq caller voice, .unauthorizedCaller)]

def bump : Nat × BExp := (15, .add seq (.lit 1))

def openP : PArm Why where
  tag := 0
  gs := [(G.eq seq (.lit 0), .occupied), (G.eq cseq (.lit 0), .staleSeq),
    (G.ne anyP (.lit 0), .badParams)]
  body := sets ([(15, .lit 1), (16, caller)] ++ (List.range 7).map fun i => (17 + i, p i))

def sayP : PArm Why where
  tag := 1
  gs := liveG
  body := sets [bump]

def passP : PArm Why where
  tag := 2
  gs := liveG ++ [(G.ne (p 0) (.lit 0), .badParams)]
  body := sets [(16, p 0), bump]

/-- The arms, in the order of `arms`. -/
def parms : List (PArm Why) := [openP, sayP, passP]

/-- **The voice class.** -/
def voiceProg : BushelProg := dispatch shape parms

theorem open_run (c : Call) (s : St) :
    ((openP.prog shape).run sg (env c s)).1 = some (open_.run refuse c s).cells := by
  arm_link shape

theorem say_run (c : Call) (s : St) :
    ((sayP.prog shape).run sg (env c s)).1 = some (say.run refuse c s).cells := by
  arm_link shape

theorem pass_run (c : Call) (s : St) :
    ((passP.prog shape).run sg (env c s)).1 = some (pass.run refuse c s).cells := by
  arm_link shape

/-- **The program computes the step**, for every fifteen argument words and
    every state. -/
theorem run_words (c : Call) (s : St) :
    (voiceProg.run sg (env c s)).1 = (step c s).map Result.cells :=
  dispatch_run shape parms arms c s
    (.cons ⟨rfl, open_run c s⟩ <| .cons ⟨rfl, say_run c s⟩ <| .cons ⟨rfl, pass_run c s⟩ .nil)

#assert_std_axioms accepted_seq accepted_voice accepted_open run_words

end PanZk.Bushel.Voice
