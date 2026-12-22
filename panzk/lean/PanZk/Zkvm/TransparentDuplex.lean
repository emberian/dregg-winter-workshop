import PanZk.Zkvm.TransparentDriverSound
import PanZk.Zkvm.SemVmLinkChecks
import PanZk.Zkvm.SemVmBookDigest
import Dsig.Tactics.StdAxioms

/-! # The transparent child's replay is the duplex's

`TransparentDriver.driver_sound` leaves two things open: the sponge relation
the book's permutation calls satisfy is arbitrary, and nothing ties the call
table and the stream offsets a step's program reads to what a duplex does.
This file closes both.

* **The permutation.** `realSponge rounds dom` is the relation
  `SemVmLinkChecks.trace_sound_real` gives a trace's book. On a 25-word input
  one call of it is exactly `perm rounds`, `Keccak-p[1600, rounds]`
  (`permStep_real`), so `Replays` over it determines the drawn stream:
  `replays_real` says it holds exactly when the drawn words are `squeezed`,
  the functional replay of the call table.
* **The schedule.** `Duplex` follows `dsig_field::Duplex` line by line over an
  arbitrary permutation `p`. `schedule_sound` runs an event list (absorb a
  word, draw, align) on it and on the verifier's cursor
  (`TransparentVm.Cursor.absorb`, `.draw`, `.align`, which `tickAbsorb`,
  `tickDraw` and `align` are) in lockstep: the cursor's absorb offsets are
  `0, 1, 2, ..`, and every drawn word of the duplex is `squeezed p calls A` at
  the offset the cursor gave that draw, where `calls` is the cursor's call
  table and `A` any stream holding the absorbed words. `cursorRun_append` is
  the same run split where the emitter splits it.
* **The driver.** `driver_sound_real`: for a book the emitter writes
  (`TransparentEmit.bookChecked`), in an accepted run of it over the real
  sponge every step's program accepts on streams whose stream 1 is
  `squeezed (perm rounds) calls A`, and the 25 words after the drawn words
  are `stateOf (perm rounds) calls A`, the duplex state after the calls.
* **The opening's inputs.** `opening_inputs`: in the same run the child's
  opening program reads, from its arena, that state as its start state, the
  six root words the child's header absorbed as its commitment root, and the
  claim the closing step exported as its claim; and a record of its entry
  derives with status `0`.
* **The parent trace.** `child_steps_of_trace` composes it with
  `SemVmLinks.trace_sound_real`: a committed trace of the book whose lanes
  satisfy their circuits and whose sponge tables hold TurboSHAKE12 instances
  and Keccak-p[1600, 12] permutations either has a link check that passes on
  few coins, or its child's steps accept on the real duplex's drawn words.
  `book_hashKind` ties the `12` and `0x1F` to the book's hash kind.

Not tied here: that a step's `VM` program is the Rust verifier it stands for
(the emitter checks its cursor and calls against the native run, not its
arithmetic); the sum-check and opening layer and the coprocessors that give a
satisfied trace (`child_steps_of_trace`'s docstring). For the child's
opening, which reads its arena from heap cell `0` and whose regions are the
book's own from `4 + nRegions steps` on, the link still open is that an
accepted run of its regions makes the bound `BinPcs` verifier accept the
opening its arena holds; `SemVmTranscriptSound` and `TransparentOpeningSound`
prove it for the transcript chain and the query list. The replay chain covers the transcript up to the
opening, which resumes an aligned duplex (`pend` zero), so
`schedule_sound`'s `absorbed calls + pend` is every word absorbed before it;
the opening's own transcript chain covers the rest. -/

namespace PanZk.Zkvm.TransparentDuplex

open PanZk.Zkvm.SemVmRegionsEmit (keccakPRounds)
open PanZk.Zkvm.SemVmLinks (SpongeReal PermReal)
open PanZk.Zkvm.TransparentReplay (padBlock PermStep ReplaysFrom Replays absorbed drawn absorbed_cons drawn_cons)
open PanZk.Zkvm.TransparentVm (Cursor)

set_option autoImplicit false

/-! ## 1. The permutation -/

/-- The sponge relation of a trace's book (`SemVmLinkChecks.trace_sound_real`):
a one-block sponge instance or a permutation instance. -/
def realSponge (rounds : Nat) (dom : UInt8) (io : List (BitVec 64)) : Prop :=
  SpongeReal rounds dom io ∨ PermReal rounds io

/-- `Keccak-p[1600, rounds]` on 25 words. -/
def perm (rounds : Nat) (st : List (BitVec 64)) : List (BitVec 64) :=
  (List.range 25).map (keccakPRounds rounds rounds fun j => st.getD j 0#64)

theorem padBlock_length (st : List (BitVec 64)) (blk : Nat → BitVec 64) (len : Nat) :
    (padBlock st blk len).length = 25 := by
  simp [padBlock]

theorem perm_length (rounds : Nat) (st : List (BitVec 64)) : (perm rounds st).length = 25 := by
  simp [perm]

theorem lanes_eq (inp r : List (BitVec 64)) (hinp : inp.length = 25) :
    (fun j => if j < 25 then (inp ++ r).getD j 0#64 else 0#64) = fun j => inp.getD j 0#64 := by
  funext j
  split
  · simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by omega)]
  · simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by omega)]
    rfl

theorem getD_append_25 (inp r : List (BitVec 64)) (hinp : inp.length = 25) (i : Nat) :
    (inp ++ r).getD (25 + i) 0#64 = r.getD i 0#64 := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), hinp, Nat.add_sub_cancel_left]

/-- **One call of the real sponge on a state is `Keccak-p`.** A 25-word input
has no 12-word sponge instance, so the reply is a permutation instance and the
output state is the permutation of the input; conversely the permutation's
output is a reply. -/
theorem permStep_real (rounds : Nat) (dom : UInt8) (inp out : List (BitVec 64)) (hinp : inp.length = 25) :
    PermStep (realSponge rounds dom) inp out ↔ out = perm rounds inp := by
  constructor
  · rintro ⟨r, hr | ⟨hl, hv⟩, rfl⟩
    · have := hr.1
      rw [List.length_append, hinp] at this
      omega
    · unfold perm
      apply List.map_congr_left
      intro i hi
      have hi' : i < 25 := List.mem_range.mp hi
      have := hv i hi'
      rwa [getD_append_25 inp r hinp, lanes_eq inp r hinp] at this
  · rintro rfl
    refine ⟨perm rounds inp, Or.inr ⟨?_, fun i hi => ?_⟩, ?_⟩
    · rw [List.length_append, hinp, perm_length]
    · rw [getD_append_25 inp _ hinp, lanes_eq inp _ hinp]
      simp [perm, List.getD_eq_getElem?_getD, hi]
    · unfold perm
      apply List.map_congr_left
      intro i hi
      have hi' : i < 25 := List.mem_range.mp hi
      simp [List.getD_eq_getElem?_getD, hi']

/-! ## 2. The functional replay -/

section Replay

variable (p : List (BitVec 64) → List (BitVec 64)) (A : Nat → BitVec 64)

/-- The state after the calls `calls` from state `st` with `aOff` words of `A`
absorbed. -/
def stateFrom : List (Nat × Bool) → List (BitVec 64) → Nat → List (BitVec 64)
  | [], st, _ => st
  | (len, _) :: rest, st, aOff => stateFrom rest (p (padBlock st (fun i => A (aOff + i)) len)) (aOff + len)

/-- The drawn words of the calls `calls` from state `st`, with `aOff` words of
`A` absorbed and `sCnt` calls drawn from: word `17 * s + i` (`i < 17`) is rate
word `i` of the state after the `s`-th drawn-from call; `0` elsewhere. The
recursion is `ReplaysFrom`'s. -/
def squeezedFrom : List (Nat × Bool) → List (BitVec 64) → Nat → Nat → Nat → BitVec 64
  | [], _, _, _, _ => 0#64
  | (len, sq) :: rest, st, aOff, sCnt, n =>
    if sq = true ∧ 17 * sCnt ≤ n ∧ n < 17 * sCnt + 17 then
      (p (padBlock st (fun i => A (aOff + i)) len)).getD (n - 17 * sCnt) 0#64
    else squeezedFrom rest (p (padBlock st (fun i => A (aOff + i)) len)) (aOff + len)
      (sCnt + if sq then 1 else 0) n

end Replay

/-- The state after the calls `calls` on `A` from the zero state. -/
def stateOf (p : List (BitVec 64) → List (BitVec 64)) (calls : List (Nat × Bool)) (A : Nat → BitVec 64) :
    List (BitVec 64) :=
  stateFrom p A calls (List.replicate 25 0#64) 0

/-- **The drawn stream of the duplex run of `calls` on `A`** from the zero state. -/
def squeezed (p : List (BitVec 64) → List (BitVec 64)) (calls : List (Nat × Bool)) (A : Nat → BitVec 64) :
    Nat → BitVec 64 :=
  squeezedFrom p A calls (List.replicate 25 0#64) 0 0

section Replay

variable (p : List (BitVec 64) → List (BitVec 64)) (A : Nat → BitVec 64)

theorem absorbed_append (a b : List (Nat × Bool)) : absorbed (a ++ b) = absorbed a + absorbed b := by
  simp [absorbed, List.map_append, List.sum_append]

theorem drawn_append (a b : List (Nat × Bool)) : drawn (a ++ b) = drawn a + drawn b := by
  simp [drawn, List.filter_append, List.length_append]

theorem stateFrom_append :
    ∀ (c₁ c₂ : List (Nat × Bool)) (st : List (BitVec 64)) (aOff : Nat),
      stateFrom p A (c₁ ++ c₂) st aOff = stateFrom p A c₂ (stateFrom p A c₁ st aOff) (aOff + absorbed c₁)
  | [], _, _, _ => by simp [stateFrom, absorbed]
  | (len, sq) :: rest, c₂, st, aOff => by
    rw [List.cons_append]
    simp only [stateFrom]
    rw [stateFrom_append rest c₂, absorbed_cons, Nat.add_assoc]

theorem squeezedFrom_below :
    ∀ (calls : List (Nat × Bool)) (st : List (BitVec 64)) (aOff sCnt n : Nat), n < 17 * sCnt →
      squeezedFrom p A calls st aOff sCnt n = 0#64
  | [], _, _, _, _, _ => rfl
  | (len, sq) :: rest, st, aOff, sCnt, n, h => by
    simp only [squeezedFrom]
    rw [ite_eq_right (by omega)]
    exact squeezedFrom_below rest _ _ _ n (by split <;> omega)

theorem squeezedFrom_append_lo :
    ∀ (c₁ c₂ : List (Nat × Bool)) (st : List (BitVec 64)) (aOff sCnt n : Nat), n < 17 * (sCnt + drawn c₁) →
      squeezedFrom p A (c₁ ++ c₂) st aOff sCnt n = squeezedFrom p A c₁ st aOff sCnt n
  | [], c₂, st, aOff, sCnt, n, h => by
    rw [List.nil_append, squeezedFrom_below p A c₂ st aOff sCnt n (by simpa [drawn] using h)]
    rfl
  | (len, sq) :: rest, c₂, st, aOff, sCnt, n, h => by
    rw [List.cons_append]
    simp only [squeezedFrom]
    split
    · rfl
    · rw [drawn_cons] at h
      exact squeezedFrom_append_lo rest c₂ _ _ _ n (by simp only at h; omega)

theorem squeezedFrom_append_hi :
    ∀ (c₁ c₂ : List (Nat × Bool)) (st : List (BitVec 64)) (aOff sCnt n : Nat), 17 * (sCnt + drawn c₁) ≤ n →
      squeezedFrom p A (c₁ ++ c₂) st aOff sCnt n =
        squeezedFrom p A c₂ (stateFrom p A c₁ st aOff) (aOff + absorbed c₁) (sCnt + drawn c₁) n
  | [], c₂, st, aOff, sCnt, n, h => by simp [stateFrom, absorbed, drawn]
  | (len, sq) :: rest, c₂, st, aOff, sCnt, n, h => by
    rw [List.cons_append]
    rw [drawn_cons] at h
    simp only at h
    simp only [squeezedFrom, stateFrom]
    rw [ite_eq_right (by cases sq <;> simp at h ⊢ <;> omega), squeezedFrom_append_hi rest c₂ _ _ _ n (by omega),
      absorbed_cons, drawn_cons]
    simp only [Nat.add_assoc]

/-- The prefix of a call table fixes the drawn words it draws. -/
theorem squeezed_append (c₁ c₂ : List (Nat × Bool)) (n : Nat) (h : n < 17 * drawn c₁) :
    squeezed p (c₁ ++ c₂) A n = squeezed p c₁ A n :=
  squeezedFrom_append_lo p A c₁ c₂ _ 0 0 n (by omega)

/-- The words a drawn-from call appended to a table draws are its state's rate words. -/
theorem squeezed_last (pre : List (Nat × Bool)) (len i : Nat) (hi : i < 17) :
    squeezed p (pre ++ [(len, true)]) A (17 * drawn pre + i) = (stateOf p (pre ++ [(len, true)]) A).getD i 0#64 := by
  unfold squeezed stateOf
  rw [squeezedFrom_append_hi p A pre _ _ 0 0 _ (by omega), stateFrom_append]
  simp only [squeezedFrom, stateFrom, Nat.zero_add]
  rw [ite_eq_left ⟨trivial, by omega, by omega⟩]
  congr 1
  omega

theorem replaysFrom_iff (sponge : List (BitVec 64) → Prop)
    (hp : ∀ inp out, inp.length = 25 → (PermStep sponge inp out ↔ out = p inp)) (Q : Nat → BitVec 64) :
    ∀ (calls : List (Nat × Bool)) (st : List (BitVec 64)) (aOff sCnt : Nat),
      ReplaysFrom sponge A Q calls st aOff sCnt ↔
        (∀ n, 17 * sCnt ≤ n → n < 17 * (sCnt + drawn calls) → Q n = squeezedFrom p A calls st aOff sCnt n) ∧
        ∀ i < 25, Q (17 * (sCnt + drawn calls) + i) = (stateFrom p A calls st aOff).getD i 0#64
  | [], st, aOff, sCnt => by
    have h0 : drawn ([] : List (Nat × Bool)) = 0 := rfl
    simp only [ReplaysFrom, stateFrom, h0, Nat.add_zero]
    constructor
    · intro h
      exact ⟨fun n h1 h2 => absurd h2 (by omega), h⟩
    · exact fun h => h.2
  | (len, sq) :: rest, st, aOff, sCnt => by
    have ih := replaysFrom_iff sponge hp Q rest (p (padBlock st (fun i => A (aOff + i)) len)) (aOff + len)
      (sCnt + if sq then 1 else 0)
    have hP := fun out => hp (padBlock st (fun i => A (aOff + i)) len) out (padBlock_length ..)
    have e : ∀ i, 17 * (sCnt + ((if sq = true then 1 else 0) + drawn rest)) + i =
        17 * (sCnt + (if sq = true then 1 else 0) + drawn rest) + i := fun i => by rw [Nat.add_assoc]
    rw [drawn_cons]
    simp only [ReplaysFrom, squeezedFrom, stateFrom]
    constructor
    · rintro ⟨st', hst', hD, hR⟩
      rw [(hP st').mp hst'] at hD hR
      obtain ⟨hR1, hR2⟩ := ih.mp hR
      refine ⟨fun n h1 h2 => ?_, fun i hi => ?_⟩
      · split
        · next hb =>
          have := hD hb.1 (n - 17 * sCnt) (by omega)
          rwa [show 17 * sCnt + (n - 17 * sCnt) = n by omega] at this
        · next hb =>
          exact hR1 n (by cases sq <;> simp at hb h2 ⊢ <;> omega) (by omega)
      · rw [e]; exact hR2 i hi
    · rintro ⟨H, T⟩
      refine ⟨_, (hP _).mpr rfl, fun hsq i hi => ?_, ih.mpr ⟨fun n h1 h2 => ?_, fun i hi => ?_⟩⟩
      · subst hsq
        rw [H (17 * sCnt + i) (by omega) (by simp; omega), ite_eq_left ⟨rfl, by omega, by omega⟩]
        congr 1
        omega
      · rw [H n (by split at h1 <;> omega) (by omega), ite_eq_right (by cases sq <;> simp at h1 ⊢ <;> omega)]
      · rw [← e]; exact T i hi

end Replay

/-- **The replay over the real sponge is the functional replay.** The streams
`A`, `Q` replay the schedule `calls` over `realSponge rounds dom` exactly when
every word the schedule draws is the word `squeezed (perm rounds) calls A`
gives, and the 25 words after them are the state `stateOf (perm rounds) calls A`
the run ends in. -/
theorem replays_real (rounds : Nat) (dom : UInt8) (calls : List (Nat × Bool)) (A Q : Nat → BitVec 64) :
    Replays (realSponge rounds dom) calls A Q ↔
      (∀ n < 17 * drawn calls, Q n = squeezed (perm rounds) calls A n) ∧
      ∀ i < 25, Q (17 * drawn calls + i) = (stateOf (perm rounds) calls A).getD i 0#64 := by
  unfold Replays squeezed stateOf
  rw [replaysFrom_iff (perm rounds) A _ (fun inp out h => permStep_real rounds dom inp out h) Q]
  simp only [Nat.zero_add, Nat.mul_zero, Nat.zero_le, true_implies]

/-! ## 3. The schedule -/

/-- `dsig_field::Duplex` (`dsig-v2/crates/dsig-field/src/duplex.rs` lines
29-36) over a permutation: `pending` is the Rust `pending[..len]`. -/
structure Duplex where
  state : List (BitVec 64)
  pending : List (BitVec 64)
  squeezing : Bool
  pos : Nat

namespace Duplex

variable (p : List (BitVec 64) → List (BitVec 64))

/-- `Duplex::new` (lines 183-186). -/
def new : Duplex := ⟨List.replicate 25 0#64, [], false, 0⟩

/-- `call` (lines 44-54): xor `sigma` into words `0 .. len - 1`, `0x30` into
word `len`, `0x80 << 56` into word 16 (`padBlock`), permute. -/
def call (state sigma : List (BitVec 64)) : List (BitVec 64) :=
  p (padBlock state (fun i => sigma.getD i 0#64) sigma.length)

/-- `Duplex::absorb` (lines 188-201). -/
def absorb (d : Duplex) (w : BitVec 64) : Duplex :=
  let d := if d.squeezing then { d with squeezing := false, pending := [] } else d
  let d := if d.pending.length = 16 then { d with state := call p d.state d.pending, pending := [] } else d
  { d with pending := d.pending ++ [w] }

/-- `Duplex::draw` (lines 203-218): the drawn word and the duplex after it. -/
def draw (d : Duplex) : BitVec 64 × Duplex :=
  let d :=
    if !d.squeezing then { d with state := call p d.state d.pending, pending := [], squeezing := true, pos := 0 }
    else if d.pos = 17 then { d with state := call p d.state [], pos := 0 }
    else d
  (d.state.getD d.pos 0#64, { d with pos := d.pos + 1 })

/-- `Duplex::align` (lines 220-232). -/
def align (d : Duplex) : Duplex :=
  let d := if !d.squeezing && d.pending.length > 0 then { d with state := call p d.state d.pending } else d
  { d with squeezing := false, pending := [], pos := 0 }

end Duplex

/-- One call of a transcript: absorb a word, draw a word, align. -/
inductive Event where
  | absorb (w : BitVec 64)
  | draw
  | align

/-- The absorbed words of an event list, in order. -/
def absorbs : List Event → List (BitVec 64)
  | [] => []
  | .absorb w :: es => w :: absorbs es
  | .draw :: es => absorbs es
  | .align :: es => absorbs es

/-- The duplex model on an event list: the drawn words, in order, and the
duplex after it. -/
def Duplex.run (p : List (BitVec 64) → List (BitVec 64)) : List Event → Duplex → List (BitVec 64) × Duplex
  | [], d => ([], d)
  | .absorb w :: es, d => Duplex.run p es (d.absorb p w)
  | .draw :: es, d => ((d.draw p).1 :: (Duplex.run p es (d.draw p).2).1, (Duplex.run p es (d.draw p).2).2)
  | .align :: es, d => Duplex.run p es (d.align p)

/-- What the verifier's cursor records over an event list: the offsets of the
absorbed words in stream 0, those of the drawn words in stream 1, the cursor
after it and the duplex calls it made. -/
structure CRun where
  aoffs : List Nat
  doffs : List Nat
  cur : Cursor
  calls : List (Nat × Bool)

/-- The verifier's cursor on an event list (`tickAbsorb`, `tickDraw`, `align`). -/
def cursorRun : List Event → Cursor → CRun
  | [], c => ⟨[], [], c, []⟩
  | .absorb _ :: es, c =>
    let r := cursorRun es c.absorb.1
    ⟨c.apos :: r.aoffs, r.doffs, r.cur, c.absorb.2 ++ r.calls⟩
  | .draw :: es, c =>
    let r := cursorRun es c.draw.2.1
    ⟨r.aoffs, c.draw.1 :: r.doffs, r.cur, c.draw.2.2 ++ r.calls⟩
  | .align :: es, c =>
    let r := cursorRun es c.align.1
    ⟨r.aoffs, r.doffs, r.cur, c.align.2 ++ r.calls⟩

/-- An event as the verifier's `VM` step. -/
def Event.tick : Event → TransparentVm.VM Dsig.BinField.bin320 Unit
  | .absorb _ => discard TransparentVm.tickAbsorb
  | .draw => discard TransparentVm.tickDraw
  | .align => TransparentVm.align

/-- `tickAbsorb` returns the cursor's absorbed count and steps it by `Cursor.absorb`. -/
theorem tickAbsorb_run (st : TransparentVm.St Dsig.BinField.bin320) :
    TransparentVm.tickAbsorb.run st =
      (st.cur.apos, { st with cur := st.cur.absorb.1, rcalls := st.cur.absorb.2.reverse ++ st.rcalls }) := rfl

/-- `tickDraw` returns `Cursor.draw`'s offset and steps the cursor by it. -/
theorem tickDraw_run (st : TransparentVm.St Dsig.BinField.bin320) :
    TransparentVm.tickDraw.run st =
      (st.cur.draw.1, { st with cur := st.cur.draw.2.1, rcalls := st.cur.draw.2.2.reverse ++ st.rcalls }) := rfl

/-- **The `VM`'s cursor is `cursorRun`.** Running the events' `VM` steps from
any state leaves the cursor `cursorRun` reaches from its cursor and appends
`cursorRun`'s calls to its call list. -/
theorem tick_run : ∀ (es : List Event) (st : TransparentVm.St Dsig.BinField.bin320),
    ((es.forM Event.tick).run st).2.cur = (cursorRun es st.cur).cur ∧
      ((es.forM Event.tick).run st).2.calls = st.calls ++ (cursorRun es st.cur).calls
  | [], st => ⟨rfl, (List.append_nil _).symm⟩
  | e :: es, st => by
    have hb : ((e :: es).forM Event.tick).run st = (es.forM Event.tick).run ((Event.tick e).run st).2 := rfl
    rw [hb]
    cases e with
    | absorb w =>
      have hs : ((Event.tick (.absorb w)).run st).2 =
          { st with cur := st.cur.absorb.1, rcalls := st.cur.absorb.2.reverse ++ st.rcalls } := rfl
      obtain ⟨h1, h2⟩ := tick_run es { st with cur := st.cur.absorb.1, rcalls := st.cur.absorb.2.reverse ++ st.rcalls }
      rw [hs, h1, h2]
      exact ⟨rfl, by simp [cursorRun, TransparentVm.St.calls, List.reverse_append]⟩
    | draw =>
      have hs : ((Event.tick .draw).run st).2 =
          { st with cur := st.cur.draw.2.1, rcalls := st.cur.draw.2.2.reverse ++ st.rcalls } := rfl
      obtain ⟨h1, h2⟩ := tick_run es { st with cur := st.cur.draw.2.1, rcalls := st.cur.draw.2.2.reverse ++ st.rcalls }
      rw [hs, h1, h2]
      exact ⟨rfl, by simp [cursorRun, TransparentVm.St.calls, List.reverse_append]⟩
    | align =>
      have hs : ((Event.tick .align).run st).2 =
          { st with cur := st.cur.align.1, rcalls := st.cur.align.2.reverse ++ st.rcalls } := rfl
      obtain ⟨h1, h2⟩ := tick_run es { st with cur := st.cur.align.1, rcalls := st.cur.align.2.reverse ++ st.rcalls }
      rw [hs, h1, h2]
      exact ⟨rfl, by simp [cursorRun, TransparentVm.St.calls, List.reverse_append]⟩

/-- **The cursor's run splits where the emitter splits it.** Running
`es₁ ++ es₂` records `es₁`'s offsets and calls followed by those of `es₂` run
from `es₁`'s final cursor with an empty call list. -/
theorem cursorRun_append : ∀ (es₁ es₂ : List Event) (c : Cursor),
    cursorRun (es₁ ++ es₂) c =
      ⟨(cursorRun es₁ c).aoffs ++ (cursorRun es₂ (cursorRun es₁ c).cur).aoffs,
        (cursorRun es₁ c).doffs ++ (cursorRun es₂ (cursorRun es₁ c).cur).doffs,
        (cursorRun es₂ (cursorRun es₁ c).cur).cur,
        (cursorRun es₁ c).calls ++ (cursorRun es₂ (cursorRun es₁ c).cur).calls⟩
  | [], es₂, c => by simp [cursorRun]
  | .absorb w :: es, es₂, c => by
    simp only [List.cons_append, cursorRun]
    rw [cursorRun_append es es₂]
    simp
  | .draw :: es, es₂, c => by
    simp only [List.cons_append, cursorRun]
    rw [cursorRun_append es es₂]
    simp
  | .align :: es, es₂, c => by
    simp only [List.cons_append, cursorRun]
    rw [cursorRun_append es es₂]
    simp

theorem duplexRun_append (p : List (BitVec 64) → List (BitVec 64)) : ∀ (es₁ es₂ : List Event) (d : Duplex),
    Duplex.run p (es₁ ++ es₂) d =
      ((Duplex.run p es₁ d).1 ++ (Duplex.run p es₂ (Duplex.run p es₁ d).2).1,
        (Duplex.run p es₂ (Duplex.run p es₁ d).2).2)
  | [], es₂, d => by simp [Duplex.run]
  | .absorb w :: es, es₂, d => by
    simp only [List.cons_append, Duplex.run]
    exact duplexRun_append p es es₂ _
  | .draw :: es, es₂, d => by
    simp only [List.cons_append, Duplex.run]
    rw [duplexRun_append p es es₂]
  | .align :: es, es₂, d => by
    simp only [List.cons_append, Duplex.run]
    exact duplexRun_append p es es₂ _

theorem absorbs_append : ∀ (es₁ es₂ : List Event), absorbs (es₁ ++ es₂) = absorbs es₁ ++ absorbs es₂
  | [], _ => rfl
  | .absorb w :: es, es₂ => by simp [absorbs, absorbs_append es es₂]
  | .draw :: es, es₂ => by simp [absorbs, absorbs_append es es₂]
  | .align :: es, es₂ => by simp [absorbs, absorbs_append es es₂]

section Schedule

variable (p : List (BitVec 64) → List (BitVec 64)) (A : Nat → BitVec 64) (st0 : List (BitVec 64))

/-- The duplex model and the cursor agree, given the start state `st0`, the
calls `calls` made so far and the stream `A` of absorbed words: the model's
state is the state after `calls` from `st0`, its pending block is the words of `A` after those `calls` absorbed,
the cursor's counters count them, and while squeezing the last call is drawn
from and both read its rate at the same position. -/
structure Inv (d : Duplex) (c : Cursor) (calls : List (Nat × Bool)) : Prop where
  state : d.state = stateFrom p A calls st0 0
  pending : d.pending = (List.range c.pend).map fun i => A (absorbed calls + i)
  pend_le : c.pend ≤ 16
  apos : c.apos = absorbed calls + c.pend
  squeezing : d.squeezing = c.squeezing
  sq_pend : c.squeezing = true → c.pend = 0
  sq_pos : c.squeezing = true → d.pos = c.spos ∧ c.spos ≤ 17 ∧ ∃ pre len, calls = pre ++ [(len, true)]
  sblocks : c.sblocks = drawn calls
  len16 : ∀ x ∈ calls, x.1 ≤ 16

theorem padBlock_congr (st : List (BitVec 64)) (f g : Nat → BitVec 64) (len : Nat) (h : ∀ i < len, f i = g i) :
    padBlock st f len = padBlock st g len := by
  unfold padBlock
  apply List.map_congr_left
  intro i _
  by_cases hi : i < len
  · rw [ite_eq_left hi, ite_eq_left hi, h i hi]
  · rw [ite_eq_right hi, ite_eq_right hi]

theorem stateFrom_snoc (calls : List (Nat × Bool)) (len : Nat) (sq : Bool) :
    stateFrom p A (calls ++ [(len, sq)]) st0 0 =
      p (padBlock (stateFrom p A calls st0 0) (fun i => A (absorbed calls + i)) len) := by
  rw [stateFrom_append]
  simp [stateFrom]

/-- The words a drawn-from call appended to a table draws are its state's rate words. -/
theorem squeezedFrom_last (pre : List (Nat × Bool)) (len i : Nat) (hi : i < 17) :
    squeezedFrom p A (pre ++ [(len, true)]) st0 0 0 (17 * drawn pre + i) =
      (stateFrom p A (pre ++ [(len, true)]) st0 0).getD i 0#64 := by
  rw [squeezedFrom_append_hi p A pre _ _ 0 0 _ (by omega), stateFrom_append]
  simp only [squeezedFrom, stateFrom, Nat.zero_add]
  rw [ite_eq_left ⟨trivial, by omega, by omega⟩]
  congr 1
  omega

theorem call_pending (st : List (BitVec 64)) (n : Nat) (f : Nat → BitVec 64) :
    Duplex.call p st ((List.range n).map f) = p (padBlock st f n) := by
  unfold Duplex.call
  rw [List.length_map, List.length_range]
  congr 1
  apply padBlock_congr
  intro i hi
  simp [List.getD_eq_getElem?_getD, hi]

theorem inv_new : Inv p A st0 ⟨st0, [], false, 0⟩ {} [] where
  state := rfl
  pending := rfl
  pend_le := by decide
  apos := rfl
  squeezing := rfl
  sq_pend := fun h => absurd h (by decide)
  sq_pos := fun h => absurd h (by decide)
  sblocks := rfl
  len16 := fun _ h => absurd h List.not_mem_nil

theorem len16_snoc (calls : List (Nat × Bool)) (x : Nat × Bool) (h : ∀ y ∈ calls, y.1 ≤ 16) (hx : x.1 ≤ 16) :
    ∀ y ∈ calls ++ [x], y.1 ≤ 16 := by
  intro y hy
  rcases List.mem_append.mp hy with hy | hy
  · exact h y hy
  · rw [List.mem_singleton.mp hy]; exact hx

theorem absorbed_snoc (calls : List (Nat × Bool)) (x : Nat × Bool) : absorbed (calls ++ [x]) = absorbed calls + x.1 := by
  rw [absorbed_append]; simp [absorbed]

theorem drawn_snoc (calls : List (Nat × Bool)) (x : Nat × Bool) :
    drawn (calls ++ [x]) = drawn calls + if x.2 then 1 else 0 := by
  rw [drawn_append]; cases h : x.2 <;> simp [drawn, h]

/-- One absorbed word. -/
theorem inv_absorb (d : Duplex) (c : Cursor) (calls : List (Nat × Bool)) (h : Inv p A st0 d c calls) (w : BitVec 64)
    (hw : A c.apos = w) :
    Inv p A st0 (d.absorb p w) c.absorb.1 (calls ++ c.absorb.2) ∧ c.absorb.1.apos = c.apos + 1 := by
  obtain ⟨hst, hpe, hle, hap, hsq, hsp, hpos, hsb, h16⟩ := h
  cases hc : c.squeezing
  · by_cases hp : c.pend = 16
    · have hl : d.pending.length = 16 := by rw [hpe, List.length_map, List.length_range, hp]
      have hca : c.absorb = ({ c with pend := 1, apos := c.apos + 1 }, [(16, false)]) := by
        simp [TransparentVm.Cursor.absorb, hc, hp]
      have hda : d.absorb p w = { d with state := Duplex.call p d.state d.pending, pending := [w] } := by
        simp [Duplex.absorb, hsq, hc, hl]
      rw [hca, hda]
      refine ⟨⟨?_, ?_, by simp, ?_, by simp [hsq, hc], by simp [hc], by simp [hc], ?_, ?_⟩, rfl⟩
      · rw [stateFrom_snoc, hpe, call_pending, hst, hp]
      · simp only [absorbed_snoc, List.range_one, List.map_cons, List.map_nil, Nat.add_zero]
        rw [← hw, hap, hp]
      · simp only [absorbed_snoc]; omega
      · simp [drawn_snoc, hsb]
      · exact len16_snoc calls _ h16 (by decide)
    · have hl : d.pending.length ≠ 16 := by rw [hpe, List.length_map, List.length_range]; exact hp
      have hca : c.absorb = ({ c with pend := c.pend + 1, apos := c.apos + 1 }, []) := by
        simp [TransparentVm.Cursor.absorb, hc, hp]
      have hda : d.absorb p w = { d with pending := d.pending ++ [w] } := by
        simp [Duplex.absorb, hsq, hc, hl]
      rw [hca, hda, List.append_nil]
      refine ⟨⟨hst, ?_, by simp; omega, by simp; omega, by simp [hsq, hc], by simp [hc], by simp [hc], hsb, h16⟩, rfl⟩
      simp only
      rw [hpe, List.range_succ, List.map_append, List.map_cons, List.map_nil, ← hw, hap]
  · have hp := hsp hc
    have hca : c.absorb = ({ c with squeezing := false, spos := 0, pend := 1, apos := c.apos + 1 }, []) := by
      simp [TransparentVm.Cursor.absorb, hc]
    have hda : d.absorb p w = { d with squeezing := false, pending := [w] } := by
      simp [Duplex.absorb, hsq, hc]
    rw [hca, hda, List.append_nil]
    refine ⟨⟨hst, ?_, by simp, by simp; omega, rfl, by simp, by simp, hsb, h16⟩, rfl⟩
    simp only [List.range_one, List.map_cons, List.map_nil, Nat.add_zero]
    rw [← hw, hap, hp, Nat.add_zero]

/-- One drawn word: the model's word is `squeezed` at the cursor's offset. -/
theorem inv_draw (d : Duplex) (c : Cursor) (calls : List (Nat × Bool)) (h : Inv p A st0 d c calls) :
    Inv p A st0 (d.draw p).2 c.draw.2.1 (calls ++ c.draw.2.2) ∧
      (d.draw p).1 = squeezedFrom p A (calls ++ c.draw.2.2) st0 0 0 c.draw.1 ∧
      c.draw.1 < 17 * drawn (calls ++ c.draw.2.2) ∧ c.draw.2.1.apos = c.apos := by
  obtain ⟨hst, hpe, hle, hap, hsq, hsp, hpos, hsb, h16⟩ := h
  cases hc : c.squeezing
  · have hcd : c.draw = (17 * c.sblocks,
        { c with pend := 0, squeezing := true, spos := 1, sblocks := c.sblocks + 1 }, [(c.pend, true)]) := by
      simp [TransparentVm.Cursor.draw, hc]
    have hdd : d.draw p = ((Duplex.call p d.state d.pending).getD 0 0#64,
        { d with state := Duplex.call p d.state d.pending, pending := [], squeezing := true, pos := 1 }) := by
      simp [Duplex.draw, hsq, hc]
    have hS : Duplex.call p d.state d.pending = stateFrom p A (calls ++ [(c.pend, true)]) st0 0 := by
      rw [stateFrom_snoc, hpe, call_pending, hst]
    rw [hcd, hdd, hS]
    dsimp only
    refine ⟨⟨rfl, by simp, by simp, ?_, by simp, by simp, fun _ => ⟨rfl, by simp, calls, c.pend, rfl⟩, ?_,
      len16_snoc calls _ h16 hle⟩, ?_, ?_, rfl⟩
    · simp only [absorbed_snoc]; omega
    · simp [drawn_snoc, hsb]
    · have := squeezedFrom_last p A st0 calls c.pend 0 (by decide)
      rw [Nat.add_zero] at this
      rw [hsb, this]
    · rw [drawn_snoc, hsb]; simp
  · obtain ⟨hdp, hsle, pre, len, hpre⟩ := hpos hc
    have hp := hsp hc
    have hpe0 : d.pending = [] := by rw [hpe, hp]; rfl
    by_cases h17 : c.spos = 17
    · have hcd : c.draw = (17 * c.sblocks, { c with spos := 1, sblocks := c.sblocks + 1 }, [(0, true)]) := by
        simp [TransparentVm.Cursor.draw, hc, h17]
      have hdd : d.draw p = ((Duplex.call p d.state []).getD 0 0#64,
          { d with state := Duplex.call p d.state [], pos := 1 }) := by
        simp [Duplex.draw, hsq, hc, hdp, h17]
      have hS : Duplex.call p d.state [] = stateFrom p A (calls ++ [(0, true)]) st0 0 := by
        rw [stateFrom_snoc, show ([] : List (BitVec 64)) = (List.range 0).map fun i => A (absorbed calls + i) from rfl,
          call_pending, hst]
      rw [hcd, hdd, hS]
      dsimp only
      refine ⟨⟨rfl, ?_, by simp [hp], ?_, by simp [hsq, hc], fun _ => by simp [hp],
        fun _ => ⟨rfl, by simp, calls, 0, rfl⟩, ?_, len16_snoc calls _ h16 (by decide)⟩, ?_, ?_, rfl⟩
      · simp [hpe0, hp]
      · simp only [absorbed_snoc]; rw [hap, hp]
      · simp [drawn_snoc, hsb]
      · have := squeezedFrom_last p A st0 calls 0 0 (by decide)
        rw [Nat.add_zero] at this
        rw [hsb, this]
      · rw [drawn_snoc, hsb]; simp
    · have hcd : c.draw = (17 * (c.sblocks - 1) + c.spos, { c with spos := c.spos + 1 }, []) := by
        simp [TransparentVm.Cursor.draw, hc, h17]
      have hdd : d.draw p = (d.state.getD c.spos 0#64, { d with pos := c.spos + 1 }) := by
        simp [Duplex.draw, hsq, hc, hdp, h17]
      rw [hcd, hdd, List.append_nil]
      dsimp only
      have hsb' : c.sblocks = drawn pre + 1 := by rw [hsb, hpre, drawn_snoc]; rfl
      refine ⟨⟨hst, hpe, hle, hap, hsq, hsp, fun _ => ⟨rfl, by simp; omega, pre, len, hpre⟩, hsb, h16⟩, ?_, ?_, rfl⟩
      · rw [hst, hpre, hsb', Nat.add_sub_cancel, squeezedFrom_last p A st0 pre len c.spos (by omega)]
      · rw [← hsb]; omega

/-- One alignment. -/
theorem inv_align (d : Duplex) (c : Cursor) (calls : List (Nat × Bool)) (h : Inv p A st0 d c calls) :
    Inv p A st0 (d.align p) c.align.1 (calls ++ c.align.2) ∧ c.align.1.apos = c.apos := by
  obtain ⟨hst, hpe, hle, hap, hsq, hsp, hpos, hsb, h16⟩ := h
  have hl : d.pending.length = c.pend := by rw [hpe, List.length_map, List.length_range]
  by_cases hf : c.squeezing = false ∧ c.pend > 0
  · have hca : c.align = ({ c with squeezing := false, pend := 0, spos := 0 }, [(c.pend, false)]) := by
      simp [TransparentVm.Cursor.align, hf.1, hf.2]
    have hda : d.align p = { d with state := Duplex.call p d.state d.pending, squeezing := false, pending := [], pos := 0 } := by
      simp [Duplex.align, hsq, hf.1, hl, hf.2]
    rw [hca, hda]
    refine ⟨⟨?_, by simp, by simp, ?_, rfl, by simp, by simp, ?_, len16_snoc calls _ h16 hle⟩, rfl⟩
    · rw [stateFrom_snoc, hpe, call_pending, hst]
    · simp only [absorbed_snoc]; omega
    · simp [drawn_snoc, hsb]
  · have hp0 : c.pend = 0 := by
      cases hc : c.squeezing
      · simp [hc] at hf; omega
      · exact hsp hc
    have hca : c.align = ({ c with squeezing := false, pend := 0, spos := 0 }, []) := by
      simp [TransparentVm.Cursor.align, hp0]
    have hda : d.align p = { d with squeezing := false, pending := [], pos := 0 } := by
      simp [Duplex.align, hl, hp0]
    rw [hca, hda, List.append_nil]
    exact ⟨⟨hst, by simp, by simp, by simp; omega, rfl, by simp, by simp, hsb, h16⟩, rfl⟩

/-- **The lockstep run from any agreeing pair.** From a duplex model and a
cursor that agree on the calls `calls` made so far, with `A` holding the
absorbed words of `es` at the cursor's offsets: they still agree after `es`;
the cursor gives the absorbed words consecutive offsets from its position; and
every word the model draws is `squeezed p` of the whole call table at the
offset the cursor gave that draw, below the table's drawn words. -/
theorem run_inv : ∀ (es : List Event) (d : Duplex) (c : Cursor) (calls : List (Nat × Bool)),
    Inv p A st0 d c calls → (∀ k (h : k < (absorbs es).length), A (c.apos + k) = (absorbs es)[k]) →
    Inv p A st0 (Duplex.run p es d).2 (cursorRun es c).cur (calls ++ (cursorRun es c).calls) ∧
      (cursorRun es c).aoffs = List.range' c.apos (absorbs es).length ∧
      (cursorRun es c).cur.apos = c.apos + (absorbs es).length ∧
      (Duplex.run p es d).1.length = (cursorRun es c).doffs.length ∧
      ∀ k (h₁ : k < (Duplex.run p es d).1.length) (h₂ : k < (cursorRun es c).doffs.length),
        (Duplex.run p es d).1[k] = squeezedFrom p A (calls ++ (cursorRun es c).calls) st0 0 0 (cursorRun es c).doffs[k] ∧
          (cursorRun es c).doffs[k] < 17 * drawn (calls ++ (cursorRun es c).calls)
  | [], d, c, calls, h, _ => by
    simp only [Duplex.run, cursorRun, List.append_nil, absorbs, List.length_nil, List.range'_zero,
      Nat.add_zero]
    refine ⟨h, ?_⟩
    simp
  | .absorb w :: es, d, c, calls, h, hA => by
    obtain ⟨h1, hap⟩ := inv_absorb p A st0 d c calls h w (by simpa [absorbs] using hA 0 (by simp [absorbs]))
    obtain ⟨i1, i2, i3, i4, i5⟩ := run_inv es _ _ _ h1 (fun k hk => by
      rw [hap, Nat.add_assoc, Nat.add_comm 1 k]
      simpa [absorbs] using hA (k + 1) (by simp [absorbs]; omega))
    simp only [Duplex.run, cursorRun, absorbs, List.length_cons, List.append_assoc] at i1 i2 i3 i4 i5 ⊢
    refine ⟨i1, ?_, by rw [i3, hap]; omega, i4, i5⟩
    rw [i2, hap, List.range'_succ]
  | .draw :: es, d, c, calls, h, hA => by
    obtain ⟨h1, hx, hlt, hap⟩ := inv_draw p A st0 d c calls h
    obtain ⟨i1, i2, i3, i4, i5⟩ := run_inv es _ _ _ h1 (fun k hk => by
      rw [hap]; simpa [absorbs] using hA k (by simpa [absorbs] using hk))
    simp only [Duplex.run, cursorRun, absorbs, List.length_cons, List.append_assoc] at i1 i2 i3 i4 i5 ⊢
    refine ⟨i1, by rw [i2, hap], by rw [i3, hap], by rw [i4], fun k h₁ h₂ => ?_⟩
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero]
      rw [← List.append_assoc, squeezedFrom_append_lo p A _ _ _ 0 0 _ (by omega), drawn_append]
      exact ⟨hx, by omega⟩
    | succ k =>
      simp only [List.getElem_cons_succ]
      exact i5 k (by simpa using h₁) (by simpa using h₂)
  | .align :: es, d, c, calls, h, hA => by
    obtain ⟨h1, hap⟩ := inv_align p A st0 d c calls h
    obtain ⟨i1, i2, i3, i4, i5⟩ := run_inv es _ _ _ h1 (fun k hk => by
      rw [hap]; simpa [absorbs] using hA k (by simpa [absorbs] using hk))
    simp only [Duplex.run, cursorRun, absorbs, List.append_assoc] at i1 i2 i3 i4 i5 ⊢
    exact ⟨i1, by rw [i2, hap], by rw [i3, hap], i4, i5⟩

end Schedule

/-- **The verifier's schedule is the duplex's.** Run an event list on
`dsig_field::Duplex` over any permutation `p` from its zero state and on the
verifier's cursor from position zero, and let `calls` be the duplex calls the
cursor recorded and `A` any stream holding the absorbed words in order. Then

* the cursor gives the absorbed words the offsets `0, 1, 2, ..`;
* the model draws as many words as the cursor gives draw offsets, and the
  `k`-th drawn word is `squeezed p calls A` at the `k`-th offset, which is
  below `17 * drawn calls`;
* `absorbed calls + pend = ` the number of absorbed words, where `pend` is the
  cursor's final pending count (zero when squeezing): the `pend` words absorbed
  last are bound by no call;
* every block of `calls` has at most 16 words and the cursor's `sblocks` is
  `drawn calls`;
* the model's final state is the state after `calls` and its pending block the
  last `pend` absorbed words.

Who discharges `hA`: it defines `A` (any stream that starts with the absorbed
words). -/
theorem schedule_sound (p : List (BitVec 64) → List (BitVec 64)) (es : List Event) (A : Nat → BitVec 64)
    (hA : ∀ k (h : k < (absorbs es).length), A k = (absorbs es)[k]) :
    (cursorRun es {}).aoffs = List.range (absorbs es).length ∧
      (Duplex.run p es Duplex.new).1.length = (cursorRun es {}).doffs.length ∧
      (∀ k (h₁ : k < (Duplex.run p es Duplex.new).1.length) (h₂ : k < (cursorRun es {}).doffs.length),
        (Duplex.run p es Duplex.new).1[k] = squeezed p (cursorRun es {}).calls A (cursorRun es {}).doffs[k] ∧
          (cursorRun es {}).doffs[k] < 17 * drawn (cursorRun es {}).calls) ∧
      absorbed (cursorRun es {}).calls + (cursorRun es {}).cur.pend = (absorbs es).length ∧
      ((cursorRun es {}).cur.squeezing = true → (cursorRun es {}).cur.pend = 0) ∧
      (∀ x ∈ (cursorRun es {}).calls, x.1 ≤ 16) ∧
      (cursorRun es {}).cur.sblocks = drawn (cursorRun es {}).calls ∧
      (Duplex.run p es Duplex.new).2.state = stateOf p (cursorRun es {}).calls A ∧
      (Duplex.run p es Duplex.new).2.pending =
        (List.range (cursorRun es {}).cur.pend).map fun i => A (absorbed (cursorRun es {}).calls + i) := by
  obtain ⟨i1, i2, i3, i4, i5⟩ := run_inv p A _ es Duplex.new {} [] (inv_new p A _) (fun k hk => by
    rw [show ({} : Cursor).apos = 0 from rfl, Nat.zero_add]; exact hA k hk)
  rw [List.nil_append] at i1 i5
  refine ⟨by rw [i2, List.range_eq_range'], i4, i5, by rw [← i1.apos, i3]; exact Nat.zero_add _, i1.sq_pend, i1.len16, i1.sblocks,
    i1.state, i1.pending⟩

/-- **A run split where the emitter splits it.** For `es₁ ++ es₂` from zero,
with `r₁` the cursor's run of `es₁` and `r₂` its run of `es₂` from `r₁`'s
final cursor with an empty call list (how the emitter builds a step): the
whole run's calls are `r₁`'s followed by `r₂`'s, its offsets are `r₁`'s
followed by `r₂`'s, and every word the model draws during `es₂` is
`squeezed p` of `r₁.calls ++ r₂.calls` (and of any extension of it,
`squeezed_append`) at the offset `r₂` gave it.

Who discharges `hA`: it defines `A`. -/
theorem schedule_split (p : List (BitVec 64) → List (BitVec 64)) (es₁ es₂ : List Event) (A : Nat → BitVec 64)
    (hA : ∀ k (h : k < (absorbs (es₁ ++ es₂)).length), A k = (absorbs (es₁ ++ es₂))[k]) :
    (cursorRun (es₁ ++ es₂) {}).calls = (cursorRun es₁ {}).calls ++ (cursorRun es₂ (cursorRun es₁ {}).cur).calls ∧
      (cursorRun (es₁ ++ es₂) {}).aoffs = (cursorRun es₁ {}).aoffs ++ (cursorRun es₂ (cursorRun es₁ {}).cur).aoffs ∧
      (cursorRun (es₁ ++ es₂) {}).doffs = (cursorRun es₁ {}).doffs ++ (cursorRun es₂ (cursorRun es₁ {}).cur).doffs ∧
      (Duplex.run p es₂ (Duplex.run p es₁ Duplex.new).2).1.length = (cursorRun es₂ (cursorRun es₁ {}).cur).doffs.length ∧
      ∀ k (h₁ : k < (Duplex.run p es₂ (Duplex.run p es₁ Duplex.new).2).1.length)
        (h₂ : k < (cursorRun es₂ (cursorRun es₁ {}).cur).doffs.length),
        (Duplex.run p es₂ (Duplex.run p es₁ Duplex.new).2).1[k] =
            squeezed p ((cursorRun es₁ {}).calls ++ (cursorRun es₂ (cursorRun es₁ {}).cur).calls) A
              (cursorRun es₂ (cursorRun es₁ {}).cur).doffs[k] ∧
          (cursorRun es₂ (cursorRun es₁ {}).cur).doffs[k] <
            17 * drawn ((cursorRun es₁ {}).calls ++ (cursorRun es₂ (cursorRun es₁ {}).cur).calls) := by
  rw [absorbs_append] at hA
  obtain ⟨j1, -, j3, -, -⟩ := run_inv p A _ es₁ Duplex.new {} [] (inv_new p A _) (fun k hk => by
    rw [show ({} : Cursor).apos = 0 from rfl, Nat.zero_add, hA k (by rw [List.length_append]; omega),
      List.getElem_append_left])
  rw [List.nil_append] at j1
  obtain ⟨-, -, -, i4, i5⟩ := run_inv p A _ es₂ _ _ _ j1 (fun k hk => by
    rw [j3, show ({} : Cursor).apos = 0 from rfl, Nat.zero_add, hA _ (by rw [List.length_append]; omega),
      List.getElem_append_right (by omega)]
    congr 1; omega)
  rw [cursorRun_append]
  exact ⟨rfl, rfl, rfl, i4, i5⟩

/-! ## 4. The driver over the real sponge -/

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.TransparentRun (VOp VSt Streams vstep run accepts extAt readsBelow wellFormed laneStreams heapStream)
open PanZk.Zkvm.TransparentEmit (Step Opening book bookChecked)

theorem vstep_congr (S S' : Streams) (s n : Nat) (hS : ∀ i w, (i ≠ s ∨ w < n) → S i w = S' i w) (st : VSt Dsig.BinField.bin320)
    (op : VOp Dsig.BinField.bin320) (h : op.readsBelow s n = true) : vstep S st op = vstep S' st op := by
  cases op with
  | input i off =>
    simp only [VOp.readsBelow, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
    rw [Dsig.BinField.ChallengeField.words_bin320] at h
    have hw : ∀ j < 5, S i (off + j) = S' i (off + j) := fun j hj => hS i (off + j) (by omega)
    have h0 : S i off = S' i off := hw 0 (by decide)
    simp only [vstep, PanZk.Zkvm.TransparentRun.extAt_bin320, h0, hw 1 (by decide), hw 2 (by decide),
      hw 3 (by decide), hw 4 (by decide)]
  | word i off w =>
    simp only [VOp.readsBelow, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
    simp only [vstep, hS i off (by omega)]
  | const => rfl
  | lin => rfl
  | mul => rfl
  | zero => rfl

/- A challenge at offset 12 reads words 12 .. 16 of one drawn-from call; at 13 it
reads word 17, which a one-call table does not draw. -/
#guard readsBelow (F := Dsig.BinField.bin320) 1 17 [.input 1 12, .word 1 16 0#64, .input 0 40] == true
#guard readsBelow (F := Dsig.BinField.bin320) 1 17 [.input 1 13] == false
#guard readsBelow (F := Dsig.BinField.bin320) 1 17 [.word 1 17 0#64] == false

/-- **A program sees only the words it reads.** Two stream families that agree
on every word except words `≥ n` of stream `s` give the same verdict to a
program that reads no word of stream `s` at or past `n`. -/
theorem accepts_congr (prog : List (VOp Dsig.BinField.bin320)) (S S' : Streams) (s n : Nat) (hb : readsBelow s n prog = true)
    (hS : ∀ i w, (i ≠ s ∨ w < n) → S i w = S' i w) : accepts prog S ↔ accepts prog S' := by
  have key : ∀ (ops : List (VOp Dsig.BinField.bin320)) (init : VSt Dsig.BinField.bin320), ops.all (VOp.readsBelow s n) = true →
      ops.foldl (vstep S) init = ops.foldl (vstep S') init := by
    intro ops
    induction ops with
    | nil => intro _ _; rfl
    | cons op rest ih =>
      intro init h
      rw [List.all_cons, Bool.and_eq_true] at h
      rw [List.foldl_cons, List.foldl_cons, vstep_congr S S' s n hS init op h.1]
      exact ih _ h.2
  unfold accepts run
  rw [key prog _ hb]

/-- The opening's arena, read by the binding step from heap cell `0`, is the
fourth stream of the binding step's lane. -/
theorem laneStreams_three (heap : BitVec 64 → BitVec 64 × BitVec 64) (a0 a1 pExp : BitVec 64) :
    laneStreams heap a0 a1 [pExp, 0#64] 3 = heapStream heap 0#64 := rfl

/-- **The lemma `driver_sound_real` follows from**, with `bookChecked`'s facts
as separate hypotheses (see `bookChecked_facts`). -/
theorem driver_sound_real_of (steps : List (Step Dsig.BinField.bin320)) (calls : List (Nat × Bool)) (op : Opening)
    (hwf : ∀ s ∈ steps, wellFormed 1 s.prog = true)
    (hdraw : ∀ s ∈ steps, readsBelow 1 (17 * drawn calls) s.prog = true) (hbind : wellFormed 2 op.bind = true)
    (hne : calls ≠ []) (hlen16 : ∀ c ∈ calls, c.1 ≤ 16) (hn : calls.length < 2 ^ 64)
    (hdense : ∀ s ∈ op.book.srcs, 4 + TransparentEmit.nRegions steps ≤ s.regionId ∧
      s.regionId < 4 + TransparentEmit.nRegions steps + op.book.srcs.length)
    (hsize : TransparentEmit.nRegions steps + 4 + op.book.srcs.length < 2 ^ 64)
    (heap : BitVec 64 → BitVec 64 × BitVec 64) (rounds : Nat) (dom : UInt8) (r : SRec)
    (hder : BookSem (book steps calls op) heap (realSponge rounds dom) r) (hreg : r.region = 0#64)
    (hsel : r.arg1 = 0#64) (hstatus : r.status = 0#64) :
    (∀ n < 17 * drawn calls,
      heapStream heap (heap r.arg0).2 n = squeezed (perm rounds) calls (heapStream heap (heap r.arg0).1) n) ∧
    (∀ i < 25, heapStream heap (heap r.arg0).2 (17 * drawn calls + i) =
      (stateOf (perm rounds) calls (heapStream heap (heap r.arg0).1)).getD i 0#64) ∧
    (∀ s ∈ steps, accepts s.prog (fun i w =>
      if i = 1 then squeezed (perm rounds) calls (heapStream heap (heap r.arg0).1) w
      else laneStreams heap (heap r.arg0).1 (heap r.arg0).2 [(heap (r.arg0 + 1#64)).1] i w)) ∧
    accepts op.bind (laneStreams heap (heap r.arg0).1 (heap r.arg0).2 [(heap (r.arg0 + 1#64)).1, 0#64]) ∧
    ∃ f ret fuel, PanZk.Zkvm.ExecLookup.Derives (Runs (book steps calls op) heap (realSponge rounds dom))
      ⟨BitVec.ofNat 64 (4 + TransparentEmit.nRegions steps), 0#64, 0#64, f, ret, fuel, 0#64, []⟩ := by
  obtain ⟨hrep, hacc, hb, hentry⟩ :=
    TransparentDriver.driver_sound steps calls op hwf hbind hne hlen16 hn hdense hsize heap _ r hder hreg hsel hstatus
  obtain ⟨hQ, hT⟩ := (replays_real rounds dom calls _ _).mp hrep
  refine ⟨hQ, hT, fun s hs => (accepts_congr s.prog _ _ 1 (17 * drawn calls) (hdraw s hs) fun i w h => ?_).mp (hacc s hs),
    hb, hentry⟩
  by_cases hi : i = 1
  · subst hi
    rw [ite_eq_left rfl]
    exact hQ w (h.resolve_left (fun h => h rfl))
  · rw [ite_eq_right hi]

/-- The facts `bookChecked` decides. -/
theorem bookChecked_facts (steps : List (Step Dsig.BinField.bin320)) (calls : List (Nat × Bool)) (op : Opening)
    (h : bookChecked steps calls op = true) :
    (∀ s ∈ steps, wellFormed 1 s.prog = true) ∧ (∀ s ∈ steps, readsBelow 1 (17 * drawn calls) s.prog = true) ∧
      wellFormed 2 op.bind = true ∧ calls ≠ [] ∧ (∀ c ∈ calls, c.1 ≤ 16) ∧ calls.length < 2 ^ 64 ∧
      (∀ s ∈ op.book.srcs, 4 + TransparentEmit.nRegions steps ≤ s.regionId ∧
        s.regionId < 4 + TransparentEmit.nRegions steps + op.book.srcs.length) ∧
      (∀ s ∈ op.book.srcs, 1 ≤ s.cost ∧ s.cost < 2 ^ 64) ∧
      TransparentOpening.openingChecked op.row op.plan op.book.srcs (4 + TransparentEmit.nRegions steps) = true ∧
      TransparentEmit.nRegions steps + 4 + op.book.srcs.length < 2 ^ 64 ∧ SemVmLinks.LinksWF (book steps calls op) := by
  simp only [bookChecked, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hs, hb⟩, hne⟩, h16⟩, hn⟩, hd⟩, hpl⟩, hsz⟩, hwf⟩ := h
  exact ⟨fun s m => (hs s m).1, fun s m => (hs s m).2, hb, hne, h16, hn,
    fun s m => ⟨(hd s m).1.1.1, (hd s m).1.1.2⟩, fun s m => ⟨(hd s m).1.2, (hd s m).2⟩, hpl, hsz, hwf⟩

/-- **What an accepted run of the transparent child book establishes over the
real sponge.** For a book the emitter writes (`bookChecked steps calls op`),
with the book's sponge relation the one `SemVmLinkChecks.trace_sound_real`
gives (`realSponge rounds dom`), `A` the absorbed stream at the descriptor's
first pointer and `Q` the drawn stream at its second:

* `Q` holds `squeezed (perm rounds) calls A` on every word the call table
  draws, and the 25 words after them are `stateOf (perm rounds) calls A`, the
  state of the duplex run of `calls` on `A` under `Keccak-p[1600, rounds]`;
* every step's program accepts on the lane streams with stream 1 replaced by
  `squeezed (perm rounds) calls A` (steps that share a region included: each
  is its region's program read from the step's origin);
* the binding step accepts on the absorbed, drawn and exports streams and the
  opening's arena, from heap cell `0`;
* a record of the opening's entry (region `4 + nRegions steps`) on zero
  arguments derives in the book's semantics with status `0`.

Who discharges each hypothesis: `hchk` is decided by `TransparentEmit.emit`,
which writes no book without it; `hder` is `SemVmLinkChecks.trace_sound_real`
for the entry record (its sponge relation is `realSponge rounds dom`), and
`hreg`, `hsel`, `hstatus` are the entry record's region, selector and status,
fixed by the fold driver that calls it (`child_steps_of_trace` composes the
two). -/
theorem driver_sound_real (steps : List (Step Dsig.BinField.bin320)) (calls : List (Nat × Bool)) (op : Opening)
    (hchk : bookChecked steps calls op = true)
    (heap : BitVec 64 → BitVec 64 × BitVec 64) (rounds : Nat) (dom : UInt8) (r : SRec)
    (hder : BookSem (book steps calls op) heap (realSponge rounds dom) r) (hreg : r.region = 0#64)
    (hsel : r.arg1 = 0#64) (hstatus : r.status = 0#64) :
    (∀ n < 17 * drawn calls,
      heapStream heap (heap r.arg0).2 n = squeezed (perm rounds) calls (heapStream heap (heap r.arg0).1) n) ∧
    (∀ i < 25, heapStream heap (heap r.arg0).2 (17 * drawn calls + i) =
      (stateOf (perm rounds) calls (heapStream heap (heap r.arg0).1)).getD i 0#64) ∧
    (∀ s ∈ steps, accepts s.prog (fun i w =>
      if i = 1 then squeezed (perm rounds) calls (heapStream heap (heap r.arg0).1) w
      else laneStreams heap (heap r.arg0).1 (heap r.arg0).2 [(heap (r.arg0 + 1#64)).1] i w)) ∧
    accepts op.bind (laneStreams heap (heap r.arg0).1 (heap r.arg0).2 [(heap (r.arg0 + 1#64)).1, 0#64]) ∧
    ∃ f ret fuel, PanZk.Zkvm.ExecLookup.Derives (Runs (book steps calls op) heap (realSponge rounds dom))
      ⟨BitVec.ofNat 64 (4 + TransparentEmit.nRegions steps), 0#64, 0#64, f, ret, fuel, 0#64, []⟩ := by
  obtain ⟨hwf, hdraw, hbind, hne, hlen16, hn, hdense, -, -, hsize, -⟩ := bookChecked_facts steps calls op hchk
  exact driver_sound_real_of steps calls op hwf hdraw hbind hne hlen16 hn hdense hsize heap rounds dom r hder hreg
    hsel hstatus

open PanZk.Zkvm.TransparentOpening (bindPairs bindProg bind_accepts) in
/-- **The opening's inputs are the transcript's.** For a book the emitter
writes, whose binding step is `bindProg (bindPairs (drawnWords calls) rootPos
claimOff cv stateW rootW claimW dw)` (as `TransparentEmit.emit` builds it, with
`stateW`, `rootW`, `claimW` the word offsets of the opening's start state,
root and claim in its arena): in an accepted run over the real sponge, with
`A`, `Q`, `E` the absorbed, drawn and exports streams and `O` the opening's
arena, the heap's words from cell `0`,

* the opening's start state is the state of the duplex run of `calls` on `A`:
  `O (stateW + i) = (stateOf (perm rounds) calls A)[i]` for `i < 25`;
* its commitment root is the `dw ≤ 10` words of `A` from `rootPos`;
* its claim (`cv` coordinates, then the value, five words each) is the
  `cv + 1` field values of `E` from `claimOff`, six words apart
  (`TransparentVm.exportWords`): limb `k` of value `j` is word
  `claimOff + 6 j + k`;

and a record of the opening's entry derives with status `0`. Who discharges the hypotheses: `driver_sound_real`'s; `hop` is how
`emit` builds the binding step. -/
theorem opening_inputs (steps : List (Step Dsig.BinField.bin320)) (calls : List (Nat × Bool)) (op : Opening)
    (rootPos claimOff cv stateW rootW claimW dw : Nat) (hdw : dw ≤ 10)
    (hop : op.bind = bindProg (bindPairs (TransparentEmit.drawnWords calls) rootPos claimOff cv stateW rootW claimW dw))
    (hchk : bookChecked steps calls op = true)
    (heap : BitVec 64 → BitVec 64 × BitVec 64) (rounds : Nat) (dom : UInt8) (r : SRec)
    (hder : BookSem (book steps calls op) heap (realSponge rounds dom) r) (hreg : r.region = 0#64)
    (hsel : r.arg1 = 0#64) (hstatus : r.status = 0#64) :
    (∀ i < 25, heapStream heap 0#64 (stateW + i) =
      (stateOf (perm rounds) calls (heapStream heap (heap r.arg0).1)).getD i 0#64) ∧
    (∀ i < dw, heapStream heap 0#64 (rootW + i) = heapStream heap (heap r.arg0).1 (rootPos + i)) ∧
    (∀ j ≤ cv, ∀ k < 5, heapStream heap 0#64 (claimW + 5 * j + k) =
      heapStream heap (heap (r.arg0 + 1#64)).1 (claimOff + 6 * j + k)) ∧
    ∃ f ret fuel, PanZk.Zkvm.ExecLookup.Derives (Runs (book steps calls op) heap (realSponge rounds dom))
      ⟨BitVec.ofNat 64 (4 + TransparentEmit.nRegions steps), 0#64, 0#64, f, ret, fuel, 0#64, []⟩ := by
  obtain ⟨-, hT, -, hb, hentry⟩ := driver_sound_real steps calls op hchk heap rounds dom r hder hreg hsel hstatus
  rw [hop] at hb
  have B := bind_accepts _ _ hb
  have hd : TransparentEmit.drawnWords calls = 17 * drawn calls := rfl
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun j hj k hk => ?_, hentry⟩
  · have := B (1, TransparentEmit.drawnWords calls + 5 * (i / 5), 3, stateW + 5 * (i / 5))
      (by simp only [bindPairs, List.mem_append, List.mem_map, List.mem_range]; exact Or.inl (Or.inl ⟨i / 5, by omega, rfl⟩))
      (i % 5) (Nat.mod_lt _ (by decide))
    simp only at this
    rw [laneStreams_three, show stateW + 5 * (i / 5) + i % 5 = stateW + i by omega, hd,
      show 17 * drawn calls + 5 * (i / 5) + i % 5 = 17 * drawn calls + i by omega] at this
    rw [← this]
    exact hT i hi
  · have hblk : ∀ j ∈ TransparentOpening.rootOffs dw, ∀ k < 5,
        heapStream heap (heap r.arg0).1 (rootPos + j + k) = heapStream heap 0#64 (rootW + j + k) := fun j hj k hk => by
      have := B (0, rootPos + j, 3, rootW + j)
        (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨j, hj, rfl⟩))) k hk
      simp only at this
      rwa [laneStreams_three] at this
    by_cases h5 : i < 5
    · have := hblk 0 (by unfold TransparentOpening.rootOffs; split <;> simp) i h5
      rw [Nat.add_zero, Nat.add_zero] at this
      exact this.symm
    · have hmem : dw - 5 ∈ TransparentOpening.rootOffs dw := by
        unfold TransparentOpening.rootOffs; rw [if_neg (by omega)]; simp
      have := hblk (dw - 5) hmem (i - (dw - 5)) (by omega)
      rw [show rootPos + (dw - 5) + (i - (dw - 5)) = rootPos + i by omega,
        show rootW + (dw - 5) + (i - (dw - 5)) = rootW + i by omega] at this
      exact this.symm
  · have := B (2, claimOff + 6 * j, 3, claimW + 5 * j)
      (by simp only [bindPairs, List.mem_append, List.mem_map, List.mem_range]; exact Or.inr ⟨j, by omega, rfl⟩) k hk
    simp only at this
    rw [laneStreams_three] at this
    exact this.symm

/-! ## 5. From a satisfied parent trace to the child's steps -/

theorem driverSrc_cost (steps : List (Nat × Nat × TransparentRun.Origin)) (replayId : Nat) (calls : List (Nat × Bool)) :
    (TransparentEmit.driverSrc steps replayId calls).cost = 1 := TransparentReplay.regionC_cost ..

theorem runSrc_cost (regionId : Nat) (name : String) (ncarry : Nat) (prog : List (VOp Dsig.BinField.bin320)) :
    (TransparentRun.runSrc regionId name ncarry prog).cost = 1 := TransparentReplay.regionC_cost ..

theorem replaySrc_cost (regionId : Nat) (calls : List (Nat × Bool)) :
    (TransparentReplay.replaySrc regionId calls).cost = 1 := TransparentReplay.regionC_cost ..

attribute [local irreducible] TransparentEmit.driverSrc TransparentReplay.replaySrc TransparentRun.runSrc
  TransparentReplay.finishSrc SP.regionC

/-- Every region of the book costs one step (`trace_sound`'s `hcost`). -/
theorem finishSrc_cost (regionId off : Nat) : (TransparentReplay.finishSrc regionId off).cost = 1 := by
  unfold TransparentReplay.finishSrc
  exact TransparentReplay.regionC_cost ..

/-- Every region of the book costs at least one step and less than `2 ^ 64`
(`trace_sound`'s `hcost`), when the opening's regions do. -/
theorem book_cost (steps : List (Step Dsig.BinField.bin320)) (calls : List (Nat × Bool)) (op : Opening)
    (hop : ∀ s ∈ op.book.srcs, 1 ≤ s.cost ∧ s.cost < 2 ^ 64) :
    ∀ src ∈ (book steps calls op).srcs, 1 ≤ src.cost ∧ src.cost < 2 ^ 64 := by
  intro src h
  rcases TransparentDriver.mem_book steps calls op src h with rfl | ⟨i, hi, rfl⟩ | rfl | rfl | rfl | hs
  · rw [driverSrc_cost]; exact ⟨Nat.le_refl 1, by decide⟩
  · rw [runSrc_cost]; exact ⟨Nat.le_refl 1, by decide⟩
  · rw [replaySrc_cost]; exact ⟨Nat.le_refl 1, by decide⟩
  · rw [finishSrc_cost]; exact ⟨Nat.le_refl 1, by decide⟩
  · rw [runSrc_cost]; exact ⟨Nat.le_refl 1, by decide⟩
  · exact hop src hs

/-- **The book's hash kind is TurboSHAKE12**: the statement names it by the
domain byte `0x1F` and `12` rounds (`SemVmBookDigest.hashKindBytes`, the
bytes `HashSpongeKind::{domain_byte, rounds}` writes), and its sponge circuit
(`turboshake12_64b.wprog`) is `keccakSponge64Circuit 12 0x1F`. So the
`rounds = 12`, `dom = 0x1F` of `child_steps_of_trace` are the book's. -/
theorem book_hashKind (steps : List (Step Dsig.BinField.bin320)) (calls : List (Nat × Bool)) (op : Opening) :
    (book steps calls op).hashKind = .turboShake12 ∧
      SemVmBookDigest.hashKindBytes (book steps calls op).hashKind = [0x1F, 12] ∧
      turboShake12Sponge64Circuit = keccakSponge64Circuit 12 0x1F :=
  ⟨rfl, rfl, rfl⟩

section Trace

open PanZk.Zkvm.SemVmLinks PanZk.Zkvm.SemVmRegionsEmit.SemReg Dsig.Piop

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- **The parent's constraints hold ⇒ the child's verifier steps accept on the
real duplex.** For the book `book steps calls` the emitter writes
(`bookChecked`), and a committed trace `T` of it whose lanes satisfy their
regions' circuits and whose sponge tables hold TurboSHAKE12 sponge instances
and Keccak-p[1600, 12] permutations, with the entry enabled and its root call
the driver's (region 0, selector 0, status 0): EITHER some link check of the
trace passes on few coins (`c.Small S`, `trace_sound`'s alternative), OR, with
`H` the committed arena as a heap, `a₀` the entry's `arg0` and `A` the
absorbed stream at the descriptor cell `a₀`, the drawn stream holds the drawn
words of the duplex run of `calls` on `A` under Keccak-p[1600, 12] and every
step's program accepts on the lane streams with stream 1 those words.

Who discharges each hypothesis: `hS`, the challenge set has no repeats (the
field's elements); `hchk` is decided by `TransparentEmit.emit`, which writes no
book without it (it includes `LinksWF`, `trace_sound`'s `hwf`; `hcost` is
`book_cost`); `hSat` the regions' coprocessors (`RaggedSimdWordAndCo`,
`SimdBinExtMulCo`); `hTab`, `hComp`, `hPerm` the sponge coprocessors
(`sponge_co`, `companion_co`, `perm_co` of `sem_vm.rs`), at the book's hash
kind (`book_hashKind`); `hen`, `hreg`, `hsel`, `hstatus` the entry's words, which
the parent's statement fixes; `hcopy` the parent's wiring, which copies the
entry's record to lane 0 of the entry region (`Trace.RootCopy`).

What remains outside this statement:
* the sum-check and opening layer that turns an accepted parent proof into a
  satisfied trace whose checks have zero defect at the coins drawn (the links'
  sum-checks, claim batches and the commitment's opening:
  `PortChecks.group_check_sound`, `PortChecks.aligned_link_sound`,
  `Dsig.Piop.PointerLink.lambda_separation`, `Dsig.Spine.ClaimBatch.claim_batch_sound`),
  and that the committed pointer chunks are one-hot;
* the sponge coprocessor hypotheses `hTab`, `hComp`, `hPerm` and the region
  coprocessors' `hSat`;
* that each step's `VM` program is the Rust verifier it stands for (the
  emitter checks its duplex positions and calls against the native run, not its
  arithmetic). -/
theorem child_steps_of_trace (S : List R) (hS : S.Nodup) (steps : List (Step Dsig.BinField.bin320)) (calls : List (Nat × Bool))
    (op : Opening) (hchk : bookChecked steps calls op = true) (T : Trace)
    (hSat : ∀ l ∈ tableLanes T.tabs,
      l.1 ∈ (book steps calls op).srcs ∧ (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2)
    (hTab : ∀ j, j < 2 ^ T.spongeLg →
      ∃ v, turboShake12Sponge64Circuit.Sat v ∧ spongeRec T j = spongeRecOf 12 v)
    (hComp : ∀ t ∈ T.tabs, ∀ p ∈ (compile t.1).alignedPorts, ¬ isPerm p → ∀ i, i < t.2.length →
      ∃ v, turboShake12Sponge64Circuit.Sat v ∧ compRec T t.1 p i = spongeRecOf 12 v)
    (hPerm : ∀ t ∈ T.tabs, ∀ p ∈ (compile t.1).alignedPorts, isPerm p → ∀ w ∈ t.2,
      PermReal 12 (p.vals.map w))
    (hen : T.entry entryWEn = BitVec.allOnes 64) (hreg : T.entry entryWRegion = 0#64)
    (hsel : T.entry entryWArg1 = 0#64) (hstatus : T.entry entryWStatus = 0#64)
    (hcopy : T.RootCopy entryRecord) :
    (∃ c ∈ T.checks (R := R) (book steps calls op), c.Small S) ∨
    ((∀ n < 17 * drawn calls,
        heapStream (heapOf T.arena) (heapOf T.arena (T.entry entryWArg0)).2 n =
          squeezed (perm 12) calls (heapStream (heapOf T.arena) (heapOf T.arena (T.entry entryWArg0)).1) n) ∧
      (∀ i < 25, heapStream (heapOf T.arena) (heapOf T.arena (T.entry entryWArg0)).2 (17 * drawn calls + i) =
        (stateOf (perm 12) calls (heapStream (heapOf T.arena) (heapOf T.arena (T.entry entryWArg0)).1)).getD i 0#64) ∧
      (∀ s ∈ steps, accepts s.prog (fun i w =>
        if i = 1 then
          squeezed (perm 12) calls (heapStream (heapOf T.arena) (heapOf T.arena (T.entry entryWArg0)).1) w
        else laneStreams (heapOf T.arena) (heapOf T.arena (T.entry entryWArg0)).1
          (heapOf T.arena (T.entry entryWArg0)).2 [(heapOf T.arena (T.entry entryWArg0 + 1#64)).1] i w)) ∧
      accepts op.bind (laneStreams (heapOf T.arena) (heapOf T.arena (T.entry entryWArg0)).1
        (heapOf T.arena (T.entry entryWArg0)).2 [(heapOf T.arena (T.entry entryWArg0 + 1#64)).1, 0#64]) ∧
      ∃ f ret fuel, PanZk.Zkvm.ExecLookup.Derives (Runs (book steps calls op) (heapOf T.arena) (realSponge 12 0x1F))
        ⟨BitVec.ofNat 64 (4 + TransparentEmit.nRegions steps), 0#64, 0#64, f, ret, fuel, 0#64, []⟩) := by
  obtain ⟨-, -, -, -, -, -, -, hcost, -, -, hwf⟩ := bookChecked_facts steps calls op hchk
  have hc : turboShake12Sponge64Circuit = keccakSponge64Circuit 12 0x1F := rfl
  rw [hc] at hTab hComp
  rcases trace_sound_real S hS (book steps calls op) (book_cost steps calls op hcost) hwf T hSat 12 0x1F hTab hComp
    hPerm with ⟨-, hentry⟩ | hsmall
  · have e1 : (recOfVals (entryRecord.map T.entry)).region = T.entry entryWRegion := rfl
    have e2 : (recOfVals (entryRecord.map T.entry)).arg1 = T.entry entryWArg1 := rfl
    have e3 : (recOfVals (entryRecord.map T.entry)).status = T.entry entryWStatus := rfl
    have e0 : (recOfVals (entryRecord.map T.entry)).arg0 = T.entry entryWArg0 := rfl
    have h := driver_sound_real steps calls op hchk (heapOf T.arena) 12 0x1F (recOfVals (entryRecord.map T.entry))
      (hentry hen hcopy) (e1.trans hreg) (e2.trans hsel) (e3.trans hstatus)
    rw [e0] at h
    exact Or.inr h
  · exact Or.inl hsmall

end Trace

#assert_std_axioms permStep_real replays_real squeezed_append squeezed_last stateFrom_snoc squeezedFrom_last cursorRun_append duplexRun_append
  tick_run run_inv schedule_sound schedule_split accepts_congr driver_sound_real_of bookChecked_facts
  driver_sound_real opening_inputs driverSrc_cost runSrc_cost replaySrc_cost finishSrc_cost book_cost
  book_hashKind child_steps_of_trace

end PanZk.Zkvm.TransparentDuplex
