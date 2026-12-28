-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.CycleTape
import PanZk.Zkvm.TransparentOpeningCoins
import Dsig.Verifier.LeafLay

/-! # What a schedule draws from a tape

`PanZk.Zkvm.CycleTape.tape_draws` says that a draw of the native duplex is a rate word of the tape, given the call and the
word it lands on. Here the place is computed from the schedule alone, and the statement is carried to the transcript model
the recorded receivers are stated against:

* `locate calls o`: the call (among all calls of the duplex) and the rate word that offset `o` of its drawn stream reads.
  `tapeWord out a calls o` is that word of the tape, for a duplex that starts at call `a`.
* `replay_draws`: on a table that holds the tape's pieces (`CycleTape.Holds`) and absorbs the event list's words
  (`CycleTape.Run`), the `k`-th word `dsig_field::Duplex` draws on the events is the tape word at the `k`-th draw offset.
* `emit_draws`: the same for `Dsig.Emit.Duplex.run` on a list of operations, from the initial transcript (`run_sim`).
* `transcript_of_tape`: `Dsig.Verifier.LeafLay.TranscriptHolds` of a recorded receiver's events, from the transcript state
  after any operations `pre`, when the receiver's draw slots hold the tape words their draws land on. This is the step
  a replay into slots was missing: `TranscriptHolds` was a premise that Rust's replay discharged and no theorem stated.

What remains a premise: the table's pieces and the transcript identity (`Holds`, whose `absorbs` is the statement of the
unified argument's transcript check), the Keccak coprocessor computing the permutation (`hq`), and that the slots hold the
tape words (`hdst`, the statement of the squeeze check, or links). -/
namespace PanZk.Zkvm.CycleTapeReplay

open Dsig.Sheetpan
open PanZk.Zkvm.CycleTape (Holds Run bits)
open PanZk.Zkvm.TransparentReplay (drawn drawn_cons)
open PanZk.Zkvm.TransparentDuplex (Event Duplex cursorRun absorbs schedule_sound perm)
open PanZk.Zkvm.TransparentOpeningCoins (Sim sim_absorb sim_draw TD KD)
set_option autoImplicit false

/-! ## Where a drawn word sits -/

/-- The call, among all calls of `calls`, and the rate word that offset `o` of their drawn stream reads: the stream is the
17 rate words of each drawn-from call, in order. -/
def locate : List (Nat × Bool) → Nat → Nat × Nat
  | [], o => (0, o)
  | (_, sq) :: cs, o =>
    if sq then
      if o < 17 then (0, o) else ((locate cs (o - 17)).1 + 1, (locate cs (o - 17)).2)
    else ((locate cs o).1 + 1, (locate cs o).2)

theorem locate_spec : ∀ (cs : List (Nat × Bool)) (o : Nat), o < 17 * drawn cs →
    ∃ h : (locate cs o).1 < cs.length, cs[(locate cs o).1].2 = true ∧ (locate cs o).2 < 17 ∧
      o = 17 * drawn (cs.take (locate cs o).1) + (locate cs o).2
  | [], o, ho => by simp [drawn] at ho
  | (len, sq) :: cs, o, ho => by
    rw [drawn_cons] at ho
    cases sq with
    | true =>
      by_cases h17 : o < 17
      · rw [show locate ((len, true) :: cs) o = (0, o) by simp [locate, h17]]
        exact ⟨by simp, rfl, h17, by simp [drawn]⟩
      · obtain ⟨hi, hs, hj, hd⟩ := locate_spec cs (o - 17) (by simp only [ite_true] at ho; omega)
        rw [show locate ((len, true) :: cs) o = ((locate cs (o - 17)).1 + 1, (locate cs (o - 17)).2) by
          simp [locate, h17]]
        refine ⟨by simp only [List.length_cons]; omega, by simpa using hs, hj, ?_⟩
        rw [List.take_succ_cons, drawn_cons]
        simp only [ite_true]
        omega
    | false =>
      obtain ⟨hi, hs, hj, hd⟩ := locate_spec cs o (by simpa using ho)
      rw [show locate ((len, false) :: cs) o = ((locate cs o).1 + 1, (locate cs o).2) by simp [locate]]
      refine ⟨by simp only [List.length_cons]; omega, by simpa using hs, hj, ?_⟩
      rw [List.take_succ_cons, drawn_cons]
      simpa using hd

/-- The tape word that offset `o` of the drawn stream of `calls` reads, for a duplex that starts at call `a` of a tape whose
outputs begin at word `out`. -/
def tapeWord (out a : Nat) (calls : List (Nat × Bool)) (o : Nat) : Nat :=
  out + 32 * (a + (locate calls o).1) + (locate calls o).2

section tape
variable {seg : Nat → Seg} {perm' : List UInt64 → List UInt64} {q : List (BitVec 64) → List (BitVec 64)}
  {n out : Nat} {starts : List Nat} {len : Nat → Nat} {msg : Nat → Nat → UInt64}

/-- **Every draw of the native duplex is the tape word its offset names.** On a table that holds the tape's pieces and
absorbs the words of `es` in the calls of one duplex from call `a`, the native duplex draws as many words as the schedule
has draw offsets, and its `k`-th word is the tape word `tapeWord` gives the `k`-th offset. -/
theorem replay_draws (h : Holds seg perm' n out starts len msg) (hq : ∀ s, bits (perm' s) = q (bits s)) {a : Nat}
    (es : List Event) {A : Nat → BitVec 64} (r : Run n starts len msg a (cursorRun es {}).calls A)
    (hA : ∀ k (hk : k < (absorbs es).length), A k = (absorbs es)[k]) :
    (Duplex.run q es Duplex.new).1.length = (cursorRun es {}).doffs.length ∧
      ∀ k (hk : k < (cursorRun es {}).doffs.length),
        (Duplex.run q es Duplex.new).1.getD k 0#64 =
          (seg 0 (tapeWord out a (cursorRun es {}).calls (cursorRun es {}).doffs[k])).toBitVec := by
  obtain ⟨-, hlen, hdraw, -⟩ := schedule_sound q es A hA
  refine ⟨hlen, fun k hk => ?_⟩
  have h₁ : k < (Duplex.run q es Duplex.new).1.length := by omega
  obtain ⟨hi, hs, hj, hd⟩ := locate_spec _ _ (hdraw k h₁ hk).2
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₁, Option.getD_some]
  exact CycleTape.tape_draws h hq es r hA k h₁ hk _ hi hs _ hj hd

/-! ## The transcript model -/

/-- An operation of `Dsig.Emit.Duplex.run` as an event of the word model. -/
def ofOp : Dsig.Emit.Duplex.Op → Event
  | .absorb w => .absorb w.toBitVec
  | .draw => .draw

theorem run_sim : ∀ (ops : List Dsig.Emit.Duplex.Op) (t : KD) (d : TD), Sim t d →
    (Dsig.Emit.Duplex.run ops t).1.map UInt64.toBitVec = (Duplex.run (perm 12) (ops.map ofOp) d).1
  | [], _, _, _ => rfl
  | .absorb w :: ops, t, d, h => by
    have h' := sim_absorb h w.toBitVec
    rw [UInt64.ofBitVec_toBitVec] at h'
    simp only [Dsig.Emit.Duplex.run, List.map_cons, ofOp, Duplex.run]
    exact run_sim ops _ _ h'
  | .draw :: ops, t, d, h => by
    obtain ⟨h1, h2⟩ := sim_draw h
    have ih := run_sim ops _ _ h1
    simp only [Dsig.Emit.Duplex.run, List.map_cons, ofOp, Duplex.run]
    rw [h2, ih]

theorem getLaneKs_zero (j : Nat) : Dsig.Emit.getLaneKs ({} : Dsig.Emit.KeccakState) j = 0 := by
  unfold Dsig.Emit.getLaneKs
  split <;> rfl

/-- The initial transcript is the word model's new duplex. -/
theorem sim_init : Sim Dsig.Emit.Duplex.init Duplex.new where
  lanes j hj := by
    show (Dsig.Emit.getLaneKs ({} : Dsig.Emit.KeccakState) j).toBitVec = (List.replicate 25 0#64).getD j 0#64
    rw [getLaneKs_zero, List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos hj]
    rfl
  pending := rfl
  plen := by simp [Dsig.Emit.Duplex.init]
  squeezing := rfl
  pos := rfl
  posle h := absurd h (by decide)

/-- **The transcript model's draws are the tape words.** `replay_draws` for `Dsig.Emit.Duplex.run` from the initial
transcript, over the deployed permutation. -/
theorem emit_draws (h : Holds seg perm' n out starts len msg) (hq : ∀ s, bits (perm' s) = perm 12 (bits s)) {a : Nat}
    (ops : List Dsig.Emit.Duplex.Op) {A : Nat → BitVec 64}
    (r : Run n starts len msg a (cursorRun (ops.map ofOp) {}).calls A)
    (hA : ∀ k (hk : k < (absorbs (ops.map ofOp)).length), A k = (absorbs (ops.map ofOp))[k]) :
    (Dsig.Emit.Duplex.run ops Dsig.Emit.Duplex.init).1.length = (cursorRun (ops.map ofOp) {}).doffs.length ∧
      ∀ k (hk : k < (cursorRun (ops.map ofOp) {}).doffs.length),
        (Dsig.Emit.Duplex.run ops Dsig.Emit.Duplex.init).1.getD k 0 =
          seg 0 (tapeWord out a (cursorRun (ops.map ofOp) {}).calls (cursorRun (ops.map ofOp) {}).doffs[k]) := by
  obtain ⟨hlen, hk⟩ := replay_draws h hq (ops.map ofOp) r hA
  have hm := run_sim ops _ _ sim_init
  have hl : (Dsig.Emit.Duplex.run ops Dsig.Emit.Duplex.init).1.length =
      (Duplex.run (perm 12) (ops.map ofOp) Duplex.new).1.length := by rw [← hm, List.length_map]
  refine ⟨hl.trans hlen, fun k hk' => UInt64.eq_of_toBitVec_eq ?_⟩
  rw [← hk k hk', ← hm]
  have hk1 : k < (Dsig.Emit.Duplex.run ops Dsig.Emit.Duplex.init).1.length := by omega
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1]

/-! ## Recorded receivers -/

/-- The draws among operations. -/
def opDraws : List Dsig.Emit.Duplex.Op → Nat
  | [] => 0
  | .absorb _ :: ops => opDraws ops
  | .draw :: ops => opDraws ops + 1

theorem opDraws_append (a b : List Dsig.Emit.Duplex.Op) : opDraws (a ++ b) = opDraws a + opDraws b := by
  induction a with
  | nil => simp [opDraws]
  | cons o a ih => cases o <;> simp only [List.cons_append, opDraws, ih] <;> omega

theorem run_length : ∀ (ops : List Dsig.Emit.Duplex.Op) (d : Dsig.Emit.Duplex.Duplex),
    (Dsig.Emit.Duplex.run ops d).1.length = opDraws ops
  | [], _ => rfl
  | .absorb _ :: ops, d => by simp only [Dsig.Emit.Duplex.run, opDraws]; exact run_length ops _
  | .draw :: ops, d => by simp only [Dsig.Emit.Duplex.run, opDraws, List.length_cons, run_length ops]

theorem run_append (a b : List Dsig.Emit.Duplex.Op) (d : Dsig.Emit.Duplex.Duplex) :
    Dsig.Emit.Duplex.run (a ++ b) d =
      ((Dsig.Emit.Duplex.run a d).1 ++ (Dsig.Emit.Duplex.run b (Dsig.Emit.Duplex.run a d).2).1,
        (Dsig.Emit.Duplex.run b (Dsig.Emit.Duplex.run a d).2).2) := by
  induction a generalizing d with
  | nil => rfl
  | cons o a ih =>
    cases o with
    | absorb w => simp only [List.cons_append, Dsig.Emit.Duplex.run, ih]
    | draw => simp only [List.cons_append, Dsig.Emit.Duplex.run, ih, List.cons_append]

theorem opDraws_map_absorb (ws : List UInt64) : opDraws (ws.map .absorb) = 0 := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simpa [opDraws] using ih

open Dsig.Verifier.LeafLay in
/-- A recorded receiver's schedule draws as many words as its draw slots hold. -/
theorem schedule_draws (L : LeafLay) (Ab : AbsLay) (w : Seg) (ev : List Dsig.Compiler.Trace.TEv) :
    opDraws (schedule L Ab w ev) = (Dsig.Verifier.LeafLay.drawn L w ev).length := by
  unfold schedule Dsig.Verifier.LeafLay.drawn
  conv => rhs; rw [← List.zipIdx_map_fst 0 ev]
  generalize List.zipIdx ev 0 = zs
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    obtain ⟨e, k⟩ := z
    rw [List.flatMap_cons, opDraws_append, ih, List.map_cons, List.flatMap_cons, List.length_append]
    cases e with
    | absorbWord _ c => simp [opDraws]
    | absorb _ _ => simp [opDraws_map_absorb, ← List.map_map]
    | recv _ _ _ => simp [opDraws_map_absorb, ← List.map_map]
    | draw _ => simp [limbs, opDraws]

open Dsig.Verifier.LeafLay in
/-- **A recorded receiver's transcript port, from the tape.** The operations `pre` and then the receiver's schedule are one
duplex of the tape from call `a`: the table holds the tape's pieces and absorbs their words (`r`, `hA`). When the receiver's
draw slots hold the tape words their draws land on (`hdst`; the draws of `pre` come first), the port relation
`TranscriptHolds` holds from the transcript state after `pre`. -/
theorem transcript_of_tape (L : LeafLay) (Ab : AbsLay) (w : Seg) (ev : List Dsig.Compiler.Trace.TEv)
    (pre : List Dsig.Emit.Duplex.Op)
    (h : Holds seg perm' n out starts len msg) (hq : ∀ s, bits (perm' s) = perm 12 (bits s)) {a : Nat}
    {A : Nat → BitVec 64}
    (r : Run n starts len msg a (cursorRun ((pre ++ schedule L Ab w ev).map ofOp) {}).calls A)
    (hA : ∀ k (hk : k < (absorbs ((pre ++ schedule L Ab w ev).map ofOp)).length),
      A k = (absorbs ((pre ++ schedule L Ab w ev).map ofOp))[k])
    (hdst : ∀ k < (Dsig.Verifier.LeafLay.drawn L w ev).length,
      (Dsig.Verifier.LeafLay.drawn L w ev).getD k 0 =
        seg 0 (tapeWord out a (cursorRun ((pre ++ schedule L Ab w ev).map ofOp) {}).calls
          ((cursorRun ((pre ++ schedule L Ab w ev).map ofOp) {}).doffs.getD (opDraws pre + k) 0))) :
    TranscriptHolds L Ab w ev (Dsig.Emit.Duplex.run pre Dsig.Emit.Duplex.init).2 := by
  obtain ⟨hl, hk⟩ := emit_draws h hq (pre ++ schedule L Ab w ev) r hA
  unfold TranscriptHolds
  have hs : (Dsig.Emit.Duplex.run (schedule L Ab w ev) (Dsig.Emit.Duplex.run pre Dsig.Emit.Duplex.init).2).1.length =
      (Dsig.Verifier.LeafLay.drawn L w ev).length := by rw [run_length, schedule_draws]
  have hall : (Dsig.Emit.Duplex.run (pre ++ schedule L Ab w ev) Dsig.Emit.Duplex.init).1.length =
      opDraws pre + opDraws (schedule L Ab w ev) := by rw [run_length, opDraws_append]
  apply List.ext_getElem hs
  intro k h1 h2
  have hb : opDraws pre + k < (cursorRun ((pre ++ schedule L Ab w ev).map ofOp) {}).doffs.length := by
    rw [← hl, hall, schedule_draws]; omega
  have e := hk (opDraws pre + k) hb
  simp only [run_append] at e
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [run_length]; omega), run_length,
    Nat.add_sub_cancel_left, List.getElem?_eq_getElem h1, Option.getD_some] at e
  have d := hdst k h2
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some] at d
  rw [e, d]

end tape

#assert_std_axioms locate_spec replay_draws run_sim sim_init emit_draws schedule_draws transcript_of_tape

end PanZk.Zkvm.CycleTapeReplay
