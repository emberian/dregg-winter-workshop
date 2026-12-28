-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileStepMeaning

/-!
# When the Step tapes are the verifier machine's tapes

The code can observe all eight tapes. For zero rounds the machine supplies
zeros after the last message. For two rounds its hash absorbs the entire
messages. These conditions on the heap are kept separate from the checks
proved in StepChecked. The key tape in the conclusion is the actual tape 0.
-/

namespace PanZk.Zkvm.SolanaSquared.Agile

open PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP PanZk.Zkvm.SolanaSquared.Book
open PanZk.ZkLean.AgileVerifier (Code accepts tapeOf pushC zerosC dig walletPorts tapesC playedC pushTC fsChal)
open PanZk.Zkvm.SolanaSquared.Contract (comp asked)
open PanZk.ZkLean.SemVmBook (Block64 Sponge64)

set_option autoImplicit false

variable {mem : Heap} {sponge : SpongeRel} {tb rounds : Word}

private theorem step_words (base : Word) (n : Nat) : msgWords mem base n = wordsAt mem base n := by
  induction n generalizing base with
  | zero => rfl
  | succ n ih =>
    rw [msgWords, ih, wordsAt, wordsAt, List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congr (congrArg List.cons (congrArg (recAt mem) (BitVec.add_zero base)).symm) (List.map_congr_left fun j _ => ?_)
    change recAt mem (base + 2#64 + BitVec.ofNat 64 (2 * j)) =
      recAt mem (base + BitVec.ofNat 64 (2 * (j + 1)))
    have e : 2#64 + BitVec.ofNat 64 (2 * j) = BitVec.ofNat 64 (2 * (j + 1)) := by
      rw [← BitVec.ofNat_add, Nat.mul_add, Nat.add_comm]
    rw [BitVec.add_assoc, e]

theorem evalTape_message (mem : Heap) (tb : Word) (t : Nat) (lt : t < 8) :
    evalTape mem tb t = tapeOf (stepMessage mem (mem (tb + BitVec.ofNat 64 t))) := by
  funext i
  have stride : BitVec.ofNat 64 i <<< 1 = BitVec.ofNat 64 (2 * i) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  rw [evalTape, ite_eq_left lt, stride, stepMessage, step_words, wordsAt, tapeOf,
    List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases small : i < (mem (tb + BitVec.ofNat 64 t)).2.toNat
  · rw [ite_eq_left small, List.getElem?_range small]; rfl
  · rw [ite_eq_right small, List.getElem?_eq_none (by rw [List.length_range]; omega)]; rfl

/-- Additional heap conditions for interpreting a Step as a full transcript. -/
inductive MessageShape (mem : Heap) (tb : Word) : Word → Prop where
  | zero (six : evalTape mem tb 6 = zerosC) (seven : evalTape mem tb 7 = zerosC) :
      MessageShape mem tb 0#64
  | two (first : (mem (tb + 7#64)).2.toNat < 2 ^ 62)
      (second : (mem (tb + 6#64)).2.toNat < 2 ^ 62) : MessageShape mem tb 2#64

/-- Empty message headers, as used for padding by the tape producer, imply
zero reads at every cell, even if a pointer happens to be nonzero. -/
private theorem empty_message {t : Nat} (small : t < 8)
    (empty : (mem (tb + BitVec.ofNat 64 t)).2 = 0#64) : evalTape mem tb t = zerosC := by
  funext i
  rw [evalTape, ite_eq_left small, empty, ite_eq_right (show ¬ i < (0#64).toNat from Nat.not_lt_zero _)]
  rfl

/-- The round selection comes from the check. The two message lengths
are supplied separately, since that check only constrains tape 4. -/
theorem Challenges.messageShape {H : Comp} {Q : Asked} {seed : Dg}
    (c : Challenges H Q mem sponge seed rounds tb)
    (empty : rounds = 0#64 → (mem (tb + 6#64)).2 = 0#64 ∧ (mem (tb + 7#64)).2 = 0#64)
    (fit : rounds = 2#64 → (mem (tb + 7#64)).2.toNat < 2 ^ 62 ∧
      (mem (tb + 6#64)).2.toNat < 2 ^ 62) :
    MessageShape mem tb rounds := by
  rcases c.2 with rfl | ⟨rfl, _⟩
  · obtain ⟨six, seven⟩ := empty rfl
    exact .zero (empty_message (by decide) six) (empty_message (by decide) seven)
  · exact .two (fit rfl).1 (fit rfl).2

def stepTranscript (mem : Heap) (tb rounds : Word) : List (List Nat) :=
  if rounds = 0#64 then [stepMessage mem (mem (tb + 5#64))] else stepProof mem tb

private theorem step_tapes {H : Comp} {Q : Asked} {seed : Dg}
    (hs : IsComp H Q sponge) (checked : Challenges H Q mem sponge seed rounds tb)
    (shape : MessageShape mem tb rounds) :
    let proof := stepTranscript mem tb rounds
    let msgs := fun k => tapeOf (proof.getD k [])
    let p := playedC rounds.toNat (fun _ => zerosC) zerosC msgs (fsChal (bookInterp H Q) seed.nat proof)
    evalTape mem tb = tapesC (evalTape mem tb 0) (evalTape mem tb 1) (evalTape mem tb 2)
      (evalTape mem tb 3) p.2 (pushTC (msgs rounds.toNat) p.1) := by
  have ch := checked.inputs hs
  cases shape with
  | zero six seven =>
    rcases ch with ⟨_, empty⟩ | ⟨no, _⟩
    · funext t
      match t with
      | 0 | 1 | 2 | 3 => rfl
      | 4 => exact empty
      | 5 => exact evalTape_message mem tb 5 (by decide)
      | 6 => exact six
      | 7 => exact seven
      | k + 8 =>
        funext i
        rw [evalTape, ite_eq_right (by omega)]
        rfl
    · exact absurd no (by decide)
  | two first second =>
    rcases ch with ⟨no, _⟩ | ⟨_, full⟩
    · exact absurd no (by decide)
    · funext t
      match t with
      | 0 | 1 | 2 | 3 => rfl
      | 4 => exact full first second
      | 5 => exact evalTape_message mem tb 5 (by decide)
      | 6 => exact evalTape_message mem tb 6 (by decide)
      | 7 => exact evalTape_message mem tb 7 (by decide)
      | k + 8 =>
        funext i
        rw [evalTape, ite_eq_right (by omega)]
        rfl

variable {H : Sponge64} {Q : Block64 → Prop}
  {curRoot s steward cfg tx at_ me inst newRoot flows swept ptrsB idAst newSteward impl before : Dg}
  {codePtr gain0 gain1 box0 box1 : Word}

/-- The equality is for every code, including codes that reject these inputs. -/
theorem StepChecked.accepts_eq (hs : IsComp (comp H) (asked Q) sponge)
    (h : StepChecked H Q mem sponge curRoot s steward cfg tx at_ me inst newRoot flows swept ptrsB idAst
      newSteward impl codePtr rounds before gain0 gain1 box0 box1)
    (shape : MessageShape mem ptrsB.c rounds) (code : Code) :
    let ctx := chain (comp H) (contextBlocks inst tx me at_ gain0 gain1 before
      (stepPost H impl newRoot newSteward s.a box0 box1))
    let hd := pushC curRoot.nat (pushC newRoot.nat (pushC ctx.nat zerosC))
    let inn := pushC flows.a.toNat (pushC flows.b.toNat zerosC)
    let out := pushC flows.c.toNat (pushC flows.d.toNat zerosC)
    let seed := dig (bookH (comp H) (asked Q)) walletPorts ctx.nat curRoot.nat newRoot.nat inn out
    accepts (bookInterp (comp H) (asked Q)) code (evalTape mem ptrsB.c 0) rounds.toNat hd inn out seed
      (stepTranscript mem ptrsB.c rounds) =
      (code.go (bookInterp (comp H) (asked Q)) (evalTape mem ptrsB.c) zerosC).1 := by
  obtain ⟨hd, inn, out⟩ := h.tapes.inputs
  have t := step_tapes hs h.challenges.2 shape
  dsimp only at t
  rw [hd, inn, out, seed_dig h.challenges.1] at t
  dsimp only [accepts]
  rw [← t]

#assert_std_axioms evalTape_message Challenges.messageShape StepChecked.accepts_eq

end PanZk.Zkvm.SolanaSquared.Agile
