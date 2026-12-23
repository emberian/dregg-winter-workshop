-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.SlabDsl
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Compiler.SlabHashBank` — many one-block `TurboSHAKE256` calls in one uniform block

A circuit that hashes `n` times holds the twelve rounds `n` times. Here the rounds are one
`UniformRowBlock` (`bankBlock`) over `n` slots of 325 words, so the circuit's bytes hold them once;
a call (`hashW`) only adds the 25 rows that write its padded message into its slot.
-/

namespace Dsig.Compiler.SlabHashBank

open Dsig.Compiler.SlabCircuit
open Dsig.Compiler.SlabGadgets
open Dsig.Compiler.SlabKeccak
open Dsig.Compiler.SlabDsl

set_option autoImplicit false

/-- The first word of slot `i` of the bank at `base`. -/
def slot (base i : Nat) : Nat := base + i * 325

/-- The rounds of `count` slots from `base`. -/
def bankBlock (base count : Nat) : UniformRowBlock where
  count := count
  idxBase := 0
  refs := (List.range 325).map fun k => BlockRef.affine (base + k) 325
  templateAndRows := emitTurboShake12OneBlock 0

theorem bankBlock_slot {base count i : Nat} (hi : i < count) {w : Nat → BitVec 64}
    (h : (bankBlock base count).Sat [] w) : ∀ r ∈ emitTurboShake12OneBlock (slot base i), r.Sat w := by
  have view : ∀ m, m < 325 → (bankBlock base count).view i w m = w (slot base i + m) := by
    intro m hm
    unfold bankBlock UniformRowBlock.view slot
    simp only [List.getElem?_map, List.getElem?_range hm, Option.map_some, BlockRef.value]
    congr 1; omega
  have hr := (turboShake12OneBlock_sat_iff 0 ((bankBlock base count).view i w)).1 (h i hi).1
  refine (turboShake12OneBlock_sat_iff _ w).2 fun k hk j hj => ?_
  have h1 := hr k hk j hj
  rw [view _ (by omega)] at h1
  rw [show slot base i + 25 * (k + 1) + j = slot base i + (0 + 25 * (k + 1) + j) by omega, h1]
  exact keccakRoundBV_congr _ (fun m hm => by rw [view _ (by omega)]; congr 1; omega) j

/-- Set the bank's words aside. -/
def allocBank (count : Nat) : SlabM Nat :=
  ⟨fun s => (s.nextWord, { s with nextWord := s.nextWord + count * 325 }),
   fun _ => ⟨by dsimp only; omega, fun _ h => h, ⟨[], by simp⟩, fun _ h => h⟩⟩

@[simp] theorem allocBank_pubIoRev (count : Nat) (s : SlabSt) :
    ((allocBank count).run s).2.pubIoRev = s.pubIoRev := rfl

/-- The hash of `tag ‖ msg` in the slot at `at_`: its four output words. -/
def hashW {n : Nat} (at_ : Nat) (tag : List UInt8) (msg : WVec n) : SlabM (WVec 4) :=
  ⟨fun s =>
    (⟨allocRangeWords (at_ + 300) 4, allocRangeWords_length (at_ + 300) 4⟩,
      { s with rowsRev := ((List.range 25).map (absorbRow at_ tag msg.indices 0x1F)).reverse ++ s.rowsRev }),
   fun _ => ⟨Nat.le_refl _, fun _ h => List.mem_append_right _ h, ⟨[], by simp⟩, fun _ h => h⟩⟩

@[simp] theorem hashW_pubIoRev {n : Nat} (at_ : Nat) (tag : List UInt8) (msg : WVec n) (s : SlabSt) :
    ((hashW at_ tag msg).run s).2.pubIoRev = s.pubIoRev := rfl

theorem hashW_sound (w : Nat → BitVec 64) {n : Nat} (at_ : Nat) (tag : List UInt8) (msg : WVec n)
    (hperm : ∀ r ∈ emitTurboShake12OneBlock at_, r.Sat w) :
    SlabSound w (hashW at_ tag msg) fun out => out.vals w = turboShake1Block32 tag (msg.vals w) := ⟨by
  intro s hsat
  have h0 : ∀ j, j < 25 → w (at_ + j) = limbOfBytes (padBlockByte (tag ++ (msg.vals w).flatMap le8) 0x1F) j := by
    intro j hj
    have ha := (absorbRow_sat_iff w at_ tag msg.indices 0x1F j).1
      (hsat.1 _ (List.mem_append_left _ (List.mem_reverse.2 (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))))
    rwa [WVec.map_indices] at ha
  have hr := (turboShake12OneBlock_sat_iff at_ w).1 hperm
  have out : ∀ m, m < 25 → w (at_ + 300 + m) = turboShakeOut (tag ++ (msg.vals w).flatMap le8) 0x1F m := fun m hm =>
    (rounds_of_rel at_ w hr 12 (Nat.le_refl _) m hm).trans (keccakRounds_congr h0 12 m hm)
  show [w (at_ + 300), w (at_ + 300 + 1), w (at_ + 300 + 1 + 1), w (at_ + 300 + 1 + 1 + 1)] = _
  rw [show at_ + 300 = at_ + 300 + 0 from rfl, out 0 (by decide)]
  rw [show at_ + 300 + 0 + 1 = at_ + 300 + 1 from rfl, out 1 (by decide),
    show at_ + 300 + 1 + 1 = at_ + 300 + 2 from rfl, out 2 (by decide),
    show at_ + 300 + 2 + 1 = at_ + 300 + 3 from rfl, out 3 (by decide)]
  rfl⟩

/-! ## A circuit over a bank -/

/-- A builder that adds no public word. -/
def NoPub {α : Type} (m : SlabM α) : Prop := ∀ s, (m.run s).2.pubIoRev = s.pubIoRev

theorem NoPub.pure {α : Type} (a : α) : NoPub (Pure.pure a : SlabM α) := fun _ => rfl

theorem NoPub.bind {α β : Type} {m : SlabM α} {k : α → SlabM β} (hm : NoPub m) (hk : ∀ a, NoPub (k a)) :
    NoPub (m >>= k) := fun s => by
  rw [SlabM.run_bind]; exact (hk _ _).trans (hm s)

/-- `n` public words, then `body`. -/
def pubThen {α : Type} (n : Nat) (body : WVec n → SlabM α) : SlabM (WVec n × α) := do
  let p ← allocPubVec n
  let a ← body p
  return (p, a)

/-- The circuit of `pubThen n body` with a bank of `count` slots at `base`. -/
def withBank {α : Type} (n : Nat) (body : WVec n → SlabM α) (base count : Nat) : SlabCircuit :=
  { SlabM.build (pubThen n body) with blocks := [bankBlock base count] }

/-- What `body` hands back in that circuit. -/
def wiresOf {α : Type} (n : Nat) (body : WVec n → SlabM α) : α := ((pubThen n body).run SlabSt.empty).1.2

/-- A satisfying trace has what `body` proves of any public words with the statement's values, given
that the bank's slots hold their rounds. -/
theorem withBank_sound {α : Type} {n : Nat} {body : WVec n → SlabM α} (hnp : ∀ p, NoPub (body p))
    {base count : Nat} {w : Nat → BitVec 64} {l : List (BitVec 64)} {Q : α → Prop}
    (hbody : ∀ p : WVec n, p.vals w = l →
      (∀ i, i < count → ∀ r ∈ emitTurboShake12OneBlock (slot base i), r.Sat w) → SlabSound w (body p) Q)
    (h : (withBank n body base count).Sat l w) : Q (wiresOf n body) := by
  obtain ⟨hio, hblk, hand, hmul, -⟩ := (sat_iff_blocks _ _ _).1 h
  have hrows : ((pubThen n body).run SlabSt.empty).2.RowsSat w := by
    refine (toCircuit_rows_iff w _).1 ⟨fun r hr => ?_, hmul⟩
    exact hand r (by simpa [SlabCircuit.allAndRows, SlabSt.toCircuit, withBank, SlabM.build] using hr)
  have hpub : ((pubThen n body).run SlabSt.empty).1.1.vals w = l := by
    have e : ((pubThen n body).run SlabSt.empty).2.pubIoRev = ((allocPubVec n).run SlabSt.empty).2.pubIoRev := by
      simp only [pubThen, SlabM.run_bind, SlabM.run_pure]; exact hnp _ _
    have hp := (allocPubVec_pubSound w n).pub_map SlabSt.empty
    simp only [SlabSt.empty, List.reverse_nil, List.map_nil, List.nil_append] at hp
    refine Eq.trans ?_ hio.symm
    show ((allocPubVec n).run SlabSt.empty).1.vals w = (((pubThen n body).run SlabSt.empty).2.pubIoRev.reverse).map w
    rw [e]; exact hp.symm
  exact (hbody _ hpub fun i hi => bankBlock_slot hi (hblk _ (List.mem_singleton.2 rfl))).hold _ hrows

#assert_std_axioms Dsig.Compiler.SlabHashBank.bankBlock_slot Dsig.Compiler.SlabHashBank.hashW_sound
  Dsig.Compiler.SlabHashBank.withBank_sound

end Dsig.Compiler.SlabHashBank
