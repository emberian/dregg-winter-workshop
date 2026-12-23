-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Core.View

/-!
# What an accepted instruction did, read off its text

For each kind of act, when it is `ok` and with what (`need_ok`, `putW_ok`, ...), so that a handler's theorem takes its text apart from the front. `hash_sound`: a call of the
compression is, on a picture, the digest in the heap's first four words and 56 words nobody knows. `run_sound` puts the two together for the
machine.
-/

namespace SolanaLift.Vault.Core
open Trjitt.Sbpf SolanaLift.Asm PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.HiddenSponge

set_option autoImplicit false

/-! ## The compression on a picture -/

def dgOf (a b c d : UInt64) : Dg := ⟨a.toBitVec, b.toBitVec, c.toBitVec, d.toBitVec⟩
def dgWord (x : Dg) (i : Nat) : UInt64 := .ofBitVec (if i = 0 then x.a else if i = 1 then x.b else if i = 2 then x.c else x.d)

/-- The heap after a compression whose digest is `y`. -/
def hashed (heap : Nat → Option UInt64) (y : Dg) : Nat → Option UInt64 := fun j => if j < 4 then some (dgWord y j) else if j < 60 then none else heap j

def hashOn (p : Pic) : Res Pic :=
  match p.heap 0, p.heap 1, p.heap 2, p.heap 3, p.heap 4, p.heap 5, p.heap 6, p.heap 7 with
  | some a, some b, some c, some d, some e, some f, some g, some h =>
    if p.r9 = ha 0 then .ok { p with heap := hashed p.heap (turbo (dgOf a b c d) (dgOf e f g h)) } else .stuck
  | _, _, _, _, _, _, _, _ => .stuck

def callsOn (f : Nat) (p : Pic) : Res Pic := if f = fCompress then hashOn p else .stuck

theorem ha_add (j : Nat) : ha 0 + 8 * UInt64.ofNat j = ha j := by
  unfold ha; rw [show (8 : UInt64) = .ofNat 8 from rfl, ← UInt64.ofNat_mul, ← UInt64.ofNat_add, Nat.mul_zero, Nat.add_zero]

/-- A word past the block is as it was. -/
theorem Apart.word_far {s t : St} {b : UInt64} {n : Nat} (A : Apart s t b n) (x : UInt64) (hx : x.toNat + 8 ≤ 2 ^ 64) (hl : b.toNat + 8 * n ≤ x.toNat) :
    get64 t.mem.byte x = get64 s.mem.byte x := get64_congr fun i hi => A.rest _ (by
  have := UInt64.lt_iff_toNat_lt.mp hi
  simp only [UInt64.reduceToNat] at this
  have e : (x + i).toNat = x.toNat + i.toNat := by rw [UInt64.toNat_add]; omega
  unfold Outside
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), e]
  omega)

theorem hash_sound (d : Nat) (p : Pic) (s : St) (h : p.Of s) : Says Pic.Of (hashOn p) (calls program (d + 2) fCompress s) := by
  unfold hashOn
  split
  case h_2 => exact trivial
  rename_i a b c d' e f g i h0 h1 h2 h3 h4 h5 h6 h7
  split
  case isFalse => exact trivial
  rename_i h9
  have B : Block s.mem (ha 0) 60 := ⟨by decide, fun i hi => by rw [ha_add]; exact (h.hon i (by omega)).1, fun i hi => by rw [ha_add]; exact (h.hon i (by omega)).2⟩
  obtain ⟨t, et, A, D⟩ := compress_call (d := d) program_at.1 program_at.2 B (h.h9.trans h9)
  have lane : ∀ j v, j < 128 → p.heap j = some v → lanes s.mem.byte (ha 0) j = v := fun j v hj e => by unfold lanes; rw [ha_add]; exact h.hword j v hj e
  have e1 : dgIn s.mem.byte (ha 0) 0 = dgOf a b c d' := by
    unfold dgIn dgOf; rw [lane 0 a (by decide) h0, lane (0 + 1) b (by decide) h1, lane (0 + 2) c (by decide) h2, lane (0 + 3) d' (by decide) h3]
  have e2 : dgIn s.mem.byte (ha 0) 4 = dgOf e f g i := by
    unfold dgIn dgOf; rw [lane 4 e (by decide) h4, lane (4 + 1) f (by decide) h5, lane (4 + 2) g (by decide) h6, lane (4 + 3) i (by decide) h7]
  rw [e1, e2] at D
  have far := A.word_far
  have h0' : (ha 0).toNat = heapBase := (ha_nat (j := 0) (by omega)).trans (Nat.add_zero _)
  refine ⟨t, et, h.small, fun i hi => ?_, fun i hi hi' => ?_, fun i hi => ?_, fun j hj => ?_, fun j v hj hv => ?_, ?_, ?_, ?_, ?_⟩
  · unfold Mem.reads Mem.writes; rw [A.rd, A.wr]; exact h.on i hi
  · unfold Mem.reads Mem.writes; rw [A.rd, A.wr]; exact h.off_ i hi hi'
  · have hi : i < p.size := hi
    have := h.small
    rw [far _ (by rw [ia_nat (by omega)]; simp only [inputBase]; omega) (by rw [ia_nat (by omega), h0']; simp only [inputBase, heapBase]; omega)]
    exact h.word i hi
  · unfold Mem.reads Mem.writes; rw [A.rd, A.wr]; exact h.hon j hj
  · have hv : hashed p.heap (turbo (dgOf a b c d') (dgOf e f g i)) j = some v := hv
    unfold hashed at hv
    by_cases c4 : j < 4
    · rw [ite_eq_left c4] at hv
      cases hv
      have l : get64 t.mem.byte (ha j) = lanes t.mem.byte (ha 0) j := by unfold lanes; rw [ha_add]
      rw [l]
      have := congrArg Dg.a D; have := congrArg Dg.b D; have := congrArg Dg.c D; have := congrArg Dg.d D
      simp only [dgIn] at *
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> apply UInt64.eq_of_toBitVec_eq <;> assumption
    · rw [ite_eq_right c4] at hv
      by_cases c6 : j < 60
      · rw [ite_eq_left c6] at hv; cases hv
      · rw [ite_eq_right c6] at hv
        rw [far _ (by rw [ha_nat hj]; simp only [heapBase]; omega) (by rw [ha_nat hj, h0']; omega)]
        exact h.hword j v hj hv
  · exact (A.reg 6 (by decide) (by decide)).trans h.h6
  · exact (A.reg 7 (by decide) (by decide)).trans h.h7
  · exact (A.reg 8 (by decide) (by decide)).trans h.h8
  · exact (A.reg 9 (by decide) (by decide)).trans h.h9

/-- What a function of the program that calls only the compression does, on the machine. -/
theorem run_sound (d : Nat) (a : Act) {p : Pic} {s : St} (h : p.Of s) : Says Pic.Of (a.on callsOn p) (a.evalWith (calls program (d + 2)) s) :=
  Act.on_sound (fun f p s h => by
    unfold callsOn
    split
    · rename_i e; subst e; exact hash_sound d p s h
    · exact trivial) a h

#assert_std_axioms run_sound

end SolanaLift.Vault.Core
