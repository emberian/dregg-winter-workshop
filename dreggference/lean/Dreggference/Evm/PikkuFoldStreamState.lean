-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldSqueezeBytes
import Dreggference.Evm.PikkuFoldSqueezeSwap

/-! Fiat–Shamir stream invariants. The exposed counter is reduced only at storage or serialization. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


abbrev buf : Nat := 0x1060
abbrev used : Nat := memFsUsed
abbrev ctr : Nat := memFsCtr
def streamMsg (s : FsTranscript) (b : Nat) := [0x53] ++ s.state ++ leBytes 8 b
def blockDigest (s : FsTranscript) (b : Nat) := digest (streamMsg s b)
def periodF : Nat := 4*2^64

theorem stream_mod (s : FsTranscript) (b : Nat) :
    streamMsg s (b%2^256) = streamMsg s b := by
  unfold streamMsg
  rw [le_congr (n := 8) (x := b%2^256) (y := b) (by omega)]

theorem fq_period (s : FsTranscript) (j : Nat) :
    fqCandidate s (j+periodF) = fqCandidate s j := by
  unfold fqCandidate
  rw [le_congr (n := 8) (x := (j+periodF)/4) (y := j/4) (by unfold periodF; omega),
      show (j+periodF)%4 = j%4 by unfold periodF; omega]

theorem fq_hit {s : FsTranscript} {i j : Nat} (h : Hit (fqCandidate s) pkfQ49 i j) :
    firstBelow (fqCandidate s) pkfQ49 i periodF = some (fqCandidate s j,j+1) := by
  apply h.search
  by_cases e : j < i + periodF
  · exact e
  · have p : 0 < periodF := by decide
    have prev := h.before (j-periodF) (by omega) (by omega)
    have eq := fq_period s (j-periodF)
    rw [Nat.sub_add_cancel (by omega : periodF ≤ j)] at eq
    exact False.elim ((Nat.not_lt_of_ge prev) (eq ▸ h.found))

theorem candidate {s : FsTranscript} {b o : Nat} (ho : o < 4) :
    bsw (chunk (blockDigest s b) o) &&& pkfQ49Mask = fqCandidate s (4*b+o) := by
  rw [blockDigest,chunk_read _ _ ho, show pkfQ49Mask = 2^49-1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide : 2^49 ∣ 2^64)]
  unfold fqCandidate
  rw [show (4*b+o)/4 = b by omega,show (4*b+o)%4 = o by omega]
  rfl

/-- Preserved register and data bytes. Registers 36..47, scratch
    0x600..0xfff and the cursor/buffer are local to next_u64. -/
def Protected (a : Nat) := a < 32*36 ∨ memFsSt0 ≤ a ∧ a < ctr ∨ 0x10a0 ≤ a
def Keeps (F G : Mem) := ∀ a, Protected a → G a = F a

theorem Keeps.refl (F : Mem) : Keeps F F := fun _ _ => rfl
theorem Keeps.trans {F G H : Mem} (p : Keeps F G) (q : Keeps G H) : Keeps F H :=
  fun a h => (q a h).trans (p a h)
theorem Keeps.read {F G : Mem} (h : Keeps F G) {a : Nat}
    (ha : a+32 ≤ 32*36 ∨ memFsSt0 ≤ a ∧ a+32 ≤ ctr ∨ 0x10a0 ≤ a) :
    val G a = val F a :=
  val_congr fun k hk hl => h _ (by unfold Protected; omega)
theorem Keeps.low {F G : Mem} (h : Keeps F G) (j : Nat) (hj : j < 36) :
    reg G j = reg F j := h.read (.inl (by omega))
theorem Keeps.write {F G : Mem} (h : Keeps F G) {a : Nat} (x : Nat)
    (ha : (32*36 ≤ a ∧ a+32 ≤ memFsSt0) ∨ (ctr ≤ a ∧ a+32 ≤ 0x10a0)) :
    Keeps F (store G a x) := by
  intro j hj
  unfold Protected at hj
  unfold ctr memFsCtr memFsSt0 at ha hj
  exact (upd_apart _ _ _ (by rw [word_length]; omega)).trans (h j (by exact hj))
theorem Keeps.tmp {F G : Mem} (h : Keeps F G) {i : Nat} (x : Nat)
    (hi : 36 ≤ i ∧ i < 48) : Keeps F (put G i x) :=
  h.write x (.inl (by unfold memFsSt0; omega))

def StateWords (s : FsTranscript) (F : Mem) :=
  val F memFsSt0 = s.lo ∧ val F memFsSt1 = s.hi

theorem StateWords.move {s : FsTranscript} {F G : Mem} (p : StateWords s F) (h : Keeps F G) :
    StateWords s G :=
  ⟨(h.read (.inr (.inl (by decide)))).trans p.1,(h.read (.inr (.inl (by decide)))).trans p.2⟩

def Empty (s : FsTranscript) (b : Nat) (F : Mem) :=
  StateWords s F ∧ val F ctr = b%2^256 ∧ val F used = 32
def Loaded (s : FsTranscript) (b o : Nat) (F : Mem) :=
  StateWords s F ∧ val F ctr = (b+1)%2^256 ∧ val F buf = blockDigest s b ∧ val F used = 8*o
def At (s : FsTranscript) (i : Nat) (F : Mem) :=
  ∃ b o, i = 4*b+o ∧ o < 4 ∧ ((o = 0 ∧ Empty s b F) ∨ Loaded s b o F)

theorem empty_after_absorb (F : Mem) (s : FsTranscript) (h : FsTranscript.read F = s)
    (c : s.counter = 0) (u : s.used = 32) : Empty s 0 F := by
  subst s
  exact ⟨⟨rfl,rfl⟩,c,u⟩

theorem at_zero (F : Mem) (s : FsTranscript) (h : FsTranscript.read F = s)
    (c : s.counter = 0) (u : s.used = 32) : At s 0 F :=
  ⟨0,0,rfl,by decide,.inl ⟨rfl,empty_after_absorb F s h c u⟩⟩

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.fq_hit
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.candidate
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.at_zero
