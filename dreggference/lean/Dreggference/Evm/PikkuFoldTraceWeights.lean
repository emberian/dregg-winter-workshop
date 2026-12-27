-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldBeforeTrace

/-! The two physical weight tables implement a single stream of 49 coefficients per trace. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


abbrev lam : Nat := 0x1640
abbrev mu : Nat := 0x2340
abbrev trace : Nat := 0x3b40

def wt (i : Nat) :=
  if i%49 < 17 then lam + 32*(17*(i/49)+i%49)
  else mu + 32*(32*(i/49)+(i%49-17))

theorem wt_lam (t j : Nat) (hj : j < 17) :
    wt (49*t+j) = lam+32*(17*t+j) := by
  rw [wt,show (49*t+j)%49 = j by omega,show (49*t+j)/49 = t by omega,ite_eq_left hj]

theorem wt_mu (t j : Nat) (hj : j < 32) :
    wt (49*t+17+j) = mu+32*(32*t+j) := by
  rw [wt,show (49*t+17+j)%49 = 17+j by omega,show (49*t+17+j)/49 = t by omega,
    ite_eq_right (by omega),Nat.add_sub_cancel_left]

theorem wt_bounds {i : Nat} (hi : i < 6*49) : lam ≤ wt i ∧ wt i+32 ≤ trace := by
  unfold wt lam mu trace; split <;> omega

theorem wt_apart {i j : Nat} (hi : i < j) (hj : j < 6*49) :
    wt i + 32 ≤ wt j ∨ wt j + 32 ≤ wt i := by
  unfold wt lam mu; split <;> split <;> omega

def Weights (a : Vec) (F : Mem) := ∀ j, j < a.size → val F (wt j) = get a j

structure Bank (s : FsTranscript) (n : Nat) (a : Vec) (j : Nat) (F : Mem) : Prop where
  count : a.size = n
  small : Small a
  draws : collect s 0 n = some (a,j)
  cursor : At s j F
  saved : Weights a F

def Filled (s : FsTranscript) (n : Nat) (F : Mem) := ∃ a j, Bank s n a j F

/-- The table generation loops preserve all registers up to the trace
    index and all memory from the table of trace messages onwards. -/
def Preserve (F G : Mem) :=
  (∀ j, j ≤ 22 → reg G j = reg F j) ∧ ∀ q, trace ≤ q → val G q = val F q

variable {s : FsTranscript} {n i j : Nat} {F G H base : Mem} {a : Vec}

theorem Preserve.refl (F : Mem) : Preserve F F := ⟨fun _ _ => rfl,fun _ _ => rfl⟩

theorem Preserve.trans (p : Preserve F G) (q : Preserve G H) : Preserve F H :=
  ⟨fun k hk => (q.1 k hk).trans (p.1 k hk),fun k hk => (q.2 k hk).trans (p.2 k hk)⟩

theorem Preserve.fq (p : FrameFq F G) : Preserve F G :=
  ⟨fun k hk => p.low _ (by omega),fun _ hk => p.read _ (by unfold trace at hk; omega)⟩

theorem Preserve.tmp (p : Preserve F G) (x : Nat) (hi : 23 ≤ i ∧ i < 48) :
    Preserve F (put G i x) :=
  ⟨fun _ hj => (other _ _ (by omega)).trans (p.1 _ hj),
   fun _ hq => (val_upd_apart _ _ (word_length _) (.inr (by unfold trace at hq; omega))).trans (p.2 _ hq)⟩

theorem Preserve.wt (p : Preserve F G) (x : Nat) (hi : i < 6*49) :
    Preserve F (store G (wt i) x) := by
  obtain ⟨l,r⟩ := wt_bounds hi
  unfold lam at l
  exact ⟨fun _ hj => (reg_store _ _ (by omega)).trans (p.1 _ hj),
    fun _ hq => (val_upd_apart _ _ (word_length _) (.inr (by omega))).trans (p.2 _ hq)⟩

/-- Start the physical weight table at the reset cursor of the transcript.
    The table bytes have no required initial contents. -/
theorem bank_start (h : FsTranscript.read F = s) (c : s.counter = 0) (u : s.used = 32) :
    Bank s 0 #[] 0 F :=
  ⟨rfl,empty_small,rfl,at_zero _ _ h c u,fun j l => by simp at l⟩

theorem Filled.tmp (p : Filled s n F) (x : Nat) (hi : i < 48) (hn : n ≤ 6*49) :
    Filled s n (put F i x) := by
  obtain ⟨a,j,h⟩ := p
  refine ⟨a,j,h.count,h.small,h.draws,h.cursor.move (sameState_put _ _ _ hi),?_⟩
  intro k hk
  have := (wt_bounds (i := k) (by have := h.count; omega)).1
  unfold lam at this
  exact (val_upd_apart _ _ (word_length _) (.inr (by omega))).trans (h.saved _ hk)

theorem Bank.push (p : Bank s n a j F) (lt : n < 6*49) (g : Got s j F G) :
    ∃ u, Bank s (n+1) (a.push (reg G 47)) u (store G (wt n) (reg G 47)) := by
  obtain ⟨frame,u,hit,atU⟩ := g
  have valid : reg G 47 < pkfQ49 := (firstBelow_spec hit).2.2.2.1
  have bound := (wt_bounds lt).1
  unfold lam at bound
  refine ⟨u,by rw [Array.size_push,p.count],small_push p.small valid,
    collect_step p.draws hit,?_,?_⟩
  · obtain ⟨b,o,eq,ho,h⟩ := atU
    refine ⟨b,o,eq,ho,?_⟩
    have read (q : Nat) (hq : q+32 ≤ 0x10a0) :
        val (store G (wt n) (reg G 47)) q = val G q :=
      val_upd_apart _ _ (word_length _) (.inl (by omega))
    unfold Empty Loaded StateWords
    rw [read _ (by decide),read _ (by decide),read _ (by decide),
      read _ (by decide),read _ (by decide)]
    exact h
  · intro k hk
    rw [Array.size_push,p.count] at hk
    by_cases eq : k = n
    · subst k
      rw [next_slot p.count,store,val_word _ _ (reg_lt _ _)]
    have l := (wt_bounds (i := k) (by omega)).1
    unfold lam at l
    rw [push_other (by have := p.count; omega),store,
      val_upd_apart _ _ (word_length _) (wt_apart (by omega) lt),frame.read _ (by omega)]
    exact p.saved _ (by rw [p.count]; omega)

theorem advance_weight (p : Bank s n a j F) (lt : n < 6*49) (g : Got s j F G) :
    Filled s (n+1) (store G (wt n) (reg G 47)) :=
  ⟨_,p.push lt g⟩

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.wt_apart
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.advance_weight
