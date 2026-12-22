-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldStreamFold

/-! The eight challenge draws fill two words, with exactly one disjoint lane per iteration. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


abbrev lo : Nat := 0x10a0
abbrev hi : Nat := 0x10c0

def FrameK (F G : Mem) :=
  ∀ j, j < 32*32 ∨ memFsSt0 ≤ j ∧ j < ctr ∨ 0x10e0 ≤ j → G j = F j

variable {F G H : Mem} {i j k x n : Nat} {a : Vec} {s : FsTranscript}

theorem FrameK.low (h : FrameK F G) (k : Nat) (hk : k < 32) : reg G k = reg F k :=
  val_congr fun _ _ _ => h _ (.inl (by omega))

theorem FrameK.read (h : FrameK F G) (b : Nat) (hb : 0x10e0 ≤ b) : val G b = val F b :=
  val_congr fun _ _ _ => h _ (.inr (.inr (by omega)))

theorem FrameK.trans (h : FrameK F G) (p : FrameK G H) : FrameK F H :=
  fun z hz => (p z hz).trans (h z hz)

theorem FrameFq.extension (h : FrameFq F G) : FrameK F G :=
  fun z hz => h z (by omega)

theorem FrameK.tmp (h : FrameK F G) (x : Nat) (hk : 32 ≤ k ∧ k < 48) :
    FrameK F (put G k x) := by
  intro z hz
  have : z < 32*k ∨ 32*k+32 ≤ z := by unfold memFsSt0 at hz; omega
  exact (upd_apart _ _ _ this).trans (h z hz)

theorem FrameK.buffer (h : FrameK F G) (x : Nat) (hk : k = lo ∨ k = hi) :
    FrameK F (store G k x) := by
  intro z hz
  have : z < k ∨ k+32 ≤ z := by
    unfold ctr memFsCtr at hz; unfold lo hi at hk; omega
  exact (upd_apart _ _ _ this).trans (h z hz)

theorem At.buffer (h : At s n G) (v : Nat) (hk : k = lo ∨ k = hi) :
    At s n (store G k v) := by
  obtain ⟨b,o,e,ho,l⟩ := h
  refine ⟨b,o,e,ho,?_⟩
  have eq (q : Nat) (hq : q+32 ≤ lo) : val (store G k v) q = val G q :=
    val_upd_apart _ _ (word_length _) (.inl (by unfold lo hi at *; omega))
  unfold Empty Loaded StateWords
  rw [eq _ (by decide),eq _ (by decide),eq _ (by decide),eq _ (by decide),eq _ (by decide)]
  exact l

structure Pack (base : Mem) (s : FsTranscript) (i : Nat) (a : Vec) (j : Nat) (F : Mem) : Prop where
  frame : FrameK base F
  cursor : At s j F
  canon : Small a
  done : collect s i a.size = some (a,j)
  size : a.size ≤ 8
  index : reg F 32 = a.size
  low : val F lo = half a 0
  high : val F hi = half a 4

def Packing (base : Mem) (s : FsTranscript) (i : Nat) (G : Mem) := ∃ a j, Pack base s i a j G

structure Adding (base : Mem) (s : FsTranscript) (i : Nat) (a : Vec) (x j : Nat) (F : Mem) : Prop where
  frame : FrameK base F
  cursor : At s j F
  canon : Small a
  valid : x < pkfQ49
  done : collect s i (a.size+1) = some (a.push x,j)
  size : a.size < 8
  index : reg F 32 = a.size
  low : val F lo = half a 0
  high : val F hi = half a 4
  draw : reg F 47 = x

variable {base : Mem}

theorem added (p : Pack base s i a j F) (lt : a.size < 8) (g : Got s j F G) :
    ∃ n, Adding base s i a (reg G 47) n G := by
  obtain ⟨h,n,eq,u⟩ := g
  have valid : reg G 47 < pkfQ49 := (firstBelow_spec eq).2.2.2.1
  exact ⟨n,p.frame.trans h.extension,u,p.canon,valid,collect_step p.done eq,lt,
    (h.low _ (by decide)).trans p.index,(h.read _ (by decide)).trans p.low,
    (h.read _ (by decide)).trans p.high,rfl⟩

def putLane (upper : Bool) :=
  let dst := if upper then hi else lo
  let shift := if upper then eSub (getVar 32) (pushNat 4) else getVar 32
  mstore (pushNat dst) (eOr (eMload (pushNat dst)) (eShl (getVar 47) (eShl shift (pushNat 6))))

def increment := setVar 32 (eAdd (getVar 32) (pushNat 1))

def Wrote (base : Mem) (s : FsTranscript) (i : Nat) (F : Mem) :=
  ∃ a j, FrameK base F ∧ At s j F ∧ Small a ∧ collect s i a.size = some (a,j) ∧
    a.size ≤ 8 ∧ reg F 32 + 1 = a.size ∧ val F lo = half a 0 ∧ val F hi = half a 4

theorem lower_run (e : Env) (h : Adding base s i a x j F) (lt : a.size < 4) :
    From e F (Wrote base s i) (putLane false) := by
  let v := half (a.push x) 0
  have small := small_push h.canon h.valid
  refine doneWith (exactStep (G := store F lo v) ?_) ?_
  · have sh : 64*a.size = (reg F 32 <<< 6)%2^256 := by
      rw [h.index,Nat.shiftLeft_eq]; omega
    have eq : v = val F lo ||| ((reg F 47 <<< ((reg F 32 <<< 6)%2^256))%2^256) := by
      rw [h.low,h.draw,← sh]
      exact half_insert h.canon h.valid lt (by omega)
    unfold store
    rw [eq]; rfl
  · refine ⟨a.push x,j,h.frame.buffer _ (.inl rfl),h.cursor.buffer _ (.inl rfl),small,?_,?_,?_,
      val_word _ _ (pack_lt small 0),?_⟩
    · rw [Array.size_push]; exact h.done
    · rw [Array.size_push]; exact h.size
    · rw [reg_store _ _ (by decide),h.index,Array.size_push]
    · rw [store,val_upd_apart _ _ (word_length _) (.inr (by decide)),h.high,
        half_skip _ _ (.inl lt)]

theorem upper_run (e : Env) (h : Adding base s i a x j F) (lt : 4 ≤ a.size) :
    From e F (Wrote base s i) (putLane true) := by
  let v := half (a.push x) 4
  have small := small_push h.canon h.valid
  have ha := h.size
  refine doneWith (exactStep (G := store F hi v) ?_) ?_
  · have sh : 64*(a.size-4) = (((2^256+reg F 32-4)%2^256) <<< 6)%2^256 := by
      rw [h.index,Nat.shiftLeft_eq]; omega
    have eq : v = val F hi ||| ((reg F 47 <<< ((((2^256+reg F 32-4)%2^256) <<< 6)%2^256))%2^256) := by
      rw [h.high,h.draw,← sh]
      exact half_insert h.canon h.valid (by omega) (by omega)
    unfold store
    rw [eq]; rfl
  · refine ⟨a.push x,j,h.frame.buffer _ (.inr rfl),h.cursor.buffer _ (.inr rfl),small,?_,?_,?_,
      ?_,val_word _ _ (pack_lt small 4)⟩
    · rw [Array.size_push]; exact h.done
    · rw [Array.size_push]; exact h.size
    · rw [reg_store _ _ (by decide),h.index,Array.size_push]
    · rw [store,val_upd_apart _ _ (word_length _) (.inl (by decide)),h.low,
        half_skip _ _ (.inr lt)]

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.added
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.lower_run
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.upper_run
