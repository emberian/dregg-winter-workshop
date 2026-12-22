-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldGammaAlgebra

/-! Accumulate one K8 product into the two claim registers while preserving the transcript cursor and previous tables. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


variable {F G H : Mem} {a b : Vec} {i t : Nat} {cd : Bytes} {k : Nat}

def claim (F : Mem) := (reg F 17,reg F 18)
def Live (F G : Mem) :=
  (∀ i, i ≤ 16 ∨ i = 22 → reg G i = reg F i) ∧
  (∀ q, 0x1000 ≤ q → q+32 ≤ 0x10a0 → val G q = val F q) ∧
  (∀ q, lam ≤ q → val G q = val F q)

theorem Live.trans (p : Live F G) (q : Live G H) : Live F H :=
  ⟨fun _ h => (q.1 _ h).trans (p.1 _ h),
    fun _ h l => (q.2.1 _ h l).trans (p.2.1 _ h l),fun _ h => (q.2.2 _ h).trans (p.2.2 _ h)⟩

theorem Live.put (F : Mem) (x : Nat) (hi : i = 17 ∨ i = 18) : Live F (C80.put F i x) :=
  ⟨fun j h => other _ _ (by omega),
    fun q h _ => val_upd_apart _ _ (word_length _) (.inr (by omega)),
    fun q h => val_upd_apart _ _ (word_length _) (.inr (by unfold lam at h;omega))⟩

theorem Live.of_mul (p : MulFrame F G) : Live F G :=
  ⟨fun _ h => p.low _ (by omega),
    fun _ h l => val_congr fun _ _ _ => p _ (.inr (.inl (by unfold scratchBase; omega))),
    p.data⟩
theorem Live.of_add (p : AddFrame F G) : Live F G :=
  ⟨fun _ h => p.low _ (.inl (by omega)),fun _ h _ => p.high _ (by omega),
    fun _ h => p.high _ (by unfold lam at h;omega)⟩

theorem At.live {s : FsTranscript} (h : At s i F) (p : Live F G) : At s i G := by
  obtain ⟨b,o,eq,ho,u⟩ := h
  refine ⟨b,o,eq,ho,?_⟩
  unfold Empty Loaded StateWords
  rw [p.2.1 _ (by decide) (by decide),p.2.1 _ (by decide) (by decide),p.2.1 _ (by decide) (by decide),
    p.2.1 _ (by decide) (by decide),p.2.1 _ (by decide) (by decide)]
  exact u

def plusRegs (j l : Nat) := call4 false (getVar j) (getVar l)

theorem add_regs (e : Env) (hr : 2 < e.rank) (ha : Small a) (hb : Small b)
    (j l r : Nat) (hj : j < 40) (hl : 45 ≤ l ∧ l < 48) (hr' : r+4 ≤ 8)
    (left : reg F j = half a r) (right : reg F l = half b r) :
    From e F (fun g => AddFrame F g ∧ reg g 43 = half (Reference.add a b) r)
      (plusRegs j l) := by
  refine call4_run e hr false ha hb hr' _ _ ?_ ?_
  · rw [← left];exact getAt j (by omega) []
  · intro g p
    rw [← right,← p.low _ (.inr hl.1)]
    exact getAt l hl.2 []

def addClaim := [plusRegs 17 46,setVar 17 (getVar 43),plusRegs 18 47,setVar 18 (getVar 43)]

theorem accumulate (e : Env) (hr : 2 < e.rank) (ha : Small a) (hb : Small b)
    (left : claim F = packK a) (right : (reg F 46,reg F 47) = packK b) :
    From e F (fun g => Live F g ∧ claim g = packK (Reference.add a b)) (seqList addClaim) := by
  have a0 : reg F 17 = half a 0 := congrArg Prod.fst left
  have a4 : reg F 18 = half a 4 := congrArg Prod.snd left
  have b0 : reg F 46 = half b 0 := congrArg Prod.fst right
  have b4 : reg F 47 = half b 4 := congrArg Prod.snd right
  let v := Reference.add a b
  have hv := add_small a b
  unfold addClaim
  refine hoare_cons (add_regs e hr ha hb 17 46 0 (by decide) (by decide) (by decide) a0 b0) ?_
  apply C80.start
  intro g ⟨fg,lo⟩
  let A := put g 17 (half v 0)
  have ax : reg A 17 = half v 0 := same _ _ (pack_lt hv 0)
  have aa : reg A 18 = half a 4 :=
    (other _ _ (by decide)).trans ((fg.low _ (by decide)).trans a4)
  have ab : reg A 47 = half b 4 :=
    (other _ _ (by decide)).trans ((fg.low _ (by decide)).trans b4)
  have fa : Live F A := (Live.of_add fg).trans (Live.put _ _ (by decide))
  refine hoare_cons (assign e g (by decide) (half v 0) (by rw [← lo]; rfl)) ?_
  refine hoare_cons (add_regs e hr ha hb 18 47 4 (by decide) (by decide) (by decide) aa ab) ?_
  apply C80.start
  intro z ⟨az,high⟩
  refine doneWith (assign e z (by decide) (half v 4) (by rw [← high]; rfl)) ?_
  refine ⟨(fa.trans (Live.of_add az)).trans (Live.put _ _ (by decide)),?_⟩
  exact Prod.ext ((other _ _ (by decide)).trans ((az.low _ (by decide)).trans ax))
    (same _ _ (pack_lt hv 4))

def loadTrace (b : Nat) := eMload (eAdd (pushNat (trace+b)) (eShl (getVar 22) (pushNat 6)))
def timesTrace := mulArgs (getVar 46) (getVar 47) (loadTrace 0) (loadTrace 32)

theorem trace_arg (e : Env) (ht : t < 6) (x r : Nat) (hr : r = 0 ∨ r = 32)
    (idx : reg F 22 = t) (h : val F (trace+64*t+r) = x) : CallArg e F (loadTrace r) x := by
  intro g same
  have eq : trace+64*t+r = wadd (trace+r) ((reg g 22 <<< 6)%2^256) := by
    rw [same.low _ (by decide),idx]
    unfold trace wadd;rw [Nat.shiftLeft_eq];omega
  rw [← h,← same.data _ (by unfold trace;omega),eq]
  rcases hr with rfl|rfl <;> rfl

theorem times_trace (e : Env) (hr : 5 < e.rank) (ht : t < 6) (ha : Small a)
    (p : (reg F 46,reg F 47) = packK a) (idx : reg F 22 = t)
    (tr : Traces cd k 6 F) : From e F (Output F (Reference.mul a (msgK cd k t))) timesTrace := by
  obtain ⟨small,h⟩ := tr t ht
  refine mul_args e hr ha small ?_ ?_ (trace_arg e ht _ 0 (.inl rfl) idx (congrArg Prod.fst h))
    (trace_arg e ht _ 32 (.inr rfl) idx (congrArg Prod.snd h))
  · intro g hold
    have l : reg g 46 = half a 0 := (hold.low _ (by decide)).trans (congrArg Prod.fst p)
    rw [← l];rfl
  · intro g hold
    have l : reg g 47 = half a 4 := (hold.low _ (by decide)).trans (congrArg Prod.snd p)
    rw [← l];rfl

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.accumulate
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.times_trace
