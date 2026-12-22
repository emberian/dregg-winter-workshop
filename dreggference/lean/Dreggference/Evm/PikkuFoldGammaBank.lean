-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldGammaAcc

/-! Keep trace weights and messages through gamma accumulation, then record the used challenges in their own table. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


abbrev gammaBase : Nat := 0x3cc0
def gammaAddr (t : Nat) := gammaBase + 64*t

def SavedWeights (cd : Bytes) (k : Nat) (F : Mem) :=
  ∃ w, draws (traceState cd k) (6*49) = some w ∧ w.size = 6*49 ∧ Small w ∧ Weights w F

def StoredGamma (a : Vec) (t : Nat) (F : Mem) :=
  ∀ i, i < t → pairAt F (gammaAddr i) = packK (gammaK a i)

structure Archive (cd : Bytes) (k : Nat) (a : Vec) (t : Nat) (F : Mem) : Prop where
  pins : Pins cd k F
  weights : SavedWeights cd k F
  traces : Traces cd k 6 F
  stored : StoredGamma a t F

structure Gamma (cd : Bytes) (k : Nat) (a : Vec) (t j : Nat) (F : Mem) : Prop where
  past : Archive cd k a t F
  size : a.size = 8*t
  small : Small a
  got : collect (gammaState cd k) 0 (8*t) = some (a,j)
  cursor : At (gammaState cd k) j F
  index : reg F 22 = t
  acc : claim F = packK (gammaSum cd k a t)

variable {cd : Bytes} {k t n j : Nat} {a b : Vec} {F G : Mem}

theorem Archive.move (p : Archive cd k a t F) (low : ∀ i, i ≤ 16 → reg G i = reg F i)
    (hi : ∀ q, lam ≤ q → q+32 ≤ gammaAddr t → val G q = val F q) :
    Archive cd k a t G := by
  have bd : trace+64*6 ≤ gammaAddr t := by unfold gammaAddr gammaBase trace; omega
  refine ⟨p.pins.move low,?_,p.traces.move (fun q l r =>
    hi q (by unfold lam;unfold trace at l;omega) (by omega)),?_⟩
  · obtain ⟨w,h,s,u,d⟩ := p.weights
    refine ⟨w,h,s,u,?_⟩
    intro i l
    obtain ⟨l1,r⟩ := wt_bounds (i := i) (by omega)
    rw [hi _ l1 (by omega),d i l]
  · intro i l
    have b0 : lam ≤ gammaAddr i := by unfold lam gammaAddr gammaBase; omega
    have b1 : gammaAddr i + 64 ≤ gammaAddr t := by unfold gammaAddr; omega
    rw [pairAt,hi _ b0 (by omega),hi _ (by omega) (by omega)]
    exact p.stored i l

theorem Archive.fq (p : Archive cd k a t F) (h : FrameK F G) : Archive cd k a t G :=
  p.move (fun _ hi => h.low _ (by omega)) (fun _ hi _ => h.read _ (by unfold lam at hi;omega))

theorem Archive.live (p : Archive cd k a t F) (h : Live F G) : Archive cd k a t G :=
  p.move (fun _ hi => h.1 _ (.inl hi)) (fun _ hi _ => h.2.2 _ hi)

theorem Archive.put (p : Archive cd k a t F) (n x : Nat) (hn : 16 < n ∧ n < 48) :
    Archive cd k a t (C80.put F n x) :=
  p.move (fun _ hi => other _ _ (by omega))
    (fun _ hi _ => val_upd_apart _ _ (word_length _) (.inr (by unfold lam at hi;omega)))

def cacheGamma (F : Mem) (t : Nat) := storePair F (gammaAddr t) (reg F 46) (reg F 47)

theorem gamma_preserve (F : Mem) (t i : Nat) (hi : i < 48) :
    reg (cacheGamma F t) i = reg F i := by
  unfold cacheGamma storePair
  rw [reg_store _ _ (by unfold gammaAddr gammaBase;omega),
    reg_store _ _ (by unfold gammaAddr gammaBase;omega)]

theorem gamma_cursor {s : FsTranscript} (t : Nat) (h : At s j F) : At s j (cacheGamma F t) := by
  have r (q : Nat) (b : q+32 ≤ 0x10a0) : val (cacheGamma F t) q = val F q := by
    unfold cacheGamma storePair store
    rw [val_upd_apart _ _ (word_length _) (.inl (by unfold gammaAddr gammaBase;omega)),
        val_upd_apart _ _ (word_length _) (.inl (by unfold gammaAddr gammaBase;omega))]
  obtain ⟨u,v,eq,hi,l⟩ := h
  refine ⟨u,v,eq,hi,?_⟩
  unfold Empty Loaded StateWords
  rw [r _ (by decide),r _ (by decide),r _ (by decide),r _ (by decide),r _ (by decide)]
  exact l

theorem gamma_store (p : Archive cd k a t F) (ha : a.size = 8*t) (hb : b.size = 8)
    (out : (reg F 46,reg F 47) = packK b) :
    Archive cd k (a++b) (t+1) (cacheGamma F t) := by
  have old : Archive cd k a t (cacheGamma F t) := by
    apply p.move (fun _ hi => gamma_preserve _ _ _ (by omega))
    intro q _ h
    unfold cacheGamma storePair store
    rw [val_upd_apart _ _ (word_length _) (.inl (by omega)),val_upd_apart _ _ (word_length _) (.inl h)]
  refine ⟨old.pins,old.weights,old.traces,?_⟩
  intro i hi
  by_cases eq : i = t
  · subst i
    unfold pairAt cacheGamma storePair store
    rw [val_upd_apart _ _ (word_length _) (.inl (by omega)),val_word _ _ (reg_lt _ _),
        val_word _ _ (reg_lt _ _),group_new ha hb,out]
  · rw [group_old (by omega)]
    exact old.stored i (by omega)

def gammaWrites := [
  mstore (eAdd (pushNat gammaBase) (eShl (getVar 22) (pushNat 6))) (getVar 46),
  mstore (eAdd (pushNat (gammaBase+32)) (eShl (getVar 22) (pushNat 6))) (getVar 47)]

theorem gamma_writes (e : Env) (ht : t < 6) (idx : reg F 22 = t) :
    Step e F (cacheGamma F t) (seqList gammaWrites) := by
  let A := store F (gammaAddr t) (reg F 46)
  have h : reg A 22 = t := (reg_store _ _ (by unfold gammaAddr gammaBase;omega)).trans idx
  have r : reg A 47 = reg F 47 := reg_store _ _ (by unfold gammaAddr gammaBase;omega)
  have e1 : gammaAddr t = wadd gammaBase ((reg F 22 <<< 6)%2^256) := by
    rw [idx]; unfold gammaAddr gammaBase wadd; rw [Nat.shiftLeft_eq]; omega
  have e2 : gammaAddr t+32 = wadd (gammaBase+32) ((reg A 22 <<< 6)%2^256) := by
    rw [h]; unfold gammaAddr gammaBase wadd; rw [Nat.shiftLeft_eq]; omega
  refine hoare_seq (exactStep (G := A) ?_) ?_
  · unfold A; rw [e1]; rfl
  · apply exactStep
    change _ = some (store A (gammaAddr t+32) (reg F 47),[])
    rw [e2,← r]; rfl

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.gamma_store
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.gamma_writes
