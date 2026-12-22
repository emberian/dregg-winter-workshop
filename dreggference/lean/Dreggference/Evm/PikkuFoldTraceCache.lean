-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldTraceDot

/-! The address discipline of the trace phase. Each appended trace occupies exactly the next two words. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


variable {cd : Bytes} {k t n : Nat} {F G H : Mem} {s : FsTranscript}

structure Pins (cd : Bytes) (k : Nat) (F : Mem) : Prop where
  rings : reg F 6 = pkfVr cd k
  nonce : reg F 9 = nonceOf cd k
  offTrace : reg F 11 = traceOffset cd k
  offSc : reg F 12 = scOffset cd k
  offU : reg F 14 = jlOffset cd k + 2176
  offFresh : reg F 15 = jlOffset cd k + 2176 + 1568
  seed : reg F 16 = tt cd k

theorem Pins.move (p : Pins cd k F) (h : ∀ i, i ≤ 16 → reg G i = reg F i) :
    Pins cd k G :=
  ⟨(h _ (by decide)).trans p.rings,(h _ (by decide)).trans p.nonce,
   (h _ (by decide)).trans p.offTrace,(h _ (by decide)).trans p.offSc,
   (h _ (by decide)).trans p.offU,(h _ (by decide)).trans p.offFresh,
   (h _ (by decide)).trans p.seed⟩

def msgK (cd : Bytes) (k t : Nat) := readK cd (traceOffset cd k + 49*t)
def pairAt (F : Mem) (q : Nat) := (val F q, val F (q+32))
def Traces (cd : Bytes) (k n : Nat) (F : Mem) :=
  ∀ j, j < n → Small (msgK cd k j) ∧ pairAt F (trace+64*j) = packK (msgK cd k j)

theorem Traces.move (p : Traces cd k t F)
    (h : ∀ a, trace ≤ a → a+32 ≤ trace+64*t → val G a = val F a) : Traces cd k t G := by
  intro j hj
  refine ⟨(p j hj).1,?_⟩
  rw [pairAt,h _ (by omega) (by omega),h _ (by omega) (by omega)]
  exact (p j hj).2

theorem Filled.move (p : Filled s n F)
    (h : ∀ a, 0x1000 ≤ a → a+32 ≤ trace → val G a = val F a) (lt : n ≤ 6*49) : Filled s n G := by
  obtain ⟨v,i,b⟩ := p
  refine ⟨v,i,b.count,b.small,b.draws,?_,?_⟩
  · obtain ⟨j,o,eq,ho,c⟩ := b.cursor
    refine ⟨j,o,eq,ho,?_⟩
    unfold Empty Loaded StateWords
    rw [h _ (by decide) (by decide),h _ (by decide) (by decide),h _ (by decide) (by decide),
        h _ (by decide) (by decide),h _ (by decide) (by decide)]
    exact c
  · intro j hj
    obtain ⟨l,r⟩ := wt_bounds (i := j) (by have := b.count; omega)
    rw [h _ (by unfold lam at l; omega) r]
    exact b.saved _ hj

structure TraceStep (cd : Bytes) (k t n : Nat) (F : Mem) : Prop where
  pins : Pins cd k F
  index : reg F 22 = t
  weights : Filled (traceState cd k) (49*n) F
  data : Traces cd k t F

theorem TraceStep.move (p : TraceStep cd k t n F) (hn : n ≤ 6)
    (l : ∀ i, i ≤ 22 → reg G i = reg F i)
    (h : ∀ a, 0x600 ≤ a → val G a = val F a) : TraceStep cd k t n G :=
  ⟨p.pins.move (fun _ hi => l _ (by omega)),(l _ (by decide)).trans p.index,
    p.weights.move (fun _ ha _ => h _ (by omega)) (by omega),
    p.data.move (fun _ ha _ => h _ (by unfold trace at ha; omega))⟩

def traceWrites := [
  mstore (eAdd (pushNat trace) (eShl (getVar 22) (pushNat 6))) (getVar 46),
  mstore (eAdd (pushNat (trace+32)) (eShl (getVar 22) (pushNat 6))) (getVar 47)]
def storePair (F : Mem) (b x y : Nat) := store (store F b x) (b+32) y
def appendTrace (F : Mem) (t : Nat) := storePair F (trace+64*t) (reg F 46) (reg F 47)

theorem write_run (e : Env) (ht : t < 6) (h : reg F 22 = t) :
    Step e F (appendTrace F t) (seqList traceWrites) := by
  let A := store F (trace+64*t) (reg F 46)
  have a : reg A 22 = t := (reg_store _ _ (by unfold trace; omega)).trans h
  have v : reg A 47 = reg F 47 := reg_store _ _ (by unfold trace; omega)
  have e1 : trace+64*t = wadd trace ((reg F 22 <<< 6)%2^256) := by
    rw [h]; unfold wadd trace; rw [Nat.shiftLeft_eq]; omega
  have e2 : trace+64*t+32 = wadd (trace+32) ((reg A 22 <<< 6)%2^256) := by
    rw [a]; unfold wadd trace; rw [Nat.shiftLeft_eq]; omega
  refine hoare_seq (exactStep (G := A) ?_) ?_
  · unfold A; rw [e1]; rfl
  · apply exactStep
    change _ = some (store A (trace+64*t+32) (reg F 47),[])
    rw [e2,← v]; rfl

theorem append_ok (h : TraceStep cd k t (t+1) F) (ht : t < 6)
    (good : Small (msgK cd k t)) (words : (reg F 46,reg F 47) = packK (msgK cd k t)) :
    Pins cd k (appendTrace F t) ∧ reg (appendTrace F t) 22 = t ∧
    Filled (traceState cd k) (49*(t+1)) (appendTrace F t) ∧ Traces cd k (t+1) (appendTrace F t) := by
  let G := appendTrace F t
  have low (i : Nat) (hi : i ≤ 22) : reg G i = reg F i := by
    unfold G appendTrace storePair
    rw [reg_store _ _ (by unfold trace;omega),reg_store _ _ (by unfold trace;omega)]
  have before (a : Nat) (ha : a+32 ≤ trace+64*t) : val G a = val F a := by
    unfold G appendTrace storePair store
    rw [val_upd_apart _ _ (word_length _) (.inl (by omega)),val_upd_apart _ _ (word_length _) (.inl ha)]
  refine ⟨h.pins.move (fun _ hi => low _ (by omega)),(low _ (by decide)).trans h.index,
    h.weights.move (fun _ _ ha => before _ (by omega)) (by omega),?_⟩
  intro j hj
  by_cases eq : j=t
  · subst j
    refine ⟨good,?_⟩
    unfold pairAt appendTrace storePair store
    rw [val_upd_apart _ _ (word_length _) (.inl (by omega)),val_word _ _ (reg_lt _ _),
      val_word _ _ (reg_lt _ _),words]
  · exact h.data.move (G := G) (fun _ _ ha => before _ ha) j (by omega)

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.write_run
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.append_ok
