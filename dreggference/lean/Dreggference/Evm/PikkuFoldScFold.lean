-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldGammaEnd

/-! The mathematical sumcheck loop as an indexed fold over the actual replay. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


abbrev RoundState := FsTranscript × Vec × Array Vec
def roundOffset (cd : Bytes) (k n : Nat) := scOffset cd k + 98*n
def absorbRound (cd : Bytes) (k n : Nat) (s : FsTranscript) :=
  s.absorb 0x20 (cd.sliceD (roundOffset cd k n) 98 0)
def y0 (cd : Bytes) (k n : Nat) := readK cd (roundOffset cd k n)
def y2 (cd : Bytes) (k n : Nat) := readK cd (roundOffset cd k n + 49)

def sampleRound (cd : Bytes) (k n : Nat) (st : RoundState) :=
  draws (absorbRound cd k n st.1) 8
def updateRound (cd : Bytes) (k n : Nat) (st : RoundState) (r : Vec) : RoundState :=
  (absorbRound cd k n st.1,reduce2 st.2.1 (y0 cd k n) (y2 cd k n) r, st.2.2.push r)
def startRound (cd : Bytes) (k : Nat) (gammas : Vec) : RoundState :=
  (gammaState cd k,gammaSum cd k gammas 6,#[])
def states (cd : Bytes) (k : Nat) (gammas : Vec) (n : Nat) :=
  (List.range n).foldlM (fun st j => updateRound cd k j st <$> sampleRound cd k j st)
    (startRound cd k gammas)

theorem states_step {cd : Bytes} {k n : Nat} {g r : Vec} {st : RoundState}
    (h : states cd k g n = some st) (hr : sampleRound cd k n st = some r) :
    states cd k g (n+1) = some (updateRound cd k n st r) := by
  unfold states at *
  rw [List.range_succ,List.foldlM_append,h]
  simp [hr]

def sealedState (cd : Bytes) (k : Nat) (s : FsTranscript) :=
  s.absorb 0x30 (cd.sliceD (jlOffset cd k + 2176) 3136 0)
def finishRound (cd : Bytes) (k : Nat) (w g : Vec) (st : RoundState) : Terminal :=
  ⟨packK st.2.1, packK (expected cd (jlOffset cd k + 2176) (tt cd k) st.2.2 w g),
    domainSeed (sealedState cd k st.1) "pikkufold-chal-c80"⟩

private def stepBody (cd : Bytes) (k n : Nat) (st : RoundState) : Option (ForInStep RoundState) := do
  let r ← sampleRound cd k n st
  pure (.yield (updateRound cd k n st r))

theorem replay_states (cd : Bytes) (k : Nat) (g : Vec) (n : Nat) :
    forIn [:n] (startRound cd k g) (stepBody cd k) = states cd k g n := by
  have eq : ([:n] : Std.Legacy.Range).size = n := by simp [Std.Legacy.Range.size]
  have h : stepBody cd k = fun j st =>
      (fun r => ForInStep.yield (updateRound cd k j st r)) <$> sampleRound cd k j st := by
    funext j st
    unfold stepBody
    cases sampleRound cd k j st <;> rfl
  rw [h,Std.Legacy.Range.forIn_eq_forIn_range',eq,
    show ([:n] : Std.Legacy.Range).start = 0 by rfl,
    show ([:n] : Std.Legacy.Range).step = 1 by rfl,← List.range_eq_range',
    List.forIn_yield_eq_foldlM]
  rfl

theorem rounds_closed {cd : Bytes} {k : Nat} {w g : Vec} {st : RoundState}
    (hw : draws (traceState cd k) (6*49) = some w)
    (hg : draws (gammaState cd k) 64 = some g)
    (h : states cd k g (pkfVr cd k) = some st) :
    rounds cd k = some (finishRound cd k w g st) := by
  have eq : rounds cd k = (do
      let a ← draws (traceState cd k) (6*49)
      let b ← draws (gammaState cd k) 64
      let t ← forIn [:pkfVr cd k] (startRound cd k b) (stepBody cd k)
      pure (finishRound cd k a b t)) := by rfl
  rw [eq,hw,hg]
  change (forIn [:pkfVr cd k] (startRound cd k g) (stepBody cd k) >>=
    fun u => some (finishRound cd k w g u)) = _
  rw [replay_states,h]
  rfl

theorem interp_small (c a b r : Vec) : Small (reduce2 c a b r) :=
  add_small _ _

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.states_step
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.rounds_closed
