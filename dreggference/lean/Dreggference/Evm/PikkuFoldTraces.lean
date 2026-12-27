-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldTraceCache

/-! Six traces. On continuation all 294 weights agree with the reference and all six canonical messages have been cached. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


variable {cd : Bytes} {k t : Nat} {F G : Mem}

def TraceInv (cd : Bytes) (k : Nat) (F : Mem) := ∃ t, t ≤ 6 ∧ TraceStep cd k t t F
def LoadedTrace (cd : Bytes) (k t : Nat) (F : Mem) :=
  Pins cd k F ∧ reg F 22 = t ∧ Filled (traceState cd k) (49*(t+1)) F ∧ Traces cd k (t+1) F

def setOff := setVar 32 (eAdd (getVar 11) (eMul (getVar 22) (pushNat 49)))
def readTrace := [setOff,.callFn 11,whenDo (eIsZero (getVar 45)) pkfReturnFalse] ++ traceWrites

theorem off_small (hh : HeaderOk cd k) : traceOffset cd k < 2^32 := by
  have := hh.1.2.2.2.2.2.1
  have := hh.1.2.1
  unfold traceOffset pkfHdr pkfBase; omega

theorem loaded_after_unpack (p : TraceStep cd k t (t+1) F) (ht : t < 6)
    (clean : Clean F G)
    (good : Small (msgK cd k t)) (words : (reg G 46,reg G 47) = packK (msgK cd k t)) :
    LoadedTrace cd k t (appendTrace G t) :=
  append_ok (p.move ht (fun _ hi => clean.low _ (by omega)) clean.high) ht good words

theorem read_trace (e : Env) (hr : 11 < e.rank) (hh : HeaderOk e.ctx.calldata k) (ht : t < 6)
    (p : TraceStep e.ctx.calldata k t (t+1) F) :
    From e F (LoadedTrace e.ctx.calldata k t) (seqList readTrace) := by
  let cd := e.ctx.calldata
  let pos := traceOffset cd k + 49*t
  let A := put F 32 pos
  have l : pos + 24 < 2^256 := by have := off_small hh; unfold pos cd; omega
  have a : TraceStep cd k t (t+1) A := p.move ht
    (fun _ hi => other _ _ (by omega))
    (fun _ hi => val_upd_apart _ _ (word_length _) (.inr (by omega)))
  have eq : pos = wadd (reg F 11) (wmul (reg F 22) 49) := by
    rw [p.index,p.pins.offTrace]; unfold wadd wmul; unfold pos cd at *; omega
  unfold readTrace
  simp only [List.cons_append,List.nil_append]
  refine hoare_cons (assign e F (by decide) pos (by rw [eq];rfl)) ?_
  refine chain (xs := [.callFn 11,whenDo (eIsZero (getVar 45)) pkfReturnFalse])
    (y := traceWrites.head (by decide)) (ys := traceWrites.tail)
    (checked_unpack e hr l (same F 32 (by omega))) ?_
  apply C80.start
  intro g ⟨clean,words,good⟩
  have idx := (clean.low 22 (by decide)).trans a.index
  exact doneWith (write_run e ht idx)
    (loaded_after_unpack a ht clean good words)

def stepCode := weightsCode ++ (readTrace ++ (guardCode ++ [setVar 22 (eAdd (getVar 22) (pushNat 1))]))
def traceLoop := whileDo (eLt (getVar 22) (pushNat 6)) (seqList stepCode)

theorem advance_trace (e : Env) (p : LoadedTrace cd k t F) (ht : t < 6) (fr : ScratchRow F G) :
    From e G (TraceInv cd k) (setVar 22 (eAdd (getVar 22) (pushNat 1))) := by
  obtain ⟨pins,index,weights,data⟩ := p
  have g22 := (fr.low 22 (by decide)).trans index
  have h : ∀ a, 0x600 ≤ a → val (put G 22 (t+1)) a = val F a := fun _ ha =>
    (val_upd_apart _ _ (word_length _) (.inr (by omega))).trans (fr.high _ ha)
  refine doneWith (assign e G (by decide) (t+1) ?_) ?_
  · rw [show t+1 = wadd (reg G 22) 1 by rw [g22,wadd_small (by omega)]]; rfl
  · exact ⟨t+1,ht,pins.move (fun _ hi => (other _ _ (by omega)).trans (fr.low _ (by omega))),
      same _ _ (by omega),weights.move (fun _ hi _ => h _ (by omega)) (by omega),
      data.move (fun _ hi _ => h _ (by unfold trace at hi; omega))⟩

theorem trace_run (e : Env) (hr : 11 < e.rank) (hh : HeaderOk e.ctx.calldata k) :
    Exec e (TraceInv e.ctx.calldata k) (TraceStep e.ctx.calldata k 6 6) traceLoop := by
  refine loop (fun f => wlt (reg f 22) 6) (fun _ _ => rfl) ?_ ?_
  · apply C80.start
    intro f ⟨⟨t,_,p⟩,c⟩
    rw [wlt_eq,ite01_ne_zero,p.index] at c
    let rest := guardCode ++ [setVar 22 (eAdd (getVar 22) (pushNat 1))]
    refine chain (xs := weightsCode) (y := setOff) (ys := readTrace.tail ++ rest)
      (weights_run e (by omega) c p.index p.weights) ?_
    apply C80.start
    intro g ⟨keep,weights⟩
    have q : TraceStep e.ctx.calldata k t (t+1) g :=
      ⟨p.pins.move (fun _ hi => keep.1 _ (by omega)), (keep.1 _ (by decide)).trans p.index,
        weights,p.data.move (fun _ hi _ => keep.2 _ hi)⟩
    refine chain (xs := readTrace) (y := guardCode.head (by decide))
      (ys := guardCode.tail ++ [setVar 22 (eAdd (getVar 22) (pushNat 1))])
      (read_trace e hr hh c q) ?_
    apply C80.start
    intro m r
    refine chain (xs := guardCode) (y := setVar 22 (eAdd (getVar 22) (pushNat 1))) (ys := [])
      (jl_guard e m) ?_
    exact C80.start fun _ frame => advance_trace e r c frame
  · intro f h stop
    obtain ⟨j,hj,p⟩ := h
    rw [wlt_eq,ite01_eq_zero,p.index] at stop
    have eq : j = 6 := by omega
    exact eq ▸ p

def tracesCode := [setVar 22 (pushNat 0), traceLoop, fsAbsorbCalldata 0x11 (getVar 11) (pushNat 294)]
def gammaState (cd : Bytes) (k : Nat) :=
  (traceState cd k).absorb 0x11 (cd.sliceD (traceOffset cd k) 294 0)

def BeforeGamma (cd : Bytes) (k : Nat) (F : Mem) :=
  Pins cd k F ∧ FsTranscript.read F = gammaState cd k ∧ Traces cd k 6 F ∧
    ∃ a, draws (traceState cd k) (6*49) = some a ∧ a.size = 6*49 ∧ Small a ∧ Weights a F

theorem traces_run (e : Env) (hr : 11 < e.rank) (hh : HeaderOk e.ctx.calldata k) :
    Exec e (InputsAtTrace e.ctx.calldata k) (BeforeGamma e.ctx.calldata k) (seqList tracesCode) := by
  apply C80.start
  intro f ⟨sec,seed,st⟩
  obtain ⟨⟨⟨_,_,_,_,h6,_,_,_,_,h9⟩,_⟩,_,h11,h12,_,h14,h15⟩ := sec
  have p : Pins e.ctx.calldata k f := ⟨h6,h9,h11,h12,h14,h15,seed⟩
  have fill : Filled (traceState e.ctx.calldata k) 0 f :=
    ⟨_,_,bank_start st rfl rfl⟩
  have init : TraceInv e.ctx.calldata k (put f 22 0) :=
    ⟨0,by decide,p.move (fun _ h => other _ _ (by omega)),same _ _ (by decide),
      fill.tmp _ (by decide) (by decide),fun _ h => by omega⟩
  unfold tracesCode
  refine hoare_cons (assign e f (by decide) 0 rfl) ?_
  refine hoare_cons (enter init (trace_run e hr hh)) ?_
  apply C80.start
  intro g r
  obtain ⟨a,j,b⟩ := r.weights
  have words : StateWords (traceState e.ctx.calldata k) g := by
    obtain ⟨_,_,_,_,c⟩ := b.cursor
    rcases c with ⟨_,h⟩|h <;> exact h.1
  refine hoare_weaken (fun _ h => h) (imply ?_) (fun _ h => h)
    (calldata_op e (by omega) 17 (by decide) (traceOffset e.ctx.calldata k) (getVar 11)
      (fun _ => by rw [← r.pins.offTrace];rfl) (by decide : 55+294 < 2^256) words)
  intro u ⟨keep,now⟩
  have saved (q : Nat) (lo : 0x10e0 ≤ q) (hi : q+32 ≤ memFsScratch) :
      val u q = val g q := val_congr fun _ _ _ => keep _ (.inr (by omega))
  refine ⟨r.pins.move (fun _ h => base_frame keep _ (by omega) (by omega) (by omega)),now,
    r.data.move (fun q l h => saved _ (by unfold trace at l;omega)
      (by unfold trace at h;unfold memFsScratch;omega)),a,?_,b.count,b.small,?_⟩
  · rw [collect_draws,b.draws];rfl
  · intro z hz
    obtain ⟨l,h⟩ := wt_bounds (i := z) (by have := b.count;omega)
    rw [saved _ (by unfold lam at l;omega) (by unfold memFsScratch;unfold trace at h;omega)]
    exact b.saved _ hz


def gammaTail := skipN tracesCode.length traceTail

theorem gamma_split : traceTail = seqList (tracesCode ++ [gammaTail]) := by rfl

def GammaTailRefines (ctx : CallContext) (w : World) :=
  ∀ k, HeaderOk ctx.calldata k → RangeOk ctx.calldata k →
    Triple (top ctx w) (Holds (top ctx w) (BeforeGamma ctx.calldata k))
      (RoundsOut ctx.calldata k (replay ctx.calldata k) w) (Accepts False) gammaTail

theorem rounds_of_gamma {ctx : CallContext} {w : World} (p : GammaTailRefines ctx w) :
    RoundsRefine replay ctx w := by
  apply rounds_of_trace
  intro k hh hr
  rw [gamma_split]
  exact chain (xs := tracesCode) (y := gammaTail) (ys := [])
    (traces_run (top ctx w) (by decide : 11 < 18) hh) (p k hh hr)

theorem accepts_of_gamma {ctx : CallContext} {code : ByteArray}
    (hc : pikkuFoldVerifierProg.compile = .ok code) (hcode : ctx.code = code)
    (hsel : selectorOf ctx.calldata = selReceipt ∨ selectorOf ctx.calldata = selPikkuFold)
    (s : Frame.State) (empty : s.machine.stack = []) (h : GammaTailRefines ctx s.world) :
    Accepts (∃ k, (wire ctx.calldata k).accepted) (Frame.run ⟨0,ctx,s⟩) :=
  accepts_of_rounds hc hcode hsel s empty (rounds_of_gamma h)

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.trace_run
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.traces_run
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.rounds_of_gamma
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.accepts_of_gamma
