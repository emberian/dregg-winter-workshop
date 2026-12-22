-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldSpectral
import Dreggference.Evm.PikkuFoldTranscript
import Dreggference.Evm.WpSound

/-!
## Two refinement obligations for a calldata-only PikkuFold implementation

The rounds have to compute the specified claim, dual evaluation and seed,
and initialize the cosine table. The sampler must produce the specified
packed sums given that table and seed. Neither obligation assumes that
any comparison has passed. This file discharges the comparisons and
return, including the call to function 17 and the selector dispatch.
-/

namespace Dreggference.Evm.PikkuFoldSeam
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken)
open Dreggference.Evm.ViewCall (HaltOk upd)
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

open Dreggference.Evm.ViewCall (rd rd_upd_same)

variable {ctx : CallContext} {rank hidden : Nat} {w : World} {fns : Array EvmFn}
  {R : Except Fault Frame.Exit → Prop}

structure RoundValues where
  claim : Nat × Nat
  expected : Nat × Nat
  seed : Nat
  cosine : Nat → Nat
  quad : Nat → Nat

def RoundValues.norm (r : RoundValues) : Nat → Nat
  | 0 => 0
  | n+1 => max (r.norm n) (quadMax (r.quad n))

def RoundValues.matches (r : RoundValues) (v : Nat → Nat) : Prop :=
  (v 17, v 18) = r.claim ∧ (v 19, v 20) = r.expected ∧ v 21 = r.seed

def CosTable (r : RoundValues) (F : Nat → UInt8) :=
  ∀ j, j < 512 → val F (memCosSin + 32*j) = r.cosine j

def nonceOf (cd : Bytes) (k : Nat) := (pkfHw cd k >>> 192) % 256

def RoundsOut (cd : Bytes) (k : Nat) (r : RoundValues) (w : World) (s : Frame.State) :=
  ∃ v F, r.matches v ∧ v 9 = nonceOf cd k ∧ CosTable r F ∧ Vars F v ∧ Line w F [] s

def Sampled (r : RoundValues) (w : World) (s : Frame.State) :=
  ∃ T, (∀ i, i < 32 → packedSum T i 5 = r.quad i) ∧ Line w T [] s

/-- The reference depends only on calldata and the probed rank. -/
abbrev Replay := Bytes → Nat → RoundValues

def RoundsRefine (ref : Replay) (ctx : CallContext) (w : World) : Prop :=
  ∀ k, HeaderOk ctx.calldata k → RangeOk ctx.calldata k →
    EvmHoare pikkuFoldVerifierProg.fns ctx pikkuFoldVerifierProg.fns.size 0
      (AfterRanges ctx w k) (RoundsOut ctx.calldata k (ref ctx.calldata k) w)
      (Accepts False) pkfChallengeAndRounds

def SampleRefine (ref : Replay) (ctx : CallContext) (w : World) : Prop :=
  ∀ k, HeaderOk ctx.calldata k → RangeOk ctx.calldata k →
    ∀ (F : Nat → UInt8), CosTable (ref ctx.calldata k) F →
    val F (32*32) = (ref ctx.calldata k).seed → val F (32*33) = nonceOf ctx.calldata k →
    ∀ d, EvmHoare pikkuFoldVerifierProg.fns ctx 17 d (Line w F [])
      (Sampled (ref ctx.calldata k) w) (Accepts False) pkfChalSample

private theorem norm_eq {r : RoundValues} {T : Nat → UInt8}
    (eq : ∀ i, i < 32 → packedSum T i 5 = r.quad i) (n : Nat) (hn : n ≤ 32) :
    spectralMax T n = r.norm n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [spectralMax, RoundValues.norm, ih (by omega), eq n hn]

private theorem weaken_reject {C : Prop} (o : Except Fault Frame.Exit) :
    Accepts False o → Accepts C o := accepts_mono False.elim o

private theorem flag_return (C : Prop) :
    EvmHoare fns ctx rank hidden (St w fun v => v 45 ≠ 0 → C)
      (fun _ => True) (Accepts C) (returnWords [getVar 45]) := by
  intro s ⟨v,h,F,hv,hs⟩
  have hm : prun ctx.calldata (mstore (pushNat (0xc00+32*0)) (getVar 45)) (F,[]) =
      some (upd F 0xc00 (word (v 45)),[]) := by rw [← hv 45 (by decide)]; rfl
  let G := upd F 0xc00 (word (v 45))

  have hR := accepts_haltOk C
  refine hoare_seq (prun_sound hR _ hm) ?_ s hs
  refine hoare_seq (prun_sound hR (pushNat 32) (F := G) (st := []) (σ := (G,[32])) rfl)
    (hoare_seq (prun_sound hR (pushNat 0xc00) (σ := (G,[0xc00,32])) rfl)
      (Tactics.hoare_halt fun t ht => ?_))
  rcases Wp.return_out (ctx := ctx) (hidden := hidden) ht with ⟨a,b,e⟩ | ⟨u,e,_⟩
  · rw [e]; trivial
  · rw [e]
    by_cases hz : v 45 = 0
    · apply accepts_zero
      unfold G
      rw [hz, show 32 = (word 0).length from rfl, rd_upd_same]
      decide
    · exact accepts_of _ (h hz) _

private theorem terminal_line (hR : Rejects R) (v : Nat → Nat) (F : Nat → UInt8) (hv : Vars F v) :
    EvmHoare fns ctx rank hidden (Line w F []) (fun t => terminalMatch v ∧ Line w F [] t)
      R pkfTerminalGuard := by
  let c := wz (weq (v 17) (v 19)) ||| wz (weq (v 18) (v 20))
  have run : prun ctx.calldata (eOr (eNe (getVar 17) (getVar 19)) (eNe (getVar 18) (getVar 20)))
      (F,[]) = some (F,[c]) := by
    unfold c
    rw [← hv 17 (by decide), ← hv 18 (by decide), ← hv 19 (by decide), ← hv 20 (by decide)]
    rfl
  have ok : c = 0 → terminalMatch v := by
    unfold c
    rw [Nat.or_eq_zero_iff, wz_weq, wz_weq, ite01_eq_zero, ite01_eq_zero]
    simp [terminalMatch]
  refine hoare_seq (M := Branch (Line w F []) (fun t => terminalMatch v ∧ Line w F [] t))
    (hoare_weaken (fun _ h => h) (fun _ h => branch_line (fun _ _ ht => ht)
      (fun hc _ ht => ⟨ok hc,ht⟩) h) (fun _ h => h) (prun_sound hR.halt _ run)) ?_
  exact hoare_if hR.halt (fun _ _ h k e => ⟨h.1,line_stable w F [] _ _ h.2 k e⟩)
    (returnFalse_spec hR F) (Tactics.hoare_skip (fun _ h => h))

private theorem cos_update {r : RoundValues} {F : Nat → UInt8} (hc : CosTable r F)
    (i : Nat) (hi : i < 48) (x : Nat) : CosTable r (upd F (32*i) (word x)) := by
  intro j hj
  rw [val_upd_apart _ _ (word_length _) (.inr (by rw [show memCosSin = 0xd500 by decide]; omega))]
  exact hc j hj

private theorem spectral_return {ref : Replay} (hs : SampleRefine ref ctx w)
    {k : Nat} (hh : HeaderOk ctx.calldata k) (hr : RangeOk ctx.calldata k)
    (v : Nat → Nat) (F : Nat → UInt8) (hv : Vars F v) (hc : CosTable (ref ctx.calldata k) F)
    (hseed : v 21 = (ref ctx.calldata k).seed) (hnonce : v 9 = nonceOf ctx.calldata k)
    {C : Prop} (good : (ref ctx.calldata k).norm 32 ≤ pkfOp18MaxSq → C) :
    EvmHoare pikkuFoldVerifierProg.fns ctx pikkuFoldVerifierProg.fns.size 0
      (Line w F []) (fun _ => True) (Accepts C) pkfSpectralReturn := by
  have hR := accepts_haltOk C
  let G := upd F (32*32) (word (v 21))
  let H := upd G (32*33) (word (v 9))
  have vg := hv.set (i := 32) (by decide) (hv.lt (i := 21) (by decide))
  have h1 : prun ctx.calldata (setVar 32 (getVar 21)) (F,[]) = some (G,[]) := by
    unfold G; rw [← hv 21 (by decide)]; rfl
  have h2 : prun ctx.calldata (setVar 33 (getVar 9)) (G,[]) = some (H,[]) := by
    have h9 : val G (32*9) = v 9 := vg 9 (by decide)
    unfold H; rw [← h9]; rfl
  have cs : CosTable (ref ctx.calldata k) H :=
    cos_update (cos_update hc 32 (by decide) _) 33 (by decide) _
  have seed : val H (32*32) = (ref ctx.calldata k).seed := by
    unfold H
    rw [val_upd_apart _ _ (word_length _) (.inl (by decide))]
    exact (vg 32 (by decide)).trans hseed
  have nonce : val H (32*33) = nonceOf ctx.calldata k :=
    (val_word G _ (hv.lt (by decide))).trans hnonce
  refine hoare_seq (prun_sound hR _ h1) (hoare_seq (prun_sound hR _ h2) ?_)
  refine hoare_seq (M := St w fun z => z 45 ≠ 0 → C) ?_ (flag_return C)
  refine hoare_weaken (fun _ h => h) (fun t ⟨M,⟨z,hz,vm⟩,l⟩ => ⟨z,hz,M,vm,l⟩)
    (fun _ h => h) (hoare_callFn_ex (idx := 17) (fn := pkfFnChalOp18)
      (Pg := fun M => ∃ z : Nat → Nat, (z 45 ≠ 0 → C) ∧ Vars M z) hR (by decide) rfl ?_)
  intro d
  refine hoare_seq (hoare_weaken (fun _ h => h) (fun _ h => h) weaken_reject
    (hs k hh hr H cs seed nonce d)) ?_
  intro t ⟨T,eq,l⟩
  refine hoare_weaken (fun _ h => h) ?_ (fun _ h => h)
    (spectral_scan (rejects_accepts C) T) t l
  intro u ⟨z,hz,M,vm,lu⟩
  exact ⟨M,⟨z,fun hn => good ((norm_eq eq 32 (by decide)) ▸ hz hn),vm⟩,lu⟩

private instance (x j : Nat) : Decidable (canonical4 x j) := by
  unfold canonical4
  infer_instance

def decodeTail (ref : Replay) (cd : Bytes) (k : Nat) : PkfkTail :=
  let r := ref cd k
  { cmFreshCanonical := (List.range (32*k)).all fun i =>
      let a := cmStart cd + 49*i
      decide (canonical4 (window cd a 0) 0 ∧ canonical4 (window cd a 1) 1)
    jlNormSq := jlNormSq cd k
    sumcheckMatches := decide (r.claim = r.expected)
    chalOpNormSq := r.norm 32 }

theorem decode_accepts {ref : Replay} {cd : Bytes} {k : Nat}
    (hh : HeaderOk cd k) (hr : RangeOk cd k)
    (he : (ref cd k).claim = (ref cd k).expected) (hb : (ref cd k).norm 32 ≤ pkfOp18MaxSq) :
    (pkfDecode cd k (decodeTail ref cd k)).accepted := by
  refine (accepted_iff _).mpr ⟨headerOk_accepted hh _, ?_, ?_, decide_eq_true he, hb⟩
  · change (decodeTail ref cd k).cmFreshCanonical = true
    simp only [decodeTail,List.all_eq_true,List.mem_range,decide_eq_true_eq]
    exact hr.1
  · change jlNormSq cd k ≤ 544 * bswap64 ((pkfHw cd k >>> 96) % 2^64) *
      bswap64 ((pkfHw cd k >>> 96) % 2^64)
    have eq : bFreshOf cd k = bswap64 ((pkfHw cd k >>> 96) % 2^64) := by
      rw [bFreshOf,bsw_eq, show pkfMask64 = 2^64-1 by decide,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_mod]
    rw [← eq]
    exact hr.2

/-- This composition theorem is conditional. It isolates the two missing
    program refinements from all three comparisons and the real return. -/
theorem pkf_true_accepts_of_refinements {ref : Replay} {code : ByteArray}
    (hComp : pikkuFoldVerifierProg.compile = .ok code) (hCode : ctx.code = code)
    (hsel : selectorOf ctx.calldata = selReceipt ∨ selectorOf ctx.calldata = selPikkuFold)
    (s : Frame.State) (hEmpty : s.machine.stack = [])
    (rounds : RoundsRefine ref ctx s.world) (sample : SampleRefine ref ctx s.world) :
    Accepts (∃ k, (pkfDecode ctx.calldata k (decodeTail ref ctx.calldata k)).accepted)
      (Frame.run ⟨0,ctx,s⟩) := by
  let C := ∃ k, (pkfDecode ctx.calldata k (decodeTail ref ctx.calldata k)).accepted
  refine receipt_run_reachable hComp hCode hsel s hEmpty ?_
  intro k hh hr
  refine hoare_seq (hoare_weaken (fun _ h => h) (fun _ h => h) weaken_reject
    (rounds k hh hr)) ?_
  intro t ⟨v,F,⟨claim,expected,seed⟩,nonce,table,hv,ht⟩
  refine hoare_seq (terminal_line (w := s.world) (rejects_accepts C) v F hv) ?_ t ht
  apply hoare_assume
  intro eq
  have same : (ref ctx.calldata k).claim = (ref ctx.calldata k).expected := by
    rw [← claim, ← expected,eq.1,eq.2]
  exact spectral_return sample hh hr v F hv table seed nonce
    (fun bound => ⟨k,decode_accepts hh hr same bound⟩)

end Dreggference.Evm.PikkuFoldSeam

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.spectral_return
  Dreggference.Evm.PikkuFoldSeam.terminal_line
  Dreggference.Evm.PikkuFoldSeam.flag_return
  Dreggference.Evm.PikkuFoldSeam.decode_accepts
  Dreggference.Evm.PikkuFoldSeam.pkf_true_accepts_of_refinements
