-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldRingLoop

/-! Unconditional compiled-code result at entry to function 13. The reached memory is produced by execution of the actual prefix, including both guard families. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


variable {ctx : CallContext} {w : World} {k : Nat}

def throughRing : List EvmStmt :=
  beforeTrace ++ (tracesCode ++ (gammaCode ++ (scCode ++ (sealCode ++ (accCode ++ ringCode)))))

theorem full_split : pkfChallengeAndRounds = seqList (throughRing ++ [crtTail]) := by rfl

theorem through_ring (h : HeaderOk ctx.calldata k) :
    Triple (top ctx w) (AfterRanges ctx w k) (Holds (top ctx w) (Precompute ctx.calldata k))
      (Accepts False) (seqList throughRing) := by
  let e := top ctx w
  have hr : 11 < e.rank := by change 11 < pikkuFoldVerifierProg.fns.size;decide
  have first : Triple e (AfterRanges ctx w k) (Holds e (InputsAtTrace ctx.calldata k))
      (Accepts False) (seqList beforeTrace) := by
    refine hoare_weaken ?_ (fun _ p => p) (fun _ p => p) (before_trace e (by omega) k h)
    intro u q
    obtain ⟨⟨v,sec,F,hv,l⟩,_⟩ := q
    exact ⟨F,sections_reg (F := F) (v := v) (fun i hi => hv i (by omega)) sec,l⟩
  let rest := accCode ++ ringCode
  let sealedProgram := sealCode ++ rest
  let scProgram := scCode ++ sealedProgram
  let gammaProgram := gammaCode ++ scProgram
  refine chain (xs := beforeTrace) (y := setVar 22 (pushNat 0))
    (ys := tracesCode.tail ++ gammaProgram) first ?_
  refine chain (xs := tracesCode) (y := setVar 17 (pushNat 0))
    (ys := gammaCode.tail ++ scProgram) (traces_run e hr h) ?_
  refine chain (xs := gammaCode) (y := setVar 22 (pushNat 0))
    (ys := scCode.tail ++ sealedProgram) (gamma_run e (by omega)) ?_
  refine chain (xs := scCode) (y := fsAbsorbCalldata 0x30 (getVar 14) (pushNat 3136))
    (ys := sealCode.tail ++ rest) (sc_run e hr h) ?_
  refine chain (xs := sealCode) (y := setVar 22 (pushNat 0))
    (ys := accCode.tail ++ ringCode) (seal_run e (by omega) h) ?_
  refine chain (xs := accCode) (y := setVar 22 (pushNat ringBase))
    (ys := ringCode.tail) (acc_run e h) ?_
  exact hoare_weaken (imply fun _ q => q.1) (fun _ q => q) (fun _ q => q) (ring_run e hr h)

/-- The existential is tied to the same program and world, with both the
    authenticated header and the actual continuing range state. -/
def Reached (ctx : CallContext) (w : World) (k : Nat) (u : Frame.State) : Prop :=
  HeaderOk ctx.calldata k ∧ RangeOk ctx.calldata k ∧
  (∃ t, AfterRanges ctx w k t ∧
    evalStmt pikkuFoldVerifierProg.fns ctx pikkuFoldVerifierProg.fns.size
      (seqList throughRing) 0 t = .cont u) ∧
  ∃ F, Line w F [] u ∧ Precompute ctx.calldata k F ∧
    claim F = (replay ctx.calldata k).claim ∧
    reg F 21 = (replay ctx.calldata k).seed ∧ reg F 9 = nonceOf ctx.calldata k

theorem prefix_reached (hh : HeaderOk ctx.calldata k) (r : RangeOk ctx.calldata k) :
    Triple (top ctx w) (AfterRanges ctx w k) (Reached ctx w k)
      (Accepts False) (seqList throughRing) := by
  intro t h
  have q := through_ring hh t h
  dsimp only [top] at q ⊢
  cases eq : evalStmt pikkuFoldVerifierProg.fns ctx pikkuFoldVerifierProg.fns.size
      (seqList throughRing) 0 t with
  | halt o => simp only [eq] at q;exact q
  | cont u =>
    simp only [eq] at q
    obtain ⟨F,pre,l⟩ := q
    obtain ⟨a,b,st,p⟩ := pre.1
    exact ⟨hh,r,⟨t,h,eq⟩,F,l,pre,p.claim_eq rfl,p.seed_eq,p.data.pins.nonce⟩

private theorem split_run {e : Env} (xs : List EvmStmt) (y : EvmStmt)
    {A B C : Frame.State → Prop} {R : Except Fault Frame.Exit → Prop}
    (first : Triple e A B R (seqList xs)) (last : Triple e B C R y) :
    Triple e A C R (seqList (xs ++ [y])) := by
  have eq (l : List EvmStmt) (u : Frame.State) :
      evalStmt pikkuFoldVerifierProg.fns e.ctx e.rank (seqList (l ++ [y])) e.d u =
      evalStmt pikkuFoldVerifierProg.fns e.ctx e.rank (.seq (seqList l) y) e.d u := by
    induction l generalizing u with
    | nil => simp only [List.nil_append,seqList,evalStmt]
    | cons a l ih =>
      cases l with
      | nil => rfl
      | cons b l =>
        simp only [List.cons_append,seqList,evalStmt] at ih ⊢
        cases h : evalStmt pikkuFoldVerifierProg.fns e.ctx e.rank a e.d u with
        | cont v => exact ih v
        | halt o => rfl
  intro u p
  rw [eq]
  exact hoare_seq first last u p

/-- Every nonzero return reaches the transform phase with the reference
    claim and challenge seed and all 256 fresh ring coefficients. -/
theorem pkf_true_reached {code : ByteArray}
    (hc : pikkuFoldVerifierProg.compile = .ok code) (hcode : ctx.code = code)
    (hsel : selectorOf ctx.calldata = selReceipt ∨ selectorOf ctx.calldata = selPikkuFold)
    (s : Frame.State) (empty : s.machine.stack = []) :
    Accepts (∃ k u, Reached ctx s.world k u) (Frame.run ⟨0,ctx,s⟩) := by
  refine receipt_run_reachable hc hcode hsel s empty ?_
  intro j hh hr
  let post := ∃ k u, Reached ctx s.world k u
  have first : Triple (top ctx s.world) (AfterRanges ctx s.world j) (fun _ => post)
      (Accepts post) (seqList throughRing) :=
    hoare_weaken (fun _ q => q) (fun u q => ⟨j,u,q⟩) (accepts_mono False.elim)
      (prefix_reached hh hr)
  have any (stmt : EvmStmt) : Triple (top ctx s.world) (fun _ => post) (fun _ => post)
      (Accepts post) stmt := by
    intro u p
    dsimp only [top]
    cases evalStmt pikkuFoldVerifierProg.fns ctx pikkuFoldVerifierProg.fns.size stmt 0 u with
    | cont _ => exact p
    | halt o => exact accepts_of _ p o
  rw [pkfTranscriptAndFinal,full_split]
  exact hoare_seq (split_run throughRing crtTail first (any _))
    (hoare_weaken (fun _ p => p) (fun _ _ => trivial) (fun _ h => h) (any _))

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.full_split
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.through_ring
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.prefix_reached
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.pkf_true_reached
