-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldScLoop

/-! Seal the round transcript with both terminal rings. The claim and C80 seed now agree with the reference. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


variable {cd : Bytes} {k : Nat} {F G : Mem} {w g : Vec} {st : RoundState}

def sealCode := [
  fsAbsorbCalldata 0x30 (getVar 14) (pushNat 3136),
  fsSqueeze32 "pikkufold-chal-c80",setVar 21 (getVar 47)]

structure Sealed (cd : Bytes) (k : Nat) (w g : Vec) (st : RoundState) (F : Mem) : Prop where
  data : Tables cd k w g st.2.2 F
  size : st.2.2.size = pkfVr cd k
  path : states cd k g (pkfVr cd k) = some st
  acc : claim F = packK st.2.1
  seed : reg F 21 = (finishRound cd k w g st).seed

def ReadyTerminal (cd : Bytes) (k : Nat) (F : Mem) :=
  ∃ w g st, Sealed cd k w g st F

theorem Sealed.ref (p : Sealed cd k w g st F) :
    rounds cd k = some (finishRound cd k w g st) :=
  rounds_closed p.data.hw p.data.hg p.path

theorem Sealed.claim_eq (p : Sealed cd k w g st F) (q : claim G = claim F) :
    claim G = (replay cd k).claim := by
  rw [q,p.acc]
  simp only [replay,p.ref,Option.getD_some]
  rfl

theorem Sealed.seed_eq (p : Sealed cd k w g st F) :
    reg F 21 = (replay cd k).seed := by
  rw [p.seed]
  simp only [replay,p.ref,Option.getD_some]

theorem Sealed.expected_eq (p : Sealed cd k w g st F) :
    packK (expected cd (jlOffset cd k+2176) (tt cd k) st.2.2 w g) = (replay cd k).expected := by
  simp only [replay,p.ref,Option.getD_some]
  rfl

theorem seal_run (e : Env) (hr : 6 < e.rank) (hh : HeaderOk e.ctx.calldata k) :
    Exec e (FinalClaim e.ctx.calldata k) (ReadyTerminal e.ctx.calldata k) (seqList sealCode) := by
  let cd := e.ctx.calldata
  apply C80.start
  intro f ⟨w,g,st,p⟩
  have hn : st.2.2.size ≤ 20 := by rw [p.size]; exact hh.1.2.2.1.2.2.2.2.2.1
  unfold sealCode
  refine hoare_cons (calldata_op e hr 48 (by decide) (jlOffset cd k+2176)
    (getVar 14) (fun _ => by rw [← p.data.pins.offU]; rfl)
    (by decide : 55+3136 < 2^256) p.duplex) ?_
  apply C80.start
  intro a ⟨fa,read⟩
  let z := sealedState cd k st.1
  change FsTranscript.read a = z at read
  have state : StateWords z a := ⟨congrArg FsTranscript.lo read,congrArg FsTranscript.hi read⟩
  have ctr0 : val a ctr = 0 := congrArg FsTranscript.counter read
  refine hoare_cons (domain_run e (by omega) (d := "pikkufold-chal-c80") (.inr rfl) state ctr0) ?_
  apply C80.start
  intro b ⟨ab,_,_,seed⟩
  let y := domainSeed z "pikkufold-chal-c80"
  let C := put b 21 y
  have ylt : y < 2^256 := U256.toNat_lt _
  have h1 : Held st.2.2.size f a := Held.ofFrame _ hn fa
  have h2 : Held st.2.2.size a b :=
    ⟨fun _ hi => ab.low _ (by omega),fun _ lo _ _ => ab.read (.inr (.inr (by unfold lam at lo;omega)))⟩
  have h3 : Held st.2.2.size b C :=
    ⟨fun _ hi => other _ _ (by omega),fun _ lo _ _ => other _ _ (by unfold lam at lo;omega)⟩
  refine doneWith (assign e b (by decide) y ?_) ?_
  · change _ = some (b,[domainSeed z "pikkufold-chal-c80"])
    rw [← seed];rfl
  · refine ⟨w,g,st,((p.data.move h1).move h2).move h3,p.size,p.path,?_,same _ _ ylt⟩
    unfold claim
    rw [other _ _ (by decide : 17 ≠ 21),other _ _ (by decide : 18 ≠ 21),
      ab.low _ (by decide),ab.low _ (by decide),
      base_frame fa 17 (by decide) (by decide) (by decide),
      base_frame fa 18 (by decide) (by decide) (by decide)]
    exact p.acc

def terminalTail := skipN sealCode.length afterSc
theorem terminal_split : afterSc = seqList (sealCode ++ [terminalTail]) := by rfl

def TerminalRefines (ctx : CallContext) (w : World) :=
  ∀ k, HeaderOk ctx.calldata k → RangeOk ctx.calldata k →
    Triple (top ctx w) (Holds (top ctx w) (ReadyTerminal ctx.calldata k))
      (RoundsOut ctx.calldata k (replay ctx.calldata k) w) (Accepts False) terminalTail

theorem rounds_of_terminal {ctx : CallContext} {w : World} (h : TerminalRefines ctx w) :
    RoundsRefine replay ctx w := by
  apply rounds_of_sc
  intro k hh hr
  rw [after_sc_split,terminal_split]
  refine chain (xs := scCode) (y := _) (ys := [])
    (sc_run (top ctx w) (by decide : 11 < 18) hh) ?_
  exact chain (xs := sealCode) (y := terminalTail) (ys := [])
    (seal_run (top ctx w) (by decide : 6 < 18) hh) (h k hh hr)

theorem accepts_of_terminal {ctx : CallContext} {code : ByteArray}
    (hc : pikkuFoldVerifierProg.compile = .ok code) (hcode : ctx.code = code)
    (hsel : selectorOf ctx.calldata = selReceipt ∨ selectorOf ctx.calldata = selPikkuFold)
    (s : Frame.State) (empty : s.machine.stack = []) (h : TerminalRefines ctx s.world) :
    Accepts (∃ k, (wire ctx.calldata k).accepted) (Frame.run ⟨0,ctx,s⟩) :=
  accepts_of_rounds hc hcode hsel s empty (rounds_of_terminal h)

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.rounds_of_terminal
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.accepts_of_terminal
