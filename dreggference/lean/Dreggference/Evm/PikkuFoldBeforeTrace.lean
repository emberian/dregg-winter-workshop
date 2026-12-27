-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldInitialAbsorbs
import Dreggference.Evm.PikkuFoldStreamK8
import Dreggference.Evm.PikkuFoldItems

/-! The executed suffix starts after tag 0x10, with the first transcript state, seed and all header offsets fixed. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


variable {k : Nat} {F : Mem} {e : Env}

def traceState (cd : Bytes) (k : Nat) :=
  (initialAbsorbs cd k).absorb 0x10 (cd.sliceD (jlOffset cd k) 2176 0)
def tt (cd : Bytes) (k : Nat) := domainSeed (initialAbsorbs cd k) "ttrp-seed"

def InputsAtTrace (cd : Bytes) (k : Nat) (F : Mem) :=
  Sections cd k (reg F) ∧ reg F 16 = tt cd k ∧ FsTranscript.read F = traceState cd k

def firstSqueeze := [
  fsSqueeze32 "ttrp-seed",setVar 16 (getVar 47),fsAbsorbCalldata 0x10 (getVar 13) (pushNat 2176)]

def Base' (v : Nat → Nat) (F : Mem) :=
  ∀ i, (i ≤ 15 ∨ i = 24 ∨ i = 26) → reg F i = v i

theorem sections_reg {v : Nat → Nat} {cd : Bytes} (b : Base' v F) (sec : Sections cd k v) :
    Sections cd k (reg F) := by
  unfold Sections Inputs HK
  rw [b 1 (by decide),
      b 2 (by decide),
      b 3 (by decide),
      b 5 (by decide),
      b 6 (by decide),
      b 7 (by decide),
      b 8 (by decide),
      b 9 (by decide),
      b 10 (by decide),
      b 11 (by decide),
      b 12 (by decide),
      b 13 (by decide),
      b 14 (by decide),
      b 15 (by decide),
      b 24 (by decide),
      b 26 (by decide)]
  exact sec

theorem squeeze_run (e : Env) (hr : 6 < e.rank) (k : Nat) :
    Exec e (fun f => Sections e.ctx.calldata k (reg f) ∧
      FsTranscript.read f = initialAbsorbs e.ctx.calldata k)
      (InputsAtTrace e.ctx.calldata k) (seqList firstSqueeze) := by
  let cd := e.ctx.calldata
  let s := initialAbsorbs cd k
  apply C80.start
  intro f ⟨p,h⟩
  have st : StateWords s f := ⟨congrArg FsTranscript.lo h,congrArg FsTranscript.hi h⟩
  have c : val f ctr = 0 := congrArg FsTranscript.counter h
  unfold firstSqueeze
  refine hoare_cons (domain_run e (by omega) (d := "ttrp-seed") (.inl rfl) st c) ?_
  apply C80.start
  intro g ⟨keep,gs,_,seed⟩
  have pg : Sections cd k (reg g) :=
    Base.sections (F := f) (G := g) (fun _ hi _ _ => keep.low _ (by omega)) p
  let G := put g 16 (tt cd k)
  have pg' : Sections cd k (reg G) := sections_reg (v := reg g) (F := G)
    (fun i hi => other _ _ (by omega)) pg
  have state : StateWords s G :=
    ⟨((sameState_put _ _ _ (by decide : 16 < 48)).read _ (by decide)).trans gs.1,
     ((sameState_put _ _ _ (by decide : 16 < 48)).read _ (by decide)).trans gs.2⟩
  have j : reg G 13 = jlOffset cd k := pg'.2.2.2.2.1
  have h16 : reg G 16 = tt cd k := same _ _ (U256.toNat_lt _)
  refine hoare_cons (assign e g (by decide) (tt cd k) ?_) ?_
  · change _ = some (g,[domainSeed s "ttrp-seed"])
    rw [← seed]; rfl
  refine hoare_weaken (fun _ x => x) (imply ?_) (fun _ x => x)
    (calldata_op e hr 16 (by decide) (jlOffset cd k) (getVar 13)
       (fun _ => by rw [← j]; rfl) (by decide : 55+2176 < 2^256) state)
  intro u out
  exact ⟨(base_frame out.1).sections pg',
    (base_frame out.1 _ (by decide) (by decide) (by decide)).trans h16,out.2⟩

def skipN : Nat → EvmStmt → EvmStmt
  | n+1, .seq _ rest => skipN n rest
  | _, stmt => stmt

def beforeTrace := initCode ++ firstSqueeze
def traceTail := skipN beforeTrace.length pkfChallengeAndRounds

theorem trace_split : pkfChallengeAndRounds = seqList (beforeTrace ++ [traceTail]) := by rfl

theorem before_trace (e : Env) (hr : 6 < e.rank) (k : Nat) (hh : HeaderOk e.ctx.calldata k) :
    Exec e (Sections e.ctx.calldata k ∘ reg)
      (InputsAtTrace e.ctx.calldata k) (seqList beforeTrace) :=
  chain (xs := initCode) (y := fsSqueeze32 "ttrp-seed") (ys := firstSqueeze.tail)
    (initial_run e hr k hh.1.2.2.1.2.2.2.2.2.1) (squeeze_run e hr k)

def top (ctx : CallContext) (w : World) : Env :=
  ⟨ctx,w,0,pikkuFoldVerifierProg.fns.size⟩

/-- Read the registers validated by the range checks in the transcript's memory view. -/
theorem sections_hold {ctx : CallContext} {w : World} (u : Frame.State)
    (h : St w (Sections ctx.calldata k) u) :
    Holds (top ctx w) (Sections ctx.calldata k ∘ reg) u := by
  obtain ⟨v,sec,F,vars,l⟩ := h
  have b : Base' v F := fun i hi => vars i (by omega)
  exact ⟨F,sections_reg b sec,l⟩

def TraceTailRefines (ctx : CallContext) (w : World) :=
  ∀ k, HeaderOk ctx.calldata k → RangeOk ctx.calldata k →
    Triple (top ctx w) (Holds (top ctx w) (InputsAtTrace ctx.calldata k))
      (RoundsOut ctx.calldata k (replay ctx.calldata k) w) (Accepts False) traceTail

theorem rounds_of_trace {ctx : CallContext} {w : World} (p : TraceTailRefines ctx w) :
    RoundsRefine replay ctx w := by
  intro k hh hr
  let e := top ctx w
  have rank : 6 < e.rank := by change 6 < pikkuFoldVerifierProg.fns.size; decide
  rw [trace_split]
  refine hoare_weaken ?_ (fun _ h => h) (fun _ h => h)
    (chain (xs := beforeTrace) (y := traceTail) (ys := [])
      (before_trace e rank k hh) (p k hh hr))
  exact fun u h => sections_hold (ctx := ctx) u h.1

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.trace_split
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.before_trace
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.rounds_of_trace
