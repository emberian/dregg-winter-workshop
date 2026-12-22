-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldInitialTags

/-! All ten initial tag operations, retaining the actual descriptor, rank and bound from the header. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


def tags5 (cd : Bytes) (k : Nat) :=
  let s := FsTranscript.initial.absorb 1 (descriptor cd k)
  let s := s.absorb 2 (cd.sliceD (pkfBase cd) 32 0)
  let s := s.absorb 3 (leBytes 4 0)
  let s := s.absorb 4 (word (zeroDigest k).toNat)
  s.absorb 5 (word pkfZeroUAccDig.toNat)

def tags9 (cd : Bytes) (k : Nat) :=
  let s := (tags5 cd k).absorb 6 (List.replicate (pkfVr cd k * 49) 0)
  let s := s.absorb 7 (leBytes 8 0)
  let s := s.absorb 8 (cd.sliceD (pkfHdr cd k+20) 32 0)
  s.absorb 9 (leBytes 8 (bFreshOf cd k))

def t2 := fsAbsorbWord32 2 (eCalldataLoad (getVar 3))
def t4 := fsAbsorbWord32 4 (getVar 22)
def t5 := fsAbsorbWord32 5 (pushWord pkfZeroUAccDig)
def t8 := fsAbsorbWord32 8 (getVar 26)
def t10 := fsAbsorbWord32 10 (getVar 2)

def early := firstTag ++ (t2 :: (zerosOp 3 4 ++ [chooseDigest,t4,t5]))
def late := zeroR ++ (zerosOp 7 8 ++ (t8 :: (freshTag ++ [t10])))

theorem early_run (e : Env) (hr : 6 < e.rank) (k : Nat) :
    Exec e (PreparedState e.ctx.calldata k FsTranscript.initial)
      (PreparedState e.ctx.calldata k (tags5 e.ctx.calldata k)) (seqList early) := by
  let cd := e.ctx.calldata
  let s1 := FsTranscript.initial.absorb 1 (descriptor cd k)
  let s2 := s1.absorb 2 (cd.sliceD (pkfBase cd) 32 0)
  let s3 := s2.absorb 3 (leBytes 4 0)
  let s4 := s3.absorb 4 (word (zeroDigest k).toNat)
  have two : Exec e (PreparedState cd k s1) (PreparedState cd k s2) t2 := by
    have op := absorb_word e hr s1 k 2 (by decide) (cdw cd (pkfBase cd))
      (eCalldataLoad (getVar 3)) (fun f h => by
        rw [← show reg f 3 = pkfBase cd from h.1.1.2.2.1]; rfl)
    rw [read_word] at op
    exact op
  have four : Exec e (fun f => PreparedState cd k s3 f ∧ reg f 22 = (zeroDigest k).toNat)
      (PreparedState cd k s4) t4 := by
    apply C80.start
    intro f ⟨p,x⟩
    exact hoare_weaken (fun _ h => h) (imply fun _ h => p.after h) (fun _ h => h)
      (word_op e hr 4 (by decide) _ (getVar 22) (by rw [← x]; rfl) p.2)
  unfold early
  refine chain (xs := firstTag) (y := t2) (first_tag e hr _ _) ?_
  refine hoare_seq two ?_
  refine chain (xs := zerosOp 3 4) (y := chooseDigest) (ys := [t4,t5])
    (zeros_run e hr s2 k 3 4 (by decide) (by decide)) ?_
  exact hoare_seq (choose_digest e) (hoare_seq four
    (absorb_word e hr s4 k 5 (by decide) _ _ (fun _ _ => push_const _ _ _)))

theorem late_run (e : Env) (hr : 6 < e.rank) (k : Nat) (h : pkfVr e.ctx.calldata k ≤ 20) :
    Exec e (PreparedState e.ctx.calldata k (tags5 e.ctx.calldata k))
      (fun f => Sections e.ctx.calldata k (reg f) ∧ FsTranscript.read f = initialAbsorbs e.ctx.calldata k)
      (seqList late) := by
  let cd := e.ctx.calldata
  let s6 := (tags5 cd k).absorb 6 (List.replicate (pkfVr cd k * 49) 0)
  let s7 := s6.absorb 7 (leBytes 8 0)
  let s8 := s7.absorb 8 (cd.sliceD (pkfHdr cd k+20) 32 0)
  have eight : Exec e (PreparedState cd k s7) (PreparedState cd k s8) t8 := by
    have op := absorb_word e hr s7 k 8 (by decide) (cdw cd (pkfHdr cd k+20))
      (getVar 26) (fun f p => by rw [← p.1.2]; rfl)
    rw [read_word] at op
    exact op
  unfold late
  refine chain (xs := zeroR) (y := mstore (pushNat payload) (pushNat 0))
    (ys := setArgs 7 (pushNat 8) ++ t8 :: (freshTag ++ [t10]))
    (zero_r_run e hr _ _ h) ?_
  refine chain (xs := zerosOp 7 8) (y := t8) (ys := freshTag ++ [t10])
    (zeros_run e hr s6 k 7 8 (by decide) (by decide)) ?_
  refine hoare_seq eight ?_
  refine chain (xs := freshTag) (y := t10) (ys := []) (fresh_tag e hr s8 k) ?_
  apply C80.start
  intro f p
  have eq : reg f 2 = cdw cd 36 := p.1.1.1.2.1
  refine hoare_weaken (fun _ l => l) (imply ?_) (fun _ l => l)
    (word_op e hr 10 (by decide) (cdw cd 36) (getVar 2) (by rw [← eq]; rfl) p.2)
  intro g q
  refine ⟨(base_frame q.1).sections p.1,?_⟩
  rw [q.2,read_word]
  rfl

def initCode := setupCode ++ (early ++ late)

theorem initial_run (e : Env) (hr : 6 < e.rank) (k : Nat) (h : pkfVr e.ctx.calldata k ≤ 20) :
    Exec e (Sections e.ctx.calldata k ∘ reg)
      (fun f => Sections e.ctx.calldata k (reg f) ∧ FsTranscript.read f = initialAbsorbs e.ctx.calldata k)
      (seqList initCode) := by
  have first : Exec e (Sections e.ctx.calldata k ∘ reg)
      (PreparedState e.ctx.calldata k FsTranscript.initial) (seqList setupCode) :=
    C80.start (fun _ p => setup_run e p)
  refine chain (xs := setupCode) (y := early.head (by decide))
    (ys := early.tail ++ late) first ?_
  exact chain (xs := early) (y := late.head (by decide)) (ys := late.tail)
    (early_run e hr k) (late_run e hr k h)

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.early_run
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.late_run
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.initial_run
