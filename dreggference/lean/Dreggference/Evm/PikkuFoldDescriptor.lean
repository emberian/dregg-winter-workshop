-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldInitialState

/-! The first absorb reads the exact descriptor, including eight little-endian bound bytes. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


open Dreggference.Evm.P3OrdinaryRun (rd_split rd_congr)

variable {F G : Mem} {i k : Nat} {cd : Bytes} {s : FsTranscript}
def fixed8 (cd : Bytes) (k : Nat) : Bytes :=
  [1,UInt8.ofNat (pkfPm cd k),UInt8.ofNat (pkfVr cd k),UInt8.ofNat k,17,6,64,0]

def Part (F : Mem) (bs : Bytes) (G : Mem) :=
  SamePayload F G ∧ rd G payload bs.length = bs

theorem part_byte {bs : Bytes} (h : Part F bs G) (x : UInt8) :
    Part F (bs ++ [x]) (byte G (payload+bs.length) x) := by
  refine ⟨h.1.write _ (by unfold payload; omega),?_⟩
  rw [List.length_append,rd_split,byte,rd_upd_apart _ _ _ _ _ (.inl (by omega)),h.2,
    rd_upd_same]

private def letters := [
  mstore8 (pushNat payload) (pushNat 1),
  mstore8 (pushNat (payload+1)) (getVar 5),
  mstore8 (pushNat (payload+2)) (getVar 6),
  mstore8 (pushNat (payload+3)) (getVar 7),
  mstore8 (pushNat (payload+4)) (pushNat 17),
  mstore8 (pushNat (payload+5)) (pushNat 6),
  mstore8 (pushNat (payload+6)) (pushNat 64),
  mstore8 (pushNat (payload+7)) (pushNat 0)]

theorem first8 (e : Env) (h : Sections cd k (reg F)) :
    From e F (Part F (fixed8 cd k)) (seqList letters) := by
  have p : Part F [] F := ⟨SamePayload.refl _,rfl⟩
  have p1 := part_byte p 1
  have p2 := part_byte p1 (UInt8.ofNat (pkfPm cd k))
  have p3 := part_byte p2 (UInt8.ofNat (pkfVr cd k))
  have p4 := part_byte p3 (UInt8.ofNat k)
  have p5 := part_byte p4 17
  have p6 := part_byte p5 6
  have p7 := part_byte p6 64
  have p8 := part_byte p7 0
  have f (b : Bytes) (A : Mem) (u : Part F b A) (j : Nat) (hj : j < 32)
      (x : Nat) (hx : reg F j = x) (code : EvmStmt)
      (run : prun e.ctx.calldata code (A,[]) =
          some (byte A (payload+b.length) (UInt8.ofNat (reg A j)),[])) :
      Step e A (byte A (payload+b.length) (UInt8.ofNat x)) code := by
    rw [u.1.low _ hj,hx] at run
    exact exactStep run
  have q := h.1.1
  unfold letters
  refine hoare_cons (exactStep (G := byte F payload 1) rfl) ?_
  refine hoare_cons (f _ _ p1 5 (by decide) _ q.2.2.2.1 _ rfl) ?_
  refine hoare_cons (f _ _ p2 6 (by decide) _ q.2.2.2.2.1 _ rfl) ?_
  refine hoare_cons (f _ _ p3 7 (by decide) _ q.2.2.2.2.2.1 _ rfl) ?_
  have addConst {b : Bytes} {A : Mem} (_u : Part F b A) (x : UInt8) {code : EvmStmt}
      (run : prun e.ctx.calldata code (A,[]) = some (byte A (payload+b.length) x,[])) :
      Step e A (byte A (payload+b.length) x) code := exactStep run
  refine hoare_cons (addConst p4 17 rfl) ?_
  refine hoare_cons (addConst p5 6 rfl) ?_
  refine hoare_cons (addConst p6 64 rfl) ?_
  exact doneWith (addConst p7 0 rfl) p8

private def Writing (F : Mem) (cd : Bytes) (k : Nat) (G : Mem) :=
  ∃ n, n ≤ 8 ∧ reg G 36 = n ∧
    Part F (fixed8 cd k ++ leBytes n (pkfExpectedBFreshMax (pkfVr cd k))) G

private def putLoop := whileDo (eLt (getVar 36) (pushNat 8)) (seqList [
  mstore8 (eAdd (pushNat (payload+8)) (getVar 36))
    (eAnd (eShr (getVar 24) (eShl (getVar 36) (pushNat 3))) (pushNat 0xff)),
  setVar 36 (eAdd (getVar 36) (pushNat 1))])

theorem Part.tmp {bs : Bytes} (p : Part F bs G) (x : Nat) (hi : 32 ≤ i ∧ i < 48) :
    Part F bs (put G i x) := by
  refine ⟨p.1.tmp x hi,?_⟩
  rw [put,rd_upd_apart _ _ _ _ _ (.inr (by rw [word_length]; unfold payload memFsScratch; omega))]
  exact p.2

private theorem last8 (e : Env) (h : Sections cd k (reg F)) :
    Exec e (Writing F cd k) (Part F (descriptor cd k)) putLoop := by
  refine loop (fun g => wlt (reg g 36) 8) (fun _ _ => rfl) ?_ ?_
  · apply C80.start
    intro g ⟨⟨n,_,hn,p⟩,hc⟩
    rw [wlt_eq,ite01_ne_zero,hn] at hc
    let v := pkfExpectedBFreshMax (pkfVr cd k)
    let b := fixed8 cd k ++ leBytes n v
    let x := UInt8.ofNat (v >>> (8*n))
    let A := byte g (payload+b.length) x
    have h24 : reg g 24 = v := (p.1.low _ (by decide)).trans h.1.1.2.2.2.2.2.2.2.1
    have len : b.length = 8+n := by simp [b,leBytes,fixed8]; omega
    have off : payload+b.length = wadd (payload+8) (reg g 36) := by
      rw [len,hn,wadd_small (by unfold payload memFsScratch; omega)]; omega
    have shift : 8*n = (reg g 36 <<< 3)%2^256 := by rw [hn,Nat.shiftLeft_eq]; omega
    have idx : reg A 36 = n := (reg_byte _ _ (by unfold payload memFsScratch; omega)).trans hn
    refine hoare_seq (exactStep (G := A) ?_) ?_
    · unfold A x byte
      rw [off,← h24,shift,← cut_byte]; rfl
    refine doneWith (assign e A (by decide) (n+1) ?_) ?_
    · have eq : n+1 = wadd (reg A 36) 1 := by rw [idx,wadd_small (by omega)]
      rw [eq]; rfl
    · refine ⟨n+1,hc,same _ _ (by omega),?_⟩
      have eq : fixed8 cd k ++ leBytes (n+1) v = b ++ [x] := by
        simp only [b,x,leBytes,List.range_succ,List.map_append,List.map_cons,List.map_nil,List.append_assoc]
      rw [eq]
      exact (part_byte p x).tmp _ (by decide)
  · intro f q hc
    obtain ⟨n,hn,e,p⟩ := q
    rw [wlt_eq,ite01_eq_zero,e] at hc
    have eq : n = 8 := by omega
    rw [eq] at p
    exact p

theorem descriptor_run (e : Env) (hr : 0 < e.rank) (h : Sections cd k (reg F)) :
    From e F (Part F (descriptor cd k))
      (writeDescriptor16 payload (getVar 5) (getVar 6) (getVar 7) (getVar 24)) := by
  refine chain (xs := letters) (y := callBswap64 (getVar 24))
    (ys := [setVar 36 (pushNat 0),putLoop]) (first8 e h) ?_
  apply C80.start
  intro g p
  refine hoare_cons (swap64 e hr g (reg_lt g 24) rfl) ?_
  apply C80.start
  intro z ⟨frame,_⟩
  have q : Part F (fixed8 cd k) z := by
    constructor
    · intro j hj
      exact (frame j (by unfold memFsSt0 at hj; omega)).trans (p.1 j hj)
    · rw [rd_congr (F := g) (fun j hj _ => frame j (.inr (by unfold payload memFsScratch at hj; omega)))]
      exact p.2
  refine hoare_seq (assign e z (by decide) 0 rfl) (enter ?_ (last8 e h))
  refine ⟨0,by decide,same _ _ (by decide),?_⟩
  rw [show leBytes 0 _ = [] from rfl,List.append_nil]
  exact q.tmp _ (by decide)

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.descriptor_run
