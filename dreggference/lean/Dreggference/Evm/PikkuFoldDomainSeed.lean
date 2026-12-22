-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldStreamNext

/-! Domain-separated challenge seeds. Both receipt squeezes immediately follow an absorb, with counter zero. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


open Dreggference.Evm.P3OrdinaryRun (rd_split)
def Domain (d : String) := d = "ttrp-seed" ∨ d = "pikkufold-chal-c80"
def width (d : String) := (asciiBytes d).length
def domainWord (d : String) :=
  bytesToWordBE ((asciiBytes d ++ List.replicate (32-width d) 0).take 32)
def header (F : Mem) (d : String) :=
  store (byte F 0x600 0x44) 0x601 (domainWord d).toNat
def outgoing (s : FsTranscript) (d : String) :=
  [0x44] ++ asciiBytes d ++ s.state ++ leBytes 8 0

theorem header_size {d : String} (h : Domain d) : 1+width d ≤ 32 := by
  rcases h with rfl|rfl <;> decide

theorem header_scratch (F : Mem) (d : String) : Scratch F (header F d) := by
  have a : Scratch F (byte F 0x600 0x44) := fun _ h => byte_ne _ _ (by omega)
  exact a.write _ (by decide)

theorem header_read (F : Mem) {d : String} (h : Domain d) :
    rd (header F d) 0x600 (1+width d) = [0x44] ++ asciiBytes d := by
  have hn := header_size h
  have w : (word (domainWord d).toNat).take (width d) = asciiBytes d := by
    rcases h with rfl|rfl <;> decide +kernel
  have msg := append_take (byte F 0x600 0x44) 1 (width d) (domainWord d).toNat (by omega)
  rw [w] at msg
  have one : rd (byte F 0x600 0x44) 0x600 1 = [0x44] := rd_upd_same _ _ _
  rw [one] at msg
  exact msg

def hashSeed (d : String) :=
  setVar 47 (eKeccakMem (pushNat 0x600) (pushNat (1+width d+56)))

def Squeezed (F : Mem) (s : FsTranscript) (d : String) (G : Mem) :=
  Keeps F G ∧ StateWords s G ∧ val G ctr = 1 ∧ reg G 47 = domainSeed s d

theorem hash_seed_run (e : Env) {s : FsTranscript} {F G : Mem} {d : String} (hd : Domain d)
    (st : StateWords s F) (hc : val F ctr = 0)
    (h : Prepared F (1+width d+56) (outgoing s d) G) :
    From e G (Squeezed F s d)
      (seqList [mstore (pushNat ctr) (eAdd (eMload (pushNat ctr)) (pushNat 1)),hashSeed d]) := by
  let A := store G ctr 1
  have eq : val G ctr = 0 := (h.held.read _ (by decide)).trans hc
  have msg : rd A 0x600 (1+width d+56) = outgoing s d := by
    have hn := header_size hd
    unfold A store
    rw [rd_upd_apart _ _ _ _ _ (.inl (by unfold ctr memFsCtr; omega))]
    exact h.message
  have k : Keeps F A := h.held.keep.write _ (by decide)
  have m : Keeps F (put A 47 (domainSeed s d)) := k.tmp _ (by decide)
  have lt : domainSeed s d < 2^256 := U256.toNat_lt _
  refine hoare_seq (exactStep (G := A) ?_) ?_
  · have r : 1 = wadd (val G ctr) 1 := by rw [eq]; rfl
    change _ = some (upd G ctr (word 1),[])
    rw [show word 1 = word (wadd (val G ctr) 1) from congrArg word r]; rfl
  refine doneWith (assign e A (by decide) (domainSeed s d) ?_) ?_
  · change _ = some (A,[digest (outgoing s d)])
    rw [← msg]
    rcases hd with rfl|rfl <;> rfl
  · exact ⟨m,st.move m,(sameState_put A 47 _ (by decide)).read ctr (by decide) |>.trans
      (val_word _ _ (by decide)),same _ _ lt⟩

theorem domain_run (e : Env) (hr : 0 < e.rank) {F : Mem} {s : FsTranscript} {d : String}
    (hd : Domain d) (st : StateWords s F) (hc : val F ctr = 0) :
    From e F (Squeezed F s d) (fsSqueeze32 d) := by
  let inc := mstore (pushNat ctr) (eAdd (eMload (pushNat ctr)) (pushNat 1))
  have code : fsSqueeze32 d = seqList ([mstore8 (pushNat 0x600) (pushNat 0x44),
    mstore (pushNat 0x601) (pushWord (domainWord d))] ++
    (stateCode (1+width d) ++ [inc,hashSeed d])) := by
    rcases hd with rfl|rfl <;> rfl
  rw [code]
  simp only [List.cons_append,List.nil_append]
  refine hoare_cons (exactStep (G := byte F 0x600 0x44) rfl) ?_
  refine hoare_cons (exactStep (G := header F d) ?_) ?_
  · rcases hd with rfl|rfl <;> rfl
  refine chain (xs := stateCode (1+width d)) (y := inc) (ys := [hashSeed d])
    (state_run e hr _ (header_size hd) ([0x44] ++ asciiBytes d) 0 (header_scratch _ _)
      (header_read _ hd) st hc) ?_
  exact C80.start (fun _ p => hash_seed_run e hd st hc p)

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.domain_run
