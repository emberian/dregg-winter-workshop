-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldTranscript
import Dreggference.Evm.P3OrdinaryRun

/-!
## Layout of a tagged absorb

At iteration i the first 35+i scratch bytes have their final values.
The payload, beginning at byte 55, must remain byte-for-byte unchanged.
In particular the second state word cannot be written with a full MSTORE.
-/

namespace Dreggference.Evm.PikkuFoldSeam
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken)
open Dreggference.Evm.ViewCall (HaltOk upd)
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

open Dreggference.Evm.ViewCall (rd rd_upd_same)
open Dreggference.Evm.P3OrdinaryRun (rd_split toNat_append)

private abbrev MemoryBytes := Nat → UInt8
private abbrev B := memFsScratch

private theorem byte_of_append (l r : Bytes) (b : UInt8) :
    UInt8.ofNat (Bytes.toNat (l ++ [b] ++ r) / 256^r.length) = b := by
  have small := Bytes.toNat_lt r
  rw [toNat_append,Nat.mul_comm _ (256^r.length),
    Nat.mul_add_div (Nat.pow_pos (by decide)) _ _, Nat.div_eq_of_lt small, Nat.add_zero,
    toNat_append,List.length_singleton,Nat.pow_one]
  have one : Bytes.toNat [b] = b.toNat := by
    rw [toNat_cons', List.length_nil,Nat.pow_zero,Nat.mul_one]
    rfl
  rw [one, Nat.add_comm]
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofNat', show 2^8 = 256 by decide, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (UInt8.toNat_lt b)]

theorem word_byte (x j : Nat) (hx : x < 2^256) (hj : j < 32) :
    UInt8.ofNat (x >>> (248 - 8*j)) = (word x)[j]'(by rw [word_length]; exact hj) := by
  have h := byte_of_append ((word x).take j) ((word x).drop (j+1))
    ((word x)[j]'(by rw [word_length]; exact hj))
  rw [List.take_append_getElem, List.take_append_drop, toNat_word hx,
      show ((word x).drop (j+1)).length = 32-(j+1) by rw [List.length_drop,word_length],
      show (256:Nat) = 2^8 by decide, ← Nat.pow_mul,
      show 8*(32-(j+1)) = 248-8*j by omega] at h
  rw [Nat.shiftRight_eq_div_pow]
  exact h

private theorem maskByte (x : Nat) : UInt8.ofNat (x &&& 0xff) = UInt8.ofNat x := by
  apply UInt8.toNat_inj.mp
  rw [and_ff,UInt8.toNat_ofNat',UInt8.toNat_ofNat',show 2^8 = 256 by decide,Nat.mod_mod]

private theorem append_write (F : MemoryBytes) (a n : Nat) (bs : Bytes) :
    rd (upd F (a+n) bs) a (n+bs.length) = rd F a n ++ bs := by
  rw [rd_split,rd_upd_apart _ _ _ _ _ (.inl (by omega)),rd_upd_same]

private theorem append_byte (F : MemoryBytes) (a n : Nat) (b : UInt8) :
    rd (upd F (a+n) [b]) a (n+1) = rd F a n ++ [b] := append_write F a n [b]

private def StartMem (F : MemoryBytes) (t : UInt8) (s : FsTranscript) :=
  let G := upd (upd (upd F B [0x41]) (B+1) [t]) (B+2) [0]
  let H := upd G (B+3) (word s.lo)
  upd (upd H (32*36) (word s.hi)) (32*37) (word 0)

private structure Copied (s : FsTranscript) (t : UInt8) (p : Bytes)
    (F : MemoryBytes) (i : Nat) : Prop where
  limit : i ≤ 16
  size : val F (32*33) = p.length
  high : val F (32*36) = s.hi
  index : val F (32*37) = i
  front : rd F B (35+i) = [0x41,t,0] ++ word s.lo ++ (word s.hi).take i
  payload : rd F (B+55) p.length = p

private theorem start_ok (F : MemoryBytes) (t : UInt8) (p : Bytes)
    (size : val F (32*33) = p.length) (payload : rd F (B+55) p.length = p) :
    Copied (FsTranscript.read F) t p (StartMem F t (FsTranscript.read F)) 0 := by
  let s := FsTranscript.read F
  let G := upd (upd (upd F B [0x41]) (B+1) [t]) (B+2) [0]
  have first : rd G B 3 = [0x41,t,0] := by
    unfold G
    rw [append_byte _ B 2,append_byte _ B 1]
    have h0 : rd (upd F B [0x41]) B 1 = [0x41] := rd_upd_same _ _ _
    rw [h0]; rfl
  let H := upd G (B+3) (word s.lo)
  have front : rd H B 35 = [0x41,t,0] ++ word s.lo := by
    have h := append_write G B 3 (word s.lo)
    rw [word_length,first] at h
    exact h
  have hi : s.hi < 2^256 := val_lt _ _
  refine ⟨by decide,?_,?_,?_,?_,?_⟩
  · unfold StartMem val
    repeat rw [rd_upd_apart _ _ _ _ _ (.inl (by decide))]
    exact size
  · unfold StartMem
    rw [val_upd_apart _ _ (word_length _) (.inl (by decide))]
    exact val_word _ _ hi
  · exact val_word _ _ (by decide)
  · change rd (upd (upd H (32*36) (word s.hi)) (32*37) (word 0)) B 35 =
      [0x41,t,0] ++ word s.lo ++ (word s.hi).take 0
    rw [rd_upd_apart _ _ _ _ _ (.inr (by rw [word_length]; decide)),
        rd_upd_apart _ _ _ _ _ (.inr (by rw [word_length]; decide)),front]
    simp
  · unfold StartMem
    repeat rw [rd_upd_apart _ _ _ _ _ (.inr (by simp only [word_length, List.length_cons, List.length_nil]; decide))]
    exact payload

private def copyStep : EvmStmt :=
  seqList [
    mstore8 (eAdd (pushNat (B+35)) (getVar 37))
      (eAnd (eShr (getVar 36) (eSub (pushNat 248) (eShl (getVar 37) (pushNat 3)))) (pushNat 0xff)),
    setVar 37 (eAdd (getVar 37) (pushNat 1))]

private def putHi (F : MemoryBytes) (x i : Nat) :=
  upd (upd F (B+(35+i)) [UInt8.ofNat (x >>> (248-8*i))]) (32*37) (word (i+1))

private theorem step_run (cd : Bytes) (F : MemoryBytes) (x i : Nat)
    (h36 : val F (32*36) = x) (h37 : val F (32*37) = i) (hi : i < 16) :
    prun cd copyStep (F,[]) = some (putHi F x i,[]) := by
  let b := UInt8.ofNat ((x >>> ((2^256 + 248 - ((i <<< 3) % 2^256)) % 2^256)) &&& 0xff)
  let A := wadd (B+35) i
  have hb : b = UInt8.ofNat (x >>> (248-8*i)) := by
    unfold b
    rw [maskByte,Nat.shiftLeft_eq, show (2^256 + 248 - (i * 2^3 % 2^256)) % 2^256 = 248-8*i by omega]
  have ha : A = B+(35+i) := by
    unfold A B memFsScratch wadd; omega
  have e : prun cd (mstore8 (eAdd (pushNat (B+35)) (getVar 37))
      (eAnd (eShr (getVar 36) (eSub (pushNat 248) (eShl (getVar 37) (pushNat 3)))) (pushNat 0xff)))
      (F,[]) = some (upd F A [b],[]) := by
    unfold A b
    rw [← h36, ← h37]
    rfl
  rw [hb,ha] at e
  let G := upd F (B+(35+i)) [UInt8.ofNat (x >>> (248-8*i))]
  have idx : val G (32*37) = i := by
    unfold G val
    rw [rd_upd_apart _ _ _ _ _ (.inl (by unfold B memFsScratch; omega))]
    exact h37
  unfold copyStep
  rw [show ∀ a b : EvmStmt, seqList [a,b] = .seq a b from fun _ _ => rfl,
      prun,e,Option.bind_some]
  change _ = some (upd G (32*37) (word (i+1)),[])
  have eq : i+1 = wadd (val G (32*37)) 1 := by rw [idx,wadd_small (by omega)]
  rw [eq]; rfl

private theorem step_ok {F : MemoryBytes} {s : FsTranscript} {t : UInt8} {p : Bytes}
    {i : Nat} (h : Copied s t p F i) (hi : i < 16) : Copied s t p (putHi F s.hi i) (i+1) := by
  have sh : s.hi < 2^256 := h.high ▸ val_lt F _
  have hhi : i < 32 := by omega
  have gt : 32*37 + 32 ≤ B := by decide
  unfold putHi
  refine ⟨hi,?_,?_,val_word _ _ (by omega),?_,?_⟩
  · unfold val
    rw [rd_upd_apart _ _ _ _ _ (.inl (by decide)),rd_upd_apart _ _ _ _ _ (.inl (by omega))]
    exact h.size
  · unfold val
    rw [rd_upd_apart _ _ _ _ _ (.inl (by decide)),rd_upd_apart _ _ _ _ _ (.inl (by omega))]
    exact h.high
  · rw [rd_upd_apart _ _ _ _ _ (.inr (by rw [word_length]; omega)), ← Nat.add_assoc 35,
      append_byte,h.front,word_byte _ _ sh hhi,
      List.take_succ_eq_append_getElem (show i < (word s.hi).length by rw [word_length]; omega),
      List.append_assoc]
  · rw [rd_upd_apart _ _ _ _ _ (.inr (by rw [word_length]; omega)),
        rd_upd_apart _ _ _ _ _ (.inr (by simp only [List.length_cons,List.length_nil]; omega))]
    exact h.payload

variable {ctx : CallContext} {w : World} {rank hidden : Nat} {fns : Array EvmFn}
  {R : Except Fault Frame.Exit → Prop}

private theorem start_frame (F : MemoryBytes) (t : UInt8) (s : FsTranscript) :
    FsFrame F (StartMem F t s) := by
  unfold StartMem
  repeat first
    | exact FsFrame.refl _
    | refine FsFrame.write ?_ (Or.inl (by rw [word_length]; decide))
    | refine FsFrame.write ?_ (Or.inr (by decide))

private theorem copy_frame {F G : MemoryBytes} (p : FsFrame F G) (x i : Nat) :
    FsFrame F (putHi G x i) := by
  apply FsFrame.write _ (Or.inl (by rw [word_length]; decide))
  exact p.write (.inr (by unfold B; omega))

private def CopyInv (base : MemoryBytes) (w : World) (s : FsTranscript) (t : UInt8) (p : Bytes)
    (test : Nat → Prop) (u : Frame.State) :=
  ∃ F i, Copied s t p F i ∧ test i ∧ FsFrame base F ∧ Line w F [] u

private theorem copy_loop (base : MemoryBytes) (hR : Rejects R) (s : FsTranscript) (t : UInt8) (p : Bytes) :
    EvmHoare fns ctx rank hidden (CopyInv base w s t p fun _ => True)
      (CopyInv base w s t p fun i => i = 16) R
      (whileDo (eLt (getVar 37) (pushNat 16)) copyStep) := by
  refine hoare_while (Ib := CopyInv base w s t p fun i => i < 16) hR.halt hR.err ?_ ?_ ?_
  · exact fun _ _ ⟨F,i,h,_,fr,l⟩ k e => ⟨F,i,h,trivial,fr,line_stable _ _ _ _ _ l k e⟩
  · intro u ⟨F,i,h,_,fr,l⟩
    have run : prun ctx.calldata (eLt (getVar 37) (pushNat 16)) (F,[]) =
        some (F,[wlt i 16]) := by rw [← h.index]; rfl
    exact hoare_weaken (fun _ h => h)
      (fun _ hl => branch_line
        (fun hn _ hr => ⟨F,i,h,(ite01_ne_zero _).mp hn,fr,hr⟩)
        (fun hz _ hr => ⟨F,i,h,Nat.le_antisymm h.limit (Nat.le_of_not_lt ((ite01_eq_zero _).mp hz)),fr,hr⟩)
        hl) (fun _ h => h) (prun_sound hR.halt _ run) u l
  · intro u ⟨F,i,h,hi,fr,l⟩
    exact hoare_weaken (fun _ h => h)
      (fun _ hl => ⟨_,_,step_ok h hi,trivial,copy_frame fr _ _,hl⟩) (fun _ h => h)
      (prun_sound hR.halt _ (step_run ctx.calldata _ _ _ h.high h.index hi)) u l

private def beginWrites := [
  mstore8 (pushNat B) (pushNat 0x41),
  mstore8 (pushNat (B+1)) (getVar 32),
  mstore8 (pushNat (B+2)) (pushNat 0),
  mstore (pushNat (B+3)) (eMload (pushNat memFsSt0)),
  setVar 36 (eMload (pushNat memFsSt1)),
  setVar 37 (pushNat 0)]

private def preCopy := seqList beginWrites

private theorem init_run (cd : Bytes) (F : MemoryBytes) :
    prun cd preCopy (F,[]) =
      some (StartMem F (UInt8.ofNat (val F (32*32))) (FsTranscript.read F),[]) := by
  let t := UInt8.ofNat (val F (32*32))
  let A := upd F B [0x41]
  let G := upd (upd A (B+1) [t]) (B+2) [0]
  let H := upd G (B+3) (word (val F memFsSt0))
  have e32 : UInt8.ofNat (val A (32*32)) = t := by
    unfold A t val
    rw [rd_upd_apart _ _ _ _ _ (.inl (by decide))]
  have e0 : val G memFsSt0 = val F memFsSt0 := by
    unfold G A val
    repeat rw [rd_upd_apart _ _ _ _ _ (.inl (by decide))]
  have e1 : val H memFsSt1 = val F memFsSt1 := by
    unfold H G A val
    repeat rw [rd_upd_apart _ _ _ _ _ (.inl (by decide))]
  have tagRun : prun cd (mstore8 (pushNat (B+1)) (getVar 32)) (A,[]) =
      some (upd A (B+1) [t],[]) := by rw [← e32]; rfl
  have loRun : prun cd (mstore (pushNat (B+3)) (eMload (pushNat memFsSt0))) (G,[]) =
      some (H,[]) := by unfold H; rw [← e0]; rfl
  have hiRun : prun cd (setVar 36 (eMload (pushNat memFsSt1))) (H,[]) =
      some (upd H (32*36) (word (val F memFsSt1)),[]) := by rw [← e1]; rfl
  have start : prun cd (mstore8 (pushNat B) (pushNat 0x41)) (F,[]) = some (A,[]) := rfl
  have z : prun cd (mstore8 (pushNat (B+2)) (pushNat 0)) (upd A (B+1) [t],[]) =
      some (G,[]) := rfl
  simp only [preCopy, beginWrites, seqList]
  rw [prun,start,Option.bind_some,prun,tagRun,Option.bind_some,prun,z,Option.bind_some,
    prun,loRun,Option.bind_some,prun,hiRun,Option.bind_some]
  rfl

private def lenWrite (k : Nat) := mstore8 (pushNat (B+51+k))
  (eAnd (if k = 0 then getVar 33 else eShr (getVar 33) (pushNat (8*k))) (pushNat 0xff))

private def lenMem (F : MemoryBytes) (n : Nat) : Nat → MemoryBytes
  | 0 => F
  | k+1 => upd (lenMem F n k) (B+51+k) [UInt8.ofNat (n >>> (8*k))]

private theorem lenRun (cd : Bytes) (F : MemoryBytes) (n k : Nat) (hk : k < 4)
    (size : val F (32*33) = n) :
    prun cd (lenWrite k) (F,[]) = some (upd F (B+51+k) [UInt8.ofNat (n >>> (8*k))],[]) := by
  rw [← size, ← maskByte]
  have cases4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases cases4 with rfl|rfl|rfl|rfl <;> rfl

private theorem len_size (F : MemoryBytes) (n k : Nat) (size : val F (32*33) = n) :
    val (lenMem F n k) (32*33) = n := by
  induction k with
  | zero => exact size
  | succ k ih =>
    rw [lenMem, val,rd_upd_apart _ _ _ _ _ (.inl (by unfold B memFsScratch; omega))]
    exact ih

private theorem len_front (F : MemoryBytes) (n k : Nat) :
    rd (lenMem F n k) B (51+k) = rd F B 51 ++ leBytes k n := by
  induction k with
  | zero => simp [lenMem,leBytes]
  | succ k ih =>
    rw [lenMem, Nat.add_assoc B 51 k, ← Nat.add_assoc 51 k,append_byte,ih]
    simp only [leBytes,List.range_succ,List.map_append,List.map_cons,List.map_nil,List.append_assoc]

private theorem len_payload (F : MemoryBytes) (n k : Nat) (hk : k ≤ 4) :
    rd (lenMem F n k) (B+55) n = rd F (B+55) n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [lenMem,rd_upd_apart _ _ _ _ _ (.inr (by simp only [List.length_cons,List.length_nil]; omega))]
    exact ih (by omega)

private def afterLen (F : MemoryBytes) (n : Nat) :=
  upd (lenMem F n 4) (32*38) (word (55+n))

private def writes := [lenWrite 0,lenWrite 1,lenWrite 2,lenWrite 3,
    setVar 38 (eAdd (pushNat 55) (getVar 33))]

private theorem writes_run (cd : Bytes) (F : MemoryBytes) (n : Nat) (size : val F (32*33) = n)
    (small : 55+n < 2^256) :
    prun cd (seqList writes) (F,[]) = some (afterLen F n,[]) := by
  have step (k : Nat) (hk : k < 4) : prun cd (lenWrite k) (lenMem F n k,[]) =
      some (lenMem F n (k+1),[]) :=
    lenRun _ _ _ _ hk (len_size _ _ _ size)
  have e0 : prun cd (lenWrite 0) (F,[]) = some (lenMem F n 1,[]) := step 0 (by decide)
  simp only [writes,seqList]
  rw [prun,e0,Option.bind_some,prun,step 1 (by decide),Option.bind_some,
    prun,step 2 (by decide),Option.bind_some,prun,step 3 (by decide),Option.bind_some]
  have len : 55+n = wadd 55 (val (lenMem F n 4) (32*33)) := by
    rw [len_size _ _ _ size,wadd_small small]
  unfold afterLen
  rw [len]
  rfl

private theorem prepared {F : MemoryBytes} {s : FsTranscript} {t : UInt8} {p : Bytes}
    (h : Copied s t p F 16) :
    rd (afterLen F p.length) B (55+p.length) = s.message t 0 p := by
  unfold afterLen
  rw [rd_upd_apart _ _ _ _ _ (.inr (by rw [word_length]; decide)),rd_split,
    len_payload F _ 4 (by decide), h.payload]
  have e := len_front F p.length 4
  rw [show 51+4 = 55 by decide, h.front] at e
  rw [e]
  simp only [FsTranscript.message, FsTranscript.state, List.append_assoc]

/-- Straight-line prefix of a nonempty statement sequence. -/
private theorem prefix_run (hR : HaltOk R) {Q : Frame.State → Prop}
    (xs : List EvmStmt) {y : EvmStmt} {ys : List EvmStmt} {σ τ : PS}
    (run : prun ctx.calldata (seqList xs) σ = some τ)
    (next : EvmHoare fns ctx rank hidden (Line w τ.1 τ.2) Q R (seqList (y::ys))) :
    EvmHoare fns ctx rank hidden (Line w σ.1 σ.2) Q R (seqList (xs ++ y::ys)) := by
  induction xs generalizing σ with
  | nil =>
    simp only [seqList,prun,Option.some.injEq] at run
    subst τ
    exact next
  | cons a xs ih =>
    cases xs with
    | nil =>
      exact hoare_seq (prun_sound hR a (F := σ.1) (st := σ.2) run) next
    | cons b bs =>
      change prun ctx.calldata (.seq a (seqList (b::bs))) σ = some τ at run
      rw [prun] at run
      cases ha : prun ctx.calldata a σ with
      | none => rw [ha] at run; contradiction
      | some u =>
        rw [ha,Option.bind_some] at run
        exact hoare_seq (prun_sound hR a (F := σ.1) (st := σ.2) ha) (ih run)

private theorem length_frame {F G : MemoryBytes} (p : FsFrame F G) (n : Nat) :
    FsFrame F (afterLen G n) := by
  unfold afterLen
  refine FsFrame.write ?_ (.inl (by rw [word_length]; decide))
  suffices ∀ i, FsFrame F (lenMem G n i) from this 4
  intro i
  induction i with
  | zero => exact p
  | succ i ih => exact ih.write (.inr (by unfold B; omega))

/-- The complete function 6, including its header loop, given only the
    tag, payload length and payload. The incoming state is read from F. -/
theorem fs_absorb_framed (hR : Rejects R) (F : MemoryBytes) (p : Bytes)
    (size : val F (32*33) = p.length) (small : 55+p.length < 2^256)
    (payload : rd F (B+55) p.length = p) :
    EvmHoare fns ctx rank hidden (Line w F [])
      (fun u => ∃ G, FsTranscript.read G =
        (FsTranscript.read F).absorb (UInt8.ofNat (val F (32*32))) p ∧ FsFrame F G ∧ Line w G [] u)
      R pkfFnFsAbsorb.body := by
  let s := FsTranscript.read F
  let t := UInt8.ofNat (val F (32*32))
  change EvmHoare _ _ _ _ _ _ _ (seqList (beginWrites ++
    (whileDo (eLt (getVar 37) (pushNat 16)) copyStep) :: (writes ++ [pkfFsCommit])))
  refine prefix_run (σ := (F,[])) (τ := (StartMem F t s,[])) hR.halt beginWrites
    (init_run ctx.calldata F) ?_
  refine hoare_seq (hoare_weaken (fun _ h => ⟨_,0,start_ok F t p size payload,trivial,start_frame F t s,h⟩)
    (fun _ h => h) (fun _ h => h) (copy_loop F hR s t p)) ?_
  intro u ⟨G,i,h,he,fr,l⟩
  change i = 16 at he
  subst i
  refine prefix_run (σ := (G,[])) (τ := (afterLen G p.length,[]))
    (y := pkfFsCommit) (ys := []) hR.halt writes (writes_run _ _ _ h.size small) ?_ u l
  exact hoare_weaken (fun _ q => q)
    (fun _ ⟨J,r,f,v⟩ => ⟨J,r,(length_frame fr p.length).trans f,v⟩) (fun _ q => q)
    (fs_commit_frame hR.halt _ s t p (val_word _ _ small) (prepared h))

theorem fs_absorb_body (hR : Rejects R) (F : MemoryBytes) (p : Bytes)
    (size : val F (32*33) = p.length) (small : 55+p.length < 2^256)
    (payload : rd F (B+55) p.length = p) :
    EvmHoare fns ctx rank hidden (Line w F [])
      (fun u => ∃ G, FsTranscript.read G =
        (FsTranscript.read F).absorb (UInt8.ofNat (val F (32*32))) p ∧ Line w G [] u)
      R pkfFnFsAbsorb.body := by
  exact hoare_weaken (fun _ q => q) (fun _ ⟨G,r,_,l⟩ => ⟨G,r,l⟩) (fun _ q => q)
    (fs_absorb_framed hR F p size small payload)

/-- The caller gets the exact new transcript state with its original stack. -/
theorem fs_absorb_call (hR : Rejects R) (hr : 6 < rank)
    (F : MemoryBytes) (st : List Nat) (p : Bytes)
    (size : val F (32*33) = p.length) (small : 55+p.length < 2^256)
    (payload : rd F (B+55) p.length = p) :
    EvmHoare pikkuFoldVerifierProg.fns ctx rank hidden (Line w F st)
      (fun u => ∃ G, FsTranscript.read G =
        (FsTranscript.read F).absorb (UInt8.ofNat (val F (32*32))) p ∧ Line w G st u)
      R (.callFn 6) :=
  hoare_callFn_ex (fn := pkfFnFsAbsorb) hR.halt hr rfl
    (fun _ => fs_absorb_body hR F p size small payload)

end Dreggference.Evm.PikkuFoldSeam

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.word_byte
  Dreggference.Evm.PikkuFoldSeam.start_ok
  Dreggference.Evm.PikkuFoldSeam.step_run
  Dreggference.Evm.PikkuFoldSeam.copy_loop
  Dreggference.Evm.PikkuFoldSeam.init_run
  Dreggference.Evm.PikkuFoldSeam.fs_absorb_body
  Dreggference.Evm.PikkuFoldSeam.fs_absorb_call
  Dreggference.Evm.PikkuFoldSeam.fs_absorb_framed
