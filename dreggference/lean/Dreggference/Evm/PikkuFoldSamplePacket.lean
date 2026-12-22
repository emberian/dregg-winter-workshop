-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldSampleBytes

/-! Both C80 domains share the initial three stores. Keep their exact preimages and frame the permutation region. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


open Dreggference.Evm.P3OrdinaryRun (rd_split)

structure Outside (F G : Mem) : Prop where
  low : ∀ i, i < 48 → reg G i = reg F i
  high : ∀ a, permBase ≤ a → G a = F a

def lay (F : Mem) (n : Nat) (bs : Bytes) := upd F (0x600+n) bs

theorem lay_pres (F : Mem) (n : Nat) (bs : Bytes) (h : n + bs.length ≤ 100) :
    Outside F (lay F n bs) := by
  constructor
  · intro i hi
    unfold reg val lay
    rw [rd_upd_apart _ _ _ _ _ (.inl (by omega))]
  · intro a ha
    unfold permBase at ha
    exact upd_apart _ _ _ (.inr (by omega))

theorem Outside.trans {F G H : Mem} (p : Outside F G) (q : Outside G H) : Outside F H :=
  ⟨fun i h => (q.low i h).trans (p.low i h), fun a h => (q.high a h).trans (p.high a h)⟩

theorem lay_read (F : Mem) (n : Nat) (bs : Bytes) :
    rd (lay F n bs) 0x600 (n+bs.length) = rd F 0x600 n ++ bs := by
  unfold lay
  rw [rd_split, rd_upd_apart _ _ _ _ _ (.inl (by omega)),rd_upd_same]

theorem lay8 (F : Mem) (n : Nat) (x : UInt8) :
    rd (lay F n [x]) 0x600 (n+1) = rd F 0x600 n ++ [x] := lay_read _ _ _

def dom (d : String) (n : Nat) := bytesToWordBE (asciiBytes d ++ List.replicate (32-n) 0)
def first (F : Mem) (d : String) (n : Nat) := lay F 0 (word (dom d n).toNat)
def second (F : Mem) (d : String) (n s : Nat) := lay (first F d n) n (word s)
def third (F : Mem) (d : String) (n s t : Nat) :=
  lay (second F d n s) (n+32) [UInt8.ofNat t]

theorem first_pres (F : Mem) (d : String) (n : Nat) : Outside F (first F d n) :=
  lay_pres _ _ _ (by rw [word_length]; decide)
theorem second_pres (F : Mem) (d : String) (n s : Nat) (hn : n ≤ 17) :
    Outside F (second F d n s) :=
  (first_pres _ _ _).trans (lay_pres _ _ _ (by rw [word_length]; omega))
theorem third_pres (F : Mem) (d : String) (n s t : Nat) (hn : n ≤ 17) :
    Outside F (third F d n s t) :=
  (second_pres _ _ _ _ hn).trans (lay_pres _ _ _ (by simp only [List.length_cons,List.length_nil]; omega))

def introCode (d : String) (n : Nat) := [
  mstore (pushNat 0x600) (pushWord (dom d n)),
  mstore (pushNat (0x600+n)) (getVar 32),
  mstore8 (pushNat (0x600+n+32)) (getVar 33)]

theorem intro_run (e : Env) (F : Mem) (d : String) (n s t : Nat)
    (h : (d = "dsig/c80/v1" ∧ n = 11) ∨ (d = "dsig/c80/signs/v1" ∧ n = 17))
    (hs : reg F 32 = s) (ht : reg F 33 = t) :
    Step e F (third F d n s t) (seqList (introCode d n)) := by
  have hn : n ≤ 17 := by rcases h with h|h <;> omega
  have a : reg (first F d n) 32 = s := ((first_pres _ _ _).low _ (by decide)).trans hs
  have b : reg (second F d n s) 33 = t := ((second_pres _ _ _ _ hn).low _ (by decide)).trans ht
  have l : Step e F (first F d n) (mstore (pushNat 0x600) (pushWord (dom d n))) := by
    apply exactStep
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
  have m : Step e (first F d n) (second F d n s) (mstore (pushNat (0x600+n)) (getVar 32)) := by
    apply exactStep
    unfold second
    rw [← a]
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
  refine hoare_seq l (hoare_seq m ?_)
  apply exactStep
  unfold third
  rw [← b]
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl

theorem intro_read (F : Mem) (d : String) (n s t : Nat)
    (h : (d = "dsig/c80/v1" ∧ n = 11) ∨ (d = "dsig/c80/signs/v1" ∧ n = 17)) :
    rd (third F d n s t) 0x600 (n+32+1) = asciiBytes d ++ word s ++ leBytes 1 t := by
  have front : rd (first F d n) 0x600 n = asciiBytes d := by
    have hn : n ≤ 32 := by rcases h with h|h <;> omega
    have a : rd (first F d n) 0x600 n = (word (dom d n).toNat).take n := by
      have eq : rd (first F d n) 0x600 32 = word (dom d n).toNat := rd_upd_same _ _ _
      rw [← eq]
      simp only [rd, ← List.map_take,List.take_range,Nat.min_eq_left hn]
    rw [a]
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  have b := lay_read (first F d n) n (word s)
  rw [word_length,front] at b
  unfold third second
  rw [lay8,b]
  simp [leBytes,List.range_one]

def ctrOp (j : Nat) := mstore8 (pushNat (0x62c+j))
  (eAnd (if j = 0 then getVar 34 else eShr (getVar 34) (pushNat (8*j))) (pushNat 0xff))

def ctrMem (F : Mem) (b : Nat) : Nat → Mem
  | 0 => F
  | n+1 => lay (ctrMem F b n) (44+n) [UInt8.ofNat (b >>> (8*n))]

theorem ctr_pres (F : Mem) (b j : Nat) (hj : j ≤ 4) : Outside F (ctrMem F b j) := by
  induction j with
  | zero => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | succ j ih =>
    exact (ih (by omega)).trans (lay_pres _ _ _ (by simp only [List.length_cons,List.length_nil]; omega))

theorem ctr_read (F : Mem) (b j : Nat) :
    rd (ctrMem F b j) 0x600 (44+j) = rd F 0x600 44 ++ leBytes j b := by
  induction j with
  | zero => simp [ctrMem,leBytes]
  | succ j ih =>
    rw [ctrMem, ← Nat.add_assoc 44 j,lay8,ih]
    simp only [leBytes,List.range_succ,List.map_append,List.map_cons,List.map_nil,List.append_assoc]

theorem ctr_step (e : Env) (F : Mem) {b : Nat} (h : reg F 34 = b) (j : Nat) (hj : j < 4) :
    Step e (ctrMem F b j) (ctrMem F b (j+1)) (ctrOp j) := by
  have e34 : reg (ctrMem F b j) 34 = b := ((ctr_pres _ _ _ (by omega)).low _ (by decide)).trans h
  have w (G : Mem) (eq : reg G 34 = b) :
      Step e G (lay G (44+j) [UInt8.ofNat (b >>> (8*j))]) (ctrOp j) := by
    apply exactStep
    rw [← eq,← cut_byte]
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> rfl
  exact w _ e34

def hashOp (n : Nat) := setVar 35 (eKeccakMem (pushNat 0x600) (pushNat n))
def blockCode := seqList (introCode "dsig/c80/v1" 11 ++
  [ctrOp 0,ctrOp 1,ctrOp 2,ctrOp 3,hashOp 48])
def signsCode := introCode "dsig/c80/signs/v1" 17 ++ [hashOp 50]

structure Hashed (F G : Mem) (msg : Bytes) : Prop where
  hash : reg G 35 = digest msg
  low : ∀ i, i < 48 → i ≠ 35 → reg G i = reg F i
  high : ∀ a, permBase ≤ a → G a = F a

private theorem hash_last (e : Env) {F G : Mem} {n : Nat} (hn : n = 48 ∨ n = 50)
    {msg : Bytes} (ho : Outside F G) (hm : rd G 0x600 n = msg) :
    From e G (fun H => Hashed F H msg) (hashOp n) := by
  refine doneWith (assign e G (by decide) (digest msg) ?_) ?_
  · rw [← hm]; rcases hn with rfl|rfl <;> rfl
  · refine ⟨same _ _ (digest_lt _),fun i hi ne => (other _ _ ne).trans (ho.low i hi),?_⟩
    intro a ha
    unfold permBase at ha
    exact (upd_apart _ _ _ (.inr (by rw [word_length]; omega))).trans (ho.high a ha)

theorem block_run (e : Env) (F : Mem) {s t b : Nat}
    (hs : reg F 32 = s) (ht : reg F 33 = t) (hb : reg F 34 = b) :
    From e F (fun G => Hashed F G (packet s t b)) blockCode := by
  let G := third F "dsig/c80/v1" 11 s t
  have g : Outside F G := third_pres _ _ _ _ _ (by decide)
  have g34 := (g.low 34 (by decide)).trans hb
  unfold blockCode
  refine chain (xs := introCode "dsig/c80/v1" 11)
    (intro_run e F _ _ s t (.inl ⟨rfl,rfl⟩) hs ht) ?_
  refine hoare_cons (ctr_step e G g34 0 (by decide)) ?_
  refine hoare_cons (ctr_step e G g34 1 (by decide)) ?_
  refine hoare_cons (ctr_step e G g34 2 (by decide)) ?_
  refine hoare_cons (ctr_step e G g34 3 (by decide)) ?_
  refine hash_last e (n := 48) (.inl rfl) (g.trans (ctr_pres G b 4 (by decide))) ?_
  have start : rd G 0x600 44 = asciiBytes "dsig/c80/v1" ++ word s ++ leBytes 1 t :=
    intro_read _ _ _ _ _ (.inl ⟨rfl,rfl⟩)
  have h := ctr_read G b 4
  rw [start] at h
  exact h

theorem signs_run (e : Env) (F : Mem) {s t : Nat} (hs : reg F 32 = s) (ht : reg F 33 = t) :
    From e F (fun G => Hashed F G (tagSigns s t)) (seqList signsCode) := by
  unfold signsCode
  refine chain (xs := introCode "dsig/c80/signs/v1" 17)
    (intro_run e F _ _ s t (.inr ⟨rfl,rfl⟩) hs ht) ?_
  exact hash_last e (n := 50) (.inr rfl) (third_pres _ _ _ _ _ (by decide))
    (intro_read _ _ _ _ _ (.inr ⟨rfl,rfl⟩))

end Dreggference.Evm.PikkuFoldSeam.Reference.C80

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.C80.block_run
  Dreggference.Evm.PikkuFoldSeam.Reference.C80.signs_run
