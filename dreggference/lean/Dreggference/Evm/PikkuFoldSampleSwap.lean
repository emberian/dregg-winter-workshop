-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldSampleReject

/-! Byte permutation and its word cache. Both source bytes are read before either store, including a self-swap. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


def addr (i : Nat) := memChalItems + 32*i
def Roots (F : Mem) := ∀ j, j < 512 → val F (memCosSin + 32*j) = cosineRow j

structure Layout (a : Vec) (k : Nat) (F : Mem) : Prop where
  size : a.size = 256
  perm : ∀ i, i < 256 → (F (permBase+i)).toNat = get a i
  items : ∀ i, i < k → val F (addr i) = get a i
  roots : Roots F

variable {a : Vec} {k s t j : Nat} {F G : Mem}

theorem Roots.high (h : Roots F) (q : High F G) : Roots G := by
  intro i hi
  rw [q.val_eq _ (by unfold permBase memCosSin; omega),h i hi]

theorem Layout.high (h : Layout a k F) (q : High F G) : Layout a k G := by
  refine ⟨h.size,fun i hi => ?_,fun i hi => ?_,h.roots.high q⟩
  · rw [q _ (by omega),h.perm i hi]
  · rw [q.val_eq _ (by unfold permBase addr memChalItems; omega),h.items i hi]

theorem Layout.bound (h : Layout a k F) (i : Nat) (hi : i < 256) :
    get a i < 256 := by rw [← h.perm _ hi]; exact UInt8.toNat_lt _

theorem Roots.store (h : Roots F) (hk : k < 80) (x : Nat) :
    Roots (C80.store F (addr k) x) := by
  intro j hj
  rw [C80.store,val_upd_apart _ _ (word_length _) (.inr (by unfold addr memChalItems memCosSin; omega))]
  exact h j hj

theorem below_items (i : Nat) (hi : i < 256) (n : Nat) (hn : memChalItems ≤ n) :
    permBase+i+1 ≤ n := by unfold permBase; unfold memChalItems at hn; omega

theorem after_byte (F : Mem) (x : UInt8) (i : Nat) (hi : i < 256)
    (n : Nat) (hn : memChalItems ≤ n) : val (byte F (permBase+i) x) n = val F n := by
  unfold val byte
  rw [rd_upd_apart _ _ _ _ _ (.inr (below_items i hi n hn))]

def exchanged (F : Mem) (k j x y : Nat) :=
  store (byte (byte F (permBase+k) (UInt8.ofNat y)) (permBase+j) (UInt8.ofNat x)) (addr k) y

theorem exchange_layout (h : Layout a k F) (hk : k < 80) (hj : j < 256) (le : k ≤ j) :
    Layout (swap a k j) (k+1) (exchanged F k j (get a k) (get a j)) := by
  have hi : k < 256 := by omega
  have eq (i : Nat) := get_swap a k j i (by rw [h.size];omega) (by rw [h.size];omega)
  have x : (UInt8.ofNat (get a k)).toNat = get a k :=
    UInt8.toNat_ofNat_of_lt' (h.bound _ hi)
  have y : (UInt8.ofNat (get a j)).toNat = get a j :=
    UInt8.toNat_ofNat_of_lt' (h.bound _ hj)
  refine ⟨by simp [swap,h.size],?_,?_,?_⟩
  · intro i hlt
    rw [eq]
    unfold exchanged store
    rw [upd_apart _ _ _ (.inl (by unfold permBase addr memChalItems; omega))]
    by_cases e : i = j
    · subst i; rw [byte_at, x, ite_eq_left rfl]
    rw [byte_ne _ _ (by omega),ite_eq_right e]
    by_cases e' : i = k
    · subst i; rw [byte_at, y, ite_eq_left rfl]
    rw [byte_ne _ _ (by omega),h.perm i hlt,ite_eq_right e']
  · intro i hlt
    rw [eq]
    unfold exchanged store
    by_cases e : i = k
    · subst i
      rw [val_word _ _ (Nat.lt_trans (h.bound _ hj) (by decide))]
      split
      · rename_i e; rw [e]
      · simp
    rw [val_upd_apart _ _ (word_length _) (.inl (by unfold addr; omega)),
        after_byte _ _ _ hj _ (by unfold addr; omega),after_byte _ _ _ hi _ (by unfold addr; omega),
        h.items _ (by omega),ite_eq_right (show i ≠ j by omega),ite_eq_right e]
  · apply Roots.store _ hk
    intro i hlt
    have hn : memChalItems ≤ memCosSin + 32*i := by unfold memChalItems memCosSin; omega
    rw [after_byte _ _ _ hj _ hn,after_byte _ _ _ hi _ hn,h.roots i hlt]

theorem exchange_low (F : Mem) (k j x y i : Nat) (hi : i < 48) :
    reg (exchanged F k j x y) i = reg F i := by
  unfold exchanged
  rw [reg_store _ _ (by unfold addr memChalItems; omega),
      reg_byte _ _ (by unfold permBase; omega),reg_byte _ _ (by unfold permBase; omega)]

theorem exchange_cursor (F : Mem) {n : Nat} (c : Cursor s t n F) (k j x y : Nat) :
    Cursor s t n (exchanged F k j x y) := by
  obtain ⟨b,o,ho,en,p⟩ := c
  refine ⟨b,o,ho,en,?_⟩
  exact ⟨(exchange_low _ _ _ _ _ _ (by decide)).trans p.block,
    (exchange_low _ _ _ _ _ _ (by decide)).trans p.hash,
    (exchange_low _ _ _ _ _ _ (by decide)).trans p.off⟩

def storeCode := [
  mstore8 (eAdd (pushNat permBase) (getVar 28)) (getVar 40),
  mstore8 (eAdd (pushNat permBase) (getVar 38)) (getVar 39),
  mstore (eAdd (pushNat memChalItems) (eShl (getVar 28) (pushNat 5))) (getVar 40)]

theorem store_run (e : Env) (F : Mem) (k j x y : Nat) (hk : k < 80) (hj : j < 256)
    (h28 : reg F 28 = k) (h38 : reg F 38 = j) (h39 : reg F 39 = x) (h40 : reg F 40 = y) :
    Step e F (exchanged F k j x y) (seqList storeCode) := by
  let A := byte F (permBase+k) (UInt8.ofNat y)
  let B := byte A (permBase+j) (UInt8.ofNat x)
  have ha (i : Nat) (hi : i < 48) : reg A i = reg F i := reg_byte _ _ (by unfold permBase; omega)
  have hb (i : Nat) (hi : i < 48) : reg B i = reg F i :=
    (reg_byte A (a := permBase+j) _ (by unfold permBase; omega)).trans (ha _ hi)
  unfold storeCode
  refine hoare_cons (exactStep (G := A) ?_) ?_
  · have p : permBase+k = wadd permBase (reg F 28) := by
      rw [h28,wadd_small (by unfold permBase; omega)]
    unfold A byte
    rw [p, ← h40]; rfl
  refine hoare_cons (exactStep (G := B) ?_) ?_
  · have p : permBase+j = wadd permBase (reg A 38) := by
      rw [ha _ (by decide),h38,wadd_small (by unfold permBase; omega)]
    have q : reg A 39 = x := (ha _ (by decide)).trans h39
    unfold B byte
    rw [p,← q]; rfl
  apply exactStep
  have p : addr k = wadd memChalItems ((reg B 28 <<< 5)%2^256) := by
    rw [hb _ (by decide),h28,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega),
      wadd_small (by unfold memChalItems; omega),addr]; omega
  have q : reg B 40 = y := (hb _ (by decide)).trans h40
  change _ = some (upd B (addr k) (word y),[])
  rw [p,← q]; rfl

end Dreggference.Evm.PikkuFoldSeam.Reference.C80

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.C80.exchange_layout
  Dreggference.Evm.PikkuFoldSeam.Reference.C80.store_run
