import Dsig.Sidecar.Bits

/-!
# `Dsig.Sidecar.Pins` — what a standalone sidecar verifier's public pins establish

The verifier of a standalone sidecar proof (`dsig-sidecar` `sidecar.rs`, `SidecarInput::add_eval`)
pins each copy's public slots, in order, to the bits it supplies, 128 to a chunk: chunk `j` of the
slots, read as the field element `Σ_t 2^t input(slot_t)`, is the integer chunk `j` of the bits
spells (`PubPinned`). Where the circuit makes those slots bits and the field has at least `2^128`
elements, that pins every slot to its bit (`pinned_slot`), and any run of slots to the integer
its bits spell (`pinned_bitsVal`).
-/

namespace Dsig.Sidecar

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {q : Nat} [NeZero q]

/-- The integer a list of bits spells, least significant first. -/
def boolsVal : List Bool → Nat
  | [] => 0
  | b :: bs => b.toNat + 2 * boolsVal bs

/-- The low `k` bits of `n`, least significant first. -/
def natBits (n k : Nat) : List Bool := (List.range k).map n.testBit

/-- What the verifier's linear claim pins for one copy: chunk `j` of the public slots `pub`,
packed in the field, is the integer chunk `j` of `bits` spells. -/
def PubPinned (block : Nat → Fin q) (pub : List Nat) (bits : List Bool) : Prop :=
  ∀ j, j < (pub.length + 127) / 128 →
    (packField block (chunk pub j)).val = boolsVal ((bits.drop (128 * j)).take 128)

/-- Replay the individual public claims when the input vector is available. -/
def checkPub (block : Nat → Fin q) (pub : List Nat) (bits : List Bool) : Bool :=
  (List.range ((pub.length + 127) / 128)).all fun j =>
    decide ((packField block (chunk pub j)).val = boolsVal ((bits.drop (128 * j)).take 128))

theorem checkPub_sound {block : Nat → Fin q} {pub : List Nat} {bits : List Bool}
    (h : checkPub block pub bits = true) : PubPinned block pub bits := by
  simpa only [checkPub, List.all_eq_true, List.mem_range, decide_eq_true_eq, PubPinned] using h

theorem boolsVal_lt : ∀ bs : List Bool, boolsVal bs < 2 ^ bs.length
  | [] => by simp [boolsVal]
  | b :: bs => by
    have := boolsVal_lt bs
    have : b.toNat ≤ 1 := Bool.toNat_le b
    simp only [boolsVal, List.length_cons, Nat.pow_succ]
    omega

theorem boolsVal_testBit : ∀ (bs : List Bool) (i : Nat), (boolsVal bs).testBit i = bs.getD i false
  | [], i => by simp [boolsVal]
  | b :: bs, i => by
    simp only [boolsVal]
    rw [show b.toNat + 2 * boolsVal bs = 2 ^ 1 * boolsVal bs + b.toNat by omega,
      Nat.testBit_two_pow_mul_add _ (by cases b <;> decide)]
    rcases i with _ | i
    · cases b <;> simp
    · simp [boolsVal_testBit bs i]

theorem natBits_length (n k : Nat) : (natBits n k).length = k := by simp [natBits]

theorem boolsVal_natBits (n k : Nat) : boolsVal (natBits n k) = n % 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [boolsVal_testBit, Nat.testBit_mod_two_pow]
  by_cases hi : i < k
  · simp [natBits, hi]
  · simp [natBits, hi]

/-- Bit slots holding the integer a list of bits spells hold those bits. -/
theorem slots_of_bitsVal {block : Nat → Fin q} {l : List Nat} {bs : List Bool} (hb : Bits block l)
    (hl : l.length = bs.length) (h : bitsVal block l = boolsVal bs) :
    ∀ i, i < l.length → (block (l.getD i 0)).val = (bs.getD i false).toNat := by
  intro i hi
  have e := bitsVal_testBit hb i hi
  rw [h, boolsVal_testBit] at e
  have hv : (block (l.getD i 0)).val ≤ 1 := hb _ (by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hv with h0 | h1
  · rw [h0] at e ⊢; cases hc : bs.getD i false <;> simp_all
  · rw [h1] at e ⊢; cases hc : bs.getD i false <;> simp_all

/-- Slots holding bits one by one hold the integer they spell. -/
theorem bitsVal_of_slots {block : Nat → Fin q} :
    ∀ {l : List Nat} {bs : List Bool}, l.length = bs.length →
      (∀ i, i < l.length → (block (l.getD i 0)).val = (bs.getD i false).toNat) →
      bitsVal block l = boolsVal bs
  | [], [], _, _ => rfl
  | s :: l, b :: bs, hl, h => by
    simp only [bitsVal, boolsVal]
    have h0 := h 0 (by simp)
    simp only [List.getD_cons_zero] at h0
    rw [h0, bitsVal_of_slots (by simpa using hl) (fun i hi => by
      simpa using h (i + 1) (by simp; omega))]
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

/-- **The pins pin every slot.** If the public slots hold bits, the field has at least `2^128`
elements and every chunk is pinned, then slot `t` holds bit `t`. -/
theorem pinned_slot {block : Nat → Fin q} {pub : List Nat} {bits : List Bool} (hq : 2 ^ 128 ≤ q)
    (hb : Bits block pub) (hl : bits.length = pub.length) (h : PubPinned block pub bits) :
    ∀ t, t < pub.length → (block (pub.getD t 0)).val = (bits.getD t false).toNat := by
  intro t ht
  have hj : t / 128 < (pub.length + 127) / 128 := by omega
  have hcb : Bits block (chunk pub (t / 128)) :=
    hb.mono fun x hx => List.mem_of_mem_drop (List.mem_of_mem_take hx)
  have hcl : (chunk pub (t / 128)).length ≤ 128 := by
    simp only [chunk, List.length_take]; exact Nat.min_le_left _ _
  have hv := bitsVal_of_packField hcb
    (Nat.le_trans (Nat.pow_le_pow_right (by decide) hcl) hq) (h _ hj)
  have hlen : (chunk pub (t / 128)).length = ((bits.drop (128 * (t / 128))).take 128).length := by
    simp [chunk, hl]
  have hi : t % 128 < (chunk pub (t / 128)).length := by
    simp only [chunk, List.length_take, List.length_drop]
    omega
  have e := slots_of_bitsVal hcb hlen hv (t % 128) hi
  have ht' : 128 * (t / 128) + t % 128 = t := Nat.div_add_mod t 128
  simp only [chunk, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop,
    show t % 128 < 128 by omega, ite_true, ht'] at e
  simpa [List.getD_eq_getElem?_getD] using e

/-- **A run of pinned slots holds the integer its bits spell.** -/
theorem pinned_bitsVal {block : Nat → Fin q} {pub : List Nat} {bits : List Bool} (hq : 2 ^ 128 ≤ q)
    (hb : Bits block pub) (hl : bits.length = pub.length) (h : PubPinned block pub bits)
    (a k : Nat) (hk : a + k ≤ pub.length) :
    bitsVal block ((pub.drop a).take k) = boolsVal ((bits.drop a).take k) := by
  apply bitsVal_of_slots (by simp; omega)
  intro i hi
  simp only [List.length_take, List.length_drop] at hi
  have e := pinned_slot hq hb hl h (a + i) (by omega)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop,
    show i < k by omega, ite_true] at e ⊢
  exact e

end Dsig.Sidecar
